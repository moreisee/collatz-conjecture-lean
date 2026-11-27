module

public import Collatz.CollatzMultiBlockTV
public import Collatz.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Lagarias–Weiss (1992) Gaussian Central Limit Theorems for Collatz Stopping Times

Building unconditionally on `Collatz.CollatzMultiBlockTV` using purely elementary finite sums
and single-variable calculus (zero measure-theoretic machinery, zero infinite series, zero edits
to prior committed files, and strictly standard Lean foundations `{propext, Classical.choice,
Quot.sound}`), this module establishes:

1. **Zero-Measure Canonical Standard Gaussian CDF `gaussianCDF` (`Φ`)**:
   - Defined via alternating finite Taylor polynomials `gaussianCDFTaylor K t`, with exact ODE
     characterization `gaussianCDF 0 = 1 / 2` and `HasDerivAt gaussianCDF (gaussianPDF t) t`,
     uniqueness (`gaussianCDF_unique`), symmetry `Φ(-t) = 1 - Φ(t)`, Lipschitz bound, and
     non-circular finite-interval Gaussian tail `Φ(v) - Φ(u) ≤ exp(-u^2 / 2)` (`1 ≤ u ≤ v`).
2. **Antiderivative Wallis Peak Bound & Negative-Binomial Berry–Esseen (`syrSumLaw_berry_esseen`, Theorem 6.1)**:
   - Elementary antiderivative proof of Wallis's central binomial bounds
     `1 / √(4 π (m + 1/2)) ≤ p_{m, 2m} ≤ 1 / √(4 π m)` and global mode bound `p_{m, S} ≤ 1 / √m`.
   - Exact log-ratio telescoping + MVT Riemann-sum comparison yielding
     `|syrSumLaw m (· ≤ 2m + t√(2m)) - gaussianCDF t| ≤ C_BE / √m`, simultaneously proving
     `Φ(+∞) = 1`, `Φ(-∞) = 0`, and `1 - Φ(u) ≤ exp(-u^2 / 2)` (`u ≥ 1`) with zero circularity.
3. **Log-Orbit Gaussian CLT up to the Critical Horizon `c < 1 / log(4/3)` (Corollary 6.2)**:
   - Quantitative `O_c(1 / √(log X))` Berry–Esseen CLTs for `S_m(N)` and `log S^m(N)` on
     `oddIcc X` and `2^u 3^v`-APs across every `0 < c < 1 / log(4/3) ≈ 3.47606`.
4. **Tier 2 Lagarias–Weiss (1992) Stopping-Time CLTs (Theorem 7.1) & Diffusive Concentration (Corollary 7.2)**:
   - Quantitative `O_ε((log log X) / √(log X))` Gaussian CLTs for Syracuse `σ_ε`, compressed
     Collatz `τ_ε^{comp}`, and standard Collatz `τ_ε` stopping times on `[1, X]` and `2^u 3^v`-APs.
   - Superpolynomial diffusive concentration outside `C_0 √(log n log log n)` on `[1, X]` and
     along every arithmetic progression `a n + b` (`a ≥ 1`).
-/

@[expose] public section

/-!
## 1. Zero-Measure Standard Gaussian CDF `gaussianCDF` and Elementary Calculus API
-/

section GaussianCDF

open scoped Classical

private theorem pi_gt_three_clt : (3 : ℝ) < Real.pi := Real.pi_gt_three

private theorem pi_lt_four_clt : Real.pi < 4 := Real.pi_lt_four

private theorem sqrt_two_pi_gt_two : (2 : ℝ) < Real.sqrt (2 * Real.pi) := by
  have hsq : (2 : ℝ) ^ 2 < 2 * Real.pi := by linarith [pi_gt_three_clt]
  have h := Real.sqrt_lt_sqrt (by norm_num) hsq
  rwa [Real.sqrt_sq (by norm_num)] at h

private theorem sqrt_two_pi_pos : 0 < Real.sqrt (2 * Real.pi) := by
  linarith [sqrt_two_pi_gt_two]

/-- Elementary Lagrange remainder for `Real.exp x` valid for EVERY `x : ℝ` and `n : ℕ`. -/
private theorem exp_taylor_rem_le (n : ℕ) (x : ℝ) :
    |Real.exp x - ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)| ≤
      Real.exp |x| * |x| ^ n / (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr (le_abs_self x)
  | succ n ih =>
      let g : ℕ → ℝ → ℝ := fun m t => Real.exp t - ∑ k ∈ Finset.range m, t ^ k / (k.factorial : ℝ)
      have hg_deriv : ∀ t : ℝ, HasDerivAt (g (n + 1)) (g n t) t := by
        intro t
        have hsum : HasDerivAt (fun u => ∑ k ∈ Finset.range (n + 1), u ^ k / (k.factorial : ℝ))
            (∑ k ∈ Finset.range (n + 1), if k = 0 then 0 else t ^ (k - 1) / ((k - 1).factorial : ℝ)) t := by
          apply HasDerivAt.fun_sum; intro k _
          by_cases hk : k = 0
          · subst hk; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
            exact hasDerivAt_const t (1 : ℝ)
          · simp only [hk, ↓reduceIte]
            have hpow : HasDerivAt (fun u : ℝ => u ^ k) ((k : ℝ) * t ^ (k - 1)) t := hasDerivAt_pow k t
            have hdiv := hpow.div_const (k.factorial : ℝ)
            have hfac : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
              have hnat : k.factorial = k * (k - 1).factorial := by
                cases k with
                | zero => exact absurd rfl hk
                | succ k' => simp [Nat.factorial_succ]
              exact_mod_cast hnat
            have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
            have hsimp : (k : ℝ) * t ^ (k - 1) / (k.factorial : ℝ) = t ^ (k - 1) / ((k - 1).factorial : ℝ) := by
              rw [hfac]; field_simp [hk_ne]
            rwa [hsimp] at hdiv
        have hsum_eq :
            (∑ k ∈ Finset.range (n + 1), if k = 0 then (0 : ℝ) else t ^ (k - 1) / ((k - 1).factorial : ℝ)) =
              ∑ k ∈ Finset.range n, t ^ k / (k.factorial : ℝ) := by
          rw [Finset.sum_range_succ']
          simp
        rw [hsum_eq] at hsum
        exact (Real.hasDerivAt_exp t).sub hsum
      have hg0 : g (n + 1) 0 = 0 := by
        dsimp only [g]
        rw [Finset.sum_range_succ']
        simp
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx]
        have hmono_pos : ∀ c : ℝ, (c = 1 ∨ c = -1) →
            MonotoneOn (fun t : ℝ => Real.exp x * t ^ (n + 1) / ((n + 1).factorial : ℝ) - c * g (n + 1) t)
              (Set.Icc 0 x) := by
          intro c hc
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          · exact ((continuous_const.mul (continuous_pow (n + 1))).div_const _).continuousOn.sub
              (continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt)).continuousOn
          · intro t _
            have hd1 : HasDerivAt (fun u : ℝ => Real.exp x * u ^ (n + 1) / ((n + 1).factorial : ℝ))
                (Real.exp x * t ^ n / (n.factorial : ℝ)) t := by
              have h1 := ((hasDerivAt_pow (n + 1) t).const_mul (Real.exp x)).div_const ((n + 1).factorial : ℝ)
              have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
                exact_mod_cast Nat.factorial_succ n
              have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have heq : Real.exp x * (((n + 1 : ℕ) : ℝ) * t ^ n) / ((n + 1).factorial : ℝ) =
                  Real.exp x * t ^ n / (n.factorial : ℝ) := by
                rw [hfac]; field_simp [hne]
              have hsub1 : n + 1 - 1 = n := by omega
              rw [hsub1, heq] at h1
              exact h1
            exact (hd1.sub ((hg_deriv t).const_mul c)).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have ht0 : 0 ≤ t := le_of_lt ht.1
            have htx : t ≤ x := le_of_lt ht.2
            have hd : HasDerivAt (fun u : ℝ => Real.exp x * u ^ (n + 1) / ((n + 1).factorial : ℝ) - c * g (n + 1) u)
                (Real.exp x * t ^ n / (n.factorial : ℝ) - c * g n t) t := by
              have h1 := ((hasDerivAt_pow (n + 1) t).const_mul (Real.exp x)).div_const ((n + 1).factorial : ℝ)
              have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
                exact_mod_cast Nat.factorial_succ n
              have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have heq : Real.exp x * (((n + 1 : ℕ) : ℝ) * t ^ n) / ((n + 1).factorial : ℝ) =
                  Real.exp x * t ^ n / (n.factorial : ℝ) := by
                rw [hfac]; field_simp [hne]
              have hsub1 : n + 1 - 1 = n := by omega
              rw [hsub1, heq] at h1
              exact h1.sub ((hg_deriv t).const_mul c)
            rw [hd.deriv]
            have hih := ih t
            rw [abs_of_nonneg ht0] at hih
            have hexp_le : Real.exp t ≤ Real.exp x := Real.exp_le_exp.mpr htx
            have hbound : |g n t| ≤ Real.exp x * t ^ n / (n.factorial : ℝ) := by
              calc
                |g n t| ≤ Real.exp t * t ^ n / (n.factorial : ℝ) := hih
                _ ≤ Real.exp x * t ^ n / (n.factorial : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (pow_nonneg ht0 n))
                    (Nat.cast_nonneg _)
            rcases hc with rfl | rfl
            · linarith [(abs_le.mp hbound).2]
            · linarith [(abs_le.mp hbound).1]
        have h1 := hmono_pos 1 (Or.inl rfl) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
        have h2 := hmono_pos (-1) (Or.inr rfl) ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
        simp only [zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, hg0, sub_zero, one_mul, neg_one_mul,
          sub_neg_eq_add] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · have hx_neg : x < 0 := not_le.mp hx
        have hx_le0 : x ≤ 0 := le_of_lt hx_neg
        rw [abs_of_neg hx_neg]
        have hanti : ∀ c : ℝ, (c = 1 ∨ c = -1) →
            AntitoneOn (fun t : ℝ => Real.exp (-x) * (-t) ^ (n + 1) / ((n + 1).factorial : ℝ) - c * g (n + 1) t)
              (Set.Icc x 0) := by
          intro c hc
          apply antitoneOn_of_deriv_nonpos (convex_Icc x 0)
          · exact ((continuous_const.mul (continuous_neg.pow (n + 1))).div_const _).continuousOn.sub
              (continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt)).continuousOn
          · intro t _
            have hpow : HasDerivAt (fun u : ℝ => (-u) ^ (n + 1)) (-(((n + 1 : ℕ) : ℝ) * (-t) ^ n)) t := by
              have h := (hasDerivAt_neg t).pow (n + 1)
              have hsub1 : n + 1 - 1 = n := by omega
              rw [hsub1, mul_neg, mul_one] at h
              exact h
            have h1 := (hpow.const_mul (Real.exp (-x))).div_const ((n + 1).factorial : ℝ)
            exact (h1.sub ((hg_deriv t).const_mul c)).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have hxt : x ≤ t := le_of_lt ht.1
            have ht0 : t ≤ 0 := le_of_lt ht.2
            have hnt_nn : 0 ≤ -t := by linarith
            have hpow : HasDerivAt (fun u : ℝ => (-u) ^ (n + 1)) (-(((n + 1 : ℕ) : ℝ) * (-t) ^ n)) t := by
              have h := (hasDerivAt_neg t).pow (n + 1)
              have hsub1 : n + 1 - 1 = n := by omega
              rw [hsub1, mul_neg, mul_one] at h
              exact h
            have hd : HasDerivAt (fun u : ℝ => Real.exp (-x) * (-u) ^ (n + 1) / ((n + 1).factorial : ℝ) - c * g (n + 1) u)
                (-(Real.exp (-x) * (-t) ^ n / (n.factorial : ℝ)) - c * g n t) t := by
              have h1 := (hpow.const_mul (Real.exp (-x))).div_const ((n + 1).factorial : ℝ)
              have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
                exact_mod_cast Nat.factorial_succ n
              have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have heq : Real.exp (-x) * -(((n + 1 : ℕ) : ℝ) * (-t) ^ n) / ((n + 1).factorial : ℝ) =
                  -(Real.exp (-x) * (-t) ^ n / (n.factorial : ℝ)) := by
                rw [hfac]; field_simp [hne]
              rw [heq] at h1
              exact h1.sub ((hg_deriv t).const_mul c)
            rw [hd.deriv]
            have hih := ih t
            rw [abs_of_nonpos ht0] at hih
            have hexp_le : Real.exp (-t) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
            have hbound : |g n t| ≤ Real.exp (-x) * (-t) ^ n / (n.factorial : ℝ) := by
              calc
                |g n t| ≤ Real.exp (-t) * (-t) ^ n / (n.factorial : ℝ) := hih
                _ ≤ Real.exp (-x) * (-t) ^ n / (n.factorial : ℝ) :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le (pow_nonneg hnt_nn n))
                    (Nat.cast_nonneg _)
            rcases hc with rfl | rfl
            · linarith [(abs_le.mp hbound).1]
            · linarith [(abs_le.mp hbound).2]
        have h1 := hanti 1 (Or.inl rfl) ⟨le_rfl, hx_le0⟩ ⟨hx_le0, le_rfl⟩ hx_le0
        have h2 := hanti (-1) (Or.inr rfl) ⟨le_rfl, hx_le0⟩ ⟨hx_le0, le_rfl⟩ hx_le0
        simp only [neg_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_div, hg0, sub_zero, one_mul,
          neg_one_mul, sub_neg_eq_add] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Elementary bound `a^n / n! ≤ (a^N / N!) * (1/2)^(n - N)` for `N = ⌈2 a⌉₊`, proving `a^n / n! → 0`. -/
private theorem pow_div_factorial_le_geom {a : ℝ} (ha : 0 ≤ a) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n ≥ N, a ^ n / (n.factorial : ℝ) ≤ C * (1 / 2 : ℝ) ^ (n - N) := by
  set N : ℕ := ⌊2 * a⌋₊ + 1
  have hN_gt : 2 * a < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (2 * a)
  refine ⟨N, a ^ N / (N.factorial : ℝ), by positivity, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      have hsub : k + 1 - N = (k - N) + 1 := by omega
      rw [hsub, pow_succ, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : a / ((k + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hk1_pos (by norm_num)]
        have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast; linarith
      calc
        a ^ k * a / (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
            = (a ^ k / (k.factorial : ℝ)) * (a / ((k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (a ^ N / (N.factorial : ℝ) * (1 / 2 : ℝ) ^ (k - N)) * (1 / 2 : ℝ) :=
              mul_le_mul ih hstep (by positivity) (by positivity)
        _ = a ^ N / (N.factorial : ℝ) * ((1 / 2 : ℝ) ^ (k - N) * (1 / 2 : ℝ)) := by ring

private theorem pow_div_factorial_tendsto_zero {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun n : ℕ => a ^ n / (n.factorial : ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨N, C, hC0, hbound⟩ := pow_div_factorial_le_geom ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (show 0 < C + 1 by linarith)) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N + M, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have h1 := hbound n (by omega)
  have h2 : (1 / 2 : ℝ) ^ (n - N) ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 : C * (1 / 2 : ℝ) ^ M < ε := by
    have h4 : (C + 1) * (1 / 2 : ℝ) ^ M < ε := by
      have := mul_lt_mul_of_pos_left hM (show 0 < C + 1 by linarith)
      rwa [mul_div_cancel₀ _ (by linarith)] at this
    have h5 : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    nlinarith
  have h6 := mul_le_mul_of_nonneg_left h2 hC0
  linarith

/-- Standard Gaussian probability density function `φ(t) = (2π)^(-1/2) exp(-t^2 / 2)`. -/
noncomputable def gaussianPDF (t : ℝ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(t ^ 2 / 2))

theorem gaussianPDF_pos (t : ℝ) : 0 < gaussianPDF t := by
  unfold gaussianPDF
  exact mul_pos (div_pos one_pos sqrt_two_pi_pos) (Real.exp_pos _)

theorem gaussianPDF_le (t : ℝ) : gaussianPDF t ≤ 1 / Real.sqrt (2 * Real.pi) := by
  unfold gaussianPDF
  have hexp : Real.exp (-(t ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have := mul_le_mul_of_nonneg_left hexp (le_of_lt (div_pos one_pos sqrt_two_pi_pos))
  linarith

theorem gaussianPDF_neg (t : ℝ) : gaussianPDF (-t) = gaussianPDF t := by
  unfold gaussianPDF; ring_nf

theorem hasDerivAt_gaussianPDF (t : ℝ) :
    HasDerivAt gaussianPDF (-t * gaussianPDF t) t := by
  unfold gaussianPDF
  have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2 / 2)) (-t) t := by
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hd := (hsq.div_const 2).neg
    have heq : -(2 * t / 2) = -t := by ring
    rwa [heq] at hd
  have h2 := (Real.hasDerivAt_exp (-(t ^ 2 / 2))).comp t h1
  have h3 := h2.const_mul (1 / Real.sqrt (2 * Real.pi))
  have heq : 1 / Real.sqrt (2 * Real.pi) * (Real.exp (-(t ^ 2 / 2)) * -t) =
      -t * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(t ^ 2 / 2))) := by ring
  rwa [heq] at h3

theorem gaussianPDF_continuous : Continuous gaussianPDF :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gaussianPDF t).continuousAt

/-- Finite alternating Taylor polynomial `F_K(t)` converging uniformly on compact sets to `Φ(t)`. -/
noncomputable def gaussianCDFTaylor (K : ℕ) (t : ℝ) : ℝ :=
  1 / 2 + (1 / Real.sqrt (2 * Real.pi)) *
    ∑ k ∈ Finset.range K,
      (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))

private theorem hasDerivAt_gaussianCDFTaylor (K : ℕ) (t : ℝ) :
    HasDerivAt (gaussianCDFTaylor K)
      ((1 / Real.sqrt (2 * Real.pi)) * ∑ k ∈ Finset.range K, (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)) t := by
  unfold gaussianCDFTaylor
  have hsum : HasDerivAt
      (fun u : ℝ => ∑ k ∈ Finset.range K,
        (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ)))
      (∑ k ∈ Finset.range K, (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ)) t := by
    apply HasDerivAt.fun_sum; intro k _
    have h1 := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const
      ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))
    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow2 : t ^ (2 * k) = (t ^ 2) ^ k := by rw [← pow_mul]
    have hterm :
        (-1 : ℝ) ^ k * (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) /
            ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) =
          (-(t ^ 2 / 2)) ^ k / (k.factorial : ℝ) := by
      rw [hpow2, show -(t ^ 2 / 2) = (-1 : ℝ) * t ^ 2 / 2 by ring, div_pow, mul_pow]
      field_simp [hne]
    have h2k : 2 * k + 1 - 1 = 2 * k := by omega
    rw [h2k, hterm] at h1
    exact h1
  have hadd := (hsum.const_mul (1 / Real.sqrt (2 * Real.pi))).const_add (1 / 2 : ℝ)
  exact hadd

private theorem gaussianCDFTaylor_cauchy (t : ℝ) : CauchySeq (fun K => gaussianCDFTaylor K t) := by
  set a : ℝ := t ^ 2 / 2
  have ha : 0 ≤ a := by positivity
  obtain ⟨N₀, C, hC0, hgeom⟩ := pow_div_factorial_le_geom ha
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one
    (div_pos hε (show 0 < 2 * (|t| + 1) * (C + 1) by positivity)) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N₀ + M, fun m hm n hn => ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  rw [Real.dist_eq]
  unfold gaussianCDFTaylor
  have hsub :
      (1 / 2 + 1 / Real.sqrt (2 * Real.pi) *
        ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) -
      (1 / 2 + 1 / Real.sqrt (2 * Real.pi) *
        ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) =
      -(1 / Real.sqrt (2 * Real.pi) *
        ∑ k ∈ Finset.Ico m n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun k => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) hmn
    have hmul := congrArg (fun z => (1 / Real.sqrt (2 * Real.pi)) * z) hsplit
    rw [mul_add] at hmul
    linarith
  rw [hsub, abs_neg, abs_mul, abs_of_pos (div_pos one_pos sqrt_two_pi_pos)]
  have hinv_le1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
  have hsum_le :
      |∑ k ∈ Finset.Ico m n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))| ≤
        |t| * ∑ k ∈ Finset.Ico m n, C * (1 / 2 : ℝ) ^ (k - N₀) := by
    calc
      |∑ k ∈ Finset.Ico m n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))|
          ≤ ∑ k ∈ Finset.Ico m n, |(-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico m n, |t| * (C * (1 / 2 : ℝ) ^ (k - N₀)) := by
            apply Finset.sum_le_sum; intro k hk
            have hk_ge : N₀ ≤ k := by have := (Finset.mem_Ico.mp hk).1; omega
            have hterm :
                |(-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))| =
                  |t| * (a ^ k / (k.factorial : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) := by
              rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow,
                abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))]
              dsimp only [a]
              rw [div_pow, ← pow_mul, pow_succ]
              have : |t| ^ (2 * k) = t ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
              rw [this]; ring
            rw [hterm]
            have h1 : |t| * (a ^ k / (k.factorial : ℝ)) / ((2 * k + 1 : ℕ) : ℝ) ≤ |t| * (a ^ k / (k.factorial : ℝ)) :=
              div_le_self (by positivity) (by exact_mod_cast (show 1 ≤ 2 * k + 1 by omega))
            have h2 := mul_le_mul_of_nonneg_left (hgeom k hk_ge) (abs_nonneg t)
            linarith
      _ = |t| * ∑ k ∈ Finset.Ico m n, C * (1 / 2 : ℝ) ^ (k - N₀) := by rw [← Finset.mul_sum]
  have hgeom_sum : ∑ k ∈ Finset.Ico m n, C * (1 / 2 : ℝ) ^ (k - N₀) ≤ 2 * C * (1 / 2 : ℝ) ^ M := by
    rw [← Finset.mul_sum]
    have hshift : ∑ k ∈ Finset.Ico m n, (1 / 2 : ℝ) ^ (k - N₀) =
        (1 / 2 : ℝ) ^ (m - N₀) * ∑ j ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - m) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
      · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
        exact ⟨m + j, ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Ico] at hk
        rw [← pow_add]; congr 1; omega
    have hgs : ∑ j ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ j ≤ 2 := by
      have hg := geom_sum_mul (1 / 2 : ℝ) (n - m)
      have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n - m) := by positivity
      linarith
    have hpow_le : (1 / 2 : ℝ) ^ (m - N₀) ≤ (1 / 2 : ℝ) ^ M :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [hshift]
    have h1 : (1 / 2 : ℝ) ^ (m - N₀) * ∑ j ∈ Finset.range (n - m), (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2 : ℝ) ^ M := by
      have ha1 := mul_le_mul_of_nonneg_left hgs (show 0 ≤ (1 / 2 : ℝ) ^ (m - N₀) by positivity)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hC0
    linarith
  have hfin : 1 / Real.sqrt (2 * Real.pi) *
      |∑ k ∈ Finset.Ico m n, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))| ≤
      |t| * (2 * C * (1 / 2 : ℝ) ^ M) := by
    have h1 := mul_le_mul hinv_le1 hsum_le (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left hgeom_sum (abs_nonneg t)
    linarith
  have hlt_eps : 2 * (|t| + 1) * (C + 1) * (1 / 2 : ℝ) ^ M < ε := by
    have := mul_lt_mul_of_pos_left hM (show 0 < 2 * (|t| + 1) * (C + 1) by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hcmp : |t| * (2 * C * (1 / 2 : ℝ) ^ M) ≤ 2 * (|t| + 1) * (C + 1) * (1 / 2 : ℝ) ^ M := by
    have h1 : |t| * C ≤ (|t| + 1) * (C + 1) := by nlinarith [abs_nonneg t]
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * (1 / 2 : ℝ) ^ M by positivity)
    linarith
  linarith

/-- **Canonical Standard Gaussian CDF `Φ(t)`** defined purely as the limit of finite alternating
Taylor polynomials (zero measure theory, zero infinite series). -/
noncomputable def gaussianCDF (t : ℝ) : ℝ :=
  Filter.atTop.limUnder (fun K => gaussianCDFTaylor K t)

theorem tendsto_gaussianCDFTaylor (t : ℝ) :
    Filter.Tendsto (fun K => gaussianCDFTaylor K t) Filter.atTop (nhds (gaussianCDF t)) :=
  (gaussianCDFTaylor_cauchy t).tendsto_limUnder

theorem gaussianCDF_zero : gaussianCDF 0 = 1 / 2 := by
  have hconst : (fun K => gaussianCDFTaylor K 0) = fun _ => (1 / 2 : ℝ) := by
    ext K; unfold gaussianCDFTaylor
    have h0 : ∑ k ∈ Finset.range K,
        (-1 : ℝ) ^ k * (0 : ℝ) ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp
    rw [h0, mul_zero, add_zero]
  have ht := tendsto_gaussianCDFTaylor 0
  rw [hconst] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem gaussianCDF_neg (t : ℝ) : gaussianCDF (-t) = 1 - gaussianCDF t := by
  have hneg : ∀ K, gaussianCDFTaylor K (-t) = 1 - gaussianCDFTaylor K t := by
    intro K; unfold gaussianCDFTaylor
    have hsum : ∑ k ∈ Finset.range K,
        (-1 : ℝ) ^ k * (-t) ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) =
      -(∑ k ∈ Finset.range K,
        (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _
      have hodd : (-t) ^ (2 * k + 1) = -(t ^ (2 * k + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      rw [hodd]; ring
    rw [hsum]; ring
  have h1 := tendsto_gaussianCDFTaylor (-t)
  have h2 : Filter.Tendsto (fun K => 1 - gaussianCDFTaylor K t) Filter.atTop (nhds (1 - gaussianCDF t)) :=
    tendsto_const_nhds.sub (tendsto_gaussianCDFTaylor t)
  simp_rw [hneg] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Exact ODE Characterization (`hasDerivAt_gaussianCDF`)**:
`HasDerivAt gaussianCDF (gaussianPDF t) t` for every `t : ℝ`, proved directly from MVT on
finite Taylor polynomials `gaussianCDFTaylor K`! -/
theorem hasDerivAt_gaussianCDF (t : ℝ) : HasDerivAt gaussianCDF (gaussianPDF t) t := by
  rw [hasDerivAt_iff_tendsto_slope]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Use continuity of `gaussianPDF` at `t` to choose `δ ∈ (0, 1]` with `|φ(u) - φ(t)| < ε / 2` for `|u - t| < δ`.
  have hcont := Metric.continuousAt_iff.mp (gaussianPDF_continuous.continuousAt (x := t)) (ε / 2) (by linarith)
  rcases hcont with ⟨δ₀, hδ₀_pos, hδ₀⟩
  refine ⟨min δ₀ 1, lt_min hδ₀_pos one_pos, fun x hx hdist => ?_⟩
  have hne : x ≠ t := Set.mem_compl_singleton_iff.mp hx
  have hxt_lt_δ₀ : |x - t| < δ₀ := by
    rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist (min_le_left _ _)
  have hxt_lt_1 : |x - t| < 1 := by
    rw [Real.dist_eq] at hdist; exact lt_of_lt_of_le hdist (min_le_right _ _)
  have hxt_pos : 0 < |x - t| := abs_pos.mpr (sub_ne_zero.mpr hne)
  -- Uniform derivative bound on `u ∈ [min t x, max t x]` (all `|u| ≤ |t| + 1`).
  set R : ℝ := |t| + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [abs_nonneg t]
  set M_err : ℕ → ℝ := fun K => Real.exp (R ^ 2 / 2) * (R ^ 2 / 2) ^ K / (K.factorial : ℝ)
  have hM_tendsto : Filter.Tendsto M_err Filter.atTop (nhds 0) := by
    have h0 := pow_div_factorial_tendsto_zero (a := R ^ 2 / 2) (by positivity)
    have h1 := h0.const_mul (Real.exp (R ^ 2 / 2))
    simpa [M_err, mul_div_assoc] using h1
  have hderiv_err : ∀ (K : ℕ) (u : ℝ), |u| ≤ R →
      |(1 / Real.sqrt (2 * Real.pi)) * (∑ k ∈ Finset.range K, (-(u ^ 2 / 2)) ^ k / (k.factorial : ℝ)) -
        gaussianPDF u| ≤ M_err K := by
    intro K u hu
    unfold gaussianPDF
    rw [← mul_sub, abs_mul, abs_of_pos (div_pos one_pos sqrt_two_pi_pos)]
    have hinv_le1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
    have hrem := exp_taylor_rem_le K (-(u ^ 2 / 2))
    rw [abs_sub_comm] at hrem
    have habs_u2 : |-(u ^ 2 / 2)| = u ^ 2 / 2 := by rw [abs_neg, abs_of_nonneg (by positivity)]
    rw [habs_u2] at hrem
    have hu2_le : u ^ 2 / 2 ≤ R ^ 2 / 2 := by
      have : u ^ 2 ≤ R ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
      linarith
    have hle_M : Real.exp (u ^ 2 / 2) * (u ^ 2 / 2) ^ K / (K.factorial : ℝ) ≤ M_err K := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul (Real.exp_le_exp.mpr hu2_le) (pow_le_pow_left₀ (by positivity) hu2_le K)
        (by positivity) (le_of_lt (Real.exp_pos _))
    have h1 := mul_le_mul hinv_le1 (le_trans hrem hle_M) (abs_nonneg _) (by norm_num)
    linarith
  -- For EVERY `K`, MVT gives `|slope (gaussianCDFTaylor K) t x - gaussianPDF t| ≤ ε / 2 + M_err K`.
  have hslope_K : ∀ K : ℕ, |slope (gaussianCDFTaylor K) t x - gaussianPDF t| ≤ ε / 2 + M_err K := by
    intro K
    rw [slope_def_field]
    -- Apply MVT to `gaussianCDFTaylor K` between `t` and `x`.
    have hex : ∃ c : ℝ, |c - t| ≤ |x - t| ∧
        (1 / Real.sqrt (2 * Real.pi)) * (∑ k ∈ Finset.range K, (-(c ^ 2 / 2)) ^ k / (k.factorial : ℝ)) =
          (gaussianCDFTaylor K x - gaussianCDFTaylor K t) / (x - t) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmvt := exists_hasDerivAt_eq_slope (gaussianCDFTaylor K)
          (fun u => (1 / Real.sqrt (2 * Real.pi)) * ∑ k ∈ Finset.range K, (-(u ^ 2 / 2)) ^ k / (k.factorial : ℝ))
          hlt (fun u _ => (hasDerivAt_gaussianCDFTaylor K u).continuousAt.continuousWithinAt)
          (fun u _ => hasDerivAt_gaussianCDFTaylor K u)
        rcases hmvt with ⟨c, hc, hceq⟩
        refine ⟨c, ?_, ?_⟩
        · rw [abs_of_neg (by linarith [hc.2] : c - t < 0), abs_of_neg (by linarith : x - t < 0)]; linarith [hc.1]
        · rw [hceq]; field_simp [sub_ne_zero.mpr hne, sub_ne_zero.mpr (Ne.symm hne)]; ring
      · have hmvt := exists_hasDerivAt_eq_slope (gaussianCDFTaylor K)
          (fun u => (1 / Real.sqrt (2 * Real.pi)) * ∑ k ∈ Finset.range K, (-(u ^ 2 / 2)) ^ k / (k.factorial : ℝ))
          hgt (fun u _ => (hasDerivAt_gaussianCDFTaylor K u).continuousAt.continuousWithinAt)
          (fun u _ => hasDerivAt_gaussianCDFTaylor K u)
        rcases hmvt with ⟨c, hc, hceq⟩
        refine ⟨c, ?_, hceq⟩
        rw [abs_of_pos (by linarith [hc.1] : 0 < c - t), abs_of_pos (by linarith : 0 < x - t)]; linarith [hc.2]
    rcases hex with ⟨c, hc_dist, hceq⟩
    rw [← hceq]
    have hc_R : |c| ≤ R := by
      have htri : |c| ≤ |c - t| + |t| := by have := abs_add_le (c - t) t; simpa using this
      dsimp only [R]; linarith
    have hc_pdf : |gaussianPDF c - gaussianPDF t| < ε / 2 := by
      have h1 : dist c t < δ₀ := by rw [Real.dist_eq]; linarith
      have h2 := hδ₀ h1
      rwa [Real.dist_eq] at h2
    have htri := abs_sub_le
      ((1 / Real.sqrt (2 * Real.pi)) * ∑ k ∈ Finset.range K, (-(c ^ 2 / 2)) ^ k / (k.factorial : ℝ))
      (gaussianPDF c) (gaussianPDF t)
    linarith [hderiv_err K c hc_R]
  -- Let `K → ∞`!
  have hlim_slope : Filter.Tendsto (fun K => |slope (gaussianCDFTaylor K) t x - gaussianPDF t|) Filter.atTop
      (nhds |slope gaussianCDF t x - gaussianPDF t|) := by
    have h1 : Filter.Tendsto (fun K => (gaussianCDFTaylor K x - gaussianCDFTaylor K t) / (x - t))
        Filter.atTop (nhds ((gaussianCDF x - gaussianCDF t) / (x - t))) :=
      ((tendsto_gaussianCDFTaylor x).sub (tendsto_gaussianCDFTaylor t)).div_const (x - t)
    have h2 : Filter.Tendsto (fun K => slope (gaussianCDFTaylor K) t x - gaussianPDF t)
        Filter.atTop (nhds (slope gaussianCDF t x - gaussianPDF t)) := by
      simp_rw [slope_def_field]
      exact h1.sub tendsto_const_nhds
    exact h2.abs
  have hlim_rhs : Filter.Tendsto (fun K => ε / 2 + M_err K) Filter.atTop (nhds (ε / 2)) := by
    simpa using tendsto_const_nhds.add hM_tendsto
  have hle : |slope gaussianCDF t x - gaussianPDF t| ≤ ε / 2 :=
    le_of_tendsto_of_tendsto hlim_slope hlim_rhs (Filter.Eventually.of_forall hslope_K)
  rw [Real.dist_eq]; linarith

theorem gaussianCDF_continuous : Continuous gaussianCDF :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_gaussianCDF t).continuousAt

theorem gaussianCDF_strictMono : StrictMono gaussianCDF := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hasDerivAt_gaussianCDF t).deriv]
  exact gaussianPDF_pos t

theorem gaussianCDF_mono : Monotone gaussianCDF := gaussianCDF_strictMono.monotone

/-- Uniqueness of the Gaussian CDF ODE characterization (`F(0) = 1/2`, `F'(t) = gaussianPDF t`). -/
theorem gaussianCDF_unique {F : ℝ → ℝ} (h0 : F 0 = 1 / 2)
    (hd : ∀ t : ℝ, HasDerivAt F (gaussianPDF t) t) : F = gaussianCDF := by
  ext t
  have hdiff : ∀ x : ℝ, HasDerivAt (fun u => F u - gaussianCDF u) 0 x := fun x => by
    have h := (hd x).fun_sub (hasDerivAt_gaussianCDF x)
    rwa [sub_self] at h
  have hconst : F t - gaussianCDF t = F 0 - gaussianCDF 0 :=
    is_const_of_deriv_eq_zero (fun x => (hdiff x).differentiableAt) (fun x => (hdiff x).deriv) t 0
  rw [h0, gaussianCDF_zero] at hconst
  linarith

theorem gaussianCDF_lipschitz (x y : ℝ) :
    |gaussianCDF x - gaussianCDF y| ≤ (1 / Real.sqrt (2 * Real.pi)) * |x - y| := by
  by_cases hxy : x = y
  · subst hxy; simp
  · wlog hlt : y < x generalizing x y
    · rw [abs_sub_comm, abs_sub_comm x y]
      exact this y x (Ne.symm hxy) (lt_of_le_of_ne (le_of_not_gt hlt) hxy)
    have hmvt := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hlt
      gaussianCDF_continuous.continuousOn (fun u _ => hasDerivAt_gaussianCDF u)
    rcases hmvt with ⟨c, _, hc⟩
    have hpos : 0 < x - y := sub_pos.mpr hlt
    have heq : gaussianCDF x - gaussianCDF y = gaussianPDF c * (x - y) := by
      rw [hc, div_mul_cancel₀ _ (ne_of_gt hpos)]
    rw [heq, abs_mul, abs_of_pos (gaussianPDF_pos c), abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right (gaussianPDF_le c) (le_of_lt hpos)

/-- **Report S Note 4 (Non-Circular Finite-Interval Gaussian Tail Bound)**:
For ALL `1 ≤ u ≤ v`, `Φ(v) - Φ(u) ≤ exp(-u^2 / 2)`, proved purely from `HasDerivAt` + MVT
BEFORE establishing `Φ(+∞) = 1`! -/
theorem gaussianCDF_sub_le_exp_neg_sq_half {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    gaussianCDF v - gaussianCDF u ≤ Real.exp (-(u ^ 2 / 2)) := by
  let h : ℝ → ℝ := fun x => gaussianCDF x + gaussianPDF x
  have hanti : AntitoneOn h (Set.Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · exact (gaussianCDF_continuous.add gaussianPDF_continuous).continuousOn
    · intro x _; exact ((hasDerivAt_gaussianCDF x).add (hasDerivAt_gaussianPDF x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt h ((1 - x) * gaussianPDF x) x := by
        have h1 := (hasDerivAt_gaussianCDF x).add (hasDerivAt_gaussianPDF x)
        have heq : gaussianPDF x + -x * gaussianPDF x = (1 - x) * gaussianPDF x := by ring
        rwa [heq] at h1
      rw [hd.deriv]
      have hp := gaussianPDF_pos x
      have hx1 : 1 - x ≤ 0 := by linarith [Set.mem_Ioi.mp hx]
      exact mul_nonpos_of_nonpos_of_nonneg hx1 (le_of_lt hp)
  have hle : h v ≤ h u := hanti hu (le_trans hu huv) huv
  have hv_pos : 0 < gaussianPDF v := gaussianPDF_pos v
  have hu_le : gaussianPDF u ≤ Real.exp (-(u ^ 2 / 2)) := by
    unfold gaussianPDF
    have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
    have := mul_le_mul_of_nonneg_right hinv (le_of_lt (Real.exp_pos (-(u ^ 2 / 2))))
    linarith
  dsimp only [h] at hle
  linarith

theorem gaussianCDF_sub_le_exp_neg_sq_half_neg {u v : ℝ} (huv : u ≤ v) (hv : v ≤ -1) :
    gaussianCDF v - gaussianCDF u ≤ Real.exp (-(v ^ 2 / 2)) := by
  have h1 := gaussianCDF_sub_le_exp_neg_sq_half (u := -v) (v := -u) (by linarith) (by linarith)
  rw [gaussianCDF_neg u, gaussianCDF_neg v] at h1
  have hsq : (-v) ^ 2 = v ^ 2 := neg_sq v
  rw [hsq] at h1
  linarith

end GaussianCDF


/-!
## 2. Antiderivative Wallis Peak Bound & Negative-Binomial Berry–Esseen (Theorem 6.1)
-/

section BerryEsseenNB

open scoped Classical

/-- Elementary antiderivative `I_n(x)` of `(sin x)^n` defined purely recursively with zero integration. -/
private noncomputable def wallisAntideriv : ℕ → ℝ → ℝ
  | 0, x => x
  | 1, x => 1 - Real.cos x
  | n + 2, x =>
      -(Real.sin x ^ (n + 1) * Real.cos x) / ((n + 2 : ℕ) : ℝ) +
        (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * wallisAntideriv n x

private theorem hasDerivAt_wallisAntideriv : ∀ (n : ℕ) (x : ℝ),
    HasDerivAt (wallisAntideriv n) (Real.sin x ^ n) x
  | 0, x => by
      have h : HasDerivAt (fun u : ℝ => u) (1 : ℝ) x := hasDerivAt_id' x
      simpa [wallisAntideriv] using h
  | 1, x => by
      have h := (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
      have heq : -(-Real.sin x) = Real.sin x ^ 1 := by ring
      rw [heq] at h
      exact h
  | n + 2, x => by
      have ih := hasDerivAt_wallisAntideriv n x
      have hsin_pow : HasDerivAt (fun u => Real.sin u ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x) x := by
        have h := (Real.hasDerivAt_sin x).pow (n + 1)
        have hsub1 : n + 1 - 1 = n := by omega
        rw [hsub1] at h
        exact h
      have hprod : HasDerivAt (fun u => Real.sin u ^ (n + 1) * Real.cos u)
          ((((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x) * Real.cos x +
            Real.sin x ^ (n + 1) * (-Real.sin x)) x :=
        hsin_pow.mul (Real.hasDerivAt_cos x)
      have h1 := (hprod.neg.div_const ((n + 2 : ℕ) : ℝ)).fun_add
        (ih.const_mul (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)))
      have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hpyth : Real.cos x * Real.cos x = 1 - Real.sin x ^ 2 := by
        have := Real.sin_sq_add_cos_sq x; nlinarith
      have hsimp :
          -((((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x) * Real.cos x + Real.sin x ^ (n + 1) * -Real.sin x) /
              ((n + 2 : ℕ) : ℝ) +
            ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * Real.sin x ^ n =
          Real.sin x ^ (n + 2) := by
        have hrew : Real.sin x ^ n * Real.cos x * Real.cos x = Real.sin x ^ n * (1 - Real.sin x ^ 2) := by
          rw [mul_assoc, hpyth]
        have hrew3 : Real.sin x ^ (n + 2) = Real.sin x ^ n * Real.sin x ^ 2 := by ring
        rw [show (((n + 1 : ℕ) : ℝ) * Real.sin x ^ n * Real.cos x) * Real.cos x =
              ((n + 1 : ℕ) : ℝ) * (Real.sin x ^ n * Real.cos x * Real.cos x) by ring,
          hrew, hrew3]
        push_cast; field_simp [hne]; ring
      rw [hsimp] at h1
      exact h1

private noncomputable def wallisVal (n : ℕ) : ℝ :=
  wallisAntideriv n (Real.pi / 2) - wallisAntideriv n 0

private theorem wallisVal_zero : wallisVal 0 = Real.pi / 2 := by
  simp [wallisVal, wallisAntideriv]

private theorem wallisVal_one : wallisVal 1 = 1 := by
  simp [wallisVal, wallisAntideriv, Real.cos_pi_div_two]

private theorem wallisVal_add_two (n : ℕ) :
    wallisVal (n + 2) = (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * wallisVal n := by
  rw [wallisVal, wallisVal, wallisAntideriv, wallisAntideriv]
  simp only [Real.cos_pi_div_two, Real.sin_zero, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_mul,
    neg_zero, zero_div, zero_add]
  ring

private theorem wallisVal_antitone (n : ℕ) : wallisVal (n + 1) ≤ wallisVal n := by
  let f : ℝ → ℝ := fun x => wallisAntideriv n x - wallisAntideriv (n + 1) x
  have hmono : MonotoneOn f (Set.Icc 0 (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    · exact ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_wallisAntideriv n x).continuousAt).sub
        (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_wallisAntideriv (n + 1) x).continuousAt)).continuousOn
    · intro x _
      exact ((hasDerivAt_wallisAntideriv n x).fun_sub (hasDerivAt_wallisAntideriv (n + 1) x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hd := (hasDerivAt_wallisAntideriv n x).fun_sub (hasDerivAt_wallisAntideriv (n + 1) x)
      rw [show deriv f x = Real.sin x ^ n - Real.sin x ^ (n + 1) from hd.deriv]
      have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hx.1) (by linarith [hx.2, Real.pi_pos])
      have hsin1 : Real.sin x ≤ 1 := Real.sin_le_one x
      rw [pow_succ]
      have hnn : 0 ≤ Real.sin x ^ n := pow_nonneg hsin0 n
      nlinarith
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hle := hmono ⟨le_rfl, hpi2⟩ ⟨hpi2, le_rfl⟩ hpi2
  dsimp only [f] at hle
  unfold wallisVal; linarith

private theorem choose_mul_eq (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega)]
  | succ n ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [Nat.choose_succ_succ (n + 1) (k + 1)]
          calc
            (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
                = (n + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
            _ = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) + Nat.choose (n + 1) (k + 1) := by
                  rw [Nat.choose_succ_succ n k]; ring
            _ = (k + 1) * Nat.choose (n + 1) (k + 1) + (k + 1 + 1) * Nat.choose (n + 1) (k + 1 + 1) +
                  Nat.choose (n + 1) (k + 1) := by
                  rw [ih k, ih (k + 1)]
            _ = (k + 1 + 1) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1)) := by ring

private theorem choose_central_step (m : ℕ) :
    ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) / (4 : ℝ) ^ (m + 1) =
      (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m) := by
  have hnat : (m + 1) * Nat.choose (2 * m + 2) (m + 1) = (4 * m + 2) * Nat.choose (2 * m) m := by
    have h1 : (2 * m + 2) * Nat.choose (2 * m + 1) m = (m + 1) * Nat.choose (2 * m + 2) (m + 1) := by
      have := choose_mul_eq (2 * m + 1) m
      linarith
    have h2 : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
      have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
        rw [← Nat.choose_symm (show m ≤ 2 * m + 1 by omega)]; congr 1; omega
      have h3 := choose_mul_eq (2 * m) m
      rw [← hsym] at h3; linarith
    nlinarith
  have hR : ((m + 1 : ℕ) : ℝ) * ((Nat.choose (2 * (m + 1)) (m + 1) : ℕ) : ℝ) =
      ((4 * m + 2 : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]; exact_mod_cast hnat
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2m2 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
  rw [pow_succ, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  push_cast at hR ⊢
  have hmul := congrArg (fun z => z * (2 * (4 : ℝ) ^ m)) hR
  linarith

private theorem wallisVal_even (m : ℕ) :
    wallisVal (2 * m) = (Real.pi / 2) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m) := by
  induction m with
  | zero => simp [wallisVal_zero]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, wallisVal_add_two, ih, ← show 2 * (m + 1) = 2 * m + 2 by omega,
        choose_central_step]
      exact mul_left_comm _ _ _

private theorem wallisVal_odd (m : ℕ) :
    wallisVal (2 * m + 1) * (((2 * m + 1 : ℕ) : ℝ) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m)) = 1 := by
  induction m with
  | zero => simp [wallisVal_one]
  | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, wallisVal_add_two, choose_central_step]
      have hne1 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have hrew :
          ((2 * m + 1 + 1 : ℕ) : ℝ) / ((2 * m + 1 + 2 : ℕ) : ℝ) * wallisVal (2 * m + 1) *
            (((2 * m + 1 + 2 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) *
              (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m))) =
          wallisVal (2 * m + 1) * (((2 * m + 1 : ℕ) : ℝ) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m)) := by
        have h1 : ((2 * m + 1 + 1 : ℕ) : ℝ) = ((2 * m + 2 : ℕ) : ℝ) := by push_cast; ring
        have h2 : ((2 * m + 1 + 2 : ℕ) : ℝ) = ((2 * m + 3 : ℕ) : ℝ) := by push_cast; ring
        rw [h1, h2]
        have hcancel : ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 3 : ℕ) : ℝ) *
            (((2 * m + 3 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ))) =
            ((2 * m + 1 : ℕ) : ℝ) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hne2, mul_div_cancel₀ _ hne1]
        calc
          ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 3 : ℕ) : ℝ) * wallisVal (2 * m + 1) *
              (((2 * m + 3 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) *
                (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m)))
              = wallisVal (2 * m + 1) *
                  (((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 3 : ℕ) : ℝ) *
                    (((2 * m + 3 : ℕ) : ℝ) * (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ))) *
                    (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m)) := by ring
          _ = wallisVal (2 * m + 1) * (((2 * m + 1 : ℕ) : ℝ) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m)) := by
                rw [hcancel]
      rw [hrew, ih]

private theorem syrSumProb_two_mul_eq {m : ℕ} (hm : 1 ≤ m) :
    syrSumProb m (2 * m) = (1 / 2 : ℝ) * (((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m) := by
  unfold syrSumProb
  simp only [show m ≠ 0 by omega, show ¬ (2 * m < m) by omega, ↓reduceIte]
  have hnat : 2 * Nat.choose (2 * m - 1) (m - 1) = Nat.choose (2 * m) m := by
    have h1 := choose_mul_eq (2 * m - 1) (m - 1)
    have h2 : (2 * m - 1) + 1 = 2 * m := by omega
    have h3 : (m - 1) + 1 = m := by omega
    rw [h2, h3] at h1
    have h4 : m * (2 * Nat.choose (2 * m - 1) (m - 1)) = m * Nat.choose (2 * m) m := by linarith
    exact Nat.eq_of_mul_eq_mul_left hm h4
  have hR : 2 * ((Nat.choose (2 * m - 1) (m - 1) : ℕ) : ℝ) = ((Nat.choose (2 * m) m : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hpow : ((1 / 2 : ℝ) ^ (2 * m)) = 1 / (4 : ℝ) ^ m := by
    rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num, one_div_pow]
  rw [hpow, ← hR]; ring

/-- **Exact Antiderivative Wallis Peak Bounds (`syrSumProb_peak_bounds`)**:
For every `m ≥ 1`, `1 / √(4 π (m + 1/2)) ≤ p_{m, 2m} ≤ 1 / √(4 π m)`. -/
theorem syrSumProb_peak_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 / Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) ≤ syrSumProb m (2 * m) ∧
      syrSumProb m (2 * m) ≤ 1 / Real.sqrt (4 * Real.pi * (m : ℝ)) := by
  set c_m : ℝ := ((Nat.choose (2 * m) m : ℕ) : ℝ) / (4 : ℝ) ^ m
  have hc_pos : 0 < c_m := by
    dsimp only [c_m]
    exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
  have h1 : wallisVal (2 * m + 1) ≤ wallisVal (2 * m) := wallisVal_antitone (2 * m)
  have h2 : wallisVal (2 * m) ≤ wallisVal (2 * m - 1) := by
    have := wallisVal_antitone (2 * m - 1)
    rwa [show 2 * m - 1 + 1 = 2 * m by omega] at this
  have hodd_m := wallisVal_odd m
  have heven_m := wallisVal_even m
  have hlo_sq : 1 / (Real.pi * ((m : ℝ) + 1 / 2)) ≤ c_m ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((2 * m + 1 : ℕ) : ℝ) * c_m by positivity)
    rw [hodd_m, heven_m] at hmul
    rw [div_le_iff₀ (by have := Real.pi_pos; positivity)]
    have : (Real.pi / 2) * c_m * (((2 * m + 1 : ℕ) : ℝ) * c_m) = c_m ^ 2 * (Real.pi * ((m : ℝ) + 1 / 2)) := by
      push_cast; ring
    linarith
  have hhi_sq : c_m ^ 2 ≤ 1 / (Real.pi * (m : ℝ)) := by
    have hstep : wallisVal (2 * m + 1) = (((2 * m : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ)) * wallisVal (2 * m - 1) := by
      have h := wallisVal_add_two (2 * m - 1)
      have hrew1 : 2 * m - 1 + 2 = 2 * m + 1 := by omega
      have hrew2 : 2 * m - 1 + 1 = 2 * m := by omega
      rwa [hrew1, hrew2] at h
    have hmul_w : wallisVal (2 * m - 1) * (((2 * m : ℕ) : ℝ) * c_m) = 1 := by
      rw [hstep] at hodd_m
      have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hrew :
          ((2 * m : ℕ) : ℝ) / ((2 * m + 1 : ℕ) : ℝ) * wallisVal (2 * m - 1) * (((2 * m + 1 : ℕ) : ℝ) * c_m) =
            wallisVal (2 * m - 1) * (((2 * m : ℕ) : ℝ) * c_m) := by field_simp [hne]
      rwa [hrew] at hodd_m
    have hmul := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ((2 * m : ℕ) : ℝ) * c_m by positivity)
    rw [hmul_w, heven_m] at hmul
    rw [le_div_iff₀ (by have := Real.pi_pos; positivity)]
    have : (Real.pi / 2) * c_m * (((2 * m : ℕ) : ℝ) * c_m) = c_m ^ 2 * (Real.pi * (m : ℝ)) := by
      push_cast; ring
    linarith
  rw [syrSumProb_two_mul_eq hm]
  constructor
  · have hsq : (1 / Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2))) ^ 2 ≤ ((1 / 2 : ℝ) * c_m) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by have := Real.pi_pos; positivity), mul_pow]
      have : 1 / (4 * Real.pi * ((m : ℝ) + 1 / 2)) = (1 / 4 : ℝ) * (1 / (Real.pi * ((m : ℝ) + 1 / 2))) := by
        have hne1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hne2 : (m : ℝ) + 1 / 2 ≠ 0 := by positivity
        field_simp [hne1, hne2]
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by have := Real.pi_pos; positivity), Real.sqrt_sq (by positivity)] at hrt
  · have hsq : ((1 / 2 : ℝ) * c_m) ^ 2 ≤ (1 / Real.sqrt (4 * Real.pi * (m : ℝ))) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by have := Real.pi_pos; positivity), mul_pow]
      have : 1 / (4 * Real.pi * (m : ℝ)) = (1 / 4 : ℝ) * (1 / (Real.pi * (m : ℝ))) := by
        have hne1 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hne2 : (m : ℝ) ≠ 0 := by positivity
        field_simp [hne1, hne2]
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by have := Real.pi_pos; positivity)] at hrt

/-- Exact adjacent ratio `syrSumProb m (S + 1) / syrSumProb m S = S / (2 * (S + 1 - m))` for `1 ≤ m ≤ S`. -/
theorem syrSumProb_succ_eq {m S : ℕ} (hm : 1 ≤ m) (hS : m ≤ S) :
    syrSumProb m (S + 1) = ((S : ℝ) / (2 * ((S + 1 - m : ℕ) : ℝ))) * syrSumProb m S := by
  unfold syrSumProb
  simp only [show m ≠ 0 by omega, show ¬ (S + 1 < m) by omega, show ¬ (S < m) by omega, ↓reduceIte]
  have hnat : (S + 1 - m) * Nat.choose S (m - 1) = S * Nat.choose (S - 1) (m - 1) := by
    have hsym1 : Nat.choose S (m - 1) = Nat.choose S (S + 1 - m) := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ S)]; congr 1; omega
    have hsym2 : Nat.choose (S - 1) (m - 1) = Nat.choose (S - 1) (S - m) := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ S - 1)]; congr 1; omega
    rw [hsym1, hsym2]
    have h2 := choose_mul_eq (S - 1) (S - m)
    have hr1 : S - 1 + 1 = S := by omega
    have hr2 : S - m + 1 = S + 1 - m := by omega
    rw [hr1, hr2] at h2
    linarith
  have hR : ((S + 1 - m : ℕ) : ℝ) * ((Nat.choose S (m - 1) : ℕ) : ℝ) =
      (S : ℝ) * ((Nat.choose (S - 1) (m - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hne : ((S + 1 - m : ℕ) : ℝ) ≠ 0 := by
    have : 0 < S + 1 - m := by omega
    positivity
  have hsub : S + 1 - 1 = S := by omega
  rw [hsub, pow_succ]
  field_simp [hne]
  have hmul := congrArg (fun z => z * (1 / 2 : ℝ) ^ S) hR
  linarith

/-- Elementary exponential perturbation bound: `|exp y - 1| ≤ 2 * |y|` for `|y| ≤ 1 / 2`. -/
private theorem abs_exp_sub_one_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.exp y - 1| ≤ 2 * |y| := by
  have h := exp_taylor_rem_le 1 y
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, Nat.factorial_one] at h
  have hexp : Real.exp |y| ≤ 2 := by
    have h1 : Real.exp |y| ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr hy
    have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have h4 : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have := mul_le_mul_of_nonneg_right hexp (abs_nonneg y)
  linarith

/-- Uniform Gaussian tail-sum bound on `ℤ`: `∑_{j < M} exp(-j^2 / (8 m)) ≤ 18 √m`. -/
private theorem sum_exp_neg_sq_div_eight_le {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    ∑ j ∈ Finset.range M, Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ)))) ≤ 18 * Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ (m : ℝ) by exact_mod_cast hm)
    rwa [Real.sqrt_sq (by norm_num)] at this
  set J : ℕ := ⌊Real.sqrt (m : ℝ)⌋₊ + 1
  have hsplit : ∑ j ∈ Finset.range M, Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ)))) ≤
      ∑ j ∈ Finset.range J, Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ)))) +
      ∑ j ∈ Finset.Ico J (max J M), Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
    have h1 : ∑ j ∈ Finset.range M, Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ)))) ≤
        ∑ j ∈ Finset.range (max J M), Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ)))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right J M))
        (fun _ _ _ => le_of_lt (Real.exp_pos _))
    rw [← Finset.sum_range_add_sum_Ico _ (le_max_left J M)] at h1
    exact h1
  have hhead : ∑ j ∈ Finset.range J, Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ)))) ≤ 2 * Real.sqrt (m : ℝ) := by
    calc
      ∑ j ∈ Finset.range J, Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ))))
          ≤ ∑ _j ∈ Finset.range J, (1 : ℝ) := Finset.sum_le_sum fun j _ =>
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      _ = (J : ℝ) := by simp
      _ ≤ Real.sqrt (m : ℝ) + 1 := by
            dsimp only [J]; push_cast; linarith [Nat.floor_le (le_of_lt hrt_pos)]
      _ ≤ 2 * Real.sqrt (m : ℝ) := by linarith
  set q : ℝ := Real.exp (-(1 / (8 * Real.sqrt (m : ℝ))))
  have hq0 : 0 ≤ q := le_of_lt (Real.exp_pos _)
  have h1q_ge : 1 / (16 * Real.sqrt (m : ℝ)) ≤ 1 - q := by
    set x : ℝ := 1 / (8 * Real.sqrt (m : ℝ))
    have hx_pos : 0 < x := by positivity
    have hx_le : x ≤ 1 / 8 := by
      dsimp only [x]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hrem := exp_taylor_rem_le 2 (-x)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hrem
    have hexp_le2 : Real.exp x ≤ 2 := by
      have h1 : Real.exp x ≤ Real.exp (1 / 2 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hfac2, abs_neg, abs_of_pos hx_pos] at hrem
    have hsq_le : Real.exp x * x ^ 2 / 2 ≤ x / 2 := by
      have h1 : x ^ 2 ≤ x / 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right hexp_le2 (sq_nonneg x)
      linarith
    have hup := (abs_le.mp hrem).2
    have h16 : 1 / (16 * Real.sqrt (m : ℝ)) = x / 2 := by dsimp only [x]; ring
    dsimp only [q]
    linarith [h16]
  have hq_lt1 : q < 1 := by linarith [show (0 : ℝ) < 1 / (16 * Real.sqrt (m : ℝ)) by positivity]
  have htail : ∑ j ∈ Finset.Ico J (max J M), Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ)))) ≤ 16 * Real.sqrt (m : ℝ) := by
    calc
      ∑ j ∈ Finset.Ico J (max J M), Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ))))
          ≤ ∑ j ∈ Finset.Ico J (max J M), q ^ j := by
            apply Finset.sum_le_sum; intro j hj
            have hj_ge : Real.sqrt (m : ℝ) ≤ (j : ℝ) := by
              have hJ : J ≤ j := (Finset.mem_Ico.mp hj).1
              have hfl := Nat.lt_floor_add_one (Real.sqrt (m : ℝ))
              have : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hJ
              dsimp only [J] at this; push_cast at this; linarith
            have hqj : q ^ j = Real.exp (-((j : ℝ) / (8 * Real.sqrt (m : ℝ)))) := by
              dsimp only [q]; rw [← Real.exp_nat_mul]; congr 1; ring
            rw [hqj]
            apply Real.exp_le_exp.mpr
            have hcmp : (j : ℝ) / (8 * Real.sqrt (m : ℝ)) ≤ (j : ℝ) ^ 2 / (8 * (m : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt (le_of_lt hm_pos)
              have h1 := mul_le_mul_of_nonneg_left hj_ge (show 0 ≤ 8 * (j : ℝ) * Real.sqrt (m : ℝ) by positivity)
              nlinarith
            linarith
      _ ≤ ∑ j ∈ Finset.range (max J M), q ^ j :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
              (fun _ _ _ => pow_nonneg hq0 _)
      _ ≤ 1 / (1 - q) := by
            rw [le_div_iff₀ (sub_pos.mpr hq_lt1)]
            have hg := geom_sum_mul q (max J M)
            have hnn : 0 ≤ q ^ max J M := pow_nonneg hq0 _
            linarith
      _ ≤ 16 * Real.sqrt (m : ℝ) := by
            rw [div_le_iff₀ (sub_pos.mpr hq_lt1)]
            have := mul_le_mul_of_nonneg_left h1q_ge (show 0 ≤ 16 * Real.sqrt (m : ℝ) by positivity)
            have h1 : 16 * Real.sqrt (m : ℝ) * (1 / (16 * Real.sqrt (m : ℝ))) = 1 := by
              field_simp [ne_of_gt hrt_pos]
            linarith
  linarith

/-- Log-ratio approximation for `syrSumProb m (2m + k)` on the central window `|k| ≤ m^(3/5)`. -/
private theorem syrSumProb_log_ratio_approx {m : ℕ} (hm : 10 ^ 12 ≤ m) (k : ℤ) (hk : (|k| : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ)) :
    0 ≤ 2 * (m : ℤ) + k ∧ m ≤ (2 * (m : ℤ) + k).toNat ∧
      |Real.log (syrSumProb m (2 * (m : ℤ) + k).toNat) - Real.log (syrSumProb m (2 * m)) -
          (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))| ≤
        2 * |(k : ℝ)| / (m : ℝ) + 4 * |(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge12 : ((10 ^ 12 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ge : (10000 : ℝ) ≤ (m : ℝ) := by push_cast at hm_ge12; linarith
  have h1_le_m : 1 ≤ m := by omega
  have hm35_le : (m : ℝ) ^ (3 / 5 : ℝ) ≤ (m : ℝ) / 30 := by
    have hpow5 : ((30 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ)) ^ (5 : ℕ) ≤ (m : ℝ) ^ (5 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (3 / 5 : ℝ)) 5, ← Real.rpow_mul (le_of_lt hm_pos)]
      norm_num
      have h3 : (24300000 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by
        have : (10000 : ℝ) ^ (2 : ℕ) = 100000000 := by norm_num
        nlinarith
      have := mul_le_mul_of_nonneg_right h3 (pow_nonneg (le_of_lt hm_pos) 3)
      linarith [show (m : ℝ) ^ (2 : ℕ) * (m : ℝ) ^ (3 : ℕ) = (m : ℝ) ^ (5 : ℕ) by ring]
    have h1 : (30 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ) ≤ (m : ℝ) := by
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (le_of_lt hm_pos) (by norm_num : 5 ≠ 0)
      linarith
    linarith
  have hk_abs_le : |(k : ℝ)| ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by exact_mod_cast hk
  have hk_m30 : |(k : ℝ)| ≤ (m : ℝ) / 30 := le_trans hk_abs_le hm35_le
  have hk_pos_sum : 0 ≤ 2 * (m : ℤ) + k := by
    have : -(m : ℝ) / 30 ≤ (k : ℝ) := by linarith [(abs_le.mp hk_m30).1]
    have hR : (0 : ℝ) ≤ (2 * (m : ℤ) + k : ℝ) := by push_cast; linarith
    exact_mod_cast hR
  set S : ℕ := (2 * (m : ℤ) + k).toNat
  have hS_int : (S : ℤ) = 2 * (m : ℤ) + k := Int.toNat_of_nonneg hk_pos_sum
  have hS_ge_m : m ≤ S := by
    have : ((m : ℤ) : ℝ) ≤ ((S : ℤ) : ℝ) := by rw [hS_int]; push_cast; linarith [(abs_le.mp hk_m30).1]
    exact_mod_cast this
  refine ⟨hk_pos_sum, hS_ge_m, ?_⟩
  have hstep_log : ∀ j : ℤ, |(j : ℝ)| ≤ (m : ℝ) / 20 →
      |Real.log (syrSumProb m (2 * (m : ℤ) + j + 1).toNat) -
          Real.log (syrSumProb m (2 * (m : ℤ) + j).toNat) -
          (-((j : ℝ) + 1 / 2) / (2 * (m : ℝ)))| ≤
        2 / (m : ℝ) + 4 * (|(j : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by
    intro j hj
    have hj_nn : 0 ≤ 2 * (m : ℤ) + j := by
      have : (0 : ℝ) ≤ 2 * (m : ℝ) + (j : ℝ) := by linarith [(abs_le.mp hj).1]
      exact_mod_cast this
    set Sj : ℕ := (2 * (m : ℤ) + j).toNat
    have hSj_int : (Sj : ℤ) = 2 * (m : ℤ) + j := Int.toNat_of_nonneg hj_nn
    have hSj1 : (2 * (m : ℤ) + j + 1).toNat = Sj + 1 := by omega
    have hSj_ge_m : m ≤ Sj := by
      have : (m : ℝ) ≤ (Sj : ℝ) := by
        have : ((Sj : ℤ) : ℝ) = 2 * (m : ℝ) + (j : ℝ) := by rw [hSj_int]; push_cast; rfl
        have : (Sj : ℝ) = 2 * (m : ℝ) + (j : ℝ) := by exact_mod_cast this
        linarith [(abs_le.mp hj).1]
      exact_mod_cast this
    have hp_pos : 0 < syrSumProb m Sj := by
      unfold syrSumProb; simp only [show m ≠ 0 by omega, show ¬ (Sj < m) by omega, ↓reduceIte]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
    have hrat := syrSumProb_succ_eq h1_le_m hSj_ge_m
    have hSj_R : (Sj : ℝ) = 2 * (m : ℝ) + (j : ℝ) := by
      have : ((Sj : ℤ) : ℝ) = 2 * (m : ℝ) + (j : ℝ) := by rw [hSj_int]; push_cast; rfl
      exact_mod_cast this
    have hden_R : ((Sj + 1 - m : ℕ) : ℝ) = (m : ℝ) + (j : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : m ≤ Sj + 1), Nat.cast_add, Nat.cast_one, hSj_R]; ring
    have hrat_eq : (Sj : ℝ) / (2 * ((Sj + 1 - m : ℕ) : ℝ)) =
        (1 + (j : ℝ) / (2 * (m : ℝ))) / (1 + ((j : ℝ) + 1) / (m : ℝ)) := by
      rw [hSj_R, hden_R]
      have h1 : (0 : ℝ) < (m : ℝ) + (j : ℝ) + 1 := by linarith [(abs_le.mp hj).1]
      have h1' : (m : ℝ) + ((j : ℝ) + 1) ≠ 0 := by linarith
      field_simp [ne_of_gt hm_pos, ne_of_gt h1, h1']; ring
    rw [hSj1, hrat, hrat_eq]
    have hx1_abs : |(j : ℝ) / (2 * (m : ℝ))| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * (m : ℝ) by positivity), div_le_iff₀ (by positivity)]
      linarith
    have hx2_abs : |((j : ℝ) + 1) / (m : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos]
      have : |(j : ℝ) + 1| ≤ |(j : ℝ)| + 1 := by simpa using abs_add_le (j : ℝ) 1
      linarith
    have hpos1 : 0 < 1 + (j : ℝ) / (2 * (m : ℝ)) := by linarith [(abs_le.mp hx1_abs).1]
    have hpos2 : 0 < 1 + ((j : ℝ) + 1) / (m : ℝ) := by linarith [(abs_le.mp hx2_abs).1]
    rw [Real.log_mul (ne_of_gt (div_pos hpos1 hpos2)) (ne_of_gt hp_pos),
      Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos2)]
    have hlin_err : ∀ x : ℝ, |x| ≤ 1 / 2 → |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
      intro x hx
      have h1x : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
      have hup : Real.log (1 + x) - x ≤ 0 := by linarith [Real.log_le_sub_one_of_pos h1x]
      have hinv : Real.log (1 / (1 + x)) ≤ 1 / (1 + x) - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [one_div, Real.log_inv, ← one_div] at hinv
      have h2 : 1 / (1 + x) - 1 = -(x / (1 + x)) := by field_simp [ne_of_gt h1x]; ring
      have h3 : x / (1 + x) - x = -(x ^ 2 / (1 + x)) := by field_simp [ne_of_gt h1x]; ring
      have h4 : x ^ 2 / (1 + x) ≤ 2 * x ^ 2 := by
        rw [div_le_iff₀ h1x]; nlinarith [(abs_le.mp hx).1, sq_nonneg x]
      exact abs_le.mpr ⟨by linarith [hinv, h2, h3, h4], by linarith [hup, sq_nonneg x]⟩
    have he1 := hlin_err _ hx1_abs
    have he2 := hlin_err _ hx2_abs
    have hdiff_lin : (j : ℝ) / (2 * (m : ℝ)) - ((j : ℝ) + 1) / (m : ℝ) - (-((j : ℝ) + 1 / 2) / (2 * (m : ℝ))) =
        -(3 / (4 * (m : ℝ))) := by field_simp [ne_of_gt hm_pos]; ring
    have hsq1 : ((j : ℝ) / (2 * (m : ℝ))) ^ 2 ≤ (|(j : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
      have h1 : (j : ℝ) ^ 2 ≤ (|(j : ℝ)| + 1) ^ 2 := by
        rw [← sq_abs (j : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have h2 : (j : ℝ) ^ 2 / (4 * (m : ℝ) ^ 2) ≤ (j : ℝ) ^ 2 / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm_pos) (by nlinarith)
      exact le_trans h2 (div_le_div_of_nonneg_right h1 (sq_nonneg _))
    have hsq2 : (((j : ℝ) + 1) / (m : ℝ)) ^ 2 ≤ (|(j : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by
      rw [div_pow]
      have h1 : ((j : ℝ) + 1) ^ 2 ≤ (|(j : ℝ)| + 1) ^ 2 := by
        rw [← sq_abs ((j : ℝ) + 1)]
        exact pow_le_pow_left₀ (abs_nonneg ((j : ℝ) + 1)) (by simpa using abs_add_le (j : ℝ) 1) 2
      exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
    have hrew_all :
        Real.log (1 + (j : ℝ) / (2 * (m : ℝ))) - Real.log (1 + ((j : ℝ) + 1) / (m : ℝ)) +
          Real.log (syrSumProb m Sj) - Real.log (syrSumProb m Sj) - (-((j : ℝ) + 1 / 2) / (2 * (m : ℝ))) =
        (Real.log (1 + (j : ℝ) / (2 * (m : ℝ))) - (j : ℝ) / (2 * (m : ℝ))) -
        (Real.log (1 + ((j : ℝ) + 1) / (m : ℝ)) - ((j : ℝ) + 1) / (m : ℝ)) +
        ((j : ℝ) / (2 * (m : ℝ)) - ((j : ℝ) + 1) / (m : ℝ) - (-((j : ℝ) + 1 / 2) / (2 * (m : ℝ)))) := by ring
    rw [hrew_all, hdiff_lin]
    have htri1 := abs_add_le
      ((Real.log (1 + (j : ℝ) / (2 * (m : ℝ))) - (j : ℝ) / (2 * (m : ℝ))) -
        (Real.log (1 + ((j : ℝ) + 1) / (m : ℝ)) - ((j : ℝ) + 1) / (m : ℝ)))
      (-(3 / (4 * (m : ℝ))))
    have htri2 := abs_sub
      (Real.log (1 + (j : ℝ) / (2 * (m : ℝ))) - (j : ℝ) / (2 * (m : ℝ)))
      (Real.log (1 + ((j : ℝ) + 1) / (m : ℝ)) - ((j : ℝ) + 1) / (m : ℝ))
    have h34 : |-(3 / (4 * (m : ℝ)))| ≤ 2 / (m : ℝ) := by
      rw [abs_neg, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) hm_pos]; linarith
    have hcomb : 2 * ((|(j : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2) + 2 * ((|(j : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2) =
        4 * (|(j : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by ring
    linarith [htri1, htri2, he1, he2, hsq1, hsq2, h34, hcomb]
  by_cases hk0 : 0 ≤ k
  · set kn : ℕ := k.toNat
    have hkn : (kn : ℤ) = k := Int.toNat_of_nonneg hk0
    have htele : Real.log (syrSumProb m S) - Real.log (syrSumProb m (2 * m)) =
        ∑ r ∈ Finset.range kn,
          (Real.log (syrSumProb m (2 * (m : ℤ) + (r : ℤ) + 1).toNat) -
            Real.log (syrSumProb m (2 * (m : ℤ) + (r : ℤ)).toNat)) := by
      have h := Finset.sum_range_sub (fun r => Real.log (syrSumProb m (2 * (m : ℤ) + (r : ℤ)).toNat)) kn
      have heq1 : (2 * (m : ℤ) + (kn : ℤ)).toNat = S := by rw [hkn]
      have heq0 : (2 * (m : ℤ) + ((0 : ℕ) : ℤ)).toNat = 2 * m := by omega
      rw [heq1, heq0] at h
      rw [← h]; apply Finset.sum_congr rfl; intro r _
      have h1 : 2 * (m : ℤ) + ((r + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + (r : ℤ) + 1 := by push_cast; ring
      rw [h1]
    have hquad : -((k : ℝ) ^ 2 / (4 * (m : ℝ))) =
        ∑ r ∈ Finset.range kn, -((r : ℝ) + 1 / 2) / (2 * (m : ℝ)) := by
      have hsum_r : ∑ r ∈ Finset.range kn, ((r : ℝ) + 1 / 2) = (kn : ℝ) ^ 2 / 2 := by
        clear htele hstep_log hk hk_abs_le hk_m30 hk_pos_sum hS_int hS_ge_m hkn hk0
        induction kn with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      have hrew : ∑ r ∈ Finset.range kn, -((r : ℝ) + 1 / 2) / (2 * (m : ℝ)) =
          -(∑ r ∈ Finset.range kn, ((r : ℝ) + 1 / 2)) / (2 * (m : ℝ)) := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [hrew, hsum_r, show (kn : ℝ) = (k : ℝ) by exact_mod_cast hkn]; ring
    rw [htele, hquad, ← Finset.sum_sub_distrib]
    calc
      |∑ r ∈ Finset.range kn,
          (Real.log (syrSumProb m (2 * (m : ℤ) + (r : ℤ) + 1).toNat) -
            Real.log (syrSumProb m (2 * (m : ℤ) + (r : ℤ)).toNat) -
            -((r : ℝ) + 1 / 2) / (2 * (m : ℝ)))|
          ≤ ∑ r ∈ Finset.range kn,
              |Real.log (syrSumProb m (2 * (m : ℤ) + (r : ℤ) + 1).toNat) -
                Real.log (syrSumProb m (2 * (m : ℤ) + (r : ℤ)).toNat) -
                -((r : ℝ) + 1 / 2) / (2 * (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range kn, (2 / (m : ℝ) + 4 * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2) := by
            apply Finset.sum_le_sum; intro r hr
            have hr_lt : r < kn := Finset.mem_range.mp hr
            have hr_le : |((r : ℤ) : ℝ)| ≤ |(k : ℝ)| := by
              have : (r : ℝ) ≤ (kn : ℝ) := by exact_mod_cast (le_of_lt hr_lt)
              have hkR : (kn : ℝ) = (k : ℝ) := by exact_mod_cast hkn
              push_cast; rw [abs_of_nonneg (by positivity), abs_of_nonneg (by exact_mod_cast hk0)]; linarith
            have hst := hstep_log (r : ℤ) (by linarith)
            have hsq : (|((r : ℤ) : ℝ)| + 1) ^ 2 ≤ (|(k : ℝ)| + 1) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg (m : ℝ))
            have hdiv4 : 4 * (|((r : ℤ) : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 ≤ 4 * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by
              rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
            push_cast at hst hdiv4 ⊢; linarith
      _ = (kn : ℝ) * (2 / (m : ℝ) + 4 * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 2 * |(k : ℝ)| / (m : ℝ) + 4 * |(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by
            rw [show (kn : ℝ) = |(k : ℝ)| by
              rw [abs_of_nonneg (by exact_mod_cast hk0)]; exact_mod_cast hkn]; ring
  · have hk_neg : k < 0 := not_le.mp hk0
    set kn : ℕ := (-k).toNat
    have hkn : (kn : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have htele : Real.log (syrSumProb m (2 * m)) - Real.log (syrSumProb m S) =
        ∑ r ∈ Finset.range kn,
          (Real.log (syrSumProb m (2 * (m : ℤ) + (k + (r : ℤ)) + 1).toNat) -
            Real.log (syrSumProb m (2 * (m : ℤ) + (k + (r : ℤ))).toNat)) := by
      have h := Finset.sum_range_sub (fun r => Real.log (syrSumProb m (2 * (m : ℤ) + (k + (r : ℤ))).toNat)) kn
      have heq1 : (2 * (m : ℤ) + (k + (kn : ℤ))).toNat = 2 * m := by omega
      have heq0 : (2 * (m : ℤ) + (k + ((0 : ℕ) : ℤ))).toNat = S := by
        simp only [Nat.cast_zero, add_zero]; rfl
      rw [heq1, heq0] at h
      rw [← h]; apply Finset.sum_congr rfl; intro r _
      have h1 : 2 * (m : ℤ) + (k + ((r + 1 : ℕ) : ℤ)) = 2 * (m : ℤ) + (k + (r : ℤ)) + 1 := by push_cast; ring
      rw [h1]
    have hquad : (k : ℝ) ^ 2 / (4 * (m : ℝ)) =
        ∑ r ∈ Finset.range kn, -(((k + (r : ℤ) : ℤ) : ℝ) + 1 / 2) / (2 * (m : ℝ)) := by
      have hsum_r : ∑ r ∈ Finset.range kn, (((r : ℝ) - (kn : ℝ)) + 1 / 2) = -((kn : ℝ) ^ 2 / 2) := by
        clear htele hstep_log hk hk_abs_le hk_m30 hk_pos_sum hS_int hS_ge_m hkn hk0 hk_neg
        have h1 : ∑ r ∈ Finset.range kn, ((r : ℝ) + 1 / 2) = (kn : ℝ) ^ 2 / 2 := by
          induction kn with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        have h2 : ∑ r ∈ Finset.range kn, (((r : ℝ) - (kn : ℝ)) + 1 / 2) =
            (∑ r ∈ Finset.range kn, ((r : ℝ) + 1 / 2)) - ∑ _r ∈ Finset.range kn, (kn : ℝ) := by
          rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro r _; ring
        rw [h2, h1]; simp; ring
      have hrew : ∑ r ∈ Finset.range kn, -(((k + (r : ℤ) : ℤ) : ℝ) + 1 / 2) / (2 * (m : ℝ)) =
          -(∑ r ∈ Finset.range kn, (((r : ℝ) - (kn : ℝ)) + 1 / 2)) / (2 * (m : ℝ)) := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
        congr 2; apply Finset.sum_congr rfl; intro r _
        have hkR : (k : ℝ) = -(kn : ℝ) := by
          have : ((kn : ℤ) : ℝ) = -(k : ℝ) := by rw [hkn]; push_cast; rfl
          have : (kn : ℝ) = -(k : ℝ) := by exact_mod_cast this
          linarith
        push_cast; linarith
      rw [hrew, hsum_r]
      have hkR : (kn : ℝ) = -(k : ℝ) := by
        have : ((kn : ℤ) : ℝ) = -(k : ℝ) := by rw [hkn]; push_cast; rfl
        exact_mod_cast this
      rw [hkR]; ring
    have hflip :
        |Real.log (syrSumProb m S) - Real.log (syrSumProb m (2 * m)) - (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))| =
        |Real.log (syrSumProb m (2 * m)) - Real.log (syrSumProb m S) - (k : ℝ) ^ 2 / (4 * (m : ℝ))| := by
      rw [← abs_neg]; congr 1; ring
    rw [hflip, htele, hquad, ← Finset.sum_sub_distrib]
    calc
      |∑ r ∈ Finset.range kn,
          (Real.log (syrSumProb m (2 * (m : ℤ) + (k + (r : ℤ)) + 1).toNat) -
            Real.log (syrSumProb m (2 * (m : ℤ) + (k + (r : ℤ))).toNat) -
            -(((k + (r : ℤ) : ℤ) : ℝ) + 1 / 2) / (2 * (m : ℝ)))|
          ≤ ∑ r ∈ Finset.range kn,
              |Real.log (syrSumProb m (2 * (m : ℤ) + (k + (r : ℤ)) + 1).toNat) -
                Real.log (syrSumProb m (2 * (m : ℤ) + (k + (r : ℤ))).toNat) -
                -(((k + (r : ℤ) : ℤ) : ℝ) + 1 / 2) / (2 * (m : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range kn, (2 / (m : ℝ) + 4 * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2) := by
            apply Finset.sum_le_sum; intro r hr
            have hr_lt : r < kn := Finset.mem_range.mp hr
            have hr_le : |((k + (r : ℤ) : ℤ) : ℝ)| ≤ |(k : ℝ)| := by
              have h1 : k ≤ k + (r : ℤ) := by omega
              have h2 : k + (r : ℤ) ≤ 0 := by omega
              have h1R : (k : ℝ) ≤ ((k + (r : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
              have h2R : ((k + (r : ℤ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2
              rw [abs_of_nonpos h2R, abs_of_neg (by exact_mod_cast hk_neg)]; linarith
            have hst := hstep_log (k + (r : ℤ)) (by linarith)
            have hsq : (|((k + (r : ℤ) : ℤ) : ℝ)| + 1) ^ 2 ≤ (|(k : ℝ)| + 1) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
            have hdiv := div_le_div_of_nonneg_right hsq (sq_nonneg (m : ℝ))
            have hdiv4 : 4 * (|((k + (r : ℤ) : ℤ) : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 ≤ 4 * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by
              rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
            linarith
      _ = (kn : ℝ) * (2 / (m : ℝ) + 4 * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 2 * |(k : ℝ)| / (m : ℝ) + 4 * |(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by
            rw [show (kn : ℝ) = |(k : ℝ)| by
              rw [abs_of_neg (by exact_mod_cast hk_neg)]
              have : ((kn : ℤ) : ℝ) = -(k : ℝ) := by rw [hkn]; push_cast; rfl
              exact_mod_cast this]; ring

/-- Peak comparison `|p_{m, 2m} - (2m)^{-1/2} (2π)^{-1/2}| ≤ (1/(2m)) (2m)^{-1/2}`. -/
private theorem syrSumProb_peak_diff_le {m : ℕ} (hm : 1 ≤ m) :
    |syrSumProb m (2 * m) - (1 / Real.sqrt (2 * (m : ℝ))) * (1 / Real.sqrt (2 * Real.pi))| ≤
      (1 / (2 * (m : ℝ))) * (1 / Real.sqrt (2 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hpb := syrSumProb_peak_bounds hm
  have hrew : (1 / Real.sqrt (2 * (m : ℝ))) * (1 / Real.sqrt (2 * Real.pi)) =
      1 / Real.sqrt (4 * Real.pi * (m : ℝ)) := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul (by positivity)]
    congr 2; ring
  rw [hrew]
  have hdiff_le :
      1 / Real.sqrt (4 * Real.pi * (m : ℝ)) - 1 / Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) ≤
        (1 / (2 * (m : ℝ))) * (1 / Real.sqrt (2 * (m : ℝ))) := by
    have hpos1 : 0 < Real.sqrt (4 * Real.pi * (m : ℝ)) := Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
    have hpos2 : 0 < Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) := Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity)
    have hsub : 1 / Real.sqrt (4 * Real.pi * (m : ℝ)) - 1 / Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) =
        (Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) - Real.sqrt (4 * Real.pi * (m : ℝ))) /
          (Real.sqrt (4 * Real.pi * (m : ℝ)) * Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2))) := by
      field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
    have hden : Real.sqrt (4 * Real.pi * (m : ℝ)) ≤ Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) :=
      Real.sqrt_le_sqrt (by have := Real.pi_pos; nlinarith)
    have hconj : Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) - Real.sqrt (4 * Real.pi * (m : ℝ)) ≤
        (2 * Real.pi) / (2 * Real.sqrt (4 * Real.pi * (m : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) - Real.sqrt (4 * Real.pi * (m : ℝ))) *
          (Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (4 * Real.pi * (m : ℝ))) = 2 * Real.pi := by
        have hsq1 := Real.sq_sqrt (show 0 ≤ 4 * Real.pi * ((m : ℝ) + 1 / 2) by have := Real.pi_pos; positivity)
        have hsq2 := Real.sq_sqrt (show 0 ≤ 4 * Real.pi * (m : ℝ) by have := Real.pi_pos; positivity)
        have hdiff_sq :
            (Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) - Real.sqrt (4 * Real.pi * (m : ℝ))) *
              (Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (4 * Real.pi * (m : ℝ))) =
            Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) ^ 2 - Real.sqrt (4 * Real.pi * (m : ℝ)) ^ 2 := by ring
        rw [hdiff_sq, hsq1, hsq2]; ring
      have hmul := mul_le_mul_of_nonneg_left (show 2 * Real.sqrt (4 * Real.pi * (m : ℝ)) ≤
          Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) + Real.sqrt (4 * Real.pi * (m : ℝ)) by linarith)
          (sub_nonneg.mpr hden)
      linarith
    rw [hsub]
    calc
      (Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)) - Real.sqrt (4 * Real.pi * (m : ℝ))) /
          (Real.sqrt (4 * Real.pi * (m : ℝ)) * Real.sqrt (4 * Real.pi * ((m : ℝ) + 1 / 2)))
          ≤ ((2 * Real.pi) / (2 * Real.sqrt (4 * Real.pi * (m : ℝ)))) /
              (Real.sqrt (4 * Real.pi * (m : ℝ)) * Real.sqrt (4 * Real.pi * (m : ℝ))) :=
            div_le_div₀ (by have := Real.pi_pos; positivity) hconj (by positivity)
              (mul_le_mul_of_nonneg_left hden (le_of_lt hpos1))
      _ = (2 * Real.pi) / (2 * (4 * Real.pi * (m : ℝ)) * Real.sqrt (4 * Real.pi * (m : ℝ))) := by
            rw [Real.mul_self_sqrt (by have := Real.pi_pos; positivity)]; ring
      _ = (1 / (4 * (m : ℝ))) * (1 / Real.sqrt (4 * Real.pi * (m : ℝ))) := by
            field_simp [ne_of_gt Real.pi_pos, ne_of_gt hm_pos, ne_of_gt hpos1]
      _ ≤ (1 / (2 * (m : ℝ))) * (1 / Real.sqrt (2 * (m : ℝ))) := by
            have hrt : Real.sqrt (2 * (m : ℝ)) ≤ Real.sqrt (4 * Real.pi * (m : ℝ)) :=
              Real.sqrt_le_sqrt (by
                have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4 * Real.pi by linarith [pi_gt_three_clt]) (le_of_lt hm_pos)
                linarith)
            have hinv1 : 1 / Real.sqrt (4 * Real.pi * (m : ℝ)) ≤ 1 / Real.sqrt (2 * (m : ℝ)) :=
              one_div_le_one_div_of_le hrt2m_pos hrt
            have hinv2 : 1 / (4 * (m : ℝ)) ≤ 1 / (2 * (m : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) (by linarith)
            exact mul_le_mul hinv2 hinv1 (by positivity) (by positivity)
  have hnn_rhs : 0 ≤ (1 / (2 * (m : ℝ))) * (1 / Real.sqrt (2 * (m : ℝ))) := by positivity
  exact abs_le.mpr ⟨by linarith only [hpb.1, hdiff_le], by linarith only [hpb.2, hnn_rhs]⟩

/-- Local Negative-Binomial Gaussian approximation on the central window `|k| ≤ ⌊m^(3/5)⌋₊`! -/
private theorem syrSumProb_local_clt :
    ∃ (m₀ : ℕ) (C_loc : ℝ), 100 ≤ m₀ ∧ 0 < C_loc ∧
      ∀ {m : ℕ}, m₀ ≤ m → ∀ k : ℤ, (|k| : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) →
        |syrSumProb m (2 * (m : ℤ) + k).toNat -
          (1 / Real.sqrt (2 * (m : ℝ))) * gaussianPDF ((k : ℝ) / Real.sqrt (2 * (m : ℝ)))| ≤
        (C_loc / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
          Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
  refine ⟨10 ^ 12, 4000, by norm_num, by norm_num, fun {m} hm k hk => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm_ge12 : ((10 ^ 12 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_ge : (10000 : ℝ) ≤ (m : ℝ) := by push_cast at hm_ge12; linarith
  have h1_le_m : 1 ≤ m := by omega
  have hk_abs_le : |(k : ℝ)| ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by exact_mod_cast hk
  obtain ⟨hk_pos_sum, hS_ge_m, hlog_ratio⟩ := syrSumProb_log_ratio_approx hm k hk
  set S : ℕ := (2 * (m : ℤ) + k).toNat
  -- Convert log-ratio bound into multiplicative local CLT bound!
  set u : ℝ := (k : ℝ) / Real.sqrt (2 * (m : ℝ))
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hu_sq : u ^ 2 / 2 = (k : ℝ) ^ 2 / (4 * (m : ℝ)) := by
    dsimp only [u]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  have hErr_le : 2 * |(k : ℝ)| / (m : ℝ) + 4 * |(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 ≤
      (48 * (1 + |u| ^ 3)) / Real.sqrt (m : ℝ) := by
    have hk_eq : |(k : ℝ)| = |u| * Real.sqrt (2 * (m : ℝ)) := by
      dsimp only [u]; rw [abs_div, abs_of_pos hrt2m_pos, div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)]
    have hrt2 : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) := Real.sqrt_mul (by norm_num) _
    have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at this
    have hterm1 : 2 * |(k : ℝ)| / (m : ℝ) ≤ 4 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ) := by
      have hu_le : |u| ≤ 1 + |u| ^ 3 := by
        by_cases h1 : |u| ≤ 1
        · linarith [pow_nonneg (abs_nonneg u) 3]
        · have hge1 : 1 ≤ |u| := le_of_not_ge h1
          have hsq : |u| ≤ |u| ^ 2 := by
            have := mul_le_mul_of_nonneg_right hge1 (abs_nonneg u); linarith [show |u| * |u| = |u| ^ 2 by ring]
          have hcb : |u| ^ 2 ≤ |u| ^ 3 := by
            have := mul_le_mul_of_nonneg_right hge1 (sq_nonneg |u|); linarith [show |u| * |u| ^ 2 = |u| ^ 3 by ring]
          linarith
      rw [hk_eq, hrt2]
      have h1 : 2 * (|u| * (Real.sqrt 2 * Real.sqrt (m : ℝ))) / (m : ℝ) =
          (2 * Real.sqrt 2 * |u|) / Real.sqrt (m : ℝ) := by
        rw [eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hm_pos))]
        field_simp [ne_of_gt hm_pos]
        rw [Real.sq_sqrt (le_of_lt hm_pos)]
      rw [h1]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hmul := mul_le_mul_of_nonneg_right hrt2_le2 (abs_nonneg u)
      linarith [hu_le]
    have hterm2 : 4 * |(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 ≤ 44 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ) := by
      have hsq : (|(k : ℝ)| + 1) ^ 2 ≤ 2 * |(k : ℝ)| ^ 2 + 2 := by
        linarith [sq_nonneg (|(k : ℝ)| - 1)]
      have hcube : |(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2 ≤ 2 * |(k : ℝ)| ^ 3 + 2 * |(k : ℝ)| := by
        have := mul_le_mul_of_nonneg_left hsq (abs_nonneg (k : ℝ)); linarith
      have h1 : |(k : ℝ)| ^ 3 / (m : ℝ) ^ 2 ≤ 3 * |u| ^ 3 / Real.sqrt (m : ℝ) := by
        rw [hk_eq, hrt2, mul_pow, mul_pow]
        have hrt2_cube : Real.sqrt 2 ^ 3 ≤ 3 := by
          have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h3 : Real.sqrt 2 ≤ 3 / 2 := by
            have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 by norm_num)
            rwa [Real.sqrt_sq (by norm_num)] at this
          rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, h2]; linarith
        have hrew : |u| ^ 3 * (Real.sqrt 2 ^ 3 * Real.sqrt (m : ℝ) ^ 3) / (m : ℝ) ^ 2 =
            (Real.sqrt 2 ^ 3 * |u| ^ 3) / Real.sqrt (m : ℝ) := by
          have hmsq2 : (m : ℝ) ^ 2 = Real.sqrt (m : ℝ) ^ 3 * Real.sqrt (m : ℝ) := by
            calc
              (m : ℝ) ^ 2 = (Real.sqrt (m : ℝ) ^ 2) ^ 2 := by rw [Real.sq_sqrt (le_of_lt hm_pos)]
              _ = Real.sqrt (m : ℝ) ^ 3 * Real.sqrt (m : ℝ) := by ring
          rw [eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hm_pos))]
          field_simp [ne_of_gt hm_pos]
          rw [hmsq2]; ring
        rw [hrew]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
        exact mul_le_mul_of_nonneg_right hrt2_cube (pow_nonneg (abs_nonneg u) 3)
      have h2 : |(k : ℝ)| / (m : ℝ) ^ 2 ≤ 2 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ) := by
        have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (m : ℝ) by linarith) (le_of_lt hm_pos)
          linarith [show (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 by ring]
        have ha : |(k : ℝ)| / (m : ℝ) ^ 2 ≤ |(k : ℝ)| / (m : ℝ) :=
          div_le_div_of_nonneg_left (abs_nonneg _) hm_pos hm_le_sq
        have h2a : 2 * |(k : ℝ)| / (m : ℝ) = 2 * (|(k : ℝ)| / (m : ℝ)) := by ring
        have h4a : 4 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ) = 2 * (2 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ)) := by ring
        linarith
      have h3 : 4 * |(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 ≤
          8 * (|(k : ℝ)| ^ 3 / (m : ℝ) ^ 2) + 8 * (|(k : ℝ)| / (m : ℝ) ^ 2) := by
        have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcube (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg (m : ℝ))
        have hr1 : 4 * (|(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2) / (m : ℝ) ^ 2 = 4 * |(k : ℝ)| * (|(k : ℝ)| + 1) ^ 2 / (m : ℝ) ^ 2 := by ring
        have hr2 : 4 * (2 * |(k : ℝ)| ^ 3 + 2 * |(k : ℝ)|) / (m : ℝ) ^ 2 =
            8 * (|(k : ℝ)| ^ 3 / (m : ℝ) ^ 2) + 8 * (|(k : ℝ)| / (m : ℝ) ^ 2) := by ring
        linarith
      have h4 : 8 * (3 * |u| ^ 3 / Real.sqrt (m : ℝ)) + 8 * (2 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ)) =
          (24 * |u| ^ 3 + 16 * (1 + |u| ^ 3)) / Real.sqrt (m : ℝ) := by ring
      have h5 : (24 * |u| ^ 3 + 16 * (1 + |u| ^ 3)) / Real.sqrt (m : ℝ) ≤ 44 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [pow_nonneg (abs_nonneg u) 3]) (Real.sqrt_nonneg _)
      linarith
    have h48 : 4 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ) + 44 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ) =
        48 * (1 + |u| ^ 3) / Real.sqrt (m : ℝ) := by ring
    linarith
  have h_finish :
      |syrSumProb m S - (1 / Real.sqrt (2 * (m : ℝ))) * gaussianPDF u| ≤
        (4000 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
    have hpeak_pos : 0 < syrSumProb m (2 * m) := by
      have := (syrSumProb_peak_bounds h1_le_m).1
      exact lt_of_lt_of_le (div_pos one_pos (Real.sqrt_pos.mpr (by have := Real.pi_pos; positivity))) this
    have hS_pos : 0 < syrSumProb m S := by
      unfold syrSumProb; simp only [show m ≠ 0 by omega, show ¬ (S < m) by omega, ↓reduceIte]
      exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) (by positivity)
    set δ_log : ℝ := Real.log (syrSumProb m S) - Real.log (syrSumProb m (2 * m)) - (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))
    have hS_eq : syrSumProb m S = syrSumProb m (2 * m) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) * Real.exp δ_log := by
      rw [mul_assoc, ← Real.exp_add, show -((k : ℝ) ^ 2 / (4 * (m : ℝ))) + δ_log =
          Real.log (syrSumProb m S) - Real.log (syrSumProb m (2 * m)) by dsimp only [δ_log]; ring,
        Real.exp_sub, Real.exp_log hS_pos, Real.exp_log hpeak_pos]
      field_simp [ne_of_gt hpeak_pos]
    have hpeak_diff := syrSumProb_peak_diff_le h1_le_m
    have hδ_le_half : |δ_log| ≤ 1 / 2 := by
      have hu3 : |u| ^ 3 ≤ (m : ℝ) ^ (3 / 10 : ℝ) := by
        have h1 : |u| ≤ (m : ℝ) ^ (1 / 10 : ℝ) := by
          dsimp only [u]; rw [abs_div, abs_of_pos hrt2m_pos, div_le_iff₀ hrt2m_pos]
          have hrtm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
          have hpow : (m : ℝ) ^ (3 / 5 : ℝ) = (m : ℝ) ^ (1 / 10 : ℝ) * Real.sqrt (m : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; norm_num
          have := mul_le_mul_of_nonneg_left hrtm_le (show 0 ≤ (m : ℝ) ^ (1 / 10 : ℝ) by positivity)
          linarith
        have h2 := pow_le_pow_left₀ (abs_nonneg u) h1 3
        rw [← Real.rpow_natCast ((m : ℝ) ^ (1 / 10 : ℝ)) 3, ← Real.rpow_mul (le_of_lt hm_pos)] at h2
        norm_num at h2; exact h2
      have hm15_ge : (200 : ℝ) ≤ (m : ℝ) ^ (1 / 5 : ℝ) := by
        have hpow5 : (200 : ℝ) ^ (5 : ℕ) ≤ (m : ℝ) := by
          push_cast at hm_ge12; norm_num; linarith
        have hq := Real.rpow_le_rpow (by positivity) hpow5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_natCast 200 5, ← Real.rpow_mul (by norm_num)] at hq
        norm_num at hq; exact hq
      have h1_le_m310 : (1 : ℝ) ≤ (m : ℝ) ^ (3 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      have hfrac : (48 * (1 + |u| ^ 3)) / Real.sqrt (m : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hm_pos)]
        have hprod : (m : ℝ) ^ (3 / 10 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) = Real.sqrt (m : ℝ) := by
          rw [← Real.rpow_add hm_pos, Real.sqrt_eq_rpow]; norm_num
        have h200 := mul_le_mul_of_nonneg_left hm15_ge (show 0 ≤ (m : ℝ) ^ (3 / 10 : ℝ) by positivity)
        linarith only [hu3, h1_le_m310, hprod, h200]
      exact le_trans (le_trans hlog_ratio hErr_le) hfrac
    have hexp_δ := abs_exp_sub_one_le hδ_le_half
    have hpoly_exp : (1 + |u| ^ 3) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) ≤
        40 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
      have hsplit : Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) =
          Real.exp (-(u ^ 2 / 4)) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
        rw [← Real.exp_add]; congr 1
        have h2 : u ^ 2 / 4 = (k : ℝ) ^ 2 / (8 * (m : ℝ)) := by
          have : (k : ℝ) ^ 2 / (4 * (m : ℝ)) / 2 = (k : ℝ) ^ 2 / (8 * (m : ℝ)) := by ring
          linarith [hu_sq]
        linarith
      rw [hsplit, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (le_of_lt (Real.exp_pos _))
      have hge : 1 + |u| ^ 3 ≤ 40 * Real.exp (u ^ 2 / 4) := by
        have ht : 0 ≤ u ^ 2 / 4 := by positivity
        have h2 := Real.sum_le_exp_of_nonneg ht 3
        simp [Finset.sum_range_succ, Nat.factorial] at h2
        have hsq_u : |u| ^ 2 = u ^ 2 := sq_abs u
        have hcube : |u| ^ 3 ≤ 1 + u ^ 4 := by
          by_cases h1 : |u| ≤ 1
          · have : |u| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg u) h1
            linarith [pow_nonneg (sq_nonneg u) 2]
          · have hge1 : 1 ≤ |u| := le_of_not_ge h1
            have h34 : |u| ^ 3 ≤ |u| ^ 4 := by
              have := mul_le_mul_of_nonneg_right hge1 (pow_nonneg (abs_nonneg u) 3)
              linarith [show |u| * |u| ^ 3 = |u| ^ 4 by ring]
            have h4 : |u| ^ 4 = u ^ 4 := by rw [show |u| ^ 4 = (|u| ^ 2) ^ 2 by ring, hsq_u]; ring
            linarith
        have h4 : (u ^ 2 / 4) ^ 2 / 2 = u ^ 4 / 32 := by ring
        have hu4 : 0 ≤ u ^ 4 := by positivity
        linarith only [h2, hcube, h4, ht, hu4]
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
      linarith
    -- Triangle inequality: `|p_{2m} e^{-k^2/(4m)} e^{δ} - (2m)^{-1/2} φ(u)| ≤ ...`
    have hpdf_eq : (1 / Real.sqrt (2 * (m : ℝ))) * gaussianPDF u =
        (1 / Real.sqrt (2 * (m : ℝ))) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) := by
      unfold gaussianPDF; rw [hu_sq]; ring
    rw [hS_eq, hpdf_eq]
    have hsplit_diff :
        syrSumProb m (2 * m) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) * Real.exp δ_log -
          1 / Real.sqrt (2 * (m : ℝ)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) =
        (syrSumProb m (2 * m) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))) * (Real.exp δ_log - 1) +
        (syrSumProb m (2 * m) - 1 / Real.sqrt (2 * (m : ℝ)) * (1 / Real.sqrt (2 * Real.pi))) *
          Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) := by ring
    rw [hsplit_diff]
    have htri := abs_add_le
      ((syrSumProb m (2 * m) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))) * (Real.exp δ_log - 1))
      ((syrSumProb m (2 * m) - 1 / Real.sqrt (2 * (m : ℝ)) * (1 / Real.sqrt (2 * Real.pi))) *
        Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))))
    have hpeak_le_rt : syrSumProb m (2 * m) ≤ 1 / Real.sqrt (2 * (m : ℝ)) := by
      have hpb := (syrSumProb_peak_bounds h1_le_m).2
      have hrt : Real.sqrt (2 * (m : ℝ)) ≤ Real.sqrt (4 * Real.pi * (m : ℝ)) :=
        Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 4 * Real.pi by linarith [pi_gt_three_clt]) (le_of_lt hm_pos)
          linarith)
      exact le_trans hpb (one_div_le_one_div_of_le hrt2m_pos hrt)
    have ht1 : |(syrSumProb m (2 * m) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))) * (Real.exp δ_log - 1)| ≤
        (3900 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
      rw [abs_mul, abs_of_pos (mul_pos hpeak_pos (Real.exp_pos _))]
      calc
        syrSumProb m (2 * m) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) * |Real.exp δ_log - 1|
            ≤ (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) *
                (2 * ((48 * (1 + |u| ^ 3)) / Real.sqrt (m : ℝ))) := by
              have h1 := mul_le_mul_of_nonneg_right hpeak_le_rt (le_of_lt (Real.exp_pos (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))))
              have hδ_le : |δ_log| ≤ (48 * (1 + |u| ^ 3)) / Real.sqrt (m : ℝ) := le_trans hlog_ratio hErr_le
              have h2 : |Real.exp δ_log - 1| ≤ 2 * ((48 * (1 + |u| ^ 3)) / Real.sqrt (m : ℝ)) := by
                linarith only [hexp_δ, hδ_le]
              exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = (96 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
              ((1 + |u| ^ 3) * Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))) := by ring
        _ ≤ (96 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
              (40 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) :=
              mul_le_mul_of_nonneg_left hpoly_exp (by positivity)
        _ ≤ (3900 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
              Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
              have hnn : 0 ≤ (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
                  Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by positivity
              have hrew1 : (96 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
                  (40 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) =
                  3840 * ((1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
                    Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) := by ring
              have hrew2 : (3900 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
                  Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) =
                  3900 * ((1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
                    Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) := by ring
              linarith only [hnn, hrew1, hrew2]
    have ht2 : |(syrSumProb m (2 * m) - 1 / Real.sqrt (2 * (m : ℝ)) * (1 / Real.sqrt (2 * Real.pi))) *
          Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))| ≤
        (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_cmp : Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ)))) ≤ Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
        apply Real.exp_le_exp.mpr
        have hnn : 0 ≤ (k : ℝ) ^ 2 / (m : ℝ) := by positivity
        have h4 : (k : ℝ) ^ 2 / (4 * (m : ℝ)) = ((k : ℝ) ^ 2 / (m : ℝ)) / 4 := by ring
        have h8 : (k : ℝ) ^ 2 / (8 * (m : ℝ)) = ((k : ℝ) ^ 2 / (m : ℝ)) / 8 := by ring
        linarith
      have hm_inv : 1 / (2 * (m : ℝ)) ≤ 1 / Real.sqrt (m : ℝ) := by
        apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr hm_pos)
        have : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
          have h1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
            have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ (m : ℝ) by linarith)
            rwa [Real.sqrt_sq (by norm_num)] at this
          have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (m : ℝ))
          linarith [Real.mul_self_sqrt (le_of_lt hm_pos)]
        linarith
      calc
        |syrSumProb m (2 * m) - 1 / Real.sqrt (2 * (m : ℝ)) * (1 / Real.sqrt (2 * Real.pi))| *
              Real.exp (-((k : ℝ) ^ 2 / (4 * (m : ℝ))))
            ≤ ((1 / (2 * (m : ℝ))) * (1 / Real.sqrt (2 * (m : ℝ)))) *
                Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) :=
              mul_le_mul hpeak_diff hexp_cmp (le_of_lt (Real.exp_pos _)) (by positivity)
        _ ≤ ((1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ)))) *
              Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm_inv (by positivity))
                (le_of_lt (Real.exp_pos _))
    have hnn_fin : 0 ≤ (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) *
        Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by positivity
    have hrew_fin : (3900 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) +
        (1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) =
        3901 * ((1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) := by ring
    have hrew_4000 : (4000 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) =
        4000 * ((1 / Real.sqrt (m : ℝ)) * (1 / Real.sqrt (2 * (m : ℝ))) * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) := by ring
    linarith only [htri, ht1, ht2, hnn_fin, hrew_fin, hrew_4000]
  exact h_finish

/-- **Finite-Interval Negative-Binomial Integral Berry–Esseen (Pre-Normalization)**:
Compares `∑_{k ∈ [k_lo, k_hi]} p_{m, 2m+k}` against `Φ(u_{k_hi}) - Φ(u_{k_lo})` WITHOUT
assuming `Φ(+∞) = 1` (Report S Note 4)! -/
private theorem syrSumProb_interval_berry_esseen :
    ∃ (m₀ : ℕ) (C_int : ℝ), 100 ≤ m₀ ∧ 0 < C_int ∧
      ∀ {m : ℕ}, m₀ ≤ m → ∀ (k_lo k_hi : ℤ),
        k_lo ≤ k_hi → (|k_lo| : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) → (|k_hi| : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) →
        |∑ k ∈ Finset.Icc k_lo k_hi, syrSumProb m (2 * (m : ℤ) + k).toNat -
          (gaussianCDF ((k_hi : ℝ) / Real.sqrt (2 * (m : ℝ))) -
            gaussianCDF ((k_lo : ℝ) / Real.sqrt (2 * (m : ℝ))))| ≤
        C_int / Real.sqrt (m : ℝ) := by
  obtain ⟨m₀, C_loc, hm₀_100, hC_loc_pos, hloc⟩ := syrSumProb_local_clt
  refine ⟨m₀, 40 * C_loc + 400, hm₀_100, by positivity, fun {m} hm k_lo k_hi hle hlo hhi => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1 : 1 ≤ m := by omega
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set Δ : ℝ := 1 / Real.sqrt (2 * (m : ℝ))
  have hΔ_pos : 0 < Δ := div_pos one_pos hrt2m_pos
  have hΔ_le1 : Δ ≤ 1 / 10 := by
    dsimp only [Δ]; rw [div_le_div_iff₀ hrt2m_pos (by norm_num)]
    have hsq : (10 : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
      have : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hm₀_100 hm)
      linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by norm_num)] at hrt
    linarith
  -- Rewrite `Φ(u_{k_hi}) - Φ(u_{k_lo})` as telescoping sum over `k ∈ Finset.Ico k_lo k_hi`.
  have htele :
      gaussianCDF ((k_hi : ℝ) * Δ) - gaussianCDF ((k_lo : ℝ) * Δ) =
        ∑ k ∈ Finset.Ico k_lo k_hi, (gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) := by
    set len : ℕ := (k_hi - k_lo).toNat
    have hlen : (len : ℤ) = k_hi - k_lo := Int.toNat_of_nonneg (by omega)
    have hsum := Finset.sum_range_sub (fun j => gaussianCDF (((k_lo + (j : ℤ) : ℤ) : ℝ) * Δ)) len
    have h1 : k_lo + (len : ℤ) = k_hi := by omega
    rw [h1] at hsum; simp only [Nat.cast_zero, add_zero] at hsum
    rw [← hsum]
    refine Finset.sum_bij (fun j _ => k_lo + (j : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ _ j₂ _ heq; omega
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      exact ⟨(k - k_lo).toNat, by omega, by omega⟩
    · intro j _; congr 2; push_cast; ring
  have hIcc_split :
      ∑ k ∈ Finset.Icc k_lo k_hi, syrSumProb m (2 * (m : ℤ) + k).toNat =
        (∑ k ∈ Finset.Ico k_lo k_hi, syrSumProb m (2 * (m : ℤ) + k).toNat) +
          syrSumProb m (2 * (m : ℤ) + k_hi).toNat := by
    have hunion : Finset.Icc k_lo k_hi = insert k_hi (Finset.Ico k_lo k_hi) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hunion, Finset.sum_insert (by simp), add_comm]
  -- Bound the sum of `exp(-k^2 / (8 m))` over `k ∈ Finset.Ico k_lo k_hi` by `36 * √m`.
  have hgauss_sum :
      ∑ k ∈ Finset.Ico k_lo k_hi, Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) ≤ 36 * Real.sqrt (m : ℝ) := by
    set M : ℕ := max (Int.natAbs k_lo) (Int.natAbs k_hi) + 1
    have hsub : Finset.Ico k_lo k_hi ⊆
        (Finset.range M).image (fun j : ℕ => (j : ℤ)) ∪ (Finset.range M).image (fun j : ℕ => -(j : ℤ)) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [Finset.mem_union]
      by_cases hk0 : 0 ≤ k
      · left; exact Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hk0⟩
      · right; exact Finset.mem_image.mpr ⟨(-k).toNat, Finset.mem_range.mpr (by omega), by omega⟩
    calc
      ∑ k ∈ Finset.Ico k_lo k_hi, Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))
          ≤ ∑ k ∈ (Finset.range M).image (fun j : ℕ => (j : ℤ)) ∪ (Finset.range M).image (fun j : ℕ => -(j : ℤ)),
              Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_of_lt (Real.exp_pos _))
      _ ≤ (∑ k ∈ (Finset.range M).image (fun j : ℕ => (j : ℤ)), Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) +
          (∑ k ∈ (Finset.range M).image (fun j : ℕ => -(j : ℤ)), Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) := by
            have hu := Finset.sum_union_inter
              (s₁ := (Finset.range M).image (fun j : ℕ => (j : ℤ)))
              (s₂ := (Finset.range M).image (fun j : ℕ => -(j : ℤ)))
              (f := fun k : ℤ => Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))))
            have hnn : 0 ≤ ∑ k ∈ (Finset.range M).image (fun j : ℕ => (j : ℤ)) ∩
                (Finset.range M).image (fun j : ℕ => -(j : ℤ)), Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) :=
              Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)
            linarith
      _ = (∑ j ∈ Finset.range M, Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ))))) +
          (∑ j ∈ Finset.range M, Real.exp (-((j : ℝ) ^ 2 / (8 * (m : ℝ))))) := by
            congr 1
            · rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_inj.mp h)]; simp
            · rw [Finset.sum_image (fun _ _ _ _ h => Nat.cast_inj.mp (neg_inj.mp h))]
              apply Finset.sum_congr rfl; intro j _; simp
      _ ≤ 18 * Real.sqrt (m : ℝ) + 18 * Real.sqrt (m : ℝ) :=
            add_le_add (sum_exp_neg_sq_div_eight_le hm1 M) (sum_exp_neg_sq_div_eight_le hm1 M)
      _ = 36 * Real.sqrt (m : ℝ) := by ring
  -- For each `k ∈ Ico k_lo k_hi`, MVT gives `|Φ((k+1)Δ) - Φ(kΔ) - Δ φ(kΔ)| ≤ 12 Δ^2 exp(-k^2/(8m))`.
  have hstep_riem : ∀ k ∈ Finset.Ico k_lo k_hi,
      |(gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) - Δ * gaussianPDF ((k : ℝ) * Δ)| ≤
        12 * Δ ^ 2 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
    intro k _
    have hlt_u : (k : ℝ) * Δ < ((k + 1 : ℤ) : ℝ) * Δ := by push_cast; linarith
    have hmvt1 := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hlt_u
      gaussianCDF_continuous.continuousOn (fun u _ => hasDerivAt_gaussianCDF u)
    rcases hmvt1 with ⟨ξ, hξ, hξ_eq⟩
    have hsub_u : ((k + 1 : ℤ) : ℝ) * Δ - (k : ℝ) * Δ = Δ := by push_cast; ring
    rw [hsub_u] at hξ_eq
    have hΦ_diff : gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ) = Δ * gaussianPDF ξ := by
      rw [hξ_eq, mul_div_cancel₀ _ (ne_of_gt hΔ_pos)]
    rw [hΦ_diff, ← mul_sub, abs_mul, abs_of_pos hΔ_pos]
    have hmvt2 := exists_hasDerivAt_eq_slope gaussianPDF (fun u => -u * gaussianPDF u) hξ.1
      gaussianPDF_continuous.continuousOn (fun u _ => hasDerivAt_gaussianPDF u)
    rcases hmvt2 with ⟨η, hη, hη_eq⟩
    have hpdf_diff : |gaussianPDF ξ - gaussianPDF ((k : ℝ) * Δ)| ≤
        |η * gaussianPDF η| * Δ := by
      have hpos_ξ : 0 < ξ - (k : ℝ) * Δ := sub_pos.mpr hξ.1
      have hξ_le : ξ - (k : ℝ) * Δ ≤ Δ := by linarith [hξ.2, hsub_u]
      have heq : gaussianPDF ξ - gaussianPDF ((k : ℝ) * Δ) = (-η * gaussianPDF η) * (ξ - (k : ℝ) * Δ) := by
        rw [hη_eq, div_mul_cancel₀ _ (ne_of_gt hpos_ξ)]
      rw [heq, abs_mul, neg_mul, abs_neg, abs_of_pos hpos_ξ]
      exact mul_le_mul_of_nonneg_left hξ_le (abs_nonneg _)
    -- Bound `|η * gaussianPDF η| ≤ 12 * exp(-k^2 / (8 m))`!
    have hη_bound : |η * gaussianPDF η| ≤ 12 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
      rw [abs_mul, abs_of_pos (gaussianPDF_pos η)]
      unfold gaussianPDF
      have hinv_le1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
      have hη_sq : (k : ℝ) ^ 2 / (8 * (m : ℝ)) ≤ (3 / 8 : ℝ) * η ^ 2 + 1 := by
        have hdist_η : |η - (k : ℝ) * Δ| ≤ Δ := by
          rw [abs_of_pos (by linarith [hη.1])]
          linarith [hη.2, hξ.2, hsub_u]
        have htri : |(k : ℝ) * Δ| ≤ |η| + Δ := by
          have h1 := abs_add_le η ((k : ℝ) * Δ - η)
          rw [show η + ((k : ℝ) * Δ - η) = (k : ℝ) * Δ by ring, abs_sub_comm] at h1
          linarith
        have hsq_u : ((k : ℝ) * Δ) ^ 2 = (k : ℝ) ^ 2 / (2 * (m : ℝ)) := by
          dsimp only [Δ]; rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity)]; ring
        have hsq_le : ((k : ℝ) * Δ) ^ 2 ≤ (3 / 2 : ℝ) * η ^ 2 + 3 * Δ ^ 2 := by
          have h1 : |(k : ℝ) * Δ| ^ 2 ≤ (|η| + Δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) htri 2
          rw [sq_abs] at h1
          have h2 : (|η| + Δ) ^ 2 ≤ (3 / 2 : ℝ) * |η| ^ 2 + 3 * Δ ^ 2 := by
            linarith [sq_nonneg (|η| - 2 * Δ)]
          rw [sq_abs] at h2; linarith
        have hΔ2 : Δ ^ 2 ≤ 1 := by
          have := mul_le_mul hΔ_le1 hΔ_le1 (le_of_lt hΔ_pos) (by norm_num)
          linarith [show Δ * Δ = Δ ^ 2 by ring]
        have h8 : (k : ℝ) ^ 2 / (8 * (m : ℝ)) = ((k : ℝ) ^ 2 / (2 * (m : ℝ))) / 4 := by ring
        linarith
      have hlin_exp : |η| * Real.exp (-(η ^ 2 / 8)) ≤ 4 := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
        have h1 := Real.add_one_le_exp (η ^ 2 / 8)
        have h2 : |η| ≤ 1 + η ^ 2 / 2 := by
          have hsq : (|η| - 1) ^ 2 = η ^ 2 - 2 * |η| + 1 := by ring_nf; rw [sq_abs]
          linarith [sq_nonneg (|η| - 1)]
        linarith
      have hexp_split : Real.exp (-(η ^ 2 / 2)) = Real.exp (-(η ^ 2 / 8)) * Real.exp (-((3 / 8 : ℝ) * η ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_k : Real.exp (-((3 / 8 : ℝ) * η ^ 2)) ≤ Real.exp 1 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      calc
        |η| * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(η ^ 2 / 2)))
            ≤ |η| * Real.exp (-(η ^ 2 / 2)) := by
              have h1 := mul_le_mul_of_nonneg_right hinv_le1 (le_of_lt (Real.exp_pos (-(η ^ 2 / 2))))
              rw [one_mul] at h1
              exact mul_le_mul_of_nonneg_left h1 (abs_nonneg η)
        _ = (|η| * Real.exp (-(η ^ 2 / 8))) * Real.exp (-((3 / 8 : ℝ) * η ^ 2)) := by rw [hexp_split]; ring
        _ ≤ 4 * (Real.exp 1 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))) :=
              mul_le_mul hlin_exp hexp_k (le_of_lt (Real.exp_pos _)) (by norm_num)
        _ ≤ 12 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
              have hpos_e := Real.exp_pos (-((k : ℝ) ^ 2 / (8 * (m : ℝ))))
              have := mul_le_mul_of_nonneg_right he1 (le_of_lt hpos_e)
              linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hpdf_diff (mul_le_mul_of_nonneg_right hη_bound (le_of_lt hΔ_pos))) (le_of_lt hΔ_pos)
    linarith [show Δ * (12 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) * Δ) =
      12 * Δ ^ 2 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) by ring]
  -- Combine local CLT + Riemann comparison + single endpoint `p_{m, 2m + k_hi} ≤ 1/√m`!
  have hrw_u : ∀ k : ℤ, (k : ℝ) / Real.sqrt (2 * (m : ℝ)) = (k : ℝ) * Δ := fun k => by
    dsimp only [Δ]; ring
  rw [hrw_u k_hi, hrw_u k_lo, hIcc_split, htele]
  have hsplit_all :
      ((∑ k ∈ Finset.Ico k_lo k_hi, syrSumProb m (2 * (m : ℤ) + k).toNat) + syrSumProb m (2 * (m : ℤ) + k_hi).toNat) -
        ∑ k ∈ Finset.Ico k_lo k_hi, (gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) =
      (∑ k ∈ Finset.Ico k_lo k_hi,
        (syrSumProb m (2 * (m : ℤ) + k).toNat - Δ * gaussianPDF ((k : ℝ) * Δ))) -
      (∑ k ∈ Finset.Ico k_lo k_hi,
        ((gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) - Δ * gaussianPDF ((k : ℝ) * Δ))) +
      syrSumProb m (2 * (m : ℤ) + k_hi).toNat := by
    rw [add_sub_right_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    congr 1; apply Finset.sum_congr rfl; intro k _; ring
  rw [hsplit_all]
  have hsum1 :
      |∑ k ∈ Finset.Ico k_lo k_hi, (syrSumProb m (2 * (m : ℤ) + k).toNat - Δ * gaussianPDF ((k : ℝ) * Δ))| ≤
        36 * C_loc / Real.sqrt (m : ℝ) := by
    calc
      |∑ k ∈ Finset.Ico k_lo k_hi, (syrSumProb m (2 * (m : ℤ) + k).toNat - Δ * gaussianPDF ((k : ℝ) * Δ))|
          ≤ ∑ k ∈ Finset.Ico k_lo k_hi, |syrSumProb m (2 * (m : ℤ) + k).toNat - Δ * gaussianPDF ((k : ℝ) * Δ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico k_lo k_hi, (C_loc / Real.sqrt (m : ℝ)) * Δ * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
            apply Finset.sum_le_sum; intro k hk
            have hk_I : k_lo ≤ k ∧ k < k_hi := Finset.mem_Ico.mp hk
            have hk_abs : (|k| : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
              have h1 : (k_lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_I.1
              have h2 : (k : ℝ) ≤ (k_hi : ℝ) := by exact_mod_cast (le_of_lt hk_I.2)
              have ha1 : |(k_lo : ℝ)| ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by exact_mod_cast hlo
              have ha2 : |(k_hi : ℝ)| ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by exact_mod_cast hhi
              have : |(k : ℝ)| ≤ (m : ℝ) ^ (3 / 5 : ℝ) := abs_le.mpr ⟨by linarith [(abs_le.mp ha1).1], by linarith [(abs_le.mp ha2).2]⟩
              exact_mod_cast this
            have hl := hloc hm k hk_abs
            rwa [hrw_u k] at hl
      _ = ((C_loc / Real.sqrt (m : ℝ)) * Δ) * ∑ k ∈ Finset.Ico k_lo k_hi, Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
            rw [← Finset.mul_sum]
      _ ≤ ((C_loc / Real.sqrt (m : ℝ)) * Δ) * (36 * Real.sqrt (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hgauss_sum (by positivity)
      _ ≤ 36 * C_loc / Real.sqrt (m : ℝ) := by
            have hΔ_rt : Δ * Real.sqrt (m : ℝ) ≤ 1 := by
              dsimp only [Δ]; rw [one_div_mul_eq_div, div_le_one hrt2m_pos]; exact Real.sqrt_le_sqrt (by linarith)
            have hrew : (C_loc / Real.sqrt (m : ℝ)) * Δ * (36 * Real.sqrt (m : ℝ)) =
                (36 * C_loc / Real.sqrt (m : ℝ)) * (Δ * Real.sqrt (m : ℝ)) := by ring
            rw [hrew]
            have := mul_le_mul_of_nonneg_left hΔ_rt (show 0 ≤ 36 * C_loc / Real.sqrt (m : ℝ) by positivity)
            linarith
  have hsum2 :
      |∑ k ∈ Finset.Ico k_lo k_hi,
        ((gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) - Δ * gaussianPDF ((k : ℝ) * Δ))| ≤
        360 / Real.sqrt (m : ℝ) := by
    calc
      |∑ k ∈ Finset.Ico k_lo k_hi,
          ((gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) - Δ * gaussianPDF ((k : ℝ) * Δ))|
          ≤ ∑ k ∈ Finset.Ico k_lo k_hi,
              |(gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) - Δ * gaussianPDF ((k : ℝ) * Δ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Ico k_lo k_hi, 12 * Δ ^ 2 * Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) :=
            Finset.sum_le_sum hstep_riem
      _ = (12 * Δ ^ 2) * ∑ k ∈ Finset.Ico k_lo k_hi, Real.exp (-((k : ℝ) ^ 2 / (8 * (m : ℝ)))) := by
            rw [← Finset.mul_sum]
      _ ≤ (12 * Δ ^ 2) * (36 * Real.sqrt (m : ℝ)) := mul_le_mul_of_nonneg_left hgauss_sum (by positivity)
      _ ≤ 360 / Real.sqrt (m : ℝ) := by
            have hΔ2 : Δ ^ 2 = 1 / (2 * (m : ℝ)) := by
              dsimp only [Δ]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
            rw [hΔ2]
            have hrew : 12 * (1 / (2 * (m : ℝ))) * (36 * Real.sqrt (m : ℝ)) = 216 / Real.sqrt (m : ℝ) := by
              rw [eq_div_iff (ne_of_gt hrtm_pos)]
              field_simp [ne_of_gt hm_pos]
              have hsq := Real.sq_sqrt (le_of_lt hm_pos)
              nlinarith
            have h216 : 216 / Real.sqrt (m : ℝ) ≤ 360 / Real.sqrt (m : ℝ) :=
              div_le_div_of_nonneg_right (by norm_num) (le_of_lt hrtm_pos)
            linarith
  have hend : |syrSumProb m (2 * (m : ℤ) + k_hi).toNat| ≤ 1 / Real.sqrt (m : ℝ) := by
    rw [abs_of_nonneg (syrSumProb_nonneg m _)]; exact syrSumProb_le_inv_sqrt hm1 _
  have htri1 := abs_add_le
    ((∑ k ∈ Finset.Ico k_lo k_hi, (syrSumProb m (2 * (m : ℤ) + k).toNat - Δ * gaussianPDF ((k : ℝ) * Δ))) -
      ∑ k ∈ Finset.Ico k_lo k_hi, ((gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) - Δ * gaussianPDF ((k : ℝ) * Δ)))
    (syrSumProb m (2 * (m : ℤ) + k_hi).toNat)
  have htri2 := abs_sub
    (∑ k ∈ Finset.Ico k_lo k_hi, (syrSumProb m (2 * (m : ℤ) + k).toNat - Δ * gaussianPDF ((k : ℝ) * Δ)))
    (∑ k ∈ Finset.Ico k_lo k_hi, ((gaussianCDF (((k + 1 : ℤ) : ℝ) * Δ) - gaussianCDF ((k : ℝ) * Δ)) - Δ * gaussianPDF ((k : ℝ) * Δ)))
  have hfinal : (36 * C_loc + 361) / Real.sqrt (m : ℝ) ≤ (40 * C_loc + 400) / Real.sqrt (m : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hrtm_pos)
  have hadd_div : 36 * C_loc / Real.sqrt (m : ℝ) + 360 / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) =
      (36 * C_loc + 361) / Real.sqrt (m : ℝ) := by ring
  linarith

/-- **Exact Gaussian Normalization `Φ(+∞) = 1` (Report S Note 4 — Non-Circular!)**:
Deduced directly from `syrSumProb_interval_berry_esseen` + `syrSumProb_two_sided_chernoff` + `gaussianCDF_neg`! -/
theorem tendsto_gaussianCDF_atTop : Filter.Tendsto gaussianCDF Filter.atTop (nhds 1) := by
  obtain ⟨m₀, C_int, hm₀_100, hC_int_pos, hint⟩ := syrSumProb_interval_berry_esseen
  -- Along `u_m = ⌊m^(3/5)⌋₊ / √(2 m) → +∞`, `2 * Φ(u_m) - 1 = Φ(u_m) - Φ(-u_m) → 1`!
  have hseq : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 1 - ε < gaussianCDF T := by
    intro ε hε
    -- Choose `m ≥ m₀` large enough so `C_int / √m < ε / 2` and Chernoff tail `< ε / 2`.
    set m : ℕ := max m₀ (max (⌊(4 * C_int / ε) ^ 2⌋₊ + 1) (⌊(200 * (Real.log (8 / ε) + 1)) ^ 5⌋₊ + 1000))
    have hm_ge : m₀ ≤ m := le_max_left _ _
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    set K : ℕ := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    have hK_le : (|(K : ℤ)| : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
      have : (K : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := Nat.floor_le (by positivity)
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)] using this
    have hK_neg_le : |((-(K : ℤ) : ℤ) : ℝ)| ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
      push_cast; rw [abs_neg]; simpa using hK_le
    have hbi := hint hm_ge (-(K : ℤ)) (K : ℤ) (by omega) hK_neg_le hK_le
    -- Rewrite `Φ(K/√(2m)) - Φ(-K/√(2m)) = 2 * Φ(K/√(2m)) - 1`.
    have hodd_sym : gaussianCDF (((K : ℤ) : ℝ) / Real.sqrt (2 * (m : ℝ))) -
        gaussianCDF (((-(K : ℤ) : ℤ) : ℝ) / Real.sqrt (2 * (m : ℝ))) =
        2 * gaussianCDF ((K : ℝ) / Real.sqrt (2 * (m : ℝ))) - 1 := by
      have h1 : (((-(K : ℤ) : ℤ) : ℝ) / Real.sqrt (2 * (m : ℝ))) = -((K : ℝ) / Real.sqrt (2 * (m : ℝ))) := by
        push_cast; ring
      have h2 : (((K : ℤ) : ℝ) / Real.sqrt (2 * (m : ℝ))) = (K : ℝ) / Real.sqrt (2 * (m : ℝ)) := by push_cast; rfl
      rw [h1, h2, gaussianCDF_neg]; ring
    rw [hodd_sym] at hbi
    -- Lower bound `∑_{k ∈ [-K, K]} p_{m, 2m+k} ≥ 1 - ε / 2` via `syrSumProb_two_sided_chernoff`!
    have hK_ge : (m : ℝ) ^ (3 / 5 : ℝ) - 1 ≤ (K : ℝ) := by
      have := Nat.lt_floor_add_one ((m : ℝ) ^ (3 / 5 : ℝ)); linarith
    have hsum_ge : 1 - ε / 2 ≤ ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), syrSumProb m (2 * (m : ℤ) + k).toNat := by
      have hK_le_2m : K ≤ 2 * m := by
        have h1 : (K : ℝ) ≤ (m : ℝ) := by
          have h2 : (m : ℝ) ^ (3 / 5 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
          rw [Real.rpow_one] at h2; exact le_trans (Nat.floor_le (by positivity)) h2
        have : K ≤ m := by exact_mod_cast h1
        omega
      have hbij : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), syrSumProb m (2 * (m : ℤ) + k).toNat =
          ∑ S ∈ (Finset.range (2 * m + K + 1)).filter (fun S : ℕ => |(S : ℝ) - 2 * (m : ℝ)| ≤ (K : ℝ)),
            syrSumProb m S := by
        refine Finset.sum_bij (fun k _ => (2 * (m : ℤ) + k).toNat) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          have hcast : (((2 * (m : ℤ) + k).toNat : ℕ) : ℝ) = 2 * (m : ℝ) + (k : ℝ) := by
            have : (((2 * (m : ℤ) + k).toNat : ℤ) : ℝ) = 2 * (m : ℝ) + (k : ℝ) := by
              rw [Int.toNat_of_nonneg (by omega)]; push_cast; rfl
            exact_mod_cast this
          rw [hcast, add_sub_cancel_left]
          have h1 : -(K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
          have h2 : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk.2
          exact abs_le.mpr ⟨h1, h2⟩
        · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨_, habs⟩
          have hloS : -(K : ℝ) ≤ (S : ℝ) - 2 * (m : ℝ) := (abs_le.mp habs).1
          have hhiS : (S : ℝ) - 2 * (m : ℝ) ≤ (K : ℝ) := (abs_le.mp habs).2
          have hloZ : -(K : ℤ) ≤ (S : ℤ) - 2 * (m : ℤ) := by exact_mod_cast hloS
          have hhiZ : (S : ℤ) - 2 * (m : ℤ) ≤ (K : ℤ) := by exact_mod_cast hhiS
          exact ⟨(S : ℤ) - 2 * (m : ℤ), Finset.mem_Icc.mpr ⟨hloZ, hhiZ⟩, by omega⟩
        · intro k _; rfl
      rw [hbij]
      have hch := syrSumProb_two_sided_chernoff (M := 2 * m + K + 1) hm1 (Nat.cast_nonneg K)
        (by push_cast; linarith)
      have hm1000 : (1000 : ℝ) ≤ (m : ℝ) := by
        have : 1000 ≤ m := le_trans (Nat.le_add_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        exact_mod_cast this
      have hm_15_ge : 200 * (Real.log (8 / ε) + 1) ≤ (m : ℝ) ^ (1 / 5 : ℝ) := by
        have h1 : (200 * (Real.log (8 / ε) + 1)) ^ (5 : ℕ) ≤ (m : ℝ) := by
          have hfl := Nat.lt_floor_add_one ((200 * (Real.log (8 / ε) + 1)) ^ (5 : ℕ))
          have hnat : ⌊(200 * (Real.log (8 / ε) + 1)) ^ (5 : ℕ)⌋₊ + 1 ≤ m := by
            dsimp only [m]; omega
          have hR : ((⌊(200 * (Real.log (8 / ε) + 1)) ^ (5 : ℕ)⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
          push_cast at hR; linarith
        by_cases hlog_pos : 0 ≤ Real.log (8 / ε) + 1
        · have hq := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one] at hq
          exact hq
        · have : 200 * (Real.log (8 / ε) + 1) ≤ 0 := by linarith
          linarith [Real.rpow_pos_of_pos hm_pos (1 / 5 : ℝ)]
      have hK_half : (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ) ≤ (K : ℝ) := by
        have h2 : (2 : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
          have hsq : (2 : ℝ) ^ (5 : ℕ) ≤ (m : ℝ) ^ (3 : ℕ) := by
            have : (2 : ℝ) ^ (5 : ℕ) = 32 := by norm_num
            have hm3 : (1000 : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) hm1000 3
            norm_num at hm3; linarith
          have hq := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 5)
          rw [← Real.rpow_natCast 2 5, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (le_of_lt hm_pos)] at hq
          norm_num at hq; exact hq
        linarith
      have hlog_bd : Real.log (8 / ε) ≤ (K : ℝ) ^ 2 / (12 * (m : ℝ)) ∧ Real.log (8 / ε) ≤ (K : ℝ) / 6 := by
        have hKsq : (1 / 48 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (K : ℝ) ^ 2 / (12 * (m : ℝ)) := by
          have hsq := pow_le_pow_left₀ (by positivity) hK_half 2
          rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hm_pos)] at hsq
          norm_num at hsq
          rw [le_div_iff₀ (by positivity)]
          have hprod : (m : ℝ) ^ (1 / 5 : ℝ) * (m : ℝ) = (m : ℝ) ^ (6 / 5 : ℝ) := by
            rw [← Real.rpow_add_one (ne_of_gt hm_pos)]; norm_num
          linarith
        have hK6 : (1 / 12 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (K : ℝ) / 6 := by
          have hge : (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          linarith
        have hm15_pos : 0 ≤ (m : ℝ) ^ (1 / 5 : ℝ) := by positivity
        by_cases hlog0 : 0 ≤ Real.log (8 / ε)
        · constructor <;> linarith
        · constructor <;> linarith
      have hexp1 : Real.exp (-((K : ℝ) ^ 2 / (12 * (m : ℝ)))) ≤ ε / 8 := by
        have h := Real.exp_le_exp.mpr (show -((K : ℝ) ^ 2 / (12 * (m : ℝ))) ≤ -Real.log (8 / ε) by linarith [hlog_bd.1])
        rwa [Real.exp_neg (Real.log (8 / ε)), Real.exp_log (by positivity), inv_div] at h
      have hexp2 : Real.exp (-((K : ℝ) / 6)) ≤ ε / 8 := by
        have h := Real.exp_le_exp.mpr (show -((K : ℝ) / 6) ≤ -Real.log (8 / ε) by linarith [hlog_bd.2])
        rwa [Real.exp_neg (Real.log (8 / ε)), Real.exp_log (by positivity), inv_div] at h
      linarith
    have hC_lt : C_int / Real.sqrt (m : ℝ) < ε / 2 := by
      have hm_C : (4 * C_int / ε) ^ 2 < (m : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((4 * C_int / ε) ^ 2)
        have hnat : ⌊(4 * C_int / ε) ^ 2⌋₊ + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
        have hR : ((⌊(4 * C_int / ε) ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith
      have hrt : 4 * C_int / ε < Real.sqrt (m : ℝ) := by
        have := Real.sqrt_lt_sqrt (by positivity) hm_C
        rwa [Real.sqrt_sq (by positivity)] at this
      rw [div_lt_iff₀ hrtm_pos]
      have := (div_lt_iff₀ hε).mp hrt
      linarith
    refine ⟨(K : ℝ) / Real.sqrt (2 * (m : ℝ)), ?_⟩
    linarith [(abs_le.mp hbi).2]
  -- Also `gaussianCDF t ≤ 1` for EVERY `t : ℝ` (since `gaussianCDF t - gaussianCDF (-t) ≤ 1` from `syrSumProb_interval_berry_esseen`?
  -- Wait: if `gaussianCDF T > 1`, then by `gaussianCDF_strictMono`, `2 * gaussianCDF (K/√(2m)) - 1 ≥ 2 * gaussianCDF T - 1 > 1`, contradicting `∑ p ≤ 1 + C_int/√m → 1`!).
  have hle_one : ∀ t : ℝ, gaussianCDF t ≤ 1 := by
    intro t
    by_contra hgt; push Not at hgt
    set δ : ℝ := gaussianCDF t - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hgt
    -- Pick `m ≥ m₀` so `K / √(2m) ≥ t` and `C_int / √m < δ`!
    set m : ℕ := max m₀ (max (⌊(2 * C_int / δ) ^ 2⌋₊ + 1) (⌊(2 * (|t| + 2)) ^ 10⌋₊ + 1000))
    have hm_ge : m₀ ≤ m := le_max_left _ _
    have hm1 : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    set K : ℕ := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    have hK_le : (|(K : ℤ)| : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
      simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)] using Nat.floor_le (show 0 ≤ (m : ℝ) ^ (3 / 5 : ℝ) by positivity)
    have hbi := hint hm_ge (-(K : ℤ)) (K : ℤ) (by omega) (by simpa using hK_le) hK_le
    have hodd_sym : gaussianCDF (((K : ℤ) : ℝ) / Real.sqrt (2 * (m : ℝ))) -
        gaussianCDF (((-(K : ℤ) : ℤ) : ℝ) / Real.sqrt (2 * (m : ℝ))) =
        2 * gaussianCDF ((K : ℝ) / Real.sqrt (2 * (m : ℝ))) - 1 := by
      have h1 : (((-(K : ℤ) : ℤ) : ℝ) / Real.sqrt (2 * (m : ℝ))) = -((K : ℝ) / Real.sqrt (2 * (m : ℝ))) := by
        push_cast; ring
      have h2 : (((K : ℤ) : ℝ) / Real.sqrt (2 * (m : ℝ))) = (K : ℝ) / Real.sqrt (2 * (m : ℝ)) := by push_cast; rfl
      rw [h1, h2, gaussianCDF_neg]; ring
    rw [hodd_sym] at hbi
    have hK_ge_t : t ≤ (K : ℝ) / Real.sqrt (2 * (m : ℝ)) := by
      have hm10 : (2 * (|t| + 2)) ^ (10 : ℕ) ≤ (m : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((2 * (|t| + 2)) ^ (10 : ℕ))
        have hnat : ⌊(2 * (|t| + 2)) ^ (10 : ℕ)⌋₊ + 1 ≤ m := by
          dsimp only [m]; omega
        have hR : ((⌊(2 * (|t| + 2)) ^ (10 : ℕ)⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith
      have hm110 : 2 * (|t| + 2) ≤ (m : ℝ) ^ (1 / 10 : ℝ) := by
        have hq := Real.rpow_le_rpow (by positivity) hm10 (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at hq
        exact hq
      rw [le_div_iff₀ hrt2m_pos]
      have hK_ge : (m : ℝ) ^ (3 / 5 : ℝ) - 1 ≤ (K : ℝ) := by linarith [Nat.lt_floor_add_one ((m : ℝ) ^ (3 / 5 : ℝ))]
      have hrt2 : Real.sqrt (2 * (m : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by
          have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
          rwa [Real.sqrt_sq (by norm_num)] at this
        nlinarith [Real.sqrt_nonneg (m : ℝ)]
      have hprod : (m : ℝ) ^ (1 / 10 : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ (3 / 5 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; norm_num
      have h1 : (|t| + 1) * Real.sqrt (2 * (m : ℝ)) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
        have := mul_le_mul_of_nonneg_right (show 2 * (|t| + 1) ≤ (m : ℝ) ^ (1 / 10 : ℝ) by linarith) (le_of_lt hrtm_pos)
        have h2 := mul_le_mul_of_nonneg_left hrt2 (show 0 ≤ |t| + 1 by positivity)
        linarith
      have hrt2_ge1 : (1 : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ 2 * (m : ℝ) by linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1])
        rwa [Real.sqrt_sq (by norm_num)] at this
      have ht_abs : t * Real.sqrt (2 * (m : ℝ)) ≤ |t| * Real.sqrt (2 * (m : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self t) (le_of_lt hrt2m_pos)
      linarith
    have hsum_le1 : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), syrSumProb m (2 * (m : ℤ) + k).toNat ≤ 1 := by
      have hK_le_2m : K ≤ 2 * m := by
        have h1 : (K : ℝ) ≤ (m : ℝ) := by
          have h2 : (m : ℝ) ^ (3 / 5 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1) (by norm_num)
          rw [Real.rpow_one] at h2; exact le_trans (Nat.floor_le (by positivity)) h2
        have : K ≤ m := by exact_mod_cast h1
        omega
      have hsub : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), syrSumProb m (2 * (m : ℤ) + k).toNat ≤
          ∑ S ∈ Finset.range (2 * m + K + 1), syrSumProb m S := by
        have hinj : ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), syrSumProb m (2 * (m : ℤ) + k).toNat =
            ∑ S ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).image (fun k => (2 * (m : ℤ) + k).toNat), syrSumProb m S := by
          rw [Finset.sum_image]
          intro k₁ hk₁ k₂ hk₂ heq
          dsimp only at heq
          simp only [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂; omega
        rw [hinj]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro S hS; rcases Finset.mem_image.mp hS with ⟨k, hk, rfl⟩
          simp only [Finset.mem_Icc] at hk; exact Finset.mem_range.mpr (by omega)
        · intro _ _ _; exact syrSumProb_nonneg m _
      exact le_trans hsub (sum_syrSumProb_le_one m _)
    have hC_lt : C_int / Real.sqrt (m : ℝ) < δ := by
      have hm_C : (2 * C_int / δ) ^ 2 < (m : ℝ) := by
        have hfl := Nat.lt_floor_add_one ((2 * C_int / δ) ^ 2)
        have hnat : ⌊(2 * C_int / δ) ^ 2⌋₊ + 1 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
        have hR : ((⌊(2 * C_int / δ) ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith
      have hrt : 2 * C_int / δ < Real.sqrt (m : ℝ) := by
        have := Real.sqrt_lt_sqrt (by positivity) hm_C
        rwa [Real.sqrt_sq (by positivity)] at this
      rw [div_lt_iff₀ hrtm_pos]
      have := (div_lt_iff₀ hδ_pos).mp hrt
      linarith
    have hmono := gaussianCDF_mono hK_ge_t
    dsimp only [δ] at hC_lt
    linarith [(abs_le.mp hbi).1]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := hseq ε hε
  refine ⟨T, fun x hx => ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := gaussianCDF_mono hx
  have h2 := hle_one x
  exact ⟨by linarith, by linarith⟩

theorem tendsto_gaussianCDF_atBot : Filter.Tendsto gaussianCDF Filter.atBot (nhds 0) := by
  have h1 : Filter.Tendsto (fun t => 1 - gaussianCDF (-t)) Filter.atBot (nhds (1 - 1)) :=
    tendsto_const_nhds.sub (tendsto_gaussianCDF_atTop.comp Filter.tendsto_neg_atBot_atTop)
  have heq : (fun t => 1 - gaussianCDF (-t)) = gaussianCDF := by
    ext t; rw [gaussianCDF_neg]; ring
  rw [heq, sub_self] at h1
  exact h1

theorem gaussianCDF_pos_and_lt_one (t : ℝ) : 0 < gaussianCDF t ∧ gaussianCDF t < 1 := by
  have hle1 : ∀ x : ℝ, gaussianCDF x ≤ 1 := by
    intro x
    have ht := tendsto_gaussianCDF_atTop
    have hev : ∀ᶠ v in Filter.atTop, gaussianCDF x ≤ gaussianCDF v :=
      Filter.eventually_atTop.mpr ⟨x, fun v hv => gaussianCDF_mono hv⟩
    exact ge_of_tendsto ht hev
  constructor
  · have hlt := gaussianCDF_strictMono (show t - 1 < t by linarith)
    have hge0 : 0 ≤ gaussianCDF (t - 1) := by
      have h := hle1 (-(t - 1))
      rw [gaussianCDF_neg] at h; linarith
    linarith
  · have hlt := gaussianCDF_strictMono (show t < t + 1 by linarith)
    linarith [hle1 (t + 1)]

/-- Full upper Gaussian tail bound `1 - Φ(u) ≤ exp(-u^2 / 2)` for all `1 ≤ u` (Report S Note 4). -/
theorem one_sub_gaussianCDF_le {u : ℝ} (hu : 1 ≤ u) :
    1 - gaussianCDF u ≤ Real.exp (-(u ^ 2 / 2)) := by
  have ht : Filter.Tendsto (fun v => gaussianCDF v - gaussianCDF u) Filter.atTop (nhds (1 - gaussianCDF u)) :=
    tendsto_gaussianCDF_atTop.sub tendsto_const_nhds
  have hev : ∀ᶠ v in Filter.atTop, gaussianCDF v - gaussianCDF u ≤ Real.exp (-(u ^ 2 / 2)) :=
    Filter.eventually_atTop.mpr ⟨u, fun v hv => gaussianCDF_sub_le_exp_neg_sq_half hu hv⟩
  exact le_of_tendsto ht hev

/-- Full lower Gaussian tail bound `Φ(-u) ≤ exp(-u^2 / 2)` for all `1 ≤ u`. -/
theorem gaussianCDF_neg_le {u : ℝ} (hu : 1 ≤ u) :
    gaussianCDF (-u) ≤ Real.exp (-(u ^ 2 / 2)) := by
  rw [gaussianCDF_neg]; exact one_sub_gaussianCDF_le hu

/-- **Theorem 6.1 (`syrSumLaw_berry_esseen`) — Elementary Negative-Binomial Berry–Esseen Theorem**:
There exists an explicit constant `C_BE > 0` such that for ALL `m ≥ 1` and ALL `t : ℝ`,
`|syrSumLaw m (· ≤ 2 m + t √(2 m)) - gaussianCDF t| ≤ C_BE / √m`. -/
theorem syrSumLaw_berry_esseen :
    ∃ C_BE : ℝ, 0 < C_BE ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ t : ℝ,
        |syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) - gaussianCDF t| ≤
          C_BE / Real.sqrt (m : ℝ) := by
  obtain ⟨m₀, C_int, hm₀_100, hC_int_pos, hint⟩ := syrSumProb_interval_berry_esseen
  -- Choose `m₁ = max m₀ (4 ^ 10)` so `m^(1/10) ≥ 4` and `m^(3/5) ≤ m / 2`.
  set m₁ : ℕ := max m₀ (4 ^ 10)
  -- Elementary bound `exp(-c * x^(1/5)) ≤ K * x^(-1/2)` (using `e^y ≥ y^3 / 6` for `y ≥ 0`!):
  have hexp_decay : ∀ {c : ℝ}, 0 < c → ∃ K_e : ℝ, 0 < K_e ∧ ∀ x : ℝ, 1 ≤ x →
      Real.exp (-(c * x ^ (1 / 5 : ℝ))) ≤ K_e / Real.sqrt x := by
    intro c hc
    refine ⟨6 / c ^ 3, by positivity, fun x hx => ?_⟩
    have hx_pos : 0 < x := by linarith
    set y : ℝ := c * x ^ (1 / 5 : ℝ)
    have hy_pos : 0 < y := by positivity
    have h3 : y ^ 3 / 6 ≤ Real.exp y := by
      have h := Real.sum_le_exp_of_nonneg (le_of_lt hy_pos) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      have h1 : 0 ≤ y := le_of_lt hy_pos
      have h2 : 0 ≤ y ^ 2 / 2 := by positivity
      linarith
    have hinv : Real.exp (-y) ≤ 6 / y ^ 3 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos y) (by positivity)]
      linarith
    have hy3_ge : c ^ 3 * Real.sqrt x ≤ y ^ 3 := by
      dsimp only [y]; rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 5 : ℝ)) 3, ← Real.rpow_mul (le_of_lt hx_pos)]
      norm_num
      rw [Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)
    calc
      Real.exp (-y) ≤ 6 / y ^ 3 := hinv
      _ ≤ 6 / (c ^ 3 * Real.sqrt x) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hy3_ge
      _ = (6 / c ^ 3) / Real.sqrt x := by ring
  obtain ⟨K_ch, hK_ch_pos, hch_dec⟩ := hexp_decay (c := 1 / 48) (by norm_num)
  obtain ⟨K_g, hK_g_pos, hg_dec⟩ := hexp_decay (c := 1 / 32) (by norm_num)
  set C_BE : ℝ := max (Real.sqrt (m₁ : ℝ)) (C_int + 4 * K_ch + 2 * K_g + 4)
  have hC_BE_pos : 0 < C_BE := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C_BE, hC_BE_pos, fun {m} hm t => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  by_cases hlarge : m₁ ≤ m
  · have hm_m0 : m₀ ≤ m := le_trans (le_max_left _ _) hlarge
    have hm_410 : ((4 ^ 10 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hlarge)
    have hm_10000 : (10000 : ℝ) ≤ (m : ℝ) := by push_cast at hm_410; linarith
    set K : ℕ := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
    have hK_le : (K : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hK_ge : (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ) ≤ (K : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((m : ℝ) ^ (3 / 5 : ℝ))
      have h2 : (2 : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
        have hsq : (2 : ℝ) ^ (5 : ℕ) ≤ (m : ℝ) ^ (3 : ℕ) := by
          have : (2 : ℝ) ^ (5 : ℕ) = 32 := by norm_num
          have hm3 : (10000 : ℝ) ^ (3 : ℕ) ≤ (m : ℝ) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hm_10000 3
          norm_num at hm3; linarith
        have hq := Real.rpow_le_rpow (by positivity) hsq (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [← Real.rpow_natCast 2 5, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (le_of_lt hm_pos)] at hq
        norm_num at hq; exact hq
      linarith
    have hK_le_2m : K ≤ 2 * m := by
      have h1 : (m : ℝ) ^ (3 / 5 : ℝ) ≤ (m : ℝ) := by
        calc
          (m : ℝ) ^ (3 / 5 : ℝ) ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (m : ℝ) := Real.rpow_one _
      have : K ≤ m := by exact_mod_cast (le_trans hK_le h1)
      omega
    set u_K : ℝ := (K : ℝ) / Real.sqrt (2 * (m : ℝ))
    have huK_ge : (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) ≤ u_K := by
      dsimp only [u_K]; rw [le_div_iff₀ hrt2m_pos]
      have hrt2 : Real.sqrt (2 * (m : ℝ)) ≤ 2 * Real.sqrt (m : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 2 ≤ 2 := by
          have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
          rwa [Real.sqrt_sq (by norm_num)] at this
        nlinarith [Real.sqrt_nonneg (m : ℝ)]
      have hprod : (m : ℝ) ^ (1 / 10 : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) ^ (3 / 5 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]; norm_num
      have := mul_le_mul_of_nonneg_left hrt2 (show 0 ≤ (1 / 4 : ℝ) * (m : ℝ) ^ (1 / 10 : ℝ) by positivity)
      linarith
    have huK_ge1 : (1 : ℝ) ≤ u_K := by
      have h1 : (4 : ℝ) ≤ (m : ℝ) ^ (1 / 10 : ℝ) := by
        have hpow : (4 : ℝ) ^ (10 : ℕ) ≤ (m : ℝ) := by
          have : ((4 ^ 10 : ℕ) : ℝ) = (4 : ℝ) ^ (10 : ℕ) := by norm_num
          linarith
        have hq := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
        rw [← Real.rpow_natCast 4 10, ← Real.rpow_mul (by norm_num)] at hq
        norm_num at hq; exact hq
      linarith
    -- Tail bounds for both `syrSumLaw` and `gaussianCDF` outside `[-u_K, u_K]`.
    have hnb_tail :
        syrSumLaw m (fun S => (K : ℝ) < |(S : ℝ) - 2 * (m : ℝ)|) ≤ 4 * K_ch / Real.sqrt (m : ℝ) := by
      have hcompl := syrSumLaw_add_compl m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ (K : ℝ))
      have hmono : syrSumLaw m (fun S => (K : ℝ) < |(S : ℝ) - 2 * (m : ℝ)|) ≤
          syrSumLaw m (fun S => ¬ (|(S : ℝ) - 2 * (m : ℝ)| ≤ (K : ℝ))) :=
        syrSumLaw_mono m fun S h => not_le.mpr h
      have htr_le := syrSumLawTrunc_le_syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ (K : ℝ)) (2 * m + K + 1)
      unfold syrSumLawTrunc at htr_le
      have hch := syrSumProb_two_sided_chernoff (M := 2 * m + K + 1) hm (Nat.cast_nonneg K) (by push_cast; linarith)
      have hKsq : (1 / 48 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (K : ℝ) ^ 2 / (12 * (m : ℝ)) := by
        have hsq := pow_le_pow_left₀ (by positivity) hK_ge 2
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hm_pos)] at hsq
        norm_num at hsq
        rw [le_div_iff₀ (by positivity)]
        have hprod : (m : ℝ) ^ (1 / 5 : ℝ) * (m : ℝ) = (m : ℝ) ^ (6 / 5 : ℝ) := by
          rw [← Real.rpow_add_one (ne_of_gt hm_pos)]; norm_num
        linarith
      have hK6 : (1 / 48 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ (K : ℝ) / 6 := by
        have hge : (m : ℝ) ^ (1 / 5 : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        linarith
      have he1 := le_trans (Real.exp_le_exp.mpr (by linarith : -((K : ℝ) ^ 2 / (12 * (m : ℝ))) ≤ -((1 / 48 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ))))
        (hch_dec (m : ℝ) (by linarith))
      have he2 := le_trans (Real.exp_le_exp.mpr (by linarith : -((K : ℝ) / 6) ≤ -((1 / 48 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ))))
        (hch_dec (m : ℝ) (by linarith))
      have h4K : 2 * (K_ch / Real.sqrt (m : ℝ) + K_ch / Real.sqrt (m : ℝ)) = 4 * K_ch / Real.sqrt (m : ℝ) := by ring
      linarith
    have hg_tail : 1 - gaussianCDF u_K ≤ K_g / Real.sqrt (m : ℝ) ∧ gaussianCDF (-u_K) ≤ K_g / Real.sqrt (m : ℝ) := by
      have hu2 : (1 / 32 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ) ≤ u_K ^ 2 / 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) huK_ge 2
        rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hm_pos)] at hsq
        norm_num at hsq
        linarith
      have he := le_trans (Real.exp_le_exp.mpr (by linarith : -(u_K ^ 2 / 2) ≤ -((1 / 32 : ℝ) * (m : ℝ) ^ (1 / 5 : ℝ))))
        (hg_dec (m : ℝ) (by linarith))
      exact ⟨le_trans (one_sub_gaussianCDF_le huK_ge1) he, le_trans (gaussianCDF_neg_le huK_ge1) he⟩
    -- Now split into 3 regimes for `t`: `t < -u_K`, `u_K < t`, and `-u_K ≤ t ≤ u_K`!
    by_cases ht_lo : t < -u_K
    · have hnb_le : syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) ≤
          syrSumLaw m (fun S => (K : ℝ) < |(S : ℝ) - 2 * (m : ℝ)|) := by
        apply syrSumLaw_mono; intro S hS
        have h1 : t * Real.sqrt (2 * (m : ℝ)) < -(K : ℝ) := by
          have := mul_lt_mul_of_pos_right ht_lo hrt2m_pos
          dsimp only [u_K] at this; rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)] at this; exact this
        rw [abs_of_neg (by linarith)]; linarith
      have hg_le : gaussianCDF t ≤ gaussianCDF (-u_K) := gaussianCDF_mono (le_of_lt ht_lo)
      have hnb0 := syrSumLaw_nonneg m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
      have hg0 := (gaussianCDF_pos_and_lt_one t).1
      have habs : |syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) - gaussianCDF t| ≤
          (4 * K_ch + K_g) / Real.sqrt (m : ℝ) := by
        rw [add_div]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact le_trans habs (div_le_div_of_nonneg_right
        (le_trans (by linarith [hC_int_pos, hK_g_pos]) (le_max_right _ _)) (le_of_lt hrtm_pos))
    · by_cases ht_hi : u_K < t
      · have hnb_compl := syrSumLaw_add_compl m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
        have hnb_gt : syrSumLaw m (fun S => ¬ ((S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))) ≤
            syrSumLaw m (fun S => (K : ℝ) < |(S : ℝ) - 2 * (m : ℝ)|) := by
          apply syrSumLaw_mono; intro S hS
          have hgtS : 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)) < (S : ℝ) := not_le.mp hS
          have h1 : (K : ℝ) < t * Real.sqrt (2 * (m : ℝ)) := by
            have := mul_lt_mul_of_pos_right ht_hi hrt2m_pos
            dsimp only [u_K] at this; rw [div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)] at this; exact this
          rw [abs_of_pos (by linarith)]; linarith
        have hg_ge : gaussianCDF u_K ≤ gaussianCDF t := gaussianCDF_mono (le_of_lt ht_hi)
        have hnb1 := syrSumLaw_le_one m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
        have hg1 := (gaussianCDF_pos_and_lt_one t).2
        have habs : |syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) - gaussianCDF t| ≤
            (4 * K_ch + K_g) / Real.sqrt (m : ℝ) := by
          rw [add_div]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        exact le_trans habs (div_le_div_of_nonneg_right
          (le_trans (by linarith [hC_int_pos, hK_g_pos]) (le_max_right _ _)) (le_of_lt hrtm_pos))
      · -- Central window `-u_K ≤ t ≤ u_K`: apply `hint` on `[-(K : ℤ), k_t]`!
        have ht_ge : -u_K ≤ t := not_lt.mp ht_lo
        have ht_le : t ≤ u_K := not_lt.mp ht_hi
        set k_t : ℤ := ⌊t * Real.sqrt (2 * (m : ℝ))⌋
        have hkt_le_R : (k_t : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ)) := Int.floor_le _
        have hkt_gt_R : t * Real.sqrt (2 * (m : ℝ)) - 1 < (k_t : ℝ) := by linarith [Int.lt_floor_add_one (t * Real.sqrt (2 * (m : ℝ)))]
        have hkt_lo : -(K : ℤ) ≤ k_t := by
          have h1 : -(K : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ)) := by
            have := mul_le_mul_of_nonneg_right ht_ge (le_of_lt hrt2m_pos)
            dsimp only [u_K] at this; rw [neg_mul, div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)] at this; exact this
          exact Int.le_floor.mpr (by push_cast; exact h1)
        have hkt_hi : k_t ≤ (K : ℤ) := by
          have h1 : t * Real.sqrt (2 * (m : ℝ)) ≤ (K : ℝ) := by
            have := mul_le_mul_of_nonneg_right ht_le (le_of_lt hrt2m_pos)
            dsimp only [u_K] at this; rw [div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)] at this; exact this
          have h2 : (k_t : ℝ) ≤ (K : ℝ) := le_trans hkt_le_R h1
          exact_mod_cast h2
        have hkt_abs : (|k_t| : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
          have h1 : |(k_t : ℝ)| ≤ (K : ℝ) := abs_le.mpr ⟨by exact_mod_cast hkt_lo, by exact_mod_cast hkt_hi⟩
          have : |(k_t : ℝ)| ≤ (m : ℝ) ^ (3 / 5 : ℝ) := le_trans h1 hK_le
          exact_mod_cast this
        have hK_neg_abs : |((-(K : ℤ) : ℤ) : ℝ)| ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
          push_cast; rw [abs_neg]; simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) K)] using hK_le
        have hbi := hint hm_m0 (-(K : ℤ)) k_t hkt_lo hK_neg_abs hkt_abs
        -- Compare `syrSumLaw m (S ≤ 2m + t√(2m))` with `∑_{k ∈ [-K, k_t]} p_{m, 2m+k}` (diff is inside left tail `S < 2m - K`)!
        have hlaw_eq :
            |syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) -
              ∑ k ∈ Finset.Icc (-(K : ℤ)) k_t, syrSumProb m (2 * (m : ℤ) + k).toNat| ≤
            4 * K_ch / Real.sqrt (m : ℝ) := by
          set S_hi : ℕ := (2 * (m : ℤ) + k_t).toNat
          have hS_hi_int : (S_hi : ℤ) = 2 * (m : ℤ) + k_t := Int.toNat_of_nonneg (by omega)
          have hlaw_trunc : syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) =
              ∑ S ∈ Finset.range (S_hi + 1), syrSumProb m S := by
            have hiff : ∀ S : ℕ, (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)) ↔ S ≤ S_hi := by
              intro S; constructor
              · intro hS
                have h1 : ((S : ℤ) - 2 * (m : ℤ) : ℝ) ≤ t * Real.sqrt (2 * (m : ℝ)) := by push_cast; linarith
                have h2 : (S : ℤ) - 2 * (m : ℤ) ≤ k_t := Int.le_floor.mpr (by exact_mod_cast h1)
                omega
              · intro hS
                have h1 : (S : ℤ) ≤ 2 * (m : ℤ) + k_t := by omega
                have h2 : (S : ℝ) ≤ 2 * (m : ℝ) + (k_t : ℝ) := by exact_mod_cast h1
                linarith
            rw [syrSumLaw_congr m hiff, syrSumLaw_eq_trunc_of_bdd (L := S_hi + 1) (fun S hS => by omega)]
            unfold syrSumLawTrunc
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext S; simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hsum_Icc : ∑ k ∈ Finset.Icc (-(K : ℤ)) k_t, syrSumProb m (2 * (m : ℤ) + k).toNat =
              ∑ S ∈ Finset.Icc (2 * m - K) S_hi, syrSumProb m S := by
            refine Finset.sum_bij (fun k _ => (2 * (m : ℤ) + k).toNat) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
            · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
            · intro S hS; simp only [Finset.mem_Icc] at hS ⊢
              exact ⟨(S : ℤ) - 2 * (m : ℤ), ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          rw [hlaw_trunc, hsum_Icc]
          have hsplit_r : ∑ S ∈ Finset.range (S_hi + 1), syrSumProb m S =
              (∑ S ∈ Finset.range (2 * m - K), syrSumProb m S) + ∑ S ∈ Finset.Icc (2 * m - K) S_hi, syrSumProb m S := by
            have h1 := Finset.sum_range_add_sum_Ico (syrSumProb m) (show 2 * m - K ≤ S_hi + 1 by omega)
            rw [← h1]
            congr 1
          rw [hsplit_r, add_sub_cancel_right, abs_of_nonneg (Finset.sum_nonneg fun _ _ => syrSumProb_nonneg m _)]
          have hle_tail : ∑ S ∈ Finset.range (2 * m - K), syrSumProb m S ≤
              syrSumLaw m (fun S => (K : ℝ) < |(S : ℝ) - 2 * (m : ℝ)|) := by
            have htr := syrSumLawTrunc_le_syrSumLaw m (fun S => (K : ℝ) < |(S : ℝ) - 2 * (m : ℝ)|) (2 * m - K)
            have heq_f : syrSumLawTrunc m (fun S => (K : ℝ) < |(S : ℝ) - 2 * (m : ℝ)|) (2 * m - K) =
                ∑ S ∈ Finset.range (2 * m - K), syrSumProb m S := by
              unfold syrSumLawTrunc
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext S; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
              intro hS
              have hS_lt : (S : ℝ) < 2 * (m : ℝ) - (K : ℝ) := by
                have : S + K < 2 * m := by omega
                have hR : (S : ℝ) + (K : ℝ) < 2 * (m : ℝ) := by exact_mod_cast this
                linarith
              rw [abs_of_neg (by linarith)]; linarith
            rwa [heq_f] at htr
          exact le_trans hle_tail hnb_tail
        -- Compare `gaussianCDF (k_t / √(2m))` with `gaussianCDF t` by Lipschitz!
        have hlip : |gaussianCDF ((k_t : ℝ) / Real.sqrt (2 * (m : ℝ))) - gaussianCDF t| ≤ 1 / Real.sqrt (m : ℝ) := by
          have h1 := gaussianCDF_lipschitz ((k_t : ℝ) / Real.sqrt (2 * (m : ℝ))) t
          have hdist : |(k_t : ℝ) / Real.sqrt (2 * (m : ℝ)) - t| ≤ 1 / Real.sqrt (2 * (m : ℝ)) := by
            rw [abs_le]
            constructor
            · rw [le_sub_iff_add_le]
              have hdiv : -(1 / Real.sqrt (2 * (m : ℝ))) + t = (t * Real.sqrt (2 * (m : ℝ)) - 1) / Real.sqrt (2 * (m : ℝ)) := by
                field_simp [ne_of_gt hrt2m_pos]; ring
              rw [hdiv]; exact div_le_div_of_nonneg_right (le_of_lt hkt_gt_R) (le_of_lt hrt2m_pos)
            · have hle0 : (k_t : ℝ) / Real.sqrt (2 * (m : ℝ)) - t ≤ 0 := by
                rw [sub_nonpos, div_le_iff₀ hrt2m_pos]; exact hkt_le_R
              linarith [div_pos one_pos hrt2m_pos]
          have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
            rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
          have hinv2 : 1 / Real.sqrt (2 * (m : ℝ)) ≤ 1 / Real.sqrt (m : ℝ) :=
            one_div_le_one_div_of_le hrtm_pos (Real.sqrt_le_sqrt (by linarith))
          have h2 := mul_le_mul hinv1 (le_trans hdist hinv2) (abs_nonneg _) (by norm_num)
          linarith
        have hneg_uK : (((-(K : ℤ) : ℤ) : ℝ)) / Real.sqrt (2 * (m : ℝ)) = -u_K := by
          dsimp only [u_K]; push_cast; ring
        rw [hneg_uK] at hbi
        have htri := abs_sub_le
          (syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))))
          (∑ k ∈ Finset.Icc (-(K : ℤ)) k_t, syrSumProb m (2 * (m : ℤ) + k).toNat)
          (gaussianCDF t)
        have htri2 := abs_sub_le
          (∑ k ∈ Finset.Icc (-(K : ℤ)) k_t, syrSumProb m (2 * (m : ℤ) + k).toNat)
          (gaussianCDF ((k_t : ℝ) / Real.sqrt (2 * (m : ℝ))) - gaussianCDF (-u_K))
          (gaussianCDF t)
        have htri3 : |(gaussianCDF ((k_t : ℝ) / Real.sqrt (2 * (m : ℝ))) - gaussianCDF (-u_K)) - gaussianCDF t| ≤
            1 / Real.sqrt (m : ℝ) + K_g / Real.sqrt (m : ℝ) := by
          have hrew : (gaussianCDF ((k_t : ℝ) / Real.sqrt (2 * (m : ℝ))) - gaussianCDF (-u_K)) - gaussianCDF t =
              (gaussianCDF ((k_t : ℝ) / Real.sqrt (2 * (m : ℝ))) - gaussianCDF t) - gaussianCDF (-u_K) := by ring
          rw [hrew]
          have h1 := abs_sub (gaussianCDF ((k_t : ℝ) / Real.sqrt (2 * (m : ℝ))) - gaussianCDF t) (gaussianCDF (-u_K))
          rw [abs_of_pos (gaussianCDF_pos_and_lt_one (-u_K)).1] at h1
          linarith [hlip, hg_tail.2]
        have hcomb : (C_int + 4 * K_ch + K_g + 1) / Real.sqrt (m : ℝ) ≤ C_BE / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_right (le_trans (by linarith [hK_g_pos]) (le_max_right _ _)) (le_of_lt hrtm_pos)
        have hadd_eq : 4 * K_ch / Real.sqrt (m : ℝ) + C_int / Real.sqrt (m : ℝ) +
            (1 / Real.sqrt (m : ℝ) + K_g / Real.sqrt (m : ℝ)) =
            (C_int + 4 * K_ch + K_g + 1) / Real.sqrt (m : ℝ) := by ring
        linarith
  · -- Small `m < m₁`: trivial `|p - Φ(t)| ≤ 1 ≤ √m₁ / √m ≤ C_BE / √m`!
    have hlt : m < m₁ := not_le.mp hlarge
    have habs_le1 : |syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) - gaussianCDF t| ≤ 1 := by
      have hp0 := syrSumLaw_nonneg m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
      have hp1 := syrSumLaw_le_one m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
      have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (m₁ : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (le_of_lt hlt))
    have h1_le : (1 : ℝ) ≤ Real.sqrt (m₁ : ℝ) / Real.sqrt (m : ℝ) := by
      rw [one_le_div hrtm_pos]; exact hrt_le
    have hC_le : Real.sqrt (m₁ : ℝ) / Real.sqrt (m : ℝ) ≤ C_BE / Real.sqrt (m : ℝ) :=
      div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hrtm_pos)
    linarith

end BerryEsseenNB


/-!
## 3. Valuation-Sum and Log-Orbit Gaussian CLTs up to `c < 1 / log(4/3)` (Corollary 6.2)
-/

section LogOrbitCLT

open scoped Classical

private theorem log_four_thirds_pos_clt : 0 < Real.log (4 / 3 : ℝ) :=
  Real.log_pos (by norm_num)

private theorem log_four_thirds_lt_one_clt : Real.log (4 / 3 : ℝ) < 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)]

/-- Elementary uniform scale-Lipschitz bound for `gaussianCDF`: for `1 ≤ α ≤ 2` and EVERY `t : ℝ`,
`|Φ(α t) - Φ(t)| ≤ 2 * (α - 1)`. -/
theorem gaussianCDF_scale_lipschitz {α : ℝ} (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (t : ℝ) :
    |gaussianCDF (α * t) - gaussianCDF t| ≤ 2 * (α - 1) := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → |gaussianCDF (α * x) - gaussianCDF x| ≤ 2 * (α - 1) := by
    intro x hx
    by_cases h0 : x = 0 ∨ α = 1
    · rcases h0 with rfl | rfl
      · simp [sub_nonneg.mpr hα1]
      · simp
    · push Not at h0
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0.1)
      have hα_gt : 1 < α := lt_of_le_of_ne hα1 (Ne.symm h0.2)
      have hlt : x < α * x := by nlinarith
      have hmvt := exists_hasDerivAt_eq_slope gaussianCDF gaussianPDF hlt
        gaussianCDF_continuous.continuousOn (fun u _ => hasDerivAt_gaussianCDF u)
      rcases hmvt with ⟨c, hc, hceq⟩
      have hpos_sub : 0 < α * x - x := sub_pos.mpr hlt
      have heq : gaussianCDF (α * x) - gaussianCDF x = gaussianPDF c * ((α - 1) * x) := by
        have h1 : gaussianCDF (α * x) - gaussianCDF x = gaussianPDF c * (α * x - x) := by
          rw [hceq, div_mul_cancel₀ _ (ne_of_gt hpos_sub)]
        linarith
      rw [heq, abs_of_nonneg (mul_nonneg (le_of_lt (gaussianPDF_pos c)) (by nlinarith))]
      have hxc : x ≤ c := le_of_lt hc.1
      have hc_pdf : c * gaussianPDF c ≤ 2 := by
        unfold gaussianPDF
        have hinv : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
          rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
        have hexp : c * Real.exp (-(c ^ 2 / 2)) ≤ 2 := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
          have h1 := Real.add_one_le_exp (c ^ 2 / 2)
          have h2 : c ≤ 1 + c ^ 2 / 2 := by linarith [sq_nonneg (c - 1)]
          linarith
        have h1 := mul_le_mul_of_nonneg_right hinv (le_of_lt (Real.exp_pos (-(c ^ 2 / 2))))
        rw [one_mul] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c by linarith)
        linarith
      have h1 := mul_le_mul_of_nonneg_right hxc (le_of_lt (gaussianPDF_pos c))
      have h2 : gaussianPDF c * ((α - 1) * x) = (α - 1) * (x * gaussianPDF c) := by ring
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 hc_pdf) (sub_nonneg.mpr hα1)
      linarith
  by_cases ht : 0 ≤ t
  · exact hnonneg t ht
  · have ht_neg : 0 ≤ -t := by linarith
    have h := hnonneg (-t) ht_neg
    have hrew : gaussianCDF (α * -t) - gaussianCDF (-t) = -(gaussianCDF (α * t) - gaussianCDF t) := by
      rw [show α * -t = -(α * t) by ring, gaussianCDF_neg, gaussianCDF_neg]; ring
    rwa [hrew, abs_neg] at h

/-- Strict vs non-strict threshold difference under `syrSumLaw m` is at most a single point mass `≤ 1 / √m`. -/
private theorem syrSumLaw_strict_sub_le {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    |syrSumLaw m (fun S => (S : ℝ) < x) - syrSumLaw m (fun S => (S : ℝ) ≤ x)| ≤
      1 / Real.sqrt (m : ℝ) := by
  have hle : syrSumLaw m (fun S => (S : ℝ) < x) ≤ syrSumLaw m (fun S => (S : ℝ) ≤ x) :=
    syrSumLaw_mono m fun _ h => le_of_lt h
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  by_cases hx : x < 0
  · have h1 : syrSumLaw m (fun S => (S : ℝ) ≤ x) = 0 := by
      have heq : syrSumLaw m (fun S => (S : ℝ) ≤ x) = syrSumLaw m (fun _ => False) :=
        syrSumLaw_congr m fun S => by
          have : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
          constructor <;> intro h <;> [linarith; exact False.elim h]
      rw [heq, syrSumLaw_eq_trunc_of_bdd (L := 0) (fun _ h => False.elim h)]
      simp [syrSumLawTrunc]
    have h2 := syrSumLaw_nonneg m (fun S => (S : ℝ) < x)
    linarith [div_pos one_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm))]
  · have hx0 : 0 ≤ x := not_lt.mp hx
    set K : ℕ := ⌊x⌋₊
    have htr_le : syrSumLaw m (fun S => (S : ℝ) ≤ x) =
        ∑ S ∈ (Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) ≤ x), syrSumProb m S := by
      rw [syrSumLaw_eq_trunc_of_bdd (L := K + 1)]
      · rfl
      · intro S hS
        have hlt := Nat.lt_floor_add_one x
        have : (S : ℝ) < ((K + 1 : ℕ) : ℝ) := by dsimp only [K]; push_cast; linarith
        exact_mod_cast this
    have htr_lt : syrSumLaw m (fun S => (S : ℝ) < x) =
        ∑ S ∈ (Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) < x), syrSumProb m S := by
      rw [syrSumLaw_eq_trunc_of_bdd (L := K + 1)]
      · rfl
      · intro S hS
        have hlt := Nat.lt_floor_add_one x
        have : (S : ℝ) < ((K + 1 : ℕ) : ℝ) := by dsimp only [K]; push_cast; linarith
        exact_mod_cast this
    rw [htr_le, htr_lt]
    have hsub : (Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) ≤ x) ⊆
        insert K ((Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) < x)) := by
      intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hr, hleS⟩
      rw [Finset.mem_insert]
      by_cases heq : S = K
      · exact Or.inl heq
      · right
        refine Finset.mem_filter.mpr ⟨hr, lt_of_le_of_ne hleS ?_⟩
        intro hEq
        have : (S : ℕ) = ⌊x⌋₊ := by
          rw [← hEq, Nat.floor_natCast]
        exact heq this
    have hsum_le :
        ∑ S ∈ (Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) ≤ x), syrSumProb m S ≤
          ∑ S ∈ insert K ((Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) < x)), syrSumProb m S :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => syrSumProb_nonneg m _)
    have hins :
        ∑ S ∈ insert K ((Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) < x)), syrSumProb m S ≤
          syrSumProb m K + ∑ S ∈ (Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) < x), syrSumProb m S := by
      by_cases hmem : K ∈ (Finset.range (K + 1)).filter (fun S : ℕ => (S : ℝ) < x)
      · rw [Finset.insert_eq_of_mem hmem]; linarith [syrSumProb_nonneg m K]
      · rw [Finset.sum_insert hmem]
    linarith [syrSumProb_le_inv_sqrt hm K]

/-- Elementary comparison `1 / log X ≤ (√c / √(log 2)) / √m` whenever `2 ≤ X` and `1 ≤ m ≤ ⌊c * log X⌋₊`. -/
private theorem inv_log_le_div_sqrt_m {c : ℝ} (hc0 : 0 < c) {X m : ℕ}
    (hX2 : 2 ≤ X) (hm1 : 1 ≤ m) (hm : m ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ (Real.sqrt c / Real.sqrt (Real.log 2)) / Real.sqrt (m : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX_ge : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le hlog2_pos hlogX_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_le : (m : ℝ) ≤ c * Real.log (X : ℝ) := by
    have hfl := Nat.floor_le (show 0 ≤ c * Real.log (X : ℝ) by positivity)
    have hcast : (m : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm
    linarith
  have hrtm_le : Real.sqrt (m : ℝ) ≤ Real.sqrt c * Real.sqrt (Real.log (X : ℝ)) := by
    rw [← Real.sqrt_mul (le_of_lt hc0)]
    exact Real.sqrt_le_sqrt hm_le
  have hrtlog : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_le_sqrt hlogX_ge
  rw [Real.rpow_neg_one, inv_eq_one_div, div_div, div_le_div_iff₀ hlogX_pos (by positivity)]
  have hprod : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hlogX_pos)
  have hmul1 := mul_le_mul_of_nonneg_left hrtm_le (Real.sqrt_nonneg (Real.log 2))
  have hmul2 := mul_le_mul_of_nonneg_left hrtlog (show 0 ≤ Real.sqrt c * Real.sqrt (Real.log (X : ℝ)) by positivity)
  have hrew1 : Real.sqrt (Real.log 2) * (Real.sqrt c * Real.sqrt (Real.log (X : ℝ))) =
      Real.sqrt c * Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log 2) := by ring
  have hrew2 : Real.sqrt c * Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) =
      Real.sqrt c * Real.log (X : ℝ) := by rw [mul_assoc, hprod]
  linarith

/-- Complement identity for `probOddIcc` whenever `1 ≤ X`. -/
private theorem probOddIcc_add_compl {X : ℕ} (hX1 : 1 ≤ X) (P : ℕ → Prop) :
    probOddIcc X P + probOddIcc X (fun N => ¬ P N) = 1 := by
  unfold probOddIcc
  have hne : (oddIcc X).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hX1⟩, odd_one⟩⟩
  have hcard_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [← add_div, div_eq_one_iff_eq (ne_of_gt hcard_pos), ← Nat.cast_add]
  congr 1
  convert Finset.card_filter_add_card_filter_not (s := oddIcc X) P

/-- Complement identity for `probApIcc` whenever `apIcc X a b` is nonempty. -/
private theorem probApIcc_add_compl {X a b : ℕ} (hne : (apIcc X a b).Nonempty) (P : ℕ → Prop) :
    probApIcc X a b P + probApIcc X a b (fun N => ¬ P N) = 1 := by
  unfold probApIcc
  have hcard_pos : (0 : ℝ) < ((apIcc X a b).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [← add_div, div_eq_one_iff_eq (ne_of_gt hcard_pos), ← Nat.cast_add]
  congr 1
  convert Finset.card_filter_add_card_filter_not (s := apIcc X a b) P

/-- **Valuation-Sum CLT on Dyadic Residue Classes `dyadicOddMod3`**:
Uniform `O_c(1 / √m)` Berry–Esseen CLT across EVERY `0 < c < 1 / log(4/3)`! -/
theorem syrVals_clt_dyadicOddMod3 {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m m₀ : ℕ}, 2 ≤ X → 1 ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (t : ℝ),
          |probDyadicOddMod3 X m₀ Z₀
              (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) -
            gaussianCDF t| ≤ K / Real.sqrt (m : ℝ) := by
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_dyadicOddMod3 1 le_rfl hc0 hclt
  obtain ⟨C_BE, hC_BE_pos, hBE⟩ := syrSumLaw_berry_esseen
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K_tv * (Real.sqrt c / Real.sqrt (Real.log 2)) + C_BE, by positivity,
    fun {X m m₀} hX2 hm1 hm hm₀ Z₀ t => ?_⟩
  have h1 := htv hX2 hm hm₀ Z₀ (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
  rw [Nat.cast_one] at h1
  have h2 := hBE hm1 t
  have h3 := inv_log_le_div_sqrt_m hc0 hX2 hm1 hm
  have htri := abs_sub_le
    (probDyadicOddMod3 X m₀ Z₀ (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))))
    (syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))))
    (gaussianCDF t)
  have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hK_tv_pos)
  have hrew : K_tv * (Real.sqrt c / Real.sqrt (Real.log 2) / Real.sqrt (m : ℝ)) + C_BE / Real.sqrt (m : ℝ) =
      (K_tv * (Real.sqrt c / Real.sqrt (Real.log 2)) + C_BE) / Real.sqrt (m : ℝ) := by ring
  linarith

/-- **Valuation-Sum CLT on Odd Integers `oddIcc X`**:
Uniform `O_c(1 / √m)` Berry–Esseen CLT across EVERY `0 < c < 1 / log(4/3)`! -/
theorem syrVals_clt_odd_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → 1 ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ t : ℝ,
        |probOddIcc X
            (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) -
          gaussianCDF t| ≤ K / Real.sqrt (m : ℝ) := by
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_odd_Icc 1 le_rfl hc0 hclt
  obtain ⟨C_BE, hC_BE_pos, hBE⟩ := syrSumLaw_berry_esseen
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K_tv * (Real.sqrt c / Real.sqrt (Real.log 2)) + C_BE, by positivity,
    fun {X m} hX2 hm1 hm t => ?_⟩
  have h1 := htv hX2 hm (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
  rw [Nat.cast_one] at h1
  have h2 := hBE hm1 t
  have h3 := inv_log_le_div_sqrt_m hc0 hX2 hm1 hm
  have htri := abs_sub_le
    (probOddIcc X (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))))
    (syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))))
    (gaussianCDF t)
  have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hK_tv_pos)
  have hrew : K_tv * (Real.sqrt c / Real.sqrt (Real.log 2) / Real.sqrt (m : ℝ)) + C_BE / Real.sqrt (m : ℝ) =
      (K_tv * (Real.sqrt c / Real.sqrt (Real.log 2)) + C_BE) / Real.sqrt (m : ℝ) := by ring
  linarith

/-- Helper bound for shifting & rescaling `gaussianCDF` from `m - u` to `m` steps. -/
private theorem gaussianCDF_shift_scale_diff {u m T_u : ℕ} (hm4 : 4 * u + 4 ≤ m)
    (hTu_le : (T_u : ℝ) ≤ Real.log ((m : ℝ) + 2) / Real.log (4 / 3 : ℝ) + 1) (t s : ℝ)
    (hs : |s| ≤ 2 * (u : ℝ) + (T_u : ℝ)) :
    |gaussianCDF ((t * Real.sqrt (2 * (m : ℝ)) + s) / Real.sqrt (2 * ((m - u : ℕ) : ℝ))) - gaussianCDF t| ≤
      (4 * (u : ℝ) + 4 / Real.log (4 / 3 : ℝ) + 10) * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hm_u : u ≤ m := by omega
  have hmu_pos : 1 ≤ m - u := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrt2mu_pos : 0 < Real.sqrt (2 * ((m - u : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (by have : (0 : ℝ) < ((m - u : ℕ) : ℝ) := Nat.cast_pos.mpr hmu_pos; positivity)
  have hlog34_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have hmu_half : (m : ℝ) / 2 ≤ ((m - u : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm_u]; have : (4 * u : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 * u ≤ m by omega)
    linarith
  set α : ℝ := Real.sqrt (2 * (m : ℝ)) / Real.sqrt (2 * ((m - u : ℕ) : ℝ))
  have hα1 : 1 ≤ α := by
    dsimp only [α]; rw [one_le_div hrt2mu_pos]
    apply Real.sqrt_le_sqrt
    have hle : ((m - u : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m u
    linarith
  have hα2 : α ≤ 2 := by
    dsimp only [α]; rw [div_le_iff₀ hrt2mu_pos]
    have hsq : 2 * (m : ℝ) ≤ 4 * (2 * ((m - u : ℕ) : ℝ)) := by linarith
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) (2 * ((m - u : ℕ) : ℝ)), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at hrt
    exact hrt
  have hα_sub : α - 1 ≤ 2 * (u : ℝ) / (m : ℝ) := by
    have hsq_diff : α ^ 2 - 1 = (u : ℝ) / ((m - u : ℕ) : ℝ) := by
      dsimp only [α]
      rw [div_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by have : 0 < ((m - u : ℕ) : ℝ) := Nat.cast_pos.mpr hmu_pos; positivity)]
      have hne : ((m - u : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show m - u ≠ 0 by omega)
      rw [Nat.cast_sub hm_u] at hne ⊢
      field_simp [hne]; ring
    have hle_sq : α - 1 ≤ α ^ 2 - 1 := by nlinarith
    have hdiv : (u : ℝ) / ((m - u : ℕ) : ℝ) ≤ 2 * (u : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hmu_pos) hm_pos]
      have := mul_le_mul_of_nonneg_left hmu_half (Nat.cast_nonneg (α := ℝ) u)
      linarith
    linarith
  have hrew_arg : (t * Real.sqrt (2 * (m : ℝ)) + s) / Real.sqrt (2 * ((m - u : ℕ) : ℝ)) =
      α * t + s / Real.sqrt (2 * ((m - u : ℕ) : ℝ)) := by
    dsimp only [α]; ring
  rw [hrew_arg]
  have hlip := gaussianCDF_lipschitz (α * t + s / Real.sqrt (2 * ((m - u : ℕ) : ℝ))) (α * t)
  have hsc := gaussianCDF_scale_lipschitz hα1 hα2 t
  have htri := abs_sub_le (gaussianCDF (α * t + s / Real.sqrt (2 * ((m - u : ℕ) : ℝ)))) (gaussianCDF (α * t)) (gaussianCDF t)
  have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
  have hlip_bd : |gaussianCDF (α * t + s / Real.sqrt (2 * ((m - u : ℕ) : ℝ))) - gaussianCDF (α * t)| ≤
      (2 * (u : ℝ) + (T_u : ℝ)) / Real.sqrt (m : ℝ) := by
    rw [add_sub_cancel_left, abs_div, abs_of_pos hrt2mu_pos] at hlip
    have hrt_ge : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * ((m - u : ℕ) : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have h1 : |s| / Real.sqrt (2 * ((m - u : ℕ) : ℝ)) ≤ (2 * (u : ℝ) + (T_u : ℝ)) / Real.sqrt (m : ℝ) :=
      div_le_div₀ (by positivity) hs hrtm_pos hrt_ge
    have h2 := mul_le_mul hinv1 h1 (by positivity) (by norm_num)
    linarith
  have hsc_bd : 2 * (α - 1) ≤ 4 * (u : ℝ) / Real.sqrt (m : ℝ) := by
    have hm_ge_rt : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
      have hge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ (m : ℝ) by exact_mod_cast hm1)
        rwa [Real.sqrt_sq (by norm_num)] at this
      have := mul_le_mul_of_nonneg_right hge1 (Real.sqrt_nonneg (m : ℝ))
      linarith [Real.mul_self_sqrt (le_of_lt hm_pos)]
    have hdiv : 2 * (u : ℝ) / (m : ℝ) ≤ 2 * (u : ℝ) / Real.sqrt (m : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hrtm_pos hm_ge_rt
    have h4 : 2 * (2 * (u : ℝ) / Real.sqrt (m : ℝ)) = 4 * (u : ℝ) / Real.sqrt (m : ℝ) := by ring
    linarith
  have hlog6 : (3 / 2 : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
    have h6 : (6 : ℝ) ≤ (m : ℝ) + 2 := by
      have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
      linarith
    have hexp : Real.exp (3 / 2 : ℝ) ≤ 6 := by
      have h1 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3sq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      have h4 : Real.exp 1 ^ 3 < 27 := by
        have := mul_lt_mul_of_pos_left h3sq (Real.exp_pos 1)
        have := mul_lt_mul_of_pos_right h3 (show (0 : ℝ) < 9 by norm_num)
        linarith [show Real.exp 1 ^ 3 = Real.exp 1 * Real.exp 1 ^ 2 by ring]
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have hle := Real.log_le_log (Real.exp_pos (3 / 2 : ℝ)) (le_trans hexp h6)
    rwa [Real.log_exp] at hle
  have hlogm2_pos : 0 < Real.log ((m : ℝ) + 2) := by linarith
  have hnum_le : 2 * (u : ℝ) + (T_u : ℝ) + 4 * (u : ℝ) ≤
      (4 * (u : ℝ) + 4 / Real.log (4 / 3 : ℝ) + 10) * Real.log ((m : ℝ) + 2) := by
    have hTu_bd : (T_u : ℝ) ≤ (4 / Real.log (4 / 3 : ℝ) + 10) * Real.log ((m : ℝ) + 2) := by
      have h1 : Real.log ((m : ℝ) + 2) / Real.log (4 / 3 : ℝ) ≤
          (4 / Real.log (4 / 3 : ℝ)) * Real.log ((m : ℝ) + 2) := by
        have h14 : 1 / Real.log (4 / 3 : ℝ) ≤ 4 / Real.log (4 / 3 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (le_of_lt hlog34_pos)
        have hmul := mul_le_mul_of_nonneg_right h14 (le_of_lt hlogm2_pos)
        linarith [show (1 / Real.log (4 / 3 : ℝ)) * Real.log ((m : ℝ) + 2) =
          Real.log ((m : ℝ) + 2) / Real.log (4 / 3 : ℝ) by ring]
      linarith
    have hu4 : 6 * (u : ℝ) ≤ 4 * (u : ℝ) * Real.log ((m : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_left hlog6 (show 0 ≤ 4 * (u : ℝ) by positivity)
      linarith
    linarith
  have hdiv_comb :
      (2 * (u : ℝ) + (T_u : ℝ)) / Real.sqrt (m : ℝ) + 4 * (u : ℝ) / Real.sqrt (m : ℝ) ≤
        (4 * (u : ℝ) + 4 / Real.log (4 / 3 : ℝ) + 10) * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hnum_le (le_of_lt hrtm_pos)
  linarith

/-- **Valuation-Sum CLT on `2^u 3^v`-Arithmetic Progressions (`syrVals_clt_ap_two_three_pow`)**:
Uniform `O_{c, u, v}(log(m + 2) / √m)` CLT across EVERY `0 < c < 1 / log(4/3)`! -/
theorem syrVals_clt_ap_two_three_pow (u v b : ℕ) (hu : 1 ≤ u) (hb : Odd b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → 1 ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ t : ℝ,
        |probApIcc X (2 ^ u * 3 ^ v) b
            (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) -
          gaussianCDF t| ≤ K * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := by dsimp only [a]; exact Nat.mul_pos (pow_pos (by norm_num) u) (pow_pos (by norm_num) v)
  have h2a : 2 ∣ a := by
    dsimp only [a]
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    exact ⟨2 ^ u' * 3 ^ v, by ring⟩
  obtain ⟨K_ap, hK_ap_pos, hap⟩ := tv_fixed_horizon_ap_two_three_pow 1 u v b le_rfl hu hb hc0 hclt
  obtain ⟨K_odd, hK_odd_pos, hodd⟩ := tv_fixed_horizon_odd_Icc 1 le_rfl (c := 1) (by norm_num) (by
    rw [lt_div_iff₀ log_four_thirds_pos_clt]; linarith [log_four_thirds_lt_one_clt])
  obtain ⟨C_BE, hC_BE_pos, hBE⟩ := syrSumLaw_berry_esseen
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog34_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  set m_min : ℕ := max (4 * u + 4) (⌊c * (Real.log ((4 * a : ℕ) : ℝ) + (u : ℝ) + 4)⌋₊ + 1)
  set C_rat : ℝ := Real.sqrt c / Real.sqrt (Real.log 2)
  have hC_rat_pos : 0 < C_rat := div_pos (Real.sqrt_pos.mpr hc0) (Real.sqrt_pos.mpr hlog2_pos)
  set K_big : ℝ := K_ap * C_rat + 2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) +
      2 * C_BE + 4 * (u : ℝ) + 4 / Real.log (4 / 3 : ℝ) + 10
  set K : ℝ := max (Real.sqrt (m_min : ℝ) / Real.log 2) (K_big / Real.log 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (div_pos (by positivity) hlog2_pos) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hm1 hm t => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hlogm2_ge : Real.log 2 ≤ Real.log ((m : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogm2_pos : 0 < Real.log ((m : ℝ) + 2) := lt_of_lt_of_le hlog2_pos hlogm2_ge
  by_cases hlarge : m_min ≤ m
  · have hm_4u : 4 * u + 4 ≤ m := le_trans (le_max_left _ _) hlarge
    have hm_u : u ≤ m := by omega
    have hmu_pos : 1 ≤ m - u := by omega
    have hmu_half : (m : ℝ) / 2 ≤ ((m - u : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm_u]; have : (4 * u : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 * u ≤ m by omega)
      linarith
    have hlogX_ge : Real.log ((4 * a : ℕ) : ℝ) + (u : ℝ) + 4 ≤ Real.log (X : ℝ) := by
      have h1 : ⌊c * (Real.log ((4 * a : ℕ) : ℝ) + (u : ℝ) + 4)⌋₊ + 1 ≤ m := le_trans (le_max_right _ _) hlarge
      have hfl := Nat.lt_floor_add_one (c * (Real.log ((4 * a : ℕ) : ℝ) + (u : ℝ) + 4))
      have hm_le : (m : ℝ) ≤ c * Real.log (X : ℝ) := by
        have h2 : (m : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm
        have h3 := Nat.floor_le (show 0 ≤ c * Real.log (X : ℝ) by
          have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)); positivity)
        linarith
      have hcast : ((⌊c * (Real.log ((4 * a : ℕ) : ℝ) + (u : ℝ) + 4)⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast h1
      push_cast at hfl hcast
      have hcmul : c * (Real.log (4 * (a : ℝ)) + (u : ℝ) + 4) ≤ c * Real.log (X : ℝ) := by linarith
      have hres := le_of_mul_le_mul_left hcmul hc0
      simpa using hres
    have hX_4a : 4 * a ≤ X := by
      have hlog : Real.log ((4 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) u]
      have hR := (Real.log_le_log_iff (by positivity) (by exact_mod_cast (show 0 < X by omega))).mp hlog
      exact_mod_cast hR
    have hu_fl : u ≤ ⌊(1 : ℝ) * Real.log (X : ℝ)⌋₊ := Nat.le_floor (by
      have : 0 ≤ Real.log ((4 * a : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ 4 * a by omega))
      linarith)
    -- Tail cutoff `T_u := ⌊(1 / log(4/3)) * log(m + 2)⌋₊ + 1` so `(3/4)^T_u ≤ 1 / (m + 2) ≤ 1 / √m`.
    set T_u : ℕ := ⌊Real.log ((m : ℝ) + 2) / Real.log (4 / 3 : ℝ)⌋₊ + 1
    have hTu_ge : Real.log ((m : ℝ) + 2) / Real.log (4 / 3 : ℝ) ≤ (T_u : ℝ) := by
      have := Nat.lt_floor_add_one (Real.log ((m : ℝ) + 2) / Real.log (4 / 3 : ℝ))
      dsimp only [T_u]; push_cast; linarith
    have hTu_le : (T_u : ℝ) ≤ Real.log ((m : ℝ) + 2) / Real.log (4 / 3 : ℝ) + 1 := by
      have := Nat.floor_le (show 0 ≤ Real.log ((m : ℝ) + 2) / Real.log (4 / 3 : ℝ) by positivity)
      dsimp only [T_u]; push_cast; linarith
    have hSu_tail : probApIcc X a b (fun N => T_u < (syracuseVals u N).sum) ≤
        2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) / Real.sqrt (m : ℝ) := by
      have h1 := probApIcc_le_of_probOddIcc ha1 h2a hb hX_4a (fun N => T_u < (syracuseVals u N).sum)
      have h2 := hodd hX2 hu_fl (fun S => T_u < S)
      rw [Nat.cast_one] at h2
      have h3 := syrSumLaw_tail_four_thirds hu T_u
      have h34 : (3 / 4 : ℝ) ^ (T_u + 1) ≤ 1 / Real.sqrt (m : ℝ) := by
        have h34_le : (3 / 4 : ℝ) ^ (T_u + 1) ≤ (3 / 4 : ℝ) ^ T_u := by
          rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) T_u]
        have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
          rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
        have hpow : (3 / 4 : ℝ) ^ T_u = Real.exp (-((T_u : ℝ) * Real.log (4 / 3 : ℝ))) := by
          rw [← Real.exp_log (show (0 : ℝ) < (3 / 4 : ℝ) ^ T_u by positivity), Real.log_pow, hlog34]; ring_nf
        have hexp : Real.exp (-((T_u : ℝ) * Real.log (4 / 3 : ℝ))) ≤ 1 / ((m : ℝ) + 2) := by
          have hmul : Real.log ((m : ℝ) + 2) ≤ (T_u : ℝ) * Real.log (4 / 3 : ℝ) := by
            have := mul_le_mul_of_nonneg_right hTu_ge (le_of_lt hlog34_pos)
            rwa [div_mul_cancel₀ _ (ne_of_gt hlog34_pos)] at this
          have hle := Real.exp_le_exp.mpr (show -((T_u : ℝ) * Real.log (4 / 3 : ℝ)) ≤ -Real.log ((m : ℝ) + 2) by linarith)
          rwa [Real.exp_neg (Real.log ((m : ℝ) + 2)), Real.exp_log (by positivity), inv_eq_one_div] at hle
        have hinv : 1 / ((m : ℝ) + 2) ≤ 1 / Real.sqrt (m : ℝ) := by
          apply one_div_le_one_div_of_le hrtm_pos
          have h1 : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
            have hge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
              have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ (m : ℝ) by exact_mod_cast hm1)
              rwa [Real.sqrt_sq (by norm_num)] at this
            have := mul_le_mul_of_nonneg_right hge1 (Real.sqrt_nonneg (m : ℝ))
            linarith [Real.mul_self_sqrt (le_of_lt hm_pos)]
          linarith
        linarith
      have hinvX := inv_log_le_div_sqrt_m hc0 hX2 hm1 hm
      have hodd_bd : probOddIcc X (fun N => T_u < (syracuseVals u N).sum) ≤
          (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) / Real.sqrt (m : ℝ) := by
        have hm1' := mul_le_mul_of_nonneg_left hinvX (le_of_lt hK_odd_pos)
        have hm2' := mul_le_mul_of_nonneg_left h34 (show (0 : ℝ) ≤ (2 : ℝ) ^ u by positivity)
        have hcast2 : ((2 ^ u : ℕ) : ℝ) = (2 : ℝ) ^ u := by push_cast; rfl
        rw [← hcast2] at hm2' h3
        have hrew : K_odd * (Real.sqrt c / Real.sqrt (Real.log 2) / Real.sqrt (m : ℝ)) +
            ((2 ^ u : ℕ) : ℝ) * (1 / Real.sqrt (m : ℝ)) =
            (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) / Real.sqrt (m : ℝ) := by dsimp only [C_rat]; ring
        linarith [(abs_le.mp h2).2, h3]
      have hmul := mul_le_mul_of_nonneg_left hodd_bd (show 0 ≤ 2 * (a : ℝ) by positivity)
      have hrew : 2 * (a : ℝ) * ((K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) / Real.sqrt (m : ℝ)) =
          2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) / Real.sqrt (m : ℝ) := by ring
      linarith
    -- Split `S_m(N) = S_u(N) + S_{m-u}(S^u N)` and sandwich `S_{m-u}(S^u N)` using `0 ≤ S_u(N) ≤ T_u`!
    set R_hi : ℝ := 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))
    set R_lo : ℝ := 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)) - (T_u : ℝ)
    have hrt2mu_pos : 0 < Real.sqrt (2 * ((m - u : ℕ) : ℝ)) :=
      Real.sqrt_pos.mpr (by have : (0 : ℝ) < ((m - u : ℕ) : ℝ) := Nat.cast_pos.mpr hmu_pos; positivity)
    have hprob_hi : probApIcc X a b (fun N => ((syracuseVals m N).sum : ℝ) ≤ R_hi) ≤
        probApIcc X a b (fun N => ((syracuseVals (m - u) (syracuseIter u N)).sum : ℝ) ≤ R_hi) := by
      apply probApIcc_mono; intro N _ hle
      have hsplit : (syracuseVals m N).sum = (syracuseVals u N).sum + (syracuseVals (m - u) (syracuseIter u N)).sum := by
        have h := syracuseVals_add u (m - u) N
        rw [show u + (m - u) = m by omega] at h
        rw [h, List.sum_append]
      have hcast : ((syracuseVals m N).sum : ℝ) = ((syracuseVals u N).sum : ℝ) +
          ((syracuseVals (m - u) (syracuseIter u N)).sum : ℝ) := by exact_mod_cast hsplit
      linarith [Nat.cast_nonneg (α := ℝ) (syracuseVals u N).sum]
    have hprob_lo : probApIcc X a b (fun N => ((syracuseVals (m - u) (syracuseIter u N)).sum : ℝ) ≤ R_lo) -
        probApIcc X a b (fun N => T_u < (syracuseVals u N).sum) ≤
        probApIcc X a b (fun N => ((syracuseVals m N).sum : ℝ) ≤ R_hi) := by
      have hunion :
          probApIcc X a b (fun N => ((syracuseVals (m - u) (syracuseIter u N)).sum : ℝ) ≤ R_lo) ≤
            probApIcc X a b (fun N => ((syracuseVals m N).sum : ℝ) ≤ R_hi) +
              probApIcc X a b (fun N => T_u < (syracuseVals u N).sum) := by
        unfold probApIcc
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have hsub : (apIcc X a b).filter (fun N => ((syracuseVals (m - u) (syracuseIter u N)).sum : ℝ) ≤ R_lo) ⊆
            (apIcc X a b).filter (fun N => ((syracuseVals m N).sum : ℝ) ≤ R_hi) ∪
              (apIcc X a b).filter (fun N => T_u < (syracuseVals u N).sum) := by
          intro N hN
          rcases Finset.mem_filter.mp hN with ⟨hmem, hle⟩
          rw [Finset.mem_union]
          by_cases hgt : T_u < (syracuseVals u N).sum
          · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hgt⟩)
          · left
            refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
            have hle_u : ((syracuseVals u N).sum : ℝ) ≤ (T_u : ℝ) := by exact_mod_cast (not_lt.mp hgt)
            have hsplit : (syracuseVals m N).sum = (syracuseVals u N).sum + (syracuseVals (m - u) (syracuseIter u N)).sum := by
              have h := syracuseVals_add u (m - u) N
              rw [show u + (m - u) = m by omega] at h
              rw [h, List.sum_append]
            have hcast : ((syracuseVals m N).sum : ℝ) = ((syracuseVals u N).sum : ℝ) +
                ((syracuseVals (m - u) (syracuseIter u N)).sum : ℝ) := by exact_mod_cast hsplit
            dsimp only [R_lo, R_hi] at hle ⊢; linarith
        rw [← Nat.cast_add]; apply Nat.cast_le.mpr
        convert le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      linarith
    have hshift_clt : ∀ (R : ℝ),
        |probApIcc X a b (fun N => ((syracuseVals (m - u) (syracuseIter u N)).sum : ℝ) ≤ R) -
          gaussianCDF ((R - 2 * ((m - u : ℕ) : ℝ)) / Real.sqrt (2 * ((m - u : ℕ) : ℝ)))| ≤
        (K_ap * C_rat + 2 * C_BE) / Real.sqrt (m : ℝ) := by
      intro R
      set τ : ℝ := (R - 2 * ((m - u : ℕ) : ℝ)) / Real.sqrt (2 * ((m - u : ℕ) : ℝ))
      have hR_eq : 2 * ((m - u : ℕ) : ℝ) + τ * Real.sqrt (2 * ((m - u : ℕ) : ℝ)) = R := by
        dsimp only [τ]; rw [div_mul_cancel₀ _ (ne_of_gt hrt2mu_pos)]; ring
      have htv1 := hap hX2 hm_u hm (fun S => (S : ℝ) ≤ R)
      rw [Nat.cast_one] at htv1
      have hbe1 := hBE hmu_pos τ
      rw [hR_eq] at hbe1
      have hinvX := inv_log_le_div_sqrt_m hc0 hX2 hm1 hm
      have hrt_cmp : Real.sqrt (m : ℝ) / 2 ≤ Real.sqrt ((m - u : ℕ) : ℝ) := by
        have h1 : (m : ℝ) / 4 ≤ ((m - u : ℕ) : ℝ) := by linarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_div (le_of_lt hm_pos), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
        exact h2
      have hbe2 : C_BE / Real.sqrt ((m - u : ℕ) : ℝ) ≤ 2 * C_BE / Real.sqrt (m : ℝ) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmu_pos)) hrtm_pos]
        have := mul_le_mul_of_nonneg_left hrt_cmp (le_of_lt hC_BE_pos)
        linarith
      have htv2 : K_ap * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ K_ap * C_rat / Real.sqrt (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hinvX (le_of_lt hK_ap_pos)
        linarith [show K_ap * (C_rat / Real.sqrt (m : ℝ)) = K_ap * C_rat / Real.sqrt (m : ℝ) by ring]
      have htri := abs_sub_le
        (probApIcc X a b (fun N => ((syracuseVals (m - u) (syracuseIter u N)).sum : ℝ) ≤ R))
        (syrSumLaw (m - u) (fun S => (S : ℝ) ≤ R))
        (gaussianCDF τ)
      have hadd : K_ap * C_rat / Real.sqrt (m : ℝ) + 2 * C_BE / Real.sqrt (m : ℝ) =
          (K_ap * C_rat + 2 * C_BE) / Real.sqrt (m : ℝ) := by ring
      linarith
    have hhi_clt := hshift_clt R_hi
    have hlo_clt := hshift_clt R_lo
    have hthi_eq : (R_hi - 2 * ((m - u : ℕ) : ℝ)) / Real.sqrt (2 * ((m - u : ℕ) : ℝ)) =
        (t * Real.sqrt (2 * (m : ℝ)) + 2 * (u : ℝ)) / Real.sqrt (2 * ((m - u : ℕ) : ℝ)) := by
      dsimp only [R_hi]; rw [Nat.cast_sub hm_u]; ring
    have htlo_eq : (R_lo - 2 * ((m - u : ℕ) : ℝ)) / Real.sqrt (2 * ((m - u : ℕ) : ℝ)) =
        (t * Real.sqrt (2 * (m : ℝ)) + (2 * (u : ℝ) - (T_u : ℝ))) / Real.sqrt (2 * ((m - u : ℕ) : ℝ)) := by
      dsimp only [R_lo]; rw [Nat.cast_sub hm_u]; ring
    have hΦ_hi := gaussianCDF_shift_scale_diff hm_4u hTu_le t (2 * (u : ℝ))
      (by rw [abs_of_nonneg (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) T_u])
    have hΦ_lo := gaussianCDF_shift_scale_diff hm_4u hTu_le t (2 * (u : ℝ) - (T_u : ℝ))
      (by rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) T_u])
    rw [← hthi_eq] at hΦ_hi
    rw [← htlo_eq] at hΦ_lo
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) := by
      have h1 : Real.exp 1 ≤ (m : ℝ) + 2 := by
        have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 4 ≤ m by omega)
        linarith [Real.exp_one_lt_d9]
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have h_err_le :
        (K_ap * C_rat + 2 * C_BE) / Real.sqrt (m : ℝ) +
          2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) / Real.sqrt (m : ℝ) +
          (4 * (u : ℝ) + 4 / Real.log (4 / 3 : ℝ) + 10) * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) ≤
        K * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
      have h1 : (K_ap * C_rat + 2 * C_BE) + 2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) ≤
          ((K_ap * C_rat + 2 * C_BE) + 2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ))) * Real.log ((m : ℝ) + 2) := by
        have := mul_le_mul_of_nonneg_left hlog_ge1 (show 0 ≤ (K_ap * C_rat + 2 * C_BE) +
          2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) by positivity)
        linarith
      have h2 :
          (K_ap * C_rat + 2 * C_BE) + 2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) +
            (4 * (u : ℝ) + 4 / Real.log (4 / 3 : ℝ) + 10) * Real.log ((m : ℝ) + 2) ≤
          K_big * Real.log ((m : ℝ) + 2) := by
        dsimp only [K_big]; linarith
      have h3 : K_big * Real.log ((m : ℝ) + 2) ≤ K * Real.log ((m : ℝ) + 2) := by
        have hKb : K_big ≤ K := le_trans (by
          rw [le_div_iff₀ hlog2_pos]
          have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ K_big by positivity)
          linarith) (le_max_right _ _)
        exact mul_le_mul_of_nonneg_right hKb (le_of_lt hlogm2_pos)
      rw [← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (le_trans h2 h3) (le_of_lt hrtm_pos)
    have hnn_Su : 0 ≤ 2 * (a : ℝ) * (K_odd * C_rat + ((2 ^ u : ℕ) : ℝ)) / Real.sqrt (m : ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hlo_clt).1, (abs_le.mp hΦ_lo).1, hprob_lo, hSu_tail, h_err_le],
      by linarith [(abs_le.mp hhi_clt).2, (abs_le.mp hΦ_hi).2, hprob_hi, h_err_le, hnn_Su]⟩
  · -- Small `m < m_min`: trivial `|p - Φ(t)| ≤ 1 ≤ √m_min / √m ≤ K * log(m + 2) / √m`!
    have hlt : m < m_min := not_le.mp hlarge
    have habs1 : |probApIcc X a b (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ))) -
        gaussianCDF t| ≤ 1 := by
      have hp0 := probApIcc_nonneg X a b (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
      have hp1 := probApIcc_le_one X a b (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t * Real.sqrt (2 * (m : ℝ)))
      have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (m_min : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (le_of_lt hlt))
    have h1 : Real.sqrt (m_min : ℝ) ≤ K * Real.log ((m : ℝ) + 2) := by
      have hk := le_max_left (Real.sqrt (m_min : ℝ) / Real.log 2) (K_big / Real.log 2)
      have h2 := mul_le_mul_of_nonneg_right hk (le_of_lt hlogm2_pos)
      have h3 : (Real.sqrt (m_min : ℝ) / Real.log 2) * Real.log ((m : ℝ) + 2) ≥ Real.sqrt (m_min : ℝ) := by
        have h4 : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogm2_ge
        have h5 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg (m_min : ℝ))
        linarith [show Real.sqrt (m_min : ℝ) * (Real.log ((m : ℝ) + 2) / Real.log 2) =
          (Real.sqrt (m_min : ℝ) / Real.log 2) * Real.log ((m : ℝ) + 2) by ring]
      linarith
    have h2 : (1 : ℝ) ≤ K * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
      rw [one_le_div hrtm_pos]; linarith
    linarith

/-- Elementary algebraic equivalence between `log N + m log 3 - S_m log 2` and `log N - m log(4/3) - (S_m - 2 m) log 2`. -/
private theorem log_linear_drift_eq (x : ℝ) (m S : ℕ) :
    x + (m : ℝ) * Real.log 3 - (S : ℝ) * Real.log 2 =
      x - (m : ℝ) * Real.log (4 / 3 : ℝ) - ((S : ℝ) - 2 * (m : ℝ)) * Real.log 2 := by
  have h43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  rw [h43]; ring

/-- Elementary decay `X ^ (-δ) ≤ (1 / δ) / log X` for `δ > 0` and `X ≥ 2`. -/
private theorem rpow_neg_le_inv_log {δ : ℝ} (hδ : 0 < δ) {X : ℕ} (hX2 : 2 ≤ X) :
    (X : ℝ) ^ (-δ) ≤ (1 / δ) * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [Real.rpow_def_of_pos hX_pos, Real.rpow_neg_one, inv_eq_one_div,
    show Real.log (X : ℝ) * -δ = -(δ * Real.log (X : ℝ)) by ring, Real.exp_neg, inv_eq_one_div]
  have h1 : δ * Real.log (X : ℝ) ≤ Real.exp (δ * Real.log (X : ℝ)) := by
    linarith [Real.add_one_le_exp (δ * Real.log (X : ℝ))]
  have h2 := one_div_le_one_div_of_le (mul_pos hδ hlogX_pos) h1
  have h3 : 1 / (δ * Real.log (X : ℝ)) = (1 / δ) * (1 / Real.log (X : ℝ)) := by
    field_simp [ne_of_gt hδ, ne_of_gt hlogX_pos]
  linarith

/-- **Log-Orbit Gaussian CLT on Dyadic Residue Classes (`log_syracuseIter_clt_dyadicOddMod3`)**:
Uniform `O_c(1 / √m)` CLT for `(log S^m(N) - (log N - m log(4/3))) / (√(2m) log 2)` up to `c < 1 / log(4/3)`! -/
theorem log_syracuseIter_clt_dyadicOddMod3 {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m m₀ : ℕ}, 2 ≤ X → 1 ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (t : ℝ),
          |probDyadicOddMod3 X m₀ Z₀ (fun N =>
              (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
                (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t) -
            gaussianCDF t| ≤ K / Real.sqrt (m : ℝ) := by
  set δ : ℝ := (1 - c * Real.log (4 / 3 : ℝ)) / 3
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; have := (lt_div_iff₀ log_four_thirds_pos_clt).mp hclt; linarith
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_dyadicOddMod3 1 le_rfl hc0 hclt
  obtain ⟨K_clt, hK_clt_pos, hclt_S⟩ := syrVals_clt_dyadicOddMod3 hc0 hclt
  obtain ⟨K_lin, hK_lin_pos, hlin⟩ := probDyadicOddMod3_log_orbit_approx 1 le_rfl hc0 hclt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_rat : ℝ := Real.sqrt c / Real.sqrt (Real.log 2)
  have hC_rat_pos : 0 < C_rat := div_pos (Real.sqrt_pos.mpr hc0) (Real.sqrt_pos.mpr hlog2_pos)
  set L_ne : ℝ := max 4 (2 * K_tv)
  set K : ℝ := max (Real.sqrt (c * L_ne)) (K_clt + K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {X m m₀} hX2 hm1 hm hm₀ Z₀ t => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_ne ≤ Real.log (X : ℝ)
  · -- Verify `dyadicOddMod3 X m₀ Z₀` is nonempty so `prob P + prob (¬ P) = 1`!
    have hne : (dyadicOddMod3 X m₀ Z₀).Nonempty := by
      have ht := htv hX2 hm hm₀ Z₀ (fun _ => True)
      rw [syrSumLaw_true, Nat.cast_one] at ht
      have h1 : K_tv * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg_one, inv_eq_one_div, mul_one_div, div_le_iff₀ hlogX_pos]
        have : 2 * K_tv ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
        linarith
      have hpos : 0 < probDyadicOddMod3 X m₀ Z₀ (fun _ => True) := by linarith [(abs_le.mp ht).1]
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      unfold probDyadicOddMod3 at hpos
      rw [hempty] at hpos; simp at hpos
    set η : ℝ := (X : ℝ) ^ (-δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
    have hη_le : η ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
      have h1 := rpow_neg_le_inv_log hδ_pos hX2
      have h2 : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ 1 / Real.log 2 := by
        rw [Real.rpow_neg_one, inv_eq_one_div]
        exact one_div_le_one_div_of_le hlog2_pos (Real.log_le_log (by norm_num) (by exact_mod_cast hX2))
      have h3 : (X : ℝ) ^ (-δ) ≤ 1 / (δ * Real.log 2) := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / δ by positivity)
        have hrew : 1 / δ * (1 / Real.log 2) = 1 / (δ * Real.log 2) := by field_simp [ne_of_gt hδ_pos, ne_of_gt hlog2_pos]
        linarith
      have hrt_ge : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      dsimp only [η]
      calc
        (X : ℝ) ^ (-δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
            ≤ (1 / (δ * Real.log 2)) / (Real.sqrt (m : ℝ) * Real.log 2) :=
              div_le_div₀ (by positivity) h3 (by positivity) (mul_le_mul_of_nonneg_right hrt_ge (le_of_lt hlog2_pos))
        _ = (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
              field_simp [ne_of_gt hδ_pos, ne_of_gt hlog2_pos, ne_of_gt hrtm_pos]
    set P_log : ℕ → Prop := fun N =>
      (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
        (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t
    -- Upper bound: `P_log N → ¬ (S_m < 2m + (-t)√(2m))` → `¬ (S_m ≤ 2m + (-t - 1/√(2m))√(2m))`!
    set t_u : ℝ := -t - 1 / Real.sqrt (2 * (m : ℝ))
    have hup : probDyadicOddMod3 X m₀ Z₀ P_log ≤
        1 - probDyadicOddMod3 X m₀ Z₀ (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ))) := by
      have hcompl := probDyadicOddMod3_add_compl hne.card_pos
        (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)))
      have hmono : probDyadicOddMod3 X m₀ Z₀ P_log ≤
          probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)))) := by
        apply probDyadicOddMod3_mono; intro N hN hP
        have hoddN : Odd N := by
          unfold dyadicOddMod3 at hN
          exact (Finset.mem_filter.mp hN).2.1
        have hlin_ge := log_syracuseIter_ge_linear (k := m) hoddN
        rw [log_linear_drift_eq (Real.log (N : ℝ)) m (syracuseVals m N).sum] at hlin_ge
        have hP' : Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ)) ≤
            t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) := (div_le_iff₀ (by positivity)).mp hP
        have hS_ge : 2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ)) ≤ ((syracuseVals m N).sum : ℝ) := by
          have hmul : (2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ))) * Real.log 2 ≤ ((syracuseVals m N).sum : ℝ) * Real.log 2 := by
            linarith
          exact le_of_mul_le_mul_right hmul hlog2_pos
        intro hle
        have htu_eq : 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)) = 2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ)) - 1 := by
          dsimp only [t_u]; field_simp [ne_of_gt hrt2m_pos]; ring
        linarith
      linarith
    -- Lower bound: outside `hlin` bad set, `¬ (S_m ≤ 2m + (η - t)√(2m))` → `P_log N`!
    set t_l : ℝ := η - t
    have hlo : 1 - probDyadicOddMod3 X m₀ Z₀ (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ))) -
        K_lin * C_rat / Real.sqrt (m : ℝ) ≤ probDyadicOddMod3 X m₀ Z₀ P_log := by
      have hbad := hlin hX2 hm hm₀ Z₀
      rw [Nat.cast_one] at hbad
      have hinvX := inv_log_le_div_sqrt_m hc0 hX2 hm1 hm
      have hbad_bd :
          probDyadicOddMod3 X m₀ Z₀ (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
            Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
          K_lin * C_rat / Real.sqrt (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hinvX (le_of_lt hK_lin_pos)
        linarith [show K_lin * (C_rat / Real.sqrt (m : ℝ)) = K_lin * C_rat / Real.sqrt (m : ℝ) by ring]
      have hcompl := probDyadicOddMod3_add_compl hne.card_pos
        (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))
      have hunion :
          probDyadicOddMod3 X m₀ Z₀ (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))) ≤
            probDyadicOddMod3 X m₀ Z₀ P_log +
              probDyadicOddMod3 X m₀ Z₀ (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
                Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
        unfold probDyadicOddMod3
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have hsub : (dyadicOddMod3 X m₀ Z₀).filter (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))) ⊆
            (dyadicOddMod3 X m₀ Z₀).filter P_log ∪
              (dyadicOddMod3 X m₀ Z₀).filter (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
                Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
          intro N hN
          rcases Finset.mem_filter.mp hN with ⟨hmem, hnot⟩
          rw [Finset.mem_union]
          by_cases hgood : ∃ j ≤ m, (X : ℝ) ^ (-δ) <
              Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hgood⟩)
          · left
            refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
            push Not at hgood
            have hm_good := hgood m le_rfl
            rw [log_linear_drift_eq (Real.log (N : ℝ)) m (syracuseVals m N).sum] at hm_good
            have hS_gt : 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)) < ((syracuseVals m N).sum : ℝ) := not_le.mp hnot
            dsimp only [P_log]; rw [div_le_iff₀ (by positivity)]
            have hη_eq : η * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) = (X : ℝ) ^ (-δ) := by
              dsimp only [η]; rw [div_mul_cancel₀ _ (by positivity)]
            have hmul : (t_l * Real.sqrt (2 * (m : ℝ))) * Real.log 2 < (((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2 := by
              exact mul_lt_mul_of_pos_right (by linarith) hlog2_pos
            have hrew : (t_l * Real.sqrt (2 * (m : ℝ))) * Real.log 2 =
                (X : ℝ) ^ (-δ) - t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) := by
              dsimp only [t_l]; linarith [show (η - t) * Real.sqrt (2 * (m : ℝ)) * Real.log 2 =
                η * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) - t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) by ring]
            linarith
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      linarith
    have hclt_u := hclt_S hX2 hm1 hm hm₀ Z₀ t_u
    have hclt_l := hclt_S hX2 hm1 hm hm₀ Z₀ t_l
    have hlip_u : |gaussianCDF t_u - gaussianCDF (-t)| ≤ 1 / Real.sqrt (m : ℝ) := by
      have h1 := gaussianCDF_lipschitz t_u (-t)
      have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
      have hdist : |t_u - (-t)| = 1 / Real.sqrt (2 * (m : ℝ)) := by
        dsimp only [t_u]; rw [show -t - 1 / Real.sqrt (2 * (m : ℝ)) - -t = -(1 / Real.sqrt (2 * (m : ℝ))) by ring,
          abs_neg, abs_of_pos (by positivity)]
      have hinv2 : |t_u - (-t)| ≤ 1 / Real.sqrt (m : ℝ) := by
        rw [hdist]; exact one_div_le_one_div_of_le hrtm_pos (Real.sqrt_le_sqrt (by linarith))
      have h2 := mul_le_mul hinv1 hinv2 (abs_nonneg _) (by norm_num)
      linarith
    have hlip_l : |gaussianCDF t_l - gaussianCDF (-t)| ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
      have h1 := gaussianCDF_lipschitz t_l (-t)
      have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
      have hdist : |t_l - (-t)| = η := by
        dsimp only [t_l]; rw [show η - t - -t = η by ring, abs_of_nonneg (by dsimp only [η]; positivity)]
      have h2 := mul_le_mul hinv1 (show |t_l - (-t)| ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) by
        rw [hdist]; exact hη_le) (abs_nonneg _) (by norm_num)
      linarith
    rw [gaussianCDF_neg] at hlip_u hlip_l
    have hK_bd : (K_clt + K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.sqrt (m : ℝ) ≤
        K / Real.sqrt (m : ℝ) :=
      div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hrtm_pos)
    have hadd1 : K_clt / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) ≤
        (K_clt + K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.sqrt (m : ℝ) := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ (le_of_lt hrtm_pos)
      have : 0 ≤ K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) := by positivity
      linarith
    have hadd2 : K_clt / Real.sqrt (m : ℝ) + K_lin * C_rat / Real.sqrt (m : ℝ) +
        (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) ≤
        (K_clt + K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.sqrt (m : ℝ) := by
      rw [← add_div, ← add_div]; apply div_le_div_of_nonneg_right _ (le_of_lt hrtm_pos); linarith
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hclt_l).2, (abs_le.mp hlip_l).2, hlo, hadd2, hK_bd],
      by linarith [(abs_le.mp hclt_u).1, (abs_le.mp hlip_u).1, hup, hadd1, hK_bd]⟩
  · -- Small `X` (`log X < L_ne`): `m ≤ c * L_ne`, so `1 ≤ √(c * L_ne) / √m ≤ K / √m`!
    have hlt : Real.log (X : ℝ) < L_ne := not_le.mp hlarge
    have hm_le : (m : ℝ) ≤ c * L_ne := by
      have h1 : (m : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm
      have h2 := Nat.floor_le (show 0 ≤ c * Real.log (X : ℝ) by positivity)
      nlinarith
    have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (c * L_ne) := Real.sqrt_le_sqrt hm_le
    have habs1 : |probDyadicOddMod3 X m₀ Z₀ (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t) - gaussianCDF t| ≤ 1 := by
      have hp0 := probDyadicOddMod3_nonneg X m₀ Z₀ (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t)
      have hp1 := probDyadicOddMod3_le_one X m₀ Z₀ (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t)
      have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : (1 : ℝ) ≤ K / Real.sqrt (m : ℝ) := by
      rw [one_le_div hrtm_pos]; exact le_trans hrt_le (le_max_left _ _)
    linarith

/-- **Corollary 6.2 (`log_syracuseIter_clt_odd_Icc`) — Log-Orbit Gaussian CLT on ALL Odd `N ∈ [1, X]`**:
For EVERY `0 < c < 1 / log(4/3) ≈ 3.47606`, `(log S^m(N) - (log N - m log(4/3))) / (√(2m) log 2)`
converges to `Φ(t)` at the optimal Berry–Esseen rate `O_c(1 / √m)` uniformly in `t : ℝ`! -/
theorem log_syracuseIter_clt_odd_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → 1 ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ t : ℝ,
        |probOddIcc X (fun N =>
            (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
              (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t) -
          gaussianCDF t| ≤ K / Real.sqrt (m : ℝ) := by
  set δ : ℝ := (1 - c * Real.log (4 / 3 : ℝ)) / 4
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; have := (lt_div_iff₀ log_four_thirds_pos_clt).mp hclt; linarith
  obtain ⟨K_clt, hK_clt_pos, hclt_S⟩ := syrVals_clt_odd_Icc hc0 hclt
  obtain ⟨K_lin, hK_lin_pos, hlin⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc0 hclt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_rat : ℝ := Real.sqrt c / Real.sqrt (Real.log 2)
  have hC_rat_pos : 0 < C_rat := div_pos (Real.sqrt_pos.mpr hc0) (Real.sqrt_pos.mpr hlog2_pos)
  set K : ℝ := K_clt + K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2
  refine ⟨K, by positivity, fun {X m} hX2 hm1 hm t => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  set η : ℝ := (X : ℝ) ^ (-δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
  have hη_le : η ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
    have h1 := rpow_neg_le_inv_log hδ_pos hX2
    have h2 : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ 1 / Real.log 2 := by
      rw [Real.rpow_neg_one, inv_eq_one_div]
      exact one_div_le_one_div_of_le hlog2_pos (Real.log_le_log (by norm_num) (by exact_mod_cast hX2))
    have h3 : (X : ℝ) ^ (-δ) ≤ 1 / (δ * Real.log 2) := by
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / δ by positivity)
      have hrew : 1 / δ * (1 / Real.log 2) = 1 / (δ * Real.log 2) := by field_simp [ne_of_gt hδ_pos, ne_of_gt hlog2_pos]
      linarith
    have hrt_ge : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    dsimp only [η]
    calc
      (X : ℝ) ^ (-δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
          ≤ (1 / (δ * Real.log 2)) / (Real.sqrt (m : ℝ) * Real.log 2) :=
            div_le_div₀ (by positivity) h3 (by positivity) (mul_le_mul_of_nonneg_right hrt_ge (le_of_lt hlog2_pos))
      _ = (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
            field_simp [ne_of_gt hδ_pos, ne_of_gt hlog2_pos, ne_of_gt hrtm_pos]
  set P_log : ℕ → Prop := fun N =>
    (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
      (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t
  set t_u : ℝ := -t - 1 / Real.sqrt (2 * (m : ℝ))
  have hup : probOddIcc X P_log ≤
      1 - probOddIcc X (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ))) := by
    have hcompl := probOddIcc_add_compl (show 1 ≤ X by omega)
      (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)))
    have hmono : probOddIcc X P_log ≤
        probOddIcc X (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)))) := by
      apply probOddIcc_mono; intro N hN hP
      have hoddN : Odd N := (Finset.mem_filter.mp hN).2
      have hlin_ge := log_syracuseIter_ge_linear (k := m) hoddN
      rw [log_linear_drift_eq (Real.log (N : ℝ)) m (syracuseVals m N).sum] at hlin_ge
      have hP' : Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ)) ≤
          t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) := (div_le_iff₀ (by positivity)).mp hP
      have hS_ge : 2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ)) ≤ ((syracuseVals m N).sum : ℝ) := by
        have hmul : (2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ))) * Real.log 2 ≤ ((syracuseVals m N).sum : ℝ) * Real.log 2 := by
          linarith
        exact le_of_mul_le_mul_right hmul hlog2_pos
      intro hle
      have htu_eq : 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)) = 2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ)) - 1 := by
        dsimp only [t_u]; field_simp [ne_of_gt hrt2m_pos]; ring
      linarith
    linarith
  set t_l : ℝ := η - t
  have hlo : 1 - probOddIcc X (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ))) -
      K_lin * C_rat / Real.sqrt (m : ℝ) ≤ probOddIcc X P_log := by
    have hbad := hlin hX2 hm
    rw [Nat.cast_one] at hbad
    have hinvX := inv_log_le_div_sqrt_m hc0 hX2 hm1 hm
    have hbad_bd :
        probOddIcc X (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
        K_lin * C_rat / Real.sqrt (m : ℝ) := by
      have := mul_le_mul_of_nonneg_left hinvX (le_of_lt hK_lin_pos)
      linarith [show K_lin * (C_rat / Real.sqrt (m : ℝ)) = K_lin * C_rat / Real.sqrt (m : ℝ) by ring]
    have hcompl := probOddIcc_add_compl (show 1 ≤ X by omega)
      (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))
    have hunion :
        probOddIcc X (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))) ≤
          probOddIcc X P_log +
            probOddIcc X (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
              Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
      unfold probOddIcc
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hsub : (oddIcc X).filter (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))) ⊆
          (oddIcc X).filter P_log ∪
            (oddIcc X).filter (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
              Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
        intro N hN
        rcases Finset.mem_filter.mp hN with ⟨hmem, hnot⟩
        rw [Finset.mem_union]
        by_cases hgood : ∃ j ≤ m, (X : ℝ) ^ (-δ) <
            Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hgood⟩)
        · left
          refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
          push Not at hgood
          have hm_good := hgood m le_rfl
          rw [log_linear_drift_eq (Real.log (N : ℝ)) m (syracuseVals m N).sum] at hm_good
          have hS_gt : 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)) < ((syracuseVals m N).sum : ℝ) := not_le.mp hnot
          dsimp only [P_log]; rw [div_le_iff₀ (by positivity)]
          have hη_eq : η * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) = (X : ℝ) ^ (-δ) := by
            dsimp only [η]; rw [div_mul_cancel₀ _ (by positivity)]
          have hmul : (t_l * Real.sqrt (2 * (m : ℝ))) * Real.log 2 < (((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2 :=
            mul_lt_mul_of_pos_right (by linarith) hlog2_pos
          have hrew : (t_l * Real.sqrt (2 * (m : ℝ))) * Real.log 2 =
              (X : ℝ) ^ (-δ) - t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) := by
            dsimp only [t_l]; linarith [show (η - t) * Real.sqrt (2 * (m : ℝ)) * Real.log 2 =
              η * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) - t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) by ring]
          linarith
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    linarith
  have hclt_u := hclt_S hX2 hm1 hm t_u
  have hclt_l := hclt_S hX2 hm1 hm t_l
  have hlip_u : |gaussianCDF t_u - gaussianCDF (-t)| ≤ 1 / Real.sqrt (m : ℝ) := by
    have h1 := gaussianCDF_lipschitz t_u (-t)
    have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
    have hdist : |t_u - (-t)| = 1 / Real.sqrt (2 * (m : ℝ)) := by
      dsimp only [t_u]; rw [show -t - 1 / Real.sqrt (2 * (m : ℝ)) - -t = -(1 / Real.sqrt (2 * (m : ℝ))) by ring,
        abs_neg, abs_of_pos (by positivity)]
    have hinv2 : |t_u - (-t)| ≤ 1 / Real.sqrt (m : ℝ) := by
      rw [hdist]; exact one_div_le_one_div_of_le hrtm_pos (Real.sqrt_le_sqrt (by linarith))
    have h2 := mul_le_mul hinv1 hinv2 (abs_nonneg _) (by norm_num)
    linarith
  have hlip_l : |gaussianCDF t_l - gaussianCDF (-t)| ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
    have h1 := gaussianCDF_lipschitz t_l (-t)
    have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
    have hdist : |t_l - (-t)| = η := by
      dsimp only [t_l]; rw [show η - t - -t = η by ring, abs_of_nonneg (by dsimp only [η]; positivity)]
    have h2 := mul_le_mul hinv1 (show |t_l - (-t)| ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) by
      rw [hdist]; exact hη_le) (abs_nonneg _) (by norm_num)
    linarith
  rw [gaussianCDF_neg] at hlip_u hlip_l
  have hadd1 : K_clt / Real.sqrt (m : ℝ) + 1 / Real.sqrt (m : ℝ) ≤ K / Real.sqrt (m : ℝ) := by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ (le_of_lt hrtm_pos); dsimp only [K]
    have : 0 ≤ K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) := by positivity
    linarith
  have hadd2 : K_clt / Real.sqrt (m : ℝ) + K_lin * C_rat / Real.sqrt (m : ℝ) +
      (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) ≤ K / Real.sqrt (m : ℝ) := by
    rw [← add_div, ← add_div]; apply div_le_div_of_nonneg_right _ (le_of_lt hrtm_pos); dsimp only [K]; linarith
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hclt_l).2, (abs_le.mp hlip_l).2, hlo, hadd2],
    by linarith [(abs_le.mp hclt_u).1, (abs_le.mp hlip_u).1, hup, hadd1]⟩

/-- **Corollary 6.2 (`log_syracuseIter_clt_ap_two_three_pow`) — Log-Orbit Gaussian CLT on `2^u 3^v`-APs**:
For EVERY `u ≥ 1`, `v : ℕ`, odd `b`, and `0 < c < 1 / log(4/3)`, the normalized log-orbit obeys
the standard Gaussian CLT with uniform rate `O_{c, u, v}(log(m + 2) / √m)`! -/
theorem log_syracuseIter_clt_ap_two_three_pow (u v b : ℕ) (hu : 1 ≤ u) (hb : Odd b)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → 1 ≤ m → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ t : ℝ,
        |probApIcc X (2 ^ u * 3 ^ v) b (fun N =>
            (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
              (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t) -
          gaussianCDF t| ≤ K * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := by dsimp only [a]; exact Nat.mul_pos (pow_pos (by norm_num) u) (pow_pos (by norm_num) v)
  have h2a : 2 ∣ a := by
    dsimp only [a]
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    exact ⟨2 ^ u' * 3 ^ v, by ring⟩
  set δ : ℝ := (1 - c * Real.log (4 / 3 : ℝ)) / 4
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; have := (lt_div_iff₀ log_four_thirds_pos_clt).mp hclt; linarith
  obtain ⟨K_clt, hK_clt_pos, hclt_S⟩ := syrVals_clt_ap_two_three_pow u v b hu hb hc0 hclt
  obtain ⟨K_lin, hK_lin_pos, hlin⟩ := probApIcc_log_orbit_approx 1 le_rfl ha1 h2a hb hc0 hclt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_rat : ℝ := Real.sqrt c / Real.sqrt (Real.log 2)
  have hC_rat_pos : 0 < C_rat := div_pos (Real.sqrt_pos.mpr hc0) (Real.sqrt_pos.mpr hlog2_pos)
  set X_min : ℕ := 4 * a + 4
  set K : ℝ := max (Real.sqrt (c * Real.log (X_min : ℝ) + 1) / Real.log 2)
    (K_clt + (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.log 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {X m} hX2 hm1 hm t => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hlogm2_ge : Real.log 2 ≤ Real.log ((m : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlogm2_pos : 0 < Real.log ((m : ℝ) + 2) := lt_of_lt_of_le hlog2_pos hlogm2_ge
  by_cases hX_ge : X_min ≤ X
  · have hne : (apIcc X a b).Nonempty := by
      have hcard := (card_apIcc_bounds ha1 X b).1
      have hpos : 0 < (apIcc X a b).card := by
        have hX4 : (4 * a : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 4 * a ≤ X by dsimp only [X_min] at hX_ge; omega)
        have hdiv : (4 : ℝ) ≤ (X : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; linarith
        have hR : (0 : ℝ) < ((apIcc X a b).card : ℝ) := by linarith
        exact_mod_cast hR
      exact Finset.card_pos.mp hpos
    set η : ℝ := (X : ℝ) ^ (-δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
    have hη_le : η ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
      have h1 := rpow_neg_le_inv_log hδ_pos hX2
      have h2 : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ 1 / Real.log 2 := by
        rw [Real.rpow_neg_one, inv_eq_one_div]
        exact one_div_le_one_div_of_le hlog2_pos (Real.log_le_log (by norm_num) (by exact_mod_cast hX2))
      have h3 : (X : ℝ) ^ (-δ) ≤ 1 / (δ * Real.log 2) := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 / δ by positivity)
        have hrew : 1 / δ * (1 / Real.log 2) = 1 / (δ * Real.log 2) := by field_simp [ne_of_gt hδ_pos, ne_of_gt hlog2_pos]
        linarith
      have hrt_ge : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      dsimp only [η]
      calc
        (X : ℝ) ^ (-δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
            ≤ (1 / (δ * Real.log 2)) / (Real.sqrt (m : ℝ) * Real.log 2) :=
              div_le_div₀ (by positivity) h3 (by positivity) (mul_le_mul_of_nonneg_right hrt_ge (le_of_lt hlog2_pos))
        _ = (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
              field_simp [ne_of_gt hδ_pos, ne_of_gt hlog2_pos, ne_of_gt hrtm_pos]
    set P_log : ℕ → Prop := fun N =>
      (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
        (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t
    set t_u : ℝ := -t - 1 / Real.sqrt (2 * (m : ℝ))
    have hup : probApIcc X a b P_log ≤
        1 - probApIcc X a b (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ))) := by
      have hcompl := probApIcc_add_compl hne
        (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)))
      have hmono : probApIcc X a b P_log ≤
          probApIcc X a b (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)))) := by
        apply probApIcc_mono; intro N hN hP
        have hoddN : Odd N := by
          have hmod := (Finset.mem_filter.mp hN).2
          rcases h2a with ⟨k, hk⟩
          have h2 : N % 2 = b % 2 := by
            have := congrArg (· % 2) hmod
            simpa [hk, Nat.mod_mod_of_dvd _ (show 2 ∣ 2 * k by exact dvd_mul_right 2 k)] using this
          exact Nat.odd_iff.mpr (by rw [h2]; exact Nat.odd_iff.mp hb)
        have hlin_ge := log_syracuseIter_ge_linear (k := m) hoddN
        rw [log_linear_drift_eq (Real.log (N : ℝ)) m (syracuseVals m N).sum] at hlin_ge
        have hP' : Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ)) ≤
            t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) := (div_le_iff₀ (by positivity)).mp hP
        have hS_ge : 2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ)) ≤ ((syracuseVals m N).sum : ℝ) := by
          have hmul : (2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ))) * Real.log 2 ≤ ((syracuseVals m N).sum : ℝ) * Real.log 2 := by
            linarith
          exact le_of_mul_le_mul_right hmul hlog2_pos
        intro hle
        have htu_eq : 2 * (m : ℝ) + t_u * Real.sqrt (2 * (m : ℝ)) = 2 * (m : ℝ) + (-t) * Real.sqrt (2 * (m : ℝ)) - 1 := by
          dsimp only [t_u]; field_simp [ne_of_gt hrt2m_pos]; ring
        linarith
      linarith
    set t_l : ℝ := η - t
    have hlo : 1 - probApIcc X a b (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ))) -
        K_lin * C_rat / Real.sqrt (m : ℝ) ≤ probApIcc X a b P_log := by
      have hbad := hlin hX2 hm
      rw [Nat.cast_one] at hbad
      have hinvX := inv_log_le_div_sqrt_m hc0 hX2 hm1 hm
      have hbad_bd :
          probApIcc X a b (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
            Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
          K_lin * C_rat / Real.sqrt (m : ℝ) := by
        have := mul_le_mul_of_nonneg_left hinvX (le_of_lt hK_lin_pos)
        linarith [show K_lin * (C_rat / Real.sqrt (m : ℝ)) = K_lin * C_rat / Real.sqrt (m : ℝ) by ring]
      have hcompl := probApIcc_add_compl hne
        (fun N => ((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))
      have hunion :
          probApIcc X a b (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))) ≤
            probApIcc X a b P_log +
              probApIcc X a b (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
                Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
        unfold probApIcc
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have hsub : (apIcc X a b).filter (fun N => ¬ (((syracuseVals m N).sum : ℝ) ≤ 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)))) ⊆
            (apIcc X a b).filter P_log ∪
              (apIcc X a b).filter (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ) <
                Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
          intro N hN
          rcases Finset.mem_filter.mp hN with ⟨hmem, hnot⟩
          rw [Finset.mem_union]
          by_cases hgood : ∃ j ≤ m, (X : ℝ) ^ (-δ) <
              Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
          · exact Or.inr (Finset.mem_filter.mpr ⟨hmem, hgood⟩)
          · left
            refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
            push Not at hgood
            have hm_good := hgood m le_rfl
            rw [log_linear_drift_eq (Real.log (N : ℝ)) m (syracuseVals m N).sum] at hm_good
            have hS_gt : 2 * (m : ℝ) + t_l * Real.sqrt (2 * (m : ℝ)) < ((syracuseVals m N).sum : ℝ) := not_le.mp hnot
            dsimp only [P_log]; rw [div_le_iff₀ (by positivity)]
            have hη_eq : η * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) = (X : ℝ) ^ (-δ) := by
              dsimp only [η]; rw [div_mul_cancel₀ _ (by positivity)]
            have hmul : (t_l * Real.sqrt (2 * (m : ℝ))) * Real.log 2 < (((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2 :=
              mul_lt_mul_of_pos_right (by linarith) hlog2_pos
            have hrew : (t_l * Real.sqrt (2 * (m : ℝ))) * Real.log 2 =
                (X : ℝ) ^ (-δ) - t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) := by
              dsimp only [t_l]; linarith [show (η - t) * Real.sqrt (2 * (m : ℝ)) * Real.log 2 =
                η * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) - t * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) by ring]
            linarith
        exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      linarith
    have hclt_u := hclt_S hX2 hm1 hm t_u
    have hclt_l := hclt_S hX2 hm1 hm t_l
    have hlip_u : |gaussianCDF t_u - gaussianCDF (-t)| ≤ 1 / Real.sqrt (m : ℝ) := by
      have h1 := gaussianCDF_lipschitz t_u (-t)
      have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
      have hdist : |t_u - (-t)| = 1 / Real.sqrt (2 * (m : ℝ)) := by
        dsimp only [t_u]; rw [show -t - 1 / Real.sqrt (2 * (m : ℝ)) - -t = -(1 / Real.sqrt (2 * (m : ℝ))) by ring,
          abs_neg, abs_of_pos (by positivity)]
      have hinv2 : |t_u - (-t)| ≤ 1 / Real.sqrt (m : ℝ) := by
        rw [hdist]; exact one_div_le_one_div_of_le hrtm_pos (Real.sqrt_le_sqrt (by linarith))
      have h2 := mul_le_mul hinv1 hinv2 (abs_nonneg _) (by norm_num)
      linarith
    have hlip_l : |gaussianCDF t_l - gaussianCDF (-t)| ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) := by
      have h1 := gaussianCDF_lipschitz t_l (-t)
      have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
        rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
      have hdist : |t_l - (-t)| = η := by
        dsimp only [t_l]; rw [show η - t - -t = η by ring, abs_of_nonneg (by dsimp only [η]; positivity)]
      have h2 := mul_le_mul hinv1 (show |t_l - (-t)| ≤ (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) by
        rw [hdist]; exact hη_le) (abs_nonneg _) (by norm_num)
      linarith
    rw [gaussianCDF_neg] at hlip_u hlip_l
    have h1_le_rat : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogm2_ge
    have hbd_all :
        K_clt * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) +
          (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.sqrt (m : ℝ) ≤
        K * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
      have hnum : K_clt * Real.log ((m : ℝ) + 2) + (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) ≤
          K * Real.log ((m : ℝ) + 2) := by
        have hk := le_max_right (Real.sqrt (c * Real.log (X_min : ℝ) + 1) / Real.log 2)
          (K_clt + (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.log 2)
        have hm2 := mul_le_mul_of_nonneg_right hk (le_of_lt hlogm2_pos)
        have h3 := mul_le_mul_of_nonneg_left h1_le_rat (show 0 ≤ K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2 by positivity)
        have hrew : (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.log 2 * Real.log ((m : ℝ) + 2) =
            (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) * (Real.log ((m : ℝ) + 2) / Real.log 2) := by ring
        linarith
      rw [← add_div]; exact div_le_div_of_nonneg_right hnum (le_of_lt hrtm_pos)
    have hnn1 : 0 ≤ (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 1) / Real.sqrt (m : ℝ) := by positivity
    have hadd1 : (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.sqrt (m : ℝ) =
        1 / Real.sqrt (m : ℝ) + (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 1) / Real.sqrt (m : ℝ) := by ring
    have hadd2 : K_lin * C_rat / Real.sqrt (m : ℝ) + (1 / (δ * Real.log 2 * Real.log 2)) / Real.sqrt (m : ℝ) ≤
        (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.sqrt (m : ℝ) := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ (le_of_lt hrtm_pos); linarith
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hclt_l).2, (abs_le.mp hlip_l).2, hlo, hadd2, hbd_all],
      by linarith [(abs_le.mp hclt_u).1, (abs_le.mp hlip_u).1, hup, hadd1, hnn1, hbd_all]⟩
  · -- Small `X < X_min`: `m ≤ c * log X_min`, trivial `1 ≤ √(c log X_min + 1) / √m ≤ K * log(m + 2) / √m`!
    have hlt : X < X_min := not_le.mp hX_ge
    have hm_le : (m : ℝ) ≤ c * Real.log (X_min : ℝ) + 1 := by
      have h1 : (m : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm
      have h2 := Nat.floor_le (show 0 ≤ c * Real.log (X : ℝ) by
        have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega)); positivity)
      have h3 : Real.log (X : ℝ) ≤ Real.log (X_min : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast (le_of_lt hlt))
      nlinarith
    have hrt_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (c * Real.log (X_min : ℝ) + 1) := Real.sqrt_le_sqrt hm_le
    have habs1 : |probApIcc X a b (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t) - gaussianCDF t| ≤ 1 := by
      have hp0 := probApIcc_nonneg X a b (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t)
      have hp1 := probApIcc_le_one X a b (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ t)
      have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : Real.sqrt (c * Real.log (X_min : ℝ) + 1) ≤ K * Real.log ((m : ℝ) + 2) := by
      have hk := le_max_left (Real.sqrt (c * Real.log (X_min : ℝ) + 1) / Real.log 2)
        (K_clt + (K_lin * C_rat + 1 / (δ * Real.log 2 * Real.log 2) + 2) / Real.log 2)
      have h2 := mul_le_mul_of_nonneg_right hk (le_of_lt hlogm2_pos)
      have h3 : (1 : ℝ) ≤ Real.log ((m : ℝ) + 2) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogm2_ge
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (c * Real.log (X_min : ℝ) + 1))
      have hrew : Real.sqrt (c * Real.log (X_min : ℝ) + 1) / Real.log 2 * Real.log ((m : ℝ) + 2) =
          Real.sqrt (c * Real.log (X_min : ℝ) + 1) * (Real.log ((m : ℝ) + 2) / Real.log 2) := by ring
      linarith
    have h2 : (1 : ℝ) ≤ K * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
      rw [one_le_div hrtm_pos]; linarith
    linarith

end LogOrbitCLT


/-!
## 4. Tier 2 Lagarias–Weiss (1992) Stopping-Time CLTs & Superpolynomial Diffusive Concentration

We define the canonical Lagarias–Weiss (1992) stopping-time mean and standard deviation constants
for Syracuse (`syrMu`, `syrSigma`), compressed Collatz (`compMu`, `compSigma`), and standard Collatz
(`collatzMu`, `collatzSigma`), together with the natural density `probIcc` on `[1, X]`.
-/

section LagariasWeissCLT

/-- Canonical Lagarias–Weiss Syracuse stopping-time mean constant `1 / log(4/3) ≈ 3.476059`. -/
noncomputable def syrMu : ℝ := 1 / Real.log (4 / 3 : ℝ)

/-- Canonical Lagarias–Weiss Syracuse stopping-time std constant `√2 log 2 / (log(4/3))^(3/2) ≈ 6.352889`. -/
noncomputable def syrSigma : ℝ :=
  Real.sqrt 2 * Real.log 2 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))

/-- Canonical Lagarias–Weiss compressed Collatz stopping-time mean constant `2 / log(4/3) ≈ 6.952119`. -/
noncomputable def compMu : ℝ := 2 / Real.log (4 / 3 : ℝ)

/-- Canonical Lagarias–Weiss compressed Collatz stopping-time std constant `√2 log 3 / (log(4/3))^(3/2) ≈ 10.069091`. -/
noncomputable def compSigma : ℝ :=
  Real.sqrt 2 * Real.log 3 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))

/-- Canonical Lagarias–Weiss standard Collatz stopping-time mean constant `3 / log(4/3) ≈ 10.428178`. -/
noncomputable def collatzMu : ℝ := 3 / Real.log (4 / 3 : ℝ)

/-- Canonical Lagarias–Weiss standard Collatz stopping-time std constant `√2 log 6 / (log(4/3))^(3/2) ≈ 16.421980`. -/
noncomputable def collatzSigma : ℝ :=
  Real.sqrt 2 * Real.log 6 / (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)))

/-- Empirical natural density on all positive integers `{1, ..., X}`:
`probIcc X P = #{n ∈ [1, X] : P n} / X`. -/
noncomputable def probIcc (X : ℕ) (P : ℕ → Prop) : ℝ :=
  open Classical in (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ)

theorem syrMu_pos : 0 < syrMu :=
  div_pos one_pos log_four_thirds_pos_clt

theorem syrSigma_pos : 0 < syrSigma := by
  unfold syrSigma
  have h1 : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  positivity

theorem compMu_pos : 0 < compMu :=
  div_pos (by norm_num) log_four_thirds_pos_clt

theorem compSigma_pos : 0 < compSigma := by
  unfold compSigma
  have h1 : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h2 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  positivity

theorem collatzMu_pos : 0 < collatzMu :=
  div_pos (by norm_num) log_four_thirds_pos_clt

theorem collatzSigma_pos : 0 < collatzSigma := by
  unfold collatzSigma
  have h1 : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h2 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  positivity

private theorem log_four_thirds_eq_two_log2_sub_log3 :
    Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num

private theorem log_six_eq_log2_add_log3 :
    Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

private theorem syrMu_comp_ident :
    (compMu * Real.log 2 - 1) / Real.log 3 = syrMu := by
  unfold compMu syrMu
  have h43 : Real.log (4 / 3 : ℝ) ≠ 0 := ne_of_gt log_four_thirds_pos_clt
  have h3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have heq : 2 * Real.log 2 - Real.log (4 / 3 : ℝ) = Real.log 3 := by
    linarith [log_four_thirds_eq_two_log2_sub_log3]
  rw [div_mul_eq_mul_div, div_sub_one h43, heq, div_div, mul_comm (Real.log (4 / 3 : ℝ)) (Real.log 3),
    div_mul_eq_div_div, div_self h3]

private theorem syrSigma_comp_ident :
    compSigma * Real.log 2 / Real.log 3 = syrSigma := by
  unfold compSigma syrSigma
  have h3 : Real.log 3 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [div_mul_eq_mul_div, div_div, mul_comm (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ))) (Real.log 3),
    ← div_div]
  congr 1
  rw [mul_assoc, mul_comm (Real.log 3) (Real.log 2), ← mul_assoc, mul_div_cancel_right₀ _ h3]

private theorem syrMu_collatz_ident :
    (collatzMu * Real.log 2 - 1) / Real.log 6 = syrMu := by
  unfold collatzMu syrMu
  have h43 : Real.log (4 / 3 : ℝ) ≠ 0 := ne_of_gt log_four_thirds_pos_clt
  have h6 : Real.log 6 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have heq : 3 * Real.log 2 - Real.log (4 / 3 : ℝ) = Real.log 6 := by
    linarith [log_four_thirds_eq_two_log2_sub_log3, log_six_eq_log2_add_log3]
  rw [div_mul_eq_mul_div, div_sub_one h43, heq, div_div, mul_comm (Real.log (4 / 3 : ℝ)) (Real.log 6),
    div_mul_eq_div_div, div_self h6]

private theorem syrSigma_collatz_ident :
    collatzSigma * Real.log 2 / Real.log 6 = syrSigma := by
  unfold collatzSigma syrSigma
  have h6 : Real.log 6 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  rw [div_mul_eq_mul_div, div_div, mul_comm (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ))) (Real.log 6),
    ← div_div]
  congr 1
  rw [mul_assoc, mul_comm (Real.log 6) (Real.log 2), ← mul_assoc, mul_div_cancel_right₀ _ h6]

theorem probIcc_nonneg (X : ℕ) (P : ℕ → Prop) : 0 ≤ probIcc X P := by
  classical
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem probIcc_le_one (X : ℕ) (P : ℕ → Prop) : probIcc X P ≤ 1 := by
  classical
  unfold probIcc
  by_cases hX : X = 0
  · subst hX; simp
  · have hpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
    rw [div_le_one hpos]
    have hcard : ((Finset.Icc 1 X).filter P).card ≤ (Finset.Icc 1 X).card :=
      Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hcard
    have hle : ((Finset.Icc 1 X).filter P).card ≤ X := by omega
    exact_mod_cast hle

theorem probIcc_mono (X : ℕ) {P Q : ℕ → Prop} (h : ∀ n ∈ Finset.Icc 1 X, P n → Q n) :
    probIcc X P ≤ probIcc X Q := by
  classical
  unfold probIcc
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hmem, hp⟩
    exact Finset.mem_filter.mpr ⟨hmem, h n hmem hp⟩)

theorem probIcc_congr (X : ℕ) {P Q : ℕ → Prop} (h : ∀ n ∈ Finset.Icc 1 X, P n ↔ Q n) :
    probIcc X P = probIcc X Q :=
  le_antisymm (probIcc_mono X fun n hn hp => (h n hn).mp hp)
    (probIcc_mono X fun n hn hq => (h n hn).mpr hq)

private theorem probIcc_add_compl {X : ℕ} (hX1 : 1 ≤ X) (P : ℕ → Prop) :
    probIcc X P + probIcc X (fun n => ¬ P n) = 1 := by
  classical
  unfold probIcc
  have hpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  rw [← add_div, div_eq_one_iff_eq (ne_of_gt hpos), ← Nat.cast_add]
  have hcard : ((Finset.Icc 1 X).filter P).card + ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card = X := by
    have h1 : ((Finset.Icc 1 X).filter P).card + ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card =
        (Finset.Icc 1 X).card := by
      convert Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X) P
    rw [h1, Nat.card_Icc]; omega
  convert congrArg (Nat.cast (R := ℝ)) hcard

/-- **Universal AP-to-`[1, X]` Domination (`probApIcc_le_of_probIcc`)**:
For EVERY modulus `a ≥ 1` and residue `b` with `4 * a ≤ X`,
`probApIcc X a b P ≤ 2 * a * probIcc X P`. -/
theorem probApIcc_le_of_probIcc {a b X : ℕ} (ha : 1 ≤ a) (hX : 4 * a ≤ X) (P : ℕ → Prop) :
    probApIcc X a b P ≤ 2 * (a : ℝ) * probIcc X P := by
  classical
  unfold probApIcc probIcc
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (apIcc X a b).filter P ⊆ (Finset.Icc 1 X).filter P := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hmem, hp⟩
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1, hp⟩
  have hcard_le : (((apIcc X a b).filter P).card : ℝ) ≤ (((Finset.Icc 1 X).filter P).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hcard_ap : (X : ℝ) / (2 * (a : ℝ)) ≤ ((apIcc X a b).card : ℝ) := by
    have hbd := (card_apIcc_bounds ha X b).1
    have hX4 : (4 * a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hge4 : (4 : ℝ) ≤ (X : ℝ) / (a : ℝ) := (le_div_iff₀ ha_pos).mpr (by linarith)
    have hrew : (X : ℝ) / (2 * (a : ℝ)) = ((X : ℝ) / (a : ℝ)) / 2 := by ring
    linarith
  have hap_pos : (0 : ℝ) < ((apIcc X a b).card : ℝ) :=
    lt_of_lt_of_le (div_pos hX_pos (by positivity)) hcard_ap
  rw [mul_div_assoc', div_le_div_iff₀ hap_pos hX_pos]
  have h1 := mul_le_mul_of_nonneg_right hcard_le (le_of_lt hX_pos)
  have h2 := mul_le_mul_of_nonneg_left hcard_ap (show 0 ≤ 2 * (a : ℝ) * (((Finset.Icc 1 X).filter P).card : ℝ) by positivity)
  have hrew : 2 * (a : ℝ) * (((Finset.Icc 1 X).filter P).card : ℝ) * ((X : ℝ) / (2 * (a : ℝ))) =
      (((Finset.Icc 1 X).filter P).card : ℝ) * (X : ℝ) := by
    have h2a_ne : (2 : ℝ) * (a : ℝ) ≠ 0 := by positivity
    calc 2 * (a : ℝ) * (((Finset.Icc 1 X).filter P).card : ℝ) * ((X : ℝ) / (2 * (a : ℝ)))
        = (((Finset.Icc 1 X).filter P).card : ℝ) * (2 * (a : ℝ) * ((X : ℝ) / (2 * (a : ℝ)))) := by ring
      _ = (((Finset.Icc 1 X).filter P).card : ℝ) * (X : ℝ) := by rw [mul_div_cancel₀ _ h2a_ne]
  linarith

private theorem twoVal_two_pow_mul_odd {M : ℕ} (hModd : Odd M) (v : ℕ) :
    twoVal (2 ^ v * M) = v := by
  have hMpos : 0 < M := by rcases hModd with ⟨k, rfl⟩; omega
  induction v with
  | zero => simpa using twoVal_odd (Nat.odd_iff.mp hModd)
  | succ v ih =>
      have hne : 2 ^ (v + 1) * M ≠ 0 := by positivity
      have hev : (2 ^ (v + 1) * M) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [twoVal_even hne hev, show 2 ^ (v + 1) * M / 2 = 2 ^ v * M by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)], ih]

/-- Exact `2^v`-factorization lifting from `oddIcc (X / 2^v)` to all positive integers `[1, X]`:
if `|probOddIcc (X / 2^v) (fun M => P (2^v * M)) - p| ≤ ε` for all `v < K`, then
`|probIcc X P - p| ≤ ε + 1 / 2^K`. -/
private theorem probIcc_sub_le_of_oddIcc_pow_two {X K : ℕ} (hX1 : 1 ≤ X) (P : ℕ → Prop) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hshells : ∀ v < K, |probOddIcc (X / 2 ^ v) (fun M => P (2 ^ v * M)) - p| ≤ ε) :
    |probIcc X P - p| ≤ ε + 1 / (2 : ℝ) ^ K := by
  classical
  let S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun M => 2 ^ v * M)
  let S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  have hinj : ∀ v, Set.InjOn (fun M : ℕ => 2 ^ v * M) ↑(oddIcc (X / 2 ^ v)) := by
    intro v M₁ _ M₂ _ hEq
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hEq
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n
    constructor
    · intro hn
      rcases Finset.mem_image.mp hn with ⟨M, hM, rfl⟩
      rcases Finset.mem_filter.mp hM with ⟨hMIcc, hModd⟩
      rcases Finset.mem_Icc.mp hMIcc with ⟨hM1, hMle⟩
      have h2pos : 0 < 2 ^ v := Nat.two_pow_pos v
      have hprod_pos : 1 ≤ 2 ^ v * M := by nlinarith
      have hprod_le : 2 ^ v * M ≤ X := le_trans (Nat.mul_le_mul_left (2 ^ v) hMle) (Nat.mul_div_le X (2 ^ v))
      exact ⟨Finset.mem_Icc.mpr ⟨hprod_pos, hprod_le⟩, twoVal_two_pow_mul_odd hModd v⟩
    · rintro ⟨hnIcc, htv⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      refine Finset.mem_image.mpr ⟨stripTwos n, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨stripTwos_pos hn1, ?_⟩,
          Nat.odd_iff.mpr (stripTwos_mod_two hn1)⟩
        rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v), mul_comm, ← htv, twoVal_mul_stripTwos]
        exact hnX
      · rw [← htv, twoVal_mul_stripTwos]
  have hpart : Finset.Icc 1 X = S_hi ∪ (Finset.range K).biUnion S_v := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, S_hi, Finset.mem_filter]
    constructor
    · intro hn
      by_cases hK : K ≤ twoVal n
      · exact Or.inl ⟨hn, hK⟩
      · exact Or.inr ⟨twoVal n, not_le.mp hK, (hS_v_mem (twoVal n) n).mpr ⟨hn, rfl⟩⟩
    · rintro (⟨hn, _⟩ | ⟨v, _, hnv⟩)
      · exact hn
      · exact ((hS_v_mem v n).mp hnv).1
  have hdisj : Disjoint S_hi ((Finset.range K).biUnion S_v) := by
    rw [Finset.disjoint_left]
    intro n hhi hbi
    have hge : K ≤ twoVal n := (Finset.mem_filter.mp hhi).2
    rcases Finset.mem_biUnion.mp hbi with ⟨v, hv, hnv⟩
    have hlt : v < K := Finset.mem_range.mp hv
    have heq : twoVal n = v := ((hS_v_mem v n).mp hnv).2
    omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne
    show Disjoint (S_v v₁) (S_v v₂)
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    exact hne (((hS_v_mem v₁ n).mp hn₁).2.symm.trans ((hS_v_mem v₂ n).mp hn₂).2)
  have hcard_Sv : ∀ v, (S_v v).card = (oddIcc (X / 2 ^ v)).card := fun v =>
    Finset.card_image_of_injOn (hinj v)
  have hcard_Sv_P : ∀ v, ((S_v v).filter P).card =
      ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
    intro v
    have hfilt : (S_v v).filter P = ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).image (fun M => 2 ^ v * M) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_image, S_v]
      constructor
      · rintro ⟨⟨M, hM, rfl⟩, hp⟩; exact ⟨M, ⟨hM, hp⟩, rfl⟩
      · rintro ⟨M, ⟨hM, hp⟩, rfl⟩; exact ⟨⟨M, hM, rfl⟩, hp⟩
    rw [hfilt]
    exact Finset.card_image_of_injOn ((hinj v).mono (by
      intro M hM; exact (Finset.mem_filter.mp hM).1))
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hcard_total : (X : ℝ) = (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat : X = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
      calc X = (Finset.Icc 1 X).card := by rw [Nat.card_Icc]; omega
        _ = S_hi.card + ∑ v ∈ Finset.range K, (S_v v).card := by
              rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
        _ = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
              congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv v
    exact_mod_cast hnat
  have hcard_P : (((Finset.Icc 1 X).filter P).card : ℝ) =
      ((S_hi.filter P).card : ℝ) +
        ∑ v ∈ Finset.range K, (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) := by
    have hpartP : (Finset.Icc 1 X).filter P = S_hi.filter P ∪ (Finset.range K).biUnion (fun v => (S_v v).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (S_hi.filter P) ((Finset.range K).biUnion (fun v => (S_v v).filter P)) := by
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => (S_v v).filter P) := by
      intro v₁ hv₁ v₂ hv₂ hne
      exact Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : ((Finset.Icc 1 X).filter P).card =
        (S_hi.filter P).card + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card := by
      rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
      congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : (S_hi.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hK⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      have hdvd : 2 ^ K ∣ n := by
        rw [← twoVal_mul_stripTwos n]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hK) _
      refine Finset.mem_image.mpr ⟨n / 2 ^ K, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩,
        Nat.mul_div_cancel' hdvd⟩
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        by_contra h0; have : q = 0 := by omega
        rw [this, mul_zero] at hq; omega
      rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K)]; exact hqpos
    have hnat : S_hi.card ≤ X / 2 ^ K := by
      calc S_hi.card ≤ ((Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / 2 ^ K)).card := Finset.card_image_le
        _ = X / 2 ^ K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h1 : (S_hi.card : ℝ) ≤ ((X / 2 ^ K : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    have h2 : ((X / 2 ^ K : ℕ) : ℝ) * ((2 ^ K : ℕ) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast (show X / 2 ^ K * 2 ^ K ≤ X by rw [mul_comm]; exact Nat.mul_div_le X (2 ^ K))
    rw [le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
    have hcast : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; rfl
    rw [hcast] at h2
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
  -- Bound the numerator `|#(P) - p * X|` term by term!
  have hnum : |(((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)| ≤
      ε * (X : ℝ) + (S_hi.card : ℝ) := by
    have hsplit : (((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ) =
        (((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)) +
          ∑ v ∈ Finset.range K,
            ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ)) := by
      rw [hcard_P, hcard_total, mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hcore : |((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ)| ≤ (S_hi.card : ℝ) := by
      have hle : ((S_hi.filter P).card : ℝ) ≤ (S_hi.card : ℝ) := Nat.cast_le.mpr (Finset.card_filter_le _ _)
      exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (S_hi.filter P).card, Nat.cast_nonneg (α := ℝ) S_hi.card],
        by nlinarith [Nat.cast_nonneg (α := ℝ) S_hi.card]⟩
    have hsum_le :
        |∑ v ∈ Finset.range K,
            ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
              p * ((oddIcc (X / 2 ^ v)).card : ℝ))| ≤
          ε * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      calc |∑ v ∈ Finset.range K,
              ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ))|
          ≤ ∑ v ∈ Finset.range K,
              |(((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                p * ((oddIcc (X / 2 ^ v)).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ Finset.range K, ε * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
              apply Finset.sum_le_sum; intro v hv
              have hvK : v < K := Finset.mem_range.mp hv
              by_cases hc : (oddIcc (X / 2 ^ v)).card = 0
              · have hf0 : ((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card = 0 :=
                  Nat.eq_zero_of_le_zero (hc ▸ Finset.card_filter_le _ _)
                rw [hc, hf0]; simp
              · have hc_pos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
                have hsh := hshells v hvK
                unfold probOddIcc at hsh
                have heq : (((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
                    p * ((oddIcc (X / 2 ^ v)).card : ℝ) =
                    ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) /
                      ((oddIcc (X / 2 ^ v)).card : ℝ) - p) * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
                  rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hc_pos)]
                rw [heq, abs_mul, abs_of_pos hc_pos]
                exact mul_le_mul_of_nonneg_right hsh (le_of_lt hc_pos)
        _ = ε * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by rw [Finset.mul_sum]
    have hsum_le_X : ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤ (X : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) S_hi.card]
    have htri := abs_add_le
      (((S_hi.filter P).card : ℝ) - p * (S_hi.card : ℝ))
      (∑ v ∈ Finset.range K,
        ((((oddIcc (X / 2 ^ v)).filter (fun M => P (2 ^ v * M))).card : ℝ) -
          p * ((oddIcc (X / 2 ^ v)).card : ℝ)))
    nlinarith
  unfold probIcc
  have hdiv : |(((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) - p| =
      |(((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)| / (X : ℝ) := by
    have heq : (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) - p =
        ((((Finset.Icc 1 X).filter P).card : ℝ) - p * (X : ℝ)) / (X : ℝ) := by
      rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hX_pos)]
    rw [heq, abs_div, abs_of_pos hX_pos]
  rw [hdiv, div_le_iff₀ hX_pos]
  have hrew : (ε + 1 / (2 : ℝ) ^ K) * (X : ℝ) = ε * (X : ℝ) + (X : ℝ) / (2 : ℝ) ^ K := by ring
  linarith

/-! ### Exact Deterministic Orbit Coupling (Powers of `2`, Compressed Collatz, Standard Collatz) -/

private theorem compStep_two_mul (k : ℕ) : compStep (2 * k) = k := by
  rw [compStep_even (Nat.mul_mod_right 2 k), Nat.mul_div_cancel_left k (by norm_num)]

private theorem collatzStep_two_mul (k : ℕ) : collatzStep (2 * k) = k := by
  unfold collatzStep
  simp only [Nat.mul_mod_right, ↓reduceIte]
  exact Nat.mul_div_cancel_left k (by norm_num)

private theorem compIter_two_pow_mul (v M : ℕ) : compIter v (2 ^ v * M) = M := by
  induction v with
  | zero => simp [compIter_zero]
  | succ v ih =>
      rw [compIter_succ, pow_succ', mul_assoc, compStep_two_mul, ih]

private theorem compIter_two_pow_mul_ge (v M : ℕ) {t : ℕ} (ht : t ≤ v) :
    M ≤ compIter t (2 ^ v * M) := by
  induction v generalizing t with
  | zero =>
      have : t = 0 := by omega
      subst this; simp [compIter_zero]
  | succ v ih =>
      cases t with
      | zero =>
          simp only [compIter_zero]
          exact Nat.le_mul_of_pos_left M (Nat.two_pow_pos (v + 1))
      | succ t =>
          rw [compIter_succ, pow_succ', mul_assoc, compStep_two_mul]
          exact ih (by omega)

private theorem collatzIter_two_pow_mul (v M : ℕ) : collatzIter v (2 ^ v * M) = M := by
  induction v with
  | zero => simp [collatzIter_zero]
  | succ v ih =>
      rw [collatzIter_succ, pow_succ', mul_assoc, collatzStep_two_mul, ih]

private theorem collatzIter_two_pow_mul_ge (v M : ℕ) {t : ℕ} (ht : t ≤ v) :
    M ≤ collatzIter t (2 ^ v * M) := by
  induction v generalizing t with
  | zero =>
      have : t = 0 := by omega
      subst this; simp [collatzIter_zero]
  | succ v ih =>
      cases t with
      | zero =>
          simp only [collatzIter_zero]
          exact Nat.le_mul_of_pos_left M (Nat.two_pow_pos (v + 1))
      | succ t =>
          rw [collatzIter_succ, pow_succ', mul_assoc, collatzStep_two_mul]
          exact ih (by omega)

private theorem compIter_one_syracuseStep {N : ℕ} (hodd : N % 2 = 1) :
    compIter (syracuseVal N) N = syracuseStep N ∧
      ∀ r, 1 ≤ r → r ≤ syracuseVal N → syracuseStep N ≤ compIter r N := by
  have ha1 : 1 ≤ syracuseVal N := syracuseVal_pos hodd
  have hfac : 2 ^ syracuseVal N * syracuseStep N = 3 * N + 1 := syracuseVal_mul_syracuseStep N
  set a : ℕ := syracuseVal N
  have ha_eq : (a - 1) + 1 = a := by omega
  have hstep : compStep N = 2 ^ (a - 1) * syracuseStep N := by
    rw [compStep_odd hodd, ← hfac]
    have hfac' : 2 ^ a * syracuseStep N = 2 * (2 ^ (a - 1) * syracuseStep N) := by
      calc 2 ^ a * syracuseStep N = 2 ^ ((a - 1) + 1) * syracuseStep N := by rw [ha_eq]
        _ = 2 * (2 ^ (a - 1) * syracuseStep N) := by rw [pow_succ', mul_assoc]
    rw [hfac', Nat.mul_div_cancel_left _ (by norm_num)]
  constructor
  · rw [← ha_eq, compIter_succ, hstep, compIter_two_pow_mul]
  · intro r hr1 hrle
    have hr_eq : (r - 1) + 1 = r := by omega
    rw [← hr_eq, compIter_succ, hstep]
    exact compIter_two_pow_mul_ge (a - 1) (syracuseStep N) (by omega)

private theorem collatzIter_one_syracuseStep_ge {N : ℕ} (hodd : N % 2 = 1) :
    ∀ r, 1 ≤ r → r ≤ 1 + syracuseVal N → syracuseStep N ≤ collatzIter r N := by
  have hfac : 2 ^ syracuseVal N * syracuseStep N = 3 * N + 1 := syracuseVal_mul_syracuseStep N
  have hstep : collatzStep N = 2 ^ syracuseVal N * syracuseStep N := by
    unfold collatzStep; simp [hodd, hfac]
  intro r hr1 hrle
  have hr_eq : (r - 1) + 1 = r := by omega
  rw [← hr_eq, collatzIter_succ, hstep]
  exact collatzIter_two_pow_mul_ge (syracuseVal N) (syracuseStep N) (by omega)

/-- Exact compressed-Collatz synchronization: for odd `N`, `compIter S_k(N) N = syracuseIter k N`. -/
theorem compIter_syracuseVals_eq {N : ℕ} (hodd : N % 2 = 1) (k : ℕ) :
    compIter (syracuseVals k N).sum N = syracuseIter k N := by
  induction k with
  | zero => simp [syracuseVals, compIter_zero, syracuseIter_zero]
  | succ k ih =>
      rw [syracuseVals_sum_succ, add_comm, compIter_add, ih, syracuseIter_succ']
      exact (compIter_one_syracuseStep (syracuseIter_mod_two hodd k)).1

/-- Exact standard-Collatz synchronization: for odd `N`, `collatzIter (k + S_k(N)) N = syracuseIter k N`. -/
theorem collatzIter_syracuseVals_eq {N : ℕ} (hodd : N % 2 = 1) (k : ℕ) :
    collatzIter (k + (syracuseVals k N).sum) N = syracuseIter k N := by
  induction k with
  | zero => simp [syracuseVals, collatzIter_zero, syracuseIter_zero]
  | succ k ih =>
      rw [syracuseVals_sum_succ,
        show k + 1 + ((syracuseVals k N).sum + syracuseVal (syracuseIter k N)) =
          (syracuseVal (syracuseIter k N) + 1) + (k + (syracuseVals k N).sum) by omega,
        collatzIter_add, ih, syracuseIter_succ']
      exact collatzIter_syracuseStep (syracuseIter_mod_two hodd k)

private theorem syracuseVals_sum_mono {N : ℕ} {j k : ℕ} (hjk : j ≤ k) :
    (syracuseVals j N).sum ≤ (syracuseVals k N).sum := by
  have h := syracuseVals_add j (k - j) N
  rw [show j + (k - j) = k by omega] at h
  rw [h, List.sum_append]; omega

/-- Exact first-passage equivalence between `compIter` and `syracuseIter` at any Syracuse step `k`. -/
theorem exists_compIter_le_iff_syracuseIter {N : ℕ} (hodd : N % 2 = 1) (k : ℕ) (B : ℝ) :
    (∃ t ≤ (syracuseVals k N).sum, (compIter t N : ℝ) ≤ B) ↔
      (∃ j ≤ k, (syracuseIter j N : ℝ) ≤ B) := by
  constructor
  · rintro ⟨t, htle, hcomp⟩
    induction k with
    | zero =>
        simp only [syracuseVals, List.sum_nil, Nat.le_zero] at htle
        subst htle
        exact ⟨0, le_rfl, by simpa [compIter_zero, syracuseIter_zero] using hcomp⟩
    | succ k ih =>
        by_cases htk : t ≤ (syracuseVals k N).sum
        · rcases ih htk with ⟨j, hjk, hjB⟩
          exact ⟨j, by omega, hjB⟩
        · have ht_gt : (syracuseVals k N).sum < t := not_le.mp htk
          have ht_le' : t ≤ (syracuseVals k N).sum + syracuseVal (syracuseIter k N) := by
            rwa [syracuseVals_sum_succ] at htle
          set r : ℕ := t - (syracuseVals k N).sum
          have hr1 : 1 ≤ r := by omega
          have hrle : r ≤ syracuseVal (syracuseIter k N) := by omega
          have hcomp_eq : compIter t N = compIter r (syracuseIter k N) := by
            rw [show t = r + (syracuseVals k N).sum by omega, compIter_add, compIter_syracuseVals_eq hodd k]
          have hge := (compIter_one_syracuseStep (syracuseIter_mod_two hodd k)).2 r hr1 hrle
          rw [← hcomp_eq, ← syracuseIter_succ'] at hge
          exact ⟨k + 1, le_rfl, le_trans (Nat.cast_le.mpr hge) hcomp⟩
  · rintro ⟨j, hjk, hjB⟩
    exact ⟨(syracuseVals j N).sum, syracuseVals_sum_mono hjk, by rwa [compIter_syracuseVals_eq hodd j]⟩

/-- Exact first-passage equivalence between `collatzIter` and `syracuseIter` at any Syracuse step `k`. -/
theorem exists_collatzIter_le_iff_syracuseIter {N : ℕ} (hodd : N % 2 = 1) (k : ℕ) (B : ℝ) :
    (∃ t ≤ k + (syracuseVals k N).sum, (collatzIter t N : ℝ) ≤ B) ↔
      (∃ j ≤ k, (syracuseIter j N : ℝ) ≤ B) := by
  constructor
  · rintro ⟨t, htle, hcol⟩
    induction k with
    | zero =>
        simp only [syracuseVals, List.sum_nil, add_zero, Nat.le_zero] at htle
        subst htle
        exact ⟨0, le_rfl, by simpa [collatzIter_zero, syracuseIter_zero] using hcol⟩
    | succ k ih =>
        by_cases htk : t ≤ k + (syracuseVals k N).sum
        · rcases ih htk with ⟨j, hjk, hjB⟩
          exact ⟨j, by omega, hjB⟩
        · have ht_gt : k + (syracuseVals k N).sum < t := not_le.mp htk
          have ht_le' : t ≤ (k + (syracuseVals k N).sum) + (1 + syracuseVal (syracuseIter k N)) := by
            rw [syracuseVals_sum_succ] at htle; omega
          set r : ℕ := t - (k + (syracuseVals k N).sum)
          have hr1 : 1 ≤ r := by omega
          have hrle : r ≤ 1 + syracuseVal (syracuseIter k N) := by omega
          have hcol_eq : collatzIter t N = collatzIter r (syracuseIter k N) := by
            rw [show t = r + (k + (syracuseVals k N).sum) by omega, collatzIter_add,
              collatzIter_syracuseVals_eq hodd k]
          have hge := collatzIter_one_syracuseStep_ge (syracuseIter_mod_two hodd k) r hr1 hrle
          rw [← hcol_eq, ← syracuseIter_succ'] at hge
          exact ⟨k + 1, le_rfl, le_trans (Nat.cast_le.mpr hge) hcol⟩
  · rintro ⟨j, hjk, hjB⟩
    have hle : j + (syracuseVals j N).sum ≤ k + (syracuseVals k N).sum :=
      Nat.add_le_add hjk (syracuseVals_sum_mono hjk)
    exact ⟨j + (syracuseVals j N).sum, hle, by rwa [collatzIter_syracuseVals_eq hodd j]⟩

/-- Pointwise bridge: if `N` is odd, `B < N`, no Syracuse hit occurs up to `m_min`,
a Syracuse hit occurs by `m_hi`, and every `j ∈ [m_min, m_hi)` satisfies `syracuseVal (S^j N) ≤ L`,
then `∃ t ≤ T, compIter t N ≤ B` implies
`∃ j ≤ m_hi, j * log 3 ≤ (T + L) * log 2 - (log N - log B) ∧ S^j N ≤ B`. -/
private theorem syr_hit_le_of_comp_hit {N m_min m_hi L : ℕ} (hodd : N % 2 = 1) {B T : ℝ}
    (hno_early : ∀ j ≤ m_min, B < (syracuseIter j N : ℝ))
    (hreach : ∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B)
    (hval : ∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L)
    (hcomp : ∃ t : ℕ, (t : ℝ) ≤ T ∧ (compIter t N : ℝ) ≤ B) :
    ∃ j ≤ m_hi, ((j : ℝ) * Real.log 3 ≤ (T + (L : ℝ)) * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) ∧
      (syracuseIter j N : ℝ) ≤ B := by
  classical
  have hEx : ∃ j, (syracuseIter j N : ℝ) ≤ B := let ⟨j, _, hj⟩ := hreach; ⟨j, hj⟩
  set j₁ : ℕ := Nat.find hEx
  have hj₁_le : (syracuseIter j₁ N : ℝ) ≤ B := Nat.find_spec hEx
  have hj₁_m : j₁ ≤ m_hi := let ⟨j, hjm, hjB⟩ := hreach; le_trans (Nat.find_min' hEx hjB) hjm
  have hj₁_gt : m_min < j₁ := by
    by_contra hle; linarith [hno_early j₁ (not_lt.mp hle)]
  have hj₁_pos : 1 ≤ j₁ := by omega
  have hprev_gt : ∀ j ≤ j₁ - 1, B < (syracuseIter j N : ℝ) := fun j hj =>
    not_le.mp (Nat.find_min hEx (show j < j₁ by omega))
  rcases hcomp with ⟨t, htT, htB⟩
  have hS_prev_lt : (syracuseVals (j₁ - 1) N).sum < t := by
    by_contra hle
    have hle' : t ≤ (syracuseVals (j₁ - 1) N).sum := not_lt.mp hle
    rcases (exists_compIter_le_iff_syracuseIter hodd (j₁ - 1) B).mp ⟨t, hle', htB⟩ with ⟨j, hjle, hjB⟩
    linarith [hprev_gt j hjle]
  have ha_le : syracuseVal (syracuseIter (j₁ - 1) N) ≤ L := hval (j₁ - 1) (by omega) (by omega)
  have hSj₁_le : ((syracuseVals j₁ N).sum : ℝ) ≤ T + (L : ℝ) := by
    have hsplit : (syracuseVals j₁ N).sum = (syracuseVals (j₁ - 1) N).sum + syracuseVal (syracuseIter (j₁ - 1) N) := by
      have h := syracuseVals_sum_succ (j₁ - 1) N
      rwa [show j₁ - 1 + 1 = j₁ by omega] at h
    have hnat : (syracuseVals j₁ N).sum ≤ t + L := by omega
    have hcast : ((syracuseVals j₁ N).sum : ℝ) ≤ (t : ℝ) + (L : ℝ) := by exact_mod_cast hnat
    linarith
  have hlin := log_syracuseIter_ge_linear (k := j₁) (Nat.odd_iff.mpr hodd)
  have hlog_le : Real.log (syracuseIter j₁ N : ℝ) ≤ Real.log B :=
    Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos_of_odd (Nat.odd_iff.mpr hodd))) hj₁_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hSj₁_le (le_of_lt hlog2_pos)
  exact ⟨j₁, hj₁_m, by linarith, hj₁_le⟩

/-- Pointwise converse bridge for `compIter`. -/
private theorem comp_hit_of_syr_hit {N m_min m_lo L : ℕ} (hodd : N % 2 = 1) {B T δ_err : ℝ}
    (hB_pos : 0 < B)
    (hno_early : ∀ j ≤ m_min, B < (syracuseIter j N : ℝ))
    (hreach : ∃ j ≤ m_lo, (syracuseIter j N : ℝ) ≤ B)
    (hval : ∀ j, m_min ≤ j → j < m_lo → syracuseVal (syracuseIter j N) ≤ L)
    (happrox : ∀ j < m_lo,
      Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ δ_err)
    (hT : (m_lo : ℝ) * Real.log 3 + (L : ℝ) * Real.log 2 + δ_err ≤
      T * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) :
    ∃ t : ℕ, (t : ℝ) ≤ T ∧ (compIter t N : ℝ) ≤ B := by
  classical
  have hEx : ∃ j, (syracuseIter j N : ℝ) ≤ B := let ⟨j, _, hj⟩ := hreach; ⟨j, hj⟩
  set j₁ : ℕ := Nat.find hEx
  have hj₁_le : (syracuseIter j₁ N : ℝ) ≤ B := Nat.find_spec hEx
  have hj₁_m : j₁ ≤ m_lo := let ⟨j, hjm, hjB⟩ := hreach; le_trans (Nat.find_min' hEx hjB) hjm
  have hj₁_gt : m_min < j₁ := by
    by_contra hle; linarith [hno_early j₁ (not_lt.mp hle)]
  have hj₁_pos : 1 ≤ j₁ := by omega
  have hprev_gt : B < (syracuseIter (j₁ - 1) N : ℝ) :=
    not_le.mp (Nat.find_min hEx (show j₁ - 1 < j₁ by omega))
  have hlog_gt : Real.log B < Real.log (syracuseIter (j₁ - 1) N : ℝ) :=
    Real.log_lt_log hB_pos hprev_gt
  have hap := happrox (j₁ - 1) (by omega)
  have ha_le : ((syracuseVal (syracuseIter (j₁ - 1) N) : ℕ) : ℝ) ≤ (L : ℝ) :=
    Nat.cast_le.mpr (hval (j₁ - 1) (by omega) (by omega))
  have hsplit : ((syracuseVals j₁ N).sum : ℝ) =
      ((syracuseVals (j₁ - 1) N).sum : ℝ) + ((syracuseVal (syracuseIter (j₁ - 1) N) : ℕ) : ℝ) := by
    have h := syracuseVals_sum_succ (j₁ - 1) N
    rw [show j₁ - 1 + 1 = j₁ by omega] at h
    exact_mod_cast h
  have hj_le_mlo : ((j₁ - 1 : ℕ) : ℝ) ≤ (m_lo : ℝ) := Nat.cast_le.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hSj₁_T : ((syracuseVals j₁ N).sum : ℝ) ≤ T := by
    have hmul : ((syracuseVals j₁ N).sum : ℝ) * Real.log 2 ≤ T * Real.log 2 := by
      have h1 : ((syracuseVals (j₁ - 1) N).sum : ℝ) * Real.log 2 <
          Real.log (N : ℝ) - Real.log B + ((j₁ - 1 : ℕ) : ℝ) * Real.log 3 + δ_err := by linarith
      have h2 := mul_le_mul_of_nonneg_right ha_le (le_of_lt hlog2_pos)
      have h3 := mul_le_mul_of_nonneg_right hj_le_mlo (le_of_lt hlog3_pos)
      rw [hsplit, add_mul]; linarith
    exact le_of_mul_le_mul_right hmul hlog2_pos
  exact ⟨(syracuseVals j₁ N).sum, hSj₁_T, by rwa [compIter_syracuseVals_eq hodd j₁]⟩

/-- Pointwise bridge for standard `collatzIter` (upper bound on Syracuse hit from Collatz hit). -/
private theorem syr_hit_le_of_collatz_hit {N m_min m_hi L : ℕ} (hodd : N % 2 = 1) {B T : ℝ}
    (hno_early : ∀ j ≤ m_min, B < (syracuseIter j N : ℝ))
    (hreach : ∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B)
    (hval : ∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L)
    (hcol : ∃ t : ℕ, (t : ℝ) ≤ T ∧ (collatzIter t N : ℝ) ≤ B) :
    ∃ j ≤ m_hi, ((j : ℝ) * Real.log 6 ≤ (T + 1 + (L : ℝ)) * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) ∧
      (syracuseIter j N : ℝ) ≤ B := by
  classical
  have hEx : ∃ j, (syracuseIter j N : ℝ) ≤ B := let ⟨j, _, hj⟩ := hreach; ⟨j, hj⟩
  set j₁ : ℕ := Nat.find hEx
  have hj₁_le : (syracuseIter j₁ N : ℝ) ≤ B := Nat.find_spec hEx
  have hj₁_m : j₁ ≤ m_hi := let ⟨j, hjm, hjB⟩ := hreach; le_trans (Nat.find_min' hEx hjB) hjm
  have hj₁_gt : m_min < j₁ := by
    by_contra hle; linarith [hno_early j₁ (not_lt.mp hle)]
  have hj₁_pos : 1 ≤ j₁ := by omega
  have hprev_gt : ∀ j ≤ j₁ - 1, B < (syracuseIter j N : ℝ) := fun j hj =>
    not_le.mp (Nat.find_min hEx (show j < j₁ by omega))
  rcases hcol with ⟨t, htT, htB⟩
  have hprev_lt : (j₁ - 1) + (syracuseVals (j₁ - 1) N).sum < t := by
    by_contra hle
    have hle' : t ≤ (j₁ - 1) + (syracuseVals (j₁ - 1) N).sum := not_lt.mp hle
    rcases (exists_collatzIter_le_iff_syracuseIter hodd (j₁ - 1) B).mp ⟨t, hle', htB⟩ with ⟨j, hjle, hjB⟩
    linarith [hprev_gt j hjle]
  have ha_le : syracuseVal (syracuseIter (j₁ - 1) N) ≤ L := hval (j₁ - 1) (by omega) (by omega)
  have hstep_le : (j₁ : ℝ) + ((syracuseVals j₁ N).sum : ℝ) ≤ T + 1 + (L : ℝ) := by
    have hsplit : (syracuseVals j₁ N).sum = (syracuseVals (j₁ - 1) N).sum + syracuseVal (syracuseIter (j₁ - 1) N) := by
      have h := syracuseVals_sum_succ (j₁ - 1) N
      rwa [show j₁ - 1 + 1 = j₁ by omega] at h
    have hnat : j₁ + (syracuseVals j₁ N).sum ≤ t + 1 + L := by omega
    have hcast : (j₁ : ℝ) + ((syracuseVals j₁ N).sum : ℝ) ≤ (t : ℝ) + 1 + (L : ℝ) := by exact_mod_cast hnat
    linarith
  have hlin := log_syracuseIter_ge_linear (k := j₁) (Nat.odd_iff.mpr hodd)
  have hlog_le : Real.log (syracuseIter j₁ N : ℝ) ≤ Real.log B :=
    Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos_of_odd (Nat.odd_iff.mpr hodd))) hj₁_le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul := mul_le_mul_of_nonneg_right hstep_le (le_of_lt hlog2_pos)
  have h6 : (j₁ : ℝ) * Real.log 6 = (j₁ : ℝ) * Real.log 2 + (j₁ : ℝ) * Real.log 3 := by
    rw [log_six_eq_log2_add_log3, mul_add]
  exact ⟨j₁, hj₁_m, by linarith, hj₁_le⟩

/-- Pointwise converse bridge for standard `collatzIter`. -/
private theorem collatz_hit_of_syr_hit {N m_min m_lo L : ℕ} (hodd : N % 2 = 1) {B T δ_err : ℝ}
    (hB_pos : 0 < B)
    (hno_early : ∀ j ≤ m_min, B < (syracuseIter j N : ℝ))
    (hreach : ∃ j ≤ m_lo, (syracuseIter j N : ℝ) ≤ B)
    (hval : ∀ j, m_min ≤ j → j < m_lo → syracuseVal (syracuseIter j N) ≤ L)
    (happrox : ∀ j < m_lo,
      Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ δ_err)
    (hT : (m_lo : ℝ) * Real.log 6 + (1 + (L : ℝ)) * Real.log 2 + δ_err ≤
      T * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) :
    ∃ t : ℕ, (t : ℝ) ≤ T ∧ (collatzIter t N : ℝ) ≤ B := by
  classical
  have hEx : ∃ j, (syracuseIter j N : ℝ) ≤ B := let ⟨j, _, hj⟩ := hreach; ⟨j, hj⟩
  set j₁ : ℕ := Nat.find hEx
  have hj₁_le : (syracuseIter j₁ N : ℝ) ≤ B := Nat.find_spec hEx
  have hj₁_m : j₁ ≤ m_lo := let ⟨j, hjm, hjB⟩ := hreach; le_trans (Nat.find_min' hEx hjB) hjm
  have hj₁_gt : m_min < j₁ := by
    by_contra hle; linarith [hno_early j₁ (not_lt.mp hle)]
  have hj₁_pos : 1 ≤ j₁ := by omega
  have hprev_gt : B < (syracuseIter (j₁ - 1) N : ℝ) :=
    not_le.mp (Nat.find_min hEx (show j₁ - 1 < j₁ by omega))
  have hlog_gt : Real.log B < Real.log (syracuseIter (j₁ - 1) N : ℝ) :=
    Real.log_lt_log hB_pos hprev_gt
  have hap := happrox (j₁ - 1) (by omega)
  have ha_le : ((syracuseVal (syracuseIter (j₁ - 1) N) : ℕ) : ℝ) ≤ (L : ℝ) :=
    Nat.cast_le.mpr (hval (j₁ - 1) (by omega) (by omega))
  have hsplit : ((syracuseVals j₁ N).sum : ℝ) =
      ((syracuseVals (j₁ - 1) N).sum : ℝ) + ((syracuseVal (syracuseIter (j₁ - 1) N) : ℕ) : ℝ) := by
    have h := syracuseVals_sum_succ (j₁ - 1) N
    rw [show j₁ - 1 + 1 = j₁ by omega] at h
    exact_mod_cast h
  have hj_le_mlo : (j₁ : ℝ) ≤ (m_lo : ℝ) := Nat.cast_le.mpr hj₁_m
  have hj1_le_mlo : ((j₁ - 1 : ℕ) : ℝ) ≤ (m_lo : ℝ) := Nat.cast_le.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hstep_T : ((j₁ + (syracuseVals j₁ N).sum : ℕ) : ℝ) ≤ T := by
    have hcast : ((j₁ + (syracuseVals j₁ N).sum : ℕ) : ℝ) = (j₁ : ℝ) + ((syracuseVals j₁ N).sum : ℝ) := by
      push_cast; rfl
    rw [hcast]
    have hmul : ((j₁ : ℝ) + ((syracuseVals j₁ N).sum : ℝ)) * Real.log 2 ≤ T * Real.log 2 := by
      have h1 : ((syracuseVals (j₁ - 1) N).sum : ℝ) * Real.log 2 <
          Real.log (N : ℝ) - Real.log B + ((j₁ - 1 : ℕ) : ℝ) * Real.log 3 + δ_err := by linarith
      have h2 := mul_le_mul_of_nonneg_right ha_le (le_of_lt hlog2_pos)
      have h3 := mul_le_mul_of_nonneg_right hj1_le_mlo (le_of_lt hlog3_pos)
      have h4 := mul_le_mul_of_nonneg_right hj_le_mlo (le_of_lt hlog2_pos)
      have h6 : (m_lo : ℝ) * Real.log 6 = (m_lo : ℝ) * Real.log 2 + (m_lo : ℝ) * Real.log 3 := by
        rw [log_six_eq_log2_add_log3, mul_add]
      rw [hsplit]; linarith
    exact le_of_mul_le_mul_right hmul hlog2_pos
  exact ⟨j₁ + (syracuseVals j₁ N).sum, hstep_T, by rwa [collatzIter_syracuseVals_eq hodd j₁]⟩

/-! ### Elementary Analytic Growth Helpers & Valuation-Window Tail -/

private theorem log_le_two_sqrt_clt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt (le_of_lt hx)] at h
  linarith

private theorem sqrt_mul_log_le_mul_clt {c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, 400 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → Real.sqrt (L * Real.log L) ≤ c * L := by
  refine ⟨max 400 (4 / c ^ 4), le_max_left _ _, fun L hL => ?_⟩
  have hL400 : 400 ≤ L := le_trans (le_max_left _ _) hL
  have hLpos : 0 < L := by linarith
  have hL4 : 4 / c ^ 4 ≤ L := le_trans (le_max_right _ _) hL
  have hrt : 2 / c ^ 2 ≤ Real.sqrt L := by
    have h1 := Real.sqrt_le_sqrt hL4
    have hsq : Real.sqrt (4 / c ^ 4) = 2 / c ^ 2 := by
      rw [show (4 : ℝ) / c ^ 4 = (2 / c ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rwa [hsq] at h1
  have h2_le : 2 ≤ c ^ 2 * Real.sqrt L := by
    have := (div_le_iff₀ (show 0 < c ^ 2 by positivity)).mp hrt
    linarith
  have hlog : Real.log L ≤ c ^ 2 * L := by
    have h1 := log_le_two_sqrt_clt hLpos
    have h2 := mul_le_mul_of_nonneg_right h2_le (Real.sqrt_nonneg L)
    rw [mul_assoc, Real.mul_self_sqrt (le_of_lt hLpos)] at h2
    linarith
  have hprod : L * Real.log L ≤ (c * L) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt hLpos)
    linarith [show L * (c ^ 2 * L) = (c * L) ^ 2 by ring]
  have hsq := Real.sqrt_le_sqrt hprod
  rwa [Real.sqrt_sq (by positivity)] at hsq

private theorem log_le_mul_sqrt_mul_log_clt {c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, 400 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → Real.log L ≤ c * Real.sqrt (L * Real.log L) := by
  obtain ⟨L₀, hL₀400, hbound⟩ := sqrt_mul_log_le_mul_clt hc
  refine ⟨L₀, hL₀400, fun L hL => ?_⟩
  have hL400 : 400 ≤ L := le_trans hL₀400 hL
  have hLpos : 0 < L := by linarith
  have hlog_pos : 0 < Real.log L := Real.log_pos (by linarith)
  have h1 := hbound L hL
  -- `√(L log L) ≤ c L` implies `L log L ≤ c^2 L^2`, hence `log L ≤ c^2 L`, hence `(log L)^2 ≤ c^2 L log L`!
  have hsq1 : L * Real.log L ≤ (c * L) ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
    rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
  have hlog_le : Real.log L ≤ c ^ 2 * L := by
    have hrew : (c * L) ^ 2 = L * (c ^ 2 * L) := by ring
    rw [hrew] at hsq1
    exact le_of_mul_le_mul_left hsq1 hLpos
  have hsq2 : (Real.log L) ^ 2 ≤ (c * Real.sqrt (L * Real.log L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have := mul_le_mul_of_nonneg_right hlog_le (le_of_lt hlog_pos)
    linarith [show c ^ 2 * L * Real.log L = c ^ 2 * (L * Real.log L) by ring, sq (Real.log L)]
  have h2 := Real.sqrt_le_sqrt hsq2
  rwa [Real.sqrt_sq (le_of_lt hlog_pos), Real.sqrt_sq (by positivity)] at h2

private theorem exp_neg_mul_le_rpow_neg_clt (A : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ L₀ : ℝ, 400 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → Real.exp (-(c * L)) ≤ L ^ (-(A : ℝ)) := by
  set M : ℝ := ((A + 1).factorial : ℝ) / c ^ (A + 1)
  refine ⟨max 400 M, le_max_left _ _, fun L hL => ?_⟩
  have hL400 : 400 ≤ L := le_trans (le_max_left _ _) hL
  have hLM : M ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hterm : (c * L) ^ (A + 1) / ((A + 1).factorial : ℝ) ≤ Real.exp (c * L) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ c * L by positivity) (A + 2)
    have hmem : A + 1 ∈ Finset.range (A + 2) := Finset.mem_range.mpr (by omega)
    exact le_trans (Finset.single_le_sum (f := fun k => (c * L) ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) hmem) hsum
  have hpow_ge : L ^ A ≤ (c * L) ^ (A + 1) / ((A + 1).factorial : ℝ) := by
    have hfac_pos : (0 : ℝ) < ((A + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [le_div_iff₀ hfac_pos, mul_pow, pow_succ L]
    have h1 : ((A + 1).factorial : ℝ) ≤ c ^ (A + 1) * L := by
      have := (div_le_iff₀ (show 0 < c ^ (A + 1) by positivity)).mp hLM
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ L ^ A by positivity)
    linarith only [h2, show L ^ A * (c ^ (A + 1) * L) = c ^ (A + 1) * (L ^ A * L) by ring]
  have hexp_ge : L ^ A ≤ Real.exp (c * L) := le_trans hpow_ge hterm
  rw [Real.exp_neg, Real.rpow_neg (le_of_lt hLpos), Real.rpow_natCast]
  exact inv_anti₀ (pow_pos hLpos A) hexp_ge

/-- Two-sided Chernoff bound directly on `syrSumLaw m`. -/
private theorem syrSumLaw_two_sided_chernoff {m : ℕ} (hm : 1 ≤ m) {lam : ℝ} (hlam : 0 ≤ lam) :
    syrSumLaw m (fun S => lam < |(S : ℝ) - 2 * (m : ℝ)|) ≤
      2 * (Real.exp (-(lam ^ 2 / (12 * (m : ℝ)))) + Real.exp (-(lam / 6))) := by
  set M : ℕ := ⌊2 * (m : ℝ) + lam⌋₊ + 1
  have hM : 2 * (m : ℝ) + lam < (M : ℝ) := by
    dsimp only [M]; push_cast; exact Nat.lt_floor_add_one _
  have hcompl := syrSumLaw_add_compl m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam)
  have hcongr : syrSumLaw m (fun S => lam < |(S : ℝ) - 2 * (m : ℝ)|) =
      syrSumLaw m (fun S => ¬ (|(S : ℝ) - 2 * (m : ℝ)| ≤ lam)) :=
    syrSumLaw_congr m fun S => by rw [not_le]
  have hbdd : syrSumLaw m (fun S => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam) =
      ∑ S ∈ (Finset.range M).filter (fun S : ℕ => |(S : ℝ) - 2 * (m : ℝ)| ≤ lam), syrSumProb m S := by
    rw [syrSumLaw_eq_trunc_of_bdd (L := M)]
    · rfl
    · intro S hS
      have hle : (S : ℝ) ≤ 2 * (m : ℝ) + lam := by linarith [(abs_le.mp hS).2]
      exact_mod_cast (lt_of_le_of_lt hle hM)
  have hch := syrSumProb_two_sided_chernoff hm hlam hM
  linarith

/-- Union-bounded valuation-tail on `dyadicOddMod3`: for `j ∈ [m_lo, m_hi]` with
`ρ * log X ≤ m_lo` and `m_hi ≤ ⌊c * log X⌋₊`, the probability that some step `j` in the window
has `syracuseVal (syracuseIter j N) > ⌊(4A + 16) log log X⌋₊ + 10` is `O((log X)^(-A))`. -/
private theorem probDyadicOddMod3_syrVal_window_tail (A : ℕ) (hA : 1 ≤ A)
    {ρ c : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta)
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m_lo m_hi : ℕ}, 2 ≤ X →
        ρ * Real.log (X : ℝ) ≤ (m_lo : ℝ) → m_hi ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probDyadicOddMod3 X 0 0 (fun N =>
          ∃ j ∈ Finset.Icc m_lo m_hi,
            ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10 <
              syracuseVal (syracuseIter j N)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set δ : ℝ := (1 - c * Real.log (4 / 3 : ℝ)) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; have h := (lt_div_iff₀ log_four_thirds_pos_clt).mp hclt; linarith
  obtain ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, hC_dyn_pos, hmaster⟩ :=
    dynamic_pushforward_transfer_general (A + 1) (by omega) hρ0 hρle
  obtain ⟨L_sq, hL_sq400, hsq⟩ := sqrt_mul_log_le_mul_clt (c := δ / D_A) (by positivity)
  obtain ⟨L_exp, hL_exp400, hexp_bd⟩ := exp_neg_mul_le_rpow_neg_clt (A + 1) (c := δ / 100) (by positivity)
  set L_min : ℝ := max (max L_sq L_exp) (max (L_0 / δ) (max (400 / δ) 16))
  have hL_min_pos : 0 < L_min := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  set K_step : ℝ := C_dyn * δ ^ (-((A + 1 : ℕ) : ℝ)) + 36
  set K : ℝ := max (L_min ^ (A : ℝ)) ((c + 1) * K_step)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_min_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m_lo m_hi} hX2 hmlo hmhi => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · set L_val : ℕ := ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10
    set L_cur : ℝ := δ * Real.log (X : ℝ)
    have hlogX_sq : L_sq ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlarge
    have hlogX_exp : L_exp ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlarge
    have hL_cur_ge_L0 : L_0 ≤ L_cur := by
      have h1 : L_0 / δ ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge)
      have := (div_le_iff₀ hδ_pos).mp h1
      dsimp only [L_cur]; linarith
    have hL_cur_400 : 400 ≤ L_cur := le_trans hL_0_400 hL_cur_ge_L0
    have hlogX_16 : 16 ≤ Real.log (X : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
    have hloglog_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith)
    -- Tail of a single `Geom(1/2)` step exceeding `L_val`: `≤ 2 * (log X)^(-(A+1))`.
    have htail_1 : syrSumLaw 1 (fun S => L_val < S) ≤ 2 * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
      have h1 := syrSumLaw_tail_four_thirds (m := 1) le_rfl L_val
      have h2 : (3 / 4 : ℝ) ^ (L_val + 1) ≤ (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
        have h34_le : (3 / 4 : ℝ) ^ (L_val + 1) ≤ (3 / 4 : ℝ) ^ L_val := by
          rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) L_val]
        have hlog43_gt : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
          rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
          linarith
        have hLval_ge : ((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (L_val : ℝ) := by
          set n_fl : ℕ := ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊
          have hlt := Nat.lt_floor_add_one (((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)))
          have hcast : (L_val : ℝ) = (n_fl : ℝ) + 10 := by
            show ((n_fl + 10 : ℕ) : ℝ) = (n_fl : ℝ) + 10; push_cast; rfl
          linarith only [hlt, hcast]
        have hexp_arg : ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (L_val : ℝ) * Real.log (4 / 3 : ℝ) := by
          have hcast : ((4 * A + 16 : ℕ) : ℝ) * (1 / 4 : ℝ) = ((A + 1 : ℕ) : ℝ) + 3 := by push_cast; ring
          have hm1 := mul_le_mul_of_nonneg_right hLval_ge (le_of_lt log_four_thirds_pos_clt)
          have hm2 := mul_le_mul_of_nonneg_left hlog43_gt (show 0 ≤ ((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) by positivity)
          have hrew : ((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) * (1 / 4 : ℝ) =
              (((4 * A + 16 : ℕ) : ℝ) * (1 / 4 : ℝ)) * Real.log (Real.log (X : ℝ)) := by ring
          nlinarith only [hm1, hm2, hrew, hcast, hloglog_pos]
        have hpow_eq : (3 / 4 : ℝ) ^ L_val = Real.exp (-((L_val : ℝ) * Real.log (4 / 3 : ℝ))) := by
          rw [← Real.exp_log (show (0 : ℝ) < (3 / 4 : ℝ) ^ L_val by positivity), Real.log_pow,
            show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
          congr 1; ring
        have hrpow_eq : (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) =
            Real.exp (-(((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)))) := by
          rw [Real.rpow_def_of_pos hlogX_pos]; congr 1; ring
        rw [hpow_eq] at h34_le
        rw [hrpow_eq]
        exact le_trans h34_le (Real.exp_le_exp.mpr (by linarith only [hexp_arg]))
      have hcast2 : (2 : ℝ) ^ (1 : ℕ) = 2 := by norm_num
      rw [hcast2] at h1
      linarith
    -- Per-index bound for every `j ∈ Icc m_lo m_hi` via `dynamic_pushforward_transfer_general`!
    have hper : ∀ j ∈ Finset.Icc m_lo m_hi,
        probDyadicOddMod3 X 0 0 (fun N => L_val < syracuseVal (syracuseIter j N)) ≤
          K_step * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
      intro j hj
      rcases Finset.mem_Icc.mp hj with ⟨hj_lo, hj_hi⟩
      have hj_rho : ρ * Real.log (X : ℝ) ≤ (j : ℝ) :=
        le_trans hmlo (Nat.cast_le.mpr hj_lo)
      have hj_le_c : (j : ℝ) ≤ c * Real.log (X : ℝ) := by
        have h1 : (j : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr (le_trans hj_hi hmhi)
        exact le_trans h1 (Nat.floor_le (by positivity))
      have hslack : L_cur + D_A * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
          Real.log (X : ℝ) - (j : ℝ) * Real.log (4 / 3 : ℝ) := by
        have h1 := hsq (Real.log (X : ℝ)) hlogX_sq
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hD_A_pos)
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hD_A_pos)] at h2
        have h3 := mul_le_mul_of_nonneg_right hj_le_c (le_of_lt log_four_thirds_pos_clt)
        dsimp only [L_cur, δ] at h2 ⊢; linarith only [h2, h3]
      set p_term : ℝ := syrSumLaw 1 (fun S => L_val < S)
      set ε_term : ℝ := 34 * Real.exp (-(L_cur / 100))
      have hres := hmaster hL_cur_ge_L0 (X := X) (m := j) (m₀ := 0) hslack (Or.inr hj_rho)
        (Nat.zero_le _) (0 : ZMod (3 ^ 0))
        (fun _ M => L_val < (syracuseVals 1 M).sum) (fun _ => p_term) ε_term
        (fun _ => ⟨syrSumLaw_nonneg _ _, syrSumLaw_le_one _ _⟩) (by positivity)
        (fun Y m' Z' _ hY_lo _ hm' => by
          have hY400 : 400 ≤ Real.log (Y : ℝ) := le_trans hL_cur_400 hY_lo
          have hYpos : (0 : ℝ) < (Y : ℝ) := by
            by_contra h0; have : Y = 0 := by
              have : (Y : ℝ) ≤ 0 := not_lt.mp h0; exact_mod_cast (le_antisymm this (Nat.cast_nonneg Y))
            rw [this] at hY400; simp at hY400; linarith
          have hm1_base : 1 ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ := by
            rw [Nat.one_le_floor_iff, le_div_iff₀ (Real.log_pos (by norm_num))]
            have hlog2_lt : Real.log 2 < 1 := by
              have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
              linarith
            linarith
          have hm'_sqrt : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ :=
            le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt (by
              have : min 1 (100 * ρ) ≤ 1 := min_le_left _ _
              nlinarith)))
          have hbase := tv_base_dyadicOddMod3 hY400 hm1_base hm'_sqrt Z' (fun S => L_val < S)
          have hY_rpow : (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤ Real.exp (-(L_cur / 100)) := by
            rw [Real.rpow_def_of_pos hYpos]
            apply Real.exp_le_exp.mpr; linarith
          have := mul_le_mul_of_nonneg_left hY_rpow (show (0 : ℝ) ≤ 34 by norm_num)
          exact le_trans hbase this)
      rw [syrSumExp_const j (syrSumLaw_nonneg _ _) (syrSumLaw_le_one _ _)] at hres
      have hcongr : probDyadicOddMod3 X 0 0 (fun N => L_val < syracuseVal (syracuseIter j N)) =
          probDyadicOddMod3 X 0 0 (fun N => L_val < (syracuseVals 1 (syracuseIter j N)).sum) := by
        apply probDyadicOddMod3_congr; intro N _
        simp [syracuseVals]
      rw [hcongr]
      have hup := (abs_le.mp hres).2
      have hLcur_rpow : L_cur ^ (-((A + 1 : ℕ) : ℝ)) =
          δ ^ (-((A + 1 : ℕ) : ℝ)) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
        dsimp only [L_cur]; exact Real.mul_rpow (le_of_lt hδ_pos) (le_of_lt hlogX_pos)
      have hexp_le : Real.exp (-(L_cur / 100)) ≤ (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
        have hrew : L_cur / 100 = (δ / 100) * Real.log (X : ℝ) := by dsimp only [L_cur]; ring
        rw [hrew]; exact hexp_bd (Real.log (X : ℝ)) hlogX_exp
      dsimp only [ε_term, p_term, K_step] at hup ⊢
      rw [hLcur_rpow] at hup
      have h34 := mul_le_mul_of_nonneg_left hexp_le (show (0 : ℝ) ≤ 34 by norm_num)
      linarith
    -- Union bound over `Finset.Icc m_lo m_hi`!
    have hunion :
        probDyadicOddMod3 X 0 0 (fun N => ∃ j ∈ Finset.Icc m_lo m_hi, L_val < syracuseVal (syracuseIter j N)) ≤
          ∑ j ∈ Finset.Icc m_lo m_hi,
            probDyadicOddMod3 X 0 0 (fun N => L_val < syracuseVal (syracuseIter j N)) := by
      unfold probDyadicOddMod3
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← Nat.cast_sum]
      apply Nat.cast_le.mpr
      have hsub : (dyadicOddMod3 X 0 0).filter (fun N => ∃ j ∈ Finset.Icc m_lo m_hi, L_val < syracuseVal (syracuseIter j N)) ⊆
          (Finset.Icc m_lo m_hi).biUnion (fun j => (dyadicOddMod3 X 0 0).filter (fun N => L_val < syracuseVal (syracuseIter j N))) := by
        intro N hN
        rcases Finset.mem_filter.mp hN with ⟨hmem, j, hj, hgt⟩
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hmem, hgt⟩⟩
      convert le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hsum_bd : ∑ j ∈ Finset.Icc m_lo m_hi,
        probDyadicOddMod3 X 0 0 (fun N => L_val < syracuseVal (syracuseIter j N)) ≤
        ((Finset.Icc m_lo m_hi).card : ℝ) * (K_step * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
      calc ∑ j ∈ Finset.Icc m_lo m_hi, probDyadicOddMod3 X 0 0 (fun N => L_val < syracuseVal (syracuseIter j N))
          ≤ ∑ _j ∈ Finset.Icc m_lo m_hi, K_step * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hper
        _ = ((Finset.Icc m_lo m_hi).card : ℝ) * (K_step * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : ((Finset.Icc m_lo m_hi).card : ℝ) ≤ (c + 1) * Real.log (X : ℝ) := by
      have h1 : (Finset.Icc m_lo m_hi).card ≤ m_hi + 1 := by rw [Nat.card_Icc]; omega
      have h2 : (m_hi : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr hmhi) (Nat.floor_le (by positivity))
      have h3 : ((Finset.Icc m_lo m_hi).card : ℝ) ≤ (m_hi : ℝ) + 1 := by exact_mod_cast h1
      linarith only [h2, h3, hlogX_16]
    have hrpow_mul : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) =
        (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      calc Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))
          = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
        _ = (Real.log (X : ℝ)) ^ ((1 : ℝ) + -((A + 1 : ℕ) : ℝ)) := by rw [← Real.rpow_add hlogX_pos]
        _ = (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by congr 1; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_right hcard_le (show 0 ≤ K_step * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) by
      have : 0 ≤ K_step := by dsimp only [K_step]; positivity
      positivity)
    have hrew : (c + 1) * Real.log (X : ℝ) * (K_step * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) =
        ((c + 1) * K_step) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      calc (c + 1) * Real.log (X : ℝ) * (K_step * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)))
          = ((c + 1) * K_step) * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
        _ = ((c + 1) * K_step) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by rw [hrpow_mul]
    have hK_ge : (c + 1) * K_step ≤ K := le_max_right _ _
    have hfin := mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith only [hunion, hsum_bd, hmul, hrew, hfin]
  · -- Small `log X < L_min`: `prob ≤ 1 ≤ L_min^A * (log X)^(-A) ≤ K * (log X)^(-A)`!
    have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ L_min ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (L_min ^ (A : ℝ)) ((c + 1) * K_step))
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith [probDyadicOddMod3_le_one X 0 0 (fun N =>
      ∃ j ∈ Finset.Icc m_lo m_hi,
        ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10 < syracuseVal (syracuseIter j N))]

/-- Same valuation-window tail lifted from `dyadicOddMod3` to all odd integers `oddIcc X`. -/
private theorem probOddIcc_syrVal_window_tail (A : ℕ) (hA : 1 ≤ A)
    {ρ c : ℝ} (hρ0 : 0 < ρ) (hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta)
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X m_lo m_hi : ℕ}, 2 ≤ X →
        ρ * Real.log (X : ℝ) ≤ (m_lo : ℝ) → m_hi ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probOddIcc X (fun N =>
          ∃ j ∈ Finset.Icc m_lo m_hi,
            ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10 <
              syracuseVal (syracuseIter j N)) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_pos : 0 < c' := by dsimp only [c']; have := div_pos one_pos log_four_thirds_pos_clt; linarith
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  obtain ⟨K_dy, hK_dy_pos, hdy⟩ := probDyadicOddMod3_syrVal_window_tail A hA hρ0 hρle hc'_pos hc'_lt
  set γ : ℝ := min (1 / 2) ((c' - c) / c')
  have hγ_pos : 0 < γ := lt_min (by norm_num) (div_pos (by dsimp only [c']; linarith) hc'_pos)
  obtain ⟨L_sh, hL_sh400, hsh_bd⟩ := log_le_mul_sqrt_mul_log_clt (c := 1) one_pos
  obtain ⟨L_sl, hL_sl400, hsl_bd⟩ := sqrt_mul_log_le_mul_clt (c := γ / (2 * ((A + 1 : ℕ) : ℝ))) (by positivity)
  set L_min : ℝ := max (max L_sh L_sl) (max (16 / γ) 16)
  have hL_min_pos : 0 < L_min := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
  set K_big : ℝ := K_dy * (2 : ℝ) ^ A + 4
  set K : ℝ := max (L_min ^ (A : ℝ)) K_big
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_min_pos _) (le_max_left _ _)
  refine ⟨K, hK_pos, fun {X m_lo m_hi} hX2 hmlo hmhi => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · set K_sh : ℕ := ⌊((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogX_16 : 16 ≤ Real.log (X : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge)
    have hloglog_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith)
    have hKsh_mul : (K_sh : ℝ) * Real.log 2 ≤ ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) + 1 := by
      have h1 : (K_sh : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := by
        dsimp only [K_sh]; rw [Nat.cast_add, Nat.cast_one]
        linarith only [Nat.floor_le (show 0 ≤ ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 by positivity)]
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos), one_mul] at h2
      have hlog2_lt : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
      linarith only [h2, hlog2_lt]
    have hKsh_small : (K_sh : ℝ) * Real.log 2 + 2 ≤ γ * Real.log (X : ℝ) := by
      have h1 := hsh_bd (Real.log (X : ℝ)) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlarge)
      have h2 := hsl_bd (Real.log (X : ℝ)) (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlarge)
      have h3 : Real.log (Real.log (X : ℝ)) ≤ (γ / (2 * ((A + 1 : ℕ) : ℝ))) * Real.log (X : ℝ) := by linarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) by positivity)
      have h5 : (3 : ℝ) ≤ (γ / 2) * Real.log (X : ℝ) := by
        have h16 : 16 / γ ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge)
        have := (div_le_iff₀ hγ_pos).mp h16; linarith only [this]
      have hrew : ((A + 1 : ℕ) : ℝ) * (γ / (2 * ((A + 1 : ℕ) : ℝ)) * Real.log (X : ℝ)) = (γ / 2) * Real.log (X : ℝ) := by
        field_simp [show ((A + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      linarith only [hKsh_mul, h4, h5, hrew]
    -- Every shell `k < K_sh` satisfies `(1 - γ) log X ≤ log (X / 2^k)`.
    have hshells : ∀ k < K_sh,
        |probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun N =>
            ∃ j ∈ Finset.Icc m_lo m_hi,
              ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10 < syracuseVal (syracuseIter j N)) - 0| ≤
          K_dy * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      intro k hk
      rw [sub_zero, abs_of_nonneg (probDyadicOddMod3_nonneg _ _ _ _)]
      set Xk : ℕ := X / 2 ^ k
      have hk_le : (k : ℝ) * Real.log 2 ≤ (K_sh : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk)) (le_of_lt hlog2_pos)
      have h2k_le : (2 : ℝ) ^ k ≤ (X : ℝ) / 4 := by
        have hlog_bd : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((X : ℝ) / 4) := by
          rw [Real.log_pow, Real.log_div (by positivity) (by norm_num)]
          have hlog4 : Real.log 4 < 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
            have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); push_cast; linarith
          have hγ_half : γ ≤ 1 / 2 := min_le_left _ _
          nlinarith
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_bd
      have hXk_ge : (X : ℝ) / (2 * (2 : ℝ) ^ k) ≤ (Xk : ℝ) := by
        have hdiv : (X : ℝ) / (2 : ℝ) ^ k - 1 ≤ (Xk : ℝ) := by
          have hnat : X < (Xk + 1) * 2 ^ k := by
            dsimp only [Xk]; linarith [Nat.div_add_mod X (2 ^ k), Nat.mod_lt X (Nat.two_pow_pos k)]
          have hR : (X : ℝ) < ((Xk : ℝ) + 1) * (2 : ℝ) ^ k := by exact_mod_cast hnat
          have := (div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)).mpr hR
          linarith
        have hge2 : (2 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ k := by
          rw [le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)]; linarith
        have hrew : (X : ℝ) / (2 * (2 : ℝ) ^ k) = ((X : ℝ) / (2 : ℝ) ^ k) / 2 := by ring
        linarith
      have hXk2 : 2 ≤ Xk := by
        have : (2 : ℝ) ≤ (Xk : ℝ) := by
          have h1 : (2 : ℝ) ≤ (X : ℝ) / (2 * (2 : ℝ) ^ k) := by
            rw [le_div_iff₀ (show (0 : ℝ) < 2 * (2 : ℝ) ^ k by positivity)]; linarith
          linarith
        exact_mod_cast this
      have hlogXk_ge : (1 - γ) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by
        have h1 : Real.log ((X : ℝ) / (2 * (2 : ℝ) ^ k)) ≤ Real.log (Xk : ℝ) :=
          Real.log_le_log (by positivity) hXk_ge
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        have hlog2_lt : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
        nlinarith
      have hlogXk_half : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by
        have : γ ≤ 1 / 2 := min_le_left _ _; nlinarith
      have hlogXk_le : Real.log (Xk : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < Xk by omega)) (by exact_mod_cast Nat.div_le_self X (2 ^ k))
      have hmlo_Xk : ρ * Real.log (Xk : ℝ) ≤ (m_lo : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hlogXk_le (le_of_lt hρ0)) hmlo
      have hmhi_Xk : m_hi ≤ ⌊c' * Real.log (Xk : ℝ)⌋₊ := by
        have h1 : (m_hi : ℝ) ≤ c * Real.log (X : ℝ) := le_trans (Nat.cast_le.mpr hmhi) (Nat.floor_le (by positivity))
        have h2 : c * Real.log (X : ℝ) ≤ c' * Real.log (Xk : ℝ) := by
          have hγ2 : γ ≤ (c' - c) / c' := min_le_right _ _
          have h3 : c ≤ c' * (1 - γ) := by
            have := (le_div_iff₀ hc'_pos).mp hγ2; linarith
          nlinarith [mul_le_mul_of_nonneg_left hlogXk_ge (le_of_lt hc'_pos)]
        exact Nat.le_floor (le_trans h1 h2)
      have hmono : probDyadicOddMod3 Xk 0 0 (fun N =>
            ∃ j ∈ Finset.Icc m_lo m_hi,
              ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10 < syracuseVal (syracuseIter j N)) ≤
          probDyadicOddMod3 Xk 0 0 (fun N =>
            ∃ j ∈ Finset.Icc m_lo m_hi,
              ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (Xk : ℝ))⌋₊ + 10 < syracuseVal (syracuseIter j N)) := by
        apply probDyadicOddMod3_mono; intro N _ ⟨j, hj, hgt⟩
        refine ⟨j, hj, lt_of_le_of_lt ?_ hgt⟩
        apply Nat.add_le_add_right
        apply Nat.floor_mono
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact Real.log_le_log (by linarith) hlogXk_le
      have hdy_bd := hdy hXk2 hmlo_Xk hmhi_Xk
      have hrpow_cmp : (Real.log (Xk : ℝ)) ^ (-(A : ℝ)) ≤ (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have hlogXk_pos : 0 < Real.log (Xk : ℝ) := by linarith
        rw [Real.rpow_neg (le_of_lt hlogXk_pos), Real.rpow_neg (le_of_lt hlogX_pos),
          Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (pow_pos hlogXk_pos A) (pow_pos hlogX_pos A), one_mul]
        calc (Real.log (X : ℝ)) ^ A = (2 * ((1 / 2 : ℝ) * Real.log (X : ℝ))) ^ A := by congr 1; ring
          _ = (2 : ℝ) ^ A * ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ A * (Real.log (Xk : ℝ)) ^ A :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogXk_half A) (by positivity)
      have := mul_le_mul_of_nonneg_left hrpow_cmp (le_of_lt hK_dy_pos)
      linarith [show K_dy * ((2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))) =
        K_dy * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by ring]
    have hlift := probOddIcc_sub_le_of_dyadic (show 1 ≤ X by omega)
      (fun N => ∃ j ∈ Finset.Icc m_lo m_hi,
        ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10 < syracuseVal (syracuseIter j N))
      (p := 0) le_rfl (by norm_num) (by positivity) hshells
    rw [sub_zero, abs_of_nonneg (probOddIcc_nonneg _ _)] at hlift
    -- Core fraction `(oddIcc (X / 2^K_sh)).card / (oddIcc X).card ≤ 4 * (log X)^(-A)`!
    have hcore : ((oddIcc (X / 2 ^ K_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤
        4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [oddIcc_card_eq, oddIcc_card_eq]
      have h2K_ge : (Real.log (X : ℝ)) ^ (A + 1) ≤ (2 : ℝ) ^ K_sh := by
        set n_fl : ℕ := ⌊((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊
        have hlt := Nat.lt_floor_add_one (((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)
        have hK_ge : ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K_sh : ℝ) := by
          have hcast : (K_sh : ℝ) = (n_fl : ℝ) + 1 := by
            show ((n_fl + 1 : ℕ) : ℝ) = (n_fl : ℝ) + 1; push_cast; rfl
          linarith only [hlt, hcast]
        have hmul := mul_le_mul_of_nonneg_right hK_ge (le_of_lt hlog2_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at hmul
        have hexp := Real.exp_le_exp.mpr hmul
        have h2pow : Real.exp ((K_sh : ℝ) * Real.log 2) = (2 : ℝ) ^ K_sh := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
        have hrhs : Real.exp (((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))) = (Real.log (X : ℝ)) ^ (A + 1) := by
          rw [mul_comm, ← Real.rpow_def_of_pos hlogX_pos, Real.rpow_natCast]
        linarith only [hexp, h2pow, hrhs]
      have hden : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
        have hnat : X ≤ 2 * ((X + 1) / 2) := by omega
        have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hnum : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh + 1 := by
        set q := X / 2 ^ K_sh
        have hnat : (q + 1) / 2 ≤ q + 1 := Nat.div_le_self (q + 1) 2
        have h1 : (((q + 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hnat
        have h2 : (q : ℝ) * (2 : ℝ) ^ K_sh ≤ (X : ℝ) := by
          have : q * 2 ^ K_sh ≤ X := by dsimp only [q]; rw [mul_comm]; exact Nat.mul_div_le X (2 ^ K_sh)
          exact_mod_cast this
        have h3 : (q : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh :=
          (le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K_sh by positivity)).mpr h2
        linarith only [h1, h3]
      have h1X : (1 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh := by
        rw [one_le_div (show (0 : ℝ) < (2 : ℝ) ^ K_sh by positivity)]
        have hlog : Real.log ((2 : ℝ) ^ K_sh) ≤ Real.log (X : ℝ) := by
          rw [Real.log_pow]; have hγh : γ ≤ 1 / 2 := min_le_left _ _
          have := mul_le_mul_of_nonneg_right hγh (le_of_lt hlogX_pos)
          linarith only [hKsh_small, this, hlogX_pos]
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
      have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hden
      have hquot : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ) ≤ 4 / (2 : ℝ) ^ K_sh := by
        rw [div_le_div_iff₀ hden_pos (show (0 : ℝ) < (2 : ℝ) ^ K_sh by positivity)]
        have hnum2 : (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) * (2 : ℝ) ^ K_sh ≤ 2 * (X : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right (show (((X / 2 ^ K_sh + 1) / 2 : ℕ) : ℝ) ≤ 2 * ((X : ℝ) / (2 : ℝ) ^ K_sh) by linarith only [hnum, h1X])
            (show (0 : ℝ) ≤ (2 : ℝ) ^ K_sh by positivity)
          rw [mul_assoc, div_mul_cancel₀ _ (show (2 : ℝ) ^ K_sh ≠ 0 by positivity)] at h1
          exact h1
        linarith only [hnum2, hden]
      have hinv : 4 / (2 : ℝ) ^ K_sh ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_natCast, ← div_eq_mul_inv]
        apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hlogX_pos A)
        have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
          rw [pow_succ]
          have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log (X : ℝ) by linarith only [hlogX_16])
            (pow_nonneg (le_of_lt hlogX_pos) A)
          linarith only [hm]
        linarith only [hpow_le, h2K_ge]
      linarith only [hquot, hinv]
    have hK_ge : K_big ≤ K := le_max_right _ _
    have hfin := mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    dsimp only [K_big] at hfin
    linarith only [hlift, hcore, hfin, show K_big * (Real.log (X : ℝ)) ^ (-(A : ℝ)) =
      K_dy * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by dsimp only [K_big]; ring]
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ L_min ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (L_min ^ (A : ℝ)) K_big)
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith [probOddIcc_le_one X (fun N =>
      ∃ j ∈ Finset.Icc m_lo m_hi,
        ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10 < syracuseVal (syracuseIter j N))]

/-! ### Corollary 7.2 — Superpolynomial Diffusive Concentration (`oddIcc`, `[1, X]`, ALL APs) -/

private theorem probOddIcc_le_add {X : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ oddIcc X, P N → Q N ∨ R N) :
    probOddIcc X P ≤ probOddIcc X Q + probOddIcc X R := by
  classical
  unfold probOddIcc; rw [← add_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]; apply Nat.cast_le.mpr
  have hsub : (oddIcc X).filter P ⊆ (oddIcc X).filter Q ∪ (oddIcc X).filter R := by
    intro N hN; simp only [Finset.mem_union, Finset.mem_filter] at hN ⊢
    rcases h N hN.1 hN.2 with hQ | hR
    · exact Or.inl ⟨hN.1, hQ⟩
    · exact Or.inr ⟨hN.1, hR⟩
  convert le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem probOddIcc_exists_le_sum {X : ℕ} {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop) :
    probOddIcc X (fun N => ∃ j ∈ s, P j N) ≤ ∑ j ∈ s, probOddIcc X (P j) := by
  classical
  unfold probOddIcc; rw [← Finset.sum_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]; apply Nat.cast_le.mpr
  have hsub : (oddIcc X).filter (fun N => ∃ j ∈ s, P j N) ⊆ s.biUnion (fun j => (oddIcc X).filter (P j)) := by
    intro N hN; simp only [Finset.mem_filter, Finset.mem_biUnion] at hN ⊢
    rcases hN.2 with ⟨j, hj, hP⟩; exact ⟨j, hj, hN.1, hP⟩
  convert le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

private theorem probDyadicOddMod3_le_add {X m₀ : ℕ} {Z₀ : ZMod (3 ^ m₀)} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ dyadicOddMod3 X m₀ Z₀, P N → Q N ∨ R N) :
    probDyadicOddMod3 X m₀ Z₀ P ≤ probDyadicOddMod3 X m₀ Z₀ Q + probDyadicOddMod3 X m₀ Z₀ R := by
  classical
  unfold probDyadicOddMod3; rw [← add_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]; apply Nat.cast_le.mpr
  have hsub : (dyadicOddMod3 X m₀ Z₀).filter P ⊆
      (dyadicOddMod3 X m₀ Z₀).filter Q ∪ (dyadicOddMod3 X m₀ Z₀).filter R := by
    intro N hN; simp only [Finset.mem_union, Finset.mem_filter] at hN ⊢
    rcases h N hN.1 hN.2 with hQ | hR
    · exact Or.inl ⟨hN.1, hQ⟩
    · exact Or.inr ⟨hN.1, hR⟩
  convert le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem probDyadicOddMod3_exists_le_sum {X m₀ : ℕ} {Z₀ : ZMod (3 ^ m₀)} {ι : Type*}
    (s : Finset ι) (P : ι → ℕ → Prop) :
    probDyadicOddMod3 X m₀ Z₀ (fun N => ∃ j ∈ s, P j N) ≤
      ∑ j ∈ s, probDyadicOddMod3 X m₀ Z₀ (P j) := by
  classical
  unfold probDyadicOddMod3; rw [← Finset.sum_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sum]; apply Nat.cast_le.mpr
  have hsub : (dyadicOddMod3 X m₀ Z₀).filter (fun N => ∃ j ∈ s, P j N) ⊆
      s.biUnion (fun j => (dyadicOddMod3 X m₀ Z₀).filter (P j)) := by
    intro N hN; simp only [Finset.mem_filter, Finset.mem_biUnion] at hN ⊢
    rcases hN.2 with ⟨j, hj, hP⟩; exact ⟨j, hj, hN.1, hP⟩
  convert le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le

/-- Elementary fraction bound for `{N ∈ oddIcc X : N < X / (log X)^A}`. -/
private theorem probOddIcc_lt_cut_le {X A : ℕ} (hX4 : 4 ≤ X)
    (hAlog : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (1 / 2) * Real.log (X : ℝ)) :
    probOddIcc X (fun N : ℕ => (N : ℝ) < (X : ℝ) / (Real.log (X : ℝ)) ^ A) ≤
      4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  classical
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set N_cut : ℝ := (X : ℝ) / (Real.log (X : ℝ)) ^ A
  unfold probOddIcc
  rw [oddIcc_card_eq, Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_natCast, ← div_eq_mul_inv]
  have hden : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
    have : X ≤ 2 * ((X + 1) / 2) := by omega
    have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
    linarith only [hR]
  have hnum : (((oddIcc X).filter (fun N : ℕ => (N : ℝ) < N_cut)).card : ℝ) ≤ N_cut + 1 := by
    have hsub : (oddIcc X).filter (fun N : ℕ => (N : ℝ) < N_cut) ⊆ Finset.Icc 1 (⌊N_cut⌋₊) := by
      intro N hN
      rcases Finset.mem_filter.mp hN with ⟨hmem, hlt⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1, Nat.le_floor (le_of_lt hlt)⟩
    have h1 : ((oddIcc X).filter (fun N : ℕ => (N : ℝ) < N_cut)).card ≤ ⌊N_cut⌋₊ :=
      le_trans (Finset.card_le_card hsub) (by rw [Nat.card_Icc]; omega)
    have h2 : (((oddIcc X).filter (fun N : ℕ => (N : ℝ) < N_cut)).card : ℝ) ≤ (⌊N_cut⌋₊ : ℝ) := Nat.cast_le.mpr h1
    linarith only [h2, Nat.floor_le (show 0 ≤ N_cut by positivity)]
  have hNcut_ge1 : (1 : ℝ) ≤ N_cut := by
    dsimp only [N_cut]; rw [one_le_div (pow_pos hlogX_pos A)]
    have hlog_le : Real.log ((Real.log (X : ℝ)) ^ A) ≤ Real.log (X : ℝ) := by
      rw [Real.log_pow]; linarith only [hAlog, hlogX_pos]
    exact (Real.log_le_log_iff (pow_pos hlogX_pos A) (by positivity)).mp hlog_le
  have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hden
  rw [div_le_div_iff₀ hden_pos (pow_pos hlogX_pos A)]
  have h1 : (((oddIcc X).filter (fun N : ℕ => (N : ℝ) < N_cut)).card : ℝ) * (Real.log (X : ℝ)) ^ A ≤ 2 * (X : ℝ) := by
    have hle2 : (((oddIcc X).filter (fun N : ℕ => (N : ℝ) < N_cut)).card : ℝ) ≤ 2 * N_cut := by
      linarith only [hnum, hNcut_ge1]
    have hmul := mul_le_mul_of_nonneg_right hle2 (le_of_lt (pow_pos hlogX_pos A))
    dsimp only [N_cut] at hmul
    rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt (pow_pos hlogX_pos A))] at hmul
    exact hmul
  linarith only [h1, hden]

/-- For `N ∈ oddIcc X` with `N ≥ X / (log X)^A`, compares `log N`, `√(log N log log N)`, and `exp(s) N^ε`
to `X`-scale quantities. -/
private theorem syracuse_diffusive_good_N {X A N : ℕ} {ε C_s s : ℝ}
    (hε1 : ε < 1) (hX100 : 100 ≤ Real.log (X : ℝ)) (hN : N ∈ oddIcc X)
    (hNcut : (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤ (N : ℝ))
    (hAlog : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (1 / 4) * Real.log (X : ℝ))
    (hCs_log : (C_s + 2) * Real.log (Real.log (X : ℝ)) ≤ ((1 - ε) / 4) * Real.log (X : ℝ))
    (hs : |s| ≤ C_s * Real.log (Real.log (X : ℝ))) :
    Real.log (X : ℝ) - (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (N : ℝ) ∧
    Real.log (N : ℝ) ≤ Real.log (X : ℝ) ∧
    (3 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
      Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
    Real.exp s * (N : ℝ) ^ ε < (N : ℝ) := by
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hX100]
  have hXpos : (0 : ℝ) < (X : ℝ) := by
    by_contra h0; push Not at h0
    have : X = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg X)
    rw [this, Nat.cast_zero, Real.log_zero] at hlogX_pos; linarith only [hlogX_pos]
  have hll_2 : (2 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
    have h10 : Real.exp 2 ≤ Real.log (X : ℝ) := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1, h2, hX100]
    have := Real.log_le_log (Real.exp_pos 2) h10; rwa [Real.log_exp] at this
  rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1 with ⟨hN1, hNX⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hNpos (Nat.cast_le.mpr hNX)
  have hlogN_ge : Real.log (X : ℝ) - (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hNcut
    rw [Real.log_div (ne_of_gt hXpos) (ne_of_gt (pow_pos hlogX_pos A)), Real.log_pow] at h1
    exact h1
  have hlogN_34 : (3 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N : ℝ) := by linarith only [hlogN_ge, hAlog]
  have hloglogN_ge : (3 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hlogN_34
    rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at h1
    have hlog34 : -(1 / 2 : ℝ) ≤ Real.log (3 / 4 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]; linarith only [this]
    linarith only [h1, hlog34, hll_2]
  have hrt : (3 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
      Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
    have hprod : ((3 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) ^ 2 ≤
        Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 := mul_le_mul hlogN_34 hloglogN_ge (by positivity) (by linarith only [hlogN_34, hlogX_pos])
      nlinarith only [h1]
    have h2 := Real.sqrt_le_sqrt hprod
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hBN : Real.exp s * (N : ℝ) ^ ε < (N : ℝ) := by
    rw [← Real.log_lt_log_iff (by positivity) hNpos, Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity),
      Real.log_exp, Real.log_rpow hNpos]
    have hs_le : s ≤ C_s * Real.log (Real.log (X : ℝ)) := (abs_le.mp hs).2
    have h1ε : 0 < 1 - ε := by linarith only [hε1]
    have h4 := mul_le_mul_of_nonneg_left hlogN_34 (le_of_lt h1ε)
    have hpos_1εX : 0 < (1 - ε) * Real.log (X : ℝ) := mul_pos h1ε hlogX_pos
    linarith only [hs_le, hCs_log, h4, hll_2, hpos_1εX,
      show (1 - ε) * ((3 / 4 : ℝ) * Real.log (X : ℝ)) = (3 / 4 : ℝ) * ((1 - ε) * Real.log (X : ℝ)) by ring,
      show ((1 - ε) / 4) * Real.log (X : ℝ) = (1 / 4 : ℝ) * ((1 - ε) * Real.log (X : ℝ)) by ring,
      show (C_s + 2) * Real.log (Real.log (X : ℝ)) = C_s * Real.log (Real.log (X : ℝ)) + 2 * Real.log (Real.log (X : ℝ)) by ring,
      show (1 - ε) * Real.log (N : ℝ) = Real.log (N : ℝ) - ε * Real.log (N : ℝ) by ring]
  exact ⟨hlogN_ge, hlogN_le, hrt, hBN⟩

/-- Factored pointwise reduction of both "too slow" and "too fast" Syracuse stopping-time events
to large deviations `lam < |S_j(N) - 2 j|` of `syracuseVals`. -/
private theorem syracuse_diffusive_pointwise {X A N m_lo m_hi : ℕ} {ε C_s C_0 s W lam : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) (hC0_pos : 0 < C_0) (hW_pos : 0 < W)
    (hlogX_pos : 0 < Real.log (X : ℝ)) (hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)))
    (hN : N ∈ oddIcc X)
    (hgood : Real.log (X : ℝ) - (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ Real.log (X : ℝ) ∧
      (3 / 4 : ℝ) * W ≤ Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
      Real.exp s * (N : ℝ) ^ ε < (N : ℝ))
    (hs : |s| ≤ C_s * Real.log (Real.log (X : ℝ)))
    (hmhi_eq : m_hi = ⌊syrMu * (1 - ε) * Real.log (X : ℝ) + (C_0 / 2) * W⌋₊)
    (hmlo_eq : m_lo = ⌊syrMu * (1 - ε) * Real.log (X : ℝ) - (C_0 / 2) * W⌋₊)
    (hW_small2 : C_0 * Real.log (4 / 3 : ℝ) * W ≤ ((1 - ε) / 4) * Real.log (X : ℝ))
    (hll_le_W : (syrMu * (A : ℝ) + C_s + 2 + C_0 + 2) * Real.log (Real.log (X : ℝ)) ≤
      (C_0 / 8) * Real.log (4 / 3 : ℝ) * W)
    (hlam_eq : lam * Real.log 2 = (C_0 / 4) * Real.log (4 / 3 : ℝ) * W) :
    ((Real.log (syracuseIter m_hi N : ℝ) -
        (Real.log (N : ℝ) + (m_hi : ℝ) * Real.log 3 - ((syracuseVals m_hi N).sum : ℝ) * Real.log 2) ≤ 1) →
      (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
          C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
        Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ)) →
      lam < |((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)|) ∧
    ((∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
          C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
        (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) →
      ∃ j ∈ Finset.Icc 1 m_lo, lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h1ε : 0 < 1 - ε := by linarith only [hε1]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1
  have hoddN : Odd N := (Finset.mem_filter.mp hN).2
  rcases hgood with ⟨hlogN_ge, hlogN_le, hrt, hBN⟩
  have hsyr_mul : syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε) * Real.log (X : ℝ) := by
    unfold syrMu; field_simp [ne_of_gt hlog43_pos]
  constructor
  · intro hap hslow
    have hmhi_in : (m_hi : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
        C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
      have hfl : (m_hi : ℝ) ≤ syrMu * (1 - ε) * Real.log (X : ℝ) + (C_0 / 2) * W := by
        rw [hmhi_eq]; exact Nat.floor_le (by have := syrMu_pos; positivity)
      have hdiff : syrMu * (1 - ε) * (Real.log (X : ℝ) - Real.log (N : ℝ)) ≤
          syrMu * (A : ℝ) * Real.log (Real.log (X : ℝ)) := by
        have hm1 := mul_le_mul_of_nonneg_left (show Real.log (X : ℝ) - Real.log (N : ℝ) ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) by linarith only [hlogN_ge])
          (show 0 ≤ syrMu * (1 - ε) by have := syrMu_pos; positivity)
        have hm2 := mul_le_mul_of_nonneg_right (show syrMu * (1 - ε) ≤ syrMu by nlinarith only [syrMu_pos, hε0])
          (show 0 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) by positivity)
        linarith only [hm1, hm2, show syrMu * ((A : ℝ) * Real.log (Real.log (X : ℝ))) = syrMu * (A : ℝ) * Real.log (Real.log (X : ℝ)) by ring]
      have hW_cmp : (syrMu * (A : ℝ)) * Real.log (Real.log (X : ℝ)) ≤ (C_0 / 4) * W := by
        have h2 : syrMu * (A : ℝ) ≤ syrMu * (A : ℝ) + C_s + 2 + C_0 + 2 := by linarith only [hCs, hC0_pos]
        have hm1 := mul_le_mul_of_nonneg_right h2 (by linarith only [hloglog_ge] : 0 ≤ Real.log (Real.log (X : ℝ)))
        have hm2 := mul_le_mul_of_nonneg_right (le_of_lt log_four_thirds_lt_one_clt) (show 0 ≤ (C_0 / 8) * W by positivity)
        have hC0W_nn : 0 ≤ C_0 * W := by positivity
        linarith only [hm1, hll_le_W, hm2, hC0W_nn,
          show Real.log (4 / 3 : ℝ) * ((C_0 / 8) * W) = (C_0 / 8) * Real.log (4 / 3 : ℝ) * W by ring]
      have hC0_rt := mul_le_mul_of_nonneg_left hrt (le_of_lt hC0_pos)
      linarith only [hfl, hdiff, hW_cmp, hC0_rt,
        show syrMu * (1 - ε) * (Real.log (X : ℝ) - Real.log (N : ℝ)) = syrMu * (1 - ε) * Real.log (X : ℝ) - syrMu * (1 - ε) * Real.log (N : ℝ) by ring,
        show C_0 * ((3 / 4 : ℝ) * W) = (3 / 4 : ℝ) * C_0 * W by ring]
    have hgt := hslow m_hi hmhi_in
    have hlog_gt : s + ε * Real.log (N : ℝ) < Real.log (syracuseIter m_hi N : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hgt
      rwa [Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity), Real.log_exp, Real.log_rpow hNpos] at h1
    have hmhi_ge : syrMu * (1 - ε) * Real.log (X : ℝ) + (C_0 / 2) * W - 1 ≤ (m_hi : ℝ) := by
      have := Nat.lt_floor_add_one (syrMu * (1 - ε) * Real.log (X : ℝ) + (C_0 / 2) * W)
      rw [hmhi_eq]; linarith only [this]
    have h1 : (((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)) * Real.log 2 <
        (1 - ε) * Real.log (N : ℝ) - (m_hi : ℝ) * Real.log (4 / 3 : ℝ) - s + 1 := by
      have hmul43 : (m_hi : ℝ) * Real.log (4 / 3 : ℝ) = 2 * (m_hi : ℝ) * Real.log 2 - (m_hi : ℝ) * Real.log 3 := by
        rw [log_four_thirds_eq_two_log2_sub_log3]; ring
      linarith only [hlog_gt, hap, hmul43, show (1 - ε) * Real.log (N : ℝ) = Real.log (N : ℝ) - ε * Real.log (N : ℝ) by ring,
        show (((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)) * Real.log 2 =
          ((syracuseVals m_hi N).sum : ℝ) * Real.log 2 - 2 * (m_hi : ℝ) * Real.log 2 by ring]
    have h2 : (m_hi : ℝ) * Real.log (4 / 3 : ℝ) ≥ (1 - ε) * Real.log (X : ℝ) + (C_0 / 2) * Real.log (4 / 3 : ℝ) * W - 1 := by
      have hm := mul_le_mul_of_nonneg_right hmhi_ge (le_of_lt hlog43_pos)
      linarith only [hm, hsyr_mul, log_four_thirds_lt_one_clt,
        show (syrMu * (1 - ε) * Real.log (X : ℝ) + C_0 / 2 * W - 1) * Real.log (4 / 3 : ℝ) =
          syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) + (C_0 / 2) * Real.log (4 / 3 : ℝ) * W - Real.log (4 / 3 : ℝ) by ring]
    have hll_err : (C_s + 2) * Real.log (Real.log (X : ℝ)) ≤ (C_0 / 8) * Real.log (4 / 3 : ℝ) * W := by
      have hle : C_s + 2 ≤ syrMu * (A : ℝ) + C_s + 2 + C_0 + 2 := by
        have : 0 ≤ syrMu * (A : ℝ) := by have := syrMu_pos; positivity
        linarith only [this, hC0_pos]
      linarith only [mul_le_mul_of_nonneg_right hle (by linarith only [hloglog_ge] : 0 ≤ Real.log (Real.log (X : ℝ))), hll_le_W]
    have hS_lt : (((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)) * Real.log 2 < -(lam * Real.log 2) := by
      have hs_ge : -(C_s * Real.log (Real.log (X : ℝ))) ≤ s := (abs_le.mp hs).1
      have h1ε_cmp := mul_le_mul_of_nonneg_left hlogN_le (le_of_lt h1ε)
      have hC0W43_pos : 0 < (C_0 / 8) * Real.log (4 / 3 : ℝ) * W := by positivity
      linarith only [h1, h2, hs_ge, hlam_eq, hll_err, h1ε_cmp, hC0W43_pos, hloglog_ge,
        show (C_s + 2) * Real.log (Real.log (X : ℝ)) = C_s * Real.log (Real.log (X : ℝ)) + 2 * Real.log (Real.log (X : ℝ)) by ring]
    have hneg : ((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ) < -lam :=
      lt_of_mul_lt_mul_right (by linarith only [hS_lt, show -(lam * Real.log 2) = (-lam) * Real.log 2 by ring]) (le_of_lt hlog2_pos)
    linarith only [hneg, neg_le_abs (((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ))]
  · rintro ⟨j, hjle, hjB⟩
    have hj1 : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      rw [this, syracuseIter_zero] at hjB; linarith only [hjB, hBN]
    have hj_mlo : j ≤ m_lo := by
      rw [hmlo_eq]; apply Nat.le_floor
      have h1 := mul_le_mul_of_nonneg_left hlogN_le (show 0 ≤ syrMu * (1 - ε) by have := syrMu_pos; positivity)
      have h2 := mul_le_mul_of_nonneg_left hrt (le_of_lt hC0_pos)
      have hC0W_nn : 0 ≤ C_0 * W := by positivity
      linarith only [hjle, h1, h2, hC0W_nn, show C_0 * ((3 / 4 : ℝ) * W) = (3 / 4 : ℝ) * (C_0 * W) by ring]
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj1, hj_mlo⟩, ?_⟩
    have hlin_j := log_syracuseIter_ge_linear (k := j) hoddN
    have hlog_le : Real.log (syracuseIter j N : ℝ) ≤ s + ε * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos_of_odd hoddN)) hjB
      rwa [Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity), Real.log_exp, Real.log_rpow hNpos] at h1
    have hj_le_R : (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (X : ℝ) - (C_0 / 2) * W := by
      have hnn : 0 ≤ syrMu * (1 - ε) * Real.log (X : ℝ) - (C_0 / 2) * W := by
        rw [← mul_le_mul_iff_left₀ hlog43_pos, zero_mul]
        have h1εX : 0 < (1 - ε) * Real.log (X : ℝ) := mul_pos h1ε hlogX_pos
        linarith only [hW_small2, hsyr_mul, h1εX,
          show (syrMu * (1 - ε) * Real.log (X : ℝ) - (C_0 / 2) * W) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) - (1 / 2) * (C_0 * Real.log (4 / 3 : ℝ) * W) by ring]
      rw [hmlo_eq] at hj_mlo; exact le_trans (Nat.cast_le.mpr hj_mlo) (Nat.floor_le hnn)
    have h1 : (1 - ε) * Real.log (N : ℝ) - (j : ℝ) * Real.log (4 / 3 : ℝ) - s ≤
        (((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 := by
      have hmul43 : (j : ℝ) * Real.log (4 / 3 : ℝ) = 2 * (j : ℝ) * Real.log 2 - (j : ℝ) * Real.log 3 := by
        rw [log_four_thirds_eq_two_log2_sub_log3]; ring
      linarith only [hlin_j, hlog_le, hmul43,
        show (1 - ε) * Real.log (N : ℝ) = Real.log (N : ℝ) - ε * Real.log (N : ℝ) by ring,
        show (((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 =
          ((syracuseVals j N).sum : ℝ) * Real.log 2 - 2 * (j : ℝ) * Real.log 2 by ring]
    have h2 : (j : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - ε) * Real.log (X : ℝ) - (C_0 / 2) * Real.log (4 / 3 : ℝ) * W := by
      have hm := mul_le_mul_of_nonneg_right hj_le_R (le_of_lt hlog43_pos)
      linarith only [hm, hsyr_mul,
        show (syrMu * (1 - ε) * Real.log (X : ℝ) - (C_0 / 2) * W) * Real.log (4 / 3 : ℝ) =
          syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) - (C_0 / 2) * Real.log (4 / 3 : ℝ) * W by ring]
    have hll_err : ((A : ℝ) + C_s) * Real.log (Real.log (X : ℝ)) < (C_0 / 4) * Real.log (4 / 3 : ℝ) * W := by
      have hsyr_gt : (1 : ℝ) < syrMu := by unfold syrMu; rw [one_lt_div hlog43_pos]; exact log_four_thirds_lt_one_clt
      have hA_le : (A : ℝ) ≤ syrMu * (A : ℝ) := by
        have := mul_le_mul_of_nonneg_right (le_of_lt hsyr_gt) (Nat.cast_nonneg (α := ℝ) A); linarith only [this]
      have hle : (A : ℝ) + C_s ≤ syrMu * (A : ℝ) + C_s + 2 + C_0 + 2 := by linarith only [hA_le, hC0_pos]
      have hm := mul_le_mul_of_nonneg_right hle (by linarith only [hloglog_ge] : 0 ≤ Real.log (Real.log (X : ℝ)))
      have hpos : 0 < (C_0 / 8) * Real.log (4 / 3 : ℝ) * W := by positivity
      linarith only [hm, hll_le_W, hpos]
    have hdiff_N : (1 - ε) * (Real.log (X : ℝ) - Real.log (N : ℝ)) ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) := by
      have hm1 := mul_le_mul_of_nonneg_left (show Real.log (X : ℝ) - Real.log (N : ℝ) ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) by linarith only [hlogN_ge]) (le_of_lt h1ε)
      have hm2 := mul_le_mul_of_nonneg_right (show 1 - ε ≤ 1 by linarith only [hε0]) (show 0 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) by positivity)
      linarith only [hm1, hm2]
    have hS_gt : lam * Real.log 2 < (((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 := by
      have hs_le : s ≤ C_s * Real.log (Real.log (X : ℝ)) := (abs_le.mp hs).2
      linarith only [h1, h2, hs_le, hlam_eq, hll_err, hdiff_N,
        show (1 - ε) * (Real.log (X : ℝ) - Real.log (N : ℝ)) = (1 - ε) * Real.log (X : ℝ) - (1 - ε) * Real.log (N : ℝ) by ring,
        show ((A : ℝ) + C_s) * Real.log (Real.log (X : ℝ)) = (A : ℝ) * Real.log (Real.log (X : ℝ)) + C_s * Real.log (Real.log (X : ℝ)) by ring]
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right hS_gt (le_of_lt hlog2_pos)) (le_abs_self _)

/-- Shifted Syracuse diffusive concentration on `oddIcc X`: allows threshold `exp(s) * N^ε` for any
`|s| ≤ C_s * log log X`, which powers both `s = 0` and the `2^v`-shell lift to all `[1, X]`. -/
private theorem lagarias_weiss_syracuse_diffusive_concentration_odd_Icc_shift {ε C_s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) →
        probOddIcc X (fun N =>
          (∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
          (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  have hc_hi_pos : 0 < c_hi := div_pos (by linarith) log_four_thirds_pos_clt
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) :=
    div_lt_div_of_pos_right (by linarith) log_four_thirds_pos_clt
  obtain ⟨K_tvA, hK_tvA_pos, htvA⟩ := tv_fixed_horizon_odd_Icc A hA hc_hi_pos hc_hi_lt
  obtain ⟨K_tvA1, hK_tvA1_pos, htvA1⟩ := tv_fixed_horizon_odd_Icc (A + 1) (by omega) hc_hi_pos hc_hi_lt
  obtain ⟨K_lin, hK_lin_pos, hlin⟩ := probOddIcc_log_orbit_approx A hA hc_hi_pos hc_hi_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  set C_0 : ℝ := max 10 (16 * Real.log 2 * Real.sqrt (12 * ((A + 3 : ℕ) : ℝ)) /
    (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ))))
  have hC0_ge10 : 10 ≤ C_0 := le_max_left _ _
  have hC0_pos : 0 < C_0 := by linarith
  have hC0_sq : ((A + 3 : ℕ) : ℝ) ≤
      ((C_0 / 4 * Real.log (4 / 3 : ℝ) / Real.log 2) ^ 2) / (12 / Real.log (4 / 3 : ℝ)) := by
    have hge : 16 * Real.log 2 * Real.sqrt (12 * ((A + 3 : ℕ) : ℝ)) /
        (Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ))) ≤ C_0 := le_max_right _ _
    have hden_pos : 0 < Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (4 / 3 : ℝ)) := by positivity
    have hmul : 4 * Real.log 2 * Real.sqrt (12 * ((A + 3 : ℕ) : ℝ)) / Real.sqrt (Real.log (4 / 3 : ℝ)) ≤
        C_0 / 4 * Real.log (4 / 3 : ℝ) := by
      have h1 := (div_le_iff₀ hden_pos).mp hge
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hlog43_pos)]; nlinarith
    have hdiv : 4 * Real.sqrt (12 * ((A + 3 : ℕ) : ℝ)) / Real.sqrt (Real.log (4 / 3 : ℝ)) ≤
        C_0 / 4 * Real.log (4 / 3 : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      have hrew : 4 * Real.sqrt (12 * ((A + 3 : ℕ) : ℝ)) / Real.sqrt (Real.log (4 / 3 : ℝ)) * Real.log 2 =
          4 * Real.log 2 * Real.sqrt (12 * ((A + 3 : ℕ) : ℝ)) / Real.sqrt (Real.log (4 / 3 : ℝ)) := by ring
      linarith
    have hsq := mul_self_le_mul_self (by positivity) hdiv
    rw [← sq, ← sq, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hlog43_pos)] at hsq
    rw [le_div_iff₀ (by positivity)]
    have hrew : ((A + 3 : ℕ) : ℝ) * (12 / Real.log (4 / 3 : ℝ)) = 12 * ((A + 3 : ℕ) : ℝ) / Real.log (4 / 3 : ℝ) := by ring
    have h16 : 12 * ((A + 3 : ℕ) : ℝ) / Real.log (4 / 3 : ℝ) ≤
        4 ^ 2 * (12 * ((A + 3 : ℕ) : ℝ)) / Real.log (4 / 3 : ℝ) := by
      have hpos : 0 < 12 * ((A + 3 : ℕ) : ℝ) / Real.log (4 / 3 : ℝ) := by positivity
      linarith only [hpos, show 4 ^ 2 * (12 * ((A + 3 : ℕ) : ℝ)) / Real.log (4 / 3 : ℝ) =
        16 * (12 * ((A + 3 : ℕ) : ℝ) / Real.log (4 / 3 : ℝ)) by ring]
    linarith only [hsq, hrew, h16]
  set α_lam : ℝ := C_0 / 4 * Real.log (4 / 3 : ℝ) / Real.log 2
  have hα_pos : 0 < α_lam := by positivity
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨L_1, _, hbd1⟩ := sqrt_mul_log_le_mul_clt
    (c := min (ε / (4 * C_0 * Real.log (4 / 3 : ℝ))) ((1 - ε) / (4 * C_0 * Real.log (4 / 3 : ℝ))))
    (lt_min (by positivity) (by positivity))
  obtain ⟨L_2, _, hbd2⟩ := log_le_mul_sqrt_mul_log_clt
    (c := min (C_0 * Real.log (4 / 3 : ℝ) / (8 * (syrMu * (A : ℝ) + C_s + 2 + C_0 + 2)))
              (min (α_lam / (6 * ((A + 3 : ℕ) : ℝ))) (1 / (4 * (A : ℝ)))))
    (lt_min (by have := syrMu_pos; positivity) (lt_min (by positivity) (by positivity)))
  obtain ⟨L_3, _, hbd3⟩ := log_le_mul_sqrt_mul_log_clt (c := 1) one_pos
  obtain ⟨L_4, _, hbd4⟩ := sqrt_mul_log_le_mul_clt
    (c := min (1 / (4 * (A : ℝ))) ((1 - ε) / (4 * (C_s + 2))))
    (lt_min (by positivity) (by positivity))
  set L_min : ℝ := max (max (max L_1 L_2) (max L_3 L_4)) 100
  have hL_min_pos : 0 < L_min := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set K_big : ℝ := 4 + K_lin + K_tvA + 4 + (c_hi + 1) * (K_tvA1 + 4)
  set K : ℝ := max (L_min ^ (A : ℝ)) K_big
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_min_pos _) (le_max_left _ _)
  refine ⟨C_0, K, hC0_pos, hK_pos, fun {X} hX4 {s} hs => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
    have hL1 : L_1 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge))
    have hL2 : L_2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge))
    have hL3 : L_3 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hL4 : L_4 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    set W : ℝ := Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
    have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
    have hW_small1 : C_0 * Real.log (4 / 3 : ℝ) * W ≤ (ε / 4) * Real.log (X : ℝ) := by
      have h1 := le_trans (hbd1 (Real.log (X : ℝ)) hL1)
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_0 * Real.log (4 / 3 : ℝ) by positivity)
      have hrew : C_0 * Real.log (4 / 3 : ℝ) * (ε / (4 * C_0 * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
          (ε / 4) * Real.log (X : ℝ) := by field_simp [ne_of_gt hC0_pos, ne_of_gt hlog43_pos]
      linarith only [h2, hrew]
    have hW_small2 : C_0 * Real.log (4 / 3 : ℝ) * W ≤ ((1 - ε) / 4) * Real.log (X : ℝ) := by
      have h1 := le_trans (hbd1 (Real.log (X : ℝ)) hL1)
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos))
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_0 * Real.log (4 / 3 : ℝ) by positivity)
      have hrew : C_0 * Real.log (4 / 3 : ℝ) * ((1 - ε) / (4 * C_0 * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
          ((1 - ε) / 4) * Real.log (X : ℝ) := by field_simp [ne_of_gt hC0_pos, ne_of_gt hlog43_pos]
      linarith only [h2, hrew]
    have hll_le_W : (syrMu * (A : ℝ) + C_s + 2 + C_0 + 2) * Real.log (Real.log (X : ℝ)) ≤
        (C_0 / 8) * Real.log (4 / 3 : ℝ) * W := by
      have h1 := le_trans (hbd2 (Real.log (X : ℝ)) hL2) (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hW_pos))
      have hden_pos : 0 < syrMu * (A : ℝ) + C_s + 2 + C_0 + 2 := by have := syrMu_pos; positivity
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hden_pos)
      have hrew : (syrMu * (A : ℝ) + C_s + 2 + C_0 + 2) *
          (C_0 * Real.log (4 / 3 : ℝ) / (8 * (syrMu * (A : ℝ) + C_s + 2 + C_0 + 2)) * W) =
          (C_0 / 8) * Real.log (4 / 3 : ℝ) * W := by field_simp [ne_of_gt hden_pos]
      linarith only [h2, hrew]
    have hAlog_le_qtr : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (1 / 4) * Real.log (X : ℝ) := by
      have h1 := hbd3 (Real.log (X : ℝ)) hL3
      have h2 := le_trans (hbd4 (Real.log (X : ℝ)) hL4) (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos))
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 (by linarith only [h2] : 1 * W ≤ 1 / (4 * (A : ℝ)) * Real.log (X : ℝ)))
        (Nat.cast_nonneg (α := ℝ) A)
      have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (show A ≠ 0 by omega)
      have hrew : (A : ℝ) * (1 / (4 * (A : ℝ)) * Real.log (X : ℝ)) = (1 / 4) * Real.log (X : ℝ) := by field_simp [hA_ne]
      linarith only [h3, hrew]
    have hCs_log_qtr : (C_s + 2) * Real.log (Real.log (X : ℝ)) ≤ ((1 - ε) / 4) * Real.log (X : ℝ) := by
      have h1 := hbd3 (Real.log (X : ℝ)) hL3
      have h2 := le_trans (hbd4 (Real.log (X : ℝ)) hL4) (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos))
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 (by linarith only [h2] : 1 * W ≤ (1 - ε) / (4 * (C_s + 2)) * Real.log (X : ℝ)))
        (show 0 ≤ C_s + 2 by positivity)
      have hrew : (C_s + 2) * ((1 - ε) / (4 * (C_s + 2)) * Real.log (X : ℝ)) = ((1 - ε) / 4) * Real.log (X : ℝ) := by
        field_simp [show C_s + 2 ≠ 0 by positivity]
      linarith only [h3, hrew]
    set N_cut : ℝ := (X : ℝ) / (Real.log (X : ℝ)) ^ A
    have hsmall_bd : probOddIcc X (fun N : ℕ => (N : ℝ) < N_cut) ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      probOddIcc_lt_cut_le hX4 (by linarith only [hAlog_le_qtr, hlogX_pos])
    set m_hi : ℕ := ⌊syrMu * (1 - ε) * Real.log (X : ℝ) + (C_0 / 2) * W⌋₊
    set m_lo : ℕ := ⌊syrMu * (1 - ε) * Real.log (X : ℝ) - (C_0 / 2) * W⌋₊
    have hmhi_le : m_hi ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ := by
      apply Nat.floor_mono; dsimp only [syrMu, c_hi]
      have hrew1 : 1 / Real.log (4 / 3 : ℝ) * (1 - ε) * Real.log (X : ℝ) = (1 - ε) * Real.log (X : ℝ) / Real.log (4 / 3 : ℝ) := by ring
      have hrew2 : (1 - ε / 2) / Real.log (4 / 3 : ℝ) * Real.log (X : ℝ) = (1 - ε / 2) * Real.log (X : ℝ) / Real.log (4 / 3 : ℝ) := by ring
      rw [hrew1, hrew2]
      have hdiv := (le_div_iff₀ hlog43_pos).mpr (show (C_0 / 2) * W * Real.log (4 / 3 : ℝ) ≤ (ε / 2) * Real.log (X : ℝ) by
        linarith only [hW_small1, show (C_0 / 2) * W * Real.log (4 / 3 : ℝ) = (1 / 2) * (C_0 * Real.log (4 / 3 : ℝ) * W) by ring,
          mul_pos hε0 hlogX_pos])
      linarith only [hdiv, show (1 - ε) * Real.log (X : ℝ) / Real.log (4 / 3 : ℝ) + (ε / 2) * Real.log (X : ℝ) / Real.log (4 / 3 : ℝ) =
        (1 - ε / 2) * Real.log (X : ℝ) / Real.log (4 / 3 : ℝ) by ring]
    have hmlo_le_mhi : m_lo ≤ m_hi := Nat.floor_mono (by
      have hnn : 0 ≤ (C_0 / 2) * W := by positivity
      linarith only [hnn])
    have hmhi_ge1 : 1 ≤ m_hi := by
      rw [Nat.one_le_floor_iff]
      have hW10 : 10 ≤ W := by
        have h10 : Real.sqrt 100 = 10 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have := Real.sqrt_le_sqrt (show (100 : ℝ) ≤ Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) by nlinarith only [hlogX_100, hloglog_ge])
        dsimp only [W]; linarith only [this, h10]
      have h1 : (1 : ℝ) ≤ (C_0 / 2) * W := by nlinarith only [hC0_ge10, hW10]
      have hpos0 : 0 ≤ syrMu * (1 - ε) * Real.log (X : ℝ) := by have := syrMu_pos; positivity
      linarith only [h1, hpos0]
    have hmhi_real_le : (m_hi : ℝ) ≤ (1 / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) :=
      le_trans (Nat.cast_le.mpr hmhi_le) (le_trans (Nat.floor_le (by positivity))
        (mul_le_mul_of_nonneg_right (le_of_lt hc_hi_lt) (le_of_lt hlogX_pos)))
    set lam : ℝ := α_lam * W
    have hlam_eq : lam * Real.log 2 = (C_0 / 4) * Real.log (4 / 3 : ℝ) * W := by
      dsimp only [lam, α_lam]; field_simp [ne_of_gt hlog2_pos]
    have hch_bd : ∀ j : ℕ, 1 ≤ j → j ≤ m_hi →
        syrSumLaw j (fun S => lam < |(S : ℝ) - 2 * (j : ℝ)|) ≤
          4 * (Real.log (X : ℝ)) ^ (-((A + 2 : ℕ) : ℝ)) := by
      intro j hj1 hjm
      have hch := syrSumLaw_two_sided_chernoff hj1 (show 0 ≤ lam by positivity)
      have hexp1 : Real.exp (-(lam ^ 2 / (12 * (j : ℝ)))) ≤ (Real.log (X : ℝ)) ^ (-((A + 2 : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos hlogX_pos]; apply Real.exp_le_exp.mpr
        have hj_le : (j : ℝ) ≤ (1 / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) := le_trans (Nat.cast_le.mpr hjm) hmhi_real_le
        have h1 : lam ^ 2 / (12 * ((1 / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ))) ≤ lam ^ 2 / (12 * (j : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) (by nlinarith)
        have h2 : lam ^ 2 / (12 * ((1 / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ))) =
            (α_lam ^ 2 / (12 / Real.log (4 / 3 : ℝ))) * Real.log (Real.log (X : ℝ)) := by
          dsimp only [lam, W]; rw [mul_pow, Real.sq_sqrt (by positivity)]
          field_simp [ne_of_gt hlogX_pos, ne_of_gt hlog43_pos]
        have h3 := mul_le_mul_of_nonneg_right hC0_sq (by linarith only [hloglog_ge] : 0 ≤ Real.log (Real.log (X : ℝ)))
        have hA23 : ((A + 2 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) ≤ ((A + 3 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith only [hloglog_ge]); push_cast; linarith
        dsimp only [α_lam] at h2; linarith only [h1, h2, h3, hA23]
      have hexp2 : Real.exp (-(lam / 6)) ≤ (Real.log (X : ℝ)) ^ (-((A + 2 : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos hlogX_pos]; apply Real.exp_le_exp.mpr
        have h1 := le_trans (hbd2 (Real.log (X : ℝ)) hL2)
          (mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (le_of_lt hW_pos))
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ ((A + 3 : ℕ) : ℝ) by positivity)
        have hrew : ((A + 3 : ℕ) : ℝ) * (α_lam / (6 * ((A + 3 : ℕ) : ℝ)) * W) = lam / 6 := by
          dsimp only [lam]; field_simp [show ((A + 3 : ℕ) : ℝ) ≠ 0 by positivity]
        have hA23 : ((A + 2 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) ≤ ((A + 3 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith only [hloglog_ge]); push_cast; linarith
        linarith only [h2, hrew, hA23]
      linarith only [hch, hexp1, hexp2]
    have hbad_lin := hlin hX2 hmhi_le
    set δ_lin : ℝ := (1 - c_hi * Real.log (4 / 3 : ℝ)) / 4
    have hX_lin_le1 : (X : ℝ) ^ (-δ_lin) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ X by omega))
        (by dsimp only [δ_lin, c_hi]; rw [div_mul_cancel₀ _ (ne_of_gt hlog43_pos)]; linarith)
    have hslow_tv_bd : probOddIcc X (fun N => lam < |((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)|) ≤
        (K_tvA + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have htv := htvA hX2 hmhi_le (fun S => lam < |(S : ℝ) - 2 * (m_hi : ℝ)|)
      have hch := hch_bd m_hi hmhi_ge1 le_rfl
      have hrpow_le : (Real.log (X : ℝ)) ^ (-((A + 2 : ℕ) : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_100]) (by push_cast; linarith)
      linarith only [(abs_le.mp htv).2, hch, hrpow_le]
    have hfast_tv_bd : probOddIcc X (fun N => ∃ j ∈ Finset.Icc 1 m_lo, lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) ≤
        (c_hi + 1) * (K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      classical
      have hunion :
          probOddIcc X (fun N => ∃ j ∈ Finset.Icc 1 m_lo, lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) ≤
            ∑ j ∈ Finset.Icc 1 m_lo, probOddIcc X (fun N => lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) :=
        probOddIcc_exists_le_sum (Finset.Icc 1 m_lo) (fun j N => lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)
      have hper : ∀ j ∈ Finset.Icc 1 m_lo,
          probOddIcc X (fun N => lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) ≤
            (K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by
        intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj1, hjle⟩
        have htv := htvA1 hX2 (le_trans (le_trans hjle hmlo_le_mhi) hmhi_le) (fun S => lam < |(S : ℝ) - 2 * (j : ℝ)|)
        have hch := hch_bd j hj1 (le_trans hjle hmlo_le_mhi)
        have hrpow_le : (Real.log (X : ℝ)) ^ (-((A + 2 : ℕ) : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_100]) (by push_cast; linarith)
        linarith only [(abs_le.mp htv).2, hch, hrpow_le]
      have hsum_le : ∑ j ∈ Finset.Icc 1 m_lo, probOddIcc X (fun N => lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) ≤
          ((Finset.Icc 1 m_lo).card : ℝ) * ((K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
        calc ∑ j ∈ Finset.Icc 1 m_lo, probOddIcc X (fun N => lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)
            ≤ ∑ _j ∈ Finset.Icc 1 m_lo, (K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hper
          _ = ((Finset.Icc 1 m_lo).card : ℝ) * ((K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hcard_le : ((Finset.Icc 1 m_lo).card : ℝ) ≤ (c_hi + 1) * Real.log (X : ℝ) := by
        have h1 : (Finset.Icc 1 m_lo).card ≤ m_hi := by rw [Nat.card_Icc]; omega
        have h2 : (m_hi : ℝ) ≤ c_hi * Real.log (X : ℝ) := le_trans (Nat.cast_le.mpr hmhi_le) (Nat.floor_le (by positivity))
        have h3 : ((Finset.Icc 1 m_lo).card : ℝ) ≤ (m_hi : ℝ) := Nat.cast_le.mpr h1
        linarith only [h2, h3, hlogX_pos]
      have hrpow_mul : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) = (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        calc Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))
            = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
          _ = (Real.log (X : ℝ)) ^ ((1 : ℝ) + -((A + 1 : ℕ) : ℝ)) := (Real.rpow_add hlogX_pos _ _).symm
          _ = (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by congr 1; push_cast; ring
      have hmul := mul_le_mul_of_nonneg_right hcard_le (by positivity : 0 ≤ (K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)))
      have hrew : (c_hi + 1) * Real.log (X : ℝ) * ((K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) =
          (c_hi + 1) * (K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        calc (c_hi + 1) * Real.log (X : ℝ) * ((K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ)))
            = (c_hi + 1) * (K_tvA1 + 4) * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-((A + 1 : ℕ) : ℝ))) := by ring
          _ = (c_hi + 1) * (K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by rw [hrpow_mul]
      linarith only [hunion, hsum_le, hmul, hrew]
    have htotal :
        probOddIcc X (fun N =>
          (∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
          (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) ≤
          probOddIcc X (fun N : ℕ => (N : ℝ) < N_cut) +
          probOddIcc X (fun N => ∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) <
            Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) +
          probOddIcc X (fun N => lam < |((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)|) +
          probOddIcc X (fun N => ∃ j ∈ Finset.Icc 1 m_lo, lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) := by
      have h12 : probOddIcc X (fun N =>
            (∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
                C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
              (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
            (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
              Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) ≤
          probOddIcc X (fun N : ℕ => (N : ℝ) < N_cut ∨
            ∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) < Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) +
          probOddIcc X (fun N : ℕ => lam < |((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)| ∨
            ∃ j ∈ Finset.Icc 1 m_lo, lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) := by
        apply probOddIcc_le_add; intro N hmem hbad
        by_cases h1 : (N : ℝ) < N_cut
        · exact Or.inl (Or.inl h1)
        · have hNcut : N_cut ≤ (N : ℝ) := not_lt.mp h1
          by_cases h2 : ∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) <
              Real.log (syracuseIter j N : ℝ) -
                (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
          · exact Or.inl (Or.inr h2)
          · have hgood := syracuse_diffusive_good_N hε1 hlogX_100 hmem hNcut hAlog_le_qtr hCs_log_qtr hs
            have hpw := syracuse_diffusive_pointwise hε0 hε1 hCs hC0_pos hW_pos hlogX_pos hloglog_ge
              hmem hgood hs rfl rfl hW_small2 hll_le_W hlam_eq
            rcases hbad with hfast | hslow
            · exact Or.inr (Or.inr (hpw.2 hfast))
            · have hap : Real.log (syracuseIter m_hi N : ℝ) -
                  (Real.log (N : ℝ) + (m_hi : ℝ) * Real.log 3 - ((syracuseVals m_hi N).sum : ℝ) * Real.log 2) ≤ 1 := by
                have := not_exists.mp h2 m_hi; push Not at this; linarith only [this le_rfl, hX_lin_le1]
              exact Or.inr (Or.inl (hpw.1 hap hslow))
      have ha : probOddIcc X (fun N : ℕ => (N : ℝ) < N_cut ∨
            ∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) < Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ≤
          probOddIcc X (fun N : ℕ => (N : ℝ) < N_cut) +
          probOddIcc X (fun N => ∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) <
            Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) :=
        probOddIcc_le_add (fun _ _ h => h)
      have hb : probOddIcc X (fun N : ℕ => lam < |((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)| ∨
            ∃ j ∈ Finset.Icc 1 m_lo, lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) ≤
          probOddIcc X (fun N => lam < |((syracuseVals m_hi N).sum : ℝ) - 2 * (m_hi : ℝ)|) +
          probOddIcc X (fun N => ∃ j ∈ Finset.Icc 1 m_lo, lam < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) :=
        probOddIcc_le_add (fun _ _ h => h)
      linarith only [h12, ha, hb]
    have hK_ge : K_big ≤ K := le_max_right _ _
    have hfin := mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    dsimp only [K_big] at hfin
    linarith only [htotal, hsmall_bd, hbad_lin, hslow_tv_bd, hfast_tv_bd, hfin,
      show (4 + K_lin + K_tvA + 4 + (c_hi + 1) * (K_tvA1 + 4)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) =
        4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + K_lin * (Real.log (X : ℝ)) ^ (-(A : ℝ)) +
        (K_tvA + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) + (c_hi + 1) * (K_tvA1 + 4) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by ring]
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ L_min ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (L_min ^ (A : ℝ)) K_big)
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith [probOddIcc_le_one X (fun N =>
      (∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
          C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
        (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
      (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
          C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
        Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ)))]

/-- **Corollary 7.2 (Syracuse Superpolynomial Diffusive Concentration on `oddIcc X`)**:
For every `0 < ε < 1` and `A ≥ 1`, outside density `K * (log X)^(-A)`, the Syracuse stopping time
to `N^ε` lies in `[syrMu (1 - ε) log N - C_0 √(log N log log N), syrMu (1 - ε) log N + C_0 √(log N log log N)]`. -/
theorem lagarias_weiss_syracuse_diffusive_concentration_odd_Icc {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X →
        probOddIcc X (fun N =>
          (∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε) ∨
          (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨C_0, K, hC0, hK, hbd⟩ := lagarias_weiss_syracuse_diffusive_concentration_odd_Icc_shift hε0 hε1 le_rfl A hA
  refine ⟨C_0, K, hC0, hK, fun {X} hX4 => ?_⟩
  have h0 := hbd hX4 (s := 0) (by simp)
  simpa [Real.exp_zero, one_mul] using h0

/-- Factored pointwise transfer of diffusive concentration from Syracuse to any map `F`
coupled by `b_log = log 3` (`compIter`) or `b_log = log 6` (`collatzIter`). -/
private theorem diffusive_concentration_from_syracuse_pointwise
    (F : ℕ → ℕ → ℕ) {μ b_log c_off ε s C_syr C_0 W_N : ℝ}
    {N m_min m_hi L_val : ℕ}
    (hodd : N % 2 = 1) (hN1 : 1 ≤ N)
    (hb_pos : 0 < b_log) (hCsyr_pos : 0 < C_syr) (hWN_nn : 0 ≤ W_N)
    (hident : syrMu * b_log = μ * Real.log 2 - 1)
    (hC0_mul : 2 * C_syr * b_log + 2 * Real.log 2 ≤ C_0 * Real.log 2)
    (hL_err : (c_off + (L_val : ℝ)) * Real.log 2 + |s| + 1 ≤ Real.log 2 * W_N)
    (hmmin_le : (m_min : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * W_N)
    (hmhi_ge : syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N ≤ (m_hi : ℝ))
    (hno_fast : ∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * W_N →
      Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))
    (hreach_syr : ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N ∧
      (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε)
    (hval_ok : ∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L_val)
    (happrox_ok : ∀ j < m_hi, Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1)
    (hbridge_fast : ∀ {B T : ℝ},
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L_val) →
      (∃ t : ℕ, (t : ℝ) ≤ T ∧ (F t N : ℝ) ≤ B) →
      ∃ j ≤ m_hi, ((j : ℝ) * b_log ≤ (T + c_off + (L_val : ℝ)) * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) ∧
        (syracuseIter j N : ℝ) ≤ B)
    (hbridge_slow : ∀ {m_lo : ℕ} {B T : ℝ}, 0 < B →
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_lo, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_lo → syracuseVal (syracuseIter j N) ≤ L_val) →
      (∀ j < m_lo, Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1) →
      ((m_lo : ℝ) * b_log + (c_off + (L_val : ℝ)) * Real.log 2 + 1 ≤
        T * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) →
      ∃ t : ℕ, (t : ℝ) ≤ T ∧ (F t N : ℝ) ≤ B) :
    ¬ ((∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) - C_0 * W_N ∧
          (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
        (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) + C_0 * W_N →
          Real.exp s * (N : ℝ) ^ ε < (F k N : ℝ))) := by
  have _ := hodd
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  set B : ℝ := Real.exp s * (N : ℝ) ^ ε
  have hB_pos : 0 < B := by positivity
  have hlogB : Real.log B = s + ε * Real.log (N : ℝ) := by
    dsimp only [B]; rw [Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity), Real.log_exp, Real.log_rpow hNpos]
  have hno_early : ∀ j ≤ m_min, B < (syracuseIter j N : ℝ) := fun j hj =>
    hno_fast j (le_trans (Nat.cast_le.mpr hj) hmmin_le)
  have hreach_mhi : ∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B := by
    rcases hreach_syr with ⟨j, hjle, hjB⟩
    exact ⟨j, by exact_mod_cast (le_trans hjle hmhi_ge), hjB⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rintro (hfast | hslow)
  · obtain ⟨j, _, hj_bd, hjB⟩ := hbridge_fast hno_early hreach_mhi hval_ok hfast
    rw [hlogB] at hj_bd
    have hj_fast : (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * W_N := by
      rw [← mul_le_mul_iff_left₀ hb_pos]
      have hrew : (syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * W_N) * b_log =
          (μ * Real.log 2 - 1) * (1 - ε) * Real.log (N : ℝ) - C_syr * b_log * W_N := by
        calc (syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * W_N) * b_log
            = (syrMu * b_log) * (1 - ε) * Real.log (N : ℝ) - C_syr * b_log * W_N := by ring
          _ = (μ * Real.log 2 - 1) * (1 - ε) * Real.log (N : ℝ) - C_syr * b_log * W_N := by rw [hident]
      have hC0_W := mul_le_mul_of_nonneg_right hC0_mul hWN_nn
      have hrew2 : (μ * (1 - ε) * Real.log (N : ℝ) - C_0 * W_N + c_off + (L_val : ℝ)) * Real.log 2 -
          (Real.log (N : ℝ) - (s + ε * Real.log (N : ℝ))) =
          (μ * Real.log 2 - 1) * (1 - ε) * Real.log (N : ℝ) - (C_0 * Real.log 2) * W_N +
            ((c_off + (L_val : ℝ)) * Real.log 2 + s) := by ring
      have hs_le : s ≤ |s| := le_abs_self s
      have hCsyr_nn : 0 ≤ C_syr * b_log * W_N := by positivity
      have h1 : (2 * C_syr * b_log + 2 * Real.log 2) * W_N = 2 * (C_syr * b_log * W_N) + 2 * (Real.log 2 * W_N) := by ring
      have h2 : (C_0 * Real.log 2) * W_N ≥ 2 * (C_syr * b_log * W_N) + 2 * (Real.log 2 * W_N) := by linarith only [hC0_W, h1]
      have hlog2W_nn : 0 ≤ Real.log 2 * W_N := mul_nonneg (le_of_lt hlog2_pos) hWN_nn
      linarith only [hj_bd, hrew, hrew2, h2, hL_err, hs_le, hlog2W_nn, hCsyr_nn]
    linarith only [hno_fast j hj_fast, hjB]
  · set m_lo : ℕ := ⌊syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N⌋₊
    have hnn : 0 ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N := by
      rcases hreach_syr with ⟨j, hjle, _⟩; linarith only [hjle, Nat.cast_nonneg (α := ℝ) j]
    have hmlo_le_mhi : m_lo ≤ m_hi := by
      have : (m_lo : ℝ) ≤ (m_hi : ℝ) := le_trans (Nat.floor_le hnn) hmhi_ge
      exact_mod_cast this
    have hreach_mlo : ∃ j ≤ m_lo, (syracuseIter j N : ℝ) ≤ B := by
      rcases hreach_syr with ⟨j, hjle, hjB⟩; exact ⟨j, Nat.le_floor hjle, hjB⟩
    have hT : (m_lo : ℝ) * b_log + (c_off + (L_val : ℝ)) * Real.log 2 + 1 ≤
        (μ * (1 - ε) * Real.log (N : ℝ) + C_0 * W_N) * Real.log 2 - (Real.log (N : ℝ) - Real.log B) := by
      rw [hlogB]
      have hfl : (m_lo : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N := Nat.floor_le hnn
      have hm_b := mul_le_mul_of_nonneg_right hfl (le_of_lt hb_pos)
      have hrew : (syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N) * b_log =
          (μ * Real.log 2 - 1) * (1 - ε) * Real.log (N : ℝ) + C_syr * b_log * W_N := by
        calc (syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N) * b_log
            = (syrMu * b_log) * (1 - ε) * Real.log (N : ℝ) + C_syr * b_log * W_N := by ring
          _ = (μ * Real.log 2 - 1) * (1 - ε) * Real.log (N : ℝ) + C_syr * b_log * W_N := by rw [hident]
      have hrew2 : (μ * (1 - ε) * Real.log (N : ℝ) + C_0 * W_N) * Real.log 2 -
          (Real.log (N : ℝ) - (s + ε * Real.log (N : ℝ))) =
          (μ * Real.log 2 - 1) * (1 - ε) * Real.log (N : ℝ) + (C_0 * Real.log 2) * W_N + s := by ring
      have hC0_W := mul_le_mul_of_nonneg_right hC0_mul hWN_nn
      have h1 : (2 * C_syr * b_log + 2 * Real.log 2) * W_N = 2 * (C_syr * b_log * W_N) + 2 * (Real.log 2 * W_N) := by ring
      have hs_ge : -|s| ≤ s := neg_abs_le s
      have hCsyr_nn : 0 ≤ C_syr * b_log * W_N := by positivity
      have hlog2W_nn : 0 ≤ Real.log 2 * W_N := mul_nonneg (le_of_lt hlog2_pos) hWN_nn
      linarith only [hm_b, hrew, hrew2, hC0_W, h1, hL_err, hs_ge, hCsyr_nn, hlog2W_nn]
    obtain ⟨t, htT, htB⟩ := hbridge_slow hB_pos hno_early hreach_mlo
      (fun j hj1 hj2 => hval_ok j hj1 (lt_of_lt_of_le hj2 hmlo_le_mhi))
      (fun j hj => happrox_ok j (lt_of_lt_of_le hj hmlo_le_mhi)) hT
    linarith only [hslow t htT, htB]

/-- Unified shifted `oddIcc` diffusive concentration transfer from Syracuse to `compIter` / `collatzIter`. -/
private theorem diffusive_concentration_from_syracuse_odd_Icc_shift
    (F : ℕ → ℕ → ℕ) {μ b_log c_off ε C_s : ℝ}
    (hb_pos : 0 < b_log) (hc_off_nn : 0 ≤ c_off) (hident : syrMu * b_log = μ * Real.log 2 - 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) (A : ℕ) (hA : 1 ≤ A)
    (hbridge_fast : ∀ {N m_min m_hi L : ℕ}, N % 2 = 1 → ∀ {B T : ℝ},
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L) →
      (∃ t : ℕ, (t : ℝ) ≤ T ∧ (F t N : ℝ) ≤ B) →
      ∃ j ≤ m_hi, ((j : ℝ) * b_log ≤ (T + c_off + (L : ℝ)) * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) ∧
        (syracuseIter j N : ℝ) ≤ B)
    (hbridge_slow : ∀ {N m_min m_lo L : ℕ}, N % 2 = 1 → ∀ {B T : ℝ}, 0 < B →
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_lo, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_lo → syracuseVal (syracuseIter j N) ≤ L) →
      (∀ j < m_lo, Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1) →
      ((m_lo : ℝ) * b_log + (c_off + (L : ℝ)) * Real.log 2 + 1 ≤
        T * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) →
      ∃ t : ℕ, (t : ℝ) ≤ T ∧ (F t N : ℝ) ≤ B) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) →
        probOddIcc X (fun N =>
          (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) -
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) +
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            Real.exp s * (N : ℝ) ^ ε < (F k N : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨C_syr, K_syr, hCsyr_pos, hKsyr_pos, hsyr⟩ :=
    lagarias_weiss_syracuse_diffusive_concentration_odd_Icc_shift hε0 hε1 hCs A hA
  set ρ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 - ε) / (4 * Real.log (4 / 3 : ℝ)))
  have htvBeta_pos : 0 < tvBeta := by
    unfold tvBeta; have : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  have hρ0 : 0 < ρ := lt_min (mul_pos (by norm_num) htvBeta_pos)
    (div_pos (by linarith) (mul_pos (by norm_num) log_four_thirds_pos_clt))
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  have hc_hi_pos : 0 < c_hi := div_pos (by linarith) log_four_thirds_pos_clt
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := div_lt_div_of_pos_right (by linarith) log_four_thirds_pos_clt
  obtain ⟨K_val, hK_val_pos, hval_bd⟩ := probOddIcc_syrVal_window_tail A hA hρ0 hρle hc_hi_pos hc_hi_lt
  obtain ⟨K_lin, hK_lin_pos, hlin⟩ := probOddIcc_log_orbit_approx A hA hc_hi_pos hc_hi_lt
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  set C_0 : ℝ := max 20 (2 * (b_log / Real.log 2) * C_syr + 10)
  have hC0_pos : 0 < C_0 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hC0_ge : 2 * (b_log / Real.log 2) * C_syr + 10 ≤ C_0 := le_max_right _ _
  set C_err : ℝ := (c_off + ((4 * A + 16 : ℕ) : ℝ) + 12) * Real.log 2 + C_s + 4
  obtain ⟨L_1, hL1_400, hbd1⟩ := sqrt_mul_log_le_mul_clt
    (c := min (ε / (4 * C_syr * Real.log (4 / 3 : ℝ))) ((1 - ε) / (4 * C_syr * Real.log (4 / 3 : ℝ)))) (by positivity)
  obtain ⟨L_2, hL2_400, hbd2⟩ := log_le_mul_sqrt_mul_log_clt (c := Real.log 2 / (2 * C_err)) (by positivity)
  obtain ⟨L_3, hL3_400, hbd3⟩ := log_le_mul_sqrt_mul_log_clt (c := 1) one_pos
  obtain ⟨L_4, hL4_400, hbd4⟩ := sqrt_mul_log_le_mul_clt (c := 1 / (4 * (A : ℝ))) (by positivity)
  set L_min : ℝ := max (max (max L_1 L_2) (max L_3 L_4)) (max (4 / ρ) (max (8 / ε) 100))
  have hL_min_pos : 0 < L_min := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  set K_big : ℝ := 4 + K_syr + K_val + K_lin
  set K : ℝ := max (L_min ^ (A : ℝ)) K_big
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_min_pos _) (le_max_left _ _)
  refine ⟨C_0, K, hC0_pos, hK_pos, fun {X} hX4 {s} hs => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_100 : 100 ≤ Real.log (X : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
    have hL1 : L_1 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge))
    have hL2 : L_2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge))
    have hL3 : L_3 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hL4 : L_4 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hloglog_ge2 : (2 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have h10 : Real.exp 2 ≤ Real.log (X : ℝ) := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1, h2, hlogX_100]
      have := Real.log_le_log (Real.exp_pos 2) h10; rwa [Real.log_exp] at this
    set W : ℝ := Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
    have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
    set N_cut : ℝ := (X : ℝ) / (Real.log (X : ℝ)) ^ A
    set m_min : ℕ := ⌊ρ * Real.log (X : ℝ)⌋₊ + 1
    set m_hi : ℕ := ⌊c_hi * Real.log (X : ℝ)⌋₊
    set L_val : ℕ := ⌊((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10
    set δ_lin : ℝ := (1 - c_hi * Real.log (4 / 3 : ℝ)) / 4
    have hX_lin_le1 : (X : ℝ) ^ (-δ_lin) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ X by omega))
        (by dsimp only [δ_lin, c_hi]; rw [div_mul_cancel₀ _ (ne_of_gt hlog43_pos)]; linarith)
    have hAlog_le_quarter : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (1 / 4) * Real.log (X : ℝ) := by
      have h1 := hbd3 (Real.log (X : ℝ)) hL3
      have h2 := hbd4 (Real.log (X : ℝ)) hL4
      have h3 := mul_le_mul_of_nonneg_left (le_trans h1 (by linarith only [h2] : 1 * W ≤ 1 / (4 * (A : ℝ)) * Real.log (X : ℝ)))
        (Nat.cast_nonneg (α := ℝ) A)
      have hA_ne : (A : ℝ) ≠ 0 := by exact_mod_cast (show A ≠ 0 by omega)
      have hrew : (A : ℝ) * (1 / (4 * (A : ℝ)) * Real.log (X : ℝ)) = (1 / 4) * Real.log (X : ℝ) := by field_simp [hA_ne]
      linarith only [h3, hrew]
    have hsmall_bd : probOddIcc X (fun N => (N : ℝ) < N_cut) ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      probOddIcc_lt_cut_le hX4 (by linarith only [hAlog_le_quarter, hlogX_pos])
    have hmlo_ge : ρ * Real.log (X : ℝ) ≤ (m_min : ℝ) := by
      dsimp only [m_min]; rw [Nat.cast_add, Nat.cast_one]; linarith only [Nat.lt_floor_add_one (ρ * Real.log (X : ℝ))]
    have hval := hval_bd hX2 hmlo_ge le_rfl
    have hlin_bd := hlin hX2 (le_rfl : m_hi ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊)
    have hsyr_bd := hsyr hX4 hs
    have hC0_mul : 2 * C_syr * b_log + 2 * Real.log 2 ≤ C_0 * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_right hC0_ge (le_of_lt hlog2_pos)
      have hrew : (2 * (b_log / Real.log 2) * C_syr + 10) * Real.log 2 = 2 * C_syr * b_log + 10 * Real.log 2 := by
        field_simp [ne_of_gt hlog2_pos]
      linarith only [h1, hrew, hlog2_pos]
    have hW_bd_eps : C_syr * W ≤ (ε / (4 * Real.log (4 / 3 : ℝ))) * Real.log (X : ℝ) := by
      have hb := le_trans (hbd1 (Real.log (X : ℝ)) hL1) (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos))
      have hm := mul_le_mul_of_nonneg_left hb (le_of_lt hCsyr_pos)
      have hrew : C_syr * (ε / (4 * C_syr * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
          ε / (4 * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) := by field_simp [ne_of_gt hCsyr_pos]
      linarith only [hm, hrew]
    have hW_bd_1eps : C_syr * W ≤ ((1 - ε) / (4 * Real.log (4 / 3 : ℝ))) * Real.log (X : ℝ) := by
      have hb := le_trans (hbd1 (Real.log (X : ℝ)) hL1) (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos))
      have hm := mul_le_mul_of_nonneg_left hb (le_of_lt hCsyr_pos)
      have hrew : C_syr * ((1 - ε) / (4 * C_syr * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
          (1 - ε) / (4 * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) := by field_simp [ne_of_gt hCsyr_pos]
      linarith only [hm, hrew]
    have hLval_W : (c_off + (L_val : ℝ)) * Real.log 2 + |s| + 1 ≤ (3 / 4 : ℝ) * Real.log 2 * W := by
      have hL_le : c_off + (L_val : ℝ) ≤ (c_off + ((4 * A + 16 : ℕ) : ℝ) + 12) * Real.log (Real.log (X : ℝ)) := by
        dsimp only [L_val]; rw [Nat.cast_add]
        have hfl := Nat.floor_le (show 0 ≤ ((4 * A + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) by positivity)
        have h10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
        nlinarith only [hfl, h10, hloglog_ge2, hc_off_nn]
      have htot : (c_off + (L_val : ℝ)) * Real.log 2 + |s| + 1 ≤ C_err * Real.log (Real.log (X : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right hL_le (le_of_lt hlog2_pos)
        dsimp only [C_err]; linarith only [hm, hs, hloglog_ge2]
      have h2 := hbd2 (Real.log (X : ℝ)) hL2
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ C_err by dsimp only [C_err]; positivity)
      have hrew : C_err * (Real.log 2 / (2 * C_err) * W) = (1 / 2) * Real.log 2 * W := by
        field_simp [show C_err ≠ 0 by dsimp only [C_err]; positivity]
      have hlog2W_pos : 0 < Real.log 2 * W := mul_pos hlog2_pos hW_pos
      linarith only [htot, h3, hrew, hlog2W_pos]
    have hunion :
        probOddIcc X (fun N =>
          (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) -
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) +
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            Real.exp s * (N : ℝ) ^ ε < (F k N : ℝ))) ≤
          probOddIcc X (fun N => (N : ℝ) < N_cut) +
          probOddIcc X (fun N =>
            (∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
                C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
              (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
            (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
              Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) +
          probOddIcc X (fun N => ∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)) +
          probOddIcc X (fun N => ∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) <
            Real.log (syracuseIter j N : ℝ) -
              (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
      classical
      unfold probOddIcc
      rw [← add_div, ← add_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add]
      apply Nat.cast_le.mpr
      have hsub : (oddIcc X).filter (fun N : ℕ =>
            (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) -
                C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
              (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
            (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) +
                C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
              Real.exp s * (N : ℝ) ^ ε < (F k N : ℝ))) ⊆
          ((((oddIcc X).filter (fun N : ℕ => (N : ℝ) < N_cut)) ∪
            ((oddIcc X).filter (fun N : ℕ =>
              (∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
                  C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
                (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
              (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                  C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
                Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))))) ∪
            ((oddIcc X).filter (fun N : ℕ => ∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)))) ∪
            ((oddIcc X).filter (fun N : ℕ => ∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) <
              Real.log (syracuseIter j N : ℝ) -
                (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))) := by
        intro N hN
        rcases Finset.mem_filter.mp hN with ⟨hmem, hbad⟩
        by_cases h1 : (N : ℝ) < N_cut
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem, h1⟩)))
        · by_cases h2 : (∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) -
                C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
              (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
            (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
              Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, h2⟩)))
          · by_cases h3 : ∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, h3⟩))
            · by_cases h4 : ∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) <
                Real.log (syracuseIter j N : ℝ) -
                  (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem, h4⟩)
              · exfalso
                have hoddN : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hmem).2
                rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1 with ⟨hN1, hNX⟩
                have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
                have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hNpos (Nat.cast_le.mpr hNX)
                have hlogN_34 : (3 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N : ℝ) := by
                  have hlg := Real.log_le_log (show 0 < N_cut by positivity) (not_lt.mp h1)
                  dsimp only [N_cut] at hlg
                  rw [Real.log_div (by positivity) (ne_of_gt (pow_pos hlogX_pos A)), Real.log_pow] at hlg
                  linarith only [hlg, hAlog_le_quarter]
                set W_N : ℝ := Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))
                have hWN_ge : (3 / 4 : ℝ) * W ≤ W_N := by
                  have hllN : (3 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log (N : ℝ)) := by
                    have hlg := Real.log_le_log (by positivity) hlogN_34
                    rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at hlg
                    have hlog34 : -(1 / 2 : ℝ) ≤ Real.log (3 / 4 : ℝ) := by
                      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
                      rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]; linarith only [this]
                    linarith only [hlg, hlog34, hloglog_ge2]
                  have hprod : ((3 / 4 : ℝ) * W) ^ 2 ≤ Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)) := by
                    rw [mul_pow, show W ^ 2 = Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) from Real.sq_sqrt (by positivity)]
                    have hm := mul_le_mul hlogN_34 hllN (by positivity) (by linarith only [hlogN_34, hlogX_pos])
                    nlinarith only [hm]
                  have hrt := Real.sqrt_le_sqrt hprod; rwa [Real.sqrt_sq (by positivity)] at hrt
                have hWN_le : W_N ≤ W := Real.sqrt_le_sqrt (mul_le_mul hlogN_le
                  (Real.log_le_log (by linarith only [hlogN_34, hlogX_100]) hlogN_le)
                  (Real.log_nonneg (by linarith only [hlogN_34, hlogX_100])) (le_of_lt hlogX_pos))
                have hmmin_le : (m_min : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * W_N := by
                  have hmf : (m_min : ℝ) ≤ ρ * Real.log (X : ℝ) + 1 := by
                    dsimp only [m_min]; rw [Nat.cast_add, Nat.cast_one]
                    linarith only [Nat.floor_le (show 0 ≤ ρ * Real.log (X : ℝ) by positivity)]
                  have hρ_le : ρ * Real.log (X : ℝ) ≤ (1 / 4 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) := by
                    have := mul_le_mul_of_nonneg_right (min_le_right ((2 / 5 : ℝ) * tvBeta) ((1 - ε) / (4 * Real.log (4 / 3 : ℝ)))) (le_of_lt hlogX_pos)
                    linarith only [this, show (1 - ε) / (4 * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) =
                      (1 / 4 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) by ring]
                  have h4ρ : 4 / ρ ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge)
                  have h1_le : (1 : ℝ) ≤ (1 / 4 : ℝ) * (ρ * Real.log (X : ℝ)) := by
                    have := (div_le_iff₀ hρ0).mp h4ρ; linarith only [this]
                  have h34_mul : (3 / 4 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) ≤
                      syrMu * (1 - ε) * Real.log (N : ℝ) := by
                    have hm := mul_le_mul_of_nonneg_left hlogN_34 (show 0 ≤ syrMu * (1 - ε) by have := syrMu_pos; positivity)
                    linarith only [hm, show syrMu * (1 - ε) * ((3 / 4 : ℝ) * Real.log (X : ℝ)) =
                      (3 / 4 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) by unfold syrMu; ring]
                  have hWN_mul := mul_le_mul_of_nonneg_left hWN_le (le_of_lt hCsyr_pos)
                  have hW_rew : (1 - ε) / (4 * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) =
                      (1 / 4 : ℝ) * ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) := by ring
                  linarith only [hmf, hρ_le, h1_le, h34_mul, hWN_mul, hW_bd_1eps, hW_rew]
                have hmhi_ge : syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N ≤ (m_hi : ℝ) := by
                  have hfl := Nat.lt_floor_add_one (c_hi * Real.log (X : ℝ))
                  have h8ε : 8 / ε ≤ Real.log (X : ℝ) :=
                    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
                  have h1_le : (1 : ℝ) ≤ (ε / (4 * Real.log (4 / 3 : ℝ))) * Real.log (X : ℝ) := by
                    have h1 := (div_le_iff₀ hε0).mp h8ε
                    have h43 := log_four_thirds_lt_one_clt
                    have h2 : 8 * Real.log (4 / 3 : ℝ) ≤ ε * Real.log (X : ℝ) := by nlinarith only [h1, h43]
                    rw [show ε / (4 * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) = (ε * Real.log (X : ℝ)) / (4 * Real.log (4 / 3 : ℝ)) by ring,
                      le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hlog43_pos)]
                    linarith only [h2, hlog43_pos]
                  have hdiff : c_hi * Real.log (X : ℝ) - (syrMu * (1 - ε) * Real.log (X : ℝ) +
                      (ε / (4 * Real.log (4 / 3 : ℝ))) * Real.log (X : ℝ)) =
                      (ε / (4 * Real.log (4 / 3 : ℝ))) * Real.log (X : ℝ) := by
                    dsimp only [c_hi, syrMu]; field_simp [ne_of_gt hlog43_pos]; ring
                  have hWN_mul := mul_le_mul_of_nonneg_left hWN_le (le_of_lt hCsyr_pos)
                  have hlog_mul := mul_le_mul_of_nonneg_left hlogN_le (show 0 ≤ syrMu * (1 - ε) by have := syrMu_pos; positivity)
                  dsimp only [m_hi]; linarith only [hfl, h1_le, hdiff, hWN_mul, hW_bd_eps, hlog_mul]
                have hno_fast : ∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * W_N →
                    Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ) := fun j hj => by
                  by_contra hle; exact h2 (Or.inl ⟨j, hj, not_lt.mp hle⟩)
                have hreach_syr : ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * W_N ∧
                    (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε := by
                  by_contra hnone; push Not at hnone; exact h2 (Or.inr hnone)
                have hval_ok : ∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L_val := fun j hj1 hj2 => by
                  by_contra hgt; exact h3 ⟨j, Finset.mem_Icc.mpr ⟨hj1, le_of_lt hj2⟩, not_le.mp hgt⟩
                have happrox_ok : ∀ j < m_hi, Real.log (syracuseIter j N : ℝ) -
                    (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1 := fun j hj => by
                  have hn := not_exists.mp h4 j; push Not at hn
                  linarith only [hn (le_of_lt hj), hX_lin_le1]
                exact diffusive_concentration_from_syracuse_pointwise F hoddN hN1 hb_pos hCsyr_pos
                  (Real.sqrt_nonneg _) hident hC0_mul
                  (by have := mul_le_mul_of_nonneg_left hWN_ge (le_of_lt hlog2_pos); linarith only [hLval_W, this])
                  hmmin_le hmhi_ge hno_fast hreach_syr hval_ok happrox_ok
                  (fun hne hre hva hfc => hbridge_fast hoddN hne hre hva hfc)
                  (fun hBp hne hre hva hap hT => hbridge_slow hoddN hBp hne hre hva hap hT) hbad
      convert le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
    have hK_ge : K_big ≤ K := le_max_right _ _
    have hfin := mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    dsimp only [K_big] at hfin
    linarith only [hunion, hsmall_bd, hsyr_bd, hval, hlin_bd, hfin]
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ L_min ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (L_min ^ (A : ℝ)) K_big)
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith only [h1, h2, probOddIcc_le_one X (fun N =>
      (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) -
          C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
        (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
      (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) +
          C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
        Real.exp s * (N : ℝ) ^ ε < (F k N : ℝ)))]

/-- Shifted compressed-Collatz diffusive concentration on `oddIcc X`. -/
private theorem lagarias_weiss_compressed_diffusive_concentration_odd_Icc_shift {ε C_s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) →
        probOddIcc X (fun N =>
          (∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (N : ℝ) -
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (compIter k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (N : ℝ) +
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            Real.exp s * (N : ℝ) ^ ε < (compIter k N : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hident : syrMu * Real.log 3 = compMu * Real.log 2 - 1 := by
    have := syrMu_comp_ident; rw [div_eq_iff (ne_of_gt hlog3)] at this; linarith
  exact diffusive_concentration_from_syracuse_odd_Icc_shift compIter (c_off := 0) hlog3 le_rfl hident hε0 hε1 hCs A hA
    (fun {_ _ _ _} hodd {_ _} hne hre hva hfc => by
      simpa [add_zero] using syr_hit_le_of_comp_hit hodd hne hre hva hfc)
    (fun {_ _ _ _} hodd {_ _} hBp hne hre hva hap hT => by
      exact comp_hit_of_syr_hit hodd hBp hne hre hva hap (by simpa [zero_add] using hT))

/-- Shifted standard-Collatz diffusive concentration on `oddIcc X`. -/
private theorem lagarias_weiss_standard_diffusive_concentration_odd_Icc_shift {ε C_s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) →
        probOddIcc X (fun N =>
          (∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (N : ℝ) -
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (collatzIter k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (N : ℝ) +
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            Real.exp s * (N : ℝ) ^ ε < (collatzIter k N : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hident : syrMu * Real.log 6 = collatzMu * Real.log 2 - 1 := by
    have := syrMu_collatz_ident; rw [div_eq_iff (ne_of_gt hlog6)] at this; linarith
  exact diffusive_concentration_from_syracuse_odd_Icc_shift collatzIter (c_off := 1) hlog6 zero_le_one hident hε0 hε1 hCs A hA
    (fun {_ _ _ _} hodd {_ _} hne hre hva hfc => syr_hit_le_of_collatz_hit hodd hne hre hva hfc)
    (fun {_ _ _ _} hodd {_ _} hBp hne hre hva hap hT => collatz_hit_of_syr_hit hodd hBp hne hre hva hap hT)

/-- Unified `2^v`-shell lifter turning any shifted `oddIcc` diffusive-concentration theorem
(for an iterate `F` satisfying `F v (2^v * M) = M`, `F (t + v) (2^v * M) = F t M`, and `∀ r ≤ v, M ≤ F r (2^v * M)`)
into diffusive concentration across ALL positive integers `[1, X]`. -/
private theorem diffusive_concentration_lift_all_Icc (F : ℕ → ℕ → ℕ)
    (hF_add : ∀ j k n, F (j + k) n = F j (F k n))
    (hF_pow : ∀ v M, F v (2 ^ v * M) = M)
    (hF_ge : ∀ v M t, t ≤ v → M ≤ F t (2 ^ v * M))
    {μ ε : ℝ} (hμ0 : 0 < μ) (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) (hA : 1 ≤ A)
    (hodd : ∀ C_s : ℝ, 0 ≤ C_s → ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) →
        probOddIcc X (fun N =>
          (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) -
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) +
              C_0 * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            Real.exp s * (N : ℝ) ^ ε < (F k N : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ))) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X →
        probIcc X (fun n =>
          (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) -
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
            (F k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) +
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
            (n : ℝ) ^ ε < (F k n : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set C_s : ℝ := ((2 * A + 6 : ℕ) : ℝ)
  obtain ⟨C_odd, K_odd, hCodd_pos, hKodd_pos, hodd_bd⟩ := hodd C_s (by positivity)
  set C_0 : ℝ := 2 * C_odd
  have hC0_pos : 0 < C_0 := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_v : ℝ := (μ + 1 / Real.log 2 + 2) * C_s + 4
  obtain ⟨L_1, hL1_400, hbd1⟩ := log_le_mul_sqrt_mul_log_clt (c := min (C_odd / (4 * C_v)) 1) (by positivity)
  obtain ⟨L_2, hL2_400, hbd2⟩ := sqrt_mul_log_le_mul_clt (c := min (1 / (4 * C_s)) ((1 - ε) / (4 * C_s))) (by positivity)
  set L_min : ℝ := max (max L_1 L_2) 100
  have hL_min_pos : 0 < L_min := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set K_big : ℝ := (4 + K_odd) * (2 : ℝ) ^ A + 2
  set K : ℝ := max (L_min ^ (A : ℝ)) K_big
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_min_pos _) (le_max_left _ _)
  refine ⟨C_0, K, hC0_pos, hK_pos, fun {X} hX4 => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
    have hL1 : L_1 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge)
    have hL2 : L_2 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge)
    have hloglog_ge2 : (2 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have h10 : Real.exp 2 ≤ Real.log (X : ℝ) := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1, h2, hlogX_100]
      have := Real.log_le_log (Real.exp_pos 2) h10; rwa [Real.log_exp] at this
    set K_2 : ℕ := ⌊((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have hK2_mul : (K_2 : ℝ) * Real.log 2 ≤ ((A + 2 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) := by
      have h1 : (K_2 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 + 1 := by
        dsimp only [K_2]; rw [Nat.cast_add, Nat.cast_one]
        linarith only [Nat.floor_le (show 0 ≤ ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 by positivity)]
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos), one_mul] at h2
      have hlog2_lt : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
      have hA_eq : ((A + 2 : ℕ) : ℝ) = ((A + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      nlinarith only [h2, hlog2_lt, hloglog_ge2, hA_eq]
    have hCs_log_small : C_s * Real.log (Real.log (X : ℝ)) ≤ min (1 / 4) ((1 - ε) / 4) * Real.log (X : ℝ) := by
      have h1 := le_trans (hbd1 (Real.log (X : ℝ)) hL1) (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _))
      have h2 := hbd2 (Real.log (X : ℝ)) hL2
      have h3 : Real.log (Real.log (X : ℝ)) ≤ min (1 / (4 * C_s)) ((1 - ε) / (4 * C_s)) * Real.log (X : ℝ) := by linarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ C_s by positivity)
      have hmin : C_s * min (1 / (4 * C_s)) ((1 - ε) / (4 * C_s)) = min (1 / 4) ((1 - ε) / 4) := by
        rw [mul_min_of_nonneg _ _ (show 0 ≤ C_s by positivity)]
        congr 1 <;> field_simp [show C_s ≠ 0 by positivity]
      rw [← mul_assoc, hmin] at h4
      exact h4
    -- Bound each shell `v < K_2` via `hodd_bd` on `X_v = X / 2^v`!
    have hshells : ∀ v < K_2,
        |probOddIcc (X / 2 ^ v) (fun M =>
            (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log ((2 ^ v * M : ℕ) : ℝ) -
                C_0 * Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ) * Real.log (Real.log ((2 ^ v * M : ℕ) : ℝ))) ∧
              (F k (2 ^ v * M) : ℝ) ≤ ((2 ^ v * M : ℕ) : ℝ) ^ ε) ∨
            (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log ((2 ^ v * M : ℕ) : ℝ) +
                C_0 * Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ) * Real.log (Real.log ((2 ^ v * M : ℕ) : ℝ))) →
              ((2 ^ v * M : ℕ) : ℝ) ^ ε < (F k (2 ^ v * M) : ℝ))) - 0| ≤
          (4 + K_odd) * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      intro v hv
      rw [sub_zero, abs_of_nonneg (probOddIcc_nonneg _ _)]
      set Xv : ℕ := X / 2 ^ v
      have hv_log : (v : ℝ) * Real.log 2 ≤ ((A + 2 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hv)) (le_of_lt hlog2_pos)) hK2_mul
      have h2v_le : (2 : ℝ) ^ v ≤ (X : ℝ) / 8 := by
        have hlog_bd : Real.log ((2 : ℝ) ^ v) ≤ Real.log ((X : ℝ) / 8) := by
          rw [Real.log_pow, Real.log_div (by positivity) (by norm_num)]
          have hlog8 : Real.log 8 < 3 := by
            rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
            have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); push_cast; linarith
          have hA2_le_Cs : ((A + 2 : ℕ) : ℝ) ≤ C_s := by dsimp only [C_s]; push_cast; linarith
          nlinarith [min_le_left (1 / 4 : ℝ) ((1 - ε) / 4)]
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_bd
      have hXv_ge : (X : ℝ) / (2 * (2 : ℝ) ^ v) ≤ (Xv : ℝ) := by
        have hdiv : (X : ℝ) / (2 : ℝ) ^ v - 1 ≤ (Xv : ℝ) := by
          have hnat : X < (Xv + 1) * 2 ^ v := by
            dsimp only [Xv]; linarith [Nat.div_add_mod X (2 ^ v), Nat.mod_lt X (Nat.two_pow_pos v)]
          have hR : (X : ℝ) < ((Xv : ℝ) + 1) * (2 : ℝ) ^ v := by exact_mod_cast hnat
          have := (div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ v by positivity)).mpr hR; linarith
        have hge2 : (2 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
          rw [le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ v by positivity)]; linarith
        have hrew : (X : ℝ) / (2 * (2 : ℝ) ^ v) = ((X : ℝ) / (2 : ℝ) ^ v) / 2 := by ring
        linarith
      have hXv4 : 4 ≤ Xv := by
        have : (4 : ℝ) ≤ (Xv : ℝ) := by
          have h1 : (4 : ℝ) ≤ (X : ℝ) / (2 * (2 : ℝ) ^ v) := by
            rw [le_div_iff₀ (show (0 : ℝ) < 2 * (2 : ℝ) ^ v by positivity)]; linarith
          linarith
        exact_mod_cast this
      have hlogXv_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xv : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hXv_ge
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        have hlog2_lt : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
        have hA2_le_Cs : ((A + 2 : ℕ) : ℝ) ≤ C_s := by dsimp only [C_s]; push_cast; linarith
        nlinarith [min_le_left (1 / 4 : ℝ) ((1 - ε) / 4)]
      have hlogXv_pos : 0 < Real.log (Xv : ℝ) := by linarith
      have hllXv_ge : (1 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log (Xv : ℝ)) := by
        have h1 := Real.log_le_log (by positivity) hlogXv_ge
        rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at h1
        have hloghalf : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
          rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
          have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num); linarith
        linarith
      set s_v : ℝ := ε * (v : ℝ) * Real.log 2
      have hsv_le : |s_v| ≤ C_s * Real.log (Real.log (Xv : ℝ)) := by
        rw [abs_of_nonneg (by dsimp only [s_v]; positivity)]
        have hA2 : 2 * ((A + 2 : ℕ) : ℝ) ≤ C_s := by dsimp only [C_s]; push_cast; linarith
        have hsv_1 : s_v ≤ (v : ℝ) * Real.log 2 := by
          have := mul_le_mul_of_nonneg_right (le_of_lt hε1) (show 0 ≤ (v : ℝ) * Real.log 2 by positivity)
          dsimp only [s_v]; linarith only [this, show ε * ((v : ℝ) * Real.log 2) = ε * (v : ℝ) * Real.log 2 by ring]
        have hsv_2 : s_v ≤ ((A + 2 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) := le_trans hsv_1 hv_log
        have hm1 := mul_le_mul_of_nonneg_left hllXv_ge (show 0 ≤ C_s by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hA2 (by linarith only [hloglog_ge2] : 0 ≤ Real.log (Real.log (X : ℝ)))
        linarith only [hsv_2, hm1, hm2, show C_s * ((1 / 2 : ℝ) * Real.log (Real.log (X : ℝ))) = (1 / 2 : ℝ) * (C_s * Real.log (Real.log (X : ℝ))) by ring]
      -- Discard `M < Xv / (log Xv)^A` inside `oddIcc Xv` (fraction `≤ 4 * (log Xv)^(-A)`).
      set M_cut : ℝ := (Xv : ℝ) / (Real.log (Xv : ℝ)) ^ A
      have hllXv_le : Real.log (Real.log (Xv : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
        Real.log_le_log hlogXv_pos (Real.log_le_log (by exact_mod_cast (show 0 < Xv by omega))
          (by exact_mod_cast Nat.div_le_self X (2 ^ v)))
      have hA_llXv : (A : ℝ) * Real.log (Real.log (Xv : ℝ)) ≤ (1 / 4 : ℝ) * Real.log (X : ℝ) := by
        have hA_le_Cs : (A : ℝ) ≤ C_s := by dsimp only [C_s]; push_cast; linarith
        have h1 := mul_le_mul_of_nonneg_left hllXv_le (Nat.cast_nonneg (α := ℝ) A)
        have h2 := mul_le_mul_of_nonneg_right hA_le_Cs (by linarith only [hloglog_ge2] : 0 ≤ Real.log (Real.log (X : ℝ)))
        have h3 := mul_le_mul_of_nonneg_right (min_le_left (1 / 4 : ℝ) ((1 - ε) / 4)) (le_of_lt hlogX_pos)
        linarith only [h1, h2, hCs_log_small, h3]
      have hsmall_v : probOddIcc Xv (fun M : ℕ => (M : ℝ) < M_cut) ≤ 4 * (Real.log (Xv : ℝ)) ^ (-(A : ℝ)) :=
        probOddIcc_lt_cut_le hXv4 (by linarith only [hA_llXv, hlogXv_ge])
      -- On `M ∈ oddIcc Xv` with `M_cut ≤ M`, `bad(C_0, 2^v * M) → bad_shift(C_odd, s_v, M)`!
      have himp : ∀ M ∈ oddIcc Xv, M_cut ≤ (M : ℝ) →
          ((∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log ((2 ^ v * M : ℕ) : ℝ) -
              C_0 * Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ) * Real.log (Real.log ((2 ^ v * M : ℕ) : ℝ))) ∧
            (F k (2 ^ v * M) : ℝ) ≤ ((2 ^ v * M : ℕ) : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log ((2 ^ v * M : ℕ) : ℝ) +
              C_0 * Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ) * Real.log (Real.log ((2 ^ v * M : ℕ) : ℝ))) →
            ((2 ^ v * M : ℕ) : ℝ) ^ ε < (F k (2 ^ v * M) : ℝ))) →
          ((∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (M : ℝ) -
              C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) ∧
            (F k M : ℝ) ≤ Real.exp s_v * (M : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (M : ℝ) +
              C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) →
            Real.exp s_v * (M : ℝ) ^ ε < (F k M : ℝ))) := by
        intro M hM hMcut hbad
        have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
        have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
        have hlogM_ge : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M : ℝ) := by
          have h1 := Real.log_le_log (show 0 < M_cut by positivity) hMcut
          dsimp only [M_cut] at h1
          rw [Real.log_div (by positivity) (ne_of_gt (pow_pos hlogXv_pos A)), Real.log_pow] at h1
          linarith only [h1, hlogXv_ge, hA_llXv]
        have hlog_n : Real.log ((2 ^ v * M : ℕ) : ℝ) = Real.log (M : ℝ) + (v : ℝ) * Real.log 2 := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by positivity) (ne_of_gt hMpos),
            Real.log_pow, add_comm]
        have hrpow_n : ((2 ^ v * M : ℕ) : ℝ) ^ ε = Real.exp s_v * (M : ℝ) ^ ε := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.mul_rpow (by positivity) (le_of_lt hMpos)]
          congr 1
          rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ v), Real.log_pow]
          dsimp only [s_v]; congr 1; ring
        have hM_gt_B : Real.exp s_v * (M : ℝ) ^ ε < (M : ℝ) := by
          rw [← Real.log_lt_log_iff (by positivity) hMpos, Real.log_mul (ne_of_gt (Real.exp_pos _)) (by positivity),
            Real.log_exp, Real.log_rpow hMpos]
          have hA2_le_Cs : ((A + 2 : ℕ) : ℝ) ≤ C_s := by dsimp only [C_s]; push_cast; linarith
          have h1 := mul_le_mul_of_nonneg_right hA2_le_Cs (by linarith only [hloglog_ge2] : 0 ≤ Real.log (Real.log (X : ℝ)))
          have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / 4 : ℝ) ((1 - ε) / 4)) (le_of_lt hlogX_pos)
          have h3 := mul_le_mul_of_nonneg_left hlogM_ge (show 0 ≤ 1 - ε by linarith)
          have hsv_lt : s_v < (v : ℝ) * Real.log 2 + 1 := by
            have := mul_le_mul_of_nonneg_right (le_of_lt hε1) (show 0 ≤ (v : ℝ) * Real.log 2 by positivity)
            dsimp only [s_v]; linarith only [this, show ε * ((v : ℝ) * Real.log 2) = ε * (v : ℝ) * Real.log 2 by ring]
          have hsv_strict : s_v < ((1 - ε) / 4) * Real.log (X : ℝ) := by
            have h4 : s_v ≤ ε * (((1 - ε) / 4) * Real.log (X : ℝ)) := by
              have h5 : (v : ℝ) * Real.log 2 ≤ ((1 - ε) / 4) * Real.log (X : ℝ) :=
                le_trans hv_log (le_trans h1 (le_trans hCs_log_small h2))
              have := mul_le_mul_of_nonneg_left h5 (le_of_lt hε0)
              dsimp only [s_v]; linarith only [this, show ε * ((v : ℝ) * Real.log 2) = ε * (v : ℝ) * Real.log 2 by ring]
            have h6 : 0 < (1 - ε) * (((1 - ε) / 4) * Real.log (X : ℝ)) := by
              have : 0 < 1 - ε := by linarith
              positivity
            linarith only [h4, h6, show (1 - ε) * (((1 - ε) / 4) * Real.log (X : ℝ)) =
              ((1 - ε) / 4) * Real.log (X : ℝ) - ε * (((1 - ε) / 4) * Real.log (X : ℝ)) by ring]
          linarith only [hsv_strict, h3, show (1 - ε) * ((1 / 4 : ℝ) * Real.log (X : ℝ)) = ((1 - ε) / 4) * Real.log (X : ℝ) by ring]
        have hrt_cmp1 : Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) ≤
            Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ) * Real.log (Real.log ((2 ^ v * M : ℕ) : ℝ))) := by
          apply Real.sqrt_le_sqrt
          have hge : Real.log (M : ℝ) ≤ Real.log ((2 ^ v * M : ℕ) : ℝ) := by rw [hlog_n]; linarith [show 0 ≤ (v : ℝ) * Real.log 2 by positivity]
          exact mul_le_mul hge (Real.log_le_log (by linarith) hge) (Real.log_nonneg (by linarith)) (by linarith)
        have hrt_M_ge : (1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
            Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) := by
          have hllM : (1 / 4 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log (M : ℝ)) := by
            have h1 := Real.log_le_log (by positivity) hlogM_ge
            rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at h1
            have hlog4 : -(3 / 2 : ℝ) ≤ Real.log (1 / 4 : ℝ) := by
              rw [show (1 / 4 : ℝ) = (2 ^ (2 : ℕ) : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
              have := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
              have hlt : Real.log 2 < 3 / 4 := by
                have h2 : (2 : ℝ) < Real.exp (3 / 4) := by
                  have h3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) 4
                  simp [Finset.sum_range_succ, Nat.factorial] at h3; linarith
                have := Real.log_lt_log (by norm_num) h2; rwa [Real.log_exp] at this
              push_cast; linarith
            linarith
          have hprod : ((1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) ^ 2 ≤
              Real.log (M : ℝ) * Real.log (Real.log (M : ℝ)) := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have h1 := mul_le_mul hlogM_ge hllM (by positivity) (by linarith only [hlogM_ge, hlogX_pos])
            linarith only [h1, show ((1 / 4 : ℝ) ^ 2) * (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
              (1 / 4 : ℝ) * Real.log (X : ℝ) * ((1 / 4 : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
          have h2 := Real.sqrt_le_sqrt hprod; rwa [Real.sqrt_sq (by positivity)] at h2
        have hshift_le : (μ * (1 - ε) * ((v : ℝ) * Real.log 2) + (v : ℝ)) ≤
            C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) := by
          have hA2 : ((A + 2 : ℕ) : ℝ) ≤ C_s := by dsimp only [C_s]; push_cast; linarith
          have hv_Cs : (v : ℝ) * Real.log 2 ≤ C_s * Real.log (Real.log (X : ℝ)) :=
            le_trans hv_log (mul_le_mul_of_nonneg_right hA2 (by linarith only [hloglog_ge2]))
          have hv_bd : (v : ℝ) ≤ (1 / Real.log 2) * C_s * Real.log (Real.log (X : ℝ)) := by
            have := (le_div_iff₀ hlog2_pos).mpr hv_Cs
            linarith only [this, show C_s * Real.log (Real.log (X : ℝ)) / Real.log 2 = 1 / Real.log 2 * C_s * Real.log (Real.log (X : ℝ)) by ring]
          have htot : μ * (1 - ε) * ((v : ℝ) * Real.log 2) + (v : ℝ) ≤ C_v * Real.log (Real.log (X : ℝ)) := by
            have h1 : μ * (1 - ε) * ((v : ℝ) * Real.log 2) ≤ μ * C_s * Real.log (Real.log (X : ℝ)) := by
              have h1ε_nn : 0 ≤ 1 - ε := by linarith only [hε1]
              have hm1 := mul_le_mul_of_nonneg_left hv_Cs (show 0 ≤ μ * (1 - ε) by positivity)
              have hm2 := mul_le_mul_of_nonneg_right (show μ * (1 - ε) ≤ μ by nlinarith only [hμ0, hε0])
                (show 0 ≤ C_s * Real.log (Real.log (X : ℝ)) by positivity)
              linarith only [hm1, hm2, show μ * (C_s * Real.log (Real.log (X : ℝ))) = μ * C_s * Real.log (Real.log (X : ℝ)) by ring]
            have hll_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := by linarith only [hloglog_ge2]
            have hCv_ge : (μ * C_s + 1 / Real.log 2 * C_s) * Real.log (Real.log (X : ℝ)) ≤ C_v * Real.log (Real.log (X : ℝ)) := by
              apply mul_le_mul_of_nonneg_right _ hll_nn
              dsimp only [C_v]; linarith only [show (0 : ℝ) ≤ 2 * C_s + 4 by positivity]
            linarith only [h1, hv_bd, hCv_ge,
              show (μ * C_s + 1 / Real.log 2 * C_s) * Real.log (Real.log (X : ℝ)) =
                μ * C_s * Real.log (Real.log (X : ℝ)) + 1 / Real.log 2 * C_s * Real.log (Real.log (X : ℝ)) by ring]
          have h1 := le_trans (hbd1 (Real.log (X : ℝ)) hL1) (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _))
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_v by dsimp only [C_v]; positivity)
          have hrew : C_v * (C_odd / (4 * C_v) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) =
              (C_odd / 4) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
            field_simp [show C_v ≠ 0 by dsimp only [C_v]; positivity]
          have h3 := mul_le_mul_of_nonneg_left hrt_M_ge (le_of_lt hCodd_pos)
          linarith only [htot, h2, hrew, h3,
            show C_odd * ((1 / 4 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) =
              (C_odd / 4) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
        rcases hbad with ⟨k, hk_le, hk_B⟩ | hslow
        · left
          rw [hrpow_n] at hk_B
          have hv_lt_k : v < k := by
            by_contra hle
            have hge := hF_ge v M k (not_lt.mp hle)
            linarith only [Nat.cast_le (α := ℝ).mpr hge, hk_B, hM_gt_B]
          refine ⟨k - v, ?_, ?_⟩
          · rw [hlog_n] at hk_le
            have hcast : ((k - v : ℕ) : ℝ) = (k : ℝ) - (v : ℝ) := Nat.cast_sub (le_of_lt hv_lt_k)
            have hC0_rt := mul_le_mul_of_nonneg_left hrt_cmp1 (le_of_lt hC0_pos)
            rw [hlog_n] at hC0_rt
            have hv_nn : (0 : ℝ) ≤ (v : ℝ) := Nat.cast_nonneg v
            dsimp only [C_0] at hk_le hC0_rt
            linarith only [hk_le, hcast, hC0_rt, hshift_le, hv_nn,
              show 2 * C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) =
                C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) +
                  C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) by ring,
              show μ * (1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2) =
                μ * (1 - ε) * Real.log (M : ℝ) + μ * (1 - ε) * ((v : ℝ) * Real.log 2) by ring]
          · have hFeq : F (k - v) M = F k (2 ^ v * M) := by
              calc F (k - v) M = F (k - v) (F v (2 ^ v * M)) := by rw [hF_pow]
                _ = F (k - v + v) (2 ^ v * M) := (hF_add (k - v) v (2 ^ v * M)).symm
                _ = F k (2 ^ v * M) := by rw [Nat.sub_add_cancel (le_of_lt hv_lt_k)]
            rwa [hFeq]
        · right
          intro k hk_le
          have hkv_le : ((k + v : ℕ) : ℝ) ≤ μ * (1 - ε) * Real.log ((2 ^ v * M : ℕ) : ℝ) +
              C_0 * Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ) * Real.log (Real.log ((2 ^ v * M : ℕ) : ℝ))) := by
            rw [hlog_n, Nat.cast_add]
            have hC0_rt := mul_le_mul_of_nonneg_left hrt_cmp1 (le_of_lt hC0_pos)
            rw [hlog_n] at hC0_rt
            have h1ε_nn : 0 ≤ 1 - ε := by linarith only [hε1]
            have hμv_nn : 0 ≤ μ * (1 - ε) * ((v : ℝ) * Real.log 2) := by positivity
            dsimp only [C_0] at hC0_rt ⊢
            linarith only [hk_le, hC0_rt, hshift_le, hμv_nn,
              show 2 * C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) =
                C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) +
                  C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) by ring,
              show μ * (1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2) =
                μ * (1 - ε) * Real.log (M : ℝ) + μ * (1 - ε) * ((v : ℝ) * Real.log 2) by ring]
          have hgt := hslow (k + v) hkv_le
          rw [hrpow_n, hF_add k v (2 ^ v * M), hF_pow v M] at hgt
          exact hgt
      have hsub_v : probOddIcc Xv (fun M =>
            (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log ((2 ^ v * M : ℕ) : ℝ) -
                C_0 * Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ) * Real.log (Real.log ((2 ^ v * M : ℕ) : ℝ))) ∧
              (F k (2 ^ v * M) : ℝ) ≤ ((2 ^ v * M : ℕ) : ℝ) ^ ε) ∨
            (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log ((2 ^ v * M : ℕ) : ℝ) +
                C_0 * Real.sqrt (Real.log ((2 ^ v * M : ℕ) : ℝ) * Real.log (Real.log ((2 ^ v * M : ℕ) : ℝ))) →
              ((2 ^ v * M : ℕ) : ℝ) ^ ε < (F k (2 ^ v * M) : ℝ))) ≤
          probOddIcc Xv (fun M => (M : ℝ) < M_cut) +
          probOddIcc Xv (fun M =>
            (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (M : ℝ) -
                C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) ∧
              (F k M : ℝ) ≤ Real.exp s_v * (M : ℝ) ^ ε) ∨
            (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (M : ℝ) +
                C_odd * Real.sqrt (Real.log (M : ℝ) * Real.log (Real.log (M : ℝ))) →
              Real.exp s_v * (M : ℝ) ^ ε < (F k M : ℝ))) := by
        apply probOddIcc_le_add; intro M hmem hbad
        by_cases hlt : (M : ℝ) < M_cut
        · exact Or.inl hlt
        · exact Or.inr (himp M hmem (not_lt.mp hlt) hbad)
      have hodd_v := hodd_bd hXv4 hsv_le
      have hrpow_cmp : (Real.log (Xv : ℝ)) ^ (-(A : ℝ)) ≤ (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogXv_pos), Real.rpow_neg (le_of_lt hlogX_pos),
          Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (pow_pos hlogXv_pos A) (pow_pos hlogX_pos A), one_mul]
        calc (Real.log (X : ℝ)) ^ A = (2 * ((1 / 2 : ℝ) * Real.log (X : ℝ))) ^ A := by congr 1; ring
          _ = (2 : ℝ) ^ A * ((1 / 2 : ℝ) * Real.log (X : ℝ)) ^ A := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ A * (Real.log (Xv : ℝ)) ^ A :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogXv_ge A) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hrpow_cmp (show 0 ≤ 4 + K_odd by positivity)
      linarith [show (4 + K_odd) * ((2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))) =
        (4 + K_odd) * (2 : ℝ) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by ring]
    have hlift := probIcc_sub_le_of_oddIcc_pow_two (show 1 ≤ X by omega)
      (fun n =>
        (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) -
            C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
          (F k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
        (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) +
            C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
          (n : ℝ) ^ ε < (F k n : ℝ)))
      (p := 0) le_rfl (by norm_num) (by positivity) hshells
    rw [sub_zero, abs_of_nonneg (probIcc_nonneg _ _)] at hlift
    have h2K_inv : 1 / (2 : ℝ) ^ K_2 ≤ 2 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have h2K_ge : (Real.log (X : ℝ)) ^ A ≤ (2 : ℝ) ^ K_2 := by
        set n_fl : ℕ := ⌊((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊
        have hlt := Nat.lt_floor_add_one (((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)
        have hK_ge : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K_2 : ℝ) := by
          have hcast : (K_2 : ℝ) = (n_fl : ℝ) + 1 := by
            show ((n_fl + 1 : ℕ) : ℝ) = (n_fl : ℝ) + 1; push_cast; rfl
          have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤
              ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 := by
            apply div_le_div_of_nonneg_right _ (le_of_lt hlog2_pos)
            have hA_le : (A : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ A)
            exact mul_le_mul_of_nonneg_right hA_le (by linarith only [hloglog_ge2])
          linarith only [h1, hlt, hcast]
        have hmul := mul_le_mul_of_nonneg_right hK_ge (le_of_lt hlog2_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at hmul
        have hexp := Real.exp_le_exp.mpr hmul
        have h2pow : Real.exp ((K_2 : ℝ) * Real.log 2) = (2 : ℝ) ^ K_2 := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
        have hrhs : Real.exp ((A : ℝ) * Real.log (Real.log (X : ℝ))) = (Real.log (X : ℝ)) ^ A := by
          rw [mul_comm, ← Real.rpow_def_of_pos hlogX_pos, Real.rpow_natCast]
        linarith only [hexp, h2pow, hrhs]
      rw [Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_natCast, ← div_eq_mul_inv]
      have h1 : 1 / (2 : ℝ) ^ K_2 ≤ 1 / (Real.log (X : ℝ)) ^ A :=
        one_div_le_one_div_of_le (pow_pos hlogX_pos A) h2K_ge
      have hpos : 0 < 1 / (Real.log (X : ℝ)) ^ A := div_pos one_pos (pow_pos hlogX_pos A)
      linarith only [h1, hpos, show (2 : ℝ) / (Real.log (X : ℝ)) ^ A = 2 * (1 / (Real.log (X : ℝ)) ^ A) by ring]
    have hK_ge : K_big ≤ K := le_max_right _ _
    have hfin := mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    dsimp only [K_big] at hfin
    linarith
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ L_min ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact Real.rpow_le_rpow (le_of_lt hlogX_pos) (le_of_lt hlt) (Nat.cast_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (L_min ^ (A : ℝ)) K_big)
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith [probIcc_le_one X (fun n =>
      (∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) -
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
        (F k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
      (∀ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) +
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
        (n : ℝ) ^ ε < (F k n : ℝ)))]

/-- **Corollary 7.2 (Compressed Collatz Superpolynomial Diffusive Concentration on ALL `[1, X]`)**. -/
theorem lagarias_weiss_compressed_diffusive_concentration {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X →
        probIcc X (fun n =>
          (∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) -
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
            (compIter k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) +
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
            (n : ℝ) ^ ε < (compIter k n : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
  diffusive_concentration_lift_all_Icc compIter compIter_add compIter_two_pow_mul
    (fun v M _ ht => compIter_two_pow_mul_ge v M ht) compMu_pos hε0 hε1 A hA
    (fun _ hCs => lagarias_weiss_compressed_diffusive_concentration_odd_Icc_shift hε0 hε1 hCs A hA)

/-- **Corollary 7.2 (Standard Collatz Superpolynomial Diffusive Concentration on ALL `[1, X]`)**. -/
theorem lagarias_weiss_standard_diffusive_concentration {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X →
        probIcc X (fun n =>
          (∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) -
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
            (collatzIter k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) +
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
            (n : ℝ) ^ ε < (collatzIter k n : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
  diffusive_concentration_lift_all_Icc collatzIter collatzIter_add collatzIter_two_pow_mul
    (fun v M _ ht => collatzIter_two_pow_mul_ge v M ht) collatzMu_pos hε0 hε1 A hA
    (fun _ hCs => lagarias_weiss_standard_diffusive_concentration_odd_Icc_shift hε0 hε1 hCs A hA)

/-- **Corollary 7.2 along EVERY Arithmetic Progression `a n + b` (`a ≥ 1`, ALL Moduli `a`)**
for Compressed Collatz `compIter`! -/
theorem lagarias_weiss_compressed_diffusive_concentration_ap {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X →
        probApIcc X a b (fun n =>
          (∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) -
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
            (compIter k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) +
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
            (n : ℝ) ^ ε < (compIter k n : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨C_0, K_all, hC0_pos, hKall_pos, hall⟩ := lagarias_weiss_compressed_diffusive_concentration hε0 hε1 A hA
  set L_a : ℝ := max 4 (Real.log ((4 * a : ℕ) : ℝ))
  have hLa_pos : 0 < L_a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max (L_a ^ (A : ℝ)) (2 * (a : ℝ) * K_all)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hLa_pos _) (le_max_left _ _)
  refine ⟨C_0, K, hC0_pos, hK_pos, fun {X} hX4 => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hX4a : 4 * a ≤ X
  · have h1 := probApIcc_le_of_probIcc ha hX4a (b := b) (fun n =>
      (∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) -
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
        (compIter k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
      (∀ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) +
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
        (n : ℝ) ^ ε < (compIter k n : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left (hall hX4) (show 0 ≤ 2 * (a : ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_right (le_max_right (L_a ^ (A : ℝ)) (2 * (a : ℝ) * K_all))
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith [show 2 * (a : ℝ) * (K_all * (Real.log (X : ℝ)) ^ (-(A : ℝ))) =
      2 * (a : ℝ) * K_all * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by ring]
  · have hlt : Real.log (X : ℝ) ≤ L_a := le_trans
      (Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast le_of_lt (not_le.mp hX4a)))
      (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ L_a ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact Real.rpow_le_rpow (le_of_lt hlogX_pos) hlt (Nat.cast_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (L_a ^ (A : ℝ)) (2 * (a : ℝ) * K_all))
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith [probApIcc_le_one X a b (fun n =>
      (∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) -
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
        (compIter k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
      (∀ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) +
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
        (n : ℝ) ^ ε < (compIter k n : ℝ)))]

/-- **Corollary 7.2 along EVERY Arithmetic Progression `a n + b` (`a ≥ 1`, ALL Moduli `a`)**
for Standard Collatz `collatzIter`! -/
theorem lagarias_weiss_standard_diffusive_concentration_ap {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) (hA : 1 ≤ A) :
    ∃ C_0 K : ℝ, 0 < C_0 ∧ 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X →
        probApIcc X a b (fun n =>
          (∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) -
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
            (collatzIter k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
          (∀ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) +
              C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
            (n : ℝ) ^ ε < (collatzIter k n : ℝ))) ≤
          K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  obtain ⟨C_0, K_all, hC0_pos, hKall_pos, hall⟩ := lagarias_weiss_standard_diffusive_concentration hε0 hε1 A hA
  set L_a : ℝ := max 4 (Real.log ((4 * a : ℕ) : ℝ))
  have hLa_pos : 0 < L_a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set K : ℝ := max (L_a ^ (A : ℝ)) (2 * (a : ℝ) * K_all)
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hLa_pos _) (le_max_left _ _)
  refine ⟨C_0, K, hC0_pos, hK_pos, fun {X} hX4 => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hX4a : 4 * a ≤ X
  · have h1 := probApIcc_le_of_probIcc ha hX4a (b := b) (fun n =>
      (∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) -
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
        (collatzIter k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
      (∀ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) +
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
        (n : ℝ) ^ ε < (collatzIter k n : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left (hall hX4) (show 0 ≤ 2 * (a : ℝ) by positivity)
    have h3 := mul_le_mul_of_nonneg_right (le_max_right (L_a ^ (A : ℝ)) (2 * (a : ℝ) * K_all))
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith [show 2 * (a : ℝ) * (K_all * (Real.log (X : ℝ)) ^ (-(A : ℝ))) =
      2 * (a : ℝ) * K_all * (Real.log (X : ℝ)) ^ (-(A : ℝ)) by ring]
  · have hlt : Real.log (X : ℝ) ≤ L_a := le_trans
      (Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast le_of_lt (not_le.mp hX4a)))
      (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ L_a ^ (A : ℝ) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlogX_pos _)]
      exact Real.rpow_le_rpow (le_of_lt hlogX_pos) hlt (Nat.cast_nonneg A)
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (L_a ^ (A : ℝ)) (2 * (a : ℝ) * K_all))
      (Real.rpow_nonneg (le_of_lt hlogX_pos) (-(A : ℝ)))
    linarith [probApIcc_le_one X a b (fun n =>
      (∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) -
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) ∧
        (collatzIter k n : ℝ) ≤ (n : ℝ) ^ ε) ∨
      (∀ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) +
          C_0 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) →
        (n : ℝ) ^ ε < (collatzIter k n : ℝ)))]

/-! ### Section 4C — First-Passage Gap & Tier 2 Syracuse Stopping-Time CLTs (Theorem 7.1) -/

/-- Exact anti-concentration bound for `syrSumLaw m` on any real interval `[a, b]`,
derived directly from `syrSumLaw_berry_esseen` and `gaussianCDF_lipschitz`. -/
private theorem syrSumLaw_interval_le :
    ∃ C_int : ℝ, 0 < C_int ∧
      ∀ {m : ℕ}, 1 ≤ m → ∀ a b : ℝ, a ≤ b →
        syrSumLaw m (fun S => a ≤ (S : ℝ) ∧ (S : ℝ) ≤ b) ≤
          C_int * (b - a + 1) / Real.sqrt (m : ℝ) := by
  obtain ⟨C_BE, hCBE_pos, hBE⟩ := syrSumLaw_berry_esseen
  refine ⟨1 + 2 * C_BE, by positivity, fun {m} hm1 a b hab => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  set E := fun S : ℕ => a ≤ (S : ℝ) ∧ (S : ℝ) ≤ b
  set E1 := fun S : ℕ => (S : ℝ) ≤ b
  set E2 := fun S : ℕ => (S : ℝ) ≤ a - 1
  -- `syrSumLaw m E + syrSumLaw m E2 ≤ syrSumLaw m E1` by disjointness on finite truncations.
  have hdisj_trunc : ∀ L : ℕ, syrSumLawTrunc m E L + syrSumLawTrunc m E2 L ≤ syrSumLawTrunc m E1 L := by
    intro L; classical
    unfold syrSumLawTrunc
    have hdisj : Disjoint ((Finset.range L).filter E) ((Finset.range L).filter E2) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      simp only [Finset.mem_filter, E, E2] at h1 h2; linarith
    have hsub : (Finset.range L).filter E ∪ (Finset.range L).filter E2 ⊆ (Finset.range L).filter E1 := by
      intro S hS; simp only [Finset.mem_union, Finset.mem_filter, E, E1, E2] at hS ⊢
      rcases hS with ⟨hr, _, hle⟩ | ⟨hr, hle⟩
      · exact ⟨hr, hle⟩
      · exact ⟨hr, by linarith⟩
    have hsum : ∑ S ∈ (Finset.range L).filter E, syrSumProb m S +
        ∑ S ∈ (Finset.range L).filter E2, syrSumProb m S ≤
        ∑ S ∈ (Finset.range L).filter E1, syrSumProb m S := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => syrSumProb_nonneg m S)
    convert hsum
  have hlaw_sub : syrSumLaw m E ≤ syrSumLaw m E1 - syrSumLaw m E2 := by
    have h1 : ∀ L2 : ℕ, syrSumLaw m E + syrSumLawTrunc m E2 L2 ≤ syrSumLaw m E1 := by
      intro L2
      have hsup : syrSumLaw m E ≤ syrSumLaw m E1 - syrSumLawTrunc m E2 L2 := by
        change sSup (Set.range (syrSumLawTrunc m E)) ≤ syrSumLaw m E1 - syrSumLawTrunc m E2 L2
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L1, rfl⟩
        have hL := hdisj_trunc (max L1 L2)
        have hle1 := syrSumLawTrunc_mono_L m E (le_max_left L1 L2)
        have hle2 := syrSumLawTrunc_mono_L m E2 (le_max_right L1 L2)
        have hleE1 := syrSumLawTrunc_le_syrSumLaw m E1 (max L1 L2)
        linarith
      linarith
    have h2 : syrSumLaw m E2 ≤ syrSumLaw m E1 - syrSumLaw m E := by
      change sSup (Set.range (syrSumLawTrunc m E2)) ≤ syrSumLaw m E1 - syrSumLaw m E
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L2, rfl⟩
      linarith [h1 L2]
    linarith
  set t1 : ℝ := (b - 2 * (m : ℝ)) / Real.sqrt (2 * (m : ℝ))
  set t2 : ℝ := (a - 1 - 2 * (m : ℝ)) / Real.sqrt (2 * (m : ℝ))
  have hBE1 := hBE hm1 t1
  have hBE2 := hBE hm1 t2
  have hE1_eq : syrSumLaw m E1 = syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t1 * Real.sqrt (2 * (m : ℝ))) := by
    apply syrSumLaw_congr; intro S; dsimp only [E1, t1]
    rw [div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)]; simp
  have hE2_eq : syrSumLaw m E2 = syrSumLaw m (fun S => (S : ℝ) ≤ 2 * (m : ℝ) + t2 * Real.sqrt (2 * (m : ℝ))) := by
    apply syrSumLaw_congr; intro S; dsimp only [E2, t2]
    rw [div_mul_cancel₀ _ (ne_of_gt hrt2m_pos)]; simp
  rw [← hE1_eq] at hBE1; rw [← hE2_eq] at hBE2
  have hlip : gaussianCDF t1 - gaussianCDF t2 ≤ (b - a + 1) / Real.sqrt (m : ℝ) := by
    have h1 := gaussianCDF_lipschitz t1 t2
    have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
      rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
    have hdist : |t1 - t2| = (b - a + 1) / Real.sqrt (2 * (m : ℝ)) := by
      dsimp only [t1, t2]; rw [← sub_div, show b - 2 * (m : ℝ) - (a - 1 - 2 * (m : ℝ)) = b - a + 1 by ring,
        abs_of_pos (div_pos (by linarith) hrt2m_pos)]
    have h2 : |t1 - t2| ≤ (b - a + 1) / Real.sqrt (m : ℝ) := by
      rw [hdist]
      exact div_le_div_of_nonneg_left (by linarith) hrtm_pos (Real.sqrt_le_sqrt (by linarith))
    have h3 := mul_le_mul hinv1 h2 (abs_nonneg _) (by norm_num)
    linarith [(abs_le.mp h1).2]
  have hCBE_mul : 2 * C_BE / Real.sqrt (m : ℝ) ≤ 2 * C_BE * (b - a + 1) / Real.sqrt (m : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hrtm_pos)
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ b - a + 1 by linarith) (show 0 ≤ 2 * C_BE by positivity)
    linarith
  have hrew : (1 + 2 * C_BE) * (b - a + 1) / Real.sqrt (m : ℝ) =
      (b - a + 1) / Real.sqrt (m : ℝ) + 2 * C_BE * (b - a + 1) / Real.sqrt (m : ℝ) := by ring
  have h2C : C_BE / Real.sqrt (m : ℝ) + C_BE / Real.sqrt (m : ℝ) = 2 * C_BE / Real.sqrt (m : ℝ) := by ring
  linarith [(abs_le.mp hBE1).2, (abs_le.mp hBE2).1, hlaw_sub, hlip, hCBE_mul, hrew, h2C]

/-- Second marginal of a two-block i.i.d. process law equals the second block's `syrSumLaw`. -/
private theorem syrProcessLaw_second (j d : ℕ) (Q : ℕ → Prop) :
    syrProcessLaw [j, d] (fun xs => match xs with | [_, s2] => Q s2 | _ => False) =
      syrSumLaw d Q := by
  classical
  simp only [syrProcessLaw, syrProcessExp]
  have hfun : (fun _s : ℕ => syrSumExp d (fun s_1 => if Q s_1 then (1 : ℝ) else 0)) = (fun _ => syrSumLaw d Q) := by
    funext _; convert syrSumExp_indicator d Q
  rw [hfun]
  exact syrSumExp_const j (syrSumLaw_nonneg d Q) (syrSumLaw_le_one d Q)

/-- Elementary `log 2` and `log(4/3)` rational inequalities used across the first-passage regimes. -/
private theorem log2_and_log43_bounds_clt :
    (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 3 * Real.log (4 / 3 : ℝ) ∧ Real.log 3 < 2 * Real.log 2 := by
  have h1 : (1 : ℝ) < 2 * Real.log 2 := by
    have he : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := by linarith [Real.exp_one_lt_d9]
    have hl := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at hl
  have h2 : Real.log 2 < 3 * Real.log (4 / 3 : ℝ) := by
    have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < (4 / 3 : ℝ) ^ (3 : ℕ))
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  have h3 : Real.log 3 < 2 * Real.log 2 := by
    have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < (2 : ℝ) ^ (2 : ℕ))
    rwa [Real.log_pow, Nat.cast_ofNat] at hl
  exact ⟨by linarith, h2, h3⟩

/-- Regime I of the first-passage gap (`0 ≤ j ≤ j₀ := ⌊ρ₁ log X⌋₊ + 1`):
an early drop `S^j N ≤ B_hi` forces an `O(log X)` excess in `S_{j₀}(N) - 2 j₀`,
bounded by a single call to `tv_fixed_horizon_dyadicOddMod3 1` + Chernoff. -/
private theorem first_passage_regime_I {ε C_B : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCB : 0 ≤ C_B) :
    let ρ₁ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 - ε) / (8 * Real.log 2))
    ∃ (L_I K_I : ℝ), 400 ≤ L_I ∧ 0 < K_I ∧
      ∀ {X : ℕ} {B_hi : ℝ}, L_I ≤ Real.log (X : ℝ) → 0 < B_hi →
        Real.log B_hi ≤ ε * Real.log (X : ℝ) + C_B * Real.log (Real.log (X : ℝ)) + 3 →
        probDyadicOddMod3 X 0 0 (fun N =>
            ∃ j ≤ ⌊ρ₁ * Real.log (X : ℝ)⌋₊ + 1, (syracuseIter j N : ℝ) ≤ B_hi) ≤
          K_I * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  set ρ₁ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 - ε) / (8 * Real.log 2))
  have hρ1_pos : 0 < ρ₁ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  have hc_hi_pos : 0 < c_hi := div_pos (by linarith) hlog43_pos
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := div_lt_div_of_pos_right (by linarith) hlog43_pos
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_dyadicOddMod3 1 le_rfl hc_hi_pos hc_hi_lt
  set α : ℝ := (1 - ε) / (2 * Real.log 2)
  have hα_pos : 0 < α := div_pos (by linarith) (by positivity)
  set c_exp : ℝ := min (α ^ 2 / (24 * ρ₁)) (α / 6)
  have hcexp_pos : 0 < c_exp := lt_min (by positivity) (by positivity)
  obtain ⟨L_ll, _, hbd_ll⟩ := log_le_mul_sqrt_mul_log_clt (c := 1) one_pos
  obtain ⟨L_rt, _, hbd_rt⟩ := sqrt_mul_log_le_mul_clt (c := (1 - ε) / (8 * (C_B + 10))) (by positivity)
  obtain ⟨L_e, _, hbd_e⟩ := exp_neg_mul_le_rpow_neg_clt 1 hcexp_pos
  set L_I : ℝ := max (max (max L_ll L_rt) L_e) (max 400 (max (4 / ρ₁) (4 / (1 - ε))))
  refine ⟨L_I, K_tv + 4, le_trans (le_max_left _ _) (le_max_right _ _), by positivity, ?_⟩
  intro X B_hi hlogX_ge hB_pos hB_le
  have hlogX_400 : 400 ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX2 : 2 ≤ X := by
    by_contra hlt; push Not at hlt
    have hle : (X : ℝ) ≤ 1 := by exact_mod_cast (show X ≤ 1 by omega)
    have : Real.log (X : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le X) with rfl | hpos
      · simp
      · exact Real.log_nonpos (Nat.cast_nonneg X) hle
    linarith
  have hρ1_X : 4 ≤ ρ₁ * Real.log (X : ℝ) := by
    have h1 : 4 / ρ₁ ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlogX_ge
    have := (div_le_iff₀ hρ1_pos).mp h1; linarith
  have hρ1_le_1ε : ρ₁ * Real.log 2 ≤ (1 - ε) / 8 := by
    have h1 : ρ₁ ≤ (1 - ε) / (8 * Real.log 2) := min_le_right _ _
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
    rwa [div_mul_eq_mul_div, show (1 - ε) * Real.log 2 / (8 * Real.log 2) = (1 - ε) / 8 by
      field_simp [ne_of_gt hlog2_pos]] at this
  set j₀ : ℕ := ⌊ρ₁ * Real.log (X : ℝ)⌋₊ + 1
  have hj₀_ge1 : 1 ≤ j₀ := by omega
  have hj₀_le_2ρ : (j₀ : ℝ) ≤ 2 * ρ₁ * Real.log (X : ℝ) := by
    have hcast : (j₀ : ℝ) = (⌊ρ₁ * Real.log (X : ℝ)⌋₊ : ℝ) + 1 := by push_cast [j₀]; rfl
    have hfl := Nat.floor_le (show 0 ≤ ρ₁ * Real.log (X : ℝ) by positivity)
    linarith only [hcast, hfl, hρ1_X]
  have hj₀_le_chi : j₀ ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h1 : 2 * ρ₁ * Real.log 2 ≤ (1 - ε) / 4 := by linarith only [hρ1_le_1ε]
    have h2 : Real.log (4 / 3 : ℝ) < Real.log 2 := by
      exact Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : (j₀ : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - ε / 2) * Real.log (X : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left (le_of_lt h2) (Nat.cast_nonneg (α := ℝ) j₀)
      have hm2 := mul_le_mul_of_nonneg_right hj₀_le_2ρ (le_of_lt hlog2_pos)
      have hm3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogX_pos)
      have hεX : 0 < (1 - ε) * Real.log (X : ℝ) := mul_pos (by linarith) hlogX_pos
      linarith only [hm1, hm2, hm3, hεX, mul_pos hε0 hlogX_pos,
        show 2 * ρ₁ * Real.log (X : ℝ) * Real.log 2 = 2 * ρ₁ * Real.log 2 * Real.log (X : ℝ) by ring,
        show (1 - ε / 2) * Real.log (X : ℝ) = (1 - ε) * Real.log (X : ℝ) + (ε / 2) * Real.log (X : ℝ) by ring]
    dsimp only [c_hi]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog43_pos]; exact h3
  have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
    have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
    have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
  have hCB_err : (C_B + 10) * Real.log (Real.log (X : ℝ)) ≤ ((1 - ε) / 8) * Real.log (X : ℝ) := by
    have hL1 : L_ll ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge))
    have hL2 : L_rt ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge))
    have h1 := hbd_ll (Real.log (X : ℝ)) hL1
    have h2 := hbd_rt (Real.log (X : ℝ)) hL2
    have h12 : Real.log (Real.log (X : ℝ)) ≤ (1 - ε) / (8 * (C_B + 10)) * Real.log (X : ℝ) := by
      linarith only [h1, h2]
    have h3 := mul_le_mul_of_nonneg_left h12 (show 0 ≤ C_B + 10 by positivity)
    have hrew : (C_B + 10) * ((1 - ε) / (8 * (C_B + 10)) * Real.log (X : ℝ)) = ((1 - ε) / 8) * Real.log (X : ℝ) := by
      field_simp [show C_B + 10 ≠ 0 by positivity]
    linarith only [h3, hrew]
  -- Pointwise reduction: `(∃ j ≤ j₀, S^j N ≤ B_hi) → α * log X < |S_{j₀}(N) - 2 j₀|`!
  set lam : ℝ := α * Real.log (X : ℝ)
  have hmono : probDyadicOddMod3 X 0 0 (fun N => ∃ j ≤ j₀, (syracuseIter j N : ℝ) ≤ B_hi) ≤
      probDyadicOddMod3 X 0 0 (fun N => lam < |((syracuseVals j₀ N).sum : ℝ) - 2 * (j₀ : ℝ)|) := by
    apply probDyadicOddMod3_mono; intro N hN ⟨j, hjle, hjB⟩
    have hoddN : Odd N := (Finset.mem_filter.mp hN).2.1
    have hN_gt : (X : ℝ) / 2 < (N : ℝ) := by
      have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
      have : X < 2 * N := by omega
      have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hlogN_ge : Real.log (X : ℝ) - Real.log 2 < Real.log (N : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hN_gt
      rwa [Real.log_div (by positivity) (by norm_num)] at h1
    have hlin := log_syracuseIter_ge_linear (k := j) hoddN
    have hlogB : Real.log (syracuseIter j N : ℝ) ≤ Real.log B_hi :=
      Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos_of_odd hoddN)) hjB
    have hSj_le : ((syracuseVals j N).sum : ℝ) ≤ ((syracuseVals j₀ N).sum : ℝ) := by
      have hadd : j₀ = j + (j₀ - j) := by omega
      have hnat : (syracuseVals j N).sum ≤ (syracuseVals j₀ N).sum := by
        rw [hadd, syracuseVals_sum_add]; exact Nat.le_add_right _ _
      exact_mod_cast hnat
    have hS0_ge : (Real.log (N : ℝ) - Real.log B_hi) ≤ ((syracuseVals j₀ N).sum : ℝ) * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hSj_le (le_of_lt hlog2_pos)
      have hj3 : 0 ≤ (j : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg j) (le_of_lt (Real.log_pos (by norm_num)))
      linarith only [hlin, hlogB, hmul, hj3]
    have h2j0_le : 2 * (j₀ : ℝ) * Real.log 2 ≤ ((1 - ε) / 4) * Real.log (X : ℝ) + 2 * Real.log 2 := by
      have hfl : (j₀ : ℝ) ≤ ρ₁ * Real.log (X : ℝ) + 1 := by
        have hcast : (j₀ : ℝ) = (⌊ρ₁ * Real.log (X : ℝ)⌋₊ : ℝ) + 1 := by push_cast [j₀]; rfl
        linarith only [hcast, Nat.floor_le (show 0 ≤ ρ₁ * Real.log (X : ℝ) by positivity)]
      have hm1 := mul_le_mul_of_nonneg_right hfl (show 0 ≤ 2 * Real.log 2 by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hρ1_le_1ε (le_of_lt hlogX_pos)
      linarith only [hm1, hm2,
        show (ρ₁ * Real.log (X : ℝ) + 1) * (2 * Real.log 2) = 2 * (ρ₁ * Real.log 2) * Real.log (X : ℝ) + 2 * Real.log 2 by ring,
        show (j₀ : ℝ) * (2 * Real.log 2) = 2 * (j₀ : ℝ) * Real.log 2 by ring]
    have hlog2_lt1 : Real.log 2 < 1 := by
      have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
      rwa [Real.log_exp] at this
    have hlam_mul : lam * Real.log 2 = ((1 - ε) / 2) * Real.log (X : ℝ) := by
      dsimp only [lam, α]; field_simp [ne_of_gt hlog2_pos]
    have hdiff_gt : lam * Real.log 2 < (((syracuseVals j₀ N).sum : ℝ) - 2 * (j₀ : ℝ)) * Real.log 2 := by
      have h1εX : 0 < (1 - ε) * Real.log (X : ℝ) := mul_pos (by linarith) hlogX_pos
      linarith only [hS0_ge, hlogN_ge, hB_le, h2j0_le, hCB_err, hloglog_ge, hlog2_lt1, hlam_mul, h1εX,
        show (C_B + 10) * Real.log (Real.log (X : ℝ)) = C_B * Real.log (Real.log (X : ℝ)) + 10 * Real.log (Real.log (X : ℝ)) by ring,
        show (((syracuseVals j₀ N).sum : ℝ) - 2 * (j₀ : ℝ)) * Real.log 2 =
          ((syracuseVals j₀ N).sum : ℝ) * Real.log 2 - 2 * (j₀ : ℝ) * Real.log 2 by ring]
    exact lt_of_lt_of_le (lt_of_mul_lt_mul_right hdiff_gt (le_of_lt hlog2_pos)) (le_abs_self _)
  -- TV coupling + Chernoff bound!
  have htv1 := htv hX2 hj₀_le_chi (m₀ := 0) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
    (fun S => lam < |(S : ℝ) - 2 * (j₀ : ℝ)|)
  rw [Nat.cast_one] at htv1
  have hch := syrSumLaw_two_sided_chernoff hj₀_ge1 (show 0 ≤ lam by positivity)
  have hexp_bd : Real.exp (-(c_exp * Real.log (X : ℝ))) ≤ (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
    have hLe : L_e ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge)
    have h1 := hbd_e (Real.log (X : ℝ)) hLe
    rwa [Nat.cast_one] at h1
  have hexp1 : Real.exp (-(lam ^ 2 / (12 * (j₀ : ℝ)))) ≤ (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
    apply le_trans (Real.exp_le_exp.mpr _) hexp_bd
    have h1 : lam ^ 2 / (12 * (2 * ρ₁ * Real.log (X : ℝ))) ≤ lam ^ 2 / (12 * (j₀ : ℝ)) :=
      div_le_div_of_nonneg_left (sq_nonneg lam) (by positivity) (by nlinarith)
    have h2 : lam ^ 2 / (12 * (2 * ρ₁ * Real.log (X : ℝ))) = (α ^ 2 / (24 * ρ₁)) * Real.log (X : ℝ) := by
      dsimp only [lam]; field_simp [ne_of_gt hlogX_pos, ne_of_gt hρ1_pos]; ring
    have h3 : c_exp * Real.log (X : ℝ) ≤ (α ^ 2 / (24 * ρ₁)) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos)
    linarith only [h1, h2, h3]
  have hexp2 : Real.exp (-(lam / 6)) ≤ (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
    apply le_trans (Real.exp_le_exp.mpr _) hexp_bd
    have h3 : c_exp * Real.log (X : ℝ) ≤ (α / 6) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos)
    dsimp only [lam]; linarith only [h3, show α * Real.log (X : ℝ) / 6 = α / 6 * Real.log (X : ℝ) by ring]
  linarith only [hmono, (abs_le.mp htv1).2, hch, hexp1, hexp2]

/-- Regime II per-`j` bound: for every `j₀ < j ≤ m - L` (with `L = ⌊1000 log log X⌋₊ + 32`),
the increment `Δ_{j, d} = (syracuseVals d (syracuseIter j N)).sum` (`d = m - j ≥ L`) obeys
`probDyadicOddMod3 X 0 0 (d / 5 < |Δ_{j, d} - 2 d|) ≤ K_II * (log X)^(-2)`!
Splits at `d_cut = ⌊(ε / 20) log X / log 2⌋₊` between `dynamic_pushforward_transfer_general 2` +
`tv_base_dyadicOddMod3` (Case IIa) and `tv_donsker_increments 2` + `syrProcessLaw_second` (Case IIb). -/
private theorem first_passage_regime_II_per_j {ε C_m : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCm : 0 ≤ C_m) :
    let ρ₁ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 - ε) / (8 * Real.log 2))
    ∃ (L_II K_II : ℝ), 400 ≤ L_II ∧ 0 < K_II ∧
      ∀ {X m j : ℕ}, L_II ≤ Real.log (X : ℝ) →
        |(m : ℝ) - syrMu * (1 - ε) * Real.log (X : ℝ)| ≤
          C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) + 10 →
        ⌊ρ₁ * Real.log (X : ℝ)⌋₊ + 1 < j →
        j + (⌊1000 * Real.log (Real.log (X : ℝ))⌋₊ + 32) ≤ m →
        probDyadicOddMod3 X 0 0 (fun N =>
            ((m - j : ℕ) : ℝ) / 5 <
              |((syracuseVals (m - j) (syracuseIter j N)).sum : ℝ) - 2 * ((m - j : ℕ) : ℝ)|) ≤
          K_II * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  set ρ₁ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 - ε) / (8 * Real.log 2))
  have hρ1_pos : 0 < ρ₁ := lt_min (by positivity) (div_pos (by linarith) (by positivity))
  have hρ1_le : ρ₁ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  set ρ₂ : ℝ := min ρ₁ ((ε / 40) / Real.log 2)
  have hρ2_pos : 0 < ρ₂ := lt_min hρ1_pos (by positivity)
  have hρ2_le : ρ₂ ≤ (2 / 5 : ℝ) * tvBeta := le_trans (min_le_left _ _) hρ1_le
  obtain ⟨D_a, L_0a, C_a, hDa_pos, hL0a_400, hCa_pos, hdyn_a⟩ :=
    dynamic_pushforward_transfer_general 2 (by omega) hρ1_pos hρ1_le
  obtain ⟨D_b, L_0b, C_b, hDb_pos, hL0b_400, hCb_pos, hdonsker⟩ :=
    tv_donsker_increments 2 (by omega) hρ2_pos hρ2_le
  obtain ⟨L_rt, _, hbd_rt⟩ := sqrt_mul_log_le_mul_clt
    (c := (ε / 2) / (D_a + 2 * D_b + C_m + 10)) (by positivity)
  obtain ⟨L_e, hLe_pos, hbd_e⟩ := exp_neg_mul_le_rpow_neg_clt 2 (show 0 < ε / 400 by positivity)
  set L_II : ℝ := max (max (max L_rt L_e) (max (4 * L_0a / ε) (4 * L_0b / ε)))
    (max 400 (max (80 * Real.log 2 / ε) (40 / ε)))
  set K_II : ℝ := C_a * (4 / ε) ^ (2 : ℕ) + 34 + 4 + 2 * C_b * (4 / ε) ^ (2 : ℕ)
  refine ⟨L_II, K_II, le_trans (le_max_left _ _) (le_max_right _ _), by positivity, ?_⟩
  intro X m j hlogX_ge hm_bd hj_lo hj_hi
  have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
    have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
    have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
  set d : ℕ := m - j
  have hd_ge : ⌊1000 * Real.log (Real.log (X : ℝ))⌋₊ + 32 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hjm_eq : j + d = m := by omega
  -- Chernoff bound on `syrSumLaw d`: `≤ 4 * (log X)^(-2)`!
  have hch_d : syrSumLaw d (fun S => (d : ℝ) / 5 < |(S : ℝ) - 2 * (d : ℝ)|) ≤
      4 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    have hch := syrSumLaw_two_sided_chernoff hd1 (show 0 ≤ (d : ℝ) / 5 by positivity)
    have hd_ll : 1000 * Real.log (Real.log (X : ℝ)) ≤ (d : ℝ) := by
      have h1 : ((⌊1000 * Real.log (Real.log (X : ℝ))⌋₊ + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show ⌊1000 * Real.log (Real.log (X : ℝ))⌋₊ + 1 ≤ d by omega)
      push_cast at h1; linarith only [h1, Nat.lt_floor_add_one (1000 * Real.log (Real.log (X : ℝ)))]
    have hexp1 : Real.exp (-(((d : ℝ) / 5) ^ 2 / (12 * (d : ℝ)))) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hlogX_pos]; apply Real.exp_le_exp.mpr
      have hrew : ((d : ℝ) / 5) ^ 2 / (12 * (d : ℝ)) = (d : ℝ) / 300 := by
        have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        field_simp [this]; ring
      rw [hrew]; linarith only [hd_ll, hloglog_ge]
    have hexp2 : Real.exp (-(((d : ℝ) / 5) / 6)) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_def_of_pos hlogX_pos]; apply Real.exp_le_exp.mpr
      linarith only [hd_ll, hloglog_ge]
    linarith only [hch, hexp1, hexp2]
  -- Common slack bound `L_cur = (ε / 4) * log X`:
  set L_cur : ℝ := (ε / 4) * Real.log (X : ℝ)
  have hLcur_pos : 0 < L_cur := by positivity
  have hLcur_rpow : L_cur ^ (-(2 : ℝ)) = (4 / ε) ^ (2 : ℕ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    dsimp only [L_cur]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (le_of_lt hlogX_pos),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
    field_simp [ne_of_gt hε0, ne_of_gt hlogX_pos]
  have hslack_m : L_cur + (m : ℝ) * Real.log (4 / 3 : ℝ) +
      (D_a + 2 * D_b) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤ Real.log (X : ℝ) := by
    have hLrt : L_rt ≤ Real.log (X : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge))
    have h40 : 40 / ε ≤ Real.log (X : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |> fun h => le_trans h hlogX_ge
    have h10 : 10 ≤ (ε / 4) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hε0).mp h40; linarith
    have h1 := hbd_rt (Real.log (X : ℝ)) hLrt
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D_a + 2 * D_b + C_m + 10 by positivity)
    have hrew : (D_a + 2 * D_b + C_m + 10) * ((ε / 2) / (D_a + 2 * D_b + C_m + 10) * Real.log (X : ℝ)) =
        (ε / 2) * Real.log (X : ℝ) := by field_simp [show D_a + 2 * D_b + C_m + 10 ≠ 0 by positivity]
    have hm_up := (abs_le.mp hm_bd).2
    have hmul43 := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ syrMu * (1 - ε) * Real.log (X : ℝ) +
        C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) + 10 by linarith only [hm_up])
        (le_of_lt hlog43_pos)
    have hsyr_mul : syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε) * Real.log (X : ℝ) := by
      unfold syrMu; field_simp [ne_of_gt hlog43_pos]
    have hlt43 := log_four_thirds_lt_one_clt
    have hCm_mul := mul_le_mul_of_nonneg_right (le_of_lt hlt43)
      (show 0 ≤ C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by positivity)
    have hW_nn : 0 ≤ Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := Real.sqrt_nonneg _
    dsimp only [L_cur]
    linarith only [h2, hrew, h10, hmul43, hsyr_mul, hlt43, hCm_mul, hW_nn,
      show (syrMu * (1 - ε) * Real.log (X : ℝ) + C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) + 10) *
        Real.log (4 / 3 : ℝ) = syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) +
        Real.log (4 / 3 : ℝ) * (C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) +
        10 * Real.log (4 / 3 : ℝ) by ring,
      show (D_a + 2 * D_b + C_m + 10) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
        (D_a + 2 * D_b) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) +
        C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) +
        10 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
  have hj_ge_ρ1 : ρ₁ * Real.log (X : ℝ) ≤ (j : ℝ) := by
    have h1 : ((⌊ρ₁ * Real.log (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_of_lt hj_lo
    push_cast at h1; linarith only [h1, Nat.lt_floor_add_one (ρ₁ * Real.log (X : ℝ))]
  -- Split at `d_cut := ⌊(ε / 20) * log X / log 2⌋₊`!
  set d_cut : ℕ := ⌊(ε / 20) * Real.log (X : ℝ) / Real.log 2⌋₊
  by_cases hd_le : d ≤ d_cut
  · -- Case IIa (`d ≤ d_cut`): `dynamic_pushforward_transfer_general 2` + `tv_base_dyadicOddMod3`!
    have hL0a_le : L_0a ≤ L_cur := by
      have h1 : 4 * L_0a / ε ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge))
      have := (div_le_iff₀ hε0).mp h1; dsimp only [L_cur]; linarith
    have hslack_a : L_cur + D_a * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        Real.log (X : ℝ) - (j : ℝ) * Real.log (4 / 3 : ℝ) := by
      have hj_le_m : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j ≤ m by omega)
      have hm1 := mul_le_mul_of_nonneg_right hj_le_m (le_of_lt hlog43_pos)
      have hDb_nn : 0 ≤ 2 * D_b * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by positivity
      linarith only [hslack_m, hm1, hDb_nn,
        show (D_a + 2 * D_b) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
          D_a * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) +
          2 * D_b * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
    set p_d : ℝ := syrSumLaw d (fun S => (d : ℝ) / 5 < |(S : ℝ) - 2 * (d : ℝ)|)
    have htr := hdyn_a hL0a_le hslack_a (Or.inr hj_ge_ρ1) (m₀ := 0) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
      (fun _ M => (d : ℝ) / 5 < |((syracuseVals d M).sum : ℝ) - 2 * (d : ℝ)|)
      (fun _ => p_d) (34 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
      (fun _ => ⟨syrSumLaw_nonneg _ _, syrSumLaw_le_one _ _⟩) (by positivity)
      (fun Y m' Z' _ hY_lo _ hm' => by
        have hY400 : 400 ≤ Real.log (Y : ℝ) := le_trans hL0a_400 (le_trans hL0a_le hY_lo)
        have hd_Y : d ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ := by
          refine le_trans hd_le (Nat.floor_mono ?_)
          apply div_le_div_of_nonneg_right _ (le_of_lt hlog2_pos)
          dsimp only [L_cur] at hY_lo; linarith only [hY_lo]
        have hm'_Y : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ := by
          refine le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt ?_))
          have h1 : min 1 (100 * ρ₁) ≤ 1 := min_le_left _ _
          have := mul_le_mul_of_nonneg_right h1 (by linarith only [hY400] : 0 ≤ Real.log (Y : ℝ))
          linarith only [this]
        have hbase := tv_base_dyadicOddMod3 hY400 hd_Y hm'_Y Z' (fun S => (d : ℝ) / 5 < |(S : ℝ) - 2 * (d : ℝ)|)
        have hY_pos : (0 : ℝ) < (Y : ℝ) := by
          by_contra h0; push Not at h0
          have : Y = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg Y)
          rw [this, Nat.cast_zero, Real.log_zero] at hY400; linarith
        have hY_rpow : (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_def_of_pos hY_pos]
          have h1 : Real.exp (Real.log (Y : ℝ) * -(1 / 100 : ℝ)) ≤ Real.exp (-((ε / 400) * Real.log (X : ℝ))) := by
            apply Real.exp_le_exp.mpr; dsimp only [L_cur] at hY_lo; linarith only [hY_lo]
          have hLe : L_e ≤ Real.log (X : ℝ) :=
            le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge))
          have h2 := hbd_e (Real.log (X : ℝ)) hLe
          rw [Nat.cast_ofNat] at h2; exact le_trans h1 h2
        linarith only [hbase, hY_rpow])
    rw [syrSumExp_const j (syrSumLaw_nonneg _ _) (syrSumLaw_le_one _ _)] at htr
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hLcur_rpow] at htr
    have hnn_b : 0 ≤ 2 * C_b * (4 / ε) ^ (2 : ℕ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by positivity
    dsimp only [K_II]
    linarith only [(abs_le.mp htr).2, hch_d, hnn_b,
      show (C_a * (4 / ε) ^ (2 : ℕ) + 34 + 4 + 2 * C_b * (4 / ε) ^ (2 : ℕ)) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
        C_a * ((4 / ε) ^ (2 : ℕ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) + 34 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
        4 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + 2 * C_b * (4 / ε) ^ (2 : ℕ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) by ring]
  · -- Case IIb (`d > d_cut`): `tv_donsker_increments 2` on `[j, d]` + `syrProcessLaw_second`!
    have hL0b_le : L_0b ≤ L_cur := by
      have h1 : 4 * L_0b / ε ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge))
      have := (div_le_iff₀ hε0).mp h1; dsimp only [L_cur]; linarith
    have hd_ge_ρ2 : ρ₂ * Real.log (X : ℝ) ≤ (d : ℝ) := by
      have hlt : d_cut < d := not_le.mp hd_le
      have h1 : ((d_cut + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlt
      push_cast at h1
      have h2 := Nat.lt_floor_add_one ((ε / 20) * Real.log (X : ℝ) / Real.log 2)
      have h3 : ρ₂ ≤ (ε / 40) / Real.log 2 := min_le_right _ _
      have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hlogX_pos)
      have hpos : 0 < (ε / 40) * Real.log (X : ℝ) / Real.log 2 := by positivity
      dsimp only [d_cut] at h1
      linarith only [h1, h2, h4, hpos,
        show (ε / 40) / Real.log 2 * Real.log (X : ℝ) = (ε / 40) * Real.log (X : ℝ) / Real.log 2 by ring,
        show (ε / 20) * Real.log (X : ℝ) / Real.log 2 = 2 * ((ε / 40) * Real.log (X : ℝ) / Real.log 2) by ring]
    have hj_ge_ρ2 : ρ₂ * Real.log (X : ℝ) ≤ (j : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos)) hj_ge_ρ1
    have hslack_b : L_cur + (([j, d] : List ℕ).sum : ℝ) * Real.log (4 / 3 : ℝ) +
        (([j, d] : List ℕ).length : ℝ) * D_b * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤
        Real.log (X : ℝ) := by
      simp only [List.sum_cons, List.sum_nil, add_zero, hjm_eq, List.length_cons, List.length_nil]
      have hDa_nn : 0 ≤ D_a * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by positivity
      have hcast2 : (((0 + 1 + 1 : ℕ) : ℝ)) = 2 := by norm_num
      rw [hcast2]
      linarith only [hslack_m, hDa_nn,
        show (D_a + 2 * D_b) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
          D_a * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) +
          2 * D_b * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
    have hdon := hdonsker hL0b_le [j, d] hslack_b
      (fun d' hd' => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl
        · exact Or.inr hj_ge_ρ2
        · exact Or.inr hd_ge_ρ2)
      (m₀ := 0) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
      (fun xs => match xs with | [_, s2] => (d : ℝ) / 5 < |(s2 : ℝ) - 2 * (d : ℝ)| | _ => False)
    rw [syrProcessLaw_second] at hdon
    simp only [syracuseIncrements] at hdon
    rw [show ([j, d] : List ℕ).length = 2 from rfl, Nat.cast_ofNat, hLcur_rpow] at hdon
    have hnn_a : 0 ≤ (C_a * (4 / ε) ^ (2 : ℕ) + 34) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by positivity
    dsimp only [K_II]
    linarith only [(abs_le.mp hdon).2, hch_d, hnn_a,
      show (C_a * (4 / ε) ^ (2 : ℕ) + 34 + 4 + 2 * C_b * (4 / ε) ^ (2 : ℕ)) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
        (C_a * (4 / ε) ^ (2 : ℕ) + 34) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
        4 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
        2 * C_b * ((4 / ε) ^ (2 : ℕ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) by ring]

/-- **First-Passage Gap Lemma (`first_passage_gap_dyadicOddMod3`)**:
For any `0 < ε < 1`, any thresholds `0 < B_lo ≤ B_hi` with `log B_hi - log B_lo ≤ 1` and
`|log B_hi - ε log X| ≤ C_B log log X + 3`, and any time `m` within `C_m √(log X log log X) + 10`
of `syrMu (1 - ε) log X`, the probability on `dyadicOddMod3 X 0 0` of hitting `≤ B_hi` at some
`j ≤ m` yet ending above `B_lo` at time `m` is `≤ K_gap * (log log X) / √(log X)`! -/
private theorem first_passage_gap_dyadicOddMod3 {ε C_B C_m : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCB : 0 ≤ C_B) (hCm : 0 ≤ C_m) :
    ∃ K_gap : ℝ, 0 < K_gap ∧
      ∀ {X m : ℕ} {B_lo B_hi : ℝ}, 4 ≤ X → 0 < B_lo → B_lo ≤ B_hi →
        Real.log B_hi - Real.log B_lo ≤ 1 →
        Real.log B_hi ≤ ε * Real.log (X : ℝ) + C_B * Real.log (Real.log (X : ℝ)) + 3 →
        |(m : ℝ) - syrMu * (1 - ε) * Real.log (X : ℝ)| ≤
          C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) + 10 →
        probDyadicOddMod3 X 0 0 (fun N =>
            (∃ j ≤ m, (syracuseIter j N : ℝ) ≤ B_hi) ∧ B_lo < (syracuseIter m N : ℝ)) ≤
          K_gap * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h1ε : 0 < 1 - ε := by linarith
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  have hc_hi_pos : 0 < c_hi := div_pos (by linarith) hlog43_pos
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := div_lt_div_of_pos_right (by linarith) hlog43_pos
  obtain ⟨K_lin, hK_lin_pos, hlin⟩ := probDyadicOddMod3_log_orbit_approx 1 le_rfl hc_hi_pos hc_hi_lt
  obtain ⟨K_tv1, hK_tv1_pos, htv1⟩ := tv_fixed_horizon_dyadicOddMod3 1 le_rfl hc_hi_pos hc_hi_lt
  obtain ⟨C_int, hCint_pos, hint⟩ := syrSumLaw_interval_le
  obtain ⟨L_I, K_I, hLI_400, hKI_pos, hRegI⟩ := first_passage_regime_I hε0 hε1 hCB
  obtain ⟨L_II, K_II, hLII_400, hKII_pos, hRegII⟩ := first_passage_regime_II_per_j hε0 hε1 hCm
  obtain ⟨L_rt, _, hbd_rt⟩ := sqrt_mul_log_le_mul_clt
    (c := min (ε / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ))) ((1 - ε) / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ))))
    (lt_min (by positivity) (by positivity))
  set L_min : ℝ := max (max L_I L_II) (max L_rt (max 400 (max (40 / ε) (40 / (1 - ε)))))
  have hLmin_pos : 0 < L_min := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hll4_pos : 0 < Real.log (Real.log (4 : ℝ)) := by
    apply Real.log_pos; have := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < 4 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  set K_big : ℝ := K_lin + K_I + (c_hi + 1) * K_II + K_tv1 + C_int * 2100 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))
  set K_gap : ℝ := max (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) K_big
  have hKgap_pos : 0 < K_gap := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K_gap, hKgap_pos, fun {X m} {B_lo B_hi} hX4 hBlo_pos hBlo_hi hBgap hBhi_le hm_bd => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hllX_ge4 : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll4_pos hllX_ge4
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_400 : 400 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    have hLI : L_I ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge)
    have hLII : L_II ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge)
    have hLrt : L_rt ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge)
    have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    have hrtX_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlogX_pos
    have hinv_le_rate : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [Real.rpow_neg_one, inv_eq_one_div, div_le_div_iff₀ hlogX_pos hrtX_pos, one_mul]
      have h1 : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
        have hsq := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 by nlinarith only [hlogX_400])
        rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at hsq
      have h2 := mul_le_mul_of_nonneg_left hloglog_ge (le_of_lt hlogX_pos)
      linarith only [h1, h2]
    -- `m` lies in `[(1/2) syrMu (1 - ε) log X, ⌊c_hi log X⌋₊]`.
    have hm_bounds : (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) ≤ (m : ℝ) ∧ m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ := by
      have h40e : 40 / ε ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |> fun h => le_trans h hlarge
      have h401e : 40 / (1 - ε) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |> fun h => le_trans h hlarge
      have h10e : 10 ≤ (ε / 4) * Real.log (X : ℝ) := by have := (div_le_iff₀ hε0).mp h40e; linarith
      have h101e : 10 ≤ ((1 - ε) / 4) * Real.log (X : ℝ) := by have := (div_le_iff₀ h1ε).mp h401e; linarith
      have hrt1 : C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) ≤ (ε / 4) * Real.log (X : ℝ) := by
        have h1 := le_trans (hbd_rt (Real.log (X : ℝ)) hLrt) (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (C_m + 1) * Real.log (4 / 3 : ℝ) by positivity)
        have hrew : (C_m + 1) * Real.log (4 / 3 : ℝ) * (ε / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
            (ε / 4) * Real.log (X : ℝ) := by field_simp [show C_m + 1 ≠ 0 by positivity, ne_of_gt hlog43_pos]
        have hnn : 0 ≤ Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by positivity
        linarith only [h2, hrew, hnn,
          show (C_m + 1) * Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
            C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) +
            Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
      have hrt2 : C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) ≤ ((1 - ε) / 4) * Real.log (X : ℝ) := by
        have h1 := le_trans (hbd_rt (Real.log (X : ℝ)) hLrt) (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (C_m + 1) * Real.log (4 / 3 : ℝ) by positivity)
        have hrew : (C_m + 1) * Real.log (4 / 3 : ℝ) * ((1 - ε) / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
            ((1 - ε) / 4) * Real.log (X : ℝ) := by field_simp [show C_m + 1 ≠ 0 by positivity, ne_of_gt hlog43_pos]
        have hnn : 0 ≤ Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by positivity
        linarith only [h2, hrew, hnn,
          show (C_m + 1) * Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
            C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) +
            Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
      have hsyr_mul : syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε) * Real.log (X : ℝ) := by
        unfold syrMu; field_simp [ne_of_gt hlog43_pos]
      have hlt43 := log_four_thirds_lt_one_clt
      constructor
      · rw [← mul_le_mul_iff_right₀ hlog43_pos]
        have hm1 := mul_le_mul_of_nonneg_right (show syrMu * (1 - ε) * Real.log (X : ℝ) -
            C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) - 10 ≤ (m : ℝ) by linarith only [(abs_le.mp hm_bd).1])
            (le_of_lt hlog43_pos)
        linarith only [hm1, hsyr_mul, hrt2, h101e, hlt43,
          show (syrMu * (1 - ε) * Real.log (X : ℝ) - C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) - 10) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) -
            C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) - 10 * Real.log (4 / 3 : ℝ) by ring,
          show (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) =
            (1 / 2 : ℝ) * (syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ)) by ring]
      · apply Nat.le_floor; dsimp only [c_hi]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog43_pos]
        have hm1 := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ syrMu * (1 - ε) * Real.log (X : ℝ) +
            C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) + 10 by linarith only [(abs_le.mp hm_bd).2])
            (le_of_lt hlog43_pos)
        linarith only [hm1, hsyr_mul, hrt1, h10e, hlt43,
          show (syrMu * (1 - ε) * Real.log (X : ℝ) + C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) + 10) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) +
            C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) + 10 * Real.log (4 / 3 : ℝ) by ring]
    have hm1 : 1 ≤ m := by
      have h1 : (1 : ℝ) ≤ (m : ℝ) := by
        have h401e : 40 / (1 - ε) ≤ Real.log (X : ℝ) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) |> fun h => le_trans h hlarge
        have h1εX : 40 ≤ (1 - ε) * Real.log (X : ℝ) := by have := (div_le_iff₀ h1ε).mp h401e; linarith
        have hsyr1 : 1 < syrMu := by unfold syrMu; rw [one_lt_div hlog43_pos]; exact log_four_thirds_lt_one_clt
        have := mul_le_mul_of_nonneg_right (le_of_lt hsyr1) (show 0 ≤ (1 / 2 : ℝ) * ((1 - ε) * Real.log (X : ℝ)) by positivity)
        linarith only [hm_bounds.1, h1εX, this,
          show (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) = syrMu * ((1 / 2 : ℝ) * ((1 - ε) * Real.log (X : ℝ))) by ring]
      exact_mod_cast h1
    set ρ₁ : ℝ := min ((2 / 5 : ℝ) * tvBeta) ((1 - ε) / (8 * Real.log 2))
    set j₀ : ℕ := ⌊ρ₁ * Real.log (X : ℝ)⌋₊ + 1
    set L : ℕ := ⌊1000 * Real.log (Real.log (X : ℝ))⌋₊ + 32
    set δ_lin : ℝ := (1 - c_hi * Real.log (4 / 3 : ℝ)) / 3
    have hX_lin_le1 : (X : ℝ) ^ (-δ_lin) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ X by omega))
        (by dsimp only [δ_lin, c_hi]; rw [div_mul_cancel₀ _ (ne_of_gt hlog43_pos)]; linarith)
    set a_III : ℝ := (Real.log (X : ℝ) - Real.log B_hi + (m : ℝ) * Real.log 3) / Real.log 2 - 1 - (L : ℝ) * (Real.log 3 / Real.log 2)
    set b_III : ℝ := (Real.log (X : ℝ) - Real.log B_lo + (m : ℝ) * Real.log 3 + 1) / Real.log 2
    -- 1. Linearization bad event:
    have hbad_lin := hlin hX2 hm_bounds.2 (m₀ := 0) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
    rw [Nat.cast_one] at hbad_lin
    -- 2. Regime I (`j ≤ j₀`):
    have hbd_I := hRegI hLI (lt_of_lt_of_le hBlo_pos hBlo_hi) hBhi_le
    -- 3. Regime II (`j₀ < j ≤ m - L`):
    have hbd_II : probDyadicOddMod3 X 0 0 (fun N =>
          ∃ j ∈ Finset.Ioc j₀ (m - L),
            ((m - j : ℕ) : ℝ) / 5 < |((syracuseVals (m - j) (syracuseIter j N)).sum : ℝ) - 2 * ((m - j : ℕ) : ℝ)|) ≤
        (c_hi + 1) * K_II * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
      have hun := probDyadicOddMod3_exists_le_sum (X := X) (m₀ := 0) (Z₀ := 0) (Finset.Ioc j₀ (m - L))
        (fun j N => ((m - j : ℕ) : ℝ) / 5 < |((syracuseVals (m - j) (syracuseIter j N)).sum : ℝ) - 2 * ((m - j : ℕ) : ℝ)|)
      have hper : ∀ j ∈ Finset.Ioc j₀ (m - L),
          probDyadicOddMod3 X 0 0 (fun N =>
            ((m - j : ℕ) : ℝ) / 5 < |((syracuseVals (m - j) (syracuseIter j N)).sum : ℝ) - 2 * ((m - j : ℕ) : ℝ)|) ≤
          K_II * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        intro j hj; rcases Finset.mem_Ioc.mp hj with ⟨hgt, hle⟩
        exact hRegII hLII hm_bd hgt (by omega)
      have hsum : ∑ j ∈ Finset.Ioc j₀ (m - L), probDyadicOddMod3 X 0 0 (fun N =>
            ((m - j : ℕ) : ℝ) / 5 < |((syracuseVals (m - j) (syracuseIter j N)).sum : ℝ) - 2 * ((m - j : ℕ) : ℝ)|) ≤
          ((Finset.Ioc j₀ (m - L)).card : ℝ) * (K_II * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by
        calc _ ≤ ∑ _j ∈ Finset.Ioc j₀ (m - L), K_II * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := Finset.sum_le_sum hper
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.Ioc j₀ (m - L)).card : ℝ) ≤ (c_hi + 1) * Real.log (X : ℝ) := by
        have h1 : (Finset.Ioc j₀ (m - L)).card ≤ m := by rw [Nat.card_Ioc]; omega
        have h2 : (m : ℝ) ≤ c_hi * Real.log (X : ℝ) := le_trans (Nat.cast_le.mpr hm_bounds.2) (Nat.floor_le (by positivity))
        have h3 : ((Finset.Ioc j₀ (m - L)).card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
        linarith only [h2, h3, hlogX_pos]
      have hrpow_mul : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
        calc Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
            = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by rw [Real.rpow_one]
          _ = (Real.log (X : ℝ)) ^ ((1 : ℝ) + -(2 : ℝ)) := (Real.rpow_add hlogX_pos _ _).symm
          _ = (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ K_II * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
      calc _ ≤ _ := le_trans hun (le_trans hsum hmul)
        _ = (c_hi + 1) * K_II * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by ring
        _ = (c_hi + 1) * K_II * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by rw [hrpow_mul]
    -- 4. Regime III (`m - L < j < m`): `S_m(N) ∈ [a_III, b_III]`!
    have hbd_III : probDyadicOddMod3 X 0 0 (fun N =>
          a_III ≤ ((syracuseVals m N).sum : ℝ) ∧ ((syracuseVals m N).sum : ℝ) ≤ b_III) ≤
        K_tv1 * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) +
        (C_int * 2100 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
          Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have htv := htv1 hX2 hm_bounds.2 (m₀ := 0) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
        (fun S => a_III ≤ (S : ℝ) ∧ (S : ℝ) ≤ b_III)
      rw [Nat.cast_one] at htv
      obtain ⟨hlog2_gt, _, hlog3_lt⟩ := log2_and_log43_bounds_clt
      have hab : a_III ≤ b_III := by
        dsimp only [a_III, b_III]
        have h1 : Real.log B_lo ≤ Real.log B_hi := Real.log_le_log hBlo_pos hBlo_hi
        have h2 : (Real.log (X : ℝ) - Real.log B_hi + (m : ℝ) * Real.log 3) / Real.log 2 ≤
            (Real.log (X : ℝ) - Real.log B_lo + (m : ℝ) * Real.log 3 + 1) / Real.log 2 :=
          div_le_div_of_nonneg_right (by linarith only [h1]) (le_of_lt hlog2_pos)
        have h3 : 0 ≤ (L : ℝ) * (Real.log 3 / Real.log 2) := by positivity
        linarith only [h2, h3]
      have hwidth : b_III - a_III + 1 ≤ 2100 * Real.log (Real.log (X : ℝ)) := by
        have hdiff : b_III - a_III = (Real.log B_hi - Real.log B_lo + 1) / Real.log 2 + 1 + (L : ℝ) * (Real.log 3 / Real.log 2) := by
          dsimp only [a_III, b_III]; field_simp [ne_of_gt hlog2_pos]; ring
        have hinv2 : (Real.log B_hi - Real.log B_lo + 1) / Real.log 2 ≤ 4 := by
          rw [div_le_iff₀ hlog2_pos]; linarith only [hBgap, hlog2_gt]
        have hrat32 : Real.log 3 / Real.log 2 ≤ 2 := (div_le_iff₀ hlog2_pos).mpr (le_of_lt hlog3_lt)
        have hL_le : (L : ℝ) ≤ 1032 * Real.log (Real.log (X : ℝ)) := by
          have hcast : (L : ℝ) = (⌊1000 * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) + 32 := by push_cast [L]; rfl
          have hfl := Nat.floor_le (by positivity : 0 ≤ 1000 * Real.log (Real.log (X : ℝ)))
          linarith only [hcast, hfl, hloglog_ge]
        have hmL := mul_le_mul_of_nonneg_left hrat32 (Nat.cast_nonneg (α := ℝ) L)
        linarith only [hdiff, hinv2, hL_le, hmL, hloglog_ge]
      have hi := hint hm1 a_III b_III hab
      have hrtm_ge : Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_mul (by have := syrMu_pos; positivity)]
        exact Real.sqrt_le_sqrt (by linarith only [hm_bounds.1,
          show (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) = ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.log (X : ℝ) by ring])
      have hi2 : C_int * (b_III - a_III + 1) / Real.sqrt (m : ℝ) ≤
          (C_int * 2100 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
            Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
        have h1 : C_int * (b_III - a_III + 1) / Real.sqrt (m : ℝ) ≤
            C_int * (2100 * Real.log (Real.log (X : ℝ))) /
              (Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hwidth (le_of_lt hCint_pos))
            (by have := syrMu_pos; positivity) hrtm_ge
        have hrew : C_int * (2100 * Real.log (Real.log (X : ℝ))) /
            (Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ))) =
            (C_int * 2100 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
              Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < (1 / 2 : ℝ) * syrMu * (1 - ε) by have := syrMu_pos; positivity)),
            ne_of_gt hrtX_pos]
        linarith only [h1, hrew]
      linarith only [(abs_le.mp htv).2, hi, hi2]
    -- 5. Deterministic pointwise union covering all 4 events!
    have hcov : probDyadicOddMod3 X 0 0 (fun N => (∃ j ≤ m, (syracuseIter j N : ℝ) ≤ B_hi) ∧ B_lo < (syracuseIter m N : ℝ)) ≤
        probDyadicOddMod3 X 0 0 (fun N => ∃ j ≤ m, (X : ℝ) ^ (-δ_lin) <
          Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) +
        probDyadicOddMod3 X 0 0 (fun N => ∃ j ≤ j₀, (syracuseIter j N : ℝ) ≤ B_hi) +
        probDyadicOddMod3 X 0 0 (fun N => ∃ j ∈ Finset.Ioc j₀ (m - L),
          ((m - j : ℕ) : ℝ) / 5 < |((syracuseVals (m - j) (syracuseIter j N)).sum : ℝ) - 2 * ((m - j : ℕ) : ℝ)|) +
        probDyadicOddMod3 X 0 0 (fun N => a_III ≤ ((syracuseVals m N).sum : ℝ) ∧ ((syracuseVals m N).sum : ℝ) ≤ b_III) := by
      have h12 : probDyadicOddMod3 X 0 0 (fun N => (∃ j ≤ m, (syracuseIter j N : ℝ) ≤ B_hi) ∧ B_lo < (syracuseIter m N : ℝ)) ≤
          probDyadicOddMod3 X 0 0 (fun N => (∃ j ≤ m, (X : ℝ) ^ (-δ_lin) <
            Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ∨
            (∃ j ≤ j₀, (syracuseIter j N : ℝ) ≤ B_hi)) +
          probDyadicOddMod3 X 0 0 (fun N => (∃ j ∈ Finset.Ioc j₀ (m - L),
            ((m - j : ℕ) : ℝ) / 5 < |((syracuseVals (m - j) (syracuseIter j N)).sum : ℝ) - 2 * ((m - j : ℕ) : ℝ)|) ∨
            (a_III ≤ ((syracuseVals m N).sum : ℝ) ∧ ((syracuseVals m N).sum : ℝ) ≤ b_III)) := by
        apply probDyadicOddMod3_le_add; intro N hN ⟨⟨j, hjm, hjB⟩, hmB⟩
        by_cases hbad : ∃ k ≤ m, (X : ℝ) ^ (-δ_lin) <
            Real.log (syracuseIter k N : ℝ) - (Real.log (N : ℝ) + (k : ℝ) * Real.log 3 - ((syracuseVals k N).sum : ℝ) * Real.log 2)
        · exact Or.inl (Or.inl hbad)
        · by_cases hI : j ≤ j₀
          · exact Or.inl (Or.inr ⟨j, hI, hjB⟩)
          · push Not at hbad
            have hoddN : Odd N := (Finset.mem_filter.mp hN).2.1
            have hN_gt : (X : ℝ) / 2 < (N : ℝ) := by
              have hgt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
              have : X < 2 * N := by omega
              have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
              linarith only [hR]
            have hN_le : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).2
            have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
            have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hN_pos hN_le
            have hlogN_ge : Real.log (X : ℝ) - Real.log 2 < Real.log (N : ℝ) := by
              have h1 := Real.log_lt_log (by positivity) hN_gt; rwa [Real.log_div (by positivity) (by norm_num)] at h1
            have hlin_j := log_syracuseIter_ge_linear (k := j) hoddN
            have hlogj : Real.log (syracuseIter j N : ℝ) ≤ Real.log B_hi :=
              Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos_of_odd hoddN)) hjB
            have hlogm : Real.log B_lo < Real.log (syracuseIter m N : ℝ) := Real.log_lt_log hBlo_pos hmB
            have hap_m : Real.log (syracuseIter m N : ℝ) -
                (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2) ≤ 1 :=
              le_trans (hbad m le_rfl) hX_lin_le1
            by_cases hII : j ≤ m - L
            · refine Or.inr (Or.inl ⟨j, Finset.mem_Ioc.mpr ⟨not_le.mp hI, hII⟩, ?_⟩)
              set d := m - j
              have hadd_m : j + d = m := by omega
              have hS_add : (syracuseVals m N).sum = (syracuseVals j N).sum + (syracuseVals d (syracuseIter j N)).sum := by
                rw [← hadd_m, syracuseVals_sum_add]
              have hS_addR : ((syracuseVals m N).sum : ℝ) = ((syracuseVals j N).sum : ℝ) + ((syracuseVals d (syracuseIter j N)).sum : ℝ) := by
                exact_mod_cast hS_add
              have hm_R : (m : ℝ) = (j : ℝ) + (d : ℝ) := by exact_mod_cast hadd_m.symm
              have hmul43 : (d : ℝ) * Real.log (4 / 3 : ℝ) = 2 * (d : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3 := by
                rw [log_four_thirds_eq_two_log2_sub_log3]; ring
              rw [hm_R, hS_addR] at hap_m
              have hΔ_gt : (d : ℝ) * Real.log (4 / 3 : ℝ) - 2 < (2 * (d : ℝ) - ((syracuseVals d (syracuseIter j N)).sum : ℝ)) * Real.log 2 := by
                linarith only [hlin_j, hlogj, hlogm, hap_m, hBgap, hmul43,
                  show ((j : ℝ) + (d : ℝ)) * Real.log 3 = (j : ℝ) * Real.log 3 + (d : ℝ) * Real.log 3 by ring,
                  show (((syracuseVals j N).sum : ℝ) + ((syracuseVals d (syracuseIter j N)).sum : ℝ)) * Real.log 2 =
                    ((syracuseVals j N).sum : ℝ) * Real.log 2 + ((syracuseVals d (syracuseIter j N)).sum : ℝ) * Real.log 2 by ring,
                  show (2 * (d : ℝ) - ((syracuseVals d (syracuseIter j N)).sum : ℝ)) * Real.log 2 =
                    2 * (d : ℝ) * Real.log 2 - ((syracuseVals d (syracuseIter j N)).sum : ℝ) * Real.log 2 by ring]
              obtain ⟨hlog2_gt, hlog2_lt, _⟩ := log2_and_log43_bounds_clt
              have hd32 : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 32 ≤ d by omega)
              have h1 : (d : ℝ) / 5 * Real.log 2 < (d : ℝ) * Real.log (4 / 3 : ℝ) - 2 := by
                have hm1 := mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt) (Nat.cast_nonneg (α := ℝ) d)
                nlinarith only [hm1, hd32, hlog2_gt]
              have h2 : (d : ℝ) / 5 < 2 * (d : ℝ) - ((syracuseVals d (syracuseIter j N)).sum : ℝ) :=
                lt_of_mul_lt_mul_right (by linarith only [h1, hΔ_gt]) (le_of_lt hlog2_pos)
              linarith only [h2, neg_le_abs (((syracuseVals d (syracuseIter j N)).sum : ℝ) - 2 * (d : ℝ))]
            · -- Regime III: `m - L < j ≤ m`!
              refine Or.inr (Or.inr ⟨?_, ?_⟩)
              · have hSj_le : ((syracuseVals j N).sum : ℝ) ≤ ((syracuseVals m N).sum : ℝ) := by
                  have hnat : (syracuseVals j N).sum ≤ (syracuseVals m N).sum := by
                    rw [show m = j + (m - j) by omega, syracuseVals_sum_add]; exact Nat.le_add_right _ _
                  exact_mod_cast hnat
                have hj_ge : (m : ℝ) - (L : ℝ) ≤ (j : ℝ) := by
                  have : m ≤ j + L := by omega
                  have hR : (m : ℝ) ≤ (j : ℝ) + (L : ℝ) := by exact_mod_cast this
                  linarith only [hR]
                have hm3 := mul_le_mul_of_nonneg_right hj_ge (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
                have hS_mul : Real.log (X : ℝ) - Real.log 2 - Real.log B_hi + ((m : ℝ) - (L : ℝ)) * Real.log 3 ≤
                    ((syracuseVals m N).sum : ℝ) * Real.log 2 := by
                  have hmul2 := mul_le_mul_of_nonneg_right hSj_le (le_of_lt hlog2_pos)
                  linarith only [hlin_j, hlogj, hlogN_ge, hm3, hmul2]
                dsimp only [a_III]
                rw [← mul_le_mul_iff_right₀ hlog2_pos]
                have hrew : ((Real.log (X : ℝ) - Real.log B_hi + (m : ℝ) * Real.log 3) / Real.log 2 - 1 - (L : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 =
                    Real.log (X : ℝ) - Real.log 2 - Real.log B_hi + ((m : ℝ) - (L : ℝ)) * Real.log 3 := by
                  field_simp [ne_of_gt hlog2_pos]; ring
                linarith only [hS_mul, hrew]
              · dsimp only [b_III]; rw [le_div_iff₀ hlog2_pos]
                linarith only [hlogm, hap_m, hlogN_le]
      have ha := probDyadicOddMod3_le_add (X := X) (m₀ := 0) (Z₀ := 0) (fun _ _ h => h)
        (P := fun N => (∃ j ≤ m, (X : ℝ) ^ (-δ_lin) <
            Real.log (syracuseIter j N : ℝ) - (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) ∨
            (∃ j ≤ j₀, (syracuseIter j N : ℝ) ≤ B_hi))
      have hb := probDyadicOddMod3_le_add (X := X) (m₀ := 0) (Z₀ := 0) (fun _ _ h => h)
        (P := fun N => (∃ j ∈ Finset.Ioc j₀ (m - L),
            ((m - j : ℕ) : ℝ) / 5 < |((syracuseVals (m - j) (syracuseIter j N)).sum : ℝ) - 2 * ((m - j : ℕ) : ℝ)|) ∨
            (a_III ≤ ((syracuseVals m N).sum : ℝ) ∧ ((syracuseVals m N).sum : ℝ) ≤ b_III))
      linarith only [h12, ha, hb]
    have hK_ge : K_big ≤ K_gap := le_max_right _ _
    have hfin := mul_le_mul_of_nonneg_right hK_ge (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    have h1 := mul_le_mul_of_nonneg_left hinv_le_rate (show 0 ≤ K_lin + K_I + (c_hi + 1) * K_II + K_tv1 by positivity)
    dsimp only [K_big] at hfin
    linarith only [hcov, hbad_lin, hbd_I, hbd_II, hbd_III, h1, hfin,
      show (K_lin + K_I + (c_hi + 1) * K_II + K_tv1) * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) =
        K_lin * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) + K_I * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) +
        (c_hi + 1) * K_II * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) + K_tv1 * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) by ring,
      show (K_lin + K_I + (c_hi + 1) * K_II + K_tv1 + C_int * 2100 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
        (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        (K_lin + K_I + (c_hi + 1) * K_II + K_tv1) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) +
        C_int * 2100 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring,
      show K_gap * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
        K_gap * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring]
  · -- Small `X` (`log X < L_min`): trivial `1 ≤ (√L_min / log log 4) * log log X / √(log X)`.
    have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) *
        Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt L_min := Real.sqrt_le_sqrt (le_of_lt hlt)
      have hrat : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ)) :=
        (one_le_div hll4_pos).mpr hllX_ge4
      have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg L_min)
      linarith only [hrt, hm,
        show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) =
          Real.sqrt L_min * (Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ))) by ring]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) K_big)
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    linarith [probDyadicOddMod3_le_one X 0 0 (fun N =>
      (∃ j ≤ m, (syracuseIter j N : ℝ) ≤ B_hi) ∧ B_lo < (syracuseIter m N : ℝ)),
      show K_gap * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
        K_gap * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring,
      show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]

/-- Exact variance-scaling identity linking `syrSigma` to `√(2 * syrMu) * log 2 / log(4/3)`. -/
private theorem syrSigma_mul_sqrt_mul_log43 {x : ℝ} (hx : 0 ≤ x) :
    syrSigma * Real.sqrt x * Real.log (4 / 3 : ℝ) =
      Real.sqrt (2 * (syrMu * x)) * Real.log 2 := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have hrt43_pos : 0 < Real.sqrt (Real.log (4 / 3 : ℝ)) := Real.sqrt_pos.mpr hlog43_pos
  unfold syrSigma syrMu
  have h1 : Real.sqrt (2 * (1 / Real.log (4 / 3 : ℝ) * x)) =
      Real.sqrt 2 * Real.sqrt x / Real.sqrt (Real.log (4 / 3 : ℝ)) := by
    rw [show 2 * (1 / Real.log (4 / 3 : ℝ) * x) = (2 * x) / Real.log (4 / 3 : ℝ) by ring,
      Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  rw [h1]
  field_simp [ne_of_gt hlog43_pos, ne_of_gt hrt43_pos]

/-- Factored endpoint sandwich on any dyadic interval `X / 2 < N ≤ X`:
converts `(syracuseIter m N : ℝ) ≤ exp(s) * N^ε` into normalized log-orbit thresholds `u_lo, u_hi`
within `O((log log X) / √(log X))` of `t`! Reused identically for `dyadicOddMod3` and `dyadicAP`. -/
private theorem syr_endpoint_u_bounds {ε C_s C_off : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) (hCoff : 0 ≤ C_off) :
    let c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
    ∃ (L_u K_u : ℝ), 400 ≤ L_u ∧ 0 < K_u ∧
      ∀ {X m : ℕ} {t s : ℝ}, L_u ≤ Real.log (X : ℝ) →
        |t| ≤ 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) →
        |s| ≤ C_s * Real.log (Real.log (X : ℝ)) →
        |(m : ℝ) - (syrMu * (1 - ε) * Real.log (X : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)))| ≤ C_off →
        1 ≤ m ∧ m ≤ ⌊c_hi * Real.log ((X / 2 : ℕ) : ℝ)⌋₊ ∧
        (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) ≤ (m : ℝ) ∧
        ∃ u_lo u_hi : ℝ,
          |u_lo - t| ≤ K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) ∧
          |u_hi - t| ≤ K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) ∧
          (∀ N : ℕ, X / 2 < N → N ≤ X → Odd N →
            ((Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
              (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ u_lo →
              (syracuseIter m N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∧
            ((syracuseIter m N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε →
              (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
                (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ u_hi)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h1ε : 0 < 1 - ε := by linarith
  have hsyr_pos : 0 < syrMu := syrMu_pos
  have hsig_pos : 0 < syrSigma := syrSigma_pos
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  set C_m : ℝ := 4 * syrSigma * Real.sqrt (1 - ε)
  obtain ⟨L_rt, _, hbd_rt⟩ := sqrt_mul_log_le_mul_clt
    (c := min (ε / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ))) ((1 - ε) / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ))))
    (lt_min (by positivity) (by positivity))
  set L_u : ℝ := max L_rt (max 400 (max (16 * (C_off + 10) / ε) (16 * (C_off + 10) / (1 - ε))))
  set K_u : ℝ := (16 * syrSigma * Real.sqrt (1 - ε) + 4 * C_off) / ((1 / 2 : ℝ) * syrMu * (1 - ε)) +
    (C_off + C_s + 2) / (Real.sqrt (syrMu * (1 - ε)) * Real.log 2)
  refine ⟨L_u, K_u, le_trans (le_max_left _ _) (le_max_right _ _), by positivity, ?_⟩
  intro X m t s hlogX_ge ht_bd hs_bd hm_bd
  have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
    have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
    have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
  have hLrt : L_rt ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
  have hX_ge8 : 8 ≤ X := by
    by_contra hlt; push Not at hlt
    have h1 : Real.log (X : ℝ) ≤ Real.log 8 := by
      rcases eq_or_lt_of_le (Nat.zero_le X) with rfl | hpos
      · simp; positivity
      · exact Real.log_le_log (Nat.cast_pos.mpr hpos) (by exact_mod_cast (show X ≤ 8 by omega))
    have h2 : Real.log 8 < 10 := by
      have := Real.log_lt_log (by norm_num : (0 : ℝ) < 8) (show (8 : ℝ) < Real.exp 10 by
        have := Real.add_one_le_exp (10 : ℝ); linarith)
      rwa [Real.log_exp] at this
    linarith
  set W : ℝ := Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have htsig_bd : |t| * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) ≤ C_m * W := by
    rw [Real.sqrt_mul (le_of_lt h1ε)]
    have h1 := mul_le_mul_of_nonneg_right ht_bd (show 0 ≤ syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) by positivity)
    have h2 : Real.sqrt (Real.log (Real.log (X : ℝ))) * Real.sqrt (Real.log (X : ℝ)) = W := by
      dsimp only [W]; rw [← Real.sqrt_mul (by linarith), mul_comm]
    have hrew : 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) =
        C_m * W := by dsimp only [C_m]; rw [← h2]; ring
    linarith only [h1, hrew,
      show |t| * syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) =
        |t| * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) by ring]
  have hm_M0 : |(m : ℝ) - syrMu * (1 - ε) * Real.log (X : ℝ)| ≤ C_m * W + C_off := by
    have h1 : |t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))| =
        |t| * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos hsig_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
    have htri := abs_sub_le (m : ℝ)
      (syrMu * (1 - ε) * Real.log (X : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)))
      (syrMu * (1 - ε) * Real.log (X : ℝ))
    have hsub : syrMu * (1 - ε) * Real.log (X : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) -
        syrMu * (1 - ε) * Real.log (X : ℝ) = t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) := by ring
    rw [hsub, h1] at htri
    linarith only [htri, hm_bd, htsig_bd]
  have hCmW_e : C_m * W * Real.log (4 / 3 : ℝ) ≤ (ε / 4) * Real.log (X : ℝ) := by
    have h1 := le_trans (hbd_rt (Real.log (X : ℝ)) hLrt) (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (C_m + 1) * Real.log (4 / 3 : ℝ) by positivity)
    have hrew : (C_m + 1) * Real.log (4 / 3 : ℝ) * (ε / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
        (ε / 4) * Real.log (X : ℝ) := by field_simp [show C_m + 1 ≠ 0 by positivity, ne_of_gt hlog43_pos]
    have hnn : 0 ≤ Real.log (4 / 3 : ℝ) * W := by positivity
    linarith only [h2, hrew, hnn,
      show (C_m + 1) * Real.log (4 / 3 : ℝ) * W = C_m * W * Real.log (4 / 3 : ℝ) + Real.log (4 / 3 : ℝ) * W by ring]
  have hCmW_1e : C_m * W * Real.log (4 / 3 : ℝ) ≤ ((1 - ε) / 4) * Real.log (X : ℝ) := by
    have h1 := le_trans (hbd_rt (Real.log (X : ℝ)) hLrt) (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (C_m + 1) * Real.log (4 / 3 : ℝ) by positivity)
    have hrew : (C_m + 1) * Real.log (4 / 3 : ℝ) * ((1 - ε) / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
        ((1 - ε) / 4) * Real.log (X : ℝ) := by field_simp [show C_m + 1 ≠ 0 by positivity, ne_of_gt hlog43_pos]
    have hnn : 0 ≤ Real.log (4 / 3 : ℝ) * W := by positivity
    linarith only [h2, hrew, hnn,
      show (C_m + 1) * Real.log (4 / 3 : ℝ) * W = C_m * W * Real.log (4 / 3 : ℝ) + Real.log (4 / 3 : ℝ) * W by ring]
  have hCoff_e : C_off + 10 ≤ (ε / 16) * Real.log (X : ℝ) := by
    have h1 : 16 * (C_off + 10) / ε ≤ Real.log (X : ℝ) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |> fun h => le_trans h hlogX_ge
    have := (div_le_iff₀ hε0).mp h1; linarith
  have hCoff_1e : C_off + 10 ≤ ((1 - ε) / 16) * Real.log (X : ℝ) := by
    have h1 : 16 * (C_off + 10) / (1 - ε) ≤ Real.log (X : ℝ) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |> fun h => le_trans h hlogX_ge
    have := (div_le_iff₀ h1ε).mp h1; linarith
  have hsyr_mul : syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε) * Real.log (X : ℝ) := by
    unfold syrMu; field_simp [ne_of_gt hlog43_pos]
  have hlt43 := log_four_thirds_lt_one_clt
  have hm_lo : (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) ≤ (m : ℝ) := by
    rw [← mul_le_mul_iff_right₀ hlog43_pos]
    have hm1 := mul_le_mul_of_nonneg_right (show syrMu * (1 - ε) * Real.log (X : ℝ) - C_m * W - C_off ≤ (m : ℝ) by
      linarith only [(abs_le.mp hm_M0).1]) (le_of_lt hlog43_pos)
    have hC1 : C_off * Real.log (4 / 3 : ℝ) ≤ C_off := by nlinarith only [hCoff, hlt43]
    linarith only [hm1, hsyr_mul, hCmW_1e, hCoff_1e, hC1, mul_pos h1ε hlogX_pos,
      show (syrMu * (1 - ε) * Real.log (X : ℝ) - C_m * W - C_off) * Real.log (4 / 3 : ℝ) =
        syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) - C_m * W * Real.log (4 / 3 : ℝ) - C_off * Real.log (4 / 3 : ℝ) by ring,
      show (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) =
        (1 / 2 : ℝ) * (syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ)) by ring]
  have hm1 : 1 ≤ m := by
    have hsyr1 : 1 < syrMu := by unfold syrMu; rw [one_lt_div hlog43_pos]; exact hlt43
    have h1 := mul_le_mul_of_nonneg_right (le_of_lt hsyr1) (show 0 ≤ (1 / 2 : ℝ) * ((1 - ε) * Real.log (X : ℝ)) by positivity)
    have hR : (1 : ℝ) ≤ (m : ℝ) := by
      linarith only [hm_lo, h1, hCoff_1e, hCoff,
        show (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) = syrMu * ((1 / 2 : ℝ) * ((1 - ε) * Real.log (X : ℝ))) by ring]
    exact_mod_cast hR
  have hm_hi : m ≤ ⌊c_hi * Real.log ((X / 2 : ℕ) : ℝ)⌋₊ := by
    apply Nat.le_floor; dsimp only [c_hi]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog43_pos]
    have hlogX2 : Real.log (X : ℝ) - 2 ≤ Real.log ((X / 2 : ℕ) : ℝ) := by
      have hge : (X : ℝ) / 4 ≤ ((X / 2 : ℕ) : ℝ) := by
        have : X ≤ 4 * (X / 2) := by omega
        have hR : (X : ℝ) ≤ 4 * ((X / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have h1 := Real.log_le_log (by positivity) hge
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have hlog4 : Real.log 4 ≤ 2 := by
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ Real.exp 2 by
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [Real.exp_one_gt_d9, h2])
        rwa [Real.log_exp] at this
      linarith only [h1, hlog4]
    have hm1 := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ syrMu * (1 - ε) * Real.log (X : ℝ) + C_m * W + C_off by
      linarith only [(abs_le.mp hm_M0).2]) (le_of_lt hlog43_pos)
    have hC1 : C_off * Real.log (4 / 3 : ℝ) ≤ C_off := by nlinarith only [hCoff, hlt43]
    have h2 := mul_le_mul_of_nonneg_left hlogX2 (show 0 ≤ 1 - ε / 2 by linarith)
    linarith only [hm1, hsyr_mul, hCmW_e, hCoff_e, hC1, h2, hε0, hlogX_pos, mul_pos hε0 hlogX_pos,
      show (syrMu * (1 - ε) * Real.log (X : ℝ) + C_m * W + C_off) * Real.log (4 / 3 : ℝ) =
        syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) + C_m * W * Real.log (4 / 3 : ℝ) + C_off * Real.log (4 / 3 : ℝ) by ring,
      show (1 - ε / 2) * (Real.log (X : ℝ) - 2) = (1 - ε) * Real.log (X : ℝ) + (ε / 2) * Real.log (X : ℝ) - 2 + ε by ring]
  -- Define `u_lo` and `u_hi` and prove `|u - t| ≤ K_u * log log X / √(log X)`!
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hrt2m_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  set u_lo : ℝ := ((m : ℝ) * Real.log (4 / 3 : ℝ) - (1 - ε) * Real.log (X : ℝ) + s) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
  set u_hi : ℝ := ((m : ℝ) * Real.log (4 / 3 : ℝ) - (1 - ε) * Real.log (X : ℝ) + s + Real.log 2) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
  have hu_bound : ∀ δ : ℝ, |δ| ≤ 1 →
      |(((m : ℝ) * Real.log (4 / 3 : ℝ) - (1 - ε) * Real.log (X : ℝ) + s + δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)) - t| ≤
        K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
    intro δ hδ
    set M₀ : ℝ := syrMu * (1 - ε) * Real.log (X : ℝ)
    have hM0_pos : 0 < M₀ := by positivity
    set T_X : ℝ := M₀ + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))
    have hnum_id : (m : ℝ) * Real.log (4 / 3 : ℝ) - (1 - ε) * Real.log (X : ℝ) - t * Real.sqrt (2 * (m : ℝ)) * Real.log 2 =
        t * (Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))) * Real.log 2 + ((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ) := by
      have hid := syrSigma_mul_sqrt_mul_log43 (show 0 ≤ (1 - ε) * Real.log (X : ℝ) by positivity)
      have hM0_eq : syrMu * ((1 - ε) * Real.log (X : ℝ)) = M₀ := by dsimp only [M₀]; ring
      rw [hM0_eq] at hid
      dsimp only [T_X]
      have h1 : (M₀ + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) =
          (1 - ε) * Real.log (X : ℝ) + t * Real.sqrt (2 * M₀) * Real.log 2 := by
        calc (M₀ + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ)
            = M₀ * Real.log (4 / 3 : ℝ) + t * (syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) * Real.log (4 / 3 : ℝ)) := by ring
          _ = (1 - ε) * Real.log (X : ℝ) + t * Real.sqrt (2 * M₀) * Real.log 2 := by rw [hid]; dsimp only [M₀]; rw [hsyr_mul]; ring
      linarith only [h1, show ((m : ℝ) - (M₀ + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)))) * Real.log (4 / 3 : ℝ) =
        (m : ℝ) * Real.log (4 / 3 : ℝ) - (M₀ + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) by ring]
    have hsplit : (((m : ℝ) * Real.log (4 / 3 : ℝ) - (1 - ε) * Real.log (X : ℝ) + s + δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)) - t =
        t * ((Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))) / Real.sqrt (2 * (m : ℝ))) +
        (((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ) + s + δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2) := by
      field_simp [ne_of_gt hrt2m_pos, ne_of_gt hlog2_pos]
      linarith only [hnum_id,
        show t * (Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))) * Real.log 2 =
          t * Real.sqrt (2 * M₀) * Real.log 2 - t * Real.sqrt (2 * (m : ℝ)) * Real.log 2 by ring]
    rw [hsplit]
    -- Bound Term 1: `|t * ((√(2 M₀) - √(2 m)) / √(2 m))|`
    have hterm1 : |t * ((Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))) / Real.sqrt (2 * (m : ℝ)))| ≤
        ((16 * syrSigma * Real.sqrt (1 - ε) + 4 * C_off) / ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
          Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [abs_mul, abs_div, abs_of_pos hrt2m_pos]
      have hconj : |Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))| / Real.sqrt (2 * (m : ℝ)) ≤ |(m : ℝ) - M₀| / (m : ℝ) := by
        have hsum_pos : 0 < Real.sqrt (2 * M₀) + Real.sqrt (2 * (m : ℝ)) := by positivity
        have hdiff_sq : (Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))) * (Real.sqrt (2 * M₀) + Real.sqrt (2 * (m : ℝ))) =
            2 * (M₀ - (m : ℝ)) := by
          have h1 := Real.sq_sqrt (show 0 ≤ 2 * M₀ by positivity)
          have h2 := Real.sq_sqrt (show 0 ≤ 2 * (m : ℝ) by positivity)
          linarith only [h1, h2, show (Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))) * (Real.sqrt (2 * M₀) + Real.sqrt (2 * (m : ℝ))) =
            Real.sqrt (2 * M₀) ^ 2 - Real.sqrt (2 * (m : ℝ)) ^ 2 by ring]
        have heq_abs : |Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))| = 2 * |(m : ℝ) - M₀| / (Real.sqrt (2 * M₀) + Real.sqrt (2 * (m : ℝ))) := by
          rw [eq_div_iff (ne_of_gt hsum_pos), ← abs_of_pos hsum_pos, ← abs_mul, hdiff_sq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
        rw [heq_abs, div_div]
        have hden_ge : 2 * (m : ℝ) ≤ (Real.sqrt (2 * M₀) + Real.sqrt (2 * (m : ℝ))) * Real.sqrt (2 * (m : ℝ)) := by
          have hsq := Real.sq_sqrt (show 0 ≤ 2 * (m : ℝ) by positivity)
          have hnn : 0 ≤ Real.sqrt (2 * M₀) * Real.sqrt (2 * (m : ℝ)) := by positivity
          linarith only [hsq, hnn, show (Real.sqrt (2 * M₀) + Real.sqrt (2 * (m : ℝ))) * Real.sqrt (2 * (m : ℝ)) =
            Real.sqrt (2 * M₀) * Real.sqrt (2 * (m : ℝ)) + Real.sqrt (2 * (m : ℝ)) ^ 2 by ring]
        calc 2 * |(m : ℝ) - M₀| / ((Real.sqrt (2 * M₀) + Real.sqrt (2 * (m : ℝ))) * Real.sqrt (2 * (m : ℝ)))
            ≤ 2 * |(m : ℝ) - M₀| / (2 * (m : ℝ)) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = |(m : ℝ) - M₀| / (m : ℝ) := by field_simp [ne_of_gt hm_pos]
      have hnum_le : |t| * |(m : ℝ) - M₀| ≤ (16 * syrSigma * Real.sqrt (1 - ε) + 4 * C_off) *
          Real.sqrt (Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ)) := by
        have h1 := mul_le_mul ht_bd hm_M0 (abs_nonneg _) (by positivity)
        have hW_eq : Real.sqrt (Real.log (Real.log (X : ℝ))) * W = Real.sqrt (Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ)) := by
          dsimp only [W]; rw [Real.sqrt_mul (le_of_lt hlogX_pos), ← mul_assoc, mul_comm (Real.sqrt (Real.log (Real.log (X : ℝ)))),
            mul_assoc, Real.mul_self_sqrt (by linarith)]
        have hrt_le : Real.sqrt (Real.log (Real.log (X : ℝ))) ≤ Real.sqrt (Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ)) := by
          have hrt1 : Real.sqrt (Real.log (Real.log (X : ℝ))) ≤ Real.log (Real.log (X : ℝ)) := by
            have := Real.sqrt_le_sqrt (show Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log (X : ℝ)) ^ 2 by nlinarith only [hloglog_ge])
            rwa [Real.sqrt_sq (by linarith)] at this
          have hrtX1 : 1 ≤ Real.sqrt (Real.log (X : ℝ)) := by
            have := Real.sqrt_le_sqrt (show (1 : ℝ) ^ 2 ≤ Real.log (X : ℝ) by linarith)
            rwa [Real.sqrt_sq (by norm_num)] at this
          nlinarith only [hrt1, hrtX1, hloglog_ge]
        have hC_mul := mul_le_mul_of_nonneg_left hrt_le (show 0 ≤ 4 * C_off by positivity)
        have hW_mul : 16 * syrSigma * Real.sqrt (1 - ε) * (Real.sqrt (Real.log (Real.log (X : ℝ))) * W) =
            16 * syrSigma * Real.sqrt (1 - ε) * (Real.sqrt (Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ))) := by
          rw [hW_eq]
        dsimp only [C_m] at h1
        linarith only [h1, hW_mul, hC_mul,
          show 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (4 * syrSigma * Real.sqrt (1 - ε) * W + C_off) =
            16 * syrSigma * Real.sqrt (1 - ε) * (Real.sqrt (Real.log (Real.log (X : ℝ))) * W) +
            4 * C_off * Real.sqrt (Real.log (Real.log (X : ℝ))) by ring,
          show (16 * syrSigma * Real.sqrt (1 - ε) + 4 * C_off) * Real.sqrt (Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ)) =
            16 * syrSigma * Real.sqrt (1 - ε) * (Real.sqrt (Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ))) +
            4 * C_off * (Real.sqrt (Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ))) by ring]
      calc |t| * (|Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))| / Real.sqrt (2 * (m : ℝ)))
          ≤ |t| * (|(m : ℝ) - M₀| / (m : ℝ)) := mul_le_mul_of_nonneg_left hconj (abs_nonneg t)
        _ = (|t| * |(m : ℝ) - M₀|) / (m : ℝ) := by ring
        _ ≤ ((16 * syrSigma * Real.sqrt (1 - ε) + 4 * C_off) * Real.sqrt (Real.log (X : ℝ)) * Real.log (Real.log (X : ℝ))) /
            ((1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ)) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hm_lo
        _ = ((16 * syrSigma * Real.sqrt (1 - ε) + 4 * C_off) / ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
            Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
              have hsq := Real.mul_self_sqrt (le_of_lt hlogX_pos)
              have hrtX_ne : Real.sqrt (Real.log (X : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)
              field_simp [ne_of_gt hsyr_pos, ne_of_gt h1ε, hrtX_ne]
              rw [show Real.sqrt (Real.log (X : ℝ)) ^ 2 = Real.log (X : ℝ) from Real.sq_sqrt (le_of_lt hlogX_pos)]
    -- Bound Term 2: `|((m - T_X) log(4/3) + s + δ) / (√(2 m) log 2)|`
    have hterm2 : |(((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ) + s + δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)| ≤
        ((C_off + C_s + 2) / (Real.sqrt (syrMu * (1 - ε)) * Real.log 2)) *
          Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [abs_div, abs_of_pos (mul_pos hrt2m_pos hlog2_pos)]
      have hnum2 : |((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ) + s + δ| ≤ (C_off + C_s + 2) * Real.log (Real.log (X : ℝ)) := by
        have h1 := abs_add_le (((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ) + s) δ
        have h2 := abs_add_le (((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ)) s
        have h3 : |((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ)| ≤ C_off := by
          rw [abs_mul, abs_of_pos hlog43_pos]
          have := mul_le_mul hm_bd (le_of_lt hlt43) (le_of_lt hlog43_pos) hCoff
          linarith only [this]
        have hC_ll : C_off ≤ C_off * Real.log (Real.log (X : ℝ)) := by nlinarith only [hCoff, hloglog_ge]
        linarith only [h1, h2, h3, hs_bd, hδ, hC_ll, hloglog_ge,
          show (C_off + C_s + 2) * Real.log (Real.log (X : ℝ)) =
            C_off * Real.log (Real.log (X : ℝ)) + C_s * Real.log (Real.log (X : ℝ)) + 2 * Real.log (Real.log (X : ℝ)) by ring]
      have hden2 : Real.sqrt (syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ)) * Real.log 2 ≤ Real.sqrt (2 * (m : ℝ)) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hlog2_pos)
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by linarith only [hm_lo])
      calc |((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ) + s + δ| / (Real.sqrt (2 * (m : ℝ)) * Real.log 2)
          ≤ ((C_off + C_s + 2) * Real.log (Real.log (X : ℝ))) /
            (Real.sqrt (syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ)) * Real.log 2) :=
              div_le_div₀ (by positivity) hnum2 (by positivity) hden2
        _ = ((C_off + C_s + 2) / (Real.sqrt (syrMu * (1 - ε)) * Real.log 2)) *
            Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
              field_simp [ne_of_gt (Real.sqrt_pos.mpr (mul_pos hsyr_pos h1ε)),
                ne_of_gt (Real.sqrt_pos.mpr hlogX_pos), ne_of_gt hlog2_pos]
    have htri := abs_add_le
      (t * ((Real.sqrt (2 * M₀) - Real.sqrt (2 * (m : ℝ))) / Real.sqrt (2 * (m : ℝ))))
      ((((m : ℝ) - T_X) * Real.log (4 / 3 : ℝ) + s + δ) / (Real.sqrt (2 * (m : ℝ)) * Real.log 2))
    dsimp only [K_u]
    linarith only [htri, hterm1, hterm2,
      show (((16 * syrSigma * Real.sqrt (1 - ε) + 4 * C_off) / ((1 / 2 : ℝ) * syrMu * (1 - ε))) +
        ((C_off + C_s + 2) / (Real.sqrt (syrMu * (1 - ε)) * Real.log 2))) *
          Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
        ((16 * syrSigma * Real.sqrt (1 - ε) + 4 * C_off) / ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
          Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
        ((C_off + C_s + 2) / (Real.sqrt (syrMu * (1 - ε)) * Real.log 2)) *
          Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
  have hlog2_lt1 : Real.log 2 < 1 := by
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
    rwa [Real.log_exp] at this
  refine ⟨hm1, hm_hi, hm_lo, u_lo, u_hi, ?_, ?_, fun N hN_lo hN_hi hoddN => ⟨?_, ?_⟩⟩
  · simpa only [add_zero] using hu_bound 0 (by simp)
  · exact hu_bound (Real.log 2) (by rw [abs_of_pos hlog2_pos]; exact le_of_lt hlog2_lt1)
  · intro hP
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hN_pos (Nat.cast_le.mpr hN_hi)
    have hP' := (div_le_iff₀ (show 0 < Real.sqrt (2 * (m : ℝ)) * Real.log 2 by positivity)).mp hP
    have hu_eq : u_lo * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) = (m : ℝ) * Real.log (4 / 3 : ℝ) - (1 - ε) * Real.log (X : ℝ) + s := by
      dsimp only [u_lo]; rw [div_mul_cancel₀ _ (by positivity)]
    rw [hu_eq] at hP'
    have hlog_le : Real.log (syracuseIter m N : ℝ) ≤ s + ε * Real.log (N : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hlogN_le (le_of_lt h1ε)
      linarith only [hP', hm1, show (1 - ε) * Real.log (N : ℝ) = Real.log (N : ℝ) - ε * Real.log (N : ℝ) by ring]
    rw [← Real.log_le_log_iff (Nat.cast_pos.mpr (syracuseIter_pos_of_odd hoddN)) (by positivity),
      Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity), Real.log_exp, Real.log_rpow hN_pos]
    exact hlog_le
  · intro hS
    have hN_gt : (X : ℝ) / 2 < (N : ℝ) := by
      have : X < 2 * N := by omega
      have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
      linarith only [hR]
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
    have hlogN_ge : Real.log (X : ℝ) - Real.log 2 < Real.log (N : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hN_gt; rwa [Real.log_div (by positivity) (by norm_num)] at h1
    have hlog_le : Real.log (syracuseIter m N : ℝ) ≤ s + ε * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos_of_odd hoddN)) hS
      rwa [Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity), Real.log_exp, Real.log_rpow hN_pos] at h1
    rw [div_le_iff₀ (show 0 < Real.sqrt (2 * (m : ℝ)) * Real.log 2 by positivity)]
    have hu_eq : u_hi * (Real.sqrt (2 * (m : ℝ)) * Real.log 2) =
        (m : ℝ) * Real.log (4 / 3 : ℝ) - (1 - ε) * Real.log (X : ℝ) + s + Real.log 2 := by
      dsimp only [u_hi]; rw [div_mul_cancel₀ _ (by positivity)]
    rw [hu_eq]
    have hm1 := mul_le_mul_of_nonneg_left (le_of_lt hlogN_ge) (le_of_lt h1ε)
    linarith only [hlog_le, hm1, mul_pos hε0 hlog2_pos,
      show (1 - ε) * Real.log (N : ℝ) = Real.log (N : ℝ) - ε * Real.log (N : ℝ) by ring,
      show (1 - ε) * (Real.log (X : ℝ) - Real.log 2) = (1 - ε) * Real.log (X : ℝ) - Real.log 2 + ε * Real.log 2 by ring]

/-- Fixed-endpoint Syracuse hitting CLT on `dyadicOddMod3 X 0 0` with shift `exp(s) * N^ε`. -/
private theorem syr_endpoint_clt_dyadicOddMod3 {ε C_s C_off : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) (hCoff : 0 ≤ C_off) :
    ∃ (L_end K_end : ℝ), 400 ≤ L_end ∧ 0 < K_end ∧
      ∀ {X m : ℕ} {t s : ℝ}, L_end ≤ Real.log (X : ℝ) →
        |t| ≤ 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) →
        |s| ≤ C_s * Real.log (Real.log (X : ℝ)) →
        |(m : ℝ) - (syrMu * (1 - ε) * Real.log (X : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)))| ≤ C_off →
        |probDyadicOddMod3 X 0 0 (fun N => (syracuseIter m N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) - gaussianCDF t| ≤
          K_end * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h1ε : 0 < 1 - ε := by linarith
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  have hc_hi_pos : 0 < c_hi := div_pos (by linarith) hlog43_pos
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := div_lt_div_of_pos_right (by linarith) hlog43_pos
  obtain ⟨L_u, K_u, hLu_400, hKu_pos, hu_bd⟩ := syr_endpoint_u_bounds hε0 hε1 hCs hCoff
  obtain ⟨K_clt, hKclt_pos, hclt⟩ := log_syracuseIter_clt_dyadicOddMod3 hc_hi_pos hc_hi_lt
  set K_end : ℝ := K_clt / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) + K_u
  refine ⟨L_u, K_end, hLu_400, by have := syrMu_pos; positivity, ?_⟩
  intro X m t s hlogX_ge ht_bd hs_bd hm_bd
  have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans hLu_400 hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX2 : 2 ≤ X := by
    by_contra hlt; push Not at hlt
    have : Real.log (X : ℝ) ≤ 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le X) with rfl | hpos
      · simp
      · exact Real.log_nonpos (Nat.cast_nonneg X) (by exact_mod_cast (show X ≤ 1 by omega))
    linarith
  have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
    have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
    have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
  obtain ⟨hm1, hm_hi_half, hm_lo, u_lo, u_hi, hulo_t, huhi_t, hpw⟩ := hu_bd hlogX_ge ht_bd hs_bd hm_bd
  have hm_hi : m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ :=
    le_trans hm_hi_half (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (show 0 < X / 2 by omega)) (by exact_mod_cast Nat.div_le_self X 2))
      (le_of_lt hc_hi_pos)))
  have hmono_lo : probDyadicOddMod3 X 0 0 (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ u_lo) ≤
      probDyadicOddMod3 X 0 0 (fun N => (syracuseIter m N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) := by
    apply probDyadicOddMod3_mono; intro N hN hP
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1 with ⟨hlo, hhi⟩
    exact (hpw N hlo hhi (Finset.mem_filter.mp hN).2.1).1 hP
  have hmono_hi : probDyadicOddMod3 X 0 0 (fun N => (syracuseIter m N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ≤
      probDyadicOddMod3 X 0 0 (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ u_hi) := by
    apply probDyadicOddMod3_mono; intro N hN hS
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1 with ⟨hlo, hhi⟩
    exact (hpw N hlo hhi (Finset.mem_filter.mp hN).2.1).2 hS
  have hclt_lo := hclt hX2 hm1 hm_hi (m₀ := 0) (Nat.zero_le _) (0 : ZMod (3 ^ 0)) u_lo
  have hclt_hi := hclt hX2 hm1 hm_hi (m₀ := 0) (Nat.zero_le _) (0 : ZMod (3 ^ 0)) u_hi
  have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
  have hlip_lo : |gaussianCDF u_lo - gaussianCDF t| ≤ K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
    have h1 := gaussianCDF_lipschitz u_lo t
    have h2 := mul_le_mul hinv1 hulo_t (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  have hlip_hi : |gaussianCDF u_hi - gaussianCDF t| ≤ K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
    have h1 := gaussianCDF_lipschitz u_hi t
    have h2 := mul_le_mul hinv1 huhi_t (abs_nonneg _) (by norm_num)
    linarith only [h1, h2]
  have hKclt_bd : K_clt / Real.sqrt (m : ℝ) ≤
      (K_clt / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
        Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
    have hrtm_ge : Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_mul (by have := syrMu_pos; positivity)]
      exact Real.sqrt_le_sqrt (by linarith only [hm_lo,
        show (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) = ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.log (X : ℝ) by ring])
    have h1 : K_clt / Real.sqrt (m : ℝ) ≤ K_clt / (Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ))) :=
      div_le_div_of_nonneg_left (le_of_lt hKclt_pos) (by have := syrMu_pos; positivity) hrtm_ge
    have h2 : K_clt / (Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ))) =
        (K_clt / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) / Real.sqrt (Real.log (X : ℝ)) := by
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < (1 / 2 : ℝ) * syrMu * (1 - ε) by have := syrMu_pos; positivity)),
        ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
    have h3 : (K_clt / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) / Real.sqrt (Real.log (X : ℝ)) ≤
        (K_clt / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_left hloglog_ge (show 0 ≤ K_clt / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) by have := syrMu_pos; positivity)
      linarith only [this]
    linarith only [h1, h2, h3]
  have hrew : K_end * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
      (K_clt / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
      K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by dsimp only [K_end]; ring
  exact abs_le.mpr ⟨by linarith only [hmono_lo, (abs_le.mp hclt_lo).1, (abs_le.mp hlip_lo).1, hKclt_bd, hrew],
    by linarith only [hmono_hi, (abs_le.mp hclt_hi).2, (abs_le.mp hlip_hi).2, hKclt_bd, hrew]⟩

/-- On a dyadic shell `X / 2 < N ≤ X`, the stopping-time threshold `T_N(t)` differs from `T_X(t)`
by at most `syrMu * log 2 + 2` for all `|t| ≤ 4 √(log log X)`. -/
private theorem syr_stop_time_dx_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ L_dx : ℝ, 400 ≤ L_dx ∧
      ∀ {X N : ℕ} {t : ℝ}, L_dx ≤ Real.log (X : ℝ) → X / 2 < N → N ≤ X →
        |t| ≤ 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) →
        |(syrMu * (1 - ε) * Real.log (N : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) -
          (syrMu * (1 - ε) * Real.log (X : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)))| ≤
          syrMu * Real.log 2 + 2 := by
  have h1ε : 0 < 1 - ε := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨L_rt, _, hbd_rt⟩ := sqrt_mul_log_le_mul_clt
    (c := Real.sqrt (1 - ε) / (8 * syrSigma * Real.log 2)) (by have := syrSigma_pos; positivity)
  refine ⟨max L_rt 400, le_max_right _ _, fun {X N} {t} hlogX_ge hN_lo hN_hi ht_bd => ?_⟩
  have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    by_contra h0; push Not at h0
    have : X = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg X)
    rw [this, Nat.cast_zero, Real.log_zero] at hlogX_pos; linarith
  have hll_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith)
  have hN_gt : (X : ℝ) / 2 < (N : ℝ) := by
    have : X < 2 * N := by omega
    have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
    linarith only [hR]
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hN_pos (Nat.cast_le.mpr hN_hi)
  have hlogN_ge : Real.log (X : ℝ) - Real.log 2 < Real.log (N : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) hN_gt; rwa [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at h1
  have hdiff_log : |Real.log (N : ℝ) - Real.log (X : ℝ)| ≤ Real.log 2 :=
    abs_le.mpr ⟨by linarith only [hlogN_ge], by linarith only [hlogN_le, hlog2_pos]⟩
  have hterm1 : |syrMu * (1 - ε) * (Real.log (N : ℝ) - Real.log (X : ℝ))| ≤ syrMu * Real.log 2 := by
    rw [abs_mul, abs_of_pos (mul_pos syrMu_pos h1ε)]
    have h1 := mul_le_mul_of_nonneg_left hdiff_log (le_of_lt (mul_pos syrMu_pos h1ε))
    have h2 : syrMu * (1 - ε) * Real.log 2 ≤ syrMu * Real.log 2 := by
      have : 0 ≤ syrMu * Real.log 2 := mul_nonneg (le_of_lt syrMu_pos) (le_of_lt hlog2_pos)
      nlinarith only [this, hε0]
    linarith only [h1, h2]
  have hrt_diff : |Real.sqrt ((1 - ε) * Real.log (N : ℝ)) - Real.sqrt ((1 - ε) * Real.log (X : ℝ))| ≤
      Real.sqrt (1 - ε) * Real.log 2 / Real.sqrt (Real.log (X : ℝ)) := by
    have hsum_ge : Real.sqrt ((1 - ε) * Real.log (X : ℝ)) ≤
        Real.sqrt ((1 - ε) * Real.log (N : ℝ)) + Real.sqrt ((1 - ε) * Real.log (X : ℝ)) :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have hsum_pos : 0 < Real.sqrt ((1 - ε) * Real.log (N : ℝ)) + Real.sqrt ((1 - ε) * Real.log (X : ℝ)) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos h1ε hlogX_pos)) hsum_ge
    have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by
      have hlog2_lt1 : Real.log 2 < 1 := by
        have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
        rwa [Real.log_exp] at this
      linarith only [hlogN_ge, hlogX_400, hlog2_lt1]
    have hsq : (Real.sqrt ((1 - ε) * Real.log (N : ℝ)) - Real.sqrt ((1 - ε) * Real.log (X : ℝ))) *
        (Real.sqrt ((1 - ε) * Real.log (N : ℝ)) + Real.sqrt ((1 - ε) * Real.log (X : ℝ))) =
        (1 - ε) * (Real.log (N : ℝ) - Real.log (X : ℝ)) := by
      have h1 := Real.sq_sqrt (mul_nonneg (le_of_lt h1ε) hlogN_nn)
      have h2 := Real.sq_sqrt (le_of_lt (mul_pos h1ε hlogX_pos))
      linarith only [h1, h2,
        show (Real.sqrt ((1 - ε) * Real.log (N : ℝ)) - Real.sqrt ((1 - ε) * Real.log (X : ℝ))) *
          (Real.sqrt ((1 - ε) * Real.log (N : ℝ)) + Real.sqrt ((1 - ε) * Real.log (X : ℝ))) =
          Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ^ 2 - Real.sqrt ((1 - ε) * Real.log (X : ℝ)) ^ 2 by ring]
    have heq : |Real.sqrt ((1 - ε) * Real.log (N : ℝ)) - Real.sqrt ((1 - ε) * Real.log (X : ℝ))| =
        (1 - ε) * |Real.log (N : ℝ) - Real.log (X : ℝ)| /
          (Real.sqrt ((1 - ε) * Real.log (N : ℝ)) + Real.sqrt ((1 - ε) * Real.log (X : ℝ))) := by
      rw [eq_div_iff (ne_of_gt hsum_pos), ← abs_of_pos hsum_pos, ← abs_mul, hsq, abs_mul, abs_of_pos h1ε]
    rw [heq]
    calc (1 - ε) * |Real.log (N : ℝ) - Real.log (X : ℝ)| /
          (Real.sqrt ((1 - ε) * Real.log (N : ℝ)) + Real.sqrt ((1 - ε) * Real.log (X : ℝ)))
        ≤ (1 - ε) * Real.log 2 / Real.sqrt ((1 - ε) * Real.log (X : ℝ)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiff_log (le_of_lt h1ε))
            (Real.sqrt_pos.mpr (mul_pos h1ε hlogX_pos)) hsum_ge
      _ = Real.sqrt (1 - ε) * Real.log 2 / Real.sqrt (Real.log (X : ℝ)) := by
          rw [Real.sqrt_mul (le_of_lt h1ε)]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr h1ε), ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
          rw [Real.sq_sqrt (le_of_lt h1ε)]
  have hterm2 : |t * syrSigma * (Real.sqrt ((1 - ε) * Real.log (N : ℝ)) - Real.sqrt ((1 - ε) * Real.log (X : ℝ)))| ≤ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos syrSigma_pos]
    have h1 := mul_le_mul ht_bd (mul_le_mul_of_nonneg_left hrt_diff (le_of_lt syrSigma_pos))
      (mul_nonneg (le_of_lt syrSigma_pos) (abs_nonneg _)) (by positivity)
    have hbd := hbd_rt (Real.log (X : ℝ)) (le_trans (le_max_left _ _) hlogX_ge)
    have hrt_mul : Real.sqrt (Real.log (Real.log (X : ℝ))) / Real.sqrt (Real.log (X : ℝ)) ≤
        Real.sqrt (1 - ε) / (8 * syrSigma * Real.log 2) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hlogX_pos)]
      have hsq := Real.mul_self_sqrt (le_of_lt hlogX_pos)
      have hprod : Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
          Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (Real.log (X : ℝ))) := Real.sqrt_mul (le_of_lt hlogX_pos) _
      rw [hprod] at hbd
      have hdiv := le_of_mul_le_mul_left (by
        calc Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (Real.log (X : ℝ)))
            ≤ Real.sqrt (1 - ε) / (8 * syrSigma * Real.log 2) * Real.log (X : ℝ) := hbd
          _ = Real.sqrt (1 - ε) / (8 * syrSigma * Real.log 2) * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ))) := by
              rw [hsq]
          _ = Real.sqrt (Real.log (X : ℝ)) * (Real.sqrt (1 - ε) / (8 * syrSigma * Real.log 2) * Real.sqrt (Real.log (X : ℝ))) := by ring)
        (Real.sqrt_pos.mpr hlogX_pos)
      exact hdiv
    have h2 : 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (syrSigma * (Real.sqrt (1 - ε) * Real.log 2 / Real.sqrt (Real.log (X : ℝ)))) =
        (4 * syrSigma * Real.sqrt (1 - ε) * Real.log 2) * (Real.sqrt (Real.log (Real.log (X : ℝ))) / Real.sqrt (Real.log (X : ℝ))) := by ring
    have h3 : (4 * syrSigma * Real.sqrt (1 - ε) * Real.log 2) * (Real.sqrt (1 - ε) / (8 * syrSigma * Real.log 2)) = (1 - ε) / 2 := by
      have hsq := Real.mul_self_sqrt (le_of_lt h1ε)
      field_simp [ne_of_gt syrSigma_pos, ne_of_gt hlog2_pos]
      have : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε := hsq
      nlinarith only [this]
    have h4 := mul_le_mul_of_nonneg_left hrt_mul (show 0 ≤ 4 * syrSigma * Real.sqrt (1 - ε) * Real.log 2 by have := syrSigma_pos; positivity)
    linarith only [h1, h2, h3, h4, hε0,
      show |t| * syrSigma * |Real.sqrt ((1 - ε) * Real.log (N : ℝ)) - Real.sqrt ((1 - ε) * Real.log (X : ℝ))| =
        |t| * (syrSigma * |Real.sqrt ((1 - ε) * Real.log (N : ℝ)) - Real.sqrt ((1 - ε) * Real.log (X : ℝ))|) by ring]
  have hrew : (syrMu * (1 - ε) * Real.log (N : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) -
      (syrMu * (1 - ε) * Real.log (X : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))) =
      syrMu * (1 - ε) * (Real.log (N : ℝ) - Real.log (X : ℝ)) +
      t * syrSigma * (Real.sqrt ((1 - ε) * Real.log (N : ℝ)) - Real.sqrt ((1 - ε) * Real.log (X : ℝ))) := by ring
  rw [hrew]
  exact le_trans (abs_add_le _ _) (add_le_add hterm1 hterm2)

/-- **Dyadic Syracuse Stopping-Time CLT (with shift `exp(s) * N^ε`)** on `dyadicOddMod3 X 0 0`
at rate `O_{ε, C_s}((log log X) / √(log X))` uniformly in `t : ℝ` and `|s| ≤ C_s log log X`! -/
private theorem lagarias_weiss_syracuse_eps_clt_dyadicOddMod3 {ε C_s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) → ∀ t : ℝ,
        |probDyadicOddMod3 X 0 0 (fun N =>
            ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ε : 0 < 1 - ε := by linarith
  set C_dx : ℝ := syrMu * Real.log 2 + 2
  set C_off : ℝ := C_dx + 2
  set C_m : ℝ := 4 * syrSigma * Real.sqrt (1 - ε) + C_off
  obtain ⟨L_dx, hLdx_400, hdx⟩ := syr_stop_time_dx_bound hε0 hε1
  obtain ⟨L_end, K_end, hLend_400, hKend_pos, hend⟩ :=
    syr_endpoint_clt_dyadicOddMod3 hε0 hε1 hCs (show 0 ≤ C_off by have := syrMu_pos; positivity)
  obtain ⟨K_gap, hKgap_pos, hgap⟩ := first_passage_gap_dyadicOddMod3 hε0 hε1 hCs (show 0 ≤ C_m by have := syrSigma_pos; have := syrMu_pos; positivity)
  obtain ⟨L_rt, _, hbd_rt⟩ := sqrt_mul_log_le_mul_clt
    (c := (1 - ε) / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ))) (by have := syrSigma_pos; have := syrMu_pos; have := log_four_thirds_pos_clt; positivity)
  set L_min : ℝ := max (max L_dx L_end) (max L_rt (max 400 (16 * (C_off + 10) / (1 - ε))))
  have hll4_pos : 0 < Real.log (Real.log (4 : ℝ)) := by
    apply Real.log_pos; have := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < 4 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  set K_mid : ℝ := K_end + K_gap
  set K : ℝ := max (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K, hK_pos, fun {X} hX4 {s} hs t => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hllX_ge4 : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll4_pos hllX_ge4
  set E_stop : ℝ → ℕ → Prop := fun u N =>
    ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
        u * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
      (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_400 : 400 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlarge
    have hLdx : L_dx ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge)
    have hLend : L_end ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge)
    have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    set t₀ : ℝ := 4 * Real.sqrt (Real.log (Real.log (X : ℝ)))
    have ht₀_ge1 : 1 ≤ t₀ := by
      have : 1 ≤ Real.sqrt (Real.log (Real.log (X : ℝ))) := by
        have := Real.sqrt_le_sqrt hloglog_ge; rwa [Real.sqrt_one] at this
      dsimp only [t₀]; linarith
    -- Central regime `|u| ≤ t₀`: sandwich `E_stop u` between `m_lo` and `m_hi` + first-passage gap!
    have hmid : ∀ u : ℝ, |u| ≤ t₀ →
        |probDyadicOddMod3 X 0 0 (E_stop u) - gaussianCDF u| ≤
          K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      intro u hu
      set T_X : ℝ := syrMu * (1 - ε) * Real.log (X : ℝ) + u * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))
      have hTX_ge : C_dx + 1 ≤ T_X := by
        have hLrt : L_rt ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge)
        have h16 : 16 * (C_off + 10) / (1 - ε) ≤ Real.log (X : ℝ) :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |> fun h => le_trans h hlarge
        have hC16 : C_off + 10 ≤ ((1 - ε) / 16) * Real.log (X : ℝ) := by have := (div_le_iff₀ h1ε).mp h16; linarith
        have hbd1 := hbd_rt (Real.log (X : ℝ)) hLrt
        have hW_bd : 4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) ≤
            ((1 - ε) / 4) * Real.log (X : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hbd1 (show 0 ≤ (C_m + 1) * Real.log (4 / 3 : ℝ) by have := syrSigma_pos; have := syrMu_pos; have := log_four_thirds_pos_clt; positivity)
          have hrew : (C_m + 1) * Real.log (4 / 3 : ℝ) * ((1 - ε) / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
              ((1 - ε) / 4) * Real.log (X : ℝ) := by
            field_simp [show C_m + 1 ≠ 0 by have := syrSigma_pos; have := syrMu_pos; positivity, ne_of_gt log_four_thirds_pos_clt]
          have hle : 4 * syrSigma * Real.sqrt (1 - ε) ≤ C_m + 1 := by
            dsimp only [C_m, C_off, C_dx]; linarith [mul_pos syrMu_pos hlog2_pos]
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (le_of_lt log_four_thirds_pos_clt))
            (Real.sqrt_nonneg (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))
          linarith only [h1, hrew, h2,
            show 4 * syrSigma * Real.sqrt (1 - ε) * Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
              4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) by ring]
        have hu_mul : -(4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) ≤
            u * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) := by
          have h1 : |u * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))| ≤
              4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
            rw [abs_mul, abs_mul, abs_of_pos syrSigma_pos, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (le_of_lt h1ε),
              Real.sqrt_mul (le_of_lt hlogX_pos)]
            have hm := mul_le_mul_of_nonneg_right hu (show 0 ≤ syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) by have := syrSigma_pos; positivity)
            dsimp only [t₀] at hm
            linarith only [hm,
              show 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) =
                4 * syrSigma * Real.sqrt (1 - ε) * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (Real.log (X : ℝ)))) by ring,
              show |u| * syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) =
                |u| * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) by ring]
          exact (abs_le.mp h1).1
        rw [← mul_le_mul_iff_right₀ log_four_thirds_pos_clt]
        have hsyr_mul : syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε) * Real.log (X : ℝ) := by
          unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_clt]
        have hlt43 := log_four_thirds_lt_one_clt
        have hCdx_nn : 0 ≤ C_dx + 1 := by dsimp only [C_dx]; have := syrMu_pos; positivity
        have hCdx_le : (C_dx + 1) * Real.log (4 / 3 : ℝ) ≤ C_off + 10 := by dsimp only [C_off]; nlinarith only [hCdx_nn, hlt43]
        have hm_u := mul_le_mul_of_nonneg_right hu_mul (le_of_lt log_four_thirds_pos_clt)
        dsimp only [T_X]
        linarith only [hsyr_mul, hW_bd, hC16, hCdx_le, hm_u, mul_pos h1ε hlogX_pos,
          show (syrMu * (1 - ε) * Real.log (X : ℝ) + u * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) +
            u * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) * Real.log (4 / 3 : ℝ) by ring,
          show -(4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) * Real.log (4 / 3 : ℝ) =
            -(4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ)) by ring]
      set m_lo : ℕ := ⌊T_X - C_dx⌋₊
      set m_hi : ℕ := ⌊T_X + C_dx⌋₊
      have hmlo_off : |(m_lo : ℝ) - T_X| ≤ C_off := by
        have h1 := Nat.floor_le (show 0 ≤ T_X - C_dx by linarith only [hTX_ge])
        have h2 := Nat.lt_floor_add_one (T_X - C_dx)
        have hCdx_nn : 0 ≤ C_dx := by dsimp only [C_dx]; have := syrMu_pos; positivity
        dsimp only [m_lo, C_off] at h1 h2 ⊢
        exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1, hCdx_nn]⟩
      have hmhi_off : |(m_hi : ℝ) - T_X| ≤ C_off := by
        have hCdx_nn : 0 ≤ C_dx := by dsimp only [C_dx]; have := syrMu_pos; positivity
        have h1 := Nat.floor_le (show 0 ≤ T_X + C_dx by linarith only [hTX_ge, hCdx_nn])
        have h2 := Nat.lt_floor_add_one (T_X + C_dx)
        dsimp only [m_hi, C_off] at h1 h2 ⊢
        exact abs_le.mpr ⟨by linarith only [h2, hCdx_nn], by linarith only [h1]⟩
      have hlo_sub : probDyadicOddMod3 X 0 0 (fun N => (syracuseIter m_lo N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ≤
          probDyadicOddMod3 X 0 0 (E_stop u) := by
        apply probDyadicOddMod3_mono; intro N hN hS
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1 with ⟨hlo, hhi⟩
        have hdxN := hdx hLdx hlo hhi hu
        have hfl := Nat.floor_le (show 0 ≤ T_X - C_dx by linarith only [hTX_ge])
        exact ⟨m_lo, by dsimp only [m_lo, T_X, C_dx] at hfl hdxN ⊢; linarith only [hfl, (abs_le.mp hdxN).1], hS⟩
      set B_lo : ℝ := Real.exp s * ((X : ℝ) / 2) ^ ε
      set B_hi : ℝ := Real.exp s * (X : ℝ) ^ ε
      have hhi_sub : probDyadicOddMod3 X 0 0 (E_stop u) ≤
          probDyadicOddMod3 X 0 0 (fun N => (syracuseIter m_hi N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) +
          probDyadicOddMod3 X 0 0 (fun N => (∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B_hi) ∧ B_lo < (syracuseIter m_hi N : ℝ)) := by
        apply probDyadicOddMod3_le_add; intro N hN ⟨j, hjle, hjS⟩
        by_cases hmS : (syracuseIter m_hi N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε
        · exact Or.inl hmS
        · right
          rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1 with ⟨hlo, hhi⟩
          have hdxN := hdx hLdx hlo hhi hu
          have hj_mhi : j ≤ m_hi := Nat.le_floor (by dsimp only [T_X, C_dx] at hdxN ⊢; linarith only [hjle, (abs_le.mp hdxN).2])
          have hN_gt : (X : ℝ) / 2 < (N : ℝ) := by
            have : X < 2 * N := by omega
            have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
            linarith only [hR]
          have hB_le : Real.exp s * (N : ℝ) ^ ε ≤ B_hi :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hhi) (le_of_lt hε0)) (le_of_lt (Real.exp_pos s))
          have hB_ge : B_lo ≤ Real.exp s * (N : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (le_of_lt hN_gt) (le_of_lt hε0)) (le_of_lt (Real.exp_pos s))
          exact ⟨⟨j, hj_mhi, le_trans hjS hB_le⟩, lt_of_le_of_lt hB_ge (not_le.mp hmS)⟩
      have hend_lo := hend hLend hu hs hmlo_off
      have hend_hi := hend hLend hu hs hmhi_off
      have hBlo_pos : 0 < B_lo := by positivity
      have hBlo_hi : B_lo ≤ B_hi :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith [show (0 : ℝ) < (X : ℝ) by positivity]) (le_of_lt hε0)) (le_of_lt (Real.exp_pos s))
      have hBgap : Real.log B_hi - Real.log B_lo ≤ 1 := by
        dsimp only [B_lo, B_hi]
        rw [Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity), Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity),
          Real.log_exp, Real.log_rpow (by positivity), Real.log_rpow (by positivity),
          Real.log_div (by positivity) (by norm_num)]
        have hlog2_lt1 : Real.log 2 < 1 := by
          have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
          rwa [Real.log_exp] at this
        nlinarith only [hε0, hε1, hlog2_pos, hlog2_lt1]
      have hBhi_le : Real.log B_hi ≤ ε * Real.log (X : ℝ) + C_s * Real.log (Real.log (X : ℝ)) + 3 := by
        dsimp only [B_hi]
        rw [Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity), Real.log_exp, Real.log_rpow (by positivity)]
        linarith only [(abs_le.mp hs).2]
      have hmhi_M0 : |(m_hi : ℝ) - syrMu * (1 - ε) * Real.log (X : ℝ)| ≤
          C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) + 10 := by
        have h1 : |u * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))| ≤
            4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          rw [abs_mul, abs_mul, abs_of_pos syrSigma_pos, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (le_of_lt h1ε),
            Real.sqrt_mul (le_of_lt hlogX_pos)]
          have hm := mul_le_mul_of_nonneg_right hu (show 0 ≤ syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) by have := syrSigma_pos; positivity)
          dsimp only [t₀] at hm
          linarith only [hm,
            show 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) =
              4 * syrSigma * Real.sqrt (1 - ε) * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (Real.log (X : ℝ)))) by ring,
            show |u| * syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) =
              |u| * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) by ring]
        have htri := abs_sub_le (m_hi : ℝ) T_X (syrMu * (1 - ε) * Real.log (X : ℝ))
        have hsub : T_X - syrMu * (1 - ε) * Real.log (X : ℝ) = u * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) := by
          dsimp only [T_X]; ring
        rw [hsub] at htri
        have hW_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) by nlinarith only [hlogX_400, hloglog_ge])
          rwa [Real.sqrt_one] at this
        have hC_mul : C_off ≤ C_off * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          have : 0 ≤ C_off := by dsimp only [C_off, C_dx]; have := syrMu_pos; positivity
          nlinarith only [this, hW_ge1]
        dsimp only [C_m]
        linarith only [htri, hmhi_off, h1, hC_mul,
          show (4 * syrSigma * Real.sqrt (1 - ε) + C_off) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
            4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) +
            C_off * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
      have hgap_bd := hgap hX4 hBlo_pos hBlo_hi hBgap hBhi_le hmhi_M0
      have hrew : K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
          K_end * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
          K_gap * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by dsimp only [K_mid]; ring
      have hgap_nn : 0 ≤ K_gap * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
      exact abs_le.mpr ⟨by linarith only [hlo_sub, (abs_le.mp hend_lo).1, hrew, hgap_nn],
        by linarith only [hhi_sub, (abs_le.mp hend_hi).2, hgap_bd, hrew]⟩
    -- Extend from `|t| ≤ t₀` to ALL `t : ℝ` via monotonicity + Gaussian tail `≤ (log X)^(-8) ≤ log log X / √(log X)`!
    have hgtail : Real.exp (-(t₀ ^ 2 / 2)) ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have ht2 : t₀ ^ 2 / 2 = 8 * Real.log (Real.log (X : ℝ)) := by
        dsimp only [t₀]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      rw [ht2, show -(8 * Real.log (Real.log (X : ℝ))) = Real.log (Real.log (X : ℝ)) * (-8) by ring,
        ← Real.rpow_def_of_pos hlogX_pos]
      have h1 : (Real.log (X : ℝ)) ^ (-(8 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (Real.log (X : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (Real.log (X : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogX_pos), ← Real.sqrt_eq_rpow, inv_eq_one_div]
      have h3 : 1 / Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
        div_le_div_of_nonneg_right hloglog_ge (Real.sqrt_nonneg _)
      linarith only [h1, h2, h3]
    have hK_mid2 : (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) ≤
        K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2))
        (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
      linarith only [this,
        show (K_mid + 2) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
          (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring,
        show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
          K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    have hE_mono : ∀ {u v : ℝ}, u ≤ v → probDyadicOddMod3 X 0 0 (E_stop u) ≤ probDyadicOddMod3 X 0 0 (E_stop v) := by
      intro u v huv; apply probDyadicOddMod3_mono; intro N _ ⟨j, hjle, hjS⟩
      have hm := mul_le_mul_of_nonneg_right huv (show 0 ≤ syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) by have := syrSigma_pos; positivity)
      exact ⟨j, by linarith only [hjle, hm,
        show u * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) = u * (syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) by ring,
        show v * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) = v * (syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) by ring], hjS⟩
    by_cases ht_abs : |t| ≤ t₀
    · have h1 := hmid t ht_abs
      have hnn : 0 ≤ 2 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
      linarith only [h1, hK_mid2, hnn,
        show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
          K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
          2 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    · push Not at ht_abs
      rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at ht_abs; linarith) with ht_neg | ht_pos
      · have ht_le : t ≤ -t₀ := by rw [abs_of_neg ht_neg] at ht_abs; linarith
        have h1 := hmid (-t₀) (by rw [abs_neg, abs_of_pos (by linarith)])
        have h2 := hE_mono ht_le
        have h3 := gaussianCDF_neg_le ht₀_ge1
        have h4 := gaussianCDF_mono ht_le
        have hp0 := probDyadicOddMod3_nonneg X 0 0 (E_stop t)
        have hq0 := (gaussianCDF_pos_and_lt_one t).1
        have hrate_nn : 0 ≤ K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have hrate0 : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have habs : |probDyadicOddMod3 X 0 0 (E_stop t) - gaussianCDF t| ≤
            (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
          abs_le.mpr ⟨by linarith only [hp0, h4, h3, hgtail, hrate_nn, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
                2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring],
            by linarith only [h2, (abs_le.mp h1).2, h3, hgtail, hq0, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
                2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring]⟩
        exact le_trans habs hK_mid2
      · have ht_ge : t₀ ≤ t := by rw [abs_of_pos ht_pos] at ht_abs; linarith
        have h1 := hmid t₀ (by rw [abs_of_pos (by linarith)])
        have h2 := hE_mono ht_ge
        have h3 := one_sub_gaussianCDF_le ht₀_ge1
        have h4 := gaussianCDF_mono ht_ge
        have hp1 := probDyadicOddMod3_le_one X 0 0 (E_stop t)
        have hq1 := (gaussianCDF_pos_and_lt_one t).2
        have hrate_nn : 0 ≤ K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have hrate0 : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have habs : |probDyadicOddMod3 X 0 0 (E_stop t) - gaussianCDF t| ≤
            (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
          abs_le.mpr ⟨by linarith only [h2, (abs_le.mp h1).1, h3, hgtail, hq1, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
                2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring],
            by linarith only [hp1, h4, h3, hgtail, hrate_nn, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
                2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring]⟩
        exact le_trans habs hK_mid2
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) *
        Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt L_min := Real.sqrt_le_sqrt (le_of_lt hlt)
      have hrat : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ)) := (one_le_div hll4_pos).mpr hllX_ge4
      have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg L_min)
      linarith only [hrt, hm,
        show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) =
          Real.sqrt L_min * (Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ))) by ring]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2))
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    have habs1 : |probDyadicOddMod3 X 0 0 (E_stop t) - gaussianCDF t| ≤ 1 := by
      have hp0 := probDyadicOddMod3_nonneg X 0 0 (E_stop t)
      have hp1 := probDyadicOddMod3_le_one X 0 0 (E_stop t)
      have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith only [hp0, hq.2], by linarith only [hp1, hq.1]⟩
    linarith only [habs1, h1, h2,
      show K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
        K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring,
      show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]

/-- Shifted Syracuse Stopping-Time CLT on `oddIcc X` (lifted from `dyadicOddMod3` via `probOddIcc_sub_le_of_dyadic`). -/
private theorem lagarias_weiss_syracuse_eps_clt_shift {ε C_s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) → ∀ t : ℝ,
        |probOddIcc X (fun N =>
            ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_dy, hKdy_pos, hdy⟩ := lagarias_weiss_syracuse_eps_clt_dyadicOddMod3 hε0 hε1 (show 0 ≤ 2 * C_s by positivity)
  have hll4_pos : 0 < Real.log (Real.log (4 : ℝ)) := by
    apply Real.log_pos; have := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < 4 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  set L_min : ℝ := 100
  set K : ℝ := max (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (2 * K_dy + 8)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun {X} hX4 {s} hs t => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hllX_ge4 : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll4_pos hllX_ge4
  set P : ℕ → Prop := fun N =>
    ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
        t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
      (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hloglog_ge2 : (2 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have h10 : Real.exp 2 ≤ Real.log (X : ℝ) := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1, h2, hlarge]
      have := Real.log_le_log (Real.exp_pos 2) h10; rwa [Real.log_exp] at this
    set K_dy_sh : ℕ := ⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have h2K_gt : Real.log (X : ℝ) < (2 : ℝ) ^ K_dy_sh := by
      have h1 := Nat.lt_floor_add_one (Real.log (Real.log (X : ℝ)) / Real.log 2)
      have hcast : (K_dy_sh : ℝ) = (⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) + 1 := by push_cast [K_dy_sh]; rfl
      have h2 : Real.log (Real.log (X : ℝ)) < (K_dy_sh : ℝ) * Real.log 2 := by
        have := (div_lt_iff₀ hlog2_pos).mp (by linarith only [h1, hcast] : Real.log (Real.log (X : ℝ)) / Real.log 2 < (K_dy_sh : ℝ))
        exact this
      have h3 := Real.exp_lt_exp.mpr h2
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h3
      exact h3
    have h2K_le : (2 : ℝ) ^ K_dy_sh ≤ 2 * Real.log (X : ℝ) := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2)
      have h1 : (⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ Real.log (Real.log (X : ℝ)) :=
        (le_div_iff₀ hlog2_pos).mp hfl
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      dsimp only [K_dy_sh]; rw [pow_succ]; linarith only [h2]
    have hlog_le_X8 : 2 * Real.log (X : ℝ) ≤ (X : ℝ) / 8 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (X : ℝ) / 32 by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have hlog32 : Real.log 32 ≤ 4 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have h2ge : (7 : ℝ) ≤ Real.exp 2 := by nlinarith only [Real.exp_one_gt_d9, h2]
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 32) (show (32 : ℝ) ≤ Real.exp 4 by nlinarith only [h2ge, h4])
        rwa [Real.log_exp] at this
      have hX100 : (1000 : ℝ) ≤ (X : ℝ) := by
        have h10 : (1000 : ℝ) ≤ Real.exp 100 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 100) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        have h2 := Real.exp_le_exp.mpr hlarge
        rw [Real.exp_log (by positivity)] at h2; linarith only [h10, h2]
      linarith only [h1, hlog32, hX100]
    have hshells : ∀ k < K_dy_sh,
        |probDyadicOddMod3 (X / 2 ^ k) 0 0 P - gaussianCDF t| ≤
          2 * K_dy * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      intro k hk
      set Xk := X / 2 ^ k
      have h2k_le : (2 : ℝ) ^ k ≤ 2 * Real.log (X : ℝ) :=
        le_trans (pow_le_pow_right₀ (by norm_num) (le_of_lt hk)) h2K_le
      have hXk_ge : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (Xk : ℝ) := by
        have h1 : (X : ℝ) / (2 : ℝ) ^ k - 1 ≤ (Xk : ℝ) := by
          have hnat : X < 2 ^ k * (Xk + 1) := by
            have := Nat.div_add_mod X (2 ^ k)
            have hmod := Nat.mod_lt X (show 0 < 2 ^ k by positivity)
            dsimp only [Xk]; nlinarith
          have hR : (X : ℝ) < ((Xk : ℝ) + 1) * (2 : ℝ) ^ k := by
            have h' : (X : ℝ) < (2 : ℝ) ^ k * ((Xk : ℝ) + 1) := by exact_mod_cast hnat
            linarith only [h', mul_comm ((2 : ℝ) ^ k) ((Xk : ℝ) + 1)]
          have hdiv := (div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)).mpr hR
          linarith only [hdiv]
        have h2 : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (X : ℝ) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2k_le
        have h3 : (1 : ℝ) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by
          rw [one_le_div (by positivity)]; linarith only [hlog_le_X8]
        linarith only [h1, h2, h3, show (X : ℝ) / (2 * Real.log (X : ℝ)) = 2 * ((X : ℝ) / (4 * Real.log (X : ℝ))) by ring]
      have hXk4 : 4 ≤ Xk := by
        have hR : (4 : ℝ) ≤ (Xk : ℝ) := by
          have : (4 : ℝ) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]; linarith only [hlog_le_X8]
          linarith only [hXk_ge, this]
        exact_mod_cast hR
      have hlogXk_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hXk_ge
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at h1
        have hlog8 : Real.log 8 ≤ 3 := by
          have h3 : (8 : ℝ) ≤ Real.exp 3 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h3; rwa [Real.log_exp] at this
        have hll_le : Real.log (Real.log (X : ℝ)) ≤ (1 / 4) * Real.log (X : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show 0 < Real.log (X : ℝ) / 8 by linarith)
          rw [Real.log_div (ne_of_gt hlogX_pos) (by norm_num)] at this
          linarith only [this, hlog8, hlarge]
        have hlog4 : Real.log 4 ≤ 3 := le_trans (Real.log_le_log (by norm_num) (by norm_num)) hlog8
        linarith only [h1, hll_le, hlog4, hlarge]
      have hlogXk_le : Real.log (Xk : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < Xk by omega)) (by exact_mod_cast Nat.div_le_self X (2 ^ k))
      have hllXk_ge : (1 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log (Xk : ℝ)) := by
        have h1 := Real.log_le_log (by positivity) hlogXk_ge
        rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
        have hlog2_lt1 : Real.log 2 < 1 := by
          have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
          rwa [Real.log_exp] at this
        linarith only [h1, hlog2_lt1, hloglog_ge2]
      have hs_k : |s| ≤ (2 * C_s) * Real.log (Real.log (Xk : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hllXk_ge (show 0 ≤ 2 * C_s by positivity)
        linarith only [hs, this]
      have hdy_k := hdy hXk4 hs_k t
      have hll_le : Real.log (Real.log (Xk : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
        Real.log_le_log (by linarith only [hlogXk_ge, hlarge]) hlogXk_le
      have hrt_ge : (1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (Real.log (Xk : ℝ)) := by
        have h1 : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by linarith only [hlogXk_ge, hlarge]
        have h2 := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
        exact h2
      have hfrac : Real.log (Real.log (Xk : ℝ)) / Real.sqrt (Real.log (Xk : ℝ)) ≤
          2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) := by
        calc Real.log (Real.log (Xk : ℝ)) / Real.sqrt (Real.log (Xk : ℝ))
            ≤ Real.log (Real.log (X : ℝ)) / ((1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ))) :=
              div_le_div₀ (by linarith only [hloglog_ge2]) hll_le (by positivity) hrt_ge
          _ = 2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) := by
              field_simp [ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
      have hmul := mul_le_mul_of_nonneg_left hfrac (le_of_lt hKdy_pos)
      linarith only [hdy_k, hmul,
        show K_dy * Real.log (Real.log (Xk : ℝ)) / Real.sqrt (Real.log (Xk : ℝ)) =
          K_dy * (Real.log (Real.log (Xk : ℝ)) / Real.sqrt (Real.log (Xk : ℝ))) by ring,
        show K_dy * (2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)))) =
          2 * K_dy * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    have hq := gaussianCDF_pos_and_lt_one t
    have hlift := probOddIcc_sub_le_of_dyadic (K := K_dy_sh) (show 1 ≤ X by omega) P
      (le_of_lt hq.1) (le_of_lt hq.2) (by positivity) hshells
    have hcore : ((oddIcc (X / 2 ^ K_dy_sh)).card : ℝ) / ((oddIcc X).card : ℝ) ≤
        8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [oddIcc_card_eq, oddIcc_card_eq]
      have hnum : (((X / 2 ^ K_dy_sh + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) + 1 := by
        set q := X / 2 ^ K_dy_sh
        have h1 : (q + 1) / 2 ≤ q + 1 := Nat.div_le_self (q + 1) 2
        have h2 : (q : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_dy_sh := by
          rw [le_div_iff₀ (by positivity)]
          have : q * 2 ^ K_dy_sh ≤ X := Nat.div_mul_le_self X _
          exact_mod_cast this
        have h3 : (X : ℝ) / (2 : ℝ) ^ K_dy_sh ≤ (X : ℝ) / Real.log (X : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogX_pos (le_of_lt h2K_gt)
        have h1R : (((q + 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast h1
        change (((q + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) + 1
        linarith only [h1R, h2, h3]
      have hden : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
        have : X ≤ 2 * ((X + 1) / 2) := by omega
        have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
        linarith only [hR]
      have h1_le : (1 : ℝ) ≤ (X : ℝ) / Real.log (X : ℝ) := by rw [one_le_div hlogX_pos]; linarith only [hlog_le_X8, hlarge]
      have hstep : (((X / 2 ^ K_dy_sh + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ) ≤ 4 / Real.log (X : ℝ) := by
        calc (((X / 2 ^ K_dy_sh + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ)
            ≤ (2 * ((X : ℝ) / Real.log (X : ℝ))) / ((X : ℝ) / 2) :=
              div_le_div₀ (by positivity) (by linarith only [hnum, h1_le]) (by positivity) hden
          _ = 4 / Real.log (X : ℝ) := by field_simp [show (X : ℝ) ≠ 0 by positivity, ne_of_gt hlogX_pos]; ring
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
        have := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 by nlinarith only [hlarge])
        rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
      have h4_le : 4 / Real.log (X : ℝ) ≤ 8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
        rw [div_le_div_iff₀ hlogX_pos (Real.sqrt_pos.mpr hlogX_pos)]
        nlinarith only [hrt, hloglog_ge2, hlarge]
      linarith only [hstep, h4_le]
    have hK_ge := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (2 * K_dy + 8))
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    linarith only [hlift, hcore, hK_ge,
      show (2 * K_dy + 8) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        2 * K_dy * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
        8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring,
      show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) *
        Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt L_min := Real.sqrt_le_sqrt (le_of_lt hlt)
      have hrat : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ)) := (one_le_div hll4_pos).mpr hllX_ge4
      have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg L_min)
      linarith only [hrt, hm,
        show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) =
          Real.sqrt L_min * (Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ))) by ring]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (2 * K_dy + 8))
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    have habs1 : |probOddIcc X P - gaussianCDF t| ≤ 1 := by
      have hp0 := probOddIcc_nonneg X P; have hp1 := probOddIcc_le_one X P; have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith only [hp0, hq.2], by linarith only [hp1, hq.1]⟩
    linarith only [habs1, h1, h2,
      show K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
        K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring,
      show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]

/-- **Theorem 7.1 (Syracuse `N^ε`-Stopping-Time Gaussian CLT on ALL Odd `N ∈ [1, X]`)**:
For EVERY `0 < ε < 1`, there exists `K > 0` such that for ALL `X ≥ 4` and ALL `t : ℝ`,
the empirical distribution of the Syracuse stopping time to `N^ε` on `oddIcc X` obeys
`|probOddIcc X (σ_ε(N) ≤ syrMu (1 - ε) log N + t syrSigma √((1 - ε) log N)) - Φ(t)| ≤ K (log log X) / √(log X)`! -/
theorem lagarias_weiss_syracuse_eps_clt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probOddIcc X (fun N =>
            ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  obtain ⟨K, hK, hbd⟩ := lagarias_weiss_syracuse_eps_clt_shift hε0 hε1 le_rfl
  refine ⟨K, hK, fun {X} hX4 t => ?_⟩
  simpa [Real.exp_zero, one_mul] using hbd hX4 (s := 0) (by simp) t

/-! ### `2^u 3^v`-AP Dyadic Partition, Sub-Shell Reduction, and Syracuse CLT -/

private theorem probDyadicAP_mono_clt {X a b : ℕ} {P Q : ℕ → Prop}
    (h : ∀ N ∈ dyadicAP X a b, P N → Q N) :
    probDyadicAP X a b P ≤ probDyadicAP X a b Q := by
  classical
  unfold probDyadicAP; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  have hsub : (dyadicAP X a b).filter P ⊆ (dyadicAP X a b).filter Q := by
    intro N hN; simp only [Finset.mem_filter] at hN ⊢; exact ⟨hN.1, h N hN.1 hN.2⟩
  convert Finset.card_le_card hsub

private theorem probDyadicAP_le_add_clt {X a b : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ dyadicAP X a b, P N → Q N ∨ R N) :
    probDyadicAP X a b P ≤ probDyadicAP X a b Q + probDyadicAP X a b R := by
  classical
  unfold probDyadicAP; rw [← add_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]; apply Nat.cast_le.mpr
  have hsub : (dyadicAP X a b).filter P ⊆ (dyadicAP X a b).filter Q ∪ (dyadicAP X a b).filter R := by
    intro N hN; simp only [Finset.mem_union, Finset.mem_filter] at hN ⊢
    rcases h N hN.1 hN.2 with hQ | hR
    · exact Or.inl ⟨hN.1, hQ⟩
    · exact Or.inr ⟨hN.1, hR⟩
  convert le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem apIcc_dyadic_partition_clt (X a b K : ℕ) :
    apIcc X a b = apIcc (X / 2 ^ K) a b ∪ (Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b) ∧
      Disjoint (apIcc (X / 2 ^ K) a b) ((Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b)) ∧
      Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => dyadicAP (X / 2 ^ k) a b) := by
  have hdiv_step : ∀ k, (X / 2 ^ k) / 2 = X / 2 ^ (k + 1) := fun k => by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hpart : apIcc X a b = apIcc (X / 2 ^ K) a b ∪ (Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b) := by
    induction K with
    | zero => simp [apIcc]
    | succ K ih =>
      have hbi : (Finset.range (K + 1)).biUnion (fun k => dyadicAP (X / 2 ^ k) a b) =
          (Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b) ∪ dyadicAP (X / 2 ^ K) a b := by
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      have hcore : apIcc (X / 2 ^ K) a b = apIcc (X / 2 ^ (K + 1)) a b ∪ dyadicAP (X / 2 ^ K) a b := by
        ext N; simp only [apIcc, dyadicAP, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
        rw [← hdiv_step K]
        constructor
        · rintro ⟨⟨h1, h2⟩, hmod⟩
          by_cases hle : N ≤ (X / 2 ^ K) / 2
          · exact Or.inl ⟨⟨h1, hle⟩, hmod⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hmod⟩
        · rintro (⟨⟨h1, h2⟩, hmod⟩ | ⟨⟨h1, h2⟩, hmod⟩)
          · exact ⟨⟨h1, le_trans h2 (Nat.div_le_self _ 2)⟩, hmod⟩
          · exact ⟨⟨by omega, h2⟩, hmod⟩
      rw [ih, hbi, hcore, Finset.union_assoc, Finset.union_comm (dyadicAP (X / 2 ^ K) a b)]
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => dyadicAP (X / 2 ^ k) a b) := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro N h1 h2
    simp only [dyadicAP, Finset.mem_filter, Finset.mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : X / 2 ^ k₂ ≤ X / 2 ^ (k₁ + 1) :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      rw [← hdiv_step k₁] at hle; omega
    · have hle : X / 2 ^ k₁ ≤ X / 2 ^ (k₂ + 1) :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      rw [← hdiv_step k₂] at hle; omega
  have hdisj : Disjoint (apIcc (X / 2 ^ K) a b) ((Finset.range K).biUnion (fun k => dyadicAP (X / 2 ^ k) a b)) := by
    rw [Finset.disjoint_left]; intro N h1 h2
    have hN_le : N ≤ X / 2 ^ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨k, hk, hNk⟩
    have hk_lt : k < K := Finset.mem_range.mp hk
    simp only [dyadicAP, Finset.mem_filter, Finset.mem_Ioc] at hNk
    have hle : X / 2 ^ K ≤ X / 2 ^ (k + 1) :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
    rw [← hdiv_step k] at hle; omega
  exact ⟨hpart, hdisj, hpair⟩

private theorem probApIcc_sub_le_of_dyadic_clt {X a b K : ℕ} (hcard_pos : 0 < (apIcc X a b).card)
    (P : ℕ → Prop) {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hshells : ∀ k < K, |probDyadicAP (X / 2 ^ k) a b P - p| ≤ ε) :
    |probApIcc X a b P - p| ≤ ε + ((apIcc (X / 2 ^ K) a b).card : ℝ) / ((apIcc X a b).card : ℝ) := by
  classical
  obtain ⟨hpart, hdisj, hpair⟩ := apIcc_dyadic_partition_clt X a b K
  set S_all := apIcc X a b; set S_core := apIcc (X / 2 ^ K) a b
  set S_sh : ℕ → Finset ℕ := fun k => dyadicAP (X / 2 ^ k) a b
  have hS_pos : (0 : ℝ) < (S_all.card : ℝ) := Nat.cast_pos.mpr hcard_pos
  have hcard_total : (S_all.card : ℝ) = (S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ) := by
    have hnat : S_all.card = S_core.card + ∑ k ∈ Finset.range K, (S_sh k).card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
    exact_mod_cast hnat
  have hcard_P : ((S_all.filter P).card : ℝ) =
      ((S_core.filter P).card : ℝ) + ∑ k ∈ Finset.range K, (((S_sh k).filter P).card : ℝ) := by
    have hdisjP : Disjoint (S_core.filter P) (((Finset.range K).biUnion S_sh).filter P) := Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun k => (S_sh k).filter P) :=
      fun k₁ hk₁ k₂ hk₂ hne => Finset.disjoint_filter_filter (hpair hk₁ hk₂ hne)
    have hpartP : S_all.filter P = S_core.filter P ∪ (Finset.range K).biUnion (fun k => (S_sh k).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hnat : (S_all.filter P).card = (S_core.filter P).card + ∑ k ∈ Finset.range K, ((S_sh k).filter P).card := by
      rw [hpartP, Finset.card_union_of_disjoint (by rw [← Finset.filter_biUnion]; exact hdisjP), Finset.card_biUnion hpairP]
    exact_mod_cast hnat
  have hnum : |((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)| ≤ ε * (S_all.card : ℝ) + (S_core.card : ℝ) := by
    rw [hcard_P, hcard_total]
    have hrew : (((S_core.filter P).card : ℝ) + ∑ k ∈ Finset.range K, (((S_sh k).filter P).card : ℝ)) -
        p * ((S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ)) =
        (((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)) +
        ∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)) := by
      rw [mul_add, Finset.mul_sum, Finset.sum_sub_distrib]; ring
    rw [hrew]
    have hcore_abs : |((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ)| ≤ (S_core.card : ℝ) := by
      have hf_le : ((S_core.filter P).card : ℝ) ≤ (S_core.card : ℝ) := by exact_mod_cast Finset.card_filter_le S_core P
      exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (S_core.filter P).card, Nat.cast_nonneg (α := ℝ) S_core.card],
        by nlinarith [Nat.cast_nonneg (α := ℝ) S_core.card]⟩
    have hsh_abs : ∀ k ∈ Finset.range K, |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| ≤ ε * ((S_sh k).card : ℝ) := by
      intro k hk
      by_cases h0 : (S_sh k).card = 0
      · have hf0 : ((S_sh k).filter P).card = 0 := Nat.eq_zero_of_le_zero (by rw [← h0]; exact Finset.card_filter_le _ _)
        simp [h0, hf0]
      · have hpos : (0 : ℝ) < ((S_sh k).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hsh := hshells k (Finset.mem_range.mp hk)
        unfold probDyadicAP at hsh
        have hmul := mul_le_mul_of_nonneg_right hsh (le_of_lt hpos)
        have hident : |((((S_sh k).filter P).card : ℝ) / ((S_sh k).card : ℝ) - p)| * ((S_sh k).card : ℝ) =
            |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| := by
          calc _ = |((((S_sh k).filter P).card : ℝ) / ((S_sh k).card : ℝ) - p)| * |((S_sh k).card : ℝ)| := by rw [abs_of_pos hpos]
            _ = |((((S_sh k).filter P).card : ℝ) / ((S_sh k).card : ℝ) - p) * ((S_sh k).card : ℝ)| := (abs_mul _ _).symm
            _ = |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| := by rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hpos)]
        convert hmul using 1; exact hident.symm
    have hsum_le : |∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ))| ≤
        ε * ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ) := by
      calc _ ≤ ∑ k ∈ Finset.range K, |(((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.range K, ε * ((S_sh k).card : ℝ) := Finset.sum_le_sum hsh_abs
        _ = ε * ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ) := (Finset.mul_sum _ _ _).symm
    have htri := abs_add_le (((S_core.filter P).card : ℝ) - p * (S_core.card : ℝ))
      (∑ k ∈ Finset.range K, ((((S_sh k).filter P).card : ℝ) - p * ((S_sh k).card : ℝ)))
    have hnn : 0 ≤ ε * (S_core.card : ℝ) := mul_nonneg hε (Nat.cast_nonneg _)
    linarith only [htri, hcore_abs, hsum_le, hnn,
      show ε * ((S_core.card : ℝ) + ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ)) =
        ε * (S_core.card : ℝ) + ε * ∑ k ∈ Finset.range K, ((S_sh k).card : ℝ) by ring]
  unfold probApIcc
  have hdiv : |((S_all.filter P).card : ℝ) / (S_all.card : ℝ) - p| =
      |((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)| / (S_all.card : ℝ) := by
    calc _ = |((S_all.filter P).card : ℝ) / (S_all.card : ℝ) - p * (S_all.card : ℝ) / (S_all.card : ℝ)| := by
          rw [mul_div_cancel_right₀ _ (ne_of_gt hS_pos)]
      _ = |(((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)) / (S_all.card : ℝ)| := by rw [sub_div]
      _ = |((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)| / (S_all.card : ℝ) := by rw [abs_div, abs_of_pos hS_pos]
  convert (by
    rw [hdiv]
    calc |((S_all.filter P).card : ℝ) - p * (S_all.card : ℝ)| / (S_all.card : ℝ)
        ≤ (ε * (S_all.card : ℝ) + (S_core.card : ℝ)) / (S_all.card : ℝ) :=
          div_le_div_of_nonneg_right hnum (le_of_lt hS_pos)
      _ = ε + (S_core.card : ℝ) / (S_all.card : ℝ) := by rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hS_pos)] :
    |((S_all.filter P).card : ℝ) / (S_all.card : ℝ) - p| ≤ ε + (S_core.card : ℝ) / (S_all.card : ℝ))

/-- Exact dyadic AP lower bound `(dyadicAP X a b).card ≥ X / (4 a)` for `8 * a ≤ X`,
plus subtraction formula `|probDyadicAP - p| ≤ 8 |probApIcc X - p| + 4 |probApIcc (X/2) - p|`. -/
private theorem probDyadicAP_sub_le_of_apIcc {X a b : ℕ} (ha : 1 ≤ a) (hX8a : 8 * a ≤ X)
    (P : ℕ → Prop) (p : ℝ) :
    |probDyadicAP X a b P - p| ≤
      8 * |probApIcc X a b P - p| + 4 * |probApIcc (X / 2) a b P - p| := by
  classical
  obtain ⟨hpart, hdisj, _⟩ := apIcc_dyadic_partition_clt X a b 1
  simp only [pow_one, Finset.range_one, Finset.singleton_biUnion, pow_zero, Nat.div_one] at hpart hdisj
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hX8R : 8 * (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX8a
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hcard_eq : ((apIcc X a b).card : ℝ) = ((apIcc (X / 2) a b).card : ℝ) + ((dyadicAP X a b).card : ℝ) := by
    have hnat : (apIcc X a b).card = (apIcc (X / 2) a b).card + (dyadicAP X a b).card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast hnat
  have hcardP_eq : (((apIcc X a b).filter P).card : ℝ) =
      (((apIcc (X / 2) a b).filter P).card : ℝ) + (((dyadicAP X a b).filter P).card : ℝ) := by
    have hnat : ((apIcc X a b).filter P).card = ((apIcc (X / 2) a b).filter P).card + ((dyadicAP X a b).filter P).card := by
      rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    exact_mod_cast hnat
  have hbX := card_apIcc_bounds ha X b
  have hbX2 := card_apIcc_bounds ha (X / 2) b
  have hX2_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
    have : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
    have hR : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
    linarith only [hR]
  have hdy_ge : (X : ℝ) / (4 * (a : ℝ)) ≤ ((dyadicAP X a b).card : ℝ) := by
    have h1 : ((X / 2 : ℕ) : ℝ) / (a : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) := by
      calc ((X / 2 : ℕ) : ℝ) / (a : ℝ) ≤ ((X : ℝ) / 2) / (a : ℝ) := div_le_div_of_nonneg_right hX2_le (le_of_lt ha_pos)
        _ = (X : ℝ) / (2 * (a : ℝ)) := by ring
    have h2 : (2 : ℝ) ≤ (X : ℝ) / (4 * (a : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith only [hX8R]
    linarith only [hcard_eq, hbX.1, hbX2.2, h1, h2,
      show (X : ℝ) / (a : ℝ) - (X : ℝ) / (2 * (a : ℝ)) = 2 * ((X : ℝ) / (4 * (a : ℝ))) by ring]
  have hdy_pos : (0 : ℝ) < ((dyadicAP X a b).card : ℝ) := lt_of_lt_of_le (by positivity) hdy_ge
  have hX_card_le : ((apIcc X a b).card : ℝ) ≤ 8 * ((dyadicAP X a b).card : ℝ) := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) / (a : ℝ) := by rw [one_le_div ha_pos]; linarith only [hX8R, ha_pos]
    linarith only [hbX.2, hdy_ge, h1, show 8 * ((X : ℝ) / (4 * (a : ℝ))) = 2 * ((X : ℝ) / (a : ℝ)) by ring]
  have hX2_card_le : ((apIcc (X / 2) a b).card : ℝ) ≤ 4 * ((dyadicAP X a b).card : ℝ) := by
    have h1 : ((X / 2 : ℕ) : ℝ) / (a : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) := by
      calc ((X / 2 : ℕ) : ℝ) / (a : ℝ) ≤ ((X : ℝ) / 2) / (a : ℝ) := div_le_div_of_nonneg_right hX2_le (le_of_lt ha_pos)
        _ = (X : ℝ) / (2 * (a : ℝ)) := by ring
    have h2 : (1 : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) := by rw [one_le_div (by positivity)]; linarith only [hX8R, ha_pos]
    linarith only [hbX2.2, hdy_ge, h1, h2, show 4 * ((X : ℝ) / (4 * (a : ℝ))) = 2 * ((X : ℝ) / (2 * (a : ℝ))) by ring]
  have hX_pos_c : (0 : ℝ) < ((apIcc X a b).card : ℝ) := by
    have h1 : (1 : ℝ) < (X : ℝ) / (a : ℝ) := by rw [one_lt_div ha_pos]; linarith only [hX8R, ha_pos]
    linarith only [hbX.1, h1]
  have hX2_pos_c : (0 : ℝ) < ((apIcc (X / 2) a b).card : ℝ) := by
    have h1 : 3 * (a : ℝ) ≤ ((X / 2 : ℕ) : ℝ) := by
      have : 3 * a ≤ X / 2 := by omega
      exact_mod_cast this
    have h2 : (3 : ℝ) ≤ ((X / 2 : ℕ) : ℝ) / (a : ℝ) := by rw [le_div_iff₀ ha_pos]; linarith only [h1]
    linarith only [hbX2.1, h2]
  have hnum : |(((dyadicAP X a b).filter P).card : ℝ) - p * ((dyadicAP X a b).card : ℝ)| ≤
      |(((apIcc X a b).filter P).card : ℝ) - p * ((apIcc X a b).card : ℝ)| +
      |(((apIcc (X / 2) a b).filter P).card : ℝ) - p * ((apIcc (X / 2) a b).card : ℝ)| := by
    have hrew : (((dyadicAP X a b).filter P).card : ℝ) - p * ((dyadicAP X a b).card : ℝ) =
        ((((apIcc X a b).filter P).card : ℝ) - p * ((apIcc X a b).card : ℝ)) -
        ((((apIcc (X / 2) a b).filter P).card : ℝ) - p * ((apIcc (X / 2) a b).card : ℝ)) := by
      rw [hcard_eq, hcardP_eq]; ring
    rw [hrew]; exact abs_sub _ _
  have hmul1 : |(((apIcc X a b).filter P).card : ℝ) - p * ((apIcc X a b).card : ℝ)| =
      |probApIcc X a b P - p| * ((apIcc X a b).card : ℝ) := by
    unfold probApIcc
    calc _ = |((((apIcc X a b).filter P).card : ℝ) / ((apIcc X a b).card : ℝ) - p) * ((apIcc X a b).card : ℝ)| := by
          rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hX_pos_c)]
      _ = |(((apIcc X a b).filter P).card : ℝ) / ((apIcc X a b).card : ℝ) - p| * ((apIcc X a b).card : ℝ) := by
          rw [abs_mul, abs_of_pos hX_pos_c]
  have hmul2 : |(((apIcc (X / 2) a b).filter P).card : ℝ) - p * ((apIcc (X / 2) a b).card : ℝ)| =
      |probApIcc (X / 2) a b P - p| * ((apIcc (X / 2) a b).card : ℝ) := by
    unfold probApIcc
    calc _ = |((((apIcc (X / 2) a b).filter P).card : ℝ) / ((apIcc (X / 2) a b).card : ℝ) - p) * ((apIcc (X / 2) a b).card : ℝ)| := by
          rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hX2_pos_c)]
      _ = |(((apIcc (X / 2) a b).filter P).card : ℝ) / ((apIcc (X / 2) a b).card : ℝ) - p| * ((apIcc (X / 2) a b).card : ℝ) := by
          rw [abs_mul, abs_of_pos hX2_pos_c]
  have hmul0 : |probDyadicAP X a b P - p| * ((dyadicAP X a b).card : ℝ) =
      |(((dyadicAP X a b).filter P).card : ℝ) - p * ((dyadicAP X a b).card : ℝ)| := by
    unfold probDyadicAP
    calc _ = |((((dyadicAP X a b).filter P).card : ℝ) / ((dyadicAP X a b).card : ℝ) - p) * ((dyadicAP X a b).card : ℝ)| := by
          rw [abs_mul, abs_of_pos hdy_pos]
      _ = _ := by rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hdy_pos)]
  have hstep1 := mul_le_mul_of_nonneg_left hX_card_le (abs_nonneg (probApIcc X a b P - p))
  have hstep2 := mul_le_mul_of_nonneg_left hX2_card_le (abs_nonneg (probApIcc (X / 2) a b P - p))
  have hcomb : |probDyadicAP X a b P - p| * ((dyadicAP X a b).card : ℝ) ≤
      (8 * |probApIcc X a b P - p| + 4 * |probApIcc (X / 2) a b P - p|) * ((dyadicAP X a b).card : ℝ) := by
    linarith only [hmul0, hnum, hmul1, hmul2, hstep1, hstep2]
  exact le_of_mul_le_mul_right hcomb hdy_pos

/-- Lifting any bad-event bound from `dyadicOddMod3 X 0 0` to `dyadicAP X a b` (`2 ∣ a`, `Odd b`, `8 a ≤ X`). -/
private theorem probDyadicAP_le_of_dyadicOddMod3 {X a b : ℕ} (ha : 1 ≤ a) (h2a : 2 ∣ a) (hb : Odd b)
    (hX8a : 8 * a ≤ X) (Q : ℕ → Prop) :
    probDyadicAP X a b Q ≤ 4 * (a : ℝ) * probDyadicOddMod3 X 0 0 Q := by
  classical
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hX8R : 8 * (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX8a
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hsub : dyadicAP X a b ⊆ dyadicOddMod3 X 0 0 := by
    intro N hN; simp only [dyadicAP, dyadicOddMod3, Finset.mem_filter] at hN ⊢
    refine ⟨hN.1, ?_, by rw [pow_zero]; exact Subsingleton.elim _ _⟩
    rcases h2a with ⟨k, hk⟩
    have h2 : N % 2 = b % 2 := by
      have := congrArg (· % 2) hN.2
      simpa [hk, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)] using this
    exact Nat.odd_iff.mpr (by rw [h2]; exact Nat.odd_iff.mp hb)
  obtain ⟨hpart, hdisj, _⟩ := apIcc_dyadic_partition_clt X a b 1
  simp only [pow_one, Finset.range_one, Finset.singleton_biUnion, pow_zero, Nat.div_one] at hpart hdisj
  have hcard_eq : ((apIcc X a b).card : ℝ) = ((apIcc (X / 2) a b).card : ℝ) + ((dyadicAP X a b).card : ℝ) := by
    have : (apIcc X a b).card = (apIcc (X / 2) a b).card + (dyadicAP X a b).card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    exact_mod_cast this
  have hbX := card_apIcc_bounds ha X b
  have hbX2 := card_apIcc_bounds ha (X / 2) b
  have hX2_le : ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) / 2 := by
    have : 2 * (X / 2) ≤ X := Nat.mul_div_le X 2
    have hR : 2 * ((X / 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
    linarith only [hR]
  have hdy_ge : (X : ℝ) / (4 * (a : ℝ)) ≤ ((dyadicAP X a b).card : ℝ) := by
    have h1 : ((X / 2 : ℕ) : ℝ) / (a : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) := by
      calc ((X / 2 : ℕ) : ℝ) / (a : ℝ) ≤ ((X : ℝ) / 2) / (a : ℝ) := div_le_div_of_nonneg_right hX2_le (le_of_lt ha_pos)
        _ = (X : ℝ) / (2 * (a : ℝ)) := by ring
    have h2 : (2 : ℝ) ≤ (X : ℝ) / (4 * (a : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith only [hX8R]
    linarith only [hcard_eq, hbX.1, hbX2.2, h1, h2,
      show (X : ℝ) / (a : ℝ) - (X : ℝ) / (2 * (a : ℝ)) = 2 * ((X : ℝ) / (4 * (a : ℝ))) by ring]
  have hdy_pos : (0 : ℝ) < ((dyadicAP X a b).card : ℝ) := lt_of_lt_of_le (by positivity) hdy_ge
  have hodd_le : ((dyadicOddMod3 X 0 0).card : ℝ) ≤ (X : ℝ) := by
    have h1 : (dyadicOddMod3 X 0 0).card ≤ (Finset.Ioc (X / 2) X).card := Finset.card_filter_le _ _
    rw [Nat.card_Ioc] at h1; exact_mod_cast (show (dyadicOddMod3 X 0 0).card ≤ X by omega)
  have hodd_pos : (0 : ℝ) < ((dyadicOddMod3 X 0 0).card : ℝ) :=
    lt_of_lt_of_le hdy_pos (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hfilt : (((dyadicAP X a b).filter Q).card : ℝ) ≤ (((dyadicOddMod3 X 0 0).filter Q).card : ℝ) := by
    apply Nat.cast_le.mpr; exact Finset.card_le_card (Finset.filter_subset_filter Q hsub)
  unfold probDyadicAP probDyadicOddMod3
  have hfilt' : ((((dyadicAP X a b).filter Q).card : ℝ) / ((dyadicAP X a b).card : ℝ)) ≤
      4 * (a : ℝ) * ((((dyadicOddMod3 X 0 0).filter Q).card : ℝ) / ((dyadicOddMod3 X 0 0).card : ℝ)) := by
    have hratio : ((dyadicOddMod3 X 0 0).card : ℝ) / ((dyadicAP X a b).card : ℝ) ≤ 4 * (a : ℝ) := by
      rw [div_le_iff₀ hdy_pos]
      have := mul_le_mul_of_nonneg_left hdy_ge (show 0 ≤ 4 * (a : ℝ) by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at this; linarith only [hodd_le, this]
    calc (((dyadicAP X a b).filter Q).card : ℝ) / ((dyadicAP X a b).card : ℝ)
        ≤ (((dyadicOddMod3 X 0 0).filter Q).card : ℝ) / ((dyadicAP X a b).card : ℝ) :=
          div_le_div_of_nonneg_right hfilt (le_of_lt hdy_pos)
      _ = (((dyadicOddMod3 X 0 0).card : ℝ) / ((dyadicAP X a b).card : ℝ)) *
          ((((dyadicOddMod3 X 0 0).filter Q).card : ℝ) / ((dyadicOddMod3 X 0 0).card : ℝ)) := by
            field_simp [ne_of_gt hdy_pos, ne_of_gt hodd_pos]
      _ ≤ 4 * (a : ℝ) * ((((dyadicOddMod3 X 0 0).filter Q).card : ℝ) / ((dyadicOddMod3 X 0 0).card : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio (div_nonneg (Nat.cast_nonneg _) (le_of_lt hodd_pos))
  convert hfilt'

/-- Fixed-endpoint Syracuse hitting CLT on `dyadicAP X (2^u * 3^v) b` (`u ≥ 1`, `Odd b`),
obtained in 30 lines by subtracting `log_syracuseIter_clt_ap_two_three_pow` at `X` and `X / 2`. -/
private theorem syr_endpoint_clt_dyadicAP_two_three_pow (u v b : ℕ) (hu : 1 ≤ u) (hb : Odd b)
    {ε C_off : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hCoff : 0 ≤ C_off) :
    ∃ (L_end K_end : ℝ), 400 ≤ L_end ∧ 0 < K_end ∧
      ∀ {X m : ℕ} {t : ℝ}, L_end ≤ Real.log (X : ℝ) →
        |t| ≤ 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) →
        |(m : ℝ) - (syrMu * (1 - ε) * Real.log (X : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)))| ≤ C_off →
        |probDyadicAP X (2 ^ u * 3 ^ v) b (fun N => (syracuseIter m N : ℝ) ≤ (N : ℝ) ^ ε) - gaussianCDF t| ≤
          K_end * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := Nat.mul_pos (pow_pos (by norm_num) u) (pow_pos (by norm_num) v)
  have h2a : 2 ∣ a := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    exact ⟨2 ^ u' * 3 ^ v, by dsimp only [a]; ring⟩
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h1ε : 0 < 1 - ε := by linarith
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  have hc_hi_pos : 0 < c_hi := div_pos (by linarith) hlog43_pos
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := div_lt_div_of_pos_right (by linarith) hlog43_pos
  obtain ⟨L_u, K_u, hLu_400, hKu_pos, hu_bd⟩ := syr_endpoint_u_bounds hε0 hε1 le_rfl hCoff
  obtain ⟨K_clt, hKclt_pos, hclt⟩ := log_syracuseIter_clt_ap_two_three_pow u v b hu hb hc_hi_pos hc_hi_lt
  set L_end : ℝ := max L_u (max (Real.log ((8 * a : ℕ) : ℝ) + 4) (max (Real.log (c_hi + 2) + 4) 400))
  set K_end : ℝ := 12 * K_clt * 4 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) + K_u
  refine ⟨L_end, K_end, le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)), by have := syrMu_pos; positivity, ?_⟩
  intro X m t hlogX_ge ht_bd hm_bd
  have hLu : L_u ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
  have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans hLu_400 hLu
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX8a : 8 * a ≤ X := by
    have h1 : Real.log ((8 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
      have := le_trans (le_max_left _ _) (le_max_right _ _) |> fun h => le_trans h hlogX_ge; linarith
    have hR : ((8 * a : ℕ) : ℝ) ≤ (X : ℝ) := (Real.log_le_log_iff (by positivity) (by
      by_contra h0; push Not at h0; have : X = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg X)
      rw [this, Nat.cast_zero, Real.log_zero] at hlogX_pos; linarith)).mp h1
    exact_mod_cast hR
  have hX2 : 2 ≤ X := by omega
  have hX2_2 : 2 ≤ X / 2 := by omega
  have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
    have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
    have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
  obtain ⟨hm1, hm_hi_half, hm_lo, u_lo, u_hi, hulo_t, huhi_t, hpw⟩ := hu_bd hLu ht_bd (s := 0) (by simp) hm_bd
  have hm_hi : m ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ :=
    le_trans hm_hi_half (Nat.floor_mono (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast (show 0 < X / 2 by omega)) (by exact_mod_cast Nat.div_le_self X 2))
      (le_of_lt hc_hi_pos)))
  have hodd_ap : ∀ N ∈ dyadicAP X a b, Odd N := by
    intro N hN; rcases h2a with ⟨k, hk⟩
    have h2 : N % 2 = b % 2 := by
      have := congrArg (· % 2) (Finset.mem_filter.mp hN).2
      simpa [hk, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)] using this
    exact Nat.odd_iff.mpr (by rw [h2]; exact Nat.odd_iff.mp hb)
  have hmono_lo : probDyadicAP X a b (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ u_lo) ≤
      probDyadicAP X a b (fun N => (syracuseIter m N : ℝ) ≤ (N : ℝ) ^ ε) := by
    apply probDyadicAP_mono_clt; intro N hN hP
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1 with ⟨hlo, hhi⟩
    simpa [Real.exp_zero, one_mul] using (hpw N hlo hhi (hodd_ap N hN)).1 hP
  have hmono_hi : probDyadicAP X a b (fun N => (syracuseIter m N : ℝ) ≤ (N : ℝ) ^ ε) ≤
      probDyadicAP X a b (fun N =>
        (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
          (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ u_hi) := by
    apply probDyadicAP_mono_clt; intro N hN hS
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1 with ⟨hlo, hhi⟩
    exact (hpw N hlo hhi (hodd_ap N hN)).2 (by simpa [Real.exp_zero, one_mul] using hS)
  have hdy_clt : ∀ w : ℝ,
      |probDyadicAP X a b (fun N =>
          (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
            (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ w) - gaussianCDF w| ≤
        12 * K_clt * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) := by
    intro w
    have hsub := probDyadicAP_sub_le_of_apIcc ha1 hX8a (b := b) (fun N =>
      (Real.log (syracuseIter m N : ℝ) - (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
        (Real.sqrt (2 * (m : ℝ)) * Real.log 2) ≤ w) (gaussianCDF w)
    have h1 := hclt hX2 hm1 hm_hi w
    have h2 := hclt hX2_2 hm1 hm_hi_half w
    dsimp only [a] at hsub
    linarith only [hsub, h1, h2,
      show 8 * (K_clt * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ)) +
        4 * (K_clt * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ)) =
        12 * K_clt * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) by ring]
  have hlogm2_le : Real.log ((m : ℝ) + 2) ≤ 4 * Real.log (Real.log (X : ℝ)) := by
    have hm_le : (m : ℝ) + 2 ≤ (c_hi + 2) * Real.log (X : ℝ) := by
      have h1 : (m : ℝ) ≤ c_hi * Real.log (X : ℝ) := le_trans (Nat.cast_le.mpr hm_hi) (Nat.floor_le (by positivity))
      linarith only [h1, hlogX_400]
    have h1 := Real.log_le_log (by positivity) hm_le
    rw [Real.log_mul (by positivity) (ne_of_gt hlogX_pos)] at h1
    have h2 : Real.log (c_hi + 2) ≤ Real.log (X : ℝ) := by
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)) |> fun h => le_trans h hlogX_ge; linarith
    have h3 : Real.log (c_hi + 2) ≤ 3 * Real.log (Real.log (X : ℝ)) := by
      -- Even cleaner: `c_hi + 2 ≤ (1/log(4/3)) + 2 ≤ 6`, so `log (c_hi + 2) ≤ log 6 ≤ 3`!
      have hc6 : c_hi + 2 ≤ 6 := by
        have h43 := log_four_thirds_gt_quarter
        have h14 : 1 / Real.log (4 / 3 : ℝ) < 4 := by rw [div_lt_iff₀ hlog43_pos]; linarith
        linarith only [hc_hi_lt, h14]
      have hlog6 : Real.log (c_hi + 2) ≤ 3 := by
        have hle := Real.log_le_log (by positivity) (le_trans hc6 (show (6 : ℝ) ≤ Real.exp 3 by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith))
        rwa [Real.log_exp] at hle
      linarith only [hlog6, hloglog_ge]
    linarith only [h1, h3]
  have hclt_rate : 12 * K_clt * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ) ≤
      (12 * K_clt * 4 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
        Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
    have hrtm_ge : Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_mul (by have := syrMu_pos; positivity)]
      exact Real.sqrt_le_sqrt (by linarith only [hm_lo,
        show (1 / 2 : ℝ) * syrMu * (1 - ε) * Real.log (X : ℝ) = ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.log (X : ℝ) by ring])
    calc 12 * K_clt * Real.log ((m : ℝ) + 2) / Real.sqrt (m : ℝ)
        ≤ 12 * K_clt * (4 * Real.log (Real.log (X : ℝ))) /
            (Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε)) * Real.sqrt (Real.log (X : ℝ))) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogm2_le (by positivity))
            (by have := syrMu_pos; positivity) hrtm_ge
      _ = (12 * K_clt * 4 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) *
            Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
          field_simp [ne_of_gt (Real.sqrt_pos.mpr (show 0 < (1 / 2 : ℝ) * syrMu * (1 - ε) by have := syrMu_pos; positivity)),
            ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
  have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by
    rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
  have hlip_lo : |gaussianCDF u_lo - gaussianCDF t| ≤ K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
    linarith only [gaussianCDF_lipschitz u_lo t, mul_le_mul hinv1 hulo_t (abs_nonneg _) (by norm_num)]
  have hlip_hi : |gaussianCDF u_hi - gaussianCDF t| ≤ K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
    linarith only [gaussianCDF_lipschitz u_hi t, mul_le_mul hinv1 huhi_t (abs_nonneg _) (by norm_num)]
  have hrew : K_end * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
      (12 * K_clt * 4 / Real.sqrt ((1 / 2 : ℝ) * syrMu * (1 - ε))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
      K_u * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by dsimp only [K_end]; ring
  exact abs_le.mpr ⟨by linarith only [hmono_lo, (abs_le.mp (hdy_clt u_lo)).1, (abs_le.mp hlip_lo).1, hclt_rate, hrew],
    by linarith only [hmono_hi, (abs_le.mp (hdy_clt u_hi)).2, (abs_le.mp hlip_hi).2, hclt_rate, hrew]⟩

/-- Dyadic Syracuse Stopping-Time CLT on `dyadicAP X (2^u * 3^v) b` (`u ≥ 1`, `Odd b`). -/
private theorem lagarias_weiss_syracuse_eps_clt_dyadicAP_two_three_pow (u v b : ℕ) (hu : 1 ≤ u) (hb : Odd b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probDyadicAP X (2 ^ u * 3 ^ v) b (fun N =>
            ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := Nat.mul_pos (pow_pos (by norm_num) u) (pow_pos (by norm_num) v)
  have h2a : 2 ∣ a := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    exact ⟨2 ^ u' * 3 ^ v, by dsimp only [a]; ring⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ε : 0 < 1 - ε := by linarith
  set C_dx : ℝ := syrMu * Real.log 2 + 2
  set C_off : ℝ := C_dx + 2
  set C_m : ℝ := 4 * syrSigma * Real.sqrt (1 - ε) + C_off
  obtain ⟨L_dx, _, hdx⟩ := syr_stop_time_dx_bound hε0 hε1
  obtain ⟨L_end, K_end, _, hKend_pos, hend⟩ :=
    syr_endpoint_clt_dyadicAP_two_three_pow u v b hu hb hε0 hε1 (show 0 ≤ C_off by have := syrMu_pos; positivity)
  obtain ⟨K_gap, hKgap_pos, hgap⟩ :=
    first_passage_gap_dyadicOddMod3 hε0 hε1 le_rfl (show 0 ≤ C_m by have := syrSigma_pos; have := syrMu_pos; positivity)
  obtain ⟨L_rt, _, hbd_rt⟩ := sqrt_mul_log_le_mul_clt
    (c := (1 - ε) / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ))) (by have := syrSigma_pos; have := syrMu_pos; have := log_four_thirds_pos_clt; positivity)
  set L_min : ℝ := max (max (max L_dx L_end) (max L_rt (Real.log ((8 * a : ℕ) : ℝ) + 4)))
    (max 400 (16 * (C_off + 10) / (1 - ε)))
  have hll4_pos : 0 < Real.log (Real.log (4 : ℝ)) := by
    apply Real.log_pos; have := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < 4 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  set K_mid : ℝ := K_end + 4 * (a : ℝ) * K_gap
  set K : ℝ := max (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun {X} hX4 t => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hllX_ge4 : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll4_pos hllX_ge4
  set E_stop : ℝ → ℕ → Prop := fun w N =>
    ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
        w * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
      (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hLdx : L_dx ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge))
    have hLend : L_end ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge))
    have hLrt : L_rt ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hX8a : 8 * a ≤ X := by
      have h1 : Real.log ((8 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge)); linarith
      have hR : ((8 * a : ℕ) : ℝ) ≤ (X : ℝ) := (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
      exact_mod_cast hR
    have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    set t₀ : ℝ := 4 * Real.sqrt (Real.log (Real.log (X : ℝ)))
    have ht₀_ge1 : 1 ≤ t₀ := by
      have : 1 ≤ Real.sqrt (Real.log (Real.log (X : ℝ))) := by have := Real.sqrt_le_sqrt hloglog_ge; rwa [Real.sqrt_one] at this
      dsimp only [t₀]; linarith
    have hmid : ∀ w : ℝ, |w| ≤ t₀ →
        |probDyadicAP X a b (E_stop w) - gaussianCDF w| ≤
          K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      intro w hw
      set T_X : ℝ := syrMu * (1 - ε) * Real.log (X : ℝ) + w * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))
      have hTX_ge : C_dx + 1 ≤ T_X := by
        have h16 : 16 * (C_off + 10) / (1 - ε) ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
        have hC16 : C_off + 10 ≤ ((1 - ε) / 16) * Real.log (X : ℝ) := by have := (div_le_iff₀ h1ε).mp h16; linarith
        have hW_bd : 4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) ≤
            ((1 - ε) / 4) * Real.log (X : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left (hbd_rt (Real.log (X : ℝ)) hLrt)
            (show 0 ≤ (C_m + 1) * Real.log (4 / 3 : ℝ) by have := syrSigma_pos; have := syrMu_pos; have := log_four_thirds_pos_clt; positivity)
          have hrew : (C_m + 1) * Real.log (4 / 3 : ℝ) * ((1 - ε) / (4 * (C_m + 1) * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
              ((1 - ε) / 4) * Real.log (X : ℝ) := by
            field_simp [show C_m + 1 ≠ 0 by have := syrSigma_pos; have := syrMu_pos; positivity, ne_of_gt log_four_thirds_pos_clt]
          have hle : 4 * syrSigma * Real.sqrt (1 - ε) ≤ C_m + 1 := by
            dsimp only [C_m, C_off, C_dx]; linarith [mul_pos syrMu_pos hlog2_pos]
          have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (le_of_lt log_four_thirds_pos_clt))
            (Real.sqrt_nonneg (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))
          linarith only [h1, hrew, h2,
            show 4 * syrSigma * Real.sqrt (1 - ε) * Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
              4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) by ring]
        have hw_mul : -(4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) ≤
            w * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) := by
          have h1 : |w * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))| ≤
              4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
            rw [abs_mul, abs_mul, abs_of_pos syrSigma_pos, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (le_of_lt h1ε),
              Real.sqrt_mul (le_of_lt hlogX_pos)]
            have hm := mul_le_mul_of_nonneg_right hw (show 0 ≤ syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) by have := syrSigma_pos; positivity)
            dsimp only [t₀] at hm
            linarith only [hm,
              show 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) =
                4 * syrSigma * Real.sqrt (1 - ε) * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (Real.log (X : ℝ)))) by ring,
              show |w| * syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) =
                |w| * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) by ring]
          exact (abs_le.mp h1).1
        rw [← mul_le_mul_iff_right₀ log_four_thirds_pos_clt]
        have hsyr_mul : syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε) * Real.log (X : ℝ) := by
          unfold syrMu; field_simp [ne_of_gt log_four_thirds_pos_clt]
        have hCdx_nn : 0 ≤ C_dx + 1 := by dsimp only [C_dx]; have := syrMu_pos; positivity
        have hCdx_le : (C_dx + 1) * Real.log (4 / 3 : ℝ) ≤ C_off + 10 := by dsimp only [C_off]; nlinarith only [hCdx_nn, log_four_thirds_lt_one_clt]
        have hm_w := mul_le_mul_of_nonneg_right hw_mul (le_of_lt log_four_thirds_pos_clt)
        dsimp only [T_X]
        linarith only [hsyr_mul, hW_bd, hC16, hCdx_le, hm_w, mul_pos h1ε hlogX_pos,
          show (syrMu * (1 - ε) * Real.log (X : ℝ) + w * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) +
            w * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) * Real.log (4 / 3 : ℝ) by ring,
          show -(4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) * Real.log (4 / 3 : ℝ) =
            -(4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) * Real.log (4 / 3 : ℝ)) by ring]
      set m_lo : ℕ := ⌊T_X - C_dx⌋₊
      set m_hi : ℕ := ⌊T_X + C_dx⌋₊
      have hmlo_off : |(m_lo : ℝ) - T_X| ≤ C_off := by
        have h1 := Nat.floor_le (show 0 ≤ T_X - C_dx by linarith only [hTX_ge])
        have h2 := Nat.lt_floor_add_one (T_X - C_dx)
        have hCdx_nn : 0 ≤ C_dx := by dsimp only [C_dx]; have := syrMu_pos; positivity
        dsimp only [m_lo, C_off] at h1 h2 ⊢; exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1, hCdx_nn]⟩
      have hmhi_off : |(m_hi : ℝ) - T_X| ≤ C_off := by
        have hCdx_nn : 0 ≤ C_dx := by dsimp only [C_dx]; have := syrMu_pos; positivity
        have h1 := Nat.floor_le (show 0 ≤ T_X + C_dx by linarith only [hTX_ge, hCdx_nn])
        have h2 := Nat.lt_floor_add_one (T_X + C_dx)
        dsimp only [m_hi, C_off] at h1 h2 ⊢; exact abs_le.mpr ⟨by linarith only [h2, hCdx_nn], by linarith only [h1]⟩
      have hlo_sub : probDyadicAP X a b (fun N => (syracuseIter m_lo N : ℝ) ≤ (N : ℝ) ^ ε) ≤ probDyadicAP X a b (E_stop w) := by
        apply probDyadicAP_mono_clt; intro N hN hS
        rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1 with ⟨hlo, hhi⟩
        have hdxN := hdx hLdx hlo hhi hw
        have hfl := Nat.floor_le (show 0 ≤ T_X - C_dx by linarith only [hTX_ge])
        exact ⟨m_lo, by dsimp only [m_lo, T_X, C_dx] at hfl hdxN ⊢; linarith only [hfl, (abs_le.mp hdxN).1], hS⟩
      set B_lo : ℝ := ((X : ℝ) / 2) ^ ε
      set B_hi : ℝ := (X : ℝ) ^ ε
      have hhi_sub : probDyadicAP X a b (E_stop w) ≤
          probDyadicAP X a b (fun N => (syracuseIter m_hi N : ℝ) ≤ (N : ℝ) ^ ε) +
          probDyadicAP X a b (fun N => (∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B_hi) ∧ B_lo < (syracuseIter m_hi N : ℝ)) := by
        apply probDyadicAP_le_add_clt; intro N hN ⟨j, hjle, hjS⟩
        by_cases hmS : (syracuseIter m_hi N : ℝ) ≤ (N : ℝ) ^ ε
        · exact Or.inl hmS
        · right
          rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1 with ⟨hlo, hhi⟩
          have hdxN := hdx hLdx hlo hhi hw
          have hj_mhi : j ≤ m_hi := Nat.le_floor (by dsimp only [T_X, C_dx] at hdxN ⊢; linarith only [hjle, (abs_le.mp hdxN).2])
          have hN_gt : (X : ℝ) / 2 < (N : ℝ) := by
            have : X < 2 * N := by omega
            have hR : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast this
            linarith only [hR]
          have hB_le : (N : ℝ) ^ ε ≤ B_hi := Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hhi) (le_of_lt hε0)
          have hB_ge : B_lo ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) (le_of_lt hN_gt) (le_of_lt hε0)
          exact ⟨⟨j, hj_mhi, le_trans hjS hB_le⟩, lt_of_le_of_lt hB_ge (not_le.mp hmS)⟩
      have hend_lo := hend hLend hw hmlo_off
      have hend_hi := hend hLend hw hmhi_off
      have hgap_ap := probDyadicAP_le_of_dyadicOddMod3 ha1 h2a hb hX8a
        (fun N => (∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B_hi) ∧ B_lo < (syracuseIter m_hi N : ℝ))
      have hBlo_pos : 0 < B_lo := by positivity
      have hBlo_hi : B_lo ≤ B_hi := Real.rpow_le_rpow (by positivity) (by linarith [show (0 : ℝ) < (X : ℝ) by positivity]) (le_of_lt hε0)
      have hBgap : Real.log B_hi - Real.log B_lo ≤ 1 := by
        dsimp only [B_lo, B_hi]; rw [Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_div (by positivity) (by norm_num)]
        have hlog2_lt1 : Real.log 2 < 1 := by
          have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
          rwa [Real.log_exp] at this
        nlinarith only [hε0, hε1, hlog2_pos, hlog2_lt1]
      have hBhi_le : Real.log B_hi ≤ ε * Real.log (X : ℝ) + 0 * Real.log (Real.log (X : ℝ)) + 3 := by
        dsimp only [B_hi]; rw [Real.log_rpow (by positivity)]; linarith
      have hmhi_M0 : |(m_hi : ℝ) - syrMu * (1 - ε) * Real.log (X : ℝ)| ≤
          C_m * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) + 10 := by
        have h1 : |w * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ))| ≤
            4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          rw [abs_mul, abs_mul, abs_of_pos syrSigma_pos, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul (le_of_lt h1ε),
            Real.sqrt_mul (le_of_lt hlogX_pos)]
          have hm := mul_le_mul_of_nonneg_right hw (show 0 ≤ syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) by have := syrSigma_pos; positivity)
          dsimp only [t₀] at hm
          linarith only [hm,
            show 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) =
              4 * syrSigma * Real.sqrt (1 - ε) * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (Real.log (X : ℝ)))) by ring,
            show |w| * syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ))) =
              |w| * (syrSigma * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ)))) by ring]
        have htri := abs_sub_le (m_hi : ℝ) T_X (syrMu * (1 - ε) * Real.log (X : ℝ))
        have hsub : T_X - syrMu * (1 - ε) * Real.log (X : ℝ) = w * syrSigma * Real.sqrt ((1 - ε) * Real.log (X : ℝ)) := by
          dsimp only [T_X]; ring
        rw [hsub] at htri
        have hW_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)) by nlinarith only [hlogX_400, hloglog_ge])
          rwa [Real.sqrt_one] at this
        have hC_mul : C_off ≤ C_off * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) := by
          have : 0 ≤ C_off := by dsimp only [C_off, C_dx]; have := syrMu_pos; positivity
          nlinarith only [this, hW_ge1]
        dsimp only [C_m]
        linarith only [htri, hmhi_off, h1, hC_mul,
          show (4 * syrSigma * Real.sqrt (1 - ε) + C_off) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) =
            4 * syrSigma * Real.sqrt (1 - ε) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) +
            C_off * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) by ring]
      have hgap_bd := mul_le_mul_of_nonneg_left (hgap hX4 hBlo_pos hBlo_hi hBgap hBhi_le hmhi_M0) (show 0 ≤ 4 * (a : ℝ) by positivity)
      have hrew : K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
          K_end * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
          4 * (a : ℝ) * (K_gap * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) := by dsimp only [K_mid]; ring
      have hgap_nn : 0 ≤ 4 * (a : ℝ) * (K_gap * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) := by positivity
      exact abs_le.mpr ⟨by linarith only [hlo_sub, (abs_le.mp hend_lo).1, hrew, hgap_nn],
        by linarith only [hhi_sub, (abs_le.mp hend_hi).2, hgap_ap, hgap_bd, hrew]⟩
    have hgtail : Real.exp (-(t₀ ^ 2 / 2)) ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have ht2 : t₀ ^ 2 / 2 = 8 * Real.log (Real.log (X : ℝ)) := by dsimp only [t₀]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      rw [ht2, show -(8 * Real.log (Real.log (X : ℝ))) = Real.log (Real.log (X : ℝ)) * (-8) by ring, ← Real.rpow_def_of_pos hlogX_pos]
      have h1 : (Real.log (X : ℝ)) ^ (-(8 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (Real.log (X : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (Real.log (X : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogX_pos), ← Real.sqrt_eq_rpow, inv_eq_one_div]
      linarith only [h1, h2, div_le_div_of_nonneg_right hloglog_ge (Real.sqrt_nonneg (Real.log (X : ℝ)))]
    have hK_mid2 : (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) ≤
        K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2))
        (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
      linarith only [this,
        show (K_mid + 2) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
          (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring,
        show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
          K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    have hE_mono : ∀ {w₁ w₂ : ℝ}, w₁ ≤ w₂ → probDyadicAP X a b (E_stop w₁) ≤ probDyadicAP X a b (E_stop w₂) := by
      intro w₁ w₂ hw; apply probDyadicAP_mono_clt; intro N _ ⟨j, hjle, hjS⟩
      have hm := mul_le_mul_of_nonneg_right hw (show 0 ≤ syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) by have := syrSigma_pos; positivity)
      exact ⟨j, by linarith only [hjle, hm,
        show w₁ * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) = w₁ * (syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) by ring,
        show w₂ * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) = w₂ * (syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) by ring], hjS⟩
    by_cases ht_abs : |t| ≤ t₀
    · have h1 := hmid t ht_abs
      have hnn : 0 ≤ 2 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
      linarith only [h1, hK_mid2, hnn,
        show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
          K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
          2 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    · push Not at ht_abs
      rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at ht_abs; linarith) with ht_neg | ht_pos
      · have ht_le : t ≤ -t₀ := by rw [abs_of_neg ht_neg] at ht_abs; linarith
        have h1 := hmid (-t₀) (by rw [abs_neg, abs_of_pos (by linarith)])
        have h2 := hE_mono ht_le; have h3 := gaussianCDF_neg_le ht₀_ge1; have h4 := gaussianCDF_mono ht_le
        have hp0 := probDyadicAP_nonneg X a b (E_stop t); have hq0 := (gaussianCDF_pos_and_lt_one t).1
        have hrate_nn : 0 ≤ K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have hrate0 : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have habs : |probDyadicAP X a b (E_stop t) - gaussianCDF t| ≤
            (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
          abs_le.mpr ⟨by linarith only [hp0, h4, h3, hgtail, hrate_nn, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
                2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring],
            by linarith only [h2, (abs_le.mp h1).2, h3, hgtail, hq0, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
                2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring]⟩
        exact le_trans habs hK_mid2
      · have ht_ge : t₀ ≤ t := by rw [abs_of_pos ht_pos] at ht_abs; linarith
        have h1 := hmid t₀ (by rw [abs_of_pos (by linarith)])
        have h2 := hE_mono ht_ge; have h3 := one_sub_gaussianCDF_le ht₀_ge1; have h4 := gaussianCDF_mono ht_ge
        have hp1 := probDyadicAP_le_one X a b (E_stop t); have hq1 := (gaussianCDF_pos_and_lt_one t).2
        have hrate_nn : 0 ≤ K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have hrate0 : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have habs : |probDyadicAP X a b (E_stop t) - gaussianCDF t| ≤
            (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
          abs_le.mpr ⟨by linarith only [h2, (abs_le.mp h1).1, h3, hgtail, hq1, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
                2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring],
            by linarith only [hp1, h4, h3, hgtail, hrate_nn, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
                2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring]⟩
        exact le_trans habs hK_mid2
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) *
        Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt L_min := Real.sqrt_le_sqrt (le_of_lt hlt)
      have hrat : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ)) := (one_le_div hll4_pos).mpr hllX_ge4
      have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg L_min)
      linarith only [hrt, hm,
        show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) =
          Real.sqrt L_min * (Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ))) by ring]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2))
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    have habs1 : |probDyadicAP X a b (E_stop t) - gaussianCDF t| ≤ 1 := by
      have hp0 := probDyadicAP_nonneg X a b (E_stop t); have hp1 := probDyadicAP_le_one X a b (E_stop t)
      have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith only [hp0, hq.2], by linarith only [hp1, hq.1]⟩
    linarith only [habs1, h1, h2,
      show K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
        K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring,
      show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]

/-- **Theorem 7.1 (Syracuse `N^ε`-Stopping-Time Gaussian CLT along EVERY `2^u 3^v`-AP)**:
For EVERY `u ≥ 1`, `v : ℕ`, odd `b`, and `0 < ε < 1`, the Syracuse stopping time to `N^ε` along
`N ≡ b (mod 2^u 3^v)` obeys the Lagarias–Weiss Gaussian CLT at rate `O_{ε, u, v}((log log X) / √(log X))`! -/
theorem lagarias_weiss_syracuse_eps_clt_ap_two_three_pow (u v b : ℕ) (hu : 1 ≤ u) (hb : Odd b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probApIcc X (2 ^ u * 3 ^ v) b (fun N =>
            ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
                t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := Nat.mul_pos (pow_pos (by norm_num) u) (pow_pos (by norm_num) v)
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K_dy, hKdy_pos, hdy⟩ := lagarias_weiss_syracuse_eps_clt_dyadicAP_two_three_pow u v b hu hb hε0 hε1
  have hll4_pos : 0 < Real.log (Real.log (4 : ℝ)) := by
    apply Real.log_pos; have := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < 4 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  set L_min : ℝ := max 100 (2 * Real.log ((32 * a : ℕ) : ℝ) + 10)
  set K : ℝ := max (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (2 * K_dy + 8)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun {X} hX4 t => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hllX_ge4 : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll4_pos hllX_ge4
  set P : ℕ → Prop := fun N =>
    ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) +
        t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
      (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlarge
    have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_100]
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    set K_sh : ℕ := ⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have h2K_gt : Real.log (X : ℝ) < (2 : ℝ) ^ K_sh := by
      have h1 := Nat.lt_floor_add_one (Real.log (Real.log (X : ℝ)) / Real.log 2)
      have hcast : (K_sh : ℝ) = (⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) + 1 := by push_cast [K_sh]; rfl
      have h2 : Real.log (Real.log (X : ℝ)) < (K_sh : ℝ) * Real.log 2 :=
        (div_lt_iff₀ hlog2_pos).mp (by linarith only [h1, hcast])
      have h3 := Real.exp_lt_exp.mpr h2
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h3; exact h3
    have h2K_le : (2 : ℝ) ^ K_sh ≤ 2 * Real.log (X : ℝ) := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2)
      have h1 : (⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ Real.log (Real.log (X : ℝ)) :=
        (le_div_iff₀ hlog2_pos).mp hfl
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      dsimp only [K_sh]; rw [pow_succ]; linarith only [h2]
    have hlog_le_X8a : 2 * Real.log (X : ℝ) ≤ (X : ℝ) / (8 * (a : ℝ)) := by
      have h32a_sq : (32 * (a : ℝ)) ^ 2 ≤ (X : ℝ) := by
        have h1 : Real.log ((32 * (a : ℝ)) ^ 2) ≤ Real.log (X : ℝ) := by
          rw [Real.log_pow, Nat.cast_ofNat]
          have h2 : 2 * Real.log ((32 * a : ℕ) : ℝ) + 10 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
          push_cast at h2; linarith only [h2]
        exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
      have hsq : Real.log (X : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := log_le_two_sqrt_clt (by positivity)
      have hrt : 32 * (a : ℝ) ≤ Real.sqrt (X : ℝ) := by
        have := Real.sqrt_le_sqrt h32a_sq; rwa [Real.sqrt_sq (by positivity)] at this
      have hmul : 32 * (a : ℝ) * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
        have := mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg (X : ℝ))
        rwa [Real.mul_self_sqrt (by positivity)] at this
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hsq, hmul, ha_pos]
    have hcard_pos : 0 < (apIcc X a b).card := by
      have hb := (card_apIcc_bounds ha1 X b).1
      have hR : (0 : ℝ) < ((apIcc X a b).card : ℝ) := by
        have hprod := (le_div_iff₀ (show 0 < 8 * (a : ℝ) by positivity)).mp hlog_le_X8a
        have : (16 : ℝ) ≤ (X : ℝ) / (a : ℝ) := by rw [le_div_iff₀ ha_pos]; nlinarith only [hprod, hlogX_100, ha_pos]
        linarith only [hb, this]
      exact_mod_cast hR
    have hshells : ∀ k < K_sh,
        |probDyadicAP (X / 2 ^ k) a b P - gaussianCDF t| ≤
          2 * K_dy * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      intro k hk
      set Xk := X / 2 ^ k
      have h2k_le : (2 : ℝ) ^ k ≤ 2 * Real.log (X : ℝ) := le_trans (pow_le_pow_right₀ (by norm_num) (le_of_lt hk)) h2K_le
      have hXk_ge : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (Xk : ℝ) := by
        have h1 : (X : ℝ) / (2 : ℝ) ^ k - 1 ≤ (Xk : ℝ) := by
          have hnat : X < 2 ^ k * (Xk + 1) := by
            have := Nat.div_add_mod X (2 ^ k); have hmod := Nat.mod_lt X (show 0 < 2 ^ k by positivity)
            dsimp only [Xk]; nlinarith
          have hR : (X : ℝ) < ((Xk : ℝ) + 1) * (2 : ℝ) ^ k := by
            have h' : (X : ℝ) < (2 : ℝ) ^ k * ((Xk : ℝ) + 1) := by exact_mod_cast hnat
            linarith only [h', mul_comm ((2 : ℝ) ^ k) ((Xk : ℝ) + 1)]
          linarith only [(div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ k by positivity)).mpr hR]
        have h2 : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (X : ℝ) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2k_le
        have h3 : (1 : ℝ) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by
          rw [one_le_div (by positivity)]
          have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
          have hprod := (le_div_iff₀ (show 0 < 8 * (a : ℝ) by positivity)).mp hlog_le_X8a
          nlinarith only [ha1R, hprod, hlogX_100]
        linarith only [h1, h2, h3, show (X : ℝ) / (2 * Real.log (X : ℝ)) = 2 * ((X : ℝ) / (4 * Real.log (X : ℝ))) by ring]
      have hXk4 : 4 ≤ Xk := by
        have hR : (4 : ℝ) ≤ (Xk : ℝ) := by
          have : (4 : ℝ) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by
            rw [le_div_iff₀ (by positivity)]
            have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
            have hprod := (le_div_iff₀ (show 0 < 8 * (a : ℝ) by positivity)).mp hlog_le_X8a
            nlinarith only [ha1R, hprod, hlogX_100]
          linarith only [hXk_ge, this]
        exact_mod_cast hR
      have hlogXk_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hXk_ge
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at h1
        have hlog8 : Real.log 8 ≤ 3 := by
          have h3 : (8 : ℝ) ≤ Real.exp 3 := by
            have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 4
            simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
          have := Real.log_le_log (by norm_num : (0 : ℝ) < 8) h3; rwa [Real.log_exp] at this
        have hll_le : Real.log (Real.log (X : ℝ)) ≤ (1 / 4) * Real.log (X : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show 0 < Real.log (X : ℝ) / 8 by linarith)
          rw [Real.log_div (ne_of_gt hlogX_pos) (by norm_num)] at this
          linarith only [this, hlog8, hlogX_100]
        have hlog4 : Real.log 4 ≤ 3 := le_trans (Real.log_le_log (by norm_num) (by norm_num)) hlog8
        linarith only [h1, hll_le, hlog4, hlogX_100]
      have hlogXk_le : Real.log (Xk : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < Xk by omega)) (by exact_mod_cast Nat.div_le_self X (2 ^ k))
      have hdy_k := hdy hXk4 t
      have hll_le : Real.log (Real.log (Xk : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
        Real.log_le_log (by linarith only [hlogXk_ge, hlogX_100]) hlogXk_le
      have hrt_ge : (1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (Real.log (Xk : ℝ)) := by
        have h2 := Real.sqrt_le_sqrt (show (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) by linarith only [hlogXk_ge, hlogX_100])
        rw [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
        exact h2
      have hfrac : Real.log (Real.log (Xk : ℝ)) / Real.sqrt (Real.log (Xk : ℝ)) ≤
          2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) := by
        calc Real.log (Real.log (Xk : ℝ)) / Real.sqrt (Real.log (Xk : ℝ))
            ≤ Real.log (Real.log (X : ℝ)) / ((1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ))) :=
              div_le_div₀ (by linarith only [hloglog_ge]) hll_le (by positivity) hrt_ge
          _ = 2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) := by
              field_simp [ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
      have hmul := mul_le_mul_of_nonneg_left hfrac (le_of_lt hKdy_pos)
      linarith only [hdy_k, hmul,
        show K_dy * Real.log (Real.log (Xk : ℝ)) / Real.sqrt (Real.log (Xk : ℝ)) =
          K_dy * (Real.log (Real.log (Xk : ℝ)) / Real.sqrt (Real.log (Xk : ℝ))) by ring,
        show K_dy * (2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)))) =
          2 * K_dy * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    have hq := gaussianCDF_pos_and_lt_one t
    have hlift := probApIcc_sub_le_of_dyadic_clt (K := K_sh) hcard_pos P (le_of_lt hq.1) (le_of_lt hq.2) (by positivity) hshells
    have hcore : ((apIcc (X / 2 ^ K_sh) a b).card : ℝ) / ((apIcc X a b).card : ℝ) ≤
        8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have hb_top := (card_apIcc_bounds ha1 (X / 2 ^ K_sh) b).2
      have hb_bot := (card_apIcc_bounds ha1 X b).1
      have htop_le : ((apIcc (X / 2 ^ K_sh) a b).card : ℝ) ≤ 2 * (X : ℝ) / ((a : ℝ) * Real.log (X : ℝ)) := by
        have h1 : ((X / 2 ^ K_sh : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K_sh := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self X (2 ^ K_sh)
        have h2 : (X : ℝ) / (2 : ℝ) ^ K_sh ≤ (X : ℝ) / Real.log (X : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogX_pos (le_of_lt h2K_gt)
        have h3 : ((X / 2 ^ K_sh : ℕ) : ℝ) / (a : ℝ) ≤ (X : ℝ) / ((a : ℝ) * Real.log (X : ℝ)) := by
          calc ((X / 2 ^ K_sh : ℕ) : ℝ) / (a : ℝ) ≤ ((X : ℝ) / Real.log (X : ℝ)) / (a : ℝ) :=
                div_le_div_of_nonneg_right (le_trans h1 h2) (le_of_lt ha_pos)
            _ = (X : ℝ) / ((a : ℝ) * Real.log (X : ℝ)) := by ring
        have h4 : (1 : ℝ) ≤ (X : ℝ) / ((a : ℝ) * Real.log (X : ℝ)) := by
          rw [one_le_div (by positivity)]
          have := (le_div_iff₀ (show 0 < 8 * (a : ℝ) by positivity)).mp hlog_le_X8a
          linarith only [this, mul_pos ha_pos hlogX_pos]
        linarith only [hb_top, h3, h4, show 2 * (X : ℝ) / ((a : ℝ) * Real.log (X : ℝ)) = 2 * ((X : ℝ) / ((a : ℝ) * Real.log (X : ℝ))) by ring]
      have hbot_ge : (X : ℝ) / (2 * (a : ℝ)) ≤ ((apIcc X a b).card : ℝ) := by
        have h1 : (1 : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) := by
          rw [one_le_div (by positivity)]
          have := (le_div_iff₀ (show 0 < 8 * (a : ℝ) by positivity)).mp hlog_le_X8a
          nlinarith only [this, hlogX_100, ha_pos]
        linarith only [hb_bot, h1, show (X : ℝ) / (a : ℝ) = 2 * ((X : ℝ) / (2 * (a : ℝ))) by ring]
      have hstep : ((apIcc (X / 2 ^ K_sh) a b).card : ℝ) / ((apIcc X a b).card : ℝ) ≤ 4 / Real.log (X : ℝ) := by
        calc _ ≤ (2 * (X : ℝ) / ((a : ℝ) * Real.log (X : ℝ))) / ((X : ℝ) / (2 * (a : ℝ))) :=
              div_le_div₀ (by positivity) htop_le (by positivity) hbot_ge
          _ = 4 / Real.log (X : ℝ) := by field_simp [show (X : ℝ) ≠ 0 by positivity, ne_of_gt ha_pos, ne_of_gt hlogX_pos]; ring
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
        have := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 by nlinarith only [hlogX_100])
        rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
      have h4_le : 4 / Real.log (X : ℝ) ≤ 8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
        rw [div_le_div_iff₀ hlogX_pos (Real.sqrt_pos.mpr hlogX_pos)]; nlinarith only [hrt, hloglog_ge, hlogX_100]
      linarith only [hstep, h4_le]
    have hK_ge := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (2 * K_dy + 8))
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    linarith only [hlift, hcore, hK_ge,
      show (2 * K_dy + 8) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        2 * K_dy * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
        8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring,
      show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) *
        Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt L_min := Real.sqrt_le_sqrt (le_of_lt hlt)
      have hrat : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ)) := (one_le_div hll4_pos).mpr hllX_ge4
      have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg L_min)
      linarith only [hrt, hm,
        show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) =
          Real.sqrt L_min * (Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ))) by ring]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (2 * K_dy + 8))
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    have habs1 : |probApIcc X a b P - gaussianCDF t| ≤ 1 := by
      have hp0 := probApIcc_nonneg X a b P; have hp1 := probApIcc_le_one X a b P; have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith only [hp0, hq.2], by linarith only [hp1, hq.1]⟩
    linarith only [habs1, h1, h2,
      show K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
        K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring,
      show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]

/-! ### Section 4D — Tier 2 Compressed & Standard Collatz CLTs (`oddIcc`, `[1, X]`, and `2^u 3^v`-APs) -/

/-- Factored pointwise transfer of the `N^ε`-stopping-time CLT from Syracuse to any map `F`
coupled by `syrMu * b_log = μ * log 2 - 1` and `syrSigma * b_log = σ * log 2`
(`compIter` with `b_log = log 3`, `collatzIter` with `b_log = log 6`). Works for ALL `t : ℝ`! -/
private theorem clt_from_syracuse_pointwise
    (F : ℕ → ℕ → ℕ) {μ σ b_log c_off ε s t Δ : ℝ}
    {N m_min m_hi L_val : ℕ}
    (hN1 : 1 ≤ N) (_hε1 : ε < 1) (hb_pos : 0 < b_log)
    (hmu_id : syrMu * b_log = μ * Real.log 2 - 1)
    (hsig_id : syrSigma * b_log = σ * Real.log 2)
    (hΔ_ge : (c_off + (L_val : ℝ)) * Real.log 2 + |s| + 1 ≤
      Δ * b_log * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)))
    (hno_early : ∀ j ≤ m_min, Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))
    (hreach_mhi : ∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε)
    (hval_ok : ∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L_val)
    (happrox_ok : ∀ j < m_hi, Real.log (syracuseIter j N : ℝ) -
      (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1)
    (hbridge_fast : ∀ {B T : ℝ},
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L_val) →
      (∃ k : ℕ, (k : ℝ) ≤ T ∧ (F k N : ℝ) ≤ B) →
      ∃ j ≤ m_hi, ((j : ℝ) * b_log ≤ (T + c_off + (L_val : ℝ)) * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) ∧
        (syracuseIter j N : ℝ) ≤ B)
    (hbridge_slow : ∀ {m_lo : ℕ} {B T : ℝ}, 0 < B →
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_lo, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_lo → syracuseVal (syracuseIter j N) ≤ L_val) →
      (∀ j < m_lo, Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1) →
      ((m_lo : ℝ) * b_log + (c_off + (L_val : ℝ)) * Real.log 2 + 1 ≤
        T * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) →
      ∃ k : ℕ, (k : ℝ) ≤ T ∧ (F k N : ℝ) ≤ B) :
    ((∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) + t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
        (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) →
      ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + (t + Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
        (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∧
    ((∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + (t - Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
        (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) →
      ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) + t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
        (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set B : ℝ := Real.exp s * (N : ℝ) ^ ε
  have hB_pos : 0 < B := by positivity
  have hlogB : Real.log (N : ℝ) - Real.log B = (1 - ε) * Real.log (N : ℝ) - s := by
    dsimp only [B]; rw [Real.log_mul (ne_of_gt (Real.exp_pos s)) (by positivity), Real.log_exp, Real.log_rpow hN_pos]; ring
  set T : ℝ := μ * (1 - ε) * Real.log (N : ℝ) + t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ))
  have hT_id : T * Real.log 2 - (Real.log (N : ℝ) - Real.log B) =
      b_log * (syrMu * (1 - ε) * Real.log (N : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) + s := by
    rw [hlogB]; dsimp only [T]
    calc (μ * (1 - ε) * Real.log (N : ℝ) + t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) * Real.log 2 -
            ((1 - ε) * Real.log (N : ℝ) - s)
        = (μ * Real.log 2 - 1) * ((1 - ε) * Real.log (N : ℝ)) +
            t * (σ * Real.log 2) * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) + s := by ring
      _ = (syrMu * b_log) * ((1 - ε) * Real.log (N : ℝ)) +
            t * (syrSigma * b_log) * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) + s := by rw [← hmu_id, ← hsig_id]
      _ = b_log * (syrMu * (1 - ε) * Real.log (N : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) + s := by ring
  constructor
  · intro hF
    obtain ⟨j, _, hjb, hjB⟩ := hbridge_fast hno_early hreach_mhi hval_ok hF
    refine ⟨j, ?_, hjB⟩
    have hs_le : s ≤ |s| := le_abs_self s
    have hmul : (j : ℝ) * b_log ≤
        (syrMu * (1 - ε) * Real.log (N : ℝ) + (t + Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) * b_log := by
      linarith only [hjb, hT_id, hΔ_ge, hs_le,
        show (T + c_off + (L_val : ℝ)) * Real.log 2 - (Real.log (N : ℝ) - Real.log B) =
          (T * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) + (c_off + (L_val : ℝ)) * Real.log 2 by ring,
        show (syrMu * (1 - ε) * Real.log (N : ℝ) + (t + Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) * b_log =
          b_log * (syrMu * (1 - ε) * Real.log (N : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) +
          Δ * b_log * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) by ring]
    exact le_of_mul_le_mul_right hmul hb_pos
  · rintro ⟨j, hjle, hjB⟩
    set m_lo : ℕ := min j m_hi
    have hmlo_le_mhi : m_lo ≤ m_hi := min_le_right j m_hi
    have hreach_mlo : ∃ j' ≤ m_lo, (syracuseIter j' N : ℝ) ≤ B := by
      by_cases hjm : j ≤ m_hi
      · exact ⟨j, le_min le_rfl hjm, hjB⟩
      · rcases hreach_mhi with ⟨j', hj'm, hj'B⟩
        exact ⟨j', le_min (le_trans hj'm (le_of_not_ge hjm)) hj'm, hj'B⟩
    have hmlo_le_j : (m_lo : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (min_le_left j m_hi)
    have hmlo_b := mul_le_mul_of_nonneg_right (le_trans hmlo_le_j hjle) (le_of_lt hb_pos)
    have hs_ge : -|s| ≤ s := neg_abs_le s
    exact hbridge_slow hB_pos hno_early hreach_mlo
      (fun k hk1 hk2 => hval_ok k hk1 (lt_of_lt_of_le hk2 hmlo_le_mhi))
      (fun k hk => happrox_ok k (lt_of_lt_of_le hk hmlo_le_mhi))
      (by linarith only [hmlo_b, hT_id, hΔ_ge, hs_ge,
        show (syrMu * (1 - ε) * Real.log (N : ℝ) + (t - Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) * b_log =
          b_log * (syrMu * (1 - ε) * Real.log (N : ℝ) + t * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ))) -
          Δ * b_log * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) by ring])

/-- Unified shifted CLT transfer from Syracuse to `compIter` / `collatzIter` on `oddIcc X`. -/
private theorem clt_from_syracuse_odd_Icc_shift
    (F : ℕ → ℕ → ℕ) {μ σ b_log c_off ε C_s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) (hb_pos : 0 < b_log) (hcoff_nn : 0 ≤ c_off)
    (hmu_id : syrMu * b_log = μ * Real.log 2 - 1)
    (hsig_id : syrSigma * b_log = σ * Real.log 2)
    (hbridge_fast : ∀ {N m_min m_hi L : ℕ}, N % 2 = 1 → ∀ {B T : ℝ},
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L) →
      (∃ k : ℕ, (k : ℝ) ≤ T ∧ (F k N : ℝ) ≤ B) →
      ∃ j ≤ m_hi, ((j : ℝ) * b_log ≤ (T + c_off + (L : ℝ)) * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) ∧
        (syracuseIter j N : ℝ) ≤ B)
    (hbridge_slow : ∀ {N m_min m_lo L : ℕ}, N % 2 = 1 → ∀ {B T : ℝ}, 0 < B →
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_lo, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_lo → syracuseVal (syracuseIter j N) ≤ L) →
      (∀ j < m_lo, Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1) →
      ((m_lo : ℝ) * b_log + (c_off + (L : ℝ)) * Real.log 2 + 1 ≤
        T * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) →
      ∃ k : ℕ, (k : ℝ) ≤ T ∧ (F k N : ℝ) ≤ B) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) → ∀ t : ℝ,
        |probOddIcc X (fun N =>
            ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) +
                t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h1ε : 0 < 1 - ε := by linarith
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  have hc_hi_pos : 0 < c_hi := div_pos (by linarith) hlog43_pos
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := div_lt_div_of_pos_right (by linarith) hlog43_pos
  set ρ : ℝ := min ((1 / 5 : ℝ) * tvBeta) ((1 - ε) / (4 * Real.log (4 / 3 : ℝ)))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le : ρ ≤ (2 / 5 : ℝ) * tvBeta := le_trans (min_le_left _ _) (by linarith)
  obtain ⟨K_syr, hKsyr_pos, hsyr_clt⟩ := lagarias_weiss_syracuse_eps_clt_shift hε0 hε1 hCs
  obtain ⟨C_syr, K_conc, hCsyr_pos, hKconc_pos, hconc⟩ :=
    lagarias_weiss_syracuse_diffusive_concentration_odd_Icc_shift hε0 hε1 hCs 1 le_rfl
  obtain ⟨K_val, hKval_pos, hval_tail⟩ := probOddIcc_syrVal_window_tail 1 le_rfl hρ_pos hρ_le hc_hi_pos hc_hi_lt
  obtain ⟨K_lin, hKlin_pos, hlin_tail⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc_hi_pos hc_hi_lt
  obtain ⟨L_1, _, hbd1⟩ := sqrt_mul_log_le_mul_clt
    (c := min (ε / (4 * C_syr * Real.log (4 / 3 : ℝ))) ((1 - ε) / (8 * C_syr * Real.log (4 / 3 : ℝ))))
    (lt_min (by positivity) (by positivity))
  obtain ⟨L_3, _, hbd3⟩ := log_le_mul_sqrt_mul_log_clt (c := 1) one_pos
  obtain ⟨L_4, _, hbd4⟩ := sqrt_mul_log_le_mul_clt (c := 1 / 4) (by norm_num)
  set L_min : ℝ := max (max L_1 (max L_3 L_4)) (max 400 (max (8 / (1 - ε)) (4 / ε)))
  have hll4_pos : 0 < Real.log (Real.log (4 : ℝ)) := by
    apply Real.log_pos; have := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < 4 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  set K_Δ : ℝ := ((c_off + 30) * Real.log 2 + C_s + 1) / (b_log * syrSigma * Real.sqrt ((1 - ε) / 2))
  set K_big : ℝ := K_syr + K_Δ + (4 + K_conc + K_val + K_lin)
  set K : ℝ := max (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) K_big
  refine ⟨K, lt_of_lt_of_le (by have := syrSigma_pos; positivity) (le_max_right _ _), fun {X} hX4 {s} hs t => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hllX_ge4 : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll4_pos hllX_ge4
  set P_F : ℕ → Prop := fun N =>
    ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) + t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
      (F k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlarge
    have hL1 : L_1 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge)
    have hL3 : L_3 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hL4 : L_4 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    set W : ℝ := Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
    set N_cut : ℝ := (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℕ)
    set m_min : ℕ := ⌊ρ * Real.log (X : ℝ)⌋₊ + 1
    set m_hi : ℕ := ⌊c_hi * Real.log (X : ℝ)⌋₊
    set L_val : ℕ := ⌊((4 * 1 + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10
    set δ_lin : ℝ := (1 - c_hi * Real.log (4 / 3 : ℝ)) / 4
    have hX_lin_le1 : (X : ℝ) ^ (-δ_lin) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ X by omega))
        (by dsimp only [δ_lin, c_hi]; rw [div_mul_cancel₀ _ (ne_of_gt hlog43_pos)]; linarith)
    have hll_le_qtr : Real.log (Real.log (X : ℝ)) ≤ (1 / 4) * Real.log (X : ℝ) := by
      have h1 := hbd3 (Real.log (X : ℝ)) hL3; have h2 := hbd4 (Real.log (X : ℝ)) hL4; linarith only [h1, h2]
    set Δ : ℝ := K_Δ * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))
    have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ, K_Δ]; have := syrSigma_pos; positivity
    -- Check `m_min` and `m_hi` window inequalities for all `N ≥ N_cut`:
    have hm_bounds : ∀ N ∈ oddIcc X, N_cut ≤ (N : ℝ) →
        (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N : ℝ) ∧
        (m_min : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
        syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤ (m_hi : ℝ) := by
      intro N hN hNcut
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1 with ⟨hN1, hNX⟩
      have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hN1) (Nat.cast_le.mpr hNX)
      have hlogN_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hNcut
        dsimp only [N_cut] at h1; rw [pow_one, Real.log_div (by positivity) (ne_of_gt hlogX_pos)] at h1
        linarith only [h1, hll_le_qtr, hlogX_pos]
      have hWN_le : Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤ W := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hlogN_le (Real.log_le_log (by linarith only [hlogN_ge, hlogX_400]) hlogN_le)
          (Real.log_nonneg (by linarith only [hlogN_ge, hlogX_400])) (le_of_lt hlogX_pos)
      have hW1 : C_syr * Real.log (4 / 3 : ℝ) * W ≤ (ε / 4) * Real.log (X : ℝ) := by
        have h1 := le_trans (hbd1 (Real.log (X : ℝ)) hL1) (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_syr * Real.log (4 / 3 : ℝ) by positivity)
        have hrew : C_syr * Real.log (4 / 3 : ℝ) * (ε / (4 * C_syr * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
            (ε / 4) * Real.log (X : ℝ) := by field_simp [ne_of_gt hCsyr_pos, ne_of_gt hlog43_pos]
        linarith only [h2, hrew]
      have hW2 : C_syr * Real.log (4 / 3 : ℝ) * W ≤ ((1 - ε) / 8) * Real.log (X : ℝ) := by
        have h1 := le_trans (hbd1 (Real.log (X : ℝ)) hL1) (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_syr * Real.log (4 / 3 : ℝ) by positivity)
        have hrew : C_syr * Real.log (4 / 3 : ℝ) * ((1 - ε) / (8 * C_syr * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
            ((1 - ε) / 8) * Real.log (X : ℝ) := by field_simp [ne_of_gt hCsyr_pos, ne_of_gt hlog43_pos]
        linarith only [h2, hrew]
      have h8 : 8 / (1 - ε) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
      have h4e : 4 / ε ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
      have h1_le : (1 : ℝ) ≤ ((1 - ε) / 8) * Real.log (X : ℝ) := by have := (div_le_iff₀ h1ε).mp h8; linarith
      have hsyr_mul : ∀ x : ℝ, syrMu * (1 - ε) * x * Real.log (4 / 3 : ℝ) = (1 - ε) * x := fun x => by
        unfold syrMu; field_simp [ne_of_gt hlog43_pos]
      refine ⟨hlogN_ge, ?_, ?_⟩
      · rw [← mul_le_mul_iff_right₀ hlog43_pos]
        have hmmin_le : (m_min : ℝ) ≤ ρ * Real.log (X : ℝ) + 1 := by
          have hcast : (m_min : ℝ) = (⌊ρ * Real.log (X : ℝ)⌋₊ : ℝ) + 1 := by push_cast [m_min]; rfl
          linarith only [hcast, Nat.floor_le (by positivity : 0 ≤ ρ * Real.log (X : ℝ))]
        have hρ43 : ρ * Real.log (4 / 3 : ℝ) ≤ (1 - ε) / 4 := by
          calc ρ * Real.log (4 / 3 : ℝ)
              ≤ (1 - ε) / (4 * Real.log (4 / 3 : ℝ)) * Real.log (4 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlog43_pos)
            _ = (1 - ε) / 4 := by field_simp [ne_of_gt hlog43_pos]
        have hm1 := mul_le_mul_of_nonneg_right hmmin_le (le_of_lt hlog43_pos)
        have hm2 := mul_le_mul_of_nonneg_right hρ43 (le_of_lt hlogX_pos)
        have hm3 := mul_le_mul_of_nonneg_left hWN_le (show 0 ≤ C_syr * Real.log (4 / 3 : ℝ) by positivity)
        have hm4 := mul_le_mul_of_nonneg_left hlogN_ge (le_of_lt h1ε)
        linarith only [hm1, hm2, hm3, hm4, hW2, h1_le, hsyr_mul (Real.log (N : ℝ)), log_four_thirds_lt_one_clt,
          show (ρ * Real.log (X : ℝ) + 1) * Real.log (4 / 3 : ℝ) = (ρ * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) + Real.log (4 / 3 : ℝ) by ring,
          show (syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (N : ℝ) * Real.log (4 / 3 : ℝ) - C_syr * Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) by ring]
      · rw [← mul_le_mul_iff_right₀ hlog43_pos]
        have hmhi_ge : c_hi * Real.log (X : ℝ) - 1 ≤ (m_hi : ℝ) := by
          have := Nat.lt_floor_add_one (c_hi * Real.log (X : ℝ)); dsimp only [m_hi]; linarith only [this]
        have hm1 := mul_le_mul_of_nonneg_right hmhi_ge (le_of_lt hlog43_pos)
        have hchi_mul : c_hi * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε / 2) * Real.log (X : ℝ) := by
          dsimp only [c_hi]; field_simp [ne_of_gt hlog43_pos]
        have hm2 := mul_le_mul_of_nonneg_left hlogN_le (le_of_lt h1ε)
        have hm3 := mul_le_mul_of_nonneg_left hWN_le (show 0 ≤ C_syr * Real.log (4 / 3 : ℝ) by positivity)
        have h1e_le : (1 : ℝ) ≤ (ε / 4) * Real.log (X : ℝ) := by
          have := (div_le_iff₀ hε0).mp h4e; linarith
        linarith only [hm1, hchi_mul, hm2, hm3, hW1, h1e_le, hsyr_mul (Real.log (N : ℝ)), log_four_thirds_lt_one_clt,
          show (c_hi * Real.log (X : ℝ) - 1) * Real.log (4 / 3 : ℝ) = c_hi * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) - Real.log (4 / 3 : ℝ) by ring,
          show (syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (N : ℝ) * Real.log (4 / 3 : ℝ) + C_syr * Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) by ring]
    -- Good-set predicate `Good N` (complement of the 4 `O((log X)^(-1))` bad events):
    set Bad : ℕ → Prop := fun N =>
      (N : ℝ) < N_cut ∨
      ((∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
          (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
        (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
          Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) ∨
      (∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)) ∨
      (∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) < Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
    have hBad_le : probOddIcc X Bad ≤ (4 + K_conc + K_val + K_lin) * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
      have h1 := probOddIcc_lt_cut_le (A := 1) hX4 (by push_cast; linarith only [hll_le_qtr, hlogX_pos])
      rw [Nat.cast_one] at h1
      have h2 := hconc hX4 hs; rw [Nat.cast_one] at h2
      have h3 := hval_tail hX2 (m_lo := m_min) (m_hi := m_hi) (by
        have h1' : ((⌊ρ * Real.log (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≥ ρ * Real.log (X : ℝ) := by
          push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
        exact h1') le_rfl
      rw [Nat.cast_one] at h3
      have h4 := hlin_tail hX2 (m := m_hi) le_rfl; rw [Nat.cast_one] at h4
      have hu1 := probOddIcc_le_add (X := X) (P := Bad) (fun _ _ h => h)
      have hu2 := probOddIcc_le_add (X := X) (fun _ _ h => h)
        (P := fun N => ((∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∨
          (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            Real.exp s * (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) ∨
          ((∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)) ∨
          (∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) < Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))))
      have hu3 := probOddIcc_le_add (X := X) (fun _ _ h => h)
        (P := fun N => (∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)) ∨
          (∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) < Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)))
      linarith only [hu1, hu2, hu3, h1, h2, h3, h4,
        show (4 + K_conc + K_val + K_lin) * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) =
          4 * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) + K_conc * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) +
          K_val * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) + K_lin * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) by ring]
    have hpw : ∀ N ∈ oddIcc X, ¬ Bad N →
        (P_F N → ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + (t + Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) ∧
        ((∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + (t - Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) → P_F N) := by
      intro N hN hnot
      dsimp only [Bad] at hnot
      push Not at hnot
      rcases hnot with ⟨hNcut, ⟨hno_fast, hreach_syr⟩, hval_ok, hlin_ok⟩
      obtain ⟨hlogN_ge, hmmin_le, hmhi_ge⟩ := hm_bounds N hN hNcut
      have hN1 : 1 ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1
      have hodd : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
      have hΔ_ge : (c_off + (L_val : ℝ)) * Real.log 2 + |s| + 1 ≤
          Δ * b_log * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) := by
        have hL_le : (L_val : ℝ) ≤ 30 * Real.log (Real.log (X : ℝ)) := by
          have hcast : (L_val : ℝ) = (⌊((4 * 1 + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) + 10 := by push_cast [L_val]; rfl
          have hfl := Nat.floor_le (by positivity : 0 ≤ ((4 * 1 + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)))
          norm_num at hcast hfl; linarith only [hcast, hfl, hloglog_ge]
        have hlhs : (c_off + (L_val : ℝ)) * Real.log 2 + |s| + 1 ≤ ((c_off + 30) * Real.log 2 + C_s + 1) * Real.log (Real.log (X : ℝ)) := by
          have hc_ll : c_off * Real.log 2 ≤ c_off * Real.log 2 * Real.log (Real.log (X : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hloglog_ge (show 0 ≤ c_off * Real.log 2 by positivity); linarith only [this]
          have hL_mul := mul_le_mul_of_nonneg_right hL_le (le_of_lt hlog2_pos)
          linarith only [hc_ll, hL_mul, hs, hloglog_ge,
            show ((c_off + 30) * Real.log 2 + C_s + 1) * Real.log (Real.log (X : ℝ)) =
              c_off * Real.log 2 * Real.log (Real.log (X : ℝ)) + 30 * Real.log (Real.log (X : ℝ)) * Real.log 2 +
              C_s * Real.log (Real.log (X : ℝ)) + Real.log (Real.log (X : ℝ)) by ring,
            show (c_off + (L_val : ℝ)) * Real.log 2 = c_off * Real.log 2 + (L_val : ℝ) * Real.log 2 by ring]
        have hrt_ge : Real.sqrt ((1 - ε) / 2) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt ((1 - ε) * Real.log (N : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hlogN_ge (le_of_lt h1ε); linarith only [this])
        have hrhs : ((c_off + 30) * Real.log 2 + C_s + 1) * Real.log (Real.log (X : ℝ)) ≤
            Δ * b_log * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hrt_ge (show 0 ≤ Δ * b_log * syrSigma by have := syrSigma_pos; positivity)
          have h2 : Δ * b_log * syrSigma * (Real.sqrt ((1 - ε) / 2) * Real.sqrt (Real.log (X : ℝ))) =
              ((c_off + 30) * Real.log 2 + C_s + 1) * Real.log (Real.log (X : ℝ)) := by
            dsimp only [Δ, K_Δ]
            field_simp [ne_of_gt hb_pos, ne_of_gt syrSigma_pos, ne_of_gt (Real.sqrt_pos.mpr (show 0 < (1 - ε) / 2 by positivity)),
              ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
          linarith only [h1, h2]
        exact le_trans hlhs hrhs
      exact clt_from_syracuse_pointwise F hN1 hε1 hb_pos hmu_id hsig_id hΔ_ge
        (fun j hj => hno_fast j (le_trans (Nat.cast_le.mpr hj) hmmin_le))
        (let ⟨j, hjle, hjB⟩ := hreach_syr; ⟨j, by exact_mod_cast le_trans hjle hmhi_ge, hjB⟩)
        (fun j hj1 hj2 => hval_ok j (Finset.mem_Icc.mpr ⟨hj1, le_of_lt hj2⟩))
        (fun j hj => le_trans (hlin_ok j (le_of_lt hj)) hX_lin_le1)
        (hbridge_fast hodd) (hbridge_slow hodd)
    -- Combine via `hsyr_clt` at `t ± Δ` + `gaussianCDF_lipschitz`!
    set S_ev : ℝ → ℕ → Prop := fun u N =>
      ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + u * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
        (syracuseIter j N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε
    have hup : probOddIcc X P_F ≤ probOddIcc X (S_ev (t + Δ)) + probOddIcc X Bad := by
      apply probOddIcc_le_add; intro N hN hP
      by_cases hB : Bad N
      · exact Or.inr hB
      · exact Or.inl ((hpw N hN hB).1 hP)
    have hlo : probOddIcc X (S_ev (t - Δ)) ≤ probOddIcc X P_F + probOddIcc X Bad := by
      apply probOddIcc_le_add; intro N hN hS
      by_cases hB : Bad N
      · exact Or.inr hB
      · exact Or.inl ((hpw N hN hB).2 hS)
    have hclt_up := hsyr_clt hX4 hs (t + Δ)
    have hclt_lo := hsyr_clt hX4 hs (t - Δ)
    have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
    have hlip_up : |gaussianCDF (t + Δ) - gaussianCDF t| ≤ Δ := by
      have h1 := gaussianCDF_lipschitz (t + Δ) t
      rw [show t + Δ - t = Δ by ring, abs_of_nonneg hΔ_nn] at h1
      linarith only [h1, mul_le_mul_of_nonneg_right hinv1 hΔ_nn]
    have hlip_lo : |gaussianCDF (t - Δ) - gaussianCDF t| ≤ Δ := by
      have h1 := gaussianCDF_lipschitz (t - Δ) t
      rw [show t - Δ - t = -Δ by ring, abs_neg, abs_of_nonneg hΔ_nn] at h1
      linarith only [h1, mul_le_mul_of_nonneg_right hinv1 hΔ_nn]
    have hinv_le : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [Real.rpow_neg_one, inv_eq_one_div, div_le_div_iff₀ hlogX_pos (Real.sqrt_pos.mpr hlogX_pos), one_mul]
      have h1 : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
        have := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 by nlinarith only [hlogX_400])
        rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
      have h2 := mul_le_mul_of_nonneg_left hloglog_ge (le_of_lt hlogX_pos)
      linarith only [h1, h2]
    have hBad_rate : probOddIcc X Bad ≤ (4 + K_conc + K_val + K_lin) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ 4 + K_conc + K_val + K_lin by positivity)
      linarith only [hBad_le, this,
        show (4 + K_conc + K_val + K_lin) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
          (4 + K_conc + K_val + K_lin) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    have hK_ge := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) K_big)
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    dsimp only [K_big] at hK_ge
    have hrew_all : (K_syr + K_Δ + (4 + K_conc + K_val + K_lin)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        K_syr * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) + Δ +
        (4 + K_conc + K_val + K_lin) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      dsimp only [Δ]; ring
    exact abs_le.mpr ⟨by linarith only [hlo, (abs_le.mp hclt_lo).1, (abs_le.mp hlip_lo).1, hBad_rate, hK_ge, hrew_all,
        show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) = K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring],
      by linarith only [hup, (abs_le.mp hclt_up).2, (abs_le.mp hlip_up).2, hBad_rate, hK_ge, hrew_all,
        show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) = K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]⟩
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt L_min := Real.sqrt_le_sqrt (le_of_lt hlt)
      have hrat : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ)) := (one_le_div hll4_pos).mpr hllX_ge4
      have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg L_min)
      linarith only [hrt, hm,
        show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) =
          Real.sqrt L_min * (Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ))) by ring]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) K_big)
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    have habs1 : |probOddIcc X P_F - gaussianCDF t| ≤ 1 := by
      have hp0 := probOddIcc_nonneg X P_F; have hp1 := probOddIcc_le_one X P_F; have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith only [hp0, hq.2], by linarith only [hp1, hq.1]⟩
    linarith only [habs1, h1, h2,
      show K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) = K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring,
      show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]

/-- Shifted Compressed-Collatz CLT on `oddIcc X` (powers both `oddIcc` and ALL `[1, X]`). -/
private theorem lagarias_weiss_compressed_eps_clt_odd_Icc_shift {ε C_s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) → ∀ t : ℝ,
        |probOddIcc X (fun N =>
            ∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (N : ℝ) +
                t * compSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (compIter k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact clt_from_syracuse_odd_Icc_shift compIter (c_off := 0) hε0 hε1 hCs hlog3_pos le_rfl
    (by rw [← syrMu_comp_ident, div_mul_cancel₀ _ (ne_of_gt hlog3_pos)])
    (by rw [← syrSigma_comp_ident, div_mul_cancel₀ _ (ne_of_gt hlog3_pos)])
    (fun {_ _ _ _} hodd {_ _} h1 h2 h3 h4 => by simpa [add_zero] using syr_hit_le_of_comp_hit hodd h1 h2 h3 h4)
    (fun {_ _ _ _} hodd {_ _} hB h1 h2 h3 h4 h5 => comp_hit_of_syr_hit hodd hB h1 h2 h3 h4 (by simpa [zero_add] using h5))

/-- Shifted Standard-Collatz CLT on `oddIcc X` (powers both `oddIcc` and ALL `[1, X]`). -/
private theorem lagarias_weiss_standard_eps_clt_odd_Icc_shift {ε C_s : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCs : 0 ≤ C_s) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) → ∀ t : ℝ,
        |probOddIcc X (fun N =>
            ∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (N : ℝ) +
                t * collatzSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (collatzIter k N : ℝ) ≤ Real.exp s * (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  exact clt_from_syracuse_odd_Icc_shift collatzIter (c_off := 1) hε0 hε1 hCs hlog6_pos zero_le_one
    (by rw [← syrMu_collatz_ident, div_mul_cancel₀ _ (ne_of_gt hlog6_pos)])
    (by rw [← syrSigma_collatz_ident, div_mul_cancel₀ _ (ne_of_gt hlog6_pos)])
    (fun {_ _ _ _} hodd {_ _} h1 h2 h3 h4 => syr_hit_le_of_collatz_hit hodd h1 h2 h3 h4)
    (fun {_ _ _ _} hodd {_ _} hB h1 h2 h3 h4 h5 => collatz_hit_of_syr_hit hodd hB h1 h2 h3 h4 h5)

/-- **Theorem 7.1 (Compressed Collatz `n^ε`-Stopping-Time Gaussian CLT on Odd Integers `oddIcc X`)**. -/
theorem lagarias_weiss_compressed_eps_clt_odd_Icc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probOddIcc X (fun N =>
            ∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (N : ℝ) +
                t * compSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (compIter k N : ℝ) ≤ (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  obtain ⟨K, hK, hbd⟩ := lagarias_weiss_compressed_eps_clt_odd_Icc_shift hε0 hε1 le_rfl
  exact ⟨K, hK, fun {X} hX4 t => by simpa [Real.exp_zero, one_mul] using hbd hX4 (s := 0) (by simp) t⟩

/-- **Theorem 7.1 (Standard Collatz `n^ε`-Stopping-Time Gaussian CLT on Odd Integers `oddIcc X`)**. -/
theorem lagarias_weiss_standard_eps_clt_odd_Icc {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probOddIcc X (fun N =>
            ∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (N : ℝ) +
                t * collatzSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (collatzIter k N : ℝ) ≤ (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  obtain ⟨K, hK, hbd⟩ := lagarias_weiss_standard_eps_clt_odd_Icc_shift hε0 hε1 le_rfl
  exact ⟨K, hK, fun {X} hX4 t => by simpa [Real.exp_zero, one_mul] using hbd hX4 (s := 0) (by simp) t⟩

/-- Unified `2^v`-shell lifter from shifted `oddIcc` CLT to **ALL positive integers `[1, X]`**! -/
private theorem clt_lift_all_Icc
    (F : ℕ → ℕ → ℕ) {μ σ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hμ_pos : 0 < μ) (hσ_pos : 0 < σ)
    (hF_add : ∀ a b n, F (a + b) n = F a (F b n))
    (hF_pow : ∀ v M, F v (2 ^ v * M) = M)
    (hF_pow_ge : ∀ v k M, k ≤ v → M ≤ F k (2 ^ v * M))
    (hodd : ∀ C_s : ℝ, 0 ≤ C_s →
      ∃ K : ℝ, 0 < K ∧
        ∀ {X : ℕ}, 4 ≤ X → ∀ {s : ℝ}, |s| ≤ C_s * Real.log (Real.log (X : ℝ)) → ∀ t : ℝ,
          |probOddIcc X (fun M =>
              ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (M : ℝ) +
                  t * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) ∧
                (F k M : ℝ) ≤ Real.exp s * (M : ℝ) ^ ε) -
            gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probIcc X (fun n =>
            ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) +
                t * σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) ∧
              (F k n : ℝ) ≤ (n : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨K_odd, hKodd_pos, hodd_bd⟩ := hodd 4 (by norm_num)
  obtain ⟨L_3, _, hbd3⟩ := log_le_mul_sqrt_mul_log_clt (c := 1) one_pos
  obtain ⟨L_4, _, hbd4⟩ := sqrt_mul_log_le_mul_clt (c := min (1 / 8) ((1 - ε) / 16)) (lt_min (by norm_num) (by positivity))
  set L_min : ℝ := max (max L_3 L_4) 400
  have hll4_pos : 0 < Real.log (Real.log (4 : ℝ)) := by
    apply Real.log_pos; have := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < 4 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  set K_Δ : ℝ := (2 * (μ + 1 / Real.log 2)) / (σ * Real.sqrt ((1 - ε) / 4)) + 16 / Real.sqrt (1 - ε)
  set K_mid : ℝ := 2 * K_odd + K_Δ + 16
  set K : ℝ := max (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_right _ _), fun {X} hX4 t => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hllX_ge4 : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll4_pos hllX_ge4
  set E_all : ℝ → ℕ → Prop := fun u n =>
    ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (n : ℝ) + u * σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) ∧
      (F k n : ℝ) ≤ (n : ℝ) ^ ε
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlarge
    have hL3 : L_3 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge)
    have hL4 : L_4 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge)
    have hloglog_ge2 : (2 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have h10 : Real.exp 2 ≤ Real.log (X : ℝ) := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1, h2, hlogX_400]
      have := Real.log_le_log (Real.exp_pos 2) h10; rwa [Real.log_exp] at this
    have hll_le8 : Real.log (Real.log (X : ℝ)) ≤ (1 / 8) * Real.log (X : ℝ) := by
      have h1 := hbd3 (Real.log (X : ℝ)) hL3
      have h2 := le_trans (hbd4 (Real.log (X : ℝ)) hL4) (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos))
      linarith only [h1, h2]
    have hll_le16 : Real.log (Real.log (X : ℝ)) ≤ ((1 - ε) / 16) * Real.log (X : ℝ) := by
      have h1 := hbd3 (Real.log (X : ℝ)) hL3
      have h2 := le_trans (hbd4 (Real.log (X : ℝ)) hL4) (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos))
      linarith only [h1, h2]
    set t₀ : ℝ := 4 * Real.sqrt (Real.log (Real.log (X : ℝ)))
    have ht₀_ge1 : 1 ≤ t₀ := by
      have : 1 ≤ Real.sqrt (Real.log (Real.log (X : ℝ))) := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) by linarith); rwa [Real.sqrt_one] at this
      dsimp only [t₀]; linarith
    set K_2 : ℕ := ⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    have h2K_gt : Real.log (X : ℝ) < (2 : ℝ) ^ K_2 := by
      have h1 := Nat.lt_floor_add_one (Real.log (Real.log (X : ℝ)) / Real.log 2)
      have hcast : (K_2 : ℝ) = (⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) + 1 := by push_cast [K_2]; rfl
      have h2 : Real.log (Real.log (X : ℝ)) < (K_2 : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp (by linarith only [h1, hcast])
      have h3 := Real.exp_lt_exp.mpr h2
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h3; exact h3
    have h2K_le : (2 : ℝ) ^ K_2 ≤ 2 * Real.log (X : ℝ) := by
      have hfl := Nat.floor_le (by positivity : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2)
      have h1 : (⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) * Real.log 2 ≤ Real.log (Real.log (X : ℝ)) := (le_div_iff₀ hlog2_pos).mp hfl
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hlogX_pos, ← Real.log_pow, Real.exp_log (by positivity)] at h2
      dsimp only [K_2]; rw [pow_succ]; linarith only [h2]
    have hlog_le_X8 : 2 * Real.log (X : ℝ) ≤ (X : ℝ) / 8 := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (X : ℝ) / 32 by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have hlog32 : Real.log 32 ≤ 4 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        have h2ge : (7 : ℝ) ≤ Real.exp 2 := by nlinarith only [Real.exp_one_gt_d9, h2]
        have := Real.log_le_log (by norm_num : (0 : ℝ) < 32) (show (32 : ℝ) ≤ Real.exp 4 by nlinarith only [h2ge, h4])
        rwa [Real.log_exp] at this
      have hX100 : (1000 : ℝ) ≤ (X : ℝ) := by
        have h10 : (1000 : ℝ) ≤ Real.exp 400 := by
          have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 400) 3
          simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
        have h2 := Real.exp_le_exp.mpr hlogX_400; rw [Real.exp_log (by positivity)] at h2; linarith only [h10, h2]
      linarith only [h1, hlog32, hX100]
    -- Central regime `|u| ≤ t₀`: lift shell-by-shell via `probIcc_sub_le_of_oddIcc_pow_two`!
    have hmid : ∀ u : ℝ, |u| ≤ t₀ →
        |probIcc X (E_all u) - gaussianCDF u| ≤
          K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      intro u hu
      set Δ : ℝ := K_Δ * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))
      have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ, K_Δ]; positivity
      have hshells : ∀ v < K_2,
          |probOddIcc (X / 2 ^ v) (fun M => E_all u (2 ^ v * M)) - gaussianCDF u| ≤
            (2 * K_odd + K_Δ + 8) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
        intro v hv
        set Xv := X / 2 ^ v
        have hv_log : (v : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log (X : ℝ)) := by
          have hfl := Nat.floor_le (by positivity : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.log 2)
          have h1 : (v : ℝ) ≤ (⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) := by exact_mod_cast (show v ≤ ⌊Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ by dsimp only [K_2] at hv; omega)
          have h2 : (v : ℝ) * Real.log 2 ≤ Real.log (Real.log (X : ℝ)) := (le_div_iff₀ hlog2_pos).mp (le_trans h1 hfl)
          linarith only [h2, hloglog_ge2]
        have h2v_le : (2 : ℝ) ^ v ≤ 2 * Real.log (X : ℝ) := le_trans (pow_le_pow_right₀ (by norm_num) (le_of_lt hv)) h2K_le
        have hXv_ge : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (Xv : ℝ) := by
          have h1 : (X : ℝ) / (2 : ℝ) ^ v - 1 ≤ (Xv : ℝ) := by
            have hnat : X < 2 ^ v * (Xv + 1) := by
              have := Nat.div_add_mod X (2 ^ v); have hmod := Nat.mod_lt X (show 0 < 2 ^ v by positivity)
              dsimp only [Xv]; nlinarith
            have hR : (X : ℝ) < ((Xv : ℝ) + 1) * (2 : ℝ) ^ v := by
              have h' : (X : ℝ) < (2 : ℝ) ^ v * ((Xv : ℝ) + 1) := by exact_mod_cast hnat
              linarith only [h', mul_comm ((2 : ℝ) ^ v) ((Xv : ℝ) + 1)]
            linarith only [(div_lt_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ v by positivity)).mpr hR]
          have h2 : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (X : ℝ) / (2 : ℝ) ^ v :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2v_le
          have h3 : (1 : ℝ) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by rw [one_le_div (by positivity)]; linarith only [hlog_le_X8]
          linarith only [h1, h2, h3, show (X : ℝ) / (2 * Real.log (X : ℝ)) = 2 * ((X : ℝ) / (4 * Real.log (X : ℝ))) by ring]
        have hXv4 : 4 ≤ Xv := by
          have hR : (4 : ℝ) ≤ (Xv : ℝ) := by
            have : (4 : ℝ) ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) := by rw [le_div_iff₀ (by positivity)]; linarith only [hlog_le_X8]
            linarith only [hXv_ge, this]
          exact_mod_cast hR
        have hlogXv_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xv : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hXv_ge
          rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (ne_of_gt hlogX_pos)] at h1
          have hlog4 : Real.log 4 ≤ 3 := by
            have h3 : (4 : ℝ) ≤ Real.exp 3 := by
              have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 3
              simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
            have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) h3; rwa [Real.log_exp] at this
          linarith only [h1, hll_le8, hlog4, hlogX_400]
        have hlogXv_le : Real.log (Xv : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by exact_mod_cast (show 0 < Xv by omega)) (by exact_mod_cast Nat.div_le_self X (2 ^ v))
        have hllXv_ge : (1 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) ≤ Real.log (Real.log (Xv : ℝ)) := by
          have h1 := Real.log_le_log (by positivity) hlogXv_ge
          rw [Real.log_mul (by norm_num) (ne_of_gt hlogX_pos), show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
          have hlog2_lt1 : Real.log 2 < 1 := by
            have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9])
            rwa [Real.log_exp] at this
          linarith only [h1, hlog2_lt1, hloglog_ge2]
        set s_v : ℝ := ε * ((v : ℝ) * Real.log 2)
        have hsv_le : |s_v| ≤ 4 * Real.log (Real.log (Xv : ℝ)) := by
          rw [abs_of_nonneg (by dsimp only [s_v]; positivity)]
          have h1 : ε * ((v : ℝ) * Real.log 2) ≤ (v : ℝ) * Real.log 2 := by nlinarith only [hε1, hv_log, hloglog_ge2, show 0 ≤ (v : ℝ) * Real.log 2 by positivity]
          linarith only [h1, hv_log, hllXv_ge]
        set M_cut : ℝ := (Xv : ℝ) / (Real.log (Xv : ℝ)) ^ (1 : ℕ)
        have hsmall_v : probOddIcc Xv (fun M : ℕ => (M : ℝ) < M_cut) ≤ 8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
          have h1 := probOddIcc_lt_cut_le (A := 1) hXv4 (by
            have hll_le : Real.log (Real.log (Xv : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
              Real.log_le_log (by linarith only [hlogXv_ge, hlogX_400]) hlogXv_le
            push_cast; linarith only [hll_le, hll_le8, hlogXv_ge, hlogX_pos])
          rw [Nat.cast_one, Real.rpow_neg_one, inv_eq_one_div] at h1
          have h2 : 4 * (1 / Real.log (Xv : ℝ)) ≤ 8 / Real.log (X : ℝ) := by
            have hinv : 1 / Real.log (Xv : ℝ) ≤ 2 / Real.log (X : ℝ) := by
              rw [div_le_div_iff₀ (by linarith only [hlogXv_ge, hlogX_400]) hlogX_pos]; linarith only [hlogXv_ge]
            have hrew : 4 * (2 / Real.log (X : ℝ)) = 8 / Real.log (X : ℝ) := by ring
            linarith only [mul_le_mul_of_nonneg_left hinv (by norm_num : (0 : ℝ) ≤ 4), hrew]
          have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
            have := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 by nlinarith only [hlogX_400])
            rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
          have h3 : 8 / Real.log (X : ℝ) ≤ 8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
            rw [div_le_div_iff₀ hlogX_pos (Real.sqrt_pos.mpr hlogX_pos)]; nlinarith only [hrt, hloglog_ge2, hlogX_400]
          linarith only [h1, h2, h3]
        -- Pointwise shell comparison for `M ≥ M_cut`:
        set P_odd : ℝ → ℕ → Prop := fun w M =>
          ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (M : ℝ) + w * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) ∧
            (F k M : ℝ) ≤ Real.exp s_v * (M : ℝ) ^ ε
        have hpw_v : ∀ M ∈ oddIcc Xv, M_cut ≤ (M : ℝ) →
            (E_all u (2 ^ v * M) → P_odd (u + Δ) M) ∧ (P_odd (u - Δ) M → E_all u (2 ^ v * M)) := by
          intro M hM hMcut
          have hM1 : 1 ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hM).1).1
          have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
          have hXv_pos : (0 : ℝ) < (Xv : ℝ) := by exact_mod_cast (show 0 < Xv by omega)
          have hlogXv_pos : 0 < Real.log (Xv : ℝ) := by linarith only [hlogXv_ge, hlogX_400]
          have hlogM_ge : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (M : ℝ) := by
            have h1 := Real.log_le_log (by dsimp only [M_cut]; positivity) hMcut
            dsimp only [M_cut] at h1; rw [pow_one, Real.log_div (ne_of_gt hXv_pos) (ne_of_gt hlogXv_pos)] at h1
            have hll_le : Real.log (Real.log (Xv : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
              Real.log_le_log hlogXv_pos hlogXv_le
            linarith only [h1, hlogXv_ge, hll_le, hll_le8, hlogX_pos]
          have hlog_n : Real.log ((2 ^ v * M : ℕ) : ℝ) = Real.log (M : ℝ) + (v : ℝ) * Real.log 2 := by
            push_cast; rw [Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow, add_comm]
          have hrpow_n : ((2 ^ v * M : ℕ) : ℝ) ^ ε = Real.exp s_v * (M : ℝ) ^ ε := by
            push_cast; rw [Real.mul_rpow (by positivity) (le_of_lt hM_pos)]
            congr 1; rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]; dsimp only [s_v]; ring_nf
          have hM_gt_B : Real.exp s_v * (M : ℝ) ^ ε < (M : ℝ) := by
            rw [← Real.log_lt_log_iff (by positivity) hM_pos, Real.log_mul (ne_of_gt (Real.exp_pos s_v)) (by positivity),
              Real.log_exp, Real.log_rpow hM_pos]
            have h1 : s_v ≤ 2 * Real.log (Real.log (X : ℝ)) := by
              dsimp only [s_v]; nlinarith only [hε1, hv_log, hloglog_ge2, show 0 ≤ (v : ℝ) * Real.log 2 by positivity]
            have h2 := mul_le_mul_of_nonneg_left hlogM_ge (le_of_lt h1ε)
            linarith only [h1, h2, hll_le16, mul_pos h1ε hlogX_pos,
              show (1 - ε) * Real.log (M : ℝ) = Real.log (M : ℝ) - ε * Real.log (M : ℝ) by ring]
          -- Bound the time difference `|T_{2^v M}(u) - v - T_M(u)| ≤ Δ * σ * √((1 - ε) log M)`:
          have hshift : |μ * (1 - ε) * ((v : ℝ) * Real.log 2) - (v : ℝ) +
              u * σ * (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ)))| ≤
              Δ * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) := by
            have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith only [hlogM_ge, hlogX_400]
            have hrt_diff : 0 ≤ Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ)) ∧
                Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ)) ≤
                  Real.sqrt (1 - ε) * ((v : ℝ) * Real.log 2) / Real.sqrt (Real.log (M : ℝ)) := by
              have hnn_d : 0 ≤ (v : ℝ) * Real.log 2 := by positivity
              have hsum_ge : Real.sqrt ((1 - ε) * Real.log (M : ℝ)) ≤
                  Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) + Real.sqrt ((1 - ε) * Real.log (M : ℝ)) :=
                le_add_of_nonneg_left (Real.sqrt_nonneg _)
              have hsum_pos : 0 < Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) + Real.sqrt ((1 - ε) * Real.log (M : ℝ)) :=
                lt_of_lt_of_le (Real.sqrt_pos.mpr (mul_pos h1ε hlogM_pos)) hsum_ge
              have hsq : (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ))) *
                  (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) + Real.sqrt ((1 - ε) * Real.log (M : ℝ))) =
                  (1 - ε) * ((v : ℝ) * Real.log 2) := by
                have h1 := Real.sq_sqrt (show 0 ≤ (1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2) by positivity)
                have h2 := Real.sq_sqrt (show 0 ≤ (1 - ε) * Real.log (M : ℝ) by positivity)
                linarith only [h1, h2,
                  show (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ))) *
                    (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) + Real.sqrt ((1 - ε) * Real.log (M : ℝ))) =
                    Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) ^ 2 - Real.sqrt ((1 - ε) * Real.log (M : ℝ)) ^ 2 by ring]
              refine ⟨sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith only [h1ε, hnn_d])), ?_⟩
              have heq : Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ)) =
                  (1 - ε) * ((v : ℝ) * Real.log 2) /
                    (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) + Real.sqrt ((1 - ε) * Real.log (M : ℝ))) :=
                (eq_div_iff (ne_of_gt hsum_pos)).mpr hsq
              rw [heq]
              calc _ ≤ (1 - ε) * ((v : ℝ) * Real.log 2) / Real.sqrt ((1 - ε) * Real.log (M : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (mul_pos h1ε hlogM_pos)) hsum_ge
                _ = Real.sqrt (1 - ε) * ((v : ℝ) * Real.log 2) / Real.sqrt (Real.log (M : ℝ)) := by
                    rw [Real.sqrt_mul (le_of_lt h1ε)]
                    field_simp [ne_of_gt (Real.sqrt_pos.mpr h1ε), ne_of_gt (Real.sqrt_pos.mpr hlogM_pos)]
                    rw [Real.sq_sqrt (le_of_lt h1ε)]; ring
            have hrtM_ge : Real.sqrt ((1 - ε) / 4) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt ((1 - ε) * Real.log (M : ℝ)) := by
              rw [← Real.sqrt_mul (by positivity)]
              exact Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hlogM_ge (le_of_lt h1ε); linarith only [this])
            have hpart1 : |μ * (1 - ε) * ((v : ℝ) * Real.log 2) - (v : ℝ)| ≤ 2 * (μ + 1 / Real.log 2) * Real.log (Real.log (X : ℝ)) := by
              have hv_bd : (v : ℝ) ≤ 2 * Real.log (Real.log (X : ℝ)) / Real.log 2 := (le_div_iff₀ hlog2_pos).mpr hv_log
              have hmu_bd : μ * (1 - ε) * ((v : ℝ) * Real.log 2) ≤ 2 * μ * Real.log (Real.log (X : ℝ)) := by
                have h1 := mul_le_mul_of_nonneg_left hv_log (show 0 ≤ μ * (1 - ε) by positivity)
                have h2 : μ * (1 - ε) ≤ μ := by nlinarith only [hε0, hμ_pos]
                have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * Real.log (Real.log (X : ℝ)) by positivity)
                linarith only [h1, h3]
              have hnn1 : 0 ≤ μ * (1 - ε) * ((v : ℝ) * Real.log 2) := by positivity
              have hnn2 : 0 ≤ (v : ℝ) := Nat.cast_nonneg v
              have hrew_p1 : 2 * (μ + 1 / Real.log 2) * Real.log (Real.log (X : ℝ)) =
                  2 * μ * Real.log (Real.log (X : ℝ)) + 2 * Real.log (Real.log (X : ℝ)) / Real.log 2 := by ring
              have hp1a : 0 ≤ 2 * μ * Real.log (Real.log (X : ℝ)) := by positivity
              have hp1b : 0 ≤ 2 * Real.log (Real.log (X : ℝ)) / Real.log 2 := by positivity
              exact abs_le.mpr ⟨by linarith only [hv_bd, hnn1, hrew_p1, hp1a], by linarith only [hmu_bd, hnn2, hrew_p1, hp1b]⟩
            have hpart2 : |u * σ * (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ)))| ≤
                (16 / Real.sqrt (1 - ε)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * (σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ))) := by
              rw [abs_mul, abs_mul, abs_of_pos hσ_pos, abs_of_nonneg hrt_diff.1]
              have h1 := mul_le_mul hu (mul_le_mul_of_nonneg_left hrt_diff.2 (le_of_lt hσ_pos))
                (mul_nonneg (le_of_lt hσ_pos) hrt_diff.1) (by positivity)
              have hrt_logM : (1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (Real.log (M : ℝ)) := by
                have := Real.sqrt_le_sqrt hlogM_ge
                rwa [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
              have h2 : 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (σ * (Real.sqrt (1 - ε) * ((v : ℝ) * Real.log 2) / Real.sqrt (Real.log (M : ℝ)))) ≤
                  16 * σ * Real.sqrt (1 - ε) * Real.sqrt (Real.log (Real.log (X : ℝ))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
                have hm := mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hv_log (Real.sqrt_nonneg (1 - ε)))
                  (by positivity) hrt_logM) (show 0 ≤ 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * σ by positivity)
                have hrew : 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * σ *
                    (Real.sqrt (1 - ε) * (2 * Real.log (Real.log (X : ℝ))) / ((1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ)))) =
                    16 * σ * Real.sqrt (1 - ε) * Real.sqrt (Real.log (Real.log (X : ℝ))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
                  field_simp [ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]; ring
                have hrewL : 4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * (σ * (Real.sqrt (1 - ε) * ((v : ℝ) * Real.log 2) / Real.sqrt (Real.log (M : ℝ)))) =
                    4 * Real.sqrt (Real.log (Real.log (X : ℝ))) * σ * (Real.sqrt (1 - ε) * ((v : ℝ) * Real.log 2) / Real.sqrt (Real.log (M : ℝ))) := by ring
                rw [hrewL, ← hrew]; exact hm
              have hrt_ll_le : Real.sqrt (Real.log (Real.log (X : ℝ))) ≤ Real.sqrt (Real.log (M : ℝ)) :=
                Real.sqrt_le_sqrt (by linarith only [hll_le8, hlogM_ge, hlogX_pos])
              have h3 : 16 * σ * Real.sqrt (1 - ε) * Real.sqrt (Real.log (Real.log (X : ℝ))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) ≤
                  (16 / Real.sqrt (1 - ε)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * (σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ))) := by
                rw [Real.sqrt_mul (le_of_lt h1ε)]
                have h1e_le : Real.sqrt (1 - ε) ≤ 1 := by
                  have := Real.sqrt_le_sqrt (show 1 - ε ≤ 1 by linarith); rwa [Real.sqrt_one] at this
                have h1e_div : Real.sqrt (1 - ε) ≤ 1 / Real.sqrt (1 - ε) * Real.sqrt (1 - ε) := by
                  rw [one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr h1ε))]; exact h1e_le
                have hm := mul_le_mul_of_nonneg_left hrt_ll_le (show 0 ≤ 16 * σ * Real.sqrt (1 - ε) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by positivity)
                have hrew1 : 16 * σ * Real.sqrt (1 - ε) * Real.sqrt (Real.log (Real.log (X : ℝ))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                    16 * σ * Real.sqrt (1 - ε) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * Real.sqrt (Real.log (Real.log (X : ℝ))) := by ring
                have hrew2 : (16 / Real.sqrt (1 - ε)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * (σ * (Real.sqrt (1 - ε) * Real.sqrt (Real.log (M : ℝ)))) =
                    16 * σ * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * Real.sqrt (Real.log (M : ℝ)) := by
                  field_simp [ne_of_gt (Real.sqrt_pos.mpr h1ε)]
                have hm2 := mul_le_mul_of_nonneg_right h1e_le (show 0 ≤ 16 * σ * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * Real.sqrt (Real.log (M : ℝ)) by positivity)
                linarith only [hm, hrew1, hrew2, hm2,
                  show 16 * σ * Real.sqrt (1 - ε) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * Real.sqrt (Real.log (M : ℝ)) =
                    Real.sqrt (1 - ε) * (16 * σ * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * Real.sqrt (Real.log (M : ℝ))) by ring]
              linarith only [h1, h2, h3,
                show |u| * σ * (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ))) =
                  |u| * (σ * (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ)))) by ring]
            have hpart1' : 2 * (μ + 1 / Real.log 2) * Real.log (Real.log (X : ℝ)) ≤
                ((2 * (μ + 1 / Real.log 2)) / (σ * Real.sqrt ((1 - ε) / 4))) *
                  (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * (σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ))) := by
              have h1 := mul_le_mul_of_nonneg_left hrtM_ge
                (show 0 ≤ ((2 * (μ + 1 / Real.log 2)) / (σ * Real.sqrt ((1 - ε) / 4))) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * σ by positivity)
              have h2 : ((2 * (μ + 1 / Real.log 2)) / (σ * Real.sqrt ((1 - ε) / 4))) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * σ *
                  (Real.sqrt ((1 - ε) / 4) * Real.sqrt (Real.log (X : ℝ))) =
                  2 * (μ + 1 / Real.log 2) * Real.log (Real.log (X : ℝ)) := by
                field_simp [ne_of_gt hσ_pos, ne_of_gt (Real.sqrt_pos.mpr (show 0 < (1 - ε) / 4 by positivity)),
                  ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
              linarith only [h1, h2,
                show ((2 * (μ + 1 / Real.log 2)) / (σ * Real.sqrt ((1 - ε) / 4))) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) *
                  (σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ))) =
                  ((2 * (μ + 1 / Real.log 2)) / (σ * Real.sqrt ((1 - ε) / 4))) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * σ *
                  Real.sqrt ((1 - ε) * Real.log (M : ℝ)) by ring]
            have htri := abs_add_le (μ * (1 - ε) * ((v : ℝ) * Real.log 2) - (v : ℝ))
              (u * σ * (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ))))
            dsimp only [Δ, K_Δ]
            linarith only [htri, hpart1, hpart1', hpart2,
              show ((2 * (μ + 1 / Real.log 2)) / (σ * Real.sqrt ((1 - ε) / 4)) + 16 / Real.sqrt (1 - ε)) *
                Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) =
                ((2 * (μ + 1 / Real.log 2)) / (σ * Real.sqrt ((1 - ε) / 4))) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * (σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ))) +
                (16 / Real.sqrt (1 - ε)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) * (σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ))) by ring]
          constructor
          · rintro ⟨k, hkle, hkF⟩
            rw [hlog_n] at hkle; rw [hrpow_n] at hkF
            have hkv : v ≤ k := by
              by_contra hlt; have hle_v : k ≤ v := by omega
              have hge : (M : ℝ) ≤ (F k (2 ^ v * M) : ℝ) := Nat.cast_le.mpr (hF_pow_ge v k M hle_v)
              linarith only [hge, hkF, hM_gt_B]
            refine ⟨k - v, ?_, ?_⟩
            · have hcast : ((k - v : ℕ) : ℝ) = (k : ℝ) - (v : ℝ) := Nat.cast_sub hkv
              rw [hcast]
              linarith only [hkle, (abs_le.mp hshift).2,
                show μ * (1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2) = μ * (1 - ε) * Real.log (M : ℝ) + μ * (1 - ε) * ((v : ℝ) * Real.log 2) by ring,
                show (u + Δ) * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) = u * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) + Δ * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) by ring,
                show u * σ * Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) =
                  u * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) + u * σ * (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ))) by ring]
            · have hk_eq : k = (k - v) + v := (Nat.sub_add_cancel hkv).symm
              rw [hk_eq, hF_add (k - v) v (2 ^ v * M), hF_pow v M] at hkF; exact hkF
          · rintro ⟨k, hkle, hkF⟩
            refine ⟨k + v, ?_, ?_⟩
            · rw [hlog_n, Nat.cast_add]
              linarith only [hkle, (abs_le.mp hshift).1,
                show μ * (1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2) = μ * (1 - ε) * Real.log (M : ℝ) + μ * (1 - ε) * ((v : ℝ) * Real.log 2) by ring,
                show (u - Δ) * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) = u * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) - Δ * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) by ring,
                show u * σ * Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) =
                  u * σ * Real.sqrt ((1 - ε) * Real.log (M : ℝ)) + u * σ * (Real.sqrt ((1 - ε) * (Real.log (M : ℝ) + (v : ℝ) * Real.log 2)) - Real.sqrt ((1 - ε) * Real.log (M : ℝ))) by ring]
            · rw [hrpow_n, hF_add k v (2 ^ v * M), hF_pow v M]; exact hkF
        have hup_v : probOddIcc Xv (fun M => E_all u (2 ^ v * M)) ≤ probOddIcc Xv (P_odd (u + Δ)) + probOddIcc Xv (fun M : ℕ => (M : ℝ) < M_cut) := by
          apply probOddIcc_le_add; intro M hM hE
          by_cases hlt : (M : ℝ) < M_cut
          · exact Or.inr hlt
          · exact Or.inl ((hpw_v M hM (not_lt.mp hlt)).1 hE)
        have hlo_v : probOddIcc Xv (P_odd (u - Δ)) ≤ probOddIcc Xv (fun M => E_all u (2 ^ v * M)) + probOddIcc Xv (fun M : ℕ => (M : ℝ) < M_cut) := by
          apply probOddIcc_le_add; intro M hM hP
          by_cases hlt : (M : ℝ) < M_cut
          · exact Or.inr hlt
          · exact Or.inl ((hpw_v M hM (not_lt.mp hlt)).2 hP)
        have hodd_up := hodd_bd hXv4 hsv_le (u + Δ)
        have hodd_lo := hodd_bd hXv4 hsv_le (u - Δ)
        have hrate_v : K_odd * Real.log (Real.log (Xv : ℝ)) / Real.sqrt (Real.log (Xv : ℝ)) ≤
            2 * K_odd * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
          have hll_le : Real.log (Real.log (Xv : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
            Real.log_le_log (by linarith only [hlogXv_ge, hlogX_400]) hlogXv_le
          have hrt_ge : (1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt (Real.log (Xv : ℝ)) := by
            have := Real.sqrt_le_sqrt (show (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xv : ℝ) by linarith only [hlogXv_ge, hlogX_400])
            rwa [Real.sqrt_mul (by norm_num), show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
          have hfrac : Real.log (Real.log (Xv : ℝ)) / Real.sqrt (Real.log (Xv : ℝ)) ≤ 2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) := by
            calc _ ≤ Real.log (Real.log (X : ℝ)) / ((1 / 2 : ℝ) * Real.sqrt (Real.log (X : ℝ))) :=
                  div_le_div₀ (by linarith only [hloglog_ge2]) hll_le (by positivity) hrt_ge
              _ = _ := by field_simp [ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
          have hm := mul_le_mul_of_nonneg_left hfrac (le_of_lt hKodd_pos)
          linarith only [hm,
            show K_odd * Real.log (Real.log (Xv : ℝ)) / Real.sqrt (Real.log (Xv : ℝ)) = K_odd * (Real.log (Real.log (Xv : ℝ)) / Real.sqrt (Real.log (Xv : ℝ))) by ring,
            show K_odd * (2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)))) = 2 * K_odd * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
        have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
        have hlip_up : |gaussianCDF (u + Δ) - gaussianCDF u| ≤ Δ := by
          have h1 := gaussianCDF_lipschitz (u + Δ) u; rw [show u + Δ - u = Δ by ring, abs_of_nonneg hΔ_nn] at h1
          linarith only [h1, mul_le_mul_of_nonneg_right hinv1 hΔ_nn]
        have hlip_lo : |gaussianCDF (u - Δ) - gaussianCDF u| ≤ Δ := by
          have h1 := gaussianCDF_lipschitz (u - Δ) u; rw [show u - Δ - u = -Δ by ring, abs_neg, abs_of_nonneg hΔ_nn] at h1
          linarith only [h1, mul_le_mul_of_nonneg_right hinv1 hΔ_nn]
        have hrew : (2 * K_odd + K_Δ + 8) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
            2 * K_odd * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) + Δ +
            8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by dsimp only [Δ]; ring
        exact abs_le.mpr ⟨by linarith only [hlo_v, (abs_le.mp hodd_lo).1, hrate_v, (abs_le.mp hlip_lo).1, hsmall_v, hrew],
          by linarith only [hup_v, (abs_le.mp hodd_up).2, hrate_v, (abs_le.mp hlip_up).2, hsmall_v, hrew]⟩
      have hq := gaussianCDF_pos_and_lt_one u
      have hlift := probIcc_sub_le_of_oddIcc_pow_two (K := K_2) (show 1 ≤ X by omega) (E_all u)
        (le_of_lt hq.1) (le_of_lt hq.2) (by positivity) hshells
      have htail2 : (1 : ℝ) / (2 : ℝ) ^ K_2 ≤ 8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
        have h1 : (1 : ℝ) / (2 : ℝ) ^ K_2 ≤ 1 / Real.log (X : ℝ) := div_le_div_of_nonneg_left zero_le_one hlogX_pos (le_of_lt h2K_gt)
        have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
          have := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 by nlinarith only [hlogX_400])
          rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
        have h2 : 1 / Real.log (X : ℝ) ≤ 8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
          rw [div_le_div_iff₀ hlogX_pos (Real.sqrt_pos.mpr hlogX_pos)]; nlinarith only [hrt, hloglog_ge2, hlogX_400]
        linarith only [h1, h2]
      dsimp only [K_mid]
      linarith only [hlift, htail2,
        show (2 * K_odd + K_Δ + 16) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
          (2 * K_odd + K_Δ + 8) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) +
          8 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    -- Extend from `|t| ≤ t₀` to ALL `t : ℝ` via monotonicity + Gaussian tail!
    have hgtail : Real.exp (-(t₀ ^ 2 / 2)) ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have ht2 : t₀ ^ 2 / 2 = 8 * Real.log (Real.log (X : ℝ)) := by dsimp only [t₀]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      rw [ht2, show -(8 * Real.log (Real.log (X : ℝ))) = Real.log (Real.log (X : ℝ)) * (-8) by ring, ← Real.rpow_def_of_pos hlogX_pos]
      have h1 : (Real.log (X : ℝ)) ^ (-(8 : ℝ)) ≤ (Real.log (X : ℝ)) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : (Real.log (X : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (Real.log (X : ℝ)) := by rw [Real.rpow_neg (le_of_lt hlogX_pos), ← Real.sqrt_eq_rpow, inv_eq_one_div]
      linarith only [h1, h2, div_le_div_of_nonneg_right (show (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) by linarith) (Real.sqrt_nonneg (Real.log (X : ℝ)))]
    have hK_mid2 : (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) ≤
        K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2))
        (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
      linarith only [this,
        show (K_mid + 2) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) = (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring,
        show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) = K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    have hE_mono : ∀ {u v : ℝ}, u ≤ v → probIcc X (E_all u) ≤ probIcc X (E_all v) := by
      intro u v huv; apply probIcc_mono; intro n _ ⟨k, hkle, hkF⟩
      have hm := mul_le_mul_of_nonneg_right huv (show 0 ≤ σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) by positivity)
      exact ⟨k, by linarith only [hkle, hm,
        show u * σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) = u * (σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ))) by ring,
        show v * σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) = v * (σ * Real.sqrt ((1 - ε) * Real.log (n : ℝ))) by ring], hkF⟩
    by_cases ht_abs : |t| ≤ t₀
    · have h1 := hmid t ht_abs; have hnn : 0 ≤ 2 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
      linarith only [h1, hK_mid2, hnn, show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
        K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) + 2 * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    · push Not at ht_abs
      rcases lt_or_gt_of_ne (show t ≠ 0 by intro h0; rw [h0, abs_zero] at ht_abs; linarith) with ht_neg | ht_pos
      · have ht_le : t ≤ -t₀ := by rw [abs_of_neg ht_neg] at ht_abs; linarith
        have h1 := hmid (-t₀) (by rw [abs_neg, abs_of_pos (by linarith)])
        have h2 := hE_mono ht_le; have h3 := gaussianCDF_neg_le ht₀_ge1; have h4 := gaussianCDF_mono ht_le
        have hp0 := probIcc_nonneg X (E_all t); have hq0 := (gaussianCDF_pos_and_lt_one t).1
        have hrate_nn : 0 ≤ K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have hrate0 : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have habs : |probIcc X (E_all t) - gaussianCDF t| ≤ (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
          abs_le.mpr ⟨by linarith only [hp0, h4, h3, hgtail, hrate_nn, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) + 2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring],
            by linarith only [h2, (abs_le.mp h1).2, h3, hgtail, hq0, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) + 2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring]⟩
        exact le_trans habs hK_mid2
      · have ht_ge : t₀ ≤ t := by rw [abs_of_pos ht_pos] at ht_abs; linarith
        have h1 := hmid t₀ (by rw [abs_of_pos (by linarith)])
        have h2 := hE_mono ht_ge; have h3 := one_sub_gaussianCDF_le ht₀_ge1; have h4 := gaussianCDF_mono ht_ge
        have hp1 := probIcc_le_one X (E_all t); have hq1 := (gaussianCDF_pos_and_lt_one t).2
        have hrate_nn : 0 ≤ K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have hrate0 : 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by positivity
        have habs : |probIcc X (E_all t) - gaussianCDF t| ≤ (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
          abs_le.mpr ⟨by linarith only [h2, (abs_le.mp h1).1, h3, hgtail, hq1, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) + 2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring],
            by linarith only [hp1, h4, h3, hgtail, hrate_nn, hrate0,
              show (K_mid + 2) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) =
                K_mid * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) + 2 * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring]⟩
        exact le_trans habs hK_mid2
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt L_min := Real.sqrt_le_sqrt (le_of_lt hlt)
      have hrat : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ)) := (one_le_div hll4_pos).mpr hllX_ge4
      have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg L_min)
      linarith only [hrt, hm, show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) =
        Real.sqrt L_min * (Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ))) by ring]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) (K_mid + 2))
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    have habs1 : |probIcc X (E_all t) - gaussianCDF t| ≤ 1 := by
      have hp0 := probIcc_nonneg X (E_all t); have hp1 := probIcc_le_one X (E_all t); have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith only [hp0, hq.2], by linarith only [hp1, hq.1]⟩
    linarith only [habs1, h1, h2,
      show K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) = K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring,
      show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]

/-- **Theorem 7.1 (Compressed Collatz `n^ε`-Stopping-Time Gaussian CLT on ALL `[1, X]`)**:
For EVERY `0 < ε < 1`, across ALL positive integers `n ∈ [1, X]` (even and odd!),
the compressed stopping time to `n^ε` obeys the Lagarias–Weiss (1992) Gaussian CLT with
mean `compMu (1 - ε) log n` (`compMu = 2 / log(4/3)`), std `compSigma √((1 - ε) log n)`
(`compSigma = √2 log 3 / (log(4/3))^(3/2)`), and rate `O_ε((log log X) / √(log X))`! -/
theorem lagarias_weiss_compressed_eps_clt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probIcc X (fun n =>
            ∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (n : ℝ) +
                t * compSigma * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) ∧
              (compIter k n : ℝ) ≤ (n : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
  clt_lift_all_Icc compIter hε0 hε1 compMu_pos compSigma_pos
    compIter_add compIter_two_pow_mul (fun v _ M hk => compIter_two_pow_mul_ge v M hk)
    (fun _ hCs => lagarias_weiss_compressed_eps_clt_odd_Icc_shift hε0 hε1 hCs)

/-- **Theorem 7.1 (Standard Collatz `n^ε`-Stopping-Time Gaussian CLT on ALL `[1, X]`)**:
For EVERY `0 < ε < 1`, across ALL positive integers `n ∈ [1, X]` (even and odd!),
the standard Collatz stopping time to `n^ε` obeys the Lagarias–Weiss (1992) Gaussian CLT with
mean `collatzMu (1 - ε) log n` (`collatzMu = 3 / log(4/3)`), std `collatzSigma √((1 - ε) log n)`
(`collatzSigma = √2 log 6 / (log(4/3))^(3/2)`), and rate `O_ε((log log X) / √(log X))`! -/
theorem lagarias_weiss_standard_eps_clt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probIcc X (fun n =>
            ∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (n : ℝ) +
                t * collatzSigma * Real.sqrt ((1 - ε) * Real.log (n : ℝ)) ∧
              (collatzIter k n : ℝ) ≤ (n : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) :=
  clt_lift_all_Icc collatzIter hε0 hε1 collatzMu_pos collatzSigma_pos
    collatzIter_add collatzIter_two_pow_mul (fun v _ M hk => collatzIter_two_pow_mul_ge v M hk)
    (fun _ hCs => lagarias_weiss_standard_eps_clt_odd_Icc_shift hε0 hε1 hCs)

/-- Lifting bad events from `oddIcc X` to `apIcc X a b` when `2 ∣ a`, `Odd b`, `4 * a ≤ X`. -/
private theorem probApIcc_le_of_probOddIcc_clt {X a b : ℕ} (ha : 1 ≤ a) (h2a : 2 ∣ a) (hb : Odd b)
    (hX4a : 4 * a ≤ X) (Q : ℕ → Prop) :
    probApIcc X a b Q ≤ 2 * (a : ℝ) * probOddIcc X Q := by
  classical
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hX4R : 4 * (a : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX4a
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hsub : apIcc X a b ⊆ oddIcc X := by
    intro N hN; simp only [apIcc, oddIcc, Finset.mem_filter] at hN ⊢
    refine ⟨hN.1, ?_⟩
    rcases h2a with ⟨k, hk⟩
    have h2 : N % 2 = b % 2 := by
      have := congrArg (· % 2) hN.2; simpa [hk, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)] using this
    exact Nat.odd_iff.mpr (by rw [h2]; exact Nat.odd_iff.mp hb)
  have hap_ge : (X : ℝ) / (2 * (a : ℝ)) ≤ ((apIcc X a b).card : ℝ) := by
    have hb1 := (card_apIcc_bounds ha X b).1
    have h1 : (1 : ℝ) ≤ (X : ℝ) / (2 * (a : ℝ)) := by rw [one_le_div (by positivity)]; linarith only [hX4R]
    linarith only [hb1, h1, show (X : ℝ) / (a : ℝ) = 2 * ((X : ℝ) / (2 * (a : ℝ))) by ring]
  have hap_pos : (0 : ℝ) < ((apIcc X a b).card : ℝ) := lt_of_lt_of_le (by positivity) hap_ge
  have hodd_le : ((oddIcc X).card : ℝ) ≤ (X : ℝ) := by
    rw [oddIcc_card_eq]; exact_mod_cast (show (X + 1) / 2 ≤ X by omega)
  have hodd_pos : (0 : ℝ) < ((oddIcc X).card : ℝ) := lt_of_lt_of_le hap_pos (Nat.cast_le.mpr (Finset.card_le_card hsub))
  have hfilt : (((apIcc X a b).filter Q).card : ℝ) ≤ (((oddIcc X).filter Q).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter Q hsub))
  unfold probApIcc probOddIcc
  have hstep : (((apIcc X a b).filter Q).card : ℝ) / ((apIcc X a b).card : ℝ) ≤
      2 * (a : ℝ) * ((((oddIcc X).filter Q).card : ℝ) / ((oddIcc X).card : ℝ)) := by
    have hratio : ((oddIcc X).card : ℝ) / ((apIcc X a b).card : ℝ) ≤ 2 * (a : ℝ) := by
      rw [div_le_iff₀ hap_pos]
      have := mul_le_mul_of_nonneg_left hap_ge (show 0 ≤ 2 * (a : ℝ) by positivity)
      rw [mul_div_cancel₀ _ (by positivity)] at this; linarith only [hodd_le, this]
    calc (((apIcc X a b).filter Q).card : ℝ) / ((apIcc X a b).card : ℝ)
        ≤ (((oddIcc X).filter Q).card : ℝ) / ((apIcc X a b).card : ℝ) := div_le_div_of_nonneg_right hfilt (le_of_lt hap_pos)
      _ = (((oddIcc X).card : ℝ) / ((apIcc X a b).card : ℝ)) * ((((oddIcc X).filter Q).card : ℝ) / ((oddIcc X).card : ℝ)) := by
            field_simp [ne_of_gt hap_pos, ne_of_gt hodd_pos]
      _ ≤ 2 * (a : ℝ) * ((((oddIcc X).filter Q).card : ℝ) / ((oddIcc X).card : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio (div_nonneg (Nat.cast_nonneg _) (le_of_lt hodd_pos))
  convert hstep

private theorem probApIcc_le_add_clt {X a b : ℕ} {P Q R : ℕ → Prop}
    (h : ∀ N ∈ apIcc X a b, P N → Q N ∨ R N) :
    probApIcc X a b P ≤ probApIcc X a b Q + probApIcc X a b R := by
  classical
  unfold probApIcc; rw [← add_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]; apply Nat.cast_le.mpr
  have hsub : (apIcc X a b).filter P ⊆ (apIcc X a b).filter Q ∪ (apIcc X a b).filter R := by
    intro N hN; simp only [Finset.mem_union, Finset.mem_filter] at hN ⊢
    rcases h N hN.1 hN.2 with hQ | hR
    · exact Or.inl ⟨hN.1, hQ⟩
    · exact Or.inr ⟨hN.1, hR⟩
  convert le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Unified transfer from Syracuse CLT to `compIter` / `collatzIter` along `2^u 3^v`-APs (`u ≥ 1`, `Odd b`). -/
private theorem clt_from_syracuse_ap_two_three_pow
    (F : ℕ → ℕ → ℕ) (u v b : ℕ) (hu : 1 ≤ u) (hb : Odd b)
    {μ σ b_log c_off ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hb_pos : 0 < b_log) (hcoff_nn : 0 ≤ c_off)
    (hmu_id : syrMu * b_log = μ * Real.log 2 - 1)
    (hsig_id : syrSigma * b_log = σ * Real.log 2)
    (hbridge_fast : ∀ {N m_min m_hi L : ℕ}, N % 2 = 1 → ∀ {B T : ℝ},
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_hi, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_hi → syracuseVal (syracuseIter j N) ≤ L) →
      (∃ k : ℕ, (k : ℝ) ≤ T ∧ (F k N : ℝ) ≤ B) →
      ∃ j ≤ m_hi, ((j : ℝ) * b_log ≤ (T + c_off + (L : ℝ)) * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) ∧
        (syracuseIter j N : ℝ) ≤ B)
    (hbridge_slow : ∀ {N m_min m_lo L : ℕ}, N % 2 = 1 → ∀ {B T : ℝ}, 0 < B →
      (∀ j ≤ m_min, B < (syracuseIter j N : ℝ)) →
      (∃ j ≤ m_lo, (syracuseIter j N : ℝ) ≤ B) →
      (∀ j, m_min ≤ j → j < m_lo → syracuseVal (syracuseIter j N) ≤ L) →
      (∀ j < m_lo, Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2) ≤ 1) →
      ((m_lo : ℝ) * b_log + (c_off + (L : ℝ)) * Real.log 2 + 1 ≤
        T * Real.log 2 - (Real.log (N : ℝ) - Real.log B)) →
      ∃ k : ℕ, (k : ℝ) ≤ T ∧ (F k N : ℝ) ≤ B) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probApIcc X (2 ^ u * 3 ^ v) b (fun N =>
            ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) +
                t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (F k N : ℝ) ≤ (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  set a : ℕ := 2 ^ u * 3 ^ v
  have ha1 : 1 ≤ a := Nat.mul_pos (pow_pos (by norm_num) u) (pow_pos (by norm_num) v)
  have h2a : 2 ∣ a := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    exact ⟨2 ^ u' * 3 ^ v, by dsimp only [a]; ring⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := log_four_thirds_pos_clt
  have h1ε : 0 < 1 - ε := by linarith
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  set c_hi : ℝ := (1 - ε / 2) / Real.log (4 / 3 : ℝ)
  have hc_hi_pos : 0 < c_hi := div_pos (by linarith) hlog43_pos
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := div_lt_div_of_pos_right (by linarith) hlog43_pos
  set ρ : ℝ := min ((1 / 5 : ℝ) * tvBeta) ((1 - ε) / (4 * Real.log (4 / 3 : ℝ)))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_le : ρ ≤ (2 / 5 : ℝ) * tvBeta := le_trans (min_le_left _ _) (by linarith)
  obtain ⟨K_syr, hKsyr_pos, hsyr_clt⟩ := lagarias_weiss_syracuse_eps_clt_ap_two_three_pow u v b hu hb hε0 hε1
  obtain ⟨C_syr, K_conc, hCsyr_pos, hKconc_pos, hconc⟩ :=
    lagarias_weiss_syracuse_diffusive_concentration_odd_Icc hε0 hε1 1 le_rfl
  obtain ⟨K_val, hKval_pos, hval_tail⟩ := probOddIcc_syrVal_window_tail 1 le_rfl hρ_pos hρ_le hc_hi_pos hc_hi_lt
  obtain ⟨K_lin, hKlin_pos, hlin_tail⟩ := probOddIcc_log_orbit_approx 1 le_rfl hc_hi_pos hc_hi_lt
  obtain ⟨L_1, _, hbd1⟩ := sqrt_mul_log_le_mul_clt
    (c := min (ε / (4 * C_syr * Real.log (4 / 3 : ℝ))) ((1 - ε) / (8 * C_syr * Real.log (4 / 3 : ℝ))))
    (lt_min (by positivity) (by positivity))
  obtain ⟨L_3, _, hbd3⟩ := log_le_mul_sqrt_mul_log_clt (c := 1) one_pos
  obtain ⟨L_4, _, hbd4⟩ := sqrt_mul_log_le_mul_clt (c := 1 / 4) (by norm_num)
  set L_min : ℝ := max (max L_1 (max L_3 L_4)) (max (max 400 (Real.log ((4 * a : ℕ) : ℝ) + 4)) (max (8 / (1 - ε)) (8 / ε)))
  have hll4_pos : 0 < Real.log (Real.log (4 : ℝ)) := by
    apply Real.log_pos; have := Real.log_lt_log (Real.exp_pos 1) (show Real.exp 1 < 4 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  set K_Δ : ℝ := ((c_off + 30) * Real.log 2 + 1) / (b_log * syrSigma * Real.sqrt ((1 - ε) / 2))
  set K_big : ℝ := K_syr + K_Δ + 2 * (a : ℝ) * (4 + K_conc + K_val + K_lin)
  set K : ℝ := max (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) K_big
  refine ⟨K, lt_of_lt_of_le (by have := syrSigma_pos; positivity) (le_max_right _ _), fun {X} hX4 t => ?_⟩
  have hX2 : 2 ≤ X := by omega
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hllX_ge4 : Real.log (Real.log (4 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX4))
  have hllX_pos : 0 < Real.log (Real.log (X : ℝ)) := lt_of_lt_of_le hll4_pos hllX_ge4
  set P_F : ℕ → Prop := fun N =>
    ∃ k : ℕ, (k : ℝ) ≤ μ * (1 - ε) * Real.log (N : ℝ) + t * σ * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
      (F k N : ℝ) ≤ (N : ℝ) ^ ε
  by_cases hlarge : L_min ≤ Real.log (X : ℝ)
  · have hlogX_400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge))
    have hX4a : 4 * a ≤ X := by
      have h1 : Real.log ((4 * a : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
        have := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hlarge)); linarith
      exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp h1
    have hL1 : L_1 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlarge)
    have hL3 : L_3 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hL4 : L_4 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlarge))
    have hloglog_ge : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) := by
      have : Real.exp 1 ≤ Real.log (X : ℝ) := by linarith [Real.exp_one_lt_d9, hlogX_400]
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    set W : ℝ := Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))
    set N_cut : ℝ := (X : ℝ) / (Real.log (X : ℝ)) ^ (1 : ℕ)
    set m_min : ℕ := ⌊ρ * Real.log (X : ℝ)⌋₊ + 1
    set m_hi : ℕ := ⌊c_hi * Real.log (X : ℝ)⌋₊
    set L_val : ℕ := ⌊((4 * 1 + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ + 10
    set δ_lin : ℝ := (1 - c_hi * Real.log (4 / 3 : ℝ)) / 4
    have hX_lin_le1 : (X : ℝ) ^ (-δ_lin) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ X by omega))
        (by dsimp only [δ_lin, c_hi]; rw [div_mul_cancel₀ _ (ne_of_gt hlog43_pos)]; linarith)
    have hll_le_qtr : Real.log (Real.log (X : ℝ)) ≤ (1 / 4) * Real.log (X : ℝ) := by
      have h1 := hbd3 (Real.log (X : ℝ)) hL3; have h2 := hbd4 (Real.log (X : ℝ)) hL4; linarith only [h1, h2]
    set Δ : ℝ := K_Δ * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))
    have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ, K_Δ]; have := syrSigma_pos; positivity
    set Bad : ℕ → Prop := fun N =>
      (N : ℝ) < N_cut ∨
      ((∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
          (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε) ∨
        (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
          (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) ∨
      (∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)) ∨
      (∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) < Real.log (syracuseIter j N : ℝ) -
        (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))
    have hBad_odd : probOddIcc X Bad ≤ (4 + K_conc + K_val + K_lin) * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by
      have h1 := probOddIcc_lt_cut_le (A := 1) hX4 (by push_cast; linarith only [hll_le_qtr, hlogX_pos])
      rw [Nat.cast_one] at h1
      have h2 := hconc hX4; rw [Nat.cast_one] at h2
      have h3 := hval_tail hX2 (m_lo := m_min) (m_hi := m_hi) (by
        have h1' : ((⌊ρ * Real.log (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≥ ρ * Real.log (X : ℝ) := by push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
        exact h1') le_rfl
      rw [Nat.cast_one] at h3
      have h4 := hlin_tail hX2 (m := m_hi) le_rfl; rw [Nat.cast_one] at h4
      have hu1 := probOddIcc_le_add (X := X) (P := Bad) (fun _ _ h => h)
      have hu2 := probOddIcc_le_add (X := X) (fun _ _ h => h)
        (P := fun N => ((∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ∧
            (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε) ∨
          (∀ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) →
            (N : ℝ) ^ ε < (syracuseIter j N : ℝ))) ∨
          ((∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)) ∨
          (∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) < Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2))))
      have hu3 := probOddIcc_le_add (X := X) (fun _ _ h => h)
        (P := fun N => (∃ j ∈ Finset.Icc m_min m_hi, L_val < syracuseVal (syracuseIter j N)) ∨
          (∃ j ≤ m_hi, (X : ℝ) ^ (-δ_lin) < Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)))
      linarith only [hu1, hu2, hu3, h1, h2, h3, h4,
        show (4 + K_conc + K_val + K_lin) * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) =
          4 * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) + K_conc * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) +
          K_val * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) + K_lin * (Real.log (X : ℝ)) ^ (-(1 : ℝ)) by ring]
    have hBad_ap : probApIcc X a b Bad ≤ 2 * (a : ℝ) * (4 + K_conc + K_val + K_lin) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      have h1 := probApIcc_le_of_probOddIcc_clt ha1 h2a hb hX4a Bad
      have hinv_le : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
        rw [Real.rpow_neg_one, inv_eq_one_div, div_le_div_iff₀ hlogX_pos (Real.sqrt_pos.mpr hlogX_pos), one_mul]
        have h1' : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) := by
          have := Real.sqrt_le_sqrt (show Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 by nlinarith only [hlogX_400])
          rwa [Real.sqrt_sq (le_of_lt hlogX_pos)] at this
        linarith only [h1', mul_le_mul_of_nonneg_left hloglog_ge (le_of_lt hlogX_pos)]
      have h2 := mul_le_mul_of_nonneg_left (le_trans hBad_odd (mul_le_mul_of_nonneg_left hinv_le (show 0 ≤ 4 + K_conc + K_val + K_lin by positivity))) (show 0 ≤ 2 * (a : ℝ) by positivity)
      linarith only [h1, h2,
        show 2 * (a : ℝ) * ((4 + K_conc + K_val + K_lin) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)))) =
          2 * (a : ℝ) * (4 + K_conc + K_val + K_lin) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]
    have hpw : ∀ N ∈ apIcc X a b, ¬ Bad N →
        (P_F N → ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + (t + Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε) ∧
        ((∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + (t - Δ) * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
          (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε) → P_F N) := by
      intro N hN hnot
      dsimp only [Bad] at hnot
      push Not at hnot
      rcases hnot with ⟨hNcut, ⟨hno_fast, hreach_syr⟩, hval_ok, hlin_ok⟩
      rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1 with ⟨hN1, hNX⟩
      have hodd : N % 2 = 1 := by
        rcases h2a with ⟨k, hk⟩
        have h2 : N % 2 = b % 2 := by
          have := congrArg (· % 2) (Finset.mem_filter.mp hN).2
          simpa [hk, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k)] using this
        rw [h2]; exact Nat.odd_iff.mp hb
      have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log (Nat.cast_pos.mpr hN1) (Nat.cast_le.mpr hNX)
      have hlogN_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hNcut
        dsimp only [N_cut] at h1; rw [pow_one, Real.log_div (by positivity) (ne_of_gt hlogX_pos)] at h1
        linarith only [h1, hll_le_qtr, hlogX_pos]
      have hWN_le : Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤ W := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul hlogN_le (Real.log_le_log (by linarith only [hlogN_ge, hlogX_400]) hlogN_le)
          (Real.log_nonneg (by linarith only [hlogN_ge, hlogX_400])) (le_of_lt hlogX_pos)
      have hW1 : C_syr * Real.log (4 / 3 : ℝ) * W ≤ (ε / 4) * Real.log (X : ℝ) := by
        have h1 := le_trans (hbd1 (Real.log (X : ℝ)) hL1) (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_syr * Real.log (4 / 3 : ℝ) by positivity)
        have hrew : C_syr * Real.log (4 / 3 : ℝ) * (ε / (4 * C_syr * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
            (ε / 4) * Real.log (X : ℝ) := by field_simp [ne_of_gt hCsyr_pos, ne_of_gt hlog43_pos]
        linarith only [h2, hrew]
      have hW2 : C_syr * Real.log (4 / 3 : ℝ) * W ≤ ((1 - ε) / 8) * Real.log (X : ℝ) := by
        have h1 := le_trans (hbd1 (Real.log (X : ℝ)) hL1) (mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlogX_pos))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C_syr * Real.log (4 / 3 : ℝ) by positivity)
        have hrew : C_syr * Real.log (4 / 3 : ℝ) * ((1 - ε) / (8 * C_syr * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ)) =
            ((1 - ε) / 8) * Real.log (X : ℝ) := by field_simp [ne_of_gt hCsyr_pos, ne_of_gt hlog43_pos]
        linarith only [h2, hrew]
      have h1_le1e : (1 : ℝ) ≤ ((1 - ε) / 8) * Real.log (X : ℝ) := by
        have h8 : 8 / (1 - ε) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
        have := (div_le_iff₀ h1ε).mp h8; linarith
      have h1_lee : (1 : ℝ) ≤ (ε / 8) * Real.log (X : ℝ) := by
        have h8 : 8 / ε ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hlarge))
        have := (div_le_iff₀ hε0).mp h8; linarith
      have hsyr_mul : syrMu * (1 - ε) * Real.log (N : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε) * Real.log (N : ℝ) := by
        unfold syrMu; field_simp [ne_of_gt hlog43_pos]
      have hmmin_le : (m_min : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) := by
        rw [← mul_le_mul_iff_right₀ hlog43_pos]
        have hm1 := mul_le_mul_of_nonneg_right (show (m_min : ℝ) ≤ ρ * Real.log (X : ℝ) + 1 by
          have hcast : (m_min : ℝ) = (⌊ρ * Real.log (X : ℝ)⌋₊ : ℝ) + 1 := by push_cast [m_min]; rfl
          linarith only [hcast, Nat.floor_le (by positivity : 0 ≤ ρ * Real.log (X : ℝ))]) (le_of_lt hlog43_pos)
        have hρ43 : ρ * Real.log (4 / 3 : ℝ) ≤ (1 - ε) / 4 := by
          calc ρ * Real.log (4 / 3 : ℝ)
              ≤ (1 - ε) / (4 * Real.log (4 / 3 : ℝ)) * Real.log (4 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hlog43_pos)
            _ = (1 - ε) / 4 := by field_simp [ne_of_gt hlog43_pos]
        have hm2 := mul_le_mul_of_nonneg_right hρ43 (le_of_lt hlogX_pos)
        have hm3 := mul_le_mul_of_nonneg_left hWN_le (show 0 ≤ C_syr * Real.log (4 / 3 : ℝ) by positivity)
        have hm4 := mul_le_mul_of_nonneg_left hlogN_ge (le_of_lt h1ε)
        linarith only [hm1, hm2, hm3, hm4, hW2, h1_le1e, hsyr_mul, log_four_thirds_lt_one_clt,
          show (ρ * Real.log (X : ℝ) + 1) * Real.log (4 / 3 : ℝ) = (ρ * Real.log (4 / 3 : ℝ)) * Real.log (X : ℝ) + Real.log (4 / 3 : ℝ) by ring,
          show (syrMu * (1 - ε) * Real.log (N : ℝ) - C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (N : ℝ) * Real.log (4 / 3 : ℝ) - C_syr * Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) by ring]
      have hmhi_ge : syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) ≤ (m_hi : ℝ) := by
        rw [← mul_le_mul_iff_right₀ hlog43_pos]
        have hm1 := mul_le_mul_of_nonneg_right (show c_hi * Real.log (X : ℝ) - 1 ≤ (m_hi : ℝ) by
          have := Nat.lt_floor_add_one (c_hi * Real.log (X : ℝ)); dsimp only [m_hi]; linarith only [this]) (le_of_lt hlog43_pos)
        have hchi_mul : c_hi * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) = (1 - ε / 2) * Real.log (X : ℝ) := by
          dsimp only [c_hi]; field_simp [ne_of_gt hlog43_pos]
        have hm2 := mul_le_mul_of_nonneg_left hlogN_le (le_of_lt h1ε)
        have hm3 := mul_le_mul_of_nonneg_left hWN_le (show 0 ≤ C_syr * Real.log (4 / 3 : ℝ) by positivity)
        linarith only [hm1, hchi_mul, hm2, hm3, hW1, h1_lee, hsyr_mul, log_four_thirds_lt_one_clt, mul_pos hε0 hlogX_pos,
          show (c_hi * Real.log (X : ℝ) - 1) * Real.log (4 / 3 : ℝ) = c_hi * Real.log (X : ℝ) * Real.log (4 / 3 : ℝ) - Real.log (4 / 3 : ℝ) by ring,
          show (syrMu * (1 - ε) * Real.log (N : ℝ) + C_syr * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ)))) * Real.log (4 / 3 : ℝ) =
            syrMu * (1 - ε) * Real.log (N : ℝ) * Real.log (4 / 3 : ℝ) + C_syr * Real.log (4 / 3 : ℝ) * Real.sqrt (Real.log (N : ℝ) * Real.log (Real.log (N : ℝ))) by ring]
      have hΔ_ge : (c_off + (L_val : ℝ)) * Real.log 2 + |(0 : ℝ)| + 1 ≤
          Δ * b_log * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) := by
        rw [abs_zero, add_zero]
        have hL_le : (L_val : ℝ) ≤ 30 * Real.log (Real.log (X : ℝ)) := by
          have hcast : (L_val : ℝ) = (⌊((4 * 1 + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ))⌋₊ : ℝ) + 10 := by push_cast [L_val]; rfl
          have hfl := Nat.floor_le (by positivity : 0 ≤ ((4 * 1 + 16 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)))
          norm_num at hcast hfl; linarith only [hcast, hfl, hloglog_ge]
        have hlhs : (c_off + (L_val : ℝ)) * Real.log 2 + 1 ≤ ((c_off + 30) * Real.log 2 + 1) * Real.log (Real.log (X : ℝ)) := by
          have hc_ll : c_off * Real.log 2 ≤ c_off * Real.log 2 * Real.log (Real.log (X : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hloglog_ge (show 0 ≤ c_off * Real.log 2 by positivity); linarith only [this]
          have hL_mul := mul_le_mul_of_nonneg_right hL_le (le_of_lt hlog2_pos)
          linarith only [hc_ll, hL_mul, hloglog_ge,
            show ((c_off + 30) * Real.log 2 + 1) * Real.log (Real.log (X : ℝ)) =
              c_off * Real.log 2 * Real.log (Real.log (X : ℝ)) + 30 * Real.log (Real.log (X : ℝ)) * Real.log 2 + Real.log (Real.log (X : ℝ)) by ring,
            show (c_off + (L_val : ℝ)) * Real.log 2 = c_off * Real.log 2 + (L_val : ℝ) * Real.log 2 by ring]
        have hrt_ge : Real.sqrt ((1 - ε) / 2) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt ((1 - ε) * Real.log (N : ℝ)) := by
          rw [← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hlogN_ge (le_of_lt h1ε); linarith only [this])
        have hrhs : ((c_off + 30) * Real.log 2 + 1) * Real.log (Real.log (X : ℝ)) ≤
            Δ * b_log * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left hrt_ge (show 0 ≤ Δ * b_log * syrSigma by have := syrSigma_pos; positivity)
          have h2 : Δ * b_log * syrSigma * (Real.sqrt ((1 - ε) / 2) * Real.sqrt (Real.log (X : ℝ))) =
              ((c_off + 30) * Real.log 2 + 1) * Real.log (Real.log (X : ℝ)) := by
            dsimp only [Δ, K_Δ]
            field_simp [ne_of_gt hb_pos, ne_of_gt syrSigma_pos, ne_of_gt (Real.sqrt_pos.mpr (show 0 < (1 - ε) / 2 by positivity)),
              ne_of_gt (Real.sqrt_pos.mpr hlogX_pos)]
          linarith only [h1, h2]
        exact le_trans hlhs hrhs
      have hres := clt_from_syracuse_pointwise F (s := 0) (t := t) hN1 hε1 hb_pos hmu_id hsig_id hΔ_ge
        (fun j hj => by simpa [Real.exp_zero, one_mul] using hno_fast j (le_trans (Nat.cast_le.mpr hj) hmmin_le))
        (let ⟨j, hjle, hjB⟩ := hreach_syr; ⟨j, by exact_mod_cast le_trans hjle hmhi_ge, by simpa [Real.exp_zero, one_mul] using hjB⟩)
        (fun j hj1 hj2 => hval_ok j (Finset.mem_Icc.mpr ⟨hj1, le_of_lt hj2⟩))
        (fun j hj => le_trans (hlin_ok j (le_of_lt hj)) hX_lin_le1)
        (hbridge_fast hodd) (hbridge_slow hodd)
      exact ⟨fun hP => by simpa [Real.exp_zero, one_mul] using hres.1 (by simpa [P_F, Real.exp_zero, one_mul] using hP),
        fun hS => by simpa [P_F, Real.exp_zero, one_mul] using hres.2 (by simpa [Real.exp_zero, one_mul] using hS)⟩
    set S_ev : ℝ → ℕ → Prop := fun w N =>
      ∃ j : ℕ, (j : ℝ) ≤ syrMu * (1 - ε) * Real.log (N : ℝ) + w * syrSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
        (syracuseIter j N : ℝ) ≤ (N : ℝ) ^ ε
    have hup : probApIcc X a b P_F ≤ probApIcc X a b (S_ev (t + Δ)) + probApIcc X a b Bad := by
      apply probApIcc_le_add_clt; intro N hN hP
      by_cases hB : Bad N
      · exact Or.inr hB
      · exact Or.inl ((hpw N hN hB).1 hP)
    have hlo : probApIcc X a b (S_ev (t - Δ)) ≤ probApIcc X a b P_F + probApIcc X a b Bad := by
      apply probApIcc_le_add_clt; intro N hN hS
      by_cases hB : Bad N
      · exact Or.inr hB
      · exact Or.inl ((hpw N hN hB).2 hS)
    have hclt_up := hsyr_clt hX4 (t + Δ)
    have hclt_lo := hsyr_clt hX4 (t - Δ)
    have hinv1 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one sqrt_two_pi_pos]; linarith [sqrt_two_pi_gt_two]
    have hlip_up : |gaussianCDF (t + Δ) - gaussianCDF t| ≤ Δ := by
      have h1 := gaussianCDF_lipschitz (t + Δ) t; rw [show t + Δ - t = Δ by ring, abs_of_nonneg hΔ_nn] at h1
      linarith only [h1, mul_le_mul_of_nonneg_right hinv1 hΔ_nn]
    have hlip_lo : |gaussianCDF (t - Δ) - gaussianCDF t| ≤ Δ := by
      have h1 := gaussianCDF_lipschitz (t - Δ) t; rw [show t - Δ - t = -Δ by ring, abs_neg, abs_of_nonneg hΔ_nn] at h1
      linarith only [h1, mul_le_mul_of_nonneg_right hinv1 hΔ_nn]
    have hK_ge := mul_le_mul_of_nonneg_right (le_max_right (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) K_big)
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    dsimp only [K_big] at hK_ge
    have hrew_all : (K_syr + K_Δ + 2 * (a : ℝ) * (4 + K_conc + K_val + K_lin)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        K_syr * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) + Δ +
        2 * (a : ℝ) * (4 + K_conc + K_val + K_lin) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      dsimp only [Δ]; ring
    exact abs_le.mpr ⟨by linarith only [hlo, (abs_le.mp hclt_lo).1, (abs_le.mp hlip_lo).1, hBad_ap, hK_ge, hrew_all,
        show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) = K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring],
      by linarith only [hup, (abs_le.mp hclt_up).2, (abs_le.mp hlip_up).2, hBad_ap, hK_ge, hrew_all,
        show K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) = K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]⟩
  · have hlt : Real.log (X : ℝ) < L_min := not_le.mp hlarge
    have h1 : (1 : ℝ) ≤ (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
      rw [one_le_div (Real.sqrt_pos.mpr hlogX_pos)]
      have hrt : Real.sqrt (Real.log (X : ℝ)) ≤ Real.sqrt L_min := Real.sqrt_le_sqrt (le_of_lt hlt)
      have hrat : (1 : ℝ) ≤ Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ)) := (one_le_div hll4_pos).mpr hllX_ge4
      have hm := mul_le_mul_of_nonneg_left hrat (Real.sqrt_nonneg L_min)
      linarith only [hrt, hm, show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) =
        Real.sqrt L_min * (Real.log (Real.log (X : ℝ)) / Real.log (Real.log (4 : ℝ))) by ring]
    have h2 := mul_le_mul_of_nonneg_right (le_max_left (Real.sqrt L_min / Real.log (Real.log (4 : ℝ))) K_big)
      (show 0 ≤ Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by positivity)
    have habs1 : |probApIcc X a b P_F - gaussianCDF t| ≤ 1 := by
      have hp0 := probApIcc_nonneg X a b P_F; have hp1 := probApIcc_le_one X a b P_F; have hq := gaussianCDF_pos_and_lt_one t
      exact abs_le.mpr ⟨by linarith only [hp0, hq.2], by linarith only [hp1, hq.1]⟩
    linarith only [habs1, h1, h2,
      show K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) = K * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) by ring,
      show Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * (Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ))) =
        Real.sqrt L_min / Real.log (Real.log (4 : ℝ)) * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) by ring]

/-- **Theorem 7.1 (Compressed Collatz `N^ε`-Stopping-Time Gaussian CLT along EVERY `2^u 3^v`-AP)** (`u ≥ 1`, `Odd b`). -/
theorem lagarias_weiss_compressed_eps_clt_ap_two_three_pow (u v b : ℕ) (hu : 1 ≤ u) (hb : Odd b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probApIcc X (2 ^ u * 3 ^ v) b (fun N =>
            ∃ k : ℕ, (k : ℝ) ≤ compMu * (1 - ε) * Real.log (N : ℝ) +
                t * compSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (compIter k N : ℝ) ≤ (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  exact clt_from_syracuse_ap_two_three_pow compIter u v b hu hb (c_off := 0) hε0 hε1 hlog3_pos le_rfl
    (by rw [← syrMu_comp_ident, div_mul_cancel₀ _ (ne_of_gt hlog3_pos)])
    (by rw [← syrSigma_comp_ident, div_mul_cancel₀ _ (ne_of_gt hlog3_pos)])
    (fun {_ _ _ _} hodd {_ _} h1 h2 h3 h4 => by simpa [add_zero] using syr_hit_le_of_comp_hit hodd h1 h2 h3 h4)
    (fun {_ _ _ _} hodd {_ _} hB h1 h2 h3 h4 h5 => comp_hit_of_syr_hit hodd hB h1 h2 h3 h4 (by simpa [zero_add] using h5))

/-- **Theorem 7.1 (Standard Collatz `N^ε`-Stopping-Time Gaussian CLT along EVERY `2^u 3^v`-AP)** (`u ≥ 1`, `Odd b`). -/
theorem lagarias_weiss_standard_eps_clt_ap_two_three_pow (u v b : ℕ) (hu : 1 ≤ u) (hb : Odd b)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X : ℕ}, 4 ≤ X → ∀ t : ℝ,
        |probApIcc X (2 ^ u * 3 ^ v) b (fun N =>
            ∃ k : ℕ, (k : ℝ) ≤ collatzMu * (1 - ε) * Real.log (N : ℝ) +
                t * collatzSigma * Real.sqrt ((1 - ε) * Real.log (N : ℝ)) ∧
              (collatzIter k N : ℝ) ≤ (N : ℝ) ^ ε) -
          gaussianCDF t| ≤ K * Real.log (Real.log (X : ℝ)) / Real.sqrt (Real.log (X : ℝ)) := by
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  exact clt_from_syracuse_ap_two_three_pow collatzIter u v b hu hb (c_off := 1) hε0 hε1 hlog6_pos zero_le_one
    (by rw [← syrMu_collatz_ident, div_mul_cancel₀ _ (ne_of_gt hlog6_pos)])
    (by rw [← syrSigma_collatz_ident, div_mul_cancel₀ _ (ne_of_gt hlog6_pos)])
    (fun {_ _ _ _} hodd {_ _} h1 h2 h3 h4 => syr_hit_le_of_collatz_hit hodd h1 h2 h3 h4)
    (fun {_ _ _ _} hodd {_ _} hB h1 h2 h3 h4 h5 => collatz_hit_of_syr_hit hodd hB h1 h2 h3 h4 h5)

end LagariasWeissCLT
