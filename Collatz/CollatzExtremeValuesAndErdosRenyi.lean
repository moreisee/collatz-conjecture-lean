module

public import Collatz.Basic
public import Collatz.CollatzCLT
public import Collatz.CollatzDonskerTightness
public import Collatz.CollatzLargeAndModerateDeviations
public import Collatz.CollatzMultiBlockTV
public import Collatz.Density
public import Collatz.Log23CF
public import Collatz.TaoQuantNaturalDensity
public import Collatz.TaoSection2
public import Collatz.TaoShiftedMixing
public import Collatz.Terras
public import Collatz.TwoAdic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Extreme-Value Theory (Discrete Gumbel & Le Cam Poisson Exceedances)
# and Erdős–Rényi (1970) Laws for Collatz Orbits (`4.82×` Past Terras)

Self-contained Lean 4 formalization on strictly standard foundations
(`{propext, Classical.choice, Quot.sound}`), with ZERO measure-theory machinery,
ZERO infinite series, ZERO Fourier analysis, and ZERO Perron–Frobenius matrices:

1. **§1 — Syracuse Extreme `2`-Adic Valuation Discrete Gumbel Law & Zero-Series Le Cam Poisson
   Exceedances (`0 < c < 1 / log(4/3)`, `4.82×` Past Terras)**:
   - Elementary uniform Discrete Gumbel approximation `|(1 - 2^{-m})^k - exp(-k · 2^{-m})| ≤ 11 / (20 k)`.
   - Elementary finite-convolution Le Cam Poisson theorem `(1/2) ∑_{t=0}^T |Bin(k, p)(t) - Pois(k p)(t)| ≤ k p^2`.
   - Unconditional Syracuse Discrete Gumbel law (`syracuse_maxVal_gumbel_odd_Icc`,
     `syracuse_maxVal_gumbel_Icc`), exact LLN (`syrMaxVal k n / log_2 k → 1` on `[1, X]` and in
     `HasNatDensityOne`), and Poisson exceedance law (`syracuse_exceedance_poisson_odd_Icc`,
     `syracuse_exceedance_poisson_Icc`) across the full `4.82×`-past-Terras horizon.
2. **§2 — Compressed Collatz Longest Odd Climbing Run `L_k^{odd}` & Longest Even Run `L_k^{even}`
   (`0 < c < 2 / log(4/3)`, `4.82×` Past Terras)**:
   - Exact 1-line recurrence `q_k(m) = q_{k-1}(m) - 2^{-(m+1)} q_{k - m - 1}(m)` and 4-line
     Bernoulli-induction Gumbel sandwich `(1 - 2 r)(1 - β)^{k - m} ≤ q_k(m) ≤ (1 - 2 r)(1 - r)^{k - m}`.
   - Unconditional Discrete Gumbel laws (`compressed_maxOddRun_gumbel_Icc`,
     `compressed_maxEvenRun_gumbel_Icc`), `HasNatDensityOne` LLNs, and climbing-streak multiplier
     corollaries across `0 < c < 2 / log(4/3)`.
3. **§3 — Erdős–Rényi (1970) New Law of Large Numbers & Exact Maximal Upward-Excursion Critical
   Durations (`0 < c_hor < 2 / log(4/3)`, `4.82×` Past Terras)**:
   - Unconditional Erdős–Rényi New LLN (`compressed_erdos_renyi_lln_Icc`,
     `compressed_erdos_renyi_lln_natDensityOne`) for every `c > 0`.
   - Certified rational brackets `2882/100 < cCritCompressed < 2883/100` and
     `1818/100 < cCritSyracuse < 1819/100`, plus the sharp maximal upward-excursion phase
     transition `collatz_max_climbing_window_threshold`.
4. **§4 — Master Capstone Theorem (`collatz_extreme_values_and_erdos_renyi_master`)**.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Elementary Discrete Gumbel, Finite-Convolution Le Cam Poisson, and Multi-Block Pattern Engine
-/

section ElementaryGumbelAndLeCam

/-- Maximum `2`-adic valuation `max_{j < k} v_2(3 S^j n + 1)` along the first `k` Syracuse steps. -/
def syrMaxVal (k n : ℕ) : ℕ :=
  (Finset.range k).sup (fun j => syracuseVal (syracuseIter j n))

/-- Number of exceedances `#{j < k : v_2(3 S^j n + 1) > m}` along the first `k` Syracuse steps. -/
def syrExceedCount (k m n : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => m < syracuseVal (syracuseIter j n))).card

/-- Exact Binomial PMF `Bin(k, p)(t) = C(k, t) * p^t * (1 - p)^(k - t)`. -/
noncomputable def binomPMF (k : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ((Nat.choose k t : ℕ) : ℝ) * p ^ t * (1 - p) ^ (k - t)

/-- Exact Poisson PMF `Pois(λ)(t) = exp(-λ) * λ^t / t!`. -/
noncomputable def poisPMF (lam : ℝ) (t : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ t / (t.factorial : ℝ)

theorem syrMaxVal_le_iff (k m n : ℕ) :
    syrMaxVal k n ≤ m ↔ ∀ j < k, syracuseVal (syracuseIter j n) ≤ m := by
  unfold syrMaxVal
  simp only [Finset.sup_le_iff, Finset.mem_range]

theorem syrExceedCount_eq_zero_iff (k m n : ℕ) :
    syrExceedCount k m n = 0 ↔ syrMaxVal k n ≤ m := by
  unfold syrExceedCount
  rw [syrMaxVal_le_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_range, not_lt]

theorem binomPMF_nonneg {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℕ) :
    0 ≤ binomPMF k p t := by
  unfold binomPMF
  have h1p : 0 ≤ 1 - p := by linarith
  positivity

theorem poisPMF_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (t : ℕ) :
    0 ≤ poisPMF lam t := by
  unfold poisPMF
  positivity

theorem binomPMF_zero_of_gt {k t : ℕ} (h : k < t) (p : ℝ) :
    binomPMF k p t = 0 := by
  unfold binomPMF
  rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]

/-- Elementary `x^2 * exp(-x) ≤ 4 * exp(-2)` for all `x ≥ 0`. -/
private lemma sq_mul_exp_neg_le_four_exp_neg_two {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-x) ≤ 4 * Real.exp (-2) := by
  have h1 : x / 2 ≤ Real.exp (x / 2 - 1) := by
    have := Real.add_one_le_exp (x / 2 - 1)
    linarith
  have hsq : (x / 2) ^ 2 ≤ (Real.exp (x / 2 - 1)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  have hexp2 : (Real.exp (x / 2 - 1)) ^ 2 = Real.exp (x - 2) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp2] at hsq
  have hmul := mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos (-x)))
  have hlhs : (x / 2) ^ 2 * Real.exp (-x) = x ^ 2 * Real.exp (-x) / 4 := by ring
  have hrhs : Real.exp (x - 2) * Real.exp (-x) = Real.exp (-2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hlhs, hrhs] at hmul
  linarith

/-- Elementary `Real.log (1 - p) ≥ -p - p^2` on `[0, 1/2]` via MVT. -/
private lemma neg_sub_sq_le_log_one_sub {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    -p - p ^ 2 ≤ Real.log (1 - p) := by
  let f : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
  have hf0 : f 0 = 0 := by simp [f]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt f (-(1 / (1 - t)) + 1 + 2 * t) t := by
    intro t ht
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t :=
      hsub.log h1mt
    have hlog' : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-(1 / (1 - t))) t := by
      convert hlog using 1; ring
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    exact (hlog'.add (hasDerivAt_id t)).add hsq
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have h1mt_pos : 0 < 1 - t := by linarith [hmem.2]
      have hrew : -(1 / (1 - t)) + 1 + 2 * t = (t * (1 - 2 * t)) / (1 - t) := by
        field_simp [ne_of_gt h1mt_pos]; ring
      rw [hrew]
      have hnum : 0 ≤ t * (1 - 2 * t) := mul_nonneg hmem.1 (by linarith [hmem.2])
      exact div_nonneg hnum (le_of_lt h1mt_pos)
  have hfp : f 0 ≤ f p := hmono ⟨le_refl 0, by norm_num⟩ ⟨hp0, hp1⟩ hp0
  dsimp only [f] at hfp hf0
  linarith

/-- **Uniform Discrete Gumbel Approximation (`discrete_gumbel_approx`)**:
for EVERY `k ≥ 2` and EVERY `m ≥ 1`:
`|(1 - 2^{-m})^k - exp(-k * 2^{-m})| ≤ 11 / (20 * k)`. -/
theorem discrete_gumbel_approx {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    |(1 - (1 / 2 : ℝ) ^ m) ^ k - Real.exp (-((k : ℝ) * (1 / 2 : ℝ) ^ m))| ≤
      11 / (20 * (k : ℝ)) := by
  set p : ℝ := (1 / 2 : ℝ) ^ m
  have hp_pos : 0 < p := by positivity
  have hp_le : p ≤ 1 / 2 := by
    dsimp only [p]
    calc (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 2 := pow_one _
  have h1mp_pos : 0 < 1 - p := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hle_exp : (1 - p) ^ k ≤ Real.exp (-((k : ℝ) * p)) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ k ≤ (Real.exp (-p)) ^ k := pow_le_pow_left₀ (le_of_lt h1mp_pos) h1 k
      _ = Real.exp (-((k : ℝ) * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hge_exp : Real.exp (-((k : ℝ) * p)) * Real.exp (-((k : ℝ) * p ^ 2)) ≤ (1 - p) ^ k := by
    have hlog := neg_sub_sq_le_log_one_sub (le_of_lt hp_pos) hp_le
    have hmul : (k : ℝ) * (-p - p ^ 2) ≤ (k : ℝ) * Real.log (1 - p) :=
      mul_le_mul_of_nonneg_left hlog (le_of_lt hk_pos)
    have hexp := Real.exp_le_exp.mpr hmul
    conv_rhs at hexp => rw [Real.exp_nat_mul, Real.exp_log h1mp_pos]
    have hprod : Real.exp (-((k : ℝ) * p)) * Real.exp (-((k : ℝ) * p ^ 2)) =
        Real.exp ((k : ℝ) * (-p - p ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have h1m_exp : 1 - Real.exp (-((k : ℝ) * p ^ 2)) ≤ (k : ℝ) * p ^ 2 := by
    have := Real.add_one_le_exp (-((k : ℝ) * p ^ 2))
    linarith
  have hdiff_le : Real.exp (-((k : ℝ) * p)) - (1 - p) ^ k ≤ 4 * Real.exp (-2) / (k : ℝ) := by
    have h1 : Real.exp (-((k : ℝ) * p)) - (1 - p) ^ k ≤
        Real.exp (-((k : ℝ) * p)) * (1 - Real.exp (-((k : ℝ) * p ^ 2))) := by
      linarith
    have h2 : Real.exp (-((k : ℝ) * p)) * (1 - Real.exp (-((k : ℝ) * p ^ 2))) ≤
        Real.exp (-((k : ℝ) * p)) * ((k : ℝ) * p ^ 2) :=
      mul_le_mul_of_nonneg_left h1m_exp (le_of_lt (Real.exp_pos _))
    have hrew : Real.exp (-((k : ℝ) * p)) * ((k : ℝ) * p ^ 2) =
        (((k : ℝ) * p) ^ 2 * Real.exp (-((k : ℝ) * p))) / (k : ℝ) := by
      field_simp [ne_of_gt hk_pos]
    have hsup := sq_mul_exp_neg_le_four_exp_neg_two (show 0 ≤ (k : ℝ) * p by positivity)
    exact le_trans h1 (le_trans h2 (by rw [hrew]; exact div_le_div_of_nonneg_right hsup (le_of_lt hk_pos)))
  have h4exp_lt : 4 * Real.exp (-2) ≤ 11 / 20 := by
    have he : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (271 / 100 : ℝ) ^ 2 < Real.exp 2 := by
      have hsq : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [sq, ← Real.exp_add]; norm_num
      rw [← hsq]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have he2_gt : (80 / 11 : ℝ) < Real.exp 2 := by nlinarith
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg]
    rw [show 4 * (Real.exp 2)⁻¹ = 4 / Real.exp 2 by ring, div_le_iff₀ (Real.exp_pos 2)]
    linarith
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  calc Real.exp (-((k : ℝ) * p)) - (1 - p) ^ k
      ≤ 4 * Real.exp (-2) / (k : ℝ) := hdiff_le
    _ ≤ (11 / 20 : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right h4exp_lt (le_of_lt hk_pos)
    _ = 11 / (20 * (k : ℝ)) := by ring

/-- Finite causal convolution `(f *c g) t = ∑_{i=0}^t f i * g (t - i)`. -/
private def causalConv (f g : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (t + 1), f i * g (t - i)

private lemma binomPMF_one_eq (p : ℝ) (t : ℕ) :
    binomPMF 1 p t = if t = 0 then 1 - p else if t = 1 then p else 0 := by
  cases t with
  | zero => simp [binomPMF]
  | succ t =>
    cases t with
    | zero => simp [binomPMF]
    | succ t =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        show t + 1 + 1 ≠ 1 by omega]
      exact binomPMF_zero_of_gt (by omega) p

private lemma binomPMF_succ_eq_conv (k : ℕ) (p : ℝ) (t : ℕ) :
    binomPMF (k + 1) p t = causalConv (binomPMF 1 p) (binomPMF k p) t := by
  unfold causalConv
  cases t with
  | zero =>
    simp [binomPMF, pow_succ]
    ring
  | succ t =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have htail : ∑ x ∈ Finset.range t, binomPMF 1 p (x + 1 + 1) * binomPMF k p (t + 1 - (x + 1 + 1)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [binomPMF_zero_of_gt (by omega), zero_mul]
    rw [htail, zero_add, Nat.sub_zero, show t + 1 - 1 = t by omega]
    have h1ne0 : (1 : ℕ) ≠ 0 := by omega
    simp only [binomPMF_one_eq, h1ne0, ↓reduceIte]
    unfold binomPMF
    by_cases htk : t + 1 ≤ k
    · have hsub1 : k + 1 - (t + 1) = k - t := by omega
      have hsub2 : k - t = (k - (t + 1)) + 1 := by omega
      have hch : Nat.choose (k + 1) (t + 1) = Nat.choose k t + Nat.choose k (t + 1) :=
        Nat.choose_succ_succ k t
      rw [hch, Nat.cast_add, hsub1, hsub2, pow_succ (1 - p), pow_succ p]
      ring
    · by_cases hteq : t = k
      · subst hteq
        rw [Nat.choose_self, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : t < t + 1)]
        simp [pow_succ]; ring
      · have hgt1 : k + 1 < t + 1 := by omega
        have hgt2 : k < t := by omega
        have hgt3 : k < t + 1 := by omega
        rw [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt2,
          Nat.choose_eq_zero_of_lt hgt3]
        simp

private lemma poisPMF_add_eq_conv (a b : ℝ) (t : ℕ) :
    poisPMF (a + b) t = causalConv (poisPMF a) (poisPMF b) t := by
  unfold poisPMF causalConv
  have hbinom := add_pow a b t
  rw [neg_add, Real.exp_add]
  have hterm : ∀ i ∈ Finset.range (t + 1),
      Real.exp (-a) * a ^ i / (i.factorial : ℝ) *
        (Real.exp (-b) * b ^ (t - i) / ((t - i).factorial : ℝ)) =
      (Real.exp (-a) * Real.exp (-b) / (t.factorial : ℝ)) *
        (a ^ i * b ^ (t - i) * ((Nat.choose t i : ℕ) : ℝ)) := by
    intro i hi
    have hit : i ≤ t := by have := Finset.mem_range.mp hi; omega
    have hfac : ((Nat.choose t i : ℕ) : ℝ) * (i.factorial : ℝ) * ((t - i).factorial : ℝ) =
        (t.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hit
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hti_ne : ((t - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (t - i))
    have ht_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
    field_simp [hi_ne, hti_ne, ht_ne]
    rw [← hfac]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← hbinom]
  ring

private lemma sum_binomPMF_le_one {k T : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ t ∈ Finset.range (T + 1), binomPMF k p t ≤ 1 := by
  have hfull : ∑ t ∈ Finset.range (k + 1), binomPMF k p t = 1 := by
    have h := add_pow p (1 - p) k
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold binomPMF; ring
  have hsub : ∑ t ∈ Finset.range (T + 1), binomPMF k p t ≤
      ∑ t ∈ Finset.range (max T k + 1), binomPMF k p t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      fun t _ _ => binomPMF_nonneg hp0 hp1 t
  have heq : ∑ t ∈ Finset.range (max T k + 1), binomPMF k p t =
      ∑ t ∈ Finset.range (k + 1), binomPMF k p t := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun t _ hnot => ?_
    rw [Finset.mem_range] at hnot
    exact binomPMF_zero_of_gt (by omega) p
  linarith

private lemma sum_poisPMF_le_one {T : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ t ∈ Finset.range (T + 1), poisPMF lam t ≤ 1 := by
  have hsum_eq : ∑ t ∈ Finset.range (T + 1), poisPMF lam t =
      Real.exp (-lam) * ∑ t ∈ Finset.range (T + 1), lam ^ t / (t.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold poisPMF; ring
  rw [hsum_eq]
  have hle := Real.sum_le_exp_of_nonneg hlam (T + 1)
  calc Real.exp (-lam) * ∑ t ∈ Finset.range (T + 1), lam ^ t / (t.factorial : ℝ)
      ≤ Real.exp (-lam) * Real.exp lam :=
        mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private lemma causalConv_l1_le {T : ℕ} {f g : ℕ → ℝ}
    (hg_nn : ∀ t, 0 ≤ g t) (hg_sum : ∑ t ∈ Finset.range (T + 1), g t ≤ 1) :
    ∑ t ∈ Finset.range (T + 1), |causalConv f g t| ≤ ∑ i ∈ Finset.range (T + 1), |f i| := by
  have h1 : ∑ t ∈ Finset.range (T + 1), |causalConv f g t| ≤
      ∑ t ∈ Finset.range (T + 1), ∑ i ∈ Finset.range (t + 1), |f i| * g (t - i) := by
    refine Finset.sum_le_sum fun t _ => ?_
    unfold causalConv
    calc |∑ i ∈ Finset.range (t + 1), f i * g (t - i)|
        ≤ ∑ i ∈ Finset.range (t + 1), |f i * g (t - i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ Finset.range (t + 1), |f i| * g (t - i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hg_nn _)]
  have h2 : (∑ t ∈ Finset.range (T + 1), ∑ i ∈ Finset.range (t + 1), |f i| * g (t - i)) =
      ∑ i ∈ Finset.range (T + 1), |f i| * ∑ j ∈ Finset.range (T + 1 - i), g j := by
    have hlhs : (∑ t ∈ Finset.range (T + 1), ∑ i ∈ Finset.range (t + 1), |f i| * g (t - i)) =
        ∑ t ∈ Finset.range (T + 1), ∑ i ∈ Finset.range (T + 1),
          if i ≤ t then |f i| * g (t - i) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have htT : t ≤ T := by have := Finset.mem_range.mp ht; omega
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiT : i ≤ T := by have := Finset.mem_range.mp hi; omega
    rw [Finset.mul_sum]
    have hbij : ∑ t ∈ Finset.range (T + 1), (if i ≤ t then |f i| * g (t - i) else 0) =
        ∑ j ∈ Finset.range (T + 1 - i), |f i| * g j := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun t _ => t - i) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢; omega
      · intro t₁ ht₁ t₂ ht₂ heq
        simp only [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂; omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨i + j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
      · intro t _; rfl
    exact hbij
  calc ∑ t ∈ Finset.range (T + 1), |causalConv f g t|
      ≤ ∑ i ∈ Finset.range (T + 1), |f i| * ∑ j ∈ Finset.range (T + 1 - i), g j := by linarith
    _ ≤ ∑ i ∈ Finset.range (T + 1), |f i| * 1 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact le_trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => hg_nn _)
          hg_sum
    _ = ∑ i ∈ Finset.range (T + 1), |f i| := by simp

private lemma bern_sub_pois_l1_le {T : ℕ} (hT : 1 ≤ T) {p : ℝ} (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    ∑ t ∈ Finset.range (T + 1), |binomPMF 1 p t - poisPMF p t| ≤ 2 * p ^ 2 := by
  have hT_eq : T + 1 = (T - 1) + 2 := by omega
  rw [hT_eq, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : |binomPMF 1 p 0 - poisPMF p 0| = Real.exp (-p) - (1 - p) := by
    simp only [binomPMF_one_eq, ↓reduceIte, poisPMF, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.add_one_le_exp (-p)])]
  have h1 : |binomPMF 1 p 1 - poisPMF p 1| = p * (1 - Real.exp (-p)) := by
    simp only [binomPMF_one_eq, one_ne_zero, ↓reduceIte, poisPMF, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one]
    have hrew : p - Real.exp (-p) * p = p * (1 - Real.exp (-p)) := by ring
    rw [hrew, abs_of_nonneg (mul_nonneg hp0 (by
      have : Real.exp (-p) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith))]
  have hrest : ∑ x ∈ Finset.range (T - 1), |binomPMF 1 p (x + 1 + 1) - poisPMF p (x + 1 + 1)| =
      ∑ x ∈ Finset.range (T - 1), poisPMF p (x + 1 + 1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [binomPMF_zero_of_gt (by omega), zero_sub, abs_neg, abs_of_nonneg (poisPMF_nonneg hp0 _)]
  have hsum_all := sum_poisPMF_le_one (T := T) hp0
  rw [hT_eq, Finset.sum_range_succ', Finset.sum_range_succ'] at hsum_all
  have hp0_eq : poisPMF p 0 = Real.exp (-p) := by simp [poisPMF]
  have hp1_eq : poisPMF p 1 = Real.exp (-p) * p := by simp [poisPMF]
  have h1m_exp : 1 - Real.exp (-p) ≤ p := by linarith [Real.add_one_le_exp (-p)]
  have h2p : 2 * p * (1 - Real.exp (-p)) ≤ 2 * p ^ 2 := by nlinarith
  rw [h0, h1, hrest]
  rw [hp0_eq, hp1_eq] at hsum_all
  linarith

/-- **Zero-Series Finite-Convolution Le Cam Poisson Approximation Theorem
(`le_cam_poisson_finite_tv`)**:
for EVERY `k ≥ 1`, `0 ≤ p ≤ 1`, and EVERY cutoff `T ≥ 1`:
`(1 / 2) * ∑_{t=0}^T |Bin(k, p)(t) - Pois(k * p)(t)| ≤ k * p^2`. -/
theorem le_cam_poisson_finite_tv {k T : ℕ} (hk : 1 ≤ k) (hT : 1 ≤ T)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 / 2 : ℝ) * ∑ t ∈ Finset.range (T + 1), |binomPMF k p t - poisPMF ((k : ℝ) * p) t| ≤
      (k : ℝ) * p ^ 2 := by
  have hl1 : ∀ n : ℕ, 1 ≤ n →
      ∑ t ∈ Finset.range (T + 1), |binomPMF n p t - poisPMF ((n : ℝ) * p) t| ≤ 2 * (n : ℝ) * p ^ 2 := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero =>
        simpa only [zero_add, Nat.cast_one, mul_one, one_mul] using bern_sub_pois_l1_le hT hp0 hp1
      | succ n =>
        have hn1 : 1 ≤ n + 1 := by omega
        have hih := ih hn1
        have hsplit : ∀ t : ℕ,
            binomPMF (n + 1 + 1) p t - poisPMF (((n + 1 + 1 : ℕ) : ℝ) * p) t =
              causalConv (fun i => binomPMF 1 p i - poisPMF p i) (binomPMF (n + 1) p) t +
              causalConv (fun i => binomPMF (n + 1) p i - poisPMF (((n + 1 : ℕ) : ℝ) * p) i)
                (poisPMF p) t := by
          intro t
          rw [binomPMF_succ_eq_conv,
            show (((n + 1 + 1 : ℕ) : ℝ) * p) = p + ((n + 1 : ℕ) : ℝ) * p by push_cast; ring,
            poisPMF_add_eq_conv]
          unfold causalConv
          have hcomm : ∑ i ∈ Finset.range (t + 1),
              (binomPMF (n + 1) p i - poisPMF (((n + 1 : ℕ) : ℝ) * p) i) * poisPMF p (t - i) =
              ∑ i ∈ Finset.range (t + 1),
              poisPMF p i * (binomPMF (n + 1) p (t - i) - poisPMF (((n + 1 : ℕ) : ℝ) * p) (t - i)) := by
            refine Finset.sum_bij (fun i _ => t - i) ?_ ?_ ?_ ?_
            · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
            · intro i₁ hi₁ i₂ hi₂ heq; rw [Finset.mem_range] at hi₁ hi₂; omega
            · intro j hj; rw [Finset.mem_range] at hj
              exact ⟨t - j, Finset.mem_range.mpr (by omega), by omega⟩
            · intro i hi; rw [Finset.mem_range] at hi
              rw [show t - (t - i) = i by omega]; ring
          rw [hcomm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_; ring
        have htri : ∑ t ∈ Finset.range (T + 1),
            |binomPMF (n + 1 + 1) p t - poisPMF (((n + 1 + 1 : ℕ) : ℝ) * p) t| ≤
            (∑ t ∈ Finset.range (T + 1),
              |causalConv (fun i => binomPMF 1 p i - poisPMF p i) (binomPMF (n + 1) p) t|) +
            (∑ t ∈ Finset.range (T + 1),
              |causalConv (fun i => binomPMF (n + 1) p i - poisPMF (((n + 1 : ℕ) : ℝ) * p) i)
                (poisPMF p) t|) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun t _ => ?_
          rw [hsplit t]
          exact abs_add_le _ _
        have hc1 := causalConv_l1_le (T := T)
          (f := fun i => binomPMF 1 p i - poisPMF p i) (g := binomPMF (n + 1) p)
          (binomPMF_nonneg hp0 hp1) (sum_binomPMF_le_one hp0 hp1)
        have hc2 := causalConv_l1_le (T := T)
          (f := fun i => binomPMF (n + 1) p i - poisPMF (((n + 1 : ℕ) : ℝ) * p) i) (g := poisPMF p)
          (poisPMF_nonneg hp0) (sum_poisPMF_le_one hp0)
        have hstep1 := bern_sub_pois_l1_le hT hp0 hp1
        have hcast : 2 * (((n + 1 + 1 : ℕ) : ℝ)) * p ^ 2 =
            2 * p ^ 2 + 2 * ((n + 1 : ℕ) : ℝ) * p ^ 2 := by push_cast; ring
        linarith
  have := hl1 k hk
  linarith

end ElementaryGumbelAndLeCam

/-!
## §0. Shared `4.82×`-Past-Terras Multi-Block `r`-Point Pattern & Bonferroni Poisson Engine
-/

section MultiBlockPatternEngine

/-- Exact single-cylinder pushforward on `dyadicOddMod3`: for any `w ≥ 1`, positive tuple
`as : List ℕ` (`as.length = w`, `S := as.sum`), `X, m₀ : ℕ`, `Z₀ : ZMod (3^m₀)` with
`8 * 3^(m₀ + w) * 2^S ≤ X`, and ANY output predicate `E_out : ℕ → Prop`, there exists
`Z_out : ZMod (3^(w + m₀))` such that pushing forward `{syracuseVals w N = as ∧ E_out (S^w N)}`
matches `(1/2)^S * probDyadicOddMod3 ⌊targetScale w S X⌋₊ (w + m₀) Z_out E_out` within
`80 * 3^(m₀ + w) / X`! -/
private lemma syr_single_tuple_pushforward
    {w m₀ X : ℕ} (hw : 1 ≤ w) {as : List ℕ} (hlen : as.length = w)
    (hpos : ∀ a ∈ as, 1 ≤ a)
    (hX : 8 * 3 ^ (m₀ + w) * 2 ^ as.sum ≤ X)
    (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) :
    ∃ Z_out : ZMod (3 ^ (w + m₀)),
      |probDyadicOddMod3 X m₀ Z₀ (fun N => syracuseVals w N = as ∧ E_out (syracuseIter w N)) -
        (1 / 2 : ℝ) ^ as.sum *
          probDyadicOddMod3 ⌊targetScale w as.sum X⌋₊ (w + m₀) Z_out E_out| ≤
        80 * ((3 ^ (m₀ + w) : ℕ) : ℝ) / (X : ℝ) := by
  set S : ℕ := as.sum
  set N_mod : ℕ := w + m₀
  set YS : ℝ := targetScale w S X
  set Y_nat : ℕ := ⌊YS⌋₊
  have hS_ge_w : w ≤ S := by
    have haux : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a r ih =>
        intro hp; simp only [List.length_cons, List.sum_cons]
        have := hp a (by simp); have := ih (fun b hb => hp b (by simp [hb])); omega
    rw [← hlen]; exact haux as hpos
  have hS1 : 1 ≤ S := by omega
  have has_ne : as ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have haff_odd : syrAffineConst as % 2 = 1 := syrAffineConst_odd has_ne hpos
  have haff_lt : syrAffineConst as < 3 ^ w * 2 ^ S := by
    have h := syrAffineConst_lt as; rwa [hlen] at h
  have h3w_pos : 0 < 3 ^ w := Nat.pos_of_ne_zero (by positivity)
  have h3m_pos : 0 < 3 ^ m₀ := Nat.pos_of_ne_zero (by positivity)
  have h2S_pos_nat : 0 < 2 ^ S := Nat.two_pow_pos S
  have h3N_eq : 3 ^ (m₀ + w) = 3 ^ w * 3 ^ m₀ := by rw [add_comm, pow_add]
  have hX_ge_8m : 8 * 3 ^ m₀ ≤ X := by
    have h1 : 1 ≤ 3 ^ w := h3w_pos
    have h2 : 1 ≤ 2 ^ S := h2S_pos_nat
    have : 8 * 3 ^ m₀ * 1 * 1 ≤ 8 * (3 ^ m₀ * 3 ^ w) * 2 ^ S := by nlinarith
    rw [← pow_add] at this; linarith
  have hX_pos_nat : 1 ≤ X := by nlinarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX_pos_nat
  have h2S_pos : (0 : ℝ) < ((2 ^ S : ℕ) : ℝ) := by positivity
  have h3w_posR : (0 : ℝ) < ((3 ^ w : ℕ) : ℝ) := by positivity
  have h3m_posR : (0 : ℝ) < ((3 ^ m₀ : ℕ) : ℝ) := by positivity
  have hYS_eq : YS = ((3 ^ w : ℕ) : ℝ) * (X : ℝ) / ((2 ^ S : ℕ) : ℝ) := by
    dsimp only [YS]; unfold targetScale; ring
  have hYS_ge : (8 * ((3 ^ (w + m₀) : ℕ) : ℝ)) * ((3 ^ w : ℕ) : ℝ) ≤ YS := by
    rw [hYS_eq, le_div_iff₀ h2S_pos]
    have hX_R : (8 : ℝ) * ((3 ^ (m₀ + w) : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast hX
    have hcomm : ((3 ^ (w + m₀) : ℕ) : ℝ) = ((3 ^ (m₀ + w) : ℕ) : ℝ) := by rw [add_comm]
    rw [hcomm]
    nlinarith [h3w_posR]
  have hY_ge_8N : 8 * 3 ^ N_mod ≤ Y_nat := by
    refine Nat.le_floor ?_
    have h1 : (1 : ℝ) ≤ ((3 ^ w : ℕ) : ℝ) := by exact_mod_cast h3w_pos
    have h2 : ((8 * 3 ^ N_mod : ℕ) : ℝ) = 8 * ((3 ^ (w + m₀) : ℕ) : ℝ) := by push_cast; rfl
    rw [h2]; nlinarith
  have hY_ge_3w : 4 * 3 ^ w ≤ Y_nat := by
    have h1 : 3 ^ w ≤ 3 ^ N_mod := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  -- Define target residue `Z_out : ZMod (3 ^ N_mod)`!
  set Z_out : ZMod (3 ^ N_mod) :=
    inv2ModThreePow N_mod ^ S *
      ((3 : ZMod (3 ^ N_mod)) ^ w * (Z₀.val : ZMod (3 ^ N_mod)) +
        (syrAffineConst as : ZMod (3 ^ N_mod)))
  refine ⟨Z_out, ?_⟩
  have h2_mul_Zout : (2 : ZMod (3 ^ N_mod)) ^ S * Z_out =
      (3 : ZMod (3 ^ N_mod)) ^ w * (Z₀.val : ZMod (3 ^ N_mod)) +
        (syrAffineConst as : ZMod (3 ^ N_mod)) := by
    dsimp only [Z_out]
    have hcancel : (2 : ZMod (3 ^ N_mod)) ^ S * inv2ModThreePow N_mod ^ S = 1 := by
      rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
    calc (2 : ZMod (3 ^ N_mod)) ^ S *
          (inv2ModThreePow N_mod ^ S *
            ((3 : ZMod (3 ^ N_mod)) ^ w * (Z₀.val : ZMod (3 ^ N_mod)) +
              (syrAffineConst as : ZMod (3 ^ N_mod))))
        = ((2 : ZMod (3 ^ N_mod)) ^ S * inv2ModThreePow N_mod ^ S) *
            ((3 : ZMod (3 ^ N_mod)) ^ w * (Z₀.val : ZMod (3 ^ N_mod)) +
              (syrAffineConst as : ZMod (3 ^ N_mod))) := by ring
      _ = _ := by rw [hcancel, one_mul]
  -- Define source and target sets
  let A_set : Finset ℕ := (dyadicOddMod3 X m₀ Z₀).filter
    (fun N => syracuseVals w N = as ∧ E_out (syracuseIter w N))
  let B_set : Finset ℕ := (dyadicOddMod3 Y_nat N_mod Z_out).filter E_out
  let B_hi_ext : Finset ℕ := (Finset.Ioc Y_nat (Y_nat + 3 ^ w)).filter (fun M => Odd M ∧ (M : ZMod (3 ^ N_mod)) = Z_out)
  let B_lo_ext : Finset ℕ := (Finset.Ioc (Y_nat / 2) (Y_nat / 2 + 3 ^ w)).filter (fun M => Odd M ∧ (M : ZMod (3 ^ N_mod)) = Z_out)
  -- Step 1: Upper bound `A_set.card ≤ B_set.card + 3^w` via `N ↦ syracuseIter w N`!
  have hcard_le : A_set.card ≤ B_set.card + 3 ^ w := by
    have hinj : A_set.card ≤ (B_set ∪ B_hi_ext).card := by
      refine Finset.card_le_card_of_injOn (syracuseIter w) ?_ ?_
      · intro N hN
        simp only [Finset.mem_coe, A_set, Finset.mem_filter] at hN
        rcases hN with ⟨hN_d, hvals, hEM⟩
        rcases Finset.mem_filter.mp hN_d with ⟨hN_Ioc, hN_odd, hN_Z0⟩
        rcases Finset.mem_Ioc.mp hN_Ioc with ⟨hN_lo, hN_hi⟩
        set M := syracuseIter w N
        have hModd : Odd M := syracuseIter_odd hN_odd w
        have haff := syracuseIter_affine_eq w N
        rw [hvals] at haff
        have hM_Zout : (M : ZMod (3 ^ N_mod)) = Z_out := by
          have hN_mod : N % 3 ^ m₀ = Z₀.val := by
            have := congrArg ZMod.val hN_Z0
            rwa [ZMod.val_natCast] at this
          have hN_decomp : 3 ^ w * N = 3 ^ w * Z₀.val + 3 ^ N_mod * (N / 3 ^ m₀) := by
            have hd := Nat.div_add_mod N (3 ^ m₀)
            rw [hN_mod] at hd
            calc 3 ^ w * N = 3 ^ w * (3 ^ m₀ * (N / 3 ^ m₀) + Z₀.val) := by rw [hd]
              _ = 3 ^ w * Z₀.val + (3 ^ w * 3 ^ m₀) * (N / 3 ^ m₀) := by ring
              _ = 3 ^ w * Z₀.val + 3 ^ N_mod * (N / 3 ^ m₀) := by rw [← pow_add]
          have hcast : ((2 ^ S * M : ℕ) : ZMod (3 ^ N_mod)) =
              ((3 ^ w * Z₀.val + syrAffineConst as : ℕ) : ZMod (3 ^ N_mod)) := by
            rw [haff, hN_decomp]
            have h3N0 : ((3 ^ N_mod : ℕ) : ZMod (3 ^ N_mod)) = 0 := ZMod.natCast_self _
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, h3N0, zero_mul, add_zero,
              Nat.cast_add, Nat.cast_mul]
          push_cast at hcast
          have hmul := congrArg (fun z : ZMod (3 ^ N_mod) => inv2ModThreePow N_mod ^ S * z) hcast
          have hcancel : inv2ModThreePow N_mod ^ S * (2 : ZMod (3 ^ N_mod)) ^ S = 1 := by
            rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
          calc (M : ZMod (3 ^ N_mod)) = 1 * (M : ZMod (3 ^ N_mod)) := (one_mul _).symm
            _ = (inv2ModThreePow N_mod ^ S * (2 : ZMod (3 ^ N_mod)) ^ S) * (M : ZMod (3 ^ N_mod)) := by rw [hcancel]
            _ = inv2ModThreePow N_mod ^ S * ((2 : ZMod (3 ^ N_mod)) ^ S * (M : ZMod (3 ^ N_mod))) := by ring
            _ = Z_out := by rw [hmul]
        have haffR : ((2 ^ S : ℕ) : ℝ) * (M : ℝ) = ((3 ^ w : ℕ) : ℝ) * (N : ℝ) + (syrAffineConst as : ℝ) := by
          exact_mod_cast haff
        have hM_lo : Y_nat / 2 < M := by
          have hN_gt : (X : ℝ) / 2 < (N : ℝ) := by
            have : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (show X < 2 * N by omega)
            linarith
          have hYS_half : ((2 ^ S : ℕ) : ℝ) * (YS / 2) = ((3 ^ w : ℕ) : ℝ) * ((X : ℝ) / 2) := by
            rw [hYS_eq]; field_simp [ne_of_gt h2S_pos]
          have hM_gt : YS / 2 < (M : ℝ) := by
            nlinarith [Nat.cast_nonneg (α := ℝ) (syrAffineConst as)]
          have hfl : (Y_nat : ℝ) ≤ YS := Nat.floor_le (by rw [hYS_eq]; positivity)
          have h2 : ((Y_nat / 2 : ℕ) : ℝ) ≤ (Y_nat : ℝ) / 2 := by
            have : 2 * ((Y_nat / 2 : ℕ) : ℝ) ≤ (Y_nat : ℝ) := by exact_mod_cast (show 2 * (Y_nat / 2) ≤ Y_nat by omega)
            linarith
          exact_mod_cast (show ((Y_nat / 2 : ℕ) : ℝ) < (M : ℝ) by linarith)
        have hM_hi : M ≤ Y_nat + 3 ^ w := by
          have hcR : (syrAffineConst as : ℝ) < ((3 ^ w : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast haff_lt
          have hNR : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr hN_hi
          have hmul : ((2 ^ S : ℕ) : ℝ) * (YS + ((3 ^ w : ℕ) : ℝ)) =
              ((3 ^ w : ℕ) : ℝ) * (X : ℝ) + ((3 ^ w : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by
            rw [hYS_eq]; field_simp [ne_of_gt h2S_pos]
          have hM_lt : (M : ℝ) < YS + ((3 ^ w : ℕ) : ℝ) := by nlinarith
          have hYS_lt : YS < (Y_nat : ℝ) + 1 := Nat.lt_floor_add_one YS
          have hlt2 : (M : ℝ) < (Y_nat : ℝ) + ((3 ^ w : ℕ) : ℝ) + 1 := by linarith
          have hlt3 : (M : ℝ) < ((Y_nat + 3 ^ w + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; exact hlt2
          have hnat : M < Y_nat + 3 ^ w + 1 := by exact_mod_cast hlt3
          omega
        simp only [Finset.mem_coe, Finset.mem_union, B_set, B_hi_ext, dyadicOddMod3, Finset.mem_filter,
          Finset.mem_Ioc]
        by_cases hMY : M ≤ Y_nat
        · exact Or.inl ⟨⟨⟨hM_lo, hMY⟩, hModd, hM_Zout⟩, hEM⟩
        · exact Or.inr ⟨⟨by omega, hM_hi⟩, hModd, hM_Zout⟩
      · intro N₁ hN₁ N₂ hN₂ hEq
        simp only [Finset.mem_coe, A_set, Finset.mem_filter] at hN₁ hN₂
        have h1 := syracuseIter_affine_eq w N₁; rw [hN₁.2.1] at h1
        have h2 := syracuseIter_affine_eq w N₂; rw [hN₂.2.1] at h2
        rw [hEq] at h1
        have hmul : 3 ^ w * N₁ = 3 ^ w * N₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left h3w_pos hmul
    have hBhi : B_hi_ext.card ≤ 3 ^ w := by
      calc B_hi_ext.card ≤ (Finset.Ioc Y_nat (Y_nat + 3 ^ w)).card := Finset.card_filter_le _ _
        _ = 3 ^ w := by rw [Nat.card_Ioc]; omega
    exact le_trans hinj (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hBhi _))
  -- Step 2: Lower bound `B_set.card ≤ A_set.card + 3^w` via inverse map `M ↦ (2^S * M - syrAffineConst as) / 3^w`!
  have hcard_ge : B_set.card ≤ A_set.card + 3 ^ w := by
    let B_in : Finset ℕ := B_set.filter (fun M => Y_nat / 2 + 3 ^ w < M)
    have hB_split : B_set.card ≤ B_in.card + B_lo_ext.card := by
      have hsub : B_set ⊆ B_in ∪ B_lo_ext := by
        intro M hM
        simp only [Finset.mem_union, B_in, B_lo_ext, Finset.mem_filter, Finset.mem_Ioc]
        by_cases hgt : Y_nat / 2 + 3 ^ w < M
        · exact Or.inl ⟨hM, hgt⟩
        · simp only [B_set, dyadicOddMod3, Finset.mem_filter, Finset.mem_Ioc] at hM
          exact Or.inr ⟨⟨hM.1.1.1, by omega⟩, hM.1.2.1, hM.1.2.2⟩
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hBlo : B_lo_ext.card ≤ 3 ^ w := by
      calc B_lo_ext.card ≤ (Finset.Ioc (Y_nat / 2) (Y_nat / 2 + 3 ^ w)).card := Finset.card_filter_le _ _
        _ = 3 ^ w := by rw [Nat.card_Ioc]; omega
    have hBin_le : B_in.card ≤ A_set.card := by
      refine Finset.card_le_card_of_injOn (fun M => (2 ^ S * M - syrAffineConst as) / 3 ^ w) ?_ ?_
      · intro M hM
        simp only [Finset.mem_coe, B_in, B_set, dyadicOddMod3, Finset.mem_filter, Finset.mem_Ioc] at hM
        rcases hM with ⟨⟨⟨⟨_, hM_hi⟩, hM_odd, hM_Zout⟩, hEM⟩, hM_lo⟩
        have hM_ge_3w : 3 ^ w ≤ M := by omega
        have haff_le_2SM : syrAffineConst as < 2 ^ S * M := by
          have : 3 ^ w * 2 ^ S ≤ 2 ^ S * M := by rw [mul_comm (3 ^ w)]; exact Nat.mul_le_mul_left _ hM_ge_3w
          omega
        set D := 2 ^ S * M - syrAffineConst as
        have hD_add : D + syrAffineConst as = 2 ^ S * M := Nat.sub_add_cancel (le_of_lt haff_le_2SM)
        have hD_ZMod : (D : ZMod (3 ^ N_mod)) = ((3 ^ w * Z₀.val : ℕ) : ZMod (3 ^ N_mod)) := by
          have hcast := congrArg (fun n : ℕ => (n : ZMod (3 ^ N_mod))) hD_add
          push_cast at hcast
          rw [hM_Zout, h2_mul_Zout] at hcast
          push_cast
          exact add_right_cancel hcast
        have hZ0_lt : Z₀.val < 3 ^ m₀ := Z₀.val_lt
        have h3wZ0_lt : 3 ^ w * Z₀.val < 3 ^ N_mod := by
          rw [show 3 ^ N_mod = 3 ^ w * 3 ^ m₀ by rw [pow_add]]
          exact Nat.mul_lt_mul_of_pos_left hZ0_lt h3w_pos
        have hD_mod : D % 3 ^ N_mod = 3 ^ w * Z₀.val := by
          have := congrArg ZMod.val hD_ZMod
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h3wZ0_lt] at this
        have h3w_dvd_D : 3 ^ w ∣ D := by
          have hd := Nat.div_add_mod D (3 ^ N_mod)
          rw [hD_mod, show 3 ^ N_mod = 3 ^ w * 3 ^ m₀ by rw [pow_add]] at hd
          refine ⟨3 ^ m₀ * (D / (3 ^ w * 3 ^ m₀)) + Z₀.val, ?_⟩
          linarith
        set N := D / 3 ^ w
        have haff_NM : 2 ^ S * M = 3 ^ w * N + syrAffineConst as := by
          have : 3 ^ w * N = D := Nat.mul_div_cancel' h3w_dvd_D
          omega
        have hN_odd : Odd N := by
          have h2SM_ev : (2 ^ S * M) % 2 = 0 := by
            have : 2 ∣ 2 ^ S := dvd_pow_self 2 (by omega)
            rcases this with ⟨q, hq⟩; rw [hq, mul_assoc]; omega
          have h3w_odd : 3 ^ w % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd 3) (n := w))
          rw [Nat.odd_iff]
          have hmul_mod : (3 ^ w * N) % 2 = N % 2 := by
            rw [Nat.mul_mod, h3w_odd, one_mul, Nat.mod_mod]
          omega
        have hN_Z0 : (N : ZMod (3 ^ m₀)) = Z₀ := by
          have hmod_m : N % 3 ^ m₀ = Z₀.val := by
            have h1 : (3 ^ w * N) % (3 ^ w * 3 ^ m₀) = 3 ^ w * Z₀.val := by
              rw [Nat.mul_div_cancel' h3w_dvd_D, ← pow_add]; exact hD_mod
            rw [Nat.mul_mod_mul_left] at h1
            exact Nat.eq_of_mul_eq_mul_left h3w_pos h1
          apply ZMod.val_injective
          rw [ZMod.val_natCast, hmod_m]
        have hN_hi : N ≤ X := by
          have hY_le_YS : (Y_nat : ℝ) ≤ YS := Nat.floor_le (by rw [hYS_eq]; positivity)
          have hM_le_YS : (M : ℝ) ≤ YS := le_trans (Nat.cast_le.mpr hM_hi) hY_le_YS
          have h2SM_le : ((2 ^ S : ℕ) : ℝ) * (M : ℝ) ≤ ((3 ^ w : ℕ) : ℝ) * (X : ℝ) := by
            have : ((2 ^ S : ℕ) : ℝ) * YS = ((3 ^ w : ℕ) : ℝ) * (X : ℝ) := by
              rw [hYS_eq]; field_simp [ne_of_gt h2S_pos]
            nlinarith
          have h3wN_le : ((3 ^ w : ℕ) : ℝ) * (N : ℝ) ≤ ((3 ^ w : ℕ) : ℝ) * (X : ℝ) := by
            have haffR : ((2 ^ S : ℕ) : ℝ) * (M : ℝ) = ((3 ^ w : ℕ) : ℝ) * (N : ℝ) + (syrAffineConst as : ℝ) := by
              exact_mod_cast haff_NM
            linarith [Nat.cast_nonneg (α := ℝ) (syrAffineConst as)]
          exact_mod_cast (le_of_mul_le_mul_left h3wN_le h3w_posR)
        have hN_lo : X / 2 < N := by
          have h2M : Y_nat + 2 * 3 ^ w + 1 ≤ 2 * M := by omega
          have hYS_lt : YS < (Y_nat : ℝ) + 1 := Nat.lt_floor_add_one YS
          have h2MR : YS + 2 * ((3 ^ w : ℕ) : ℝ) < 2 * (M : ℝ) := by
            have hR : (Y_nat : ℝ) + 2 * ((3 ^ w : ℕ) : ℝ) + 1 ≤ 2 * (M : ℝ) := by exact_mod_cast h2M
            linarith
          have h2S_YS : ((2 ^ S : ℕ) : ℝ) * YS = ((3 ^ w : ℕ) : ℝ) * (X : ℝ) := by
            rw [hYS_eq]; field_simp [ne_of_gt h2S_pos]
          have haffR : ((2 ^ S : ℕ) : ℝ) * (M : ℝ) = ((3 ^ w : ℕ) : ℝ) * (N : ℝ) + (syrAffineConst as : ℝ) := by
            exact_mod_cast haff_NM
          have hcR : (syrAffineConst as : ℝ) < ((3 ^ w : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) := by exact_mod_cast haff_lt
          have hgt : ((3 ^ w : ℕ) : ℝ) * (X : ℝ) < ((3 ^ w : ℕ) : ℝ) * (2 * (N : ℝ)) := by nlinarith
          have hX_lt_2N : (X : ℝ) < 2 * (N : ℝ) := lt_of_mul_lt_mul_left hgt (le_of_lt h3w_posR)
          have hnat : X < 2 * N := by exact_mod_cast hX_lt_2N
          omega
        have haff_NM' : 2 ^ as.sum * M = 3 ^ as.length * N + syrAffineConst as := by
          rw [hlen]; exact haff_NM
        have hvals_iter := (syracuseVals_eq_iff_affine hN_odd hM_odd as hpos).mpr haff_NM'
        rw [hlen] at hvals_iter
        simp only [Finset.mem_coe, A_set, dyadicOddMod3, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨⟨hN_lo, hN_hi⟩, hN_odd, hN_Z0⟩, hvals_iter.1, by rwa [hvals_iter.2]⟩
      · intro M₁ hM₁ M₂ hM₂ hEq
        simp only [Finset.mem_coe, B_in, B_set, dyadicOddMod3, Finset.mem_filter] at hM₁ hM₂
        have hdvd : ∀ M, M ∈ B_in → 3 ^ w ∣ (2 ^ S * M - syrAffineConst as) ∧ syrAffineConst as < 2 ^ S * M := by
          intro M hM
          simp only [B_in, B_set, dyadicOddMod3, Finset.mem_filter] at hM
          have hlt : syrAffineConst as < 2 ^ S * M := by
            have : 3 ^ w * 2 ^ S ≤ 2 ^ S * M := by rw [mul_comm (3 ^ w)]; exact Nat.mul_le_mul_left _ (by omega)
            omega
          have hD_add : (2 ^ S * M - syrAffineConst as) + syrAffineConst as = 2 ^ S * M :=
            Nat.sub_add_cancel (le_of_lt hlt)
          have hD_ZMod : ((2 ^ S * M - syrAffineConst as : ℕ) : ZMod (3 ^ N_mod)) =
              ((3 ^ w * Z₀.val : ℕ) : ZMod (3 ^ N_mod)) := by
            have hcast := congrArg (fun n : ℕ => (n : ZMod (3 ^ N_mod))) hD_add
            push_cast at hcast; rw [hM.1.1.2.2, h2_mul_Zout] at hcast; push_cast
            exact add_right_cancel hcast
          have h3wZ0_lt : 3 ^ w * Z₀.val < 3 ^ N_mod := by
            rw [show 3 ^ N_mod = 3 ^ w * 3 ^ m₀ by rw [pow_add]]
            exact Nat.mul_lt_mul_of_pos_left Z₀.val_lt h3w_pos
          have hD_mod : (2 ^ S * M - syrAffineConst as) % 3 ^ N_mod = 3 ^ w * Z₀.val := by
            have := congrArg ZMod.val hD_ZMod
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h3wZ0_lt] at this
          have hd := Nat.div_add_mod (2 ^ S * M - syrAffineConst as) (3 ^ N_mod)
          rw [hD_mod, show 3 ^ N_mod = 3 ^ w * 3 ^ m₀ by rw [pow_add]] at hd
          exact ⟨⟨3 ^ m₀ * ((2 ^ S * M - syrAffineConst as) / (3 ^ w * 3 ^ m₀)) + Z₀.val, by linarith⟩, hlt⟩
        obtain ⟨hd1, hlt1⟩ := hdvd M₁ (by simp only [B_in, B_set, dyadicOddMod3, Finset.mem_filter]; exact hM₁)
        obtain ⟨hd2, hlt2⟩ := hdvd M₂ (by simp only [B_in, B_set, dyadicOddMod3, Finset.mem_filter]; exact hM₂)
        dsimp only at hEq
        have hmul_eq : 2 ^ S * M₁ - syrAffineConst as = 2 ^ S * M₂ - syrAffineConst as := by
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hEq]
        have h2M : 2 ^ S * M₁ = 2 ^ S * M₂ := by omega
        exact Nat.eq_of_mul_eq_mul_left h2S_pos_nat h2M
    exact le_trans hB_split (Nat.add_le_add hBin_le hBlo)
  -- Step 3: Divide by `card_dyadicOddMod3_approx` to convert cardinality sandwich into probabilities!
  have hcard_diff : |(A_set.card : ℝ) - (B_set.card : ℝ)| ≤ ((3 ^ w : ℕ) : ℝ) := by
    have h1 : (A_set.card : ℝ) ≤ (B_set.card : ℝ) + ((3 ^ w : ℕ) : ℝ) := by exact_mod_cast hcard_le
    have h2 : (B_set.card : ℝ) ≤ (A_set.card : ℝ) + ((3 ^ w : ℕ) : ℝ) := by exact_mod_cast hcard_ge
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set C_X : ℝ := ((dyadicOddMod3 X m₀ Z₀).card : ℝ)
  set C_Y : ℝ := ((dyadicOddMod3 Y_nat N_mod Z_out).card : ℝ)
  have hCX_approx := card_dyadicOddMod3_approx X m₀ Z₀
  have hCY_approx := card_dyadicOddMod3_approx Y_nat N_mod Z_out
  have hCX_ge : (X : ℝ) / (8 * ((3 ^ m₀ : ℕ) : ℝ)) ≤ C_X := by
    have h1 := (abs_le.mp hCX_approx).1
    have h2 : (1 : ℝ) ≤ (X : ℝ) / (8 * ((3 ^ m₀ : ℕ) : ℝ)) := by
      rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hX_ge_8m
    have h3 : (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ)) = 2 * ((X : ℝ) / (8 * ((3 ^ m₀ : ℕ) : ℝ))) := by ring
    linarith
  have hCX_pos : 0 < C_X := lt_of_lt_of_le (by positivity) hCX_ge
  have hCY_pos : 0 < C_Y := by
    dsimp only [C_Y]; exact_mod_cast card_dyadicOddMod3_pos hY_ge_8N Z_out
  -- `|C_Y - (1/2)^S * C_X| ≤ 3`!
  have hCY_vs_CX : |C_Y - (1 / 2 : ℝ) ^ S * C_X| ≤ 3 := by
    have hYS_div : YS / (4 * ((3 ^ N_mod : ℕ) : ℝ)) =
        (1 / 2 : ℝ) ^ S * ((X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))) := by
      rw [hYS_eq, show ((3 ^ N_mod : ℕ) : ℝ) = ((3 ^ w : ℕ) : ℝ) * ((3 ^ m₀ : ℕ) : ℝ) by
        rw [pow_add, Nat.cast_mul], one_div_pow, show ((2 ^ S : ℕ) : ℝ) = (2 : ℝ) ^ S by norm_cast]
      field_simp [ne_of_gt h3w_posR, ne_of_gt h3m_posR]
    have hY_vs_YS : |(Y_nat : ℝ) / (4 * ((3 ^ N_mod : ℕ) : ℝ)) - YS / (4 * ((3 ^ N_mod : ℕ) : ℝ))| ≤ 1 := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * ((3 ^ N_mod : ℕ) : ℝ))]
      have hfl1 : (Y_nat : ℝ) ≤ YS := Nat.floor_le (by rw [hYS_eq]; positivity)
      have hfl2 : YS < (Y_nat : ℝ) + 1 := Nat.lt_floor_add_one YS
      have h1 : |(Y_nat : ℝ) - YS| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hden : (1 : ℝ) ≤ 4 * ((3 ^ N_mod : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((3 ^ N_mod : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_pow N_mod 3 (by decide))
        linarith
      exact (div_le_one (by positivity)).mpr (le_trans h1 hden)
    have hhalf_le : (1 / 2 : ℝ) ^ S ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hCX_sc : |(1 / 2 : ℝ) ^ S * C_X - (1 / 2 : ℝ) ^ S * ((X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ)))| ≤ 1 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / 2 : ℝ) ^ S * |C_X - (X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))|
          ≤ 1 * 1 := mul_le_mul hhalf_le hCX_approx (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hCY_approx' : |C_Y - (Y_nat : ℝ) / (4 * ((3 ^ N_mod : ℕ) : ℝ))| ≤ 1 := hCY_approx
    have htri1 := abs_sub_le C_Y ((Y_nat : ℝ) / (4 * ((3 ^ N_mod : ℕ) : ℝ)))
      ((1 / 2 : ℝ) ^ S * ((X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))))
    have htri2 := abs_sub_le C_Y ((1 / 2 : ℝ) ^ S * ((X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))))
      ((1 / 2 : ℝ) ^ S * C_X)
    rw [hYS_div] at hY_vs_YS
    rw [abs_sub_comm ((1 / 2 : ℝ) ^ S * ((X : ℝ) / (4 * ((3 ^ m₀ : ℕ) : ℝ))))] at htri2
    linarith only [hCY_approx', hY_vs_YS, hCX_sc, htri1, htri2]
  -- Combine `|A/C_X - (1/2)^S * B/C_Y| = |(A - B) + (B / C_Y) * (C_Y - (1/2)^S * C_X)| / C_X`!
  set pY : ℝ := probDyadicOddMod3 Y_nat N_mod Z_out E_out
  have hpY_eq : (B_set.card : ℝ) = pY * C_Y := by
    have hne : C_Y ≠ 0 := ne_of_gt hCY_pos
    dsimp only [pY, B_set, C_Y] at hne ⊢
    unfold probDyadicOddMod3
    rw [div_mul_cancel₀ _ hne]
  have hpY_nn : 0 ≤ pY := probDyadicOddMod3_nonneg _ _ _ _
  have hpY_le1 : pY ≤ 1 := probDyadicOddMod3_le_one _ _ _ _
  have hprob_diff :
      probDyadicOddMod3 X m₀ Z₀ (fun N => syracuseVals w N = as ∧ E_out (syracuseIter w N)) -
        (1 / 2 : ℝ) ^ S * pY =
      ((A_set.card : ℝ) - (B_set.card : ℝ) + pY * (C_Y - (1 / 2 : ℝ) ^ S * C_X)) / C_X := by
    have hne : C_X ≠ 0 := ne_of_gt hCX_pos
    have hlhs : probDyadicOddMod3 X m₀ Z₀ (fun N => syracuseVals w N = as ∧ E_out (syracuseIter w N)) =
        (A_set.card : ℝ) / C_X := by
      unfold probDyadicOddMod3
      dsimp only [C_X]
      congr 1
      exact congrArg (fun n : ℕ => (n : ℝ))
        (congrArg Finset.card (by ext N; simp only [A_set, Finset.mem_filter]))
    rw [hlhs, hpY_eq]
    field_simp [hne]; ring
  rw [hprob_diff, abs_div, abs_of_pos hCX_pos]
  have hnum : |(A_set.card : ℝ) - (B_set.card : ℝ) + pY * (C_Y - (1 / 2 : ℝ) ^ S * C_X)| ≤
      ((3 ^ w : ℕ) : ℝ) + 3 := by
    have htri := abs_add_le ((A_set.card : ℝ) - (B_set.card : ℝ)) (pY * (C_Y - (1 / 2 : ℝ) ^ S * C_X))
    have hp_mul : |pY * (C_Y - (1 / 2 : ℝ) ^ S * C_X)| ≤ 3 := by
      rw [abs_mul, abs_of_nonneg hpY_nn]
      calc pY * |C_Y - (1 / 2 : ℝ) ^ S * C_X| ≤ 1 * 3 := mul_le_mul hpY_le1 hCY_vs_CX (abs_nonneg _) zero_le_one
        _ = 3 := one_mul 3
    linarith
  have h3w_plus3 : ((3 ^ w : ℕ) : ℝ) + 3 ≤ 10 * ((3 ^ w : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((3 ^ w : ℕ) : ℝ) := by exact_mod_cast h3w_pos
    linarith
  calc |(A_set.card : ℝ) - (B_set.card : ℝ) + pY * (C_Y - (1 / 2 : ℝ) ^ S * C_X)| / C_X
      ≤ (10 * ((3 ^ w : ℕ) : ℝ)) / ((X : ℝ) / (8 * ((3 ^ m₀ : ℕ) : ℝ))) :=
        div_le_div₀ (by positivity) (le_trans hnum h3w_plus3) (by positivity) hCX_ge
    _ = 80 * ((3 ^ (m₀ + w) : ℕ) : ℝ) / (X : ℝ) := by
        rw [h3N_eq, Nat.cast_mul]; field_simp [ne_of_gt hX_pos, ne_of_gt h3m_posR]; ring

/-- Truncated-vs-exact tail bound for `syrTupleLaw`:
`|syrTupleLaw m P - syrTupleLawTrunc m P L| ≤ 1 - ∑ S ∈ range L, syrSumProb m S`. -/
private lemma syrTupleLaw_sub_trunc_le_ev (m : ℕ) (P : List ℕ → Prop) (L : ℕ) :
    0 ≤ syrTupleLaw m P - syrTupleLawTrunc m P L ∧
      syrTupleLaw m P - syrTupleLawTrunc m P L ≤ 1 - ∑ S ∈ Finset.range L, syrSumProb m S := by
  have htrunc_le_syr : ∀ L', syrTupleLawTrunc m P L' ≤ ∑ S ∈ Finset.range L', syrSumProb m S := by
    intro L'
    unfold syrTupleLawTrunc
    by_cases hm0 : m = 0
    · subst hm0; simp only [↓reduceIte]; split_ifs with h
      · calc (1 : ℝ) = syrSumProb 0 0 := by simp [syrSumProb]
          _ ≤ ∑ S ∈ Finset.range L', syrSumProb 0 S :=
              Finset.single_le_sum (fun S _ => syrSumProb_nonneg 0 S) (Finset.mem_range.mpr h.1)
      · exact Finset.sum_nonneg fun S _ => syrSumProb_nonneg 0 S
    · simp only [hm0, ↓reduceIte]
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      refine Finset.sum_le_sum fun S _ => ?_
      rw [syrSumProb_eq_trunc hm1 (le_refl S)]
      have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
          (1 / 2 : ℝ) ^ S = geomTupleWeight u := by
        intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
      rw [Finset.sum_congr rfl hwt]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold geomTupleWeight; positivity)
      intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
  have hbdd : BddAbove (Set.range (syrTupleLawTrunc m P)) :=
    ⟨1, by rintro _ ⟨L', rfl⟩; exact le_trans (htrunc_le_syr L') (sum_syrSumProb_le_one m L')⟩
  have hge : syrTupleLawTrunc m P L ≤ syrTupleLaw m P := le_csSup hbdd ⟨L, rfl⟩
  refine ⟨by linarith, ?_⟩
  have hle : syrTupleLaw m P ≤ syrTupleLawTrunc m P L + (1 - ∑ S ∈ Finset.range L, syrSumProb m S) := by
    unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨M, rfl⟩
    by_cases hML : M ≤ L
    · have hmono : syrTupleLawTrunc m P M ≤ syrTupleLawTrunc m P L := by
        unfold syrTupleLawTrunc
        by_cases hm0 : m = 0
        · subst hm0; simp only [↓reduceIte]; split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 ⟨lt_of_lt_of_le h1.1 hML, h1.2⟩
          · norm_num
          · exact le_rfl
        · simp only [hm0, ↓reduceIte]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hML)
            fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
      linarith [sum_syrSumProb_le_one m L]
    · push Not at hML
      by_cases hm0 : m = 0
      · subst hm0
        by_cases hL0 : L = 0
        · subst hL0; simp [syrTupleLawTrunc]; exact le_trans (htrunc_le_syr M) (sum_syrSumProb_le_one 0 M)
        · have hL1 : 0 < L := by omega
          have hsum1 : ∑ S ∈ Finset.range L, syrSumProb 0 S = 1 := by
            rw [Finset.sum_eq_single 0]
            · simp [syrSumProb]
            · intro S _ hne; simp [syrSumProb, hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr hL1) hnot
          have heq : syrTupleLawTrunc 0 P M = syrTupleLawTrunc 0 P L := by
            unfold syrTupleLawTrunc; simp [show 0 < M by omega, hL1]
          linarith
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hdiff : syrTupleLawTrunc m P M - syrTupleLawTrunc m P L ≤
            (∑ S ∈ Finset.range M, syrSumProb m S) - ∑ S ∈ Finset.range L, syrSumProb m S := by
          unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
          have hsub1 := Finset.sum_sdiff (Finset.range_mono (le_of_lt hML))
            (f := fun S => ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
              (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
              (1 / 2 : ℝ) ^ S)
          have hsub2 := Finset.sum_sdiff (Finset.range_mono (le_of_lt hML)) (f := syrSumProb m)
          have hterm : ∑ S ∈ Finset.range M \ Finset.range L,
              ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
                (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
                (1 / 2 : ℝ) ^ S ≤ ∑ S ∈ Finset.range M \ Finset.range L, syrSumProb m S := by
            refine Finset.sum_le_sum fun S _ => ?_
            rw [syrSumProb_eq_trunc hm1 (le_refl S)]
            have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
                (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
                (1 / 2 : ℝ) ^ S = geomTupleWeight u := by
              intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
            rw [Finset.sum_congr rfl hwt]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by unfold geomTupleWeight; positivity)
            intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩
          linarith
        linarith [sum_syrSumProb_le_one m M]
  linarith

/-- Helper: `syrTupleLaw m (fun _ => True) = 1`. -/
private lemma syrTupleLaw_true_ev (m : ℕ) : syrTupleLaw m (fun _ => True) = 1 := by
  by_cases hm0 : m = 0
  · subst hm0
    apply le_antisymm (syrTupleLaw_le_one 0 _)
    have h1 := (syrTupleLaw_sub_trunc_le_ev 0 (fun _ => True) 1).1
    unfold syrTupleLawTrunc at h1; norm_num at h1; linarith
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    apply le_antisymm (syrTupleLaw_le_one m _)
    by_contra hlt
    push Not at hlt
    set ε : ℝ := (1 - syrTupleLaw m (fun _ => True)) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    -- Pick `L` so `2^m * (3/4)^L < ε`:
    have ht0 : Filter.Tendsto (fun L : ℕ => (2 : ℝ) ^ m * (3 / 4 : ℝ) ^ (L + 1)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun L : ℕ => (3 / 4 : ℝ) ^ L) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 := h1.comp (Filter.tendsto_add_atTop_nat 1)
      simpa [mul_zero] using h2.const_mul ((2 : ℝ) ^ m)
    obtain ⟨L, hL⟩ := (Filter.eventually_atTop.mp (ht0.eventually (gt_mem_nhds hε)))
    have htail := one_sub_sum_syrSumProb_le_four_thirds hm1 L
    have hL_bd := hL L (le_refl L)
    have htrunc_eq : syrTupleLawTrunc m (fun _ => True) (L + 1) = ∑ S ∈ Finset.range (L + 1), syrSumProb m S := by
      unfold syrTupleLawTrunc; simp only [hm0, ↓reduceIte]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [syrSumProb_eq_trunc hm1 (le_refl S)]
      have hwt : ∀ u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ True),
          (1 / 2 : ℝ) ^ S = geomTupleWeight u := by
        intro u hu; unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
      rw [Finset.sum_congr rfl hwt]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp
    have hge := (syrTupleLaw_sub_trunc_le_ev m (fun _ => True) (L + 1)).1
    rw [htrunc_eq] at hge
    dsimp only [ε] at hL_bd
    linarith

/-- Helper: `syrTupleLaw m P = syrTupleLaw m Q` when `P` and `Q` agree on length-`m` positive lists. -/
private lemma syrTupleLaw_congr_len {m : ℕ} {P Q : List ℕ → Prop}
    (h : ∀ u : List ℕ, u.length = m → (∀ a ∈ u, 1 ≤ a) → (P u ↔ Q u)) :
    syrTupleLaw m P = syrTupleLaw m Q := by
  have htr : ∀ L : ℕ, syrTupleLawTrunc m P L = syrTupleLawTrunc m Q L := by
    intro L; unfold syrTupleLawTrunc
    by_cases hm0 : m = 0
    · subst hm0
      have h0 : P [] ↔ Q [] := h [] rfl (by simp)
      simp only [↓reduceIte, h0]
    · simp only [hm0, ↓reduceIte]
      refine Finset.sum_congr rfl fun S _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlen : (List.ofFn (fun i : Fin m => (u i).val + 1)).length = m := List.length_ofFn
      have hpos : ∀ a ∈ List.ofFn (fun i : Fin m => (u i).val + 1), 1 ≤ a := by
        intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
      rw [h _ hlen hpos]
  unfold syrTupleLaw
  congr 1; ext x; simp [htr]

/-- **Exact i.i.d. Product Factorization of `syrTupleLaw`**:
`syrTupleLaw (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) = syrTupleLaw a P₁ * syrTupleLaw b P₂`! -/
private lemma syrTupleLaw_append_prod (a b : ℕ) (P₁ P₂ : List ℕ → Prop) :
    syrTupleLaw (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) =
      syrTupleLaw a P₁ * syrTupleLaw b P₂ := by
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : syrTupleLaw 0 P₁ = if P₁ [] then 1 else 0 := by
      apply le_antisymm
      · unfold syrTupleLaw; refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L, rfl⟩; unfold syrTupleLawTrunc; simp only [↓reduceIte]
        by_cases hP : P₁ [] <;> simp [hP]; split_ifs <;> norm_num
      · by_cases hP : P₁ []
        · simp only [hP, ↓reduceIte]
          have := (syrTupleLaw_sub_trunc_le_ev 0 P₁ 1).1
          unfold syrTupleLawTrunc at this; simp [hP] at this; linarith
        · simp only [hP, ↓reduceIte]; exact syrTupleLaw_nonneg 0 P₁
    rw [zero_add, h0]
    by_cases hP : P₁ []
    · simp only [hP, ↓reduceIte, one_mul]
      exact syrTupleLaw_congr_len fun u _ _ => by simp [hP]
    · simp only [hP, ↓reduceIte, zero_mul]
      apply le_antisymm _ (syrTupleLaw_nonneg _ _)
      unfold syrTupleLaw; refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨L, rfl⟩; unfold syrTupleLawTrunc
      by_cases hb0 : b = 0
      · subst hb0; simp [hP]
      · simp only [hb0, ↓reduceIte]
        have hzero : ∀ S ∈ Finset.range L,
            ∑ _u ∈ (Finset.univ : Finset (Fin b → Fin S)).filter
              (fun u => (∑ i : Fin b, ((u i).val + 1)) = S ∧
                P₁ ((List.ofFn (fun i : Fin b => (u i).val + 1)).take 0) ∧
                P₂ ((List.ofFn (fun i : Fin b => (u i).val + 1)).drop 0)),
              (1 / 2 : ℝ) ^ S = 0 := by
          intro S _
          refine Finset.sum_eq_zero fun u hu => ?_
          exfalso; exact hP (by simpa using (Finset.mem_filter.mp hu).2.2.1)
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
  · by_cases hb0 : b = 0
    · subst hb0
      have h0 : syrTupleLaw 0 P₂ = if P₂ [] then 1 else 0 := by
        apply le_antisymm
        · unfold syrTupleLaw; refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨L, rfl⟩; unfold syrTupleLawTrunc; simp only [↓reduceIte]
          by_cases hP : P₂ [] <;> simp [hP]; split_ifs <;> norm_num
        · by_cases hP : P₂ []
          · simp only [hP, ↓reduceIte]
            have := (syrTupleLaw_sub_trunc_le_ev 0 P₂ 1).1
            unfold syrTupleLawTrunc at this; simp [hP] at this; linarith
          · simp only [hP, ↓reduceIte]; exact syrTupleLaw_nonneg 0 P₂
      rw [add_zero, h0]
      by_cases hP : P₂ []
      · simp only [hP, ↓reduceIte, mul_one]
        exact syrTupleLaw_congr_len fun u hlen _ => by
          rw [← hlen, List.take_length, List.drop_length]; simp [hP]
      · simp only [hP, ↓reduceIte, mul_zero]
        apply le_antisymm _ (syrTupleLaw_nonneg _ _)
        unfold syrTupleLaw; refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L, rfl⟩; unfold syrTupleLawTrunc; simp only [ha0, ↓reduceIte]
        have hzero : ∀ S ∈ Finset.range L,
            ∑ _u ∈ (Finset.univ : Finset (Fin a → Fin S)).filter
              (fun u => (∑ i : Fin a, ((u i).val + 1)) = S ∧
                P₁ ((List.ofFn (fun i : Fin a => (u i).val + 1)).take a) ∧
                P₂ ((List.ofFn (fun i : Fin a => (u i).val + 1)).drop a)),
              (1 / 2 : ℝ) ^ S = 0 := by
          intro S _
          refine Finset.sum_eq_zero fun u hu => ?_
          exfalso
          have hdrop : (List.ofFn (fun i : Fin a => (u i).val + 1)).drop a = [] := by
            rw [List.drop_eq_nil_iff, List.length_ofFn]
          have hmem := (Finset.mem_filter.mp hu).2.2.2
          rw [hdrop] at hmem; exact hP hmem
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    · -- Main case `a ≥ 1, b ≥ 1`: exact convolution of `syrTupleLawTrunc`!
      have hab0 : a + b ≠ 0 := by omega
      -- Helper: exact `S`-slice weight!
      let sliceW : (m : ℕ) → (List ℕ → Prop) → ℕ → ℝ := fun m P S =>
        ∑ _u ∈ (Finset.univ : Finset (Fin m → Fin S)).filter
          (fun u => (∑ i : Fin m, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin m => (u i).val + 1))),
          (1 / 2 : ℝ) ^ S
      have hslice_nn : ∀ m P S, 0 ≤ sliceW m P S := fun m P S =>
        Finset.sum_nonneg fun _ _ => by positivity
      -- Core slice convolution identity: `sliceW (a + b) (P₁ × P₂) S = ∑_{S₁ = 0}^S sliceW a P₁ S₁ * sliceW b P₂ (S - S₁)`!
      have hslice_conv : ∀ S : ℕ,
          sliceW (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) S =
            ∑ S₁ ∈ Finset.range (S + 1), sliceW a P₁ S₁ * sliceW b P₂ (S - S₁) := by
        intro S
        dsimp only [sliceW]
        -- Express both sides as `card * (1/2)^S`!
        rw [Finset.sum_const, nsmul_eq_mul]
        have hrhs : (∑ S₁ ∈ Finset.range (S + 1),
            (∑ _u ∈ (Finset.univ : Finset (Fin a → Fin S₁)).filter
              (fun u => (∑ i : Fin a, ((u i).val + 1)) = S₁ ∧ P₁ (List.ofFn (fun i : Fin a => (u i).val + 1))),
              (1 / 2 : ℝ) ^ S₁) *
            (∑ _u ∈ (Finset.univ : Finset (Fin b → Fin (S - S₁))).filter
              (fun u => (∑ i : Fin b, ((u i).val + 1)) = S - S₁ ∧ P₂ (List.ofFn (fun i : Fin b => (u i).val + 1))),
              (1 / 2 : ℝ) ^ (S - S₁))) =
          ((∑ S₁ ∈ Finset.range (S + 1),
            ((Finset.univ : Finset (Fin a → Fin S₁)).filter
              (fun u => (∑ i : Fin a, ((u i).val + 1)) = S₁ ∧ P₁ (List.ofFn (fun i : Fin a => (u i).val + 1)))).card *
            ((Finset.univ : Finset (Fin b → Fin (S - S₁))).filter
              (fun u => (∑ i : Fin b, ((u i).val + 1)) = S - S₁ ∧ P₂ (List.ofFn (fun i : Fin b => (u i).val + 1)))).card : ℕ) : ℝ) *
            (1 / 2 : ℝ) ^ S := by
          rw [Nat.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
          have hS1_le : S₁ ≤ S := by have := Finset.mem_range.mp hS₁; omega
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
          have hpow : (1 / 2 : ℝ) ^ S₁ * (1 / 2 : ℝ) ^ (S - S₁) = (1 / 2 : ℝ) ^ S := by
            rw [← pow_add, Nat.add_sub_of_le hS1_le]
          set c1 : ℝ := (((Finset.univ : Finset (Fin a → Fin S₁)).filter
            (fun u => (∑ i : Fin a, ((u i).val + 1)) = S₁ ∧ P₁ (List.ofFn (fun i : Fin a => (u i).val + 1)))).card : ℝ)
          set c2 : ℝ := (((Finset.univ : Finset (Fin b → Fin (S - S₁))).filter
            (fun u => (∑ i : Fin b, ((u i).val + 1)) = S - S₁ ∧ P₂ (List.ofFn (fun i : Fin b => (u i).val + 1)))).card : ℝ)
          calc (c1 * (1 / 2 : ℝ) ^ S₁) * (c2 * (1 / 2 : ℝ) ^ (S - S₁))
              = (c1 * c2) * ((1 / 2 : ℝ) ^ S₁ * (1 / 2 : ℝ) ^ (S - S₁)) := by ring
            _ = (c1 * c2) * (1 / 2 : ℝ) ^ S := by rw [hpow]
        rw [hrhs]
        congr 1; norm_cast
        -- Exact cardinality bijection via `Finset.sigma`!
        let LHS_set := (Finset.univ : Finset (Fin (a + b) → Fin S)).filter
          (fun u => (∑ i : Fin (a + b), ((u i).val + 1)) = S ∧
            P₁ ((List.ofFn (fun i : Fin (a + b) => (u i).val + 1)).take a) ∧
            P₂ ((List.ofFn (fun i : Fin (a + b) => (u i).val + 1)).drop a))
        let F1 : (S₁ : ℕ) → Finset (Fin a → Fin S₁) := fun S₁ =>
          (Finset.univ : Finset (Fin a → Fin S₁)).filter
            (fun u₁ => (∑ i : Fin a, ((u₁ i).val + 1)) = S₁ ∧ P₁ (List.ofFn (fun i : Fin a => (u₁ i).val + 1)))
        let F2 : (S₁ : ℕ) → Finset (Fin b → Fin (S - S₁)) := fun S₁ =>
          (Finset.univ : Finset (Fin b → Fin (S - S₁))).filter
            (fun u₂ => (∑ i : Fin b, ((u₂ i).val + 1)) = S - S₁ ∧ P₂ (List.ofFn (fun i : Fin b => (u₂ i).val + 1)))
        let RHS_set := (Finset.range (S + 1)).sigma (fun S₁ => (F1 S₁) ×ˢ (F2 S₁))
        have hRHS_card : RHS_set.card = ∑ S₁ ∈ Finset.range (S + 1), (F1 S₁).card * (F2 S₁).card := by
          dsimp only [RHS_set]; rw [Finset.card_sigma]
          refine Finset.sum_congr rfl fun S₁ _ => Finset.card_product _ _
        rw [← hRHS_card]
        -- Helper: split `List.ofFn` on `Fin (a + b)`!
        have htake_drop : ∀ (f : Fin (a + b) → ℕ),
            (List.ofFn f).take a = List.ofFn (fun i : Fin a => f (Fin.castAdd b i)) ∧
            (List.ofFn f).drop a = List.ofFn (fun j : Fin b => f (Fin.natAdd a j)) := by
          intro f
          constructor
          · apply List.ext_getElem
            · simp
            · intro i h1 h2; simp
          · apply List.ext_getElem
            · simp
            · intro j h1 h2; simp [Fin.natAdd]
        have hsigma_inj : ∀ {s₁ s₂ : ℕ} {f₁ : Fin a → Fin s₁} {g₁ : Fin b → Fin (S - s₁)}
            {f₂ : Fin a → Fin s₂} {g₂ : Fin b → Fin (S - s₂)},
            (⟨s₁, (f₁, g₁)⟩ : Σ s : ℕ, (Fin a → Fin s) × (Fin b → Fin (S - s))) = ⟨s₂, (f₂, g₂)⟩ →
            (∀ i, (f₁ i).val = (f₂ i).val) ∧ (∀ j, (g₁ j).val = (g₂ j).val) := by
          rintro s₁ _ f₁ g₁ f₂ g₂ h
          cases h
          exact ⟨fun _ => rfl, fun _ => rfl⟩
        have hsigma_mk : ∀ {s₁ s₂ : ℕ} {f₁ : Fin a → Fin s₁} {g₁ : Fin b → Fin (S - s₁)}
            {f₂ : Fin a → Fin s₂} {g₂ : Fin b → Fin (S - s₂)},
            s₁ = s₂ → (∀ i, (f₁ i).val = (f₂ i).val) → (∀ j, (g₁ j).val = (g₂ j).val) →
            (⟨s₁, (f₁, g₁)⟩ : Σ s : ℕ, (Fin a → Fin s) × (Fin b → Fin (S - s))) = ⟨s₂, (f₂, g₂)⟩ := by
          rintro s₁ _ f₁ g₁ f₂ g₂ rfl hf hg
          congr 1
          apply Prod.ext
          · funext i; exact Fin.ext (hf i)
          · funext j; exact Fin.ext (hg j)
        trans LHS_set.card
        · exact congrArg Finset.card (by ext u; simp only [LHS_set, Finset.mem_filter, Finset.mem_univ, true_and])
        dsimp only [LHS_set]
        refine Finset.card_bij (fun (u : Fin (a + b) → Fin S) hu =>
          let S₁ := ∑ i : Fin a, ((u (Fin.castAdd b i)).val + 1)
          have hsum_split : S₁ + ∑ j : Fin b, ((u (Fin.natAdd a j)).val + 1) = S := by
            have := (Finset.mem_filter.mp hu).2.1
            rwa [Fin.sum_univ_add] at this
          have h1 : ∀ i : Fin a, (u (Fin.castAdd b i)).val < S₁ := fun i => by
            have hle : (u (Fin.castAdd b i)).val + 1 ≤ S₁ :=
              Finset.single_le_sum (f := fun i : Fin a => (u (Fin.castAdd b i)).val + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega
          have h2 : ∀ j : Fin b, (u (Fin.natAdd a j)).val < S - S₁ := fun j => by
            have hle : (u (Fin.natAdd a j)).val + 1 ≤ ∑ k : Fin b, ((u (Fin.natAdd a k)).val + 1) :=
              Finset.single_le_sum (f := fun k : Fin b => (u (Fin.natAdd a k)).val + 1)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          ⟨S₁, (fun i => ⟨(u (Fin.castAdd b i)).val, h1 i⟩,
                fun j => ⟨(u (Fin.natAdd a j)).val, h2 j⟩)⟩) ?_ ?_ ?_
        · intro u hu
          rcases Finset.mem_filter.mp hu with ⟨_, hsum, hP1, hP2⟩
          rw [Fin.sum_univ_add] at hsum
          obtain ⟨htk, hdr⟩ := htake_drop (fun i : Fin (a + b) => (u i).val + 1)
          rw [htk] at hP1; rw [hdr] at hP2
          simp only [RHS_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, F1, F2,
            Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by omega, hP1, by omega, hP2⟩
        · intro u₁ _ u₂ _ hEq
          obtain ⟨h1, h2⟩ := hsigma_inj hEq
          funext idx
          apply Fin.ext
          exact Fin.addCases (fun i => h1 i) (fun j => h2 j) idx
        · rintro ⟨S₁, u₁, u₂⟩ hmem
          simp only [RHS_set, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, F1, F2,
            Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨hS1_lt, ⟨hsum1, hP1⟩, ⟨hsum2, hP2⟩⟩
          let u : Fin (a + b) → Fin S := Fin.addCases
            (fun i => ⟨(u₁ i).val, lt_of_lt_of_le (u₁ i).isLt (by omega)⟩)
            (fun j => ⟨(u₂ j).val, lt_of_lt_of_le (u₂ j).isLt (by omega)⟩)
          have hu_mem : u ∈ (Finset.univ : Finset (Fin (a + b) → Fin S)).filter
              (fun u => (∑ i : Fin (a + b), ((u i).val + 1)) = S ∧
                P₁ ((List.ofFn (fun i : Fin (a + b) => (u i).val + 1)).take a) ∧
                P₂ ((List.ofFn (fun i : Fin (a + b) => (u i).val + 1)).drop a)) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            obtain ⟨htk, hdr⟩ := htake_drop (fun i : Fin (a + b) => (u i).val + 1)
            have h1 : (fun i : Fin a => (u (Fin.castAdd b i)).val + 1) = (fun i => (u₁ i).val + 1) := by
              funext i; simp [u]
            have h2 : (fun j : Fin b => (u (Fin.natAdd a j)).val + 1) = (fun j => (u₂ j).val + 1) := by
              funext j; simp [u]
            rw [Fin.sum_univ_add, htk, hdr, h1, h2, hsum1, hsum2]
            exact ⟨by omega, hP1, hP2⟩
          refine ⟨u, hu_mem, ?_⟩
          have hS1_u : (∑ i : Fin a, ((u (Fin.castAdd b i)).val + 1)) = S₁ := by
            have : (fun i : Fin a => (u (Fin.castAdd b i)).val + 1) = (fun i => (u₁ i).val + 1) := by
              funext i; simp [u]
            rw [this, hsum1]
          exact hsigma_mk hS1_u (fun i => by simp [u]) (fun j => by simp [u])
      -- From `hslice_conv`, prove `Trunc (a+b) L ≤ Trunc a L * Trunc b L` and `Trunc a L₁ * Trunc b L₂ ≤ Trunc (a+b) (L₁ + L₂)`!
      have htrunc_eq_sum : ∀ m P L, m ≠ 0 → syrTupleLawTrunc m P L = ∑ S ∈ Finset.range L, sliceW m P S := by
        intro m P L hm; unfold syrTupleLawTrunc; simp [hm, sliceW]
      have hle_prod : syrTupleLaw (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) ≤
          syrTupleLaw a P₁ * syrTupleLaw b P₂ := by
        unfold syrTupleLaw
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨L, rfl⟩
        rw [htrunc_eq_sum (a + b) _ L hab0]
        have hstep : ∑ S ∈ Finset.range L, sliceW (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) S ≤
            syrTupleLawTrunc a P₁ L * syrTupleLawTrunc b P₂ L := by
          rw [htrunc_eq_sum a P₁ L ha0, htrunc_eq_sum b P₂ L hb0, Finset.sum_mul]
          have hcongr : ∑ S ∈ Finset.range L, sliceW (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) S =
              ∑ S ∈ Finset.range L, ∑ S₁ ∈ Finset.range L,
                if S₁ ≤ S then sliceW a P₁ S₁ * sliceW b P₂ (S - S₁) else 0 := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [hslice_conv S, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext S₁; simp only [Finset.mem_range, Finset.mem_filter]; have := Finset.mem_range.mp hS; omega
          rw [hcongr, Finset.sum_comm]
          refine Finset.sum_le_sum fun S₁ hS₁ => ?_
          rw [Finset.mul_sum]
          have hbij : ∑ S ∈ Finset.range L, (if S₁ ≤ S then sliceW a P₁ S₁ * sliceW b P₂ (S - S₁) else 0) =
              ∑ S₂ ∈ Finset.range (L - S₁), sliceW a P₁ S₁ * sliceW b P₂ S₂ := by
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun S _ => S - S₁) ?_ ?_ ?_ ?_
            · intro S hS; simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢; omega
            · intro x hx y hy hxy; simp only [Finset.mem_filter, Finset.mem_range] at hx hy; omega
            · intro S₂ hS₂; rw [Finset.mem_range] at hS₂
              exact ⟨S₁ + S₂, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
            · intro S _; rfl
          rw [hbij]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun _ _ _ => mul_nonneg (hslice_nn _ _ _) (hslice_nn _ _ _)
        have ha_le : syrTupleLawTrunc a P₁ L ≤ syrTupleLaw a P₁ := (syrTupleLaw_sub_trunc_le_ev a P₁ L).1 |> fun h => by linarith
        have hb_le : syrTupleLawTrunc b P₂ L ≤ syrTupleLaw b P₂ := (syrTupleLaw_sub_trunc_le_ev b P₂ L).1 |> fun h => by linarith
        have hb_nn : 0 ≤ syrTupleLawTrunc b P₂ L := by
          rw [htrunc_eq_sum b P₂ L hb0]; exact Finset.sum_nonneg fun _ _ => hslice_nn _ _ _
        exact le_trans hstep (mul_le_mul ha_le hb_le hb_nn (syrTupleLaw_nonneg a P₁))
      have hge_prod : syrTupleLaw a P₁ * syrTupleLaw b P₂ ≤
          syrTupleLaw (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) := by
        have htr_prod : ∀ L₁ L₂ : ℕ,
            syrTupleLawTrunc a P₁ L₁ * syrTupleLawTrunc b P₂ L₂ ≤
              syrTupleLaw (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) := by
          intro L₁ L₂
          refine le_trans ?_ ((syrTupleLaw_sub_trunc_le_ev (a + b) _ (L₁ + L₂)).1 |> fun h => by linarith)
          rw [htrunc_eq_sum a P₁ L₁ ha0, htrunc_eq_sum b P₂ L₂ hb0, htrunc_eq_sum (a + b) _ (L₁ + L₂) hab0,
            Finset.sum_mul]
          have hswap : (∑ S ∈ Finset.range (L₁ + L₂), sliceW (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) S) =
              ∑ S₁ ∈ Finset.range (L₁ + L₂), ∑ S₂ ∈ Finset.range (L₁ + L₂ - S₁),
                sliceW a P₁ S₁ * sliceW b P₂ S₂ := by
            have h1 : (∑ S ∈ Finset.range (L₁ + L₂), sliceW (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) S) =
                ∑ S ∈ Finset.range (L₁ + L₂), ∑ S₁ ∈ Finset.range (L₁ + L₂),
                  if S₁ ≤ S then sliceW a P₁ S₁ * sliceW b P₂ (S - S₁) else 0 := by
              refine Finset.sum_congr rfl fun S hS => ?_
              rw [hslice_conv S, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ => rfl
              ext S₁; simp only [Finset.mem_range, Finset.mem_filter]; have := Finset.mem_range.mp hS; omega
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun S₁ _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_bij (fun S _ => S - S₁) ?_ ?_ ?_ ?_
            · intro S hS; simp only [Finset.mem_filter, Finset.mem_range] at hS ⊢; omega
            · intro x hx y hy hxy; simp only [Finset.mem_filter, Finset.mem_range] at hx hy; omega
            · intro S₂ hS₂; rw [Finset.mem_range] at hS₂
              exact ⟨S₁ + S₂, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
            · intro S _; rfl
          rw [hswap]
          refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : L₁ ≤ L₁ + L₂))
            fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hslice_nn _ _ _) (hslice_nn _ _ _))
          refine Finset.sum_le_sum fun S₁ hS₁ => ?_
          rw [Finset.mul_sum]
          have hS1_lt : S₁ < L₁ := Finset.mem_range.mp hS₁
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : L₂ ≤ L₁ + L₂ - S₁))
            fun _ _ _ => mul_nonneg (hslice_nn _ _ _) (hslice_nn _ _ _)
        -- Pass to `sSup` in `L₂`, then `L₁`!
        have hstep1 : ∀ L₁ : ℕ,
            syrTupleLawTrunc a P₁ L₁ * syrTupleLaw b P₂ ≤
              syrTupleLaw (a + b) (fun u => P₁ (u.take a) ∧ P₂ (u.drop a)) := by
          intro L₁
          by_cases hz : syrTupleLawTrunc a P₁ L₁ = 0
          · rw [hz, zero_mul]; exact syrTupleLaw_nonneg _ _
          · have hpos1 : 0 < syrTupleLawTrunc a P₁ L₁ :=
              lt_of_le_of_ne (by rw [htrunc_eq_sum a P₁ L₁ ha0]; exact Finset.sum_nonneg fun _ _ => hslice_nn _ _ _)
                (Ne.symm hz)
            rw [mul_comm, ← le_div_iff₀ hpos1]
            conv_lhs => unfold syrTupleLaw
            refine csSup_le (Set.range_nonempty _) ?_
            rintro _ ⟨L₂, rfl⟩
            rw [le_div_iff₀ hpos1, mul_comm]
            exact htr_prod L₁ L₂
        by_cases hz2 : syrTupleLaw b P₂ = 0
        · rw [hz2, mul_zero]; exact syrTupleLaw_nonneg _ _
        · have hpos2 : 0 < syrTupleLaw b P₂ := lt_of_le_of_ne (syrTupleLaw_nonneg b P₂) (Ne.symm hz2)
          rw [← le_div_iff₀ hpos2]
          conv_lhs => unfold syrTupleLaw
          refine csSup_le (Set.range_nonempty _) ?_
          rintro _ ⟨L₁, rfl⟩
          rw [le_div_iff₀ hpos2]
          exact hstep1 L₁
      exact le_antisymm hle_prod hge_prod

/-- Marginalization on prefix of `syrTupleLaw`: `syrTupleLaw (a + b) (fun u => P (u.take a)) = syrTupleLaw a P`. -/
private lemma syrTupleLaw_take_eq (a b : ℕ) (P : List ℕ → Prop) :
    syrTupleLaw (a + b) (fun u => P (u.take a)) = syrTupleLaw a P := by
  have h := syrTupleLaw_append_prod a b P (fun _ => True)
  rw [syrTupleLaw_true_ev, mul_one] at h
  rw [← h]
  exact syrTupleLaw_congr_len fun _ _ _ => by simp

/-- Sorted non-overlapping `w`-step pattern offsets inside `[0, W)`. -/
private def IsDisjointWindows (w W : ℕ) : List ℕ → Prop
  | [] => True
  | [j] => j + w ≤ W
  | j₁ :: j₂ :: rest => j₁ + w ≤ j₂ ∧ IsDisjointWindows w W (j₂ :: rest)

private lemma isDisjointWindows_shift {w W d : ℕ} {js : List ℕ} (h : IsDisjointWindows w (d + W) (js.map (· + d))) :
    IsDisjointWindows w W js := by
  match js with
  | [] => trivial
  | [j] => simp only [List.map_cons, List.map_nil, IsDisjointWindows] at h ⊢; omega
  | j₁ :: j₂ :: rest =>
    simp only [List.map_cons, IsDisjointWindows] at h ⊢
    exact ⟨by omega, isDisjointWindows_shift h.2⟩

private lemma isDisjointWindows_head_add_le {w W : ℕ} :
    ∀ (l : List ℕ) (a : ℕ), IsDisjointWindows w W (a :: l) → a + w ≤ W := by
  intro l
  induction l with
  | nil => intro a ha; exact ha
  | cons b t ih =>
    intro a hd
    have h1 : a + w ≤ b := hd.1
    have h2 : b + w ≤ W := ih b hd.2
    omega

private lemma isDisjointWindows_mem_ge {w W : ℕ} :
    ∀ (l : List ℕ) (a : ℕ), IsDisjointWindows w W (a :: l) → ∀ x ∈ a :: l, a ≤ x := by
  intro l
  induction l with
  | nil => intro a _ x hx; simp at hx; omega
  | cons b t ih =>
    intro a hd x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · have h1 : a + w ≤ b := hd.1
      have h2 : b ≤ x := ih b hd.2 x hx'
      omega

/-- Exact i.i.d. factorization of `syrTupleLaw` on ANY list of disjoint length-`w` windows inside `[0, W)`. -/
private lemma syrTupleLaw_disjoint_windows (w : ℕ) (Q : List ℕ → Prop) :
    ∀ (js : List ℕ) (W : ℕ), IsDisjointWindows w W js →
      syrTupleLaw W (fun u => ∀ j ∈ js, Q ((u.drop j).take w)) = (syrTupleLaw w Q) ^ js.length := by
  have hmain : ∀ (n : ℕ) (js : List ℕ) (W : ℕ), js.length = n → IsDisjointWindows w W js →
      syrTupleLaw W (fun u => ∀ j ∈ js, Q ((u.drop j).take w)) = (syrTupleLaw w Q) ^ n := by
    intro n
    induction n with
    | zero =>
      intro js W hlen _
      have hnil : js = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, pow_zero]
      exact syrTupleLaw_true_ev W
    | succ m ih =>
      intro js W hlen hdisj
      cases js with
      | nil => simp at hlen
      | cons j₀ rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases rest with
        | nil =>
          simp only [List.length_nil] at hlen
          subst hlen
          simp only [IsDisjointWindows] at hdisj
          have hW_eq : W = j₀ + (w + (W - j₀ - w)) := by omega
          rw [hW_eq, pow_one]
          have hcongr : syrTupleLaw (j₀ + (w + (W - j₀ - w)))
                (fun u => ∀ j ∈ [j₀], Q ((u.drop j).take w)) =
              syrTupleLaw (j₀ + (w + (W - j₀ - w)))
                (fun u => Q ((u.drop j₀).take w)) :=
            syrTupleLaw_congr_len fun _ _ _ => by simp
          rw [hcongr]
          have hdrop := syrTupleLaw_drop_eq j₀ (w + (W - j₀ - w)) (fun v => Q (v.take w))
          rw [hdrop, syrTupleLaw_take_eq]
        | cons j₁ rest' =>
          rcases hdisj with ⟨hgap, hrest⟩
          have hj1_le_W : j₁ + w ≤ W := isDisjointWindows_head_add_le rest' j₁ hrest
          have hW_eq : W = (j₀ + w) + (W - (j₀ + w)) := by omega
          set js' : List ℕ := (j₁ :: rest').map (fun j => j - (j₀ + w))
          have hge_all : ∀ x ∈ j₁ :: rest', j₀ + w ≤ x := fun x hx => by
            have := isDisjointWindows_mem_ge rest' j₁ hrest x hx; omega
          have hjs'_disj : IsDisjointWindows w (W - (j₀ + w)) js' := by
            have haux : ∀ (l : List ℕ), (∀ x ∈ l, j₀ + w ≤ x) → IsDisjointWindows w W l →
                IsDisjointWindows w (W - (j₀ + w)) (l.map (fun j => j - (j₀ + w))) := by
              intro l; induction l with
              | nil => intro _ _; trivial
              | cons a t iht =>
                intro hge hd
                cases t with
                | nil =>
                  simp only [List.map_cons, List.map_nil, IsDisjointWindows] at hd ⊢
                  have := hge a (by simp); omega
                | cons b t' =>
                  simp only [List.map_cons, IsDisjointWindows] at hd ⊢
                  have ha := hge a (by simp)
                  have hb := hge b (by simp)
                  exact ⟨by omega, iht (fun x hx => hge x (by simp [hx])) hd.2⟩
            exact haux (j₁ :: rest') hge_all hrest
          have hcongr : syrTupleLaw W (fun u => ∀ j ∈ j₀ :: j₁ :: rest', Q ((u.drop j).take w)) =
              syrTupleLaw ((j₀ + w) + (W - (j₀ + w)))
                (fun u => (fun v => Q ((v.drop j₀).take w)) (u.take (j₀ + w)) ∧
                  (fun v => ∀ j' ∈ js', Q ((v.drop j').take w)) (u.drop (j₀ + w))) := by
            rw [← hW_eq]
            refine syrTupleLaw_congr_len fun u _ _ => ?_
            constructor
            · intro hall
              refine ⟨?_, ?_⟩
              · dsimp only
                have h0 := hall j₀ (by simp)
                have htk : ((u.take (j₀ + w)).drop j₀).take w = (u.drop j₀).take w := by
                  rw [List.drop_take, show j₀ + w - j₀ = w by omega, List.take_take, min_self]
                rwa [htk]
              · dsimp only
                intro j' hj'
                rcases List.mem_map.mp hj' with ⟨j, hj_mem, rfl⟩
                have hge : j₀ + w ≤ j := hge_all j hj_mem
                rw [List.drop_drop, show j₀ + w + (j - (j₀ + w)) = j by omega]
                exact hall j (by simp [hj_mem])
            · rintro ⟨h0, htail⟩ j hj
              rcases List.mem_cons.mp hj with rfl | hj_mem
              · have htk : ((u.take (j + w)).drop j).take w = (u.drop j).take w := by
                  rw [List.drop_take, show j + w - j = w by omega, List.take_take, min_self]
                rwa [← htk]
              · have hge : j₀ + w ≤ j := hge_all j hj_mem
                have hj' : j - (j₀ + w) ∈ js' := List.mem_map.mpr ⟨j, hj_mem, rfl⟩
                have hres := htail (j - (j₀ + w)) hj'
                rwa [List.drop_drop, show j₀ + w + (j - (j₀ + w)) = j by omega] at hres
          rw [hcongr, syrTupleLaw_append_prod (j₀ + w) (W - (j₀ + w))
            (fun v => Q ((v.drop j₀).take w))
            (fun v => ∀ j' ∈ js', Q ((v.drop j').take w))]
          have hhead : syrTupleLaw (j₀ + w) (fun v => Q ((v.drop j₀).take w)) = syrTupleLaw w Q := by
            have hdrop := syrTupleLaw_drop_eq j₀ w (fun x => Q (x.take w))
            rw [hdrop]
            exact syrTupleLaw_congr_len fun u hlenu _ => by rw [← hlenu, List.take_length]
          have hjs'_len : js'.length = m := by dsimp only [js']; rw [List.length_map]; exact hlen
          rw [hhead, ih js' (W - (j₀ + w)) hjs'_len hjs'_disj, pow_succ']
  intro js W hdisj
  exact hmain js.length js W rfl hdisj

/-- Canonical 1-parameter Syracuse pattern `hasSyrPat t a₀ u`: length `t + 1`, first entry `≥ a₀`,
and remaining `t` entries all equal to `1`.
- `t = 0, a₀ = m + 1`: single valuation exceedance `a > m` (prob `2^{-m}`).
- `t = m - 1, a₀ = 2`: fresh compressed odd climbing run of length `≥ m` (prob `2^{-m}`). -/
private def hasSyrPat (t a₀ : ℕ) (u : List ℕ) : Prop :=
  u.length = t + 1 ∧ a₀ ≤ u.headD 0 ∧ u.tail = List.replicate t 1

/-- Exact `syrTupleLaw` probability of `hasSyrPat t a₀`: for every `t : ℕ` and `1 ≤ a₀`,
`syrTupleLaw (t + 1) (hasSyrPat t a₀) = (1 / 2 : ℝ) ^ (a₀ - 1 + t)`. -/
private lemma syrTupleLaw_hasSyrPat (t : ℕ) {a₀ : ℕ} (ha₀ : 1 ≤ a₀) :
    syrTupleLaw (t + 1) (hasSyrPat t a₀) = (1 / 2 : ℝ) ^ (a₀ - 1 + t) := by
  -- First compute `syrTupleLawTrunc (t + 1) (hasSyrPat t a₀) L` exactly for all `L`!
  have htrunc : ∀ L : ℕ, syrTupleLawTrunc (t + 1) (hasSyrPat t a₀) L =
      if L ≤ a₀ + t then 0
      else (1 / 2 : ℝ) ^ (a₀ - 1 + t) - (1 / 2 : ℝ) ^ (L - 1) := by
    intro L
    unfold syrTupleLawTrunc
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hslice : ∀ S : ℕ,
        (∑ _u ∈ (Finset.univ : Finset (Fin (t + 1) → Fin S)).filter
          (fun u => (∑ i : Fin (t + 1), ((u i).val + 1)) = S ∧
            hasSyrPat t a₀ (List.ofFn (fun i : Fin (t + 1) => (u i).val + 1))),
          (1 / 2 : ℝ) ^ S) =
        if a₀ + t ≤ S then (1 / 2 : ℝ) ^ S else 0 := by
      intro S
      by_cases hS : a₀ + t ≤ S
      · simp only [hS, ↓reduceIte]
        have hcard1 : ((Finset.univ : Finset (Fin (t + 1) → Fin S)).filter
            (fun u => (∑ i : Fin (t + 1), ((u i).val + 1)) = S ∧
              hasSyrPat t a₀ (List.ofFn (fun i : Fin (t + 1) => (u i).val + 1)))).card = 1 := by
          rw [Finset.card_eq_one]
          let u₀ : Fin (t + 1) → Fin S := fun i =>
            if i.val = 0 then ⟨S - t - 1, by omega⟩ else ⟨0, by omega⟩
          refine ⟨u₀, ?_⟩
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hsum, _, hhd, htl⟩
            have hofFn : List.ofFn (fun i : Fin (t + 1) => (u i).val + 1) =
                ((u 0).val + 1) :: List.ofFn (fun i : Fin t => (u i.succ).val + 1) :=
              List.ofFn_succ
            rw [hofFn, List.tail_cons] at htl
            have hsucc : ∀ i : Fin t, (u i.succ).val = 0 := by
              intro i
              have := congrArg (fun l : List ℕ => l[i.val]?) htl
              simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, List.getElem?_replicate, ↓reduceIte,
                Fin.eta] at this
              injection this with h1; omega
            have hsum_eq : (∑ i : Fin (t + 1), ((u i).val + 1)) = (u 0).val + 1 + t := by
              rw [Fin.sum_univ_succ]
              have hrest : ∑ i : Fin t, ((u i.succ).val + 1) = t := by
                have : ∀ i : Fin t, (u i.succ).val + 1 = 1 := fun i => by rw [hsucc i]
                simp [this]
              rw [hrest]
            funext i
            apply Fin.ext
            refine Fin.cases ?_ ?_ i
            · dsimp only [u₀]; simp only [Fin.val_zero, ↓reduceIte]; omega
            · intro j; dsimp only [u₀]
              simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              exact hsucc j
          · rintro rfl
            have hofFn : List.ofFn (fun i : Fin (t + 1) => (u₀ i).val + 1) =
                (S - t) :: List.replicate t 1 := by
              rw [List.ofFn_succ]
              have h0 : (u₀ 0).val + 1 = S - t := by dsimp only [u₀]; simp; omega
              have ht : List.ofFn (fun i : Fin t => (u₀ i.succ).val + 1) = List.replicate t 1 := by
                apply List.ext_getElem
                · simp
                · intro i h1 h2; dsimp only [u₀]; simp
              rw [h0, ht]
            refine ⟨?_, ?_⟩
            · rw [Fin.sum_univ_succ]
              have h0 : (u₀ 0).val + 1 = S - t := by dsimp only [u₀]; simp; omega
              have hrest : ∑ i : Fin t, ((u₀ i.succ).val + 1) = t := by
                have : ∀ i : Fin t, (u₀ i.succ).val + 1 = 1 := fun i => by dsimp only [u₀]; simp
                simp [this]
              rw [h0, hrest]; omega
            · rw [hofFn]
              refine ⟨by simp, by simp; omega, by simp⟩
        rw [Finset.sum_const, hcard1, one_smul]
      · simp only [hS, ↓reduceIte]
        refine Finset.sum_eq_zero fun u hu => ?_
        exfalso
        rcases Finset.mem_filter.mp hu with ⟨_, hsum, _, hhd, _⟩
        have hofFn : List.ofFn (fun i : Fin (t + 1) => (u i).val + 1) =
            ((u 0).val + 1) :: List.ofFn (fun i : Fin t => (u i.succ).val + 1) := List.ofFn_succ
        rw [hofFn, List.headD_cons] at hhd
        rw [Fin.sum_univ_succ] at hsum
        have hrest : t ≤ ∑ i : Fin t, ((u i.succ).val + 1) := by
          calc t = ∑ _i : Fin t, 1 := by simp
            _ ≤ ∑ i : Fin t, ((u i.succ).val + 1) := Finset.sum_le_sum fun _ _ => by omega
        omega
    rw [Finset.sum_congr rfl fun S _ => hslice S]
    by_cases hL : L ≤ a₀ + t
    · simp only [hL, ↓reduceIte]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSlt : S < L := Finset.mem_range.mp hS
      simp [show ¬ (a₀ + t ≤ S) by omega]
    · simp only [hL, ↓reduceIte]
      have hgeom : ∀ k : ℕ, ∑ S ∈ Finset.range (a₀ + t + k), (if a₀ + t ≤ S then (1 / 2 : ℝ) ^ S else 0) =
          (1 / 2 : ℝ) ^ (a₀ - 1 + t) - (1 / 2 : ℝ) ^ (a₀ - 1 + t + k) := by
        intro k; induction k with
        | zero =>
          simp only [add_zero, sub_self]
          refine Finset.sum_eq_zero fun S hS => ?_
          have := Finset.mem_range.mp hS
          simp [show ¬ (a₀ + t ≤ S) by omega]
        | succ k ih =>
          rw [show a₀ + t + (k + 1) = (a₀ + t + k) + 1 by omega, Finset.sum_range_succ, ih]
          simp only [show a₀ + t ≤ a₀ + t + k by omega, ↓reduceIte]
          have h1 : a₀ + t + k = (a₀ - 1 + t + k) + 1 := by omega
          have h2 : a₀ - 1 + t + (k + 1) = (a₀ - 1 + t + k) + 1 := by omega
          rw [h1, h2, pow_succ]; ring
      have hEq : L = a₀ + t + (L - (a₀ + t)) := by omega
      have hEq2 : a₀ - 1 + t + (L - (a₀ + t)) = L - 1 := by omega
      conv_lhs => rw [hEq]
      rw [hgeom, hEq2]
  apply le_antisymm
  · unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    rw [htrunc L]
    split_ifs
    · positivity
    · linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (L - 1) by positivity]
  · by_contra hlt
    push Not at hlt
    set ε : ℝ := (1 / 2 : ℝ) ^ (a₀ - 1 + t) - syrTupleLaw (t + 1) (hasSyrPat t a₀)
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have ht0 : Filter.Tendsto (fun L : ℕ => (1 / 2 : ℝ) ^ (L - 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_sub_atTop_nat 1)
    obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (ht0.eventually (gt_mem_nhds hε))
    set L := max L₀ (a₀ + t + 1)
    have hL_bd : (1 / 2 : ℝ) ^ (L - 1) < ε := hL₀ L (le_max_left _ _)
    have hge := (syrTupleLaw_sub_trunc_le_ev (t + 1) (hasSyrPat t a₀) L).1
    have hnot : ¬ (L ≤ a₀ + t) := by omega
    rw [htrunc L] at hge
    simp only [hnot, ↓reduceIte] at hge
    dsimp only [ε] at hL_bd
    linarith

/-- **Short-Block Multi-Tuple Pushforward (`syr_short_block_pushforward`)**:
sums `syr_single_tuple_pushforward` over all length-`W` positive tuples with sum `≤ S_cap`
and bounds the `S > S_cap` tail via `tv_base_dyadicOddMod3` + `syrSumLaw_tail_four_thirds`. -/
private lemma syr_short_block_pushforward
    {W S_cap m₀ X : ℕ} (hW : 1 ≤ W) (_hWS : W ≤ S_cap)
    (hlogX : 400 ≤ Real.log (X : ℝ))
    (hW_le : W ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊)
    (hm₀_le : m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊)
    (hX_cap : 8 * 3 ^ (m₀ + W) * 2 ^ S_cap ≤ X)
    (Z₀ : ZMod (3 ^ m₀)) (P : List ℕ → Prop) (E_out : ℕ → Prop)
    {p_out ε_out : ℝ} (hp0 : 0 ≤ p_out) (hp1 : p_out ≤ 1) (hε0 : 0 ≤ ε_out)
    (hnext : ∀ S ∈ Finset.Icc W S_cap, ∀ Z_out : ZMod (3 ^ (W + m₀)),
      |probDyadicOddMod3 ⌊targetScale W S X⌋₊ (W + m₀) Z_out E_out - p_out| ≤ ε_out) :
    |probDyadicOddMod3 X m₀ Z₀ (fun N => P (syracuseVals W N) ∧ E_out (syracuseIter W N)) -
      syrTupleLaw W P * p_out| ≤
      ε_out + 80 * ((S_cap + 1 : ℕ) : ℝ) ^ W * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (X : ℝ) +
        2 * (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) + 34 * (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 1 ≤ X := by
      have h1 : 1 ≤ 3 ^ (m₀ + W) := Nat.one_le_pow _ 3 (by decide)
      have h2 : 1 ≤ 2 ^ S_cap := Nat.one_le_two_pow
      nlinarith
    exact_mod_cast this
  -- Split `{P ∧ E_out}` into `sum ≤ S_cap` (disjoint union over tuples) + `sum > S_cap` (tail)!
  let goodTuples : Finset (Fin W → Fin S_cap) :=
    (Finset.univ : Finset (Fin W → Fin S_cap)).filter
      (fun u => (∑ i : Fin W, ((u i).val + 1)) ≤ S_cap ∧
        P (List.ofFn (fun i : Fin W => (u i).val + 1)))
  have hcard_good : goodTuples.card ≤ S_cap ^ W := by
    calc goodTuples.card ≤ (Finset.univ : Finset (Fin W → Fin S_cap)).card := Finset.card_filter_le _ _
      _ = S_cap ^ W := by simp
  -- Exact decomposition on `dyadicOddMod3 X m₀ Z₀` for `sum ≤ S_cap`!
  have hmain_sum :
      probDyadicOddMod3 X m₀ Z₀
        (fun N => (syracuseVals W N).sum ≤ S_cap ∧ P (syracuseVals W N) ∧ E_out (syracuseIter W N)) =
      ∑ u ∈ goodTuples,
        probDyadicOddMod3 X m₀ Z₀
          (fun N => syracuseVals W N = List.ofFn (fun i : Fin W => (u i).val + 1) ∧ E_out (syracuseIter W N)) := by
    unfold probDyadicOddMod3
    rw [← Finset.sum_div]
    congr 1; rw [← Nat.cast_sum]; congr 1
    have hbi : (dyadicOddMod3 X m₀ Z₀).filter
          (fun N => (syracuseVals W N).sum ≤ S_cap ∧ P (syracuseVals W N) ∧ E_out (syracuseIter W N)) =
        goodTuples.biUnion (fun u => (dyadicOddMod3 X m₀ Z₀).filter
          (fun N => syracuseVals W N = List.ofFn (fun i : Fin W => (u i).val + 1) ∧ E_out (syracuseIter W N))) := by
      ext N
      simp only [Finset.mem_filter, Finset.mem_biUnion, goodTuples, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hNd, hsum, hP, hE⟩
        have hodd : Odd N := (Finset.mem_filter.mp hNd).2.1
        have hpos := syracuseVals_pos_of_odd (k := W) hodd
        have hlen := syracuseVals_length W N
        have hlt_S : ∀ i : Fin W, (syracuseVals W N)[i.val]'(by omega) - 1 < S_cap := by
          intro i
          have hmem : (syracuseVals W N)[i.val]'(by omega) ∈ syracuseVals W N := List.getElem_mem _
          have hge1 : 1 ≤ (syracuseVals W N)[i.val]'(by omega) := hpos _ hmem
          have hle_sum : (syracuseVals W N)[i.val]'(by omega) ≤ (syracuseVals W N).sum := by
            have haux : ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length), l[k] ≤ l.sum := by
              intro l; induction l with
              | nil => intro k hk; simp at hk
              | cons a r ih =>
                intro k hk; cases k with
                | zero => simp
                | succ k => simp only [List.getElem_cons_succ, List.sum_cons]; have := ih k (by simp at hk; omega); omega
            exact haux _ _ _
          omega
        let u : Fin W → Fin S_cap := fun i => ⟨(syracuseVals W N)[i.val]'(by omega) - 1, hlt_S i⟩
        have hu_ofFn : List.ofFn (fun i : Fin W => (u i).val + 1) = syracuseVals W N := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i h1 h2
            simp only [List.getElem_ofFn, u]
            have hge1 : 1 ≤ (syracuseVals W N)[i]'h2 := hpos _ (List.getElem_mem h2)
            omega
        have hu_sum : (∑ i : Fin W, ((u i).val + 1)) = (syracuseVals W N).sum := by
          have h1 : ∀ (m : ℕ) (f : Fin m → ℕ), (List.ofFn f).sum = ∑ i : Fin m, f i := by
            intro m; induction m with
            | zero => intro _; simp
            | succ m ih => intro f; rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
          rw [← h1, hu_ofFn]
        refine ⟨u, ⟨by omega, by rwa [hu_ofFn]⟩, hNd, hu_ofFn.symm, hE⟩
      · rintro ⟨u, ⟨hu_sum, hu_P⟩, hNd, hvals, hE⟩
        have hsum_eq : (syracuseVals W N).sum = ∑ i : Fin W, ((u i).val + 1) := by
          rw [hvals]
          have h1 : ∀ (m : ℕ) (f : Fin m → ℕ), (List.ofFn f).sum = ∑ i : Fin m, f i := by
            intro m; induction m with
            | zero => intro _; simp
            | succ m ih => intro f; rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
          exact h1 W _
        exact ⟨hNd, by omega, by rwa [hvals], hE⟩
    have hdisj : Set.PairwiseDisjoint (goodTuples : Set (Fin W → Fin S_cap))
        (fun u => (dyadicOddMod3 X m₀ Z₀).filter
          (fun N => syracuseVals W N = List.ofFn (fun i : Fin W => (u i).val + 1) ∧ E_out (syracuseIter W N))) := by
      intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro N h1 h2
      simp only [Finset.mem_filter] at h1 h2
      have hof : List.ofFn (fun i : Fin W => (u₁ i).val + 1) = List.ofFn (fun i : Fin W => (u₂ i).val + 1) := by
        rw [← h1.2.1, h2.2.1]
      apply hne
      funext i; apply Fin.ext
      have := congrArg (fun l : List ℕ => l[i.val]?) hof
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fin.eta] at this
      injection this with hEq; omega
    trans (goodTuples.biUnion (fun u => (dyadicOddMod3 X m₀ Z₀).filter
        (fun N => syracuseVals W N = List.ofFn (fun i : Fin W => (u i).val + 1) ∧ E_out (syracuseIter W N)))).card
    · exact congrArg Finset.card (by rw [← hbi]; ext N; simp only [Finset.mem_filter])
    · rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun u _ => congrArg Finset.card (by ext N; simp only [Finset.mem_filter])
  -- Exact sum of `(1/2)^(sum u)` over `goodTuples` equals `syrTupleLawTrunc W P (S_cap + 1)`!
  have htrunc_eq :
      ∑ u ∈ goodTuples, (1 / 2 : ℝ) ^ (∑ i : Fin W, ((u i).val + 1)) =
        syrTupleLawTrunc W P (S_cap + 1) := by
    unfold syrTupleLawTrunc
    simp only [show W ≠ 0 by omega, ↓reduceIte]
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (S_cap + 1))
      (g := fun u : Fin W → Fin S_cap => ∑ i : Fin W, ((u i).val + 1))
      (fun u hu => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hu).2.1; omega))]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hS_le : S ≤ S_cap := by have := Finset.mem_range.mp hS; omega
    have hwt : ∀ u ∈ goodTuples.filter (fun u => (∑ i : Fin W, ((u i).val + 1)) = S),
        (1 / 2 : ℝ) ^ (∑ i : Fin W, ((u i).val + 1)) = (1 / 2 : ℝ) ^ S := by
      intro u hu; rw [(Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl hwt, Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    refine Finset.card_bij (fun (u : Fin W → Fin S_cap) hu =>
      fun i : Fin W => ⟨(u i).val, by
        have hsum : (∑ k : Fin W, ((u k).val + 1)) = S := (Finset.mem_filter.mp hu).2
        have hle : (u i).val + 1 ≤ ∑ k : Fin W, ((u k).val + 1) :=
          Finset.single_le_sum (f := fun k : Fin W => (u k).val + 1)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega⟩) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, goodTuples, Finset.mem_univ, true_and] at hu ⊢
      exact ⟨hu.2, hu.1.2⟩
    · intro u₁ _ u₂ _ hEq
      funext i; apply Fin.ext
      exact congrArg (Fin.val (n := S)) (congrFun hEq i)
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      let u : Fin W → Fin S_cap := fun i => ⟨(v i).val, lt_of_lt_of_le (v i).isLt hS_le⟩
      refine ⟨u, ?_, ?_⟩
      · simp only [Finset.mem_filter, goodTuples, Finset.mem_univ, true_and]
        exact ⟨⟨by dsimp only [u]; omega, hv.2⟩, hv.1⟩
      · funext i; apply Fin.ext; rfl
  -- Per-tuple approximation via `syr_single_tuple_pushforward` + `hnext`!
  have hper : ∀ u ∈ goodTuples,
      |probDyadicOddMod3 X m₀ Z₀
          (fun N => syracuseVals W N = List.ofFn (fun i : Fin W => (u i).val + 1) ∧ E_out (syracuseIter W N)) -
        (1 / 2 : ℝ) ^ (∑ i : Fin W, ((u i).val + 1)) * p_out| ≤
        (1 / 2 : ℝ) ^ (∑ i : Fin W, ((u i).val + 1)) * ε_out +
          80 * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (X : ℝ) := by
    intro u hu
    set as := List.ofFn (fun i : Fin W => (u i).val + 1)
    have hlen : as.length = W := List.length_ofFn
    have hpos : ∀ a ∈ as, 1 ≤ a := by
      intro a ha; rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩; omega
    have hsum_eq : as.sum = ∑ i : Fin W, ((u i).val + 1) := by
      have h1 : ∀ (m : ℕ) (f : Fin m → ℕ), (List.ofFn f).sum = ∑ i : Fin m, f i := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ih => intro f; rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]
      exact h1 W _
    have hsum_le : as.sum ≤ S_cap := by rw [hsum_eq]; exact (Finset.mem_filter.mp hu).2.1
    have hsum_ge : W ≤ as.sum := by
      rw [hsum_eq]; calc W = ∑ _i : Fin W, 1 := by simp
        _ ≤ ∑ i : Fin W, ((u i).val + 1) := Finset.sum_le_sum fun _ _ => by omega
    have hX_as : 8 * 3 ^ (m₀ + W) * 2 ^ as.sum ≤ X := by
      have hpow : 2 ^ as.sum ≤ 2 ^ S_cap := Nat.pow_le_pow_right (by decide) hsum_le
      exact le_trans (Nat.mul_le_mul_left _ hpow) hX_cap
    obtain ⟨Z_out, hpf⟩ := syr_single_tuple_pushforward hW hlen hpos hX_as Z₀ E_out
    have hnxt := hnext as.sum (Finset.mem_Icc.mpr ⟨hsum_ge, hsum_le⟩) Z_out
    rw [← hsum_eq]
    have htri := abs_sub_le
      (probDyadicOddMod3 X m₀ Z₀ (fun N => syracuseVals W N = as ∧ E_out (syracuseIter W N)))
      ((1 / 2 : ℝ) ^ as.sum * probDyadicOddMod3 ⌊targetScale W as.sum X⌋₊ (W + m₀) Z_out E_out)
      ((1 / 2 : ℝ) ^ as.sum * p_out)
    have hmul : |(1 / 2 : ℝ) ^ as.sum * probDyadicOddMod3 ⌊targetScale W as.sum X⌋₊ (W + m₀) Z_out E_out -
        (1 / 2 : ℝ) ^ as.sum * p_out| ≤ (1 / 2 : ℝ) ^ as.sum * ε_out := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hnxt (by positivity)
    linarith only [htri, hpf, hmul]
  -- Sum over `goodTuples`!
  have hmain_err :
      |probDyadicOddMod3 X m₀ Z₀
          (fun N => (syracuseVals W N).sum ≤ S_cap ∧ P (syracuseVals W N) ∧ E_out (syracuseIter W N)) -
        syrTupleLawTrunc W P (S_cap + 1) * p_out| ≤
        ε_out + 80 * ((S_cap + 1 : ℕ) : ℝ) ^ W * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (X : ℝ) := by
    rw [hmain_sum, ← htrunc_eq, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ u ∈ goodTuples,
            (probDyadicOddMod3 X m₀ Z₀
                (fun N => syracuseVals W N = List.ofFn (fun i : Fin W => (u i).val + 1) ∧ E_out (syracuseIter W N)) -
              (1 / 2 : ℝ) ^ (∑ i : Fin W, ((u i).val + 1)) * p_out)|
        ≤ ∑ u ∈ goodTuples,
            |probDyadicOddMod3 X m₀ Z₀
                (fun N => syracuseVals W N = List.ofFn (fun i : Fin W => (u i).val + 1) ∧ E_out (syracuseIter W N)) -
              (1 / 2 : ℝ) ^ (∑ i : Fin W, ((u i).val + 1)) * p_out| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ goodTuples, ((1 / 2 : ℝ) ^ (∑ i : Fin W, ((u i).val + 1)) * ε_out +
              80 * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (X : ℝ)) := Finset.sum_le_sum hper
      _ = syrTupleLawTrunc W P (S_cap + 1) * ε_out +
            (goodTuples.card : ℝ) * (80 * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (X : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, htrunc_eq, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * ε_out + ((S_cap + 1 : ℕ) : ℝ) ^ W * (80 * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (X : ℝ)) := by
          have htr1 : syrTupleLawTrunc W P (S_cap + 1) ≤ 1 := by
            have := (syrTupleLaw_sub_trunc_le_ev W P (S_cap + 1)).1
            linarith [syrTupleLaw_le_one W P]
          have hcardR : (goodTuples.card : ℝ) ≤ ((S_cap + 1 : ℕ) : ℝ) ^ W := by
            have h1 : (goodTuples.card : ℝ) ≤ (S_cap : ℝ) ^ W := by exact_mod_cast hcard_good
            have h2 : (S_cap : ℝ) ^ W ≤ ((S_cap + 1 : ℕ) : ℝ) ^ W :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show S_cap ≤ S_cap + 1 by omega)) W
            exact le_trans h1 h2
          exact add_le_add (mul_le_mul_of_nonneg_right htr1 hε0)
            (mul_le_mul_of_nonneg_right hcardR (by positivity))
      _ = ε_out + 80 * ((S_cap + 1 : ℕ) : ℝ) ^ W * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (X : ℝ) := by ring
  -- Bound the tail `sum > S_cap` on both empirical and model sides!
  have hemp_tail :
      |probDyadicOddMod3 X m₀ Z₀ (fun N => P (syracuseVals W N) ∧ E_out (syracuseIter W N)) -
        probDyadicOddMod3 X m₀ Z₀
          (fun N => (syracuseVals W N).sum ≤ S_cap ∧ P (syracuseVals W N) ∧ E_out (syracuseIter W N))| ≤
        (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) + 34 * (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
    have hge_sub : probDyadicOddMod3 X m₀ Z₀
        (fun N => (syracuseVals W N).sum ≤ S_cap ∧ P (syracuseVals W N) ∧ E_out (syracuseIter W N)) ≤
        probDyadicOddMod3 X m₀ Z₀ (fun N => P (syracuseVals W N) ∧ E_out (syracuseIter W N)) :=
      probDyadicOddMod3_mono X m₀ Z₀ fun _ _ h => h.2
    have hdiff_le : probDyadicOddMod3 X m₀ Z₀ (fun N => P (syracuseVals W N) ∧ E_out (syracuseIter W N)) -
        probDyadicOddMod3 X m₀ Z₀
          (fun N => (syracuseVals W N).sum ≤ S_cap ∧ P (syracuseVals W N) ∧ E_out (syracuseIter W N)) ≤
        probDyadicOddMod3 X m₀ Z₀ (fun N => S_cap < (syracuseVals W N).sum) := by
      unfold probDyadicOddMod3
      rw [sub_le_iff_le_add, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← Nat.cast_add]
      refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      by_cases hle : (syracuseVals W N).sum ≤ S_cap
      · exact Or.inr ⟨hN.1, hle, hN.2⟩
      · exact Or.inl ⟨hN.1, by omega⟩
    have hbase := tv_base_dyadicOddMod3 hlogX hW_le hm₀_le Z₀ (fun S => S_cap < S)
    have htail_law := syrSumLaw_tail_four_thirds hW S_cap
    rw [abs_of_nonneg (by linarith)]
    have hbase_hi := (abs_le.mp hbase).2
    linarith only [hdiff_le, hbase_hi, htail_law]
  have hmod_tail : |(syrTupleLaw W P - syrTupleLawTrunc W P (S_cap + 1)) * p_out| ≤
      (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) := by
    obtain ⟨h0, h1⟩ := syrTupleLaw_sub_trunc_le_ev W P (S_cap + 1)
    have h2 := one_sub_sum_syrSumProb_le_four_thirds hW S_cap
    rw [abs_mul, abs_of_nonneg h0, abs_of_nonneg hp0]
    calc (syrTupleLaw W P - syrTupleLawTrunc W P (S_cap + 1)) * p_out
        ≤ (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) * 1 :=
          mul_le_mul (le_trans h1 h2) hp1 hp0 (by positivity)
      _ = (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) := mul_one _
  have htri1 := abs_sub_le
    (probDyadicOddMod3 X m₀ Z₀ (fun N => P (syracuseVals W N) ∧ E_out (syracuseIter W N)))
    (probDyadicOddMod3 X m₀ Z₀
      (fun N => (syracuseVals W N).sum ≤ S_cap ∧ P (syracuseVals W N) ∧ E_out (syracuseIter W N)))
    (syrTupleLaw W P * p_out)
  have htri2 := abs_sub_le
    (probDyadicOddMod3 X m₀ Z₀
      (fun N => (syracuseVals W N).sum ≤ S_cap ∧ P (syracuseVals W N) ∧ E_out (syracuseIter W N)))
    (syrTupleLawTrunc W P (S_cap + 1) * p_out)
    (syrTupleLaw W P * p_out)
  have hmod_tail' : |syrTupleLawTrunc W P (S_cap + 1) * p_out - syrTupleLaw W P * p_out| ≤
      (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) := by
    rw [show syrTupleLawTrunc W P (S_cap + 1) * p_out - syrTupleLaw W P * p_out =
        -((syrTupleLaw W P - syrTupleLawTrunc W P (S_cap + 1)) * p_out) by ring, abs_neg]
    exact hmod_tail
  linarith only [htri1, htri2, hemp_tail, hmain_err, hmod_tail']

/-- **Short/Medium Free-Gap Pushforward (`syr_short_gap_pushforward`)**:
one-shot two-sided pushforward across any free gap `g` with `1 ≤ m₁ ≤ g ≤ ⌊(1/5) log X / log 2⌋₊`
and `m₀^2 ≤ 100 * g` via `syr_pushforward_dyadicOddMod3_two_sided` + `sum_osc3_two_tier_decoupled`. -/
private lemma syr_short_gap_pushforward (A : ℕ) :
    ∃ C_osc : ℝ, 0 < C_osc ∧
      ∀ {g m₀ m₁ S_max X : ℕ}, 1 ≤ m₁ → m₁ ≤ g → m₀ ^ 2 ≤ 100 * g → g ≤ S_max →
        400 ≤ Real.log (X : ℝ) →
        g ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        8 * 3 ^ m₀ * 2 ^ S_max ≤ X →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) {p_out ε_out : ℝ},
          0 ≤ p_out → p_out ≤ 1 → 0 ≤ ε_out →
          (∀ S₀ ∈ Finset.Icc g S_max, ∀ Z₁ : ZMod (3 ^ m₁),
            |probDyadicOddMod3 ⌊targetScale g S₀ X⌋₊ m₁ Z₁ E_out - p_out| ≤ ε_out) →
          |probDyadicOddMod3 X m₀ Z₀ (fun N => E_out (syracuseIter g N)) - p_out| ≤
            ε_out + 2 * C_osc * ((g : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) +
              48 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ) +
              2 * (2 : ℝ) ^ g * (3 / 4 : ℝ) ^ (S_max + 1) + 34 * (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
  obtain ⟨C_osc, hCosc_pos, hosc⟩ := sum_osc3_two_tier_decoupled A
  refine ⟨C_osc, hCosc_pos, ?_⟩
  intro g m₀ m₁ S_max X hm₁ hm₁g hm₀_sq hgS hlogX hg_le hm₀_le hX_cap Z₀ E_out p_out ε_out hp0 hp1 hε0 hnext
  have hg1 : 1 ≤ g := le_trans hm₁ hm₁g
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have : 1 ≤ X := by
      have h1 : 1 ≤ 3 ^ m₀ := Nat.one_le_pow _ 3 (by decide)
      have h2 : 1 ≤ 2 ^ S_max := Nat.one_le_two_pow
      nlinarith
    exact_mod_cast this
  -- Partition `E_out (S^g N)` by `S₀ = (syracuseVals g N).sum ≤ S_max` vs `> S_max`!
  have hmain_sum :
      probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum ≤ S_max ∧ E_out (syracuseIter g N)) =
        ∑ S₀ ∈ Finset.Icc g S_max,
          probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum = S₀ ∧ E_out (syracuseIter g N)) := by
    unfold probDyadicOddMod3
    rw [← Finset.sum_div]; congr 1; rw [← Nat.cast_sum]; congr 1
    have hbi : (dyadicOddMod3 X m₀ Z₀).filter
          (fun N => (syracuseVals g N).sum ≤ S_max ∧ E_out (syracuseIter g N)) =
        (Finset.Icc g S_max).biUnion (fun S₀ => (dyadicOddMod3 X m₀ Z₀).filter
          (fun N => (syracuseVals g N).sum = S₀ ∧ E_out (syracuseIter g N))) := by
      ext N; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
      constructor
      · rintro ⟨hNd, hle, hE⟩
        have hodd : Odd N := (Finset.mem_filter.mp hNd).2.1
        have hpos := syracuseVals_pos_of_odd (k := g) hodd
        have hge_g : g ≤ (syracuseVals g N).sum := by
          have haux : ∀ l : List ℕ, (∀ a ∈ l, 1 ≤ a) → l.length ≤ l.sum := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a r ih => intro hp; simp only [List.length_cons, List.sum_cons]; have := hp a (by simp); have := ih (fun b hb => hp b (by simp [hb])); omega
          have hlen := syracuseVals_length g N
          have h1 := haux (syracuseVals g N) hpos
          omega
        exact ⟨(syracuseVals g N).sum, ⟨hge_g, hle⟩, hNd, rfl, hE⟩
      · rintro ⟨S₀, ⟨_, hle⟩, hNd, rfl, hE⟩; exact ⟨hNd, hle, hE⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc g S_max : Set ℕ)
        (fun S₀ => (dyadicOddMod3 X m₀ Z₀).filter
          (fun N => (syracuseVals g N).sum = S₀ ∧ E_out (syracuseIter g N))) := by
      intro s₁ _ s₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro N h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    trans ((Finset.Icc g S_max).biUnion (fun S₀ => (dyadicOddMod3 X m₀ Z₀).filter
        (fun N => (syracuseVals g N).sum = S₀ ∧ E_out (syracuseIter g N)))).card
    · exact congrArg Finset.card (by rw [← hbi]; ext N; simp only [Finset.mem_filter])
    · rw [Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun S₀ _ => congrArg Finset.card (by ext N; simp only [Finset.mem_filter])
  -- Per-`S₀` bound via `syr_pushforward_dyadicOddMod3_two_sided`!
  have hper : ∀ S₀ ∈ Finset.Icc g S_max,
      |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum = S₀ ∧ E_out (syracuseIter g N)) -
        syrSumProb g S₀ * p_out| ≤
        2 * osc3 m₁ (g + m₀) (le_trans hm₁g (Nat.le_add_right g m₀)) (syrSumWeightLifted g (g + m₀) S₀) +
        48 * syrSumProb g S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ) +
        syrSumProb g S₀ * ε_out := by
    intro S₀ hS₀
    have hS0_le : S₀ ≤ S_max := (Finset.mem_Icc.mp hS₀).2
    have hX_S0 : 8 * 3 ^ m₀ * 2 ^ S₀ ≤ X := by
      have hpow : 2 ^ S₀ ≤ 2 ^ S_max := Nat.pow_le_pow_right (by decide) hS0_le
      exact le_trans (Nat.mul_le_mul_left _ hpow) hX_cap
    have hpf := syr_pushforward_dyadicOddMod3_two_sided hm₁ hm₁g hX_S0 Z₀ E_out
    set q : ZMod (3 ^ m₁) → ℝ := projPush3 m₁ g hm₁g (syrSumWeight g S₀)
    have hq_nn : ∀ Z₁, 0 ≤ q Z₁ := fun Z₁ => Finset.sum_nonneg fun _ _ => syrSumWeight_nonneg g S₀ _
    have hq_sum : ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ = syrSumProb g S₀ := by
      dsimp only [q]; unfold projPush3
      rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := projThreePow m₁ g hm₁g) (f := syrSumWeight g S₀) (fun _ _ => Finset.mem_univ _)]
      exact sum_syrSumWeight_eq_syrSumProb g S₀
    have hq_next : |∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 ⌊targetScale g S₀ X⌋₊ m₁ Z₁ E_out -
        syrSumProb g S₀ * p_out| ≤ syrSumProb g S₀ * ε_out := by
      calc |∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 ⌊targetScale g S₀ X⌋₊ m₁ Z₁ E_out -
            syrSumProb g S₀ * p_out|
          = |∑ Z₁ : ZMod (3 ^ m₁), (q Z₁ * probDyadicOddMod3 ⌊targetScale g S₀ X⌋₊ m₁ Z₁ E_out - q Z₁ * p_out)| := by
            rw [← hq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        _ ≤ ∑ Z₁ : ZMod (3 ^ m₁), |q Z₁ * probDyadicOddMod3 ⌊targetScale g S₀ X⌋₊ m₁ Z₁ E_out - q Z₁ * p_out| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * ε_out := by
            refine Finset.sum_le_sum fun Z₁ _ => ?_
            rw [← mul_sub, abs_mul, abs_of_nonneg (hq_nn Z₁)]
            exact mul_le_mul_of_nonneg_left (hnext S₀ hS₀ Z₁) (hq_nn Z₁)
        _ = syrSumProb g S₀ * ε_out := by rw [← Finset.sum_mul, hq_sum]
    have h2pow : ((2 ^ S₀ : ℕ) : ℝ) ≤ ((2 ^ S_max : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hS0_le
    have h48 : 48 * syrSumProb g S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S₀ : ℕ) : ℝ) / (X : ℝ) ≤
        48 * syrSumProb g S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2pow (mul_nonneg (mul_nonneg (by norm_num) (syrSumProb_nonneg g S₀)) (Nat.cast_nonneg _)))
        (le_of_lt hX_pos)
    have htri := abs_sub_le
      (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum = S₀ ∧ E_out (syracuseIter g N)))
      (∑ Z₁ : ZMod (3 ^ m₁), q Z₁ * probDyadicOddMod3 ⌊targetScale g S₀ X⌋₊ m₁ Z₁ E_out)
      (syrSumProb g S₀ * p_out)
    linarith only [htri, hpf, hq_next, h48]
  -- Sum over `S₀ ∈ Icc g S_max`!
  have hsum_prob_eq : ∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀ = ∑ S₀ ∈ Finset.range (S_max + 1), syrSumProb g S₀ := by
    refine Finset.sum_subset (fun S₀ hS₀ => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hS₀).2; omega)) ?_
    intro S₀ hS₀ hnot
    have hlt : S₀ < g := by
      have h1 := Finset.mem_range.mp hS₀
      rw [Finset.mem_Icc] at hnot; omega
    unfold syrSumProb; simp [hlt, show g ≠ 0 by omega]
  have hsum_prob_le1 : ∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀ ≤ 1 := by
    rw [hsum_prob_eq]; exact sum_syrSumProb_le_one g (S_max + 1)
  have hmain_err :
      |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum ≤ S_max ∧ E_out (syracuseIter g N)) -
        (∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀) * p_out| ≤
        ε_out + 2 * C_osc * ((g : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) +
          48 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ) := by
    rw [hmain_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |∑ S₀ ∈ Finset.Icc g S_max,
            (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum = S₀ ∧ E_out (syracuseIter g N)) -
              syrSumProb g S₀ * p_out)|
        ≤ ∑ S₀ ∈ Finset.Icc g S_max,
            |probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum = S₀ ∧ E_out (syracuseIter g N)) -
              syrSumProb g S₀ * p_out| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S₀ ∈ Finset.Icc g S_max,
            (2 * osc3 m₁ (g + m₀) (le_trans hm₁g (Nat.le_add_right g m₀)) (syrSumWeightLifted g (g + m₀) S₀) +
              48 * syrSumProb g S₀ * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ) +
              syrSumProb g S₀ * ε_out) := Finset.sum_le_sum hper
      _ = 2 * (∑ S₀ ∈ Finset.Icc g S_max,
              osc3 m₁ (g + m₀) (le_trans hm₁g (Nat.le_add_right g m₀)) (syrSumWeightLifted g (g + m₀) S₀)) +
          (∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀) *
            (48 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ)) +
          (∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀) * ε_out := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
          congr 1; congr 1
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (C_osc * ((g : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ)))) +
          1 * (48 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ)) + 1 * ε_out := by
          have hosc_sub : ∑ S₀ ∈ Finset.Icc g S_max,
              osc3 m₁ (g + m₀) (le_trans hm₁g (Nat.le_add_right g m₀)) (syrSumWeightLifted g (g + m₀) S₀) ≤
              C_osc * ((g : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) :=
            le_trans
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun S₀ hS₀ => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hS₀).2; omega))
                (fun _ _ _ => osc3_nonneg _ _))
              (hosc g m₀ m₁ (S_max + 1) hm₁ hm₁g hm₀_sq)
          exact add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hosc_sub (by norm_num))
            (mul_le_mul_of_nonneg_right hsum_prob_le1 (by positivity)))
            (mul_le_mul_of_nonneg_right hsum_prob_le1 hε0)
      _ = ε_out + 2 * C_osc * ((g : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) +
            48 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ) := by ring
  -- Tail `S₀ > S_max` on empirical and model sides!
  have hemp_tail :
      |probDyadicOddMod3 X m₀ Z₀ (fun N => E_out (syracuseIter g N)) -
        probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum ≤ S_max ∧ E_out (syracuseIter g N))| ≤
        (2 : ℝ) ^ g * (3 / 4 : ℝ) ^ (S_max + 1) + 34 * (X : ℝ) ^ (-(1 / 100 : ℝ)) := by
    have hge_sub : probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum ≤ S_max ∧ E_out (syracuseIter g N)) ≤
        probDyadicOddMod3 X m₀ Z₀ (fun N => E_out (syracuseIter g N)) :=
      probDyadicOddMod3_mono X m₀ Z₀ fun _ _ h => h.2
    have hdiff_le : probDyadicOddMod3 X m₀ Z₀ (fun N => E_out (syracuseIter g N)) -
        probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum ≤ S_max ∧ E_out (syracuseIter g N)) ≤
        probDyadicOddMod3 X m₀ Z₀ (fun N => S_max < (syracuseVals g N).sum) := by
      unfold probDyadicOddMod3; rw [sub_le_iff_le_add, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      rw [← Nat.cast_add]
      refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
      intro N hN; simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      by_cases hle : (syracuseVals g N).sum ≤ S_max
      · exact Or.inr ⟨hN.1, hle, hN.2⟩
      · exact Or.inl ⟨hN.1, by omega⟩
    have hbase := tv_base_dyadicOddMod3 hlogX hg_le hm₀_le Z₀ (fun S => S_max < S)
    have htail_law := syrSumLaw_tail_four_thirds hg1 S_max
    rw [abs_of_nonneg (by linarith)]
    linarith only [hdiff_le, (abs_le.mp hbase).2, htail_law]
  have hmod_tail : |(∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀) * p_out - p_out| ≤
      (2 : ℝ) ^ g * (3 / 4 : ℝ) ^ (S_max + 1) := by
    rw [show (∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀) * p_out - p_out =
        -((1 - ∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀) * p_out) by ring,
      abs_neg, abs_mul, abs_of_nonneg (by linarith [hsum_prob_le1]), abs_of_nonneg hp0, hsum_prob_eq]
    have h2 := one_sub_sum_syrSumProb_le_four_thirds hg1 S_max
    calc (1 - ∑ S₀ ∈ Finset.range (S_max + 1), syrSumProb g S₀) * p_out
        ≤ (2 : ℝ) ^ g * (3 / 4 : ℝ) ^ (S_max + 1) * 1 := mul_le_mul h2 hp1 hp0 (by positivity)
      _ = (2 : ℝ) ^ g * (3 / 4 : ℝ) ^ (S_max + 1) := mul_one _
  have htri1 := abs_sub_le
    (probDyadicOddMod3 X m₀ Z₀ (fun N => E_out (syracuseIter g N)))
    (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum ≤ S_max ∧ E_out (syracuseIter g N)))
    p_out
  have htri2 := abs_sub_le
    (probDyadicOddMod3 X m₀ Z₀ (fun N => (syracuseVals g N).sum ≤ S_max ∧ E_out (syracuseIter g N)))
    ((∑ S₀ ∈ Finset.Icc g S_max, syrSumProb g S₀) * p_out)
    p_out
  linarith only [htri1, htri2, hemp_tail, hmain_err, hmod_tail]

/-- Exact alternating binomial prefix sum (3-line Pascal telescope):
for `m ≥ 1` and `M ≥ 1`, `∑ s ∈ range M, (-1)^s * C(m, s) = (-1)^(M - 1) * C(m - 1, M - 1)`. -/
private lemma alt_choose_prefix_sum {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) :
    ∑ s ∈ Finset.range M, (-1 : ℝ) ^ s * ((Nat.choose m s : ℕ) : ℝ) =
      (-1 : ℝ) ^ (M - 1) * ((Nat.choose (m - 1) (M - 1) : ℕ) : ℝ) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  simp only [Nat.succ_sub_one]
  clear hm hM
  induction M' with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hch : Nat.choose (m' + 1) (k + 1) = Nat.choose m' k + Nat.choose m' (k + 1) :=
      Nat.choose_succ_succ m' k
    rw [hch, Nat.cast_add, pow_succ (-1 : ℝ) k]
    ring

/-- **Exact Finite-Order Bonferroni Indicator Sandwich**:
for ALL `n, t, R : ℕ` (`1 ≤ R`),
`∑_{s < 2R} (-1)^s C(t+s, t) C(n, t+s) ≤ (if n = t then 1 else 0) ≤ ∑_{s < 2R+1} (-1)^s C(t+s, t) C(n, t+s)`. -/
private lemma bonferroni_indicator_sandwich (n t : ℕ) {R : ℕ} (hR : 1 ≤ R) :
    (∑ s ∈ Finset.range (2 * R),
        (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) * ((Nat.choose n (t + s) : ℕ) : ℝ)) ≤
      (if n = t then (1 : ℝ) else 0) ∧
    (if n = t then (1 : ℝ) else 0) ≤
      (∑ s ∈ Finset.range (2 * R + 1),
        (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) * ((Nat.choose n (t + s) : ℕ) : ℝ)) := by
  have hval : ∀ M : ℕ, 1 ≤ M →
      (∑ s ∈ Finset.range M,
          (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) * ((Nat.choose n (t + s) : ℕ) : ℝ)) =
        if n < t then 0
        else if n = t then 1
        else ((Nat.choose n t : ℕ) : ℝ) * (-1 : ℝ) ^ (M - 1) *
          ((Nat.choose (n - t - 1) (M - 1) : ℕ) : ℝ) := by
    intro M hM
    by_cases hlt : n < t
    · simp only [hlt, ↓reduceIte]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Nat.choose_eq_zero_of_lt (n := n) (k := t + s) (by omega), Nat.cast_zero, mul_zero]
    · by_cases heq : n = t
      · subst heq
        simp only [lt_irrefl, ↓reduceIte]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro s _ hs; rw [Nat.choose_eq_zero_of_lt (n := n) (k := n + s) (by omega), Nat.cast_zero, mul_zero]
        · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
      · simp only [hlt, heq, ↓reduceIte]
        have hgt : t < n := by omega
        have hprod : ∀ s : ℕ,
            Nat.choose (t + s) t * Nat.choose n (t + s) = Nat.choose n t * Nat.choose (n - t) s := by
          intro s
          by_cases hts : t + s ≤ n
          · have h1 := Nat.choose_mul (n := n) (k := t + s) (s := t) (by omega : t ≤ t + s)
            have hsub1 : t + s - t = s := by omega
            rw [hsub1] at h1
            linarith
          · rw [Nat.choose_eq_zero_of_lt (by omega : n < t + s),
              Nat.choose_eq_zero_of_lt (by omega : n - t < s), mul_zero, mul_zero]
        have hrew : ∀ s ∈ Finset.range M,
            (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) * ((Nat.choose n (t + s) : ℕ) : ℝ) =
              ((Nat.choose n t : ℕ) : ℝ) * ((-1 : ℝ) ^ s * ((Nat.choose (n - t) s : ℕ) : ℝ)) := by
          intro s _
          have hR_prod : ((Nat.choose (t + s) t : ℕ) : ℝ) * ((Nat.choose n (t + s) : ℕ) : ℝ) =
              ((Nat.choose n t : ℕ) : ℝ) * ((Nat.choose (n - t) s : ℕ) : ℝ) := by
            exact_mod_cast hprod s
          calc (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) * ((Nat.choose n (t + s) : ℕ) : ℝ)
              = (-1 : ℝ) ^ s * (((Nat.choose (t + s) t : ℕ) : ℝ) * ((Nat.choose n (t + s) : ℕ) : ℝ)) := by ring
            _ = (-1 : ℝ) ^ s * (((Nat.choose n t : ℕ) : ℝ) * ((Nat.choose (n - t) s : ℕ) : ℝ)) := by rw [hR_prod]
            _ = ((Nat.choose n t : ℕ) : ℝ) * ((-1 : ℝ) ^ s * ((Nat.choose (n - t) s : ℕ) : ℝ)) := by ring
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum,
          alt_choose_prefix_sum (show 1 ≤ n - t by omega) hM]
        ring
  rw [hval (2 * R) (by omega), hval (2 * R + 1) (by omega)]
  by_cases hlt : n < t
  · simp [hlt, show n ≠ t by omega]
  · by_cases heq : n = t
    · subst heq; simp
    · simp only [hlt, heq, ↓reduceIte]
      have hodd : (-1 : ℝ) ^ (2 * R - 1) = -1 := by
        rw [show 2 * R - 1 = 2 * (R - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      have heven : (-1 : ℝ) ^ (2 * R + 1 - 1) = 1 := by
        rw [Nat.add_sub_cancel, pow_mul]; norm_num
      rw [hodd, heven]
      constructor
      · have : 0 ≤ ((Nat.choose n t : ℕ) : ℝ) * ((Nat.choose (n - t - 1) (2 * R - 1) : ℕ) : ℝ) := by positivity
        linarith
      · positivity

/-- **Universal Finite-Order Bonferroni Poisson Limit Theorem (`bonferroni_poisson_limit`)**:
for any sequence of finite sample spaces `Ω_X` (`(Ω_X).card > 0` eventually), indicator families
`I_X : ℕ → ℕ → Prop` on `Finset.range (k_X)`, and `λ > 0`, if EVERY fixed factorial moment
converges to `λ^r / r!`, then for EVERY `t : ℕ`, the count probability converges to `poisPMF λ t`! -/
private lemma bonferroni_poisson_limit
    (Ω : ℕ → Finset ℕ) (k : ℕ → ℕ) (I : ℕ → ℕ → ℕ → Prop) {lam : ℝ}
    (hΩ : ∀ᶠ X : ℕ in Filter.atTop, 0 < (Ω X).card)
    (hmom : ∀ r : ℕ,
      Filter.Tendsto
        (fun X : ℕ =>
          ∑ S ∈ (Finset.range (k X)).powersetCard r,
            (((Ω X).filter (fun n => ∀ j ∈ S, I X j n)).card : ℝ) / ((Ω X).card : ℝ))
        Filter.atTop (nhds (lam ^ r / (r.factorial : ℝ))))
    (t : ℕ) :
    Filter.Tendsto
      (fun X : ℕ =>
        (((Ω X).filter (fun n => ((Finset.range (k X)).filter (fun j => I X j n)).card = t)).card : ℝ) /
          ((Ω X).card : ℝ))
      Filter.atTop (nhds (poisPMF lam t)) := by
  -- Helper: finite sum of `C(count(n), r)` over `Ω X` equals the `r`-th factorial moment!
  have hmom_id : ∀ X r : ℕ,
      (∑ n ∈ Ω X, ((Nat.choose ((Finset.range (k X)).filter (fun j => I X j n)).card r : ℕ) : ℝ)) =
        ∑ S ∈ (Finset.range (k X)).powersetCard r,
          (((Ω X).filter (fun n => ∀ j ∈ S, I X j n)).card : ℝ) := by
    intro X r
    have hnat : (∑ n ∈ Ω X, Nat.choose ((Finset.range (k X)).filter (fun j => I X j n)).card r) =
        ∑ S ∈ (Finset.range (k X)).powersetCard r,
          ((Ω X).filter (fun n => ∀ j ∈ S, I X j n)).card := by
      calc ∑ n ∈ Ω X, Nat.choose ((Finset.range (k X)).filter (fun j => I X j n)).card r
          = ∑ n ∈ Ω X, (((Finset.range (k X)).filter (fun j => I X j n)).powersetCard r).card := by
            refine Finset.sum_congr rfl fun n _ => (Finset.card_powersetCard r _).symm
        _ = ∑ n ∈ Ω X, ∑ S ∈ (Finset.range (k X)).powersetCard r,
              if ∀ j ∈ S, I X j n then 1 else 0 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext S
            simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
            constructor
            · rintro ⟨hsub, hcard⟩
              exact ⟨⟨fun j hj => (hsub hj).1, hcard⟩, fun j hj => (hsub hj).2⟩
            · rintro ⟨⟨hsub, hcard⟩, hI⟩
              exact ⟨fun j hj => ⟨hsub hj, hI j hj⟩, hcard⟩
        _ = ∑ S ∈ (Finset.range (k X)).powersetCard r,
              ∑ n ∈ Ω X, if ∀ j ∈ S, I X j n then 1 else 0 := Finset.sum_comm
        _ = ∑ S ∈ (Finset.range (k X)).powersetCard r,
              ((Ω X).filter (fun n => ∀ j ∈ S, I X j n)).card := by
            refine Finset.sum_congr rfl fun S _ => by rw [Finset.sum_boole, Nat.cast_id]
    exact_mod_cast hnat
  -- Alternating Poisson series converges to `poisPMF lam t`!
  have hpois_approx : ∀ ε > 0, ∃ R : ℕ, 1 ≤ R ∧
      |∑ s ∈ Finset.range (2 * R), (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
          (lam ^ (t + s) / ((t + s).factorial : ℝ)) - poisPMF lam t| < ε / 2 ∧
      |∑ s ∈ Finset.range (2 * R + 1), (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
          (lam ^ (t + s) / ((t + s).factorial : ℝ)) - poisPMF lam t| < ε / 2 := by
    intro ε hε
    have hterm_simp : ∀ M : ℕ,
        ∑ s ∈ Finset.range M, (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
            (lam ^ (t + s) / ((t + s).factorial : ℝ)) =
          (lam ^ t / (t.factorial : ℝ)) *
            ∑ s ∈ Finset.range M, (-lam) ^ s / (s.factorial : ℝ) := by
      intro M
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hfac : ((Nat.choose (t + s) t : ℕ) : ℝ) * (t.factorial : ℝ) * (s.factorial : ℝ) =
          ((t + s).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (show t ≤ t + s by omega)
        rw [show t + s - t = s by omega] at h; exact_mod_cast h
      have ht_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
      have hs_ne : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
      have hts_ne : ((t + s).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (t + s))
      rw [pow_add, show (-lam) ^ s = (-1 : ℝ) ^ s * lam ^ s by rw [← mul_pow, neg_one_mul]]
      field_simp [ht_ne, hs_ne, hts_ne]
      rw [← hfac]; ring
    have hexp_lim : Filter.Tendsto (fun M : ℕ => ∑ s ∈ Finset.range M, (-lam) ^ s / (s.factorial : ℝ))
        Filter.atTop (nhds (Real.exp (-lam))) := by
      have h1 := NormedSpace.expSeries_div_hasSum_exp (-lam)
      rw [Real.exp_eq_exp_ℝ]
      simpa only [HasSum, Filter.tendsto_atTop] using h1.tendsto_sum_nat
    have hlim : Filter.Tendsto (fun M : ℕ =>
        (lam ^ t / (t.factorial : ℝ)) * ∑ s ∈ Finset.range M, (-lam) ^ s / (s.factorial : ℝ))
        Filter.atTop (nhds (poisPMF lam t)) := by
      have h := hexp_lim.const_mul (lam ^ t / (t.factorial : ℝ))
      have hrew : (lam ^ t / (t.factorial : ℝ)) * Real.exp (-lam) = poisPMF lam t := by
        unfold poisPMF; ring
      rwa [hrew] at h
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    refine ⟨max M₀ 1, le_max_right _ _, ?_, ?_⟩
    · rw [hterm_simp]; exact hM₀ (2 * max M₀ 1) (by omega)
    · rw [hterm_simp]; exact hM₀ (2 * max M₀ 1 + 1) (by omega)
  -- Now finish via `Metric.tendsto_atTop`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR1, hR_lo, hR_hi⟩ := hpois_approx ε hε
  -- For any fixed `M`, the Bonferroni finite linear combination of factorial moments converges!
  have hcomb_lim : ∀ M : ℕ,
      Filter.Tendsto
        (fun X : ℕ => ∑ s ∈ Finset.range M,
          (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
            (∑ S ∈ (Finset.range (k X)).powersetCard (t + s),
              (((Ω X).filter (fun n => ∀ j ∈ S, I X j n)).card : ℝ) / ((Ω X).card : ℝ)))
        Filter.atTop
        (nhds (∑ s ∈ Finset.range M,
          (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
            (lam ^ (t + s) / ((t + s).factorial : ℝ)))) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add ((hmom (t + M)).const_mul _)
  have hev_lo := (Metric.tendsto_atTop.mp (hcomb_lim (2 * R)) (ε / 2) (by positivity))
  have hev_hi := (Metric.tendsto_atTop.mp (hcomb_lim (2 * R + 1)) (ε / 2) (by positivity))
  rcases hev_lo with ⟨X₁, hX₁⟩
  rcases hev_hi with ⟨X₂, hX₂⟩
  rcases Filter.eventually_atTop.mp hΩ with ⟨X₃, hX₃⟩
  refine ⟨max X₁ (max X₂ X₃), fun X hX => ?_⟩
  have hcard_pos : (0 : ℝ) < ((Ω X).card : ℝ) := Nat.cast_pos.mpr (hX₃ X (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX)))
  -- Express empirical probability as average of `if count = t then 1 else 0` and apply `bonferroni_indicator_sandwich`!
  have hprob_eq : (((Ω X).filter (fun n => ((Finset.range (k X)).filter (fun j => I X j n)).card = t)).card : ℝ) /
      ((Ω X).card : ℝ) =
      (∑ n ∈ Ω X, if ((Finset.range (k X)).filter (fun j => I X j n)).card = t then (1 : ℝ) else 0) /
      ((Ω X).card : ℝ) := by
    congr 1; rw [Finset.sum_boole]
  have hbonf_avg : ∀ M : ℕ,
      (∑ n ∈ Ω X, ∑ s ∈ Finset.range M,
        (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
          ((Nat.choose ((Finset.range (k X)).filter (fun j => I X j n)).card (t + s) : ℕ) : ℝ)) /
        ((Ω X).card : ℝ) =
      ∑ s ∈ Finset.range M,
        (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
          (∑ S ∈ (Finset.range (k X)).powersetCard (t + s),
            (((Ω X).filter (fun n => ∀ j ∈ S, I X j n)).card : ℝ) / ((Ω X).card : ℝ)) := by
    intro M
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, hmom_id X (t + s), ← Finset.sum_div, mul_div_assoc]
  have hlo_ineq :
      (∑ s ∈ Finset.range (2 * R),
        (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
          (∑ S ∈ (Finset.range (k X)).powersetCard (t + s),
            (((Ω X).filter (fun n => ∀ j ∈ S, I X j n)).card : ℝ) / ((Ω X).card : ℝ))) ≤
      (((Ω X).filter (fun n => ((Finset.range (k X)).filter (fun j => I X j n)).card = t)).card : ℝ) /
        ((Ω X).card : ℝ) := by
    rw [← hbonf_avg (2 * R), hprob_eq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun n _ => (bonferroni_indicator_sandwich _ t hR1).1) (le_of_lt hcard_pos)
  have hhi_ineq :
      (((Ω X).filter (fun n => ((Finset.range (k X)).filter (fun j => I X j n)).card = t)).card : ℝ) /
        ((Ω X).card : ℝ) ≤
      (∑ s ∈ Finset.range (2 * R + 1),
        (-1 : ℝ) ^ s * ((Nat.choose (t + s) t : ℕ) : ℝ) *
          (∑ S ∈ (Finset.range (k X)).powersetCard (t + s),
            (((Ω X).filter (fun n => ∀ j ∈ S, I X j n)).card : ℝ) / ((Ω X).card : ℝ))) := by
    rw [← hbonf_avg (2 * R + 1), hprob_eq]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun n _ => (bonferroni_indicator_sandwich _ t hR1).2) (le_of_lt hcard_pos)
  have h1 := hX₁ X (le_trans (le_max_left _ _) hX)
  have h2 := hX₂ X (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
  rw [Real.dist_eq] at h1 h2 ⊢
  have h1' := abs_lt.mp h1
  have h2' := abs_lt.mp h2
  have hRlo' := abs_lt.mp hR_lo
  have hRhi' := abs_lt.mp hR_hi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma syracuseIter_add_ev (a b N : ℕ) :
    syracuseIter (a + b) N = syracuseIter b (syracuseIter a N) := by
  unfold syracuseIter
  rw [add_comm, Function.iterate_add_apply]

private lemma syracuseVals_drop_ev : ∀ (j m N : ℕ),
    (syracuseVals (j + m) N).drop j = syracuseVals m (syracuseIter j N) := by
  intro j
  induction j with
  | zero => intro m N; simp [syracuseIter]
  | succ j ih =>
    intro m N
    rw [show j + 1 + m = (j + m) + 1 by omega]
    simp only [syracuseVals, List.drop_succ_cons]
    have h1 : syracuseIter (j + 1) N = syracuseIter j (syracuseStep N) := by
      unfold syracuseIter; rw [Function.iterate_succ_apply]
    rw [h1]
    exact ih m (syracuseStep N)

private lemma syracuseVals_take_ev : ∀ (w m N : ℕ), w ≤ m →
    (syracuseVals m N).take w = syracuseVals w N := by
  intro w
  induction w with
  | zero => intro m N _; simp [syracuseVals]
  | succ w ih =>
    intro m N hwm
    cases m with
    | zero => omega
    | succ m =>
      simp only [syracuseVals, List.take_succ_cons]
      rw [ih m (syracuseStep N) (by omega)]

private lemma syracuseVals_drop_take {j w W : ℕ} (h : j + w ≤ W) (N : ℕ) :
    ((syracuseVals W N).drop j).take w = syracuseVals w (syracuseIter j N) := by
  have hW : W = j + (W - j) := by omega
  rw [hW, syracuseVals_drop_ev, syracuseVals_take_ev w (W - j) _ (by omega)]

private lemma syracuseVals_getElem_ev : ∀ (k i N : ℕ) (hi : i < k),
    (syracuseVals k N)[i]'(by rw [syracuseVals_length]; exact hi) =
      syracuseVal (syracuseIter i N) := by
  intro k
  induction k with
  | zero => intro i _ hi; omega
  | succ k ih =>
    intro i N hi
    cases i with
    | zero => simp [syracuseVals, syracuseIter]
    | succ i =>
      simp only [syracuseVals, List.getElem_cons_succ]
      have h1 : syracuseIter (i + 1) N = syracuseIter i (syracuseStep N) := by
        unfold syracuseIter; rw [Function.iterate_succ_apply]
      rw [h1]
      exact ih i (syracuseStep N) (by omega)

/-- **Deterministic Self-Disjointness of `hasSyrPat t a₀` for `a₀ ≥ 2`**:
two occurrences of `[≥ a₀, 1, ..., 1]` (length `t + 1`) CANNOT overlap at distinct positions
`j₁ < j₂ < j₁ + (t + 1)`! -/
private lemma hasSyrPat_self_disjoint {t a₀ j₁ j₂ N : ℕ} (ha₀ : 2 ≤ a₀)
    (h1 : j₁ < j₂) (h2 : j₂ < j₁ + (t + 1)) :
    ¬ (hasSyrPat t a₀ (syracuseVals (t + 1) (syracuseIter j₁ N)) ∧
       hasSyrPat t a₀ (syracuseVals (t + 1) (syracuseIter j₂ N))) := by
  rintro ⟨⟨_, _, htl1⟩, ⟨_, hhd2, _⟩⟩
  have hd_lt : j₂ - j₁ - 1 < t := by omega
  have hget1 : (syracuseVals (t + 1) (syracuseIter j₁ N))[j₂ - j₁]'(by rw [syracuseVals_length]; omega) = 1 := by
    have htail_get := congrArg (fun l : List ℕ => l[j₂ - j₁ - 1]?) htl1
    have hvals_cons : syracuseVals (t + 1) (syracuseIter j₁ N) =
        syracuseVal (syracuseIter j₁ N) :: syracuseVals t (syracuseStep (syracuseIter j₁ N)) := rfl
    have htl_eq : (syracuseVals (t + 1) (syracuseIter j₁ N)).tail =
        syracuseVals t (syracuseStep (syracuseIter j₁ N)) := by
      rw [hvals_cons, List.tail_cons]
    rw [htl_eq, List.getElem?_replicate] at htail_get
    simp only [hd_lt, ↓reduceIte] at htail_get
    have hlen_t : j₂ - j₁ - 1 < (syracuseVals t (syracuseStep (syracuseIter j₁ N))).length := by
      rw [syracuseVals_length]; exact hd_lt
    rw [List.getElem?_eq_getElem hlen_t] at htail_get
    have hv1 : (syracuseVals t (syracuseStep (syracuseIter j₁ N)))[j₂ - j₁ - 1]'hlen_t = 1 :=
      Option.some.inj htail_get
    have hidx : j₂ - j₁ = (j₂ - j₁ - 1) + 1 := by omega
    calc (syracuseVals (t + 1) (syracuseIter j₁ N))[j₂ - j₁]'(by rw [syracuseVals_length]; omega)
        = (syracuseVals (t + 1) (syracuseIter j₁ N))[(j₂ - j₁ - 1) + 1]'(by rw [syracuseVals_length]; omega) := by
          congr 1
      _ = (syracuseVals t (syracuseStep (syracuseIter j₁ N)))[j₂ - j₁ - 1]'hlen_t := rfl
      _ = 1 := hv1
  have hv_eq : (syracuseVals (t + 1) (syracuseIter j₁ N))[j₂ - j₁]'(by rw [syracuseVals_length]; omega) =
      syracuseVal (syracuseIter j₂ N) := by
    rw [syracuseVals_getElem_ev (t + 1) (j₂ - j₁) (syracuseIter j₁ N) (by omega),
      ← syracuseIter_add_ev, show j₁ + (j₂ - j₁) = j₂ by omega]
  have hhd2' : a₀ ≤ syracuseVal (syracuseIter j₂ N) := by
    simpa [syracuseVals, List.headD] using hhd2
  omega

/-- **Exact Quantitative `oddIcc` → `probIcc` Lifting Lemma (`probIcc_stripTwos_sub_le`)**:
for ANY `stripTwos`-invariant event `Q`, if `|probOddIcc (X / 2^v) Q - p| ≤ ε` for all `v < V`,
then `|probIcc X (fun n => Q (stripTwos n)) - p| ≤ ε + 1 / 2^V`! -/
private lemma probIcc_stripTwos_sub_le
    {X V : ℕ} (hX1 : 1 ≤ X) (Q : ℕ → Prop) {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hv : ∀ v < V, |probOddIcc (X / 2 ^ v) Q - p| ≤ ε) :
    |probIcc X (fun n => Q (stripTwos n)) - p| ≤ ε + 1 / (2 : ℝ) ^ V := by
  have htwoVal_mul : ∀ v N : ℕ, Odd N → twoVal (2 ^ v * N) = v ∧ stripTwos (2 ^ v * N) = N := by
    intro v
    induction v with
    | zero =>
      intro N hN
      simp only [pow_zero, one_mul]
      exact ⟨twoVal_odd (Nat.odd_iff.mp hN), stripTwos_odd_self (Nat.odd_iff.mp hN)⟩
    | succ v ih =>
      intro N hN
      have hNpos : 0 < N := by rcases hN with ⟨k, rfl⟩; omega
      have hne : 2 ^ (v + 1) * N ≠ 0 := by positivity
      have hev : (2 ^ (v + 1) * N) % 2 = 0 := by
        rw [pow_succ, mul_assoc, mul_comm 2 N, ← mul_assoc]
        exact Nat.mul_mod_left _ 2
      have hdiv : 2 ^ (v + 1) * N / 2 = 2 ^ v * N := by
        rw [pow_succ, mul_assoc, mul_comm 2 N, ← mul_assoc]
        exact Nat.mul_div_cancel _ (by decide)
      obtain ⟨h1, h2⟩ := ih N hN
      rw [twoVal_even hne hev, stripTwos_even hne hev, hdiv, h1, h2]
      exact ⟨rfl, rfl⟩
  let S_v : ℕ → Finset ℕ := fun v => (Finset.Icc 1 X).filter (fun n => twoVal n = v)
  let S_tail : Finset ℕ := (Finset.Icc 1 X).filter (fun n => V ≤ twoVal n)
  have hpart : Finset.Icc 1 X = S_tail ∪ (Finset.range V).biUnion S_v := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, S_tail, S_v, Finset.mem_filter]
    constructor
    · intro hn
      by_cases hV : V ≤ twoVal n
      · exact Or.inl ⟨hn, hV⟩
      · exact Or.inr ⟨twoVal n, by omega, hn, rfl⟩
    · rintro (⟨hn, _⟩ | ⟨_, _, hn, _⟩) <;> exact hn
  have hdisj_tail : Disjoint S_tail ((Finset.range V).biUnion S_v) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [S_tail, S_v, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range] at h1 h2
    rcases h2 with ⟨v, hv_lt, _, hv_eq⟩; omega
  have hpair_v : Set.PairwiseDisjoint (Finset.range V : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro n h1 h2; simp only [S_v, Finset.mem_filter] at h1 h2; omega
  -- Exact bijection `N ↦ 2^v * N` from `oddIcc (X / 2^v)` to `S_v`, preserving `Q ∘ stripTwos`!
  have hbij_v : ∀ v : ℕ, (S_v v).card = (oddIcc (X / 2 ^ v)).card ∧
      ((S_v v).filter (fun n => Q (stripTwos n))).card = ((oddIcc (X / 2 ^ v)).filter Q).card := by
    intro v
    have hpow_pos : 0 < 2 ^ v := Nat.pos_of_ne_zero (by positivity)
    constructor
    · symm
      refine Finset.card_bij (fun N _ => 2 ^ v * N) ?_ ?_ ?_
      · intro N hN
        simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc] at hN
        obtain ⟨⟨hN1, hNle⟩, hNodd⟩ := hN
        have hmul_le : 2 ^ v * N ≤ X := by
          calc 2 ^ v * N ≤ 2 ^ v * (X / 2 ^ v) := Nat.mul_le_mul_left _ hNle
            _ ≤ X := Nat.mul_div_le X (2 ^ v)
        simp only [S_v, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by nlinarith, hmul_le⟩, (htwoVal_mul v N hNodd).1⟩
      · intro N₁ _ N₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left hpow_pos hEq
      · intro n hn
        simp only [S_v, Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨hn1, hnX⟩, htv⟩ := hn
        have hfac := twoVal_mul_stripTwos n
        rw [htv] at hfac
        have hodd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
        have hst1 : 1 ≤ stripTwos n := stripTwos_pos (by omega)
        have hst_le : stripTwos n ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le hpow_pos).mpr (by rw [mul_comm, hfac]; exact hnX)
        refine ⟨stripTwos n, ?_, hfac⟩
        simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hst1, hst_le⟩, hodd⟩
    · symm
      refine Finset.card_bij (fun N _ => 2 ^ v * N) ?_ ?_ ?_
      · intro N hN
        simp only [Finset.mem_filter, oddIcc, Finset.mem_Icc] at hN
        obtain ⟨⟨⟨hN1, hNle⟩, hNodd⟩, hQN⟩ := hN
        have hmul_le : 2 ^ v * N ≤ X :=
          le_trans (Nat.mul_le_mul_left _ hNle) (Nat.mul_div_le X (2 ^ v))
        obtain ⟨htv, hst⟩ := htwoVal_mul v N hNodd
        simp only [Finset.mem_filter, S_v, Finset.mem_Icc]
        exact ⟨⟨⟨by nlinarith, hmul_le⟩, htv⟩, by rwa [hst]⟩
      · intro N₁ _ N₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left hpow_pos hEq
      · intro n hn
        simp only [Finset.mem_filter, S_v, Finset.mem_Icc] at hn
        obtain ⟨⟨⟨hn1, hnX⟩, htv⟩, hQn⟩ := hn
        have hfac := twoVal_mul_stripTwos n
        rw [htv] at hfac
        have hodd : Odd (stripTwos n) := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
        have hst1 : 1 ≤ stripTwos n := stripTwos_pos (by omega)
        have hst_le : stripTwos n ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le hpow_pos).mpr (by rw [mul_comm, hfac]; exact hnX)
        refine ⟨stripTwos n, ?_, hfac⟩
        simp only [Finset.mem_filter, oddIcc, Finset.mem_Icc]
        exact ⟨⟨⟨hst1, hst_le⟩, hodd⟩, hQn⟩
  -- Tail size `S_tail.card ≤ X / 2^V`!
  have htail_card : S_tail.card ≤ X / 2 ^ V := by
    have hpow_pos : 0 < 2 ^ V := Nat.pos_of_ne_zero (by positivity)
    calc S_tail.card
        ≤ ((Finset.Icc 1 (X / 2 ^ V)).image (fun m => 2 ^ V * m)).card := by
          refine Finset.card_le_card fun n hn => ?_
          simp only [S_tail, Finset.mem_filter, Finset.mem_Icc] at hn
          obtain ⟨⟨hn1, hnX⟩, hVle⟩ := hn
          have hfac := twoVal_mul_stripTwos n
          have hdiv2 : 2 ^ V ∣ n := by
            refine ⟨2 ^ (twoVal n - V) * stripTwos n, ?_⟩
            rw [← mul_assoc, ← pow_add, show V + (twoVal n - V) = twoVal n by omega, hfac]
          rcases hdiv2 with ⟨m, rfl⟩
          simp only [Finset.mem_image, Finset.mem_Icc]
          refine ⟨m, ⟨?_, ?_⟩, rfl⟩
          · by_contra hm0; push Not at hm0; interval_cases m; simp at hn1
          · exact (Nat.le_div_iff_mul_le hpow_pos).mpr (by rw [mul_comm]; exact hnX)
      _ ≤ (Finset.Icc 1 (X / 2 ^ V)).card := Finset.card_image_le
      _ = X / 2 ^ V := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
  -- Combine exact partition sums!
  have hIcc_card : (Finset.Icc 1 X).card = X := by rw [Nat.card_Icc]; omega
  have htot_eq : (X : ℝ) = (S_tail.card : ℝ) + ∑ v ∈ Finset.range V, ((S_v v).card : ℝ) := by
    have hnat : X = S_tail.card + ∑ v ∈ Finset.range V, (S_v v).card := by
      rw [← hIcc_card, hpart, Finset.card_union_of_disjoint hdisj_tail, Finset.card_biUnion hpair_v]
    exact_mod_cast hnat
  have hfilt_eq : (((Finset.Icc 1 X).filter (fun n => Q (stripTwos n))).card : ℝ) =
      ((S_tail.filter (fun n => Q (stripTwos n))).card : ℝ) +
        ∑ v ∈ Finset.range V, (((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) := by
    have hnat : ((Finset.Icc 1 X).filter (fun n => Q (stripTwos n))).card =
        (S_tail.filter (fun n => Q (stripTwos n))).card +
          ∑ v ∈ Finset.range V, ((S_v v).filter (fun n => Q (stripTwos n))).card := by
      have hdisjF : Disjoint (S_tail.filter (fun n => Q (stripTwos n)))
          (((Finset.range V).biUnion S_v).filter (fun n => Q (stripTwos n))) :=
        Finset.disjoint_filter_filter hdisj_tail
      have hpairF : Set.PairwiseDisjoint (Finset.range V : Set ℕ)
          (fun v => (S_v v).filter (fun n => Q (stripTwos n))) := fun v₁ hv₁ v₂ hv₂ hne =>
        Finset.disjoint_filter_filter (hpair_v hv₁ hv₂ hne)
      rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint hdisjF,
        Finset.filter_biUnion, Finset.card_biUnion hpairF]
    exact_mod_cast hnat
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hXne : (X : ℝ) ≠ 0 := ne_of_gt hXpos
  have hprob_eq : probIcc X (fun n => Q (stripTwos n)) =
      (((Finset.Icc 1 X).filter (fun n => Q (stripTwos n))).card : ℝ) / (X : ℝ) := by
    unfold probIcc; rfl
  rw [hprob_eq]
  have hdiff : (((Finset.Icc 1 X).filter (fun n => Q (stripTwos n))).card : ℝ) / (X : ℝ) - p =
      ((((S_tail.filter (fun n => Q (stripTwos n))).card : ℝ) - p * (S_tail.card : ℝ)) +
        ∑ v ∈ Finset.range V, ((((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) - p * ((S_v v).card : ℝ))) / (X : ℝ) := by
    rw [eq_div_iff hXne, sub_mul, div_mul_cancel₀ _ hXne, hfilt_eq, Finset.sum_sub_distrib, ← Finset.mul_sum]
    conv_lhs => rw [htot_eq]
    ring
  rw [hdiff, abs_div, abs_of_pos hXpos]
  have htail_bd : |((S_tail.filter (fun n => Q (stripTwos n))).card : ℝ) - p * (S_tail.card : ℝ)| ≤
      (S_tail.card : ℝ) := by
    have h0 : (0 : ℝ) ≤ ((S_tail.filter (fun n => Q (stripTwos n))).card : ℝ) := Nat.cast_nonneg _
    have h1 : ((S_tail.filter (fun n => Q (stripTwos n))).card : ℝ) ≤ (S_tail.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_filter_le _ _)
    have hp_lo : 0 ≤ p * (S_tail.card : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
    have hp_hi : p * (S_tail.card : ℝ) ≤ (S_tail.card : ℝ) := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hper_v : ∀ v ∈ Finset.range V,
      |(((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) - p * ((S_v v).card : ℝ)| ≤
        ε * ((S_v v).card : ℝ) := by
    intro v hv_mem
    have hv_lt : v < V := Finset.mem_range.mp hv_mem
    obtain ⟨hcv, hcfv⟩ := hbij_v v
    rw [hcv, hcfv]
    by_cases hcard0 : (oddIcc (X / 2 ^ v)).card = 0
    · have hf0 : ((oddIcc (X / 2 ^ v)).filter Q).card = 0 :=
        Nat.eq_zero_of_le_zero (by rw [← hcard0]; exact Finset.card_filter_le _ _)
      simp [hcard0, hf0]
    · have hpos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
      have hne : ((oddIcc (X / 2 ^ v)).card : ℝ) ≠ 0 := ne_of_gt hpos
      have hprob_v : probOddIcc (X / 2 ^ v) Q =
          (((oddIcc (X / 2 ^ v)).filter Q).card : ℝ) / ((oddIcc (X / 2 ^ v)).card : ℝ) := by
        unfold probOddIcc; rfl
      have hbd := hv v hv_lt
      rw [hprob_v] at hbd
      have hrew : (((oddIcc (X / 2 ^ v)).filter Q).card : ℝ) - p * ((oddIcc (X / 2 ^ v)).card : ℝ) =
          ((((oddIcc (X / 2 ^ v)).filter Q).card : ℝ) / ((oddIcc (X / 2 ^ v)).card : ℝ) - p) *
            ((oddIcc (X / 2 ^ v)).card : ℝ) := by rw [sub_mul, div_mul_cancel₀ _ hne]
      rw [hrew, abs_mul, abs_of_pos hpos]
      exact mul_le_mul_of_nonneg_right hbd (le_of_lt hpos)
  have hnum_bd :
      |(((S_tail.filter (fun n => Q (stripTwos n))).card : ℝ) - p * (S_tail.card : ℝ)) +
        ∑ v ∈ Finset.range V, ((((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) - p * ((S_v v).card : ℝ))| ≤
      (S_tail.card : ℝ) + ε * (X : ℝ) := by
    have htri := abs_add_le
      (((S_tail.filter (fun n => Q (stripTwos n))).card : ℝ) - p * (S_tail.card : ℝ))
      (∑ v ∈ Finset.range V, ((((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) - p * ((S_v v).card : ℝ)))
    have hsum_v_leX : ∑ v ∈ Finset.range V, ((S_v v).card : ℝ) ≤ (X : ℝ) := by
      have htnn : (0 : ℝ) ≤ (S_tail.card : ℝ) := Nat.cast_nonneg _
      linarith only [htot_eq, htnn]
    have hsum_le : |∑ v ∈ Finset.range V, ((((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) - p * ((S_v v).card : ℝ))| ≤
        ε * (X : ℝ) := by
      calc |∑ v ∈ Finset.range V, ((((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) - p * ((S_v v).card : ℝ))|
          ≤ ∑ v ∈ Finset.range V, |(((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) - p * ((S_v v).card : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ v ∈ Finset.range V, ε * ((S_v v).card : ℝ) := Finset.sum_le_sum hper_v
        _ = ε * ∑ v ∈ Finset.range V, ((S_v v).card : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ ε * (X : ℝ) := mul_le_mul_of_nonneg_left hsum_v_leX hε
    linarith only [htri, htail_bd, hsum_le]
  have htail_div : (S_tail.card : ℝ) / (X : ℝ) ≤ 1 / (2 : ℝ) ^ V := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ V := by positivity
    rw [div_le_div_iff₀ hXpos h2pos, one_mul]
    have h1 : (S_tail.card : ℝ) ≤ ((X / 2 ^ V : ℕ) : ℝ) := Nat.cast_le.mpr htail_card
    have h2 : ((X / 2 ^ V : ℕ) : ℝ) * (2 : ℝ) ^ V ≤ (X : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le X (2 ^ V))
    nlinarith
  calc |(((S_tail.filter (fun n => Q (stripTwos n))).card : ℝ) - p * (S_tail.card : ℝ)) +
          ∑ v ∈ Finset.range V, ((((S_v v).filter (fun n => Q (stripTwos n))).card : ℝ) - p * ((S_v v).card : ℝ))| / (X : ℝ)
      ≤ ((S_tail.card : ℝ) + ε * (X : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right hnum_bd (le_of_lt hXpos)
    _ = (S_tail.card : ℝ) / (X : ℝ) + ε := by rw [add_div, mul_div_cancel_right₀ _ hXne]
    _ ≤ 1 / (2 : ℝ) ^ V + ε := by linarith only [htail_div]
    _ = ε + 1 / (2 : ℝ) ^ V := by ring

/-- Short-gap wrapper for `syr_any_gap_pushforward` (standalone lemma to keep proof context lean). -/
private lemma syr_short_gap_wrap (A : ℕ) {C_osc : ℝ} (_hCosc_pos : 0 < C_osc)
    (hshort :
      ∀ {g m₀ m₁ S_max X : ℕ}, 1 ≤ m₁ → m₁ ≤ g → m₀ ^ 2 ≤ 100 * g → g ≤ S_max →
        400 ≤ Real.log (X : ℝ) →
        g ≤ ⌊(1 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ →
        m₀ ≤ ⌊Real.sqrt (Real.log (X : ℝ))⌋₊ →
        8 * 3 ^ m₀ * 2 ^ S_max ≤ X →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) {p_out ε_out : ℝ},
          0 ≤ p_out → p_out ≤ 1 → 0 ≤ ε_out →
          (∀ S₀ ∈ Finset.Icc g S_max, ∀ Z₁ : ZMod (3 ^ m₁),
            |probDyadicOddMod3 ⌊targetScale g S₀ X⌋₊ m₁ Z₁ E_out - p_out| ≤ ε_out) →
          |probDyadicOddMod3 X m₀ Z₀ (fun N => E_out (syracuseIter g N)) - p_out| ≤
            ε_out + 2 * C_osc * ((g : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) +
              48 * ((3 ^ m₀ : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (X : ℝ) +
              2 * (2 : ℝ) ^ g * (3 / 4 : ℝ) ^ (S_max + 1) + 34 * (X : ℝ) ^ (-(1 / 100 : ℝ)))
    {Y' m' g' m₁ K_tail : ℕ} {L_out L_top : ℝ}
    (hLout_400 : 400 ≤ L_out)
    (hm1 : 1 ≤ m₁) (hm1_g' : m₁ ≤ g') (hm'_sq : m' ^ 2 ≤ 100 * g')
    (hm'_le : m' ≤ ⌊Real.sqrt (Real.log (Y' : ℝ))⌋₊)
    (hLY'_hi : Real.log (Y' : ℝ) ≤ L_top)
    (hLY'_lo : L_out + 3 * (g' : ℝ) + (K_tail : ℝ) + 2 ≤ Real.log (Y' : ℝ))
    (hsqrt_half : Real.sqrt L_top * Real.log 3 + 3 ≤ L_out / 2)
    (hg'_Lout : (g' : ℝ) ≤ (1 / 5 : ℝ) * L_out / Real.log 2)
    (Z' : ZMod (3 ^ m')) (E_out : ℕ → Prop) {p_out ε_out : ℝ}
    (hp0 : 0 ≤ p_out) (hp1 : p_out ≤ 1) (hε0 : 0 ≤ ε_out)
    (hnext' : ∀ (Y_next : ℕ) (Z₁ : ZMod (3 ^ m₁)),
      L_out ≤ Real.log (Y_next : ℝ) →
      Real.log (Y_next : ℝ) ≤ Real.log (Y' : ℝ) + (g' : ℝ) * Real.log (3 / 2 : ℝ) →
      |probDyadicOddMod3 Y_next m₁ Z₁ E_out - p_out| ≤ ε_out) :
    |probDyadicOddMod3 Y' m' Z' (fun N => E_out (syracuseIter g' N)) - p_out| ≤
      ε_out + 4 * C_osc * (m₁ : ℝ) ^ (-(A : ℝ)) +
        48 * Real.exp (-(L_out / 2)) + 2 * (3 / 4 : ℝ) ^ K_tail +
        34 * Real.exp (-(L_out / 100)) := by
  set S_max := 4 * g' + K_tail
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 3 / 4 := by have := Real.log_two_lt_d9; linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hLY'_ge_Lout : L_out ≤ Real.log (Y' : ℝ) := by linarith
  have hLY'_400 : 400 ≤ Real.log (Y' : ℝ) := le_trans hLout_400 hLY'_ge_Lout
  have hY'_pos : (0 : ℝ) < (Y' : ℝ) := by
    have hne : Y' ≠ 0 := by rintro rfl; simp at hLY'_400; norm_num at hLY'_400
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  have hm1_posR : (0 : ℝ) < (m₁ : ℝ) := by exact_mod_cast (by omega : 0 < m₁)
  have hg'_le_floor : g' ≤ ⌊(1 / 5 : ℝ) * Real.log (Y' : ℝ) / Real.log 2⌋₊ := by
    refine Nat.le_floor ?_
    have h1 : (1 / 5 : ℝ) * L_out / Real.log 2 ≤ (1 / 5 : ℝ) * Real.log (Y' : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLY'_ge_Lout (by norm_num)) (le_of_lt hlog2_pos)
    linarith only [hg'_Lout, h1]
  have hSmax_log2 : (S_max : ℝ) * Real.log 2 ≤ 3 * (g' : ℝ) + (K_tail : ℝ) := by
    have hS : (S_max : ℝ) = 4 * (g' : ℝ) + (K_tail : ℝ) := by exact_mod_cast rfl
    rw [hS]; nlinarith
  have hlog_cap : Real.log (8 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ)) ≤
      Real.log (Y' : ℝ) - L_out / 2 := by
    have hlog8 : Real.log 8 ≤ 3 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num; linarith
    have hm'_R : (m' : ℝ) ≤ Real.sqrt L_top := by
      have h1 : (m' : ℝ) ≤ (⌊Real.sqrt (Real.log (Y' : ℝ))⌋₊ : ℝ) := by exact_mod_cast hm'_le
      have h2 : (⌊Real.sqrt (Real.log (Y' : ℝ))⌋₊ : ℝ) ≤ Real.sqrt (Real.log (Y' : ℝ)) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      exact le_trans (le_trans h1 h2) (Real.sqrt_le_sqrt hLY'_hi)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    push_cast; rw [Real.log_pow, Real.log_pow]
    have h1 : (m' : ℝ) * Real.log 3 ≤ Real.sqrt L_top * Real.log 3 :=
      mul_le_mul_of_nonneg_right hm'_R (le_of_lt hlog3_pos)
    linarith only [hlog8, h1, hSmax_log2, hsqrt_half, hLY'_lo]
  have hcap_exp : 8 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) ≤
      (Y' : ℝ) * Real.exp (-(L_out / 2)) := by
    have h1 := Real.exp_le_exp.mpr hlog_cap
    rw [Real.exp_log (by positivity), Real.exp_sub, Real.exp_log hY'_pos, div_eq_mul_inv, ← Real.exp_neg] at h1
    exact h1
  have hX_cap : 8 * 3 ^ m' * 2 ^ S_max ≤ Y' := by
    have hexp1 : Real.exp (-(L_out / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hR : 8 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) ≤ (Y' : ℝ) :=
      le_trans hcap_exp (by nlinarith)
    exact_mod_cast hR
  have hnext_S0 : ∀ S₀ ∈ Finset.Icc g' S_max, ∀ Z₁ : ZMod (3 ^ m₁),
      |probDyadicOddMod3 ⌊targetScale g' S₀ Y'⌋₊ m₁ Z₁ E_out - p_out| ≤ ε_out := by
    intro S₀ hS₀ Z₁
    obtain ⟨hS0_lo, hS0_hi⟩ := Finset.mem_Icc.mp hS₀
    have hts_eq : targetScale g' S₀ Y' = ((3 ^ g' : ℕ) : ℝ) * (Y' : ℝ) / ((2 ^ S₀ : ℕ) : ℝ) := by
      unfold targetScale; push_cast; ring
    have hts_ge : (Y' : ℝ) / ((2 ^ S_max : ℕ) : ℝ) ≤ targetScale g' S₀ Y' := by
      rw [hts_eq]
      have h3ge1 : (1 : ℝ) ≤ ((3 ^ g' : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow g' 3 (by decide)
      have h2le : ((2 ^ S₀ : ℕ) : ℝ) ≤ ((2 ^ S_max : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by decide) hS0_hi
      calc (Y' : ℝ) / ((2 ^ S_max : ℕ) : ℝ)
          ≤ (Y' : ℝ) / ((2 ^ S₀ : ℕ) : ℝ) := div_le_div_of_nonneg_left (le_of_lt hY'_pos) (by positivity) h2le
        _ ≤ ((3 ^ g' : ℕ) : ℝ) * (Y' : ℝ) / ((2 ^ S₀ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have hts_ge2 : 2 ≤ targetScale g' S₀ Y' := by
      have h2le_nat : 2 * 2 ^ S_max ≤ Y' := by
        have h1 : 1 ≤ 3 ^ m' := Nat.one_le_pow m' 3 (by decide)
        nlinarith
      have h2leY' : 2 * ((2 ^ S_max : ℕ) : ℝ) ≤ (Y' : ℝ) := by exact_mod_cast h2le_nat
      have h1 : 2 ≤ (Y' : ℝ) / ((2 ^ S_max : ℕ) : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ S_max : ℕ) : ℝ))).mpr h2leY'
      linarith only [h1, hts_ge]
    have hfl_ge : targetScale g' S₀ Y' / 2 ≤ (⌊targetScale g' S₀ Y'⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one (targetScale g' S₀ Y'); linarith only [this, hts_ge2]
    have hfl_le : (⌊targetScale g' S₀ Y'⌋₊ : ℝ) ≤ targetScale g' S₀ Y' :=
      Nat.floor_le (by linarith only [hts_ge2])
    have hlog_lo : L_out ≤ Real.log (⌊targetScale g' S₀ Y'⌋₊ : ℝ) := by
      have h1 : (Y' : ℝ) / (2 * ((2 ^ S_max : ℕ) : ℝ)) ≤ (⌊targetScale g' S₀ Y'⌋₊ : ℝ) := by
        have hdiv : (Y' : ℝ) / (2 * ((2 ^ S_max : ℕ) : ℝ)) = ((Y' : ℝ) / ((2 ^ S_max : ℕ) : ℝ)) / 2 := by ring
        linarith only [hdiv, hts_ge, hfl_ge]
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_div (ne_of_gt hY'_pos) (by positivity), Real.log_mul (by norm_num) (by positivity)] at h2
      push_cast at h2; rw [Real.log_pow] at h2
      linarith only [h2, hSmax_log2, hlog2_lt, hLY'_lo]
    have hlog_hi : Real.log (⌊targetScale g' S₀ Y'⌋₊ : ℝ) ≤
        Real.log (Y' : ℝ) + (g' : ℝ) * Real.log (3 / 2 : ℝ) := by
      have hts_hi : targetScale g' S₀ Y' ≤ (Y' : ℝ) * (3 / 2 : ℝ) ^ g' := by
        rw [hts_eq]
        have h2ge : ((2 ^ g' : ℕ) : ℝ) ≤ ((2 ^ S₀ : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) hS0_lo
        calc ((3 ^ g' : ℕ) : ℝ) * (Y' : ℝ) / ((2 ^ S₀ : ℕ) : ℝ)
            ≤ ((3 ^ g' : ℕ) : ℝ) * (Y' : ℝ) / ((2 ^ g' : ℕ) : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h2ge
          _ = (Y' : ℝ) * (3 / 2 : ℝ) ^ g' := by push_cast; rw [div_pow]; ring
      have h1 : (⌊targetScale g' S₀ Y'⌋₊ : ℝ) ≤ (Y' : ℝ) * (3 / 2 : ℝ) ^ g' := le_trans hfl_le hts_hi
      have hfl_pos : (0 : ℝ) < (⌊targetScale g' S₀ Y'⌋₊ : ℝ) := by linarith only [hts_ge2, hfl_ge]
      have h2 := Real.log_le_log hfl_pos h1
      rw [Real.log_mul (ne_of_gt hY'_pos) (by positivity), Real.log_pow] at h2
      exact h2
    exact hnext' ⌊targetScale g' S₀ Y'⌋₊ Z₁ hlog_lo hlog_hi
  have hres := hshort hm1 hm1_g' hm'_sq (show g' ≤ S_max by dsimp only [S_max]; omega)
    hLY'_400 hg'_le_floor hm'_le hX_cap Z' E_out hp0 hp1 hε0 hnext_S0
  have hosc_bd : 2 * C_osc * ((g' : ℝ) ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) ≤
      4 * C_osc * (m₁ : ℝ) ^ (-(A : ℝ)) := by
    have hg_le_m1 : (g' : ℝ) ^ (-(A : ℝ)) ≤ (m₁ : ℝ) ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hm1_posR (by exact_mod_cast hm1_g')
        (by linarith only [show (0 : ℝ) ≤ (A : ℝ) by positivity])
    nlinarith
  have h48_bd : 48 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) / (Y' : ℝ) ≤
      48 * Real.exp (-(L_out / 2)) := by
    rw [div_le_iff₀ hY'_pos]
    have h1 : 48 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ) =
        6 * (8 * ((3 ^ m' : ℕ) : ℝ) * ((2 ^ S_max : ℕ) : ℝ)) := by ring
    have h2 : 6 * ((Y' : ℝ) * Real.exp (-(L_out / 2))) ≤ 48 * Real.exp (-(L_out / 2)) * (Y' : ℝ) := by
      nlinarith [show 0 ≤ (Y' : ℝ) * Real.exp (-(L_out / 2)) by positivity]
    linarith only [h1, hcap_exp, h2]
  have htail_bd : 2 * (2 : ℝ) ^ g' * (3 / 4 : ℝ) ^ (S_max + 1) ≤ 2 * (3 / 4 : ℝ) ^ K_tail := by
    have hrew : (2 : ℝ) ^ g' * (3 / 4 : ℝ) ^ (S_max + 1) =
        ((2 : ℝ) * (3 / 4 : ℝ) ^ 4) ^ g' * (3 / 4 : ℝ) ^ K_tail * (3 / 4 : ℝ) := by
      dsimp only [S_max]; rw [pow_succ, pow_add, pow_mul, mul_pow]; ring
    have hbase1 : ((2 : ℝ) * (3 / 4 : ℝ) ^ 4) ^ g' ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    rw [mul_assoc, hrew]
    nlinarith [show (0 : ℝ) ≤ (3 / 4 : ℝ) ^ K_tail by positivity]
  have h34_bd : 34 * (Y' : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 34 * Real.exp (-(L_out / 100)) := by
    rw [Real.rpow_def_of_pos hY'_pos]
    have h1 : Real.log (Y' : ℝ) * (-(1 / 100 : ℝ)) ≤ -(L_out / 100) := by linarith only [hLY'_ge_Lout]
    nlinarith [Real.exp_le_exp.mpr h1]
  linarith only [hres, hosc_bd, h48_bd, htail_bd, h34_bd]

/-- **Unified Gap-Reset Pushforward (`syr_any_gap_pushforward`)**:
pushes across ANY free gap `g ≥ m₁` (whether short `g ≤ 2 ρ log Y + 2` OR arbitrarily long
`g > 2 ρ log Y + 2` via `dynamic_pushforward_transfer_general` + a final short-gap reset!)
and ALWAYS resets the output `3`-adic modulus down to `m₁`! -/
private lemma syr_any_gap_pushforward (A : ℕ) (hA : 1 ≤ A) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta) :
    ∃ (D_A L_0 C_gap : ℝ), 0 < D_A ∧ 400 ≤ L_0 ∧ 0 < C_gap ∧
      ∀ {Y g m₀ m₁ K_tail : ℕ} {L_out : ℝ},
        L_0 ≤ L_out →
        1 ≤ m₁ →
        m₁ ≤ g →
        (m₁ : ℝ) ≤ ρ * Real.log (Y : ℝ) →
        m₀ ^ 2 ≤ 100 * g →
        m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
        1 ≤ K_tail →
        L_out + (g : ℝ) * Real.log (4 / 3 : ℝ) +
            D_A * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) +
            8 * ρ * Real.log (Y : ℝ) + (K_tail : ℝ) + 12 ≤ Real.log (Y : ℝ) →
        Real.sqrt (Real.log (Y : ℝ)) * Real.log 3 + 3 ≤ L_out / 2 →
        2 * ρ * Real.log (Y : ℝ) + 3 ≤ (1 / 5 : ℝ) * L_out / Real.log 2 →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) {p_out ε_out : ℝ},
          0 ≤ p_out → p_out ≤ 1 → 0 ≤ ε_out →
          (∀ (Y_next : ℕ) (Z₁ : ZMod (3 ^ m₁)),
            L_out ≤ Real.log (Y_next : ℝ) →
            Real.log (Y_next : ℝ) ≤ Real.log (Y : ℝ) + (g : ℝ) * Real.log (3 / 2 : ℝ) →
            |probDyadicOddMod3 Y_next m₁ Z₁ E_out - p_out| ≤ ε_out) →
          |probDyadicOddMod3 Y m₀ Z₀ (fun N => E_out (syracuseIter g N)) - p_out| ≤
            ε_out + C_gap * (L_out ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) +
              48 * Real.exp (-(L_out / 2)) + 2 * (3 / 4 : ℝ) ^ K_tail +
              34 * Real.exp (-(L_out / 100)) := by
  obtain ⟨C_osc, hCosc_pos, hshort⟩ := syr_short_gap_pushforward A
  obtain ⟨D_A, L_0, C_dyn, hD_pos, hL0_400, hCdyn_pos, hdyn⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 hρle
  refine ⟨D_A, max L_0 400, C_dyn + 4 * C_osc, hD_pos, le_max_right _ _, by positivity, ?_⟩
  intro Y g m₀ m₁ K_tail L_out hLout_0 hm1 hm1_g hm1_rho hm0_sq hm0_le _hKt hbudget hsqrt_half hrho_Lout
    Z₀ E_out p_out ε_out hp0 hp1 hε0 hnext
  have hLout_400 : 400 ≤ L_out := le_trans (le_max_right _ _) hLout_0
  have hLout_L0 : L_0 ≤ L_out := le_trans (le_max_left _ _) hLout_0
  have hLout_pos : 0 < L_out := by linarith only [hLout_400]
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hLin_ge_Lout : L_out ≤ Real.log (Y : ℝ) := by
    have h1 : 0 ≤ (g : ℝ) * Real.log (4 / 3 : ℝ) := by positivity
    have h2 : 0 ≤ D_A * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) := by positivity
    have h3 : 0 ≤ 8 * ρ * Real.log (Y : ℝ) := mul_nonneg (by positivity) (Real.log_natCast_nonneg Y)
    have h4 : (0 : ℝ) ≤ (K_tail : ℝ) := Nat.cast_nonneg _
    linarith only [hbudget, h1, h2, h3, h4]
  by_cases hg_short : (g : ℝ) ≤ 2 * ρ * Real.log (Y : ℝ) + 2
  · have hm0_le_sqrt : m₀ ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ := by
      refine le_trans hm0_le (Nat.floor_mono (Real.sqrt_le_sqrt ?_))
      have h1 : min 1 (100 * ρ) ≤ 1 := min_le_left _ _
      nlinarith
    have hLY_lo : L_out + 3 * (g : ℝ) + (K_tail : ℝ) + 2 ≤ Real.log (Y : ℝ) := by
      have h1 : 0 ≤ (g : ℝ) * Real.log (4 / 3 : ℝ) := by positivity
      have h2 : 0 ≤ D_A * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) := by positivity
      linarith only [hbudget, hg_short, h1, h2]
    have hres := syr_short_gap_wrap A hCosc_pos hshort hLout_400 hm1 hm1_g hm0_sq hm0_le_sqrt
      le_rfl hLY_lo hsqrt_half (by linarith only [hg_short, hrho_Lout]) Z₀ E_out hp0 hp1 hε0 hnext
    have hCpos1 : 0 ≤ C_dyn * L_out ^ (-(A : ℝ)) := by positivity
    have hCpos2 : 0 ≤ C_dyn * (m₁ : ℝ) ^ (-(A : ℝ)) := by positivity
    have hCpos3 : 0 ≤ 4 * C_osc * L_out ^ (-(A : ℝ)) := by positivity
    linarith only [hres, hCpos1, hCpos2, hCpos3]
  · push Not at hg_short
    have hrho_logY_pos : 0 < ρ * Real.log (Y : ℝ) :=
      mul_pos hρ0 (by linarith only [hLin_ge_Lout, hLout_pos])
    set g₂ : ℕ := ⌈ρ * Real.log (Y : ℝ)⌉₊
    have hg2_lo : ρ * Real.log (Y : ℝ) ≤ (g₂ : ℝ) := Nat.le_ceil _
    have hg2_hi : (g₂ : ℝ) < ρ * Real.log (Y : ℝ) + 1 := Nat.ceil_lt_add_one (le_of_lt hrho_logY_pos)
    have hg2_le_g : g₂ < g := by
      have : (g₂ : ℝ) < (g : ℝ) := by linarith only [hg2_hi, hg_short, hrho_logY_pos]
      exact_mod_cast this
    have hm1_g2 : m₁ ≤ g₂ := by exact_mod_cast le_trans hm1_rho hg2_lo
    set g₁ : ℕ := g - g₂
    have hg1_add : g₁ + g₂ = g := by omega
    have hg1_ge_rho : ρ * Real.log (Y : ℝ) ≤ (g₁ : ℝ) := by
      have h1 : (g₁ : ℝ) + (g₂ : ℝ) = (g : ℝ) := by exact_mod_cast hg1_add
      linarith only [h1, hg2_hi, hg_short]
    set L_mid : ℝ := L_out + 3 * (g₂ : ℝ) + (K_tail : ℝ) + 2
    have hLmid_ge_Lout : L_out ≤ L_mid := by
      dsimp only [L_mid]
      have h1 : (0 : ℝ) ≤ 3 * (g₂ : ℝ) + (K_tail : ℝ) := by positivity
      linarith only [h1]
    have hLmid_L0 : L_0 ≤ L_mid := le_trans hLout_L0 hLmid_ge_Lout
    have hslack_g1 : L_mid + D_A * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) ≤
        Real.log (Y : ℝ) - (g₁ : ℝ) * Real.log (4 / 3 : ℝ) := by
      have hg1_le : (g₁ : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show g₁ ≤ g by omega)
      have h1 : (g₁ : ℝ) * Real.log (4 / 3 : ℝ) ≤ (g : ℝ) * Real.log (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hg1_le (le_of_lt hlog43_pos)
      dsimp only [L_mid]
      linarith only [hbudget, hg2_hi, h1, hrho_logY_pos]
    set ε_mid : ℝ := ε_out + 4 * C_osc * (m₁ : ℝ) ^ (-(A : ℝ)) +
      48 * Real.exp (-(L_out / 2)) + 2 * (3 / 4 : ℝ) ^ K_tail + 34 * Real.exp (-(L_out / 100))
    have hεmid_nn : 0 ≤ ε_mid := by dsimp only [ε_mid]; positivity
    have hterm : ∀ (Y' m' : ℕ) (Z' : ZMod (3 ^ m')) (_S : ℕ),
        L_mid ≤ Real.log (Y' : ℝ) →
        Real.log (Y' : ℝ) ≤ Real.log (Y : ℝ) →
        m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y' : ℝ))⌋₊ →
        |probDyadicOddMod3 Y' m' Z' (fun N => E_out (syracuseIter g₂ N)) - p_out| ≤ ε_mid := by
      intro Y' m' Z' _ hLY'_lo hLY'_hi hm'
      have hLY'_nn : 0 ≤ Real.log (Y' : ℝ) := by linarith only [hLY'_lo, hLmid_ge_Lout, hLout_pos]
      have hm'_sq : m' ^ 2 ≤ 100 * g₂ := by
        have h1 : (m' : ℝ) ≤ Real.sqrt (min 1 (100 * ρ) * Real.log (Y' : ℝ)) :=
          le_trans (by exact_mod_cast hm') (Nat.floor_le (Real.sqrt_nonneg _))
        have h2 : ((m' : ℝ)) ^ 2 ≤ min 1 (100 * ρ) * Real.log (Y' : ℝ) := by
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (min 1 (100 * ρ) * Real.log (Y' : ℝ))]) h1
          rwa [Real.sq_sqrt (mul_nonneg (le_min (by norm_num) (by positivity)) hLY'_nn)] at this
        have h3 : min 1 (100 * ρ) * Real.log (Y' : ℝ) ≤ 100 * ρ * Real.log (Y : ℝ) := by
          calc min 1 (100 * ρ) * Real.log (Y' : ℝ)
              ≤ (100 * ρ) * Real.log (Y' : ℝ) := mul_le_mul_of_nonneg_right (min_le_right _ _) hLY'_nn
            _ ≤ (100 * ρ) * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_left hLY'_hi (by positivity)
        have h4 : ((m' ^ 2 : ℕ) : ℝ) ≤ ((100 * g₂ : ℕ) : ℝ) := by
          push_cast; linarith only [h2, h3, hg2_lo]
        exact_mod_cast h4
      have hm'_sqrt : m' ≤ ⌊Real.sqrt (Real.log (Y' : ℝ))⌋₊ := by
        refine le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt ?_))
        have h1 : min 1 (100 * ρ) ≤ 1 := min_le_left _ _
        nlinarith
      have hnext' : ∀ (Y_next : ℕ) (Z₁ : ZMod (3 ^ m₁)),
          L_out ≤ Real.log (Y_next : ℝ) →
          Real.log (Y_next : ℝ) ≤ Real.log (Y' : ℝ) + (g₂ : ℝ) * Real.log (3 / 2 : ℝ) →
          |probDyadicOddMod3 Y_next m₁ Z₁ E_out - p_out| ≤ ε_out := by
        intro Y_next Z₁ h1 h2
        refine hnext Y_next Z₁ h1 ?_
        have hg2_le_gR : (g₂ : ℝ) ≤ (g : ℝ) := by exact_mod_cast (le_of_lt hg2_le_g)
        have h3 : (g₂ : ℝ) * Real.log (3 / 2 : ℝ) ≤ (g : ℝ) * Real.log (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hg2_le_gR (le_of_lt hlog32_pos)
        linarith only [h2, hLY'_hi, h3]
      exact syr_short_gap_wrap A hCosc_pos hshort hLout_400 hm1 hm1_g2 hm'_sq hm'_sqrt
        hLY'_hi hLY'_lo hsqrt_half (by linarith only [hg2_hi, hrho_Lout, hrho_logY_pos])
        Z' E_out hp0 hp1 hε0 hnext'
    have hdyn_res := hdyn hLmid_L0 hslack_g1 (Or.inr hg1_ge_rho) hm0_le Z₀
      (fun _ M => E_out (syracuseIter g₂ M)) (fun _ => p_out) ε_mid
      (fun _ => ⟨hp0, hp1⟩) hεmid_nn hterm
    have hcomp_ev : (fun N => E_out (syracuseIter g N)) =
        (fun N => E_out (syracuseIter g₂ (syracuseIter g₁ N))) := by
      funext N; rw [← syracuseIter_add_ev, hg1_add]
    have hconst_exp : syrSumExp g₁ (fun _ => p_out) = p_out :=
      syrSumExp_const g₁ hp0 hp1
    rw [hcomp_ev]
    have hLmid_pow : L_mid ^ (-(A : ℝ)) ≤ L_out ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hLout_pos hLmid_ge_Lout
        (by linarith only [show (0 : ℝ) ≤ (A : ℝ) by positivity])
    have hCpos1 : 0 ≤ C_dyn * (m₁ : ℝ) ^ (-(A : ℝ)) := by positivity
    have hCpos2 : 0 ≤ 4 * C_osc * L_out ^ (-(A : ℝ)) := by positivity
    rw [hconst_exp] at hdyn_res
    dsimp only [ε_mid] at hdyn_res
    nlinarith only [hdyn_res, hLmid_pow, hCdyn_pos, hCpos1, hCpos2]

/-! #### Pigeonhole Scale Separation & Cluster Chain Induction -/

/-- Inter-window gaps `b - (a + w)` between consecutive elements of a sorted offset list. -/
private def windowGapsAux (w : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - (a + w)) :: windowGapsAux w (b :: rest)

/-- All gaps of a sorted offset list: initial offset `a` plus all inter-window gaps. -/
private def allWindowGaps (w : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest => a :: windowGapsAux w (a :: rest)

private lemma allWindowGaps_length (w : ℕ) (js : List ℕ) :
    (allWindowGaps w js).length = js.length := by
  have haux : ∀ l : List ℕ, l ≠ [] → (windowGapsAux w l).length + 1 = l.length := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _
      cases rest with
      | nil => simp [windowGapsAux]
      | cons b rest' =>
        simp only [windowGapsAux, List.length_cons]
        have := ih (List.cons_ne_nil b rest')
        simp only [List.length_cons] at this
        omega
  cases js with
  | nil => simp [allWindowGaps]
  | cons a rest =>
    simp only [allWindowGaps, List.length_cons]
    have := haux (a :: rest) (List.cons_ne_nil _ _)
    simp only [List.length_cons] at this
    omega

/-- **Pigeonhole Scale Separation (`exists_gap_free_scale`)**:
for ANY `r`-element list `js` and monotone thresholds `G : ℕ → ℕ`, some `q ∈ range (r + 1)`
has NO initial or inter-window gap in `[G q, G (q + 1))`! -/
private lemma exists_gap_free_scale (w : ℕ) (js : List ℕ) (G : ℕ → ℕ)
    (hG_mono : ∀ a b, a ≤ b → G a ≤ G b) :
    ∃ q ∈ Finset.range (js.length + 1),
      ∀ g ∈ allWindowGaps w js, ¬ (G q ≤ g ∧ g < G (q + 1)) := by
  classical
  set r := js.length
  let bad : Finset ℕ := (Finset.range (r + 1)).filter
    (fun q => ∃ g ∈ allWindowGaps w js, G q ≤ g ∧ g < G (q + 1))
  have hbad_lt : bad.card < (Finset.range (r + 1)).card := by
    let Gset : Finset ℕ := (allWindowGaps w js).toFinset
    have hcard_le : bad.card ≤ Gset.card := by
      refine Finset.card_le_card_of_injOn
        (fun q => if h : ∃ g ∈ allWindowGaps w js, G q ≤ g ∧ g < G (q + 1) then Classical.choose h else 0)
        ?_ ?_
      · intro q hq
        have hex : ∃ g ∈ allWindowGaps w js, G q ≤ g ∧ g < G (q + 1) := (Finset.mem_filter.mp hq).2
        simp only [hex, ↓reduceDIte, Gset, Finset.mem_coe, List.mem_toFinset]
        exact (Classical.choose_spec hex).1
      · intro q₁ hq₁ q₂ hq₂ hEq
        have hex₁ : ∃ g ∈ allWindowGaps w js, G q₁ ≤ g ∧ g < G (q₁ + 1) := (Finset.mem_filter.mp hq₁).2
        have hex₂ : ∃ g ∈ allWindowGaps w js, G q₂ ≤ g ∧ g < G (q₂ + 1) := (Finset.mem_filter.mp hq₂).2
        simp only [hex₁, hex₂, ↓reduceDIte] at hEq
        have h1 := (Classical.choose_spec hex₁).2
        have h2 := (Classical.choose_spec hex₂).2
        rw [hEq] at h1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hG_mono (q₁ + 1) q₂ (by omega); omega
        · have := hG_mono (q₂ + 1) q₁ (by omega); omega
    have hGset_le : Gset.card ≤ r := by
      calc Gset.card ≤ (allWindowGaps w js).length := List.toFinset_card_le _
        _ = r := allWindowGaps_length w js
    rw [Finset.card_range]; omega
  have hdiff : ((Finset.range (r + 1)) \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.range (r + 1) ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub; omega
  obtain ⟨q, hq⟩ := hdiff
  rcases Finset.mem_sdiff.mp hq with ⟨hq_mem, hq_not⟩
  refine ⟨q, hq_mem, ?_⟩
  intro g hg hband
  exact hq_not (Finset.mem_filter.mpr ⟨hq_mem, g, hg, hband⟩)

/-- End position `last + w` of a non-empty offset list (and `0` for `[]`). -/
private def lastEnd (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | [a] => a + w
  | _ :: b :: rest => lastEnd w (b :: rest)

private lemma lastEnd_le_of_disj {w W : ℕ} :
    ∀ js : List ℕ, IsDisjointWindows w W js → lastEnd w js ≤ W := by
  intro js
  induction js with
  | nil => intro _; simp [lastEnd]
  | cons a rest ih =>
    intro hd
    cases rest with
    | nil => exact hd
    | cons b rest' => exact ih hd.2

private lemma lastEnd_map_sub {w d : ℕ} :
    ∀ js : List ℕ, (∀ x ∈ js, d ≤ x) → js ≠ [] →
      lastEnd w (js.map (· - d)) + d = lastEnd w js := by
  intro js
  induction js with
  | nil => intro _ h; exact absurd rfl h
  | cons a rest ih =>
    intro hge _
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, lastEnd]
      have := hge a (by simp); omega
    | cons b rest' =>
      simp only [List.map_cons, lastEnd]
      exact ih (fun x hx => hge x (by simp [hx])) (List.cons_ne_nil _ _)

private lemma windowGapsAux_map_sub {w d : ℕ} :
    ∀ js : List ℕ, (∀ x ∈ js, d ≤ x) →
      windowGapsAux w (js.map (· - d)) = windowGapsAux w js := by
  intro js
  induction js with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro hge
    cases rest with
    | nil => rfl
    | cons b rest' =>
      simp only [List.map_cons, windowGapsAux]
      have ha := hge a (by simp)
      have hb := hge b (by simp)
      congr 1
      · omega
      · exact ih (fun x hx => hge x (by simp [hx]))

/-- Split off the maximal leading cluster of `js` whose consecutive gaps are `< G_lo`. -/
private def splitFirstCluster (w G_lo : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | [a] => ([a], [])
  | a :: b :: rest =>
    if b - (a + w) < G_lo then
      let p := splitFirstCluster w G_lo (b :: rest)
      (a :: p.1, p.2)
    else
      ([a], b :: rest)

private lemma splitFirstCluster_spec {w G_lo : ℕ} :
    ∀ (js : List ℕ), js ≠ [] →
      let p := splitFirstCluster w G_lo js
      p.1 ++ p.2 = js ∧ p.1 ≠ [] ∧
      (∀ W, IsDisjointWindows w W js →
        IsDisjointWindows w (lastEnd w p.1) p.1 ∧
        lastEnd w p.1 ≤ js.headD 0 + p.1.length * (G_lo + w) ∧
        (∀ j_next rest2, p.2 = j_next :: rest2 →
          lastEnd w p.1 + G_lo ≤ j_next ∧
          (j_next - lastEnd w p.1) ∈ windowGapsAux w js ∧
          IsDisjointWindows w W (j_next :: rest2) ∧
          (∀ g ∈ windowGapsAux w (j_next :: rest2), g ∈ windowGapsAux w js))) := by
  intro js
  induction js with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _
    cases rest with
    | nil =>
      refine ⟨rfl, List.cons_ne_nil _ _, ?_⟩
      intro W _
      simp only [splitFirstCluster, lastEnd, IsDisjointWindows, List.headD_cons, List.length_singleton,
        one_mul]
      refine ⟨le_rfl, by omega, fun _ _ h => by cases h⟩
    | cons b rest' =>
      by_cases hgap : b - (a + w) < G_lo
      · obtain ⟨happ, hc1ne, hrest⟩ := ih (List.cons_ne_nil b rest')
        dsimp only [splitFirstCluster]
        simp only [hgap, ↓reduceIte]
        set p := splitFirstCluster w G_lo (b :: rest')
        refine ⟨by simp [happ], List.cons_ne_nil _ _, ?_⟩
        intro W hd
        obtain ⟨hd1, hlen1, hnext1⟩ := hrest W hd.2
        have hp1_cons : ∃ x xs, p.1 = x :: xs := List.exists_cons_of_ne_nil hc1ne
        rcases hp1_cons with ⟨x, xs, hpx⟩
        have hx_eq : x = b := by
          have := happ; rw [hpx, List.cons_append] at this; exact (List.cons.inj this).1
        subst hx_eq
        have hlast_eq : lastEnd w (a :: p.1) = lastEnd w p.1 := by rw [hpx]; rfl
        refine ⟨?_, ?_, ?_⟩
        · rw [hlast_eq, hpx]; exact ⟨hd.1, by rwa [← hpx]⟩
        · rw [hlast_eq, List.headD_cons, List.length_cons]
          simp only [List.headD_cons] at hlen1
          have ha_le_x : a + w ≤ x := hd.1
          have hx_le : x ≤ a + (G_lo + w) := by omega
          calc lastEnd w p.1 ≤ x + p.1.length * (G_lo + w) := hlen1
            _ ≤ a + (G_lo + w) + p.1.length * (G_lo + w) := by omega
            _ = a + (p.1.length + 1) * (G_lo + w) := by ring
        · intro j_next rest2 hc2
          obtain ⟨hgl, hgmem, hd2, hsubg⟩ := hnext1 j_next rest2 hc2
          rw [hlast_eq]
          refine ⟨hgl, ?_, hd2, ?_⟩
          · simp only [windowGapsAux, List.mem_cons]; exact Or.inr hgmem
          · intro g hg; simp only [windowGapsAux, List.mem_cons]; exact Or.inr (hsubg g hg)
      · dsimp only [splitFirstCluster]
        simp only [hgap, ↓reduceIte]
        refine ⟨rfl, List.cons_ne_nil _ _, ?_⟩
        intro W hd
        simp only [lastEnd, IsDisjointWindows, List.headD_cons, List.length_singleton, one_mul]
        refine ⟨le_rfl, by omega, ?_⟩
        intro j_next rest2 hEq
        obtain ⟨rfl, rfl⟩ := List.cons.inj hEq
        have ha_le : a + w ≤ b := hd.1
        refine ⟨by omega, ?_, hd.2, ?_⟩
        · simp [windowGapsAux]
        · intro g hg; simp only [windowGapsAux, List.mem_cons]; exact Or.inr hg

/-- **Non-Asymptotic Multi-Cluster Pushforward Chain (`syr_cluster_chain_dyadicOddMod3`)**:
by strong induction on `js.length`, pushes across alternating clusters (width `≤ W_max`,
via `syr_short_block_pushforward`) and inter-cluster gaps (`≥ G_hi`, via `syr_any_gap_pushforward`
resetting modulus back to `G_lo`), telescoping BOTH lower and upper `log Y` invariants! -/
private lemma syr_cluster_chain_dyadicOddMod3
    {A : ℕ} (_hA : 1 ≤ A) {ρ D_A L_0 C_gap : ℝ}
    (_hρ0 : 0 < ρ) (hDA_pos : 0 < D_A) (hCgap_pos : 0 < C_gap)
    (hgap_pf :
      ∀ {Y g m₀ m₁ K_tail : ℕ} {L_out : ℝ},
        L_0 ≤ L_out → 1 ≤ m₁ → m₁ ≤ g → (m₁ : ℝ) ≤ ρ * Real.log (Y : ℝ) →
        m₀ ^ 2 ≤ 100 * g → m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ → 1 ≤ K_tail →
        L_out + (g : ℝ) * Real.log (4 / 3 : ℝ) +
            D_A * Real.sqrt (Real.log (Y : ℝ) * Real.log (Real.log (Y : ℝ))) +
            8 * ρ * Real.log (Y : ℝ) + (K_tail : ℝ) + 12 ≤ Real.log (Y : ℝ) →
        Real.sqrt (Real.log (Y : ℝ)) * Real.log 3 + 3 ≤ L_out / 2 →
        2 * ρ * Real.log (Y : ℝ) + 3 ≤ (1 / 5 : ℝ) * L_out / Real.log 2 →
        ∀ (Z₀ : ZMod (3 ^ m₀)) (E_out : ℕ → Prop) {p_out ε_out : ℝ},
          0 ≤ p_out → p_out ≤ 1 → 0 ≤ ε_out →
          (∀ (Y_next : ℕ) (Z₁ : ZMod (3 ^ m₁)),
            L_out ≤ Real.log (Y_next : ℝ) →
            Real.log (Y_next : ℝ) ≤ Real.log (Y : ℝ) + (g : ℝ) * Real.log (3 / 2 : ℝ) →
            |probDyadicOddMod3 Y_next m₁ Z₁ E_out - p_out| ≤ ε_out) →
          |probDyadicOddMod3 Y m₀ Z₀ (fun N => E_out (syracuseIter g N)) - p_out| ≤
            ε_out + C_gap * (L_out ^ (-(A : ℝ)) + (m₁ : ℝ) ^ (-(A : ℝ))) +
              48 * Real.exp (-(L_out / 2)) + 2 * (3 / 4 : ℝ) ^ K_tail +
              34 * Real.exp (-(L_out / 100)))
    {w G_lo G_hi r_max K_tail : ℕ} {L_floor L_top Δ_step : ℝ}
    (hw1 : 1 ≤ w) (hGlo1 : 1 ≤ G_lo) (_hGlo_le_hi : G_lo ≤ G_hi) (hKt1 : 1 ≤ K_tail)
    (hLfl_L0 : L_0 ≤ L_floor) (hLfl_400 : 400 ≤ L_floor) (hLfl_le_top : L_floor ≤ L_top)
    (hGlo_rho : (G_lo : ℝ) ≤ ρ * L_floor)
    (hW_sq : (G_lo + (r_max + 1) * (G_lo + w)) ^ 2 ≤ 100 * G_hi)
    (hW_sqrt : G_lo + (r_max + 1) * (G_lo + w) ≤ ⌊Real.sqrt (min 1 (100 * ρ) * L_floor)⌋₊)
    (hW_fifth : ((r_max + 1) * (G_lo + w) : ℝ) ≤ (1 / 5 : ℝ) * L_floor / Real.log 2)
    (hcap_log : Real.log (8 * ((3 ^ (G_lo + (r_max + 1) * (G_lo + w)) : ℕ) : ℝ) *
        ((2 ^ (4 * ((r_max + 1) * (G_lo + w)) + K_tail) : ℕ) : ℝ)) ≤ L_floor)
    (hsqrt_half : Real.sqrt L_top * Real.log 3 + 3 ≤ L_floor / 2)
    (hrho_Lfl : 2 * ρ * L_top + 3 ≤ (1 / 5 : ℝ) * L_floor / Real.log 2)
    (hΔ : 3 * ((r_max + 1) * (G_lo + w) : ℝ) + D_A * Real.sqrt (L_top * Real.log L_top) +
        8 * ρ * L_top + 2 * (K_tail : ℝ) + 16 ≤ Δ_step)
    (Q : List ℕ → Prop) :
    let W_max := (r_max + 1) * (G_lo + w)
    let ε_step : ℝ :=
      80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
          Real.exp (-L_floor) +
        C_gap * (L_floor ^ (-(A : ℝ)) + (G_lo : ℝ) ^ (-(A : ℝ))) +
        48 * Real.exp (-(L_floor / 2)) + 4 * (3 / 4 : ℝ) ^ K_tail +
        68 * Real.exp (-(L_floor / 100))
    ∀ (n : ℕ), n ≤ r_max →
      ∀ (js : List ℕ) (k Y m₀ : ℕ) (Z₀ : ZMod (3 ^ m₀)),
        js.length ≤ n →
        IsDisjointWindows w k js →
        (js ≠ [] → js.headD 0 < G_lo) →
        (∀ g ∈ windowGapsAux w js, ¬ (G_lo ≤ g ∧ g < G_hi)) →
        m₀ ≤ G_lo →
        L_floor + (lastEnd w js : ℝ) * Real.log (4 / 3 : ℝ) + (js.length : ℝ) * Δ_step ≤ Real.log (Y : ℝ) →
        Real.log (Y : ℝ) + (lastEnd w js : ℝ) * Real.log (3 / 2 : ℝ) ≤ L_top →
        |probDyadicOddMod3 Y m₀ Z₀ (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) -
          (syrTupleLaw w Q) ^ js.length| ≤ (js.length : ℝ) * ε_step := by
  intro W_max ε_step n
  have hLfl_pos : 0 < L_floor := by linarith only [hLfl_400]
  have hLtop_pos : 0 < L_top := by linarith only [hLfl_pos, hLfl_le_top]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 3 / 4 := by have := Real.log_two_lt_d9; linarith
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hΔ_nn : 0 ≤ Δ_step := by
    have h1 : 0 ≤ 3 * ((r_max + 1) * (G_lo + w) : ℝ) + D_A * Real.sqrt (L_top * Real.log L_top) +
        8 * ρ * L_top + 2 * (K_tail : ℝ) + 16 := by positivity
    linarith only [hΔ, h1]
  have hε_nn : 0 ≤ ε_step := by
    dsimp only [ε_step]
    have h1 : 0 ≤ C_gap * (L_floor ^ (-(A : ℝ)) + (G_lo : ℝ) ^ (-(A : ℝ))) := by positivity
    have h2 : 0 ≤ 80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
        Real.exp (-L_floor) := by positivity
    have h3 : 0 ≤ 48 * Real.exp (-(L_floor / 2)) + 4 * (3 / 4 : ℝ) ^ K_tail + 68 * Real.exp (-(L_floor / 100)) := by
      positivity
    linarith only [h1, h2, h3]
  have hsqrt_le : G_lo + W_max ≤ ⌊Real.sqrt L_floor⌋₊ := by
    refine le_trans hW_sqrt (Nat.floor_mono (Real.sqrt_le_sqrt ?_))
    have h1 : min 1 (100 * ρ) ≤ 1 := min_le_left _ _
    nlinarith only [h1, hLfl_pos]
  induction n with
  | zero =>
    intro _ js k Y m₀ Z₀ hlen _ _ _ hm₀ hY_lo _
    have hnil : js = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, List.length_nil, pow_zero,
      Nat.cast_zero, zero_mul]
    have hLY_ge : L_floor ≤ Real.log (Y : ℝ) := by simp [lastEnd] at hY_lo; exact hY_lo
    have hY_ge8 : 8 * 3 ^ m₀ ≤ Y := by
      have h1 : 8 * ((3 ^ m₀ : ℕ) : ℝ) ≤ 8 * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
          ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) := by
        have h3le : ((3 ^ m₀ : ℕ) : ℝ) ≤ ((3 ^ (G_lo + W_max) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
        have h2ge1 : (1 : ℝ) ≤ ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_two_pow
        nlinarith only [h3le, h2ge1, show (0 : ℝ) ≤ ((3 ^ (G_lo + W_max) : ℕ) : ℝ) by positivity]
      have hexp := Real.exp_le_exp.mpr (le_trans hcap_log hLY_ge)
      have hYpos : (0 : ℝ) < (Y : ℝ) := by
        have hne : Y ≠ 0 := by rintro rfl; simp at hLY_ge; linarith only [hLfl_400, hLY_ge]
        exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      rw [Real.exp_log (by positivity), Real.exp_log hYpos] at hexp
      have hR : 8 * ((3 ^ m₀ : ℕ) : ℝ) ≤ (Y : ℝ) := le_trans h1 hexp
      exact_mod_cast hR
    have hcard_pos : 0 < (dyadicOddMod3 Y m₀ Z₀).card := card_dyadicOddMod3_pos hY_ge8 Z₀
    have hprob1 : probDyadicOddMod3 Y m₀ Z₀ (fun _ => True) = 1 := by
      unfold probDyadicOddMod3
      simp only [Finset.filter_true]
      exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos))
    rw [hprob1, sub_self, abs_zero]
  | succ m ih =>
    intro hm_le js k Y m₀ Z₀ hlen hdisj hhd hgaps hm₀ hY_lo hY_hi
    by_cases hjs_nil : js = []
    · subst hjs_nil
      exact ih (by omega) [] k Y m₀ Z₀ (by simp) trivial (by simp) (by simp [windowGapsAux]) hm₀ hY_lo hY_hi
    -- Non-empty `js`: split off the leading cluster `c1`!
    set p := splitFirstCluster w G_lo js
    obtain ⟨happ, hc1_ne, hspec⟩ := splitFirstCluster_spec (w := w) (G_lo := G_lo) js hjs_nil
    obtain ⟨hc1_disj, hc1_end_le, hc2_spec⟩ := hspec k hdisj
    set c1 := p.1
    set c2 := p.2
    set W := lastEnd w c1
    have hlen_sum : c1.length + c2.length = js.length := by
      rw [← List.length_append, happ]
    have hc1_pos : 1 ≤ c1.length := List.length_pos_iff.mpr hc1_ne
    have hW_pos : 1 ≤ W := by
      rcases List.exists_cons_of_ne_nil hc1_ne with ⟨a, as, hca⟩
      have h1 : a + w ≤ W := by
        have h2 := hc1_disj; rw [hca] at h2; exact isDisjointWindows_head_add_le as a h2
      omega
    have hW_le_max : W ≤ W_max := by
      have hhd_lt : js.headD 0 < G_lo := hhd hjs_nil
      have hc1_le_rmax : c1.length ≤ r_max := by omega
      dsimp only [W, W_max]
      calc lastEnd w c1 ≤ js.headD 0 + c1.length * (G_lo + w) := hc1_end_le
        _ ≤ (G_lo + w) + r_max * (G_lo + w) := by
            have hmul : c1.length * (G_lo + w) ≤ r_max * (G_lo + w) := Nat.mul_le_mul_right _ hc1_le_rmax
            omega
        _ = (r_max + 1) * (G_lo + w) := by ring
    set S_cap := 4 * W + K_tail
    have hLY_ge_Lfl : L_floor ≤ Real.log (Y : ℝ) := by
      have h1 : 0 ≤ (lastEnd w js : ℝ) * Real.log (4 / 3 : ℝ) + (js.length : ℝ) * Δ_step := by positivity
      linarith only [hY_lo, h1]
    have hLY_400 : 400 ≤ Real.log (Y : ℝ) := le_trans hLfl_400 hLY_ge_Lfl
    have hLY_le_top : Real.log (Y : ℝ) ≤ L_top := by
      have h1 : 0 ≤ (lastEnd w js : ℝ) * Real.log (3 / 2 : ℝ) := by positivity
      linarith only [hY_hi, h1]
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by
      have hne : Y ≠ 0 := by rintro rfl; simp at hLY_400; norm_num at hLY_400
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hW_le_floor : W ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ := by
      refine Nat.le_floor ?_
      have h1 : (W : ℝ) ≤ (W_max : ℝ) := by exact_mod_cast hW_le_max
      have h2 : (1 / 5 : ℝ) * L_floor / Real.log 2 ≤ (1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLY_ge_Lfl (by norm_num)) (le_of_lt hlog2_pos)
      dsimp only [W_max] at h1
      push_cast at h1
      linarith only [h1, hW_fifth, h2]
    have hm0_le_sqrt : m₀ ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ :=
      le_trans (le_trans hm₀ (by omega : G_lo ≤ G_lo + W_max))
        (le_trans hsqrt_le (Nat.floor_mono (Real.sqrt_le_sqrt hLY_ge_Lfl)))
    have hX_cap : 8 * 3 ^ (m₀ + W) * 2 ^ S_cap ≤ Y := by
      have h3le : 3 ^ (m₀ + W) ≤ 3 ^ (G_lo + W_max) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2le : 2 ^ S_cap ≤ 2 ^ (4 * W_max + K_tail) := Nat.pow_le_pow_right (by decide) (by omega)
      have hR1 : ((8 * 3 ^ (m₀ + W) * 2 ^ S_cap : ℕ) : ℝ) ≤
          8 * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) * ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) := by
        have hnat : 8 * 3 ^ (m₀ + W) * 2 ^ S_cap ≤ 8 * 3 ^ (G_lo + W_max) * 2 ^ (4 * W_max + K_tail) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 8 h3le) h2le
        have hcast : ((8 * 3 ^ (m₀ + W) * 2 ^ S_cap : ℕ) : ℝ) ≤
            ((8 * 3 ^ (G_lo + W_max) * 2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
      have hexp := Real.exp_le_exp.mpr (le_trans hcap_log hLY_ge_Lfl)
      rw [Real.exp_log (by positivity), Real.exp_log hY_pos] at hexp
      exact_mod_cast le_trans hR1 hexp
    -- Block-level pattern event `P_c1` and its exact `syrTupleLaw` value!
    let P_c1 : List ℕ → Prop := fun u => ∀ j ∈ c1, Q ((u.drop j).take w)
    have hlaw_c1 : syrTupleLaw W P_c1 = (syrTupleLaw w Q) ^ c1.length :=
      syrTupleLaw_disjoint_windows w Q c1 W hc1_disj
    have hc1_end_le_all : ∀ j ∈ c1, j + w ≤ W := by
      have haux : ∀ (l : List ℕ), IsDisjointWindows w W l → ∀ j ∈ l, j + w ≤ W := by
        intro l; induction l with
        | nil => intro _ _ hj; simp at hj
        | cons a t iht =>
          intro hd j hj
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact isDisjointWindows_head_add_le t j hd
          · cases t with
            | nil => simp at hj'
            | cons b t' => exact iht hd.2 j hj'
      exact haux c1 hc1_disj
    have hP_c1_iff : ∀ N : ℕ, P_c1 (syracuseVals W N) ↔ ∀ j ∈ c1, Q (syracuseVals w (syracuseIter j N)) := by
      intro N
      constructor
      · intro h j hj; have := h j hj; rwa [syracuseVals_drop_take (hc1_end_le_all j hj)] at this
      · intro h j hj; rw [syracuseVals_drop_take (hc1_end_le_all j hj)]; exact h j hj
    -- Error bound for the single short-block step!
    have hblock_err_le :
        80 * ((S_cap + 1 : ℕ) : ℝ) ^ W * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (Y : ℝ) +
          2 * (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) + 34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤
        80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
            Real.exp (-L_floor) +
          2 * (3 / 4 : ℝ) ^ K_tail + 34 * Real.exp (-(L_floor / 100)) := by
      have h1 : 80 * ((S_cap + 1 : ℕ) : ℝ) ^ W * ((3 ^ (m₀ + W) : ℕ) : ℝ) / (Y : ℝ) ≤
          80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
            Real.exp (-L_floor) := by
        have hScap_le : ((S_cap + 1 : ℕ) : ℝ) ^ W ≤ ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max := by
          have hb : (1 : ℝ) ≤ ((4 * W_max + K_tail + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * W_max + K_tail + 1)
          calc ((S_cap + 1 : ℕ) : ℝ) ^ W
              ≤ ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : S_cap + 1 ≤ 4 * W_max + K_tail + 1)) W
            _ ≤ ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max := pow_le_pow_right₀ hb hW_le_max
        have h3le : ((3 ^ (m₀ + W) : ℕ) : ℝ) ≤ ((3 ^ (G_lo + W_max) : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
        have hYinv : (Y : ℝ)⁻¹ ≤ Real.exp (-L_floor) := by
          rw [Real.exp_neg, inv_le_inv₀ hY_pos (Real.exp_pos _)]
          have := Real.exp_le_exp.mpr hLY_ge_Lfl
          rwa [Real.exp_log hY_pos] at this
        rw [div_eq_mul_inv]
        have hnum : 80 * ((S_cap + 1 : ℕ) : ℝ) ^ W * ((3 ^ (m₀ + W) : ℕ) : ℝ) ≤
            80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hScap_le (by norm_num)) h3le (by positivity) (by positivity)
        exact mul_le_mul hnum hYinv (by positivity) (by positivity)
      have h2 : 2 * (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) ≤ 2 * (3 / 4 : ℝ) ^ K_tail := by
        have hrew : (2 : ℝ) ^ W * (3 / 4 : ℝ) ^ (S_cap + 1) =
            ((2 : ℝ) * (3 / 4 : ℝ) ^ 4) ^ W * (3 / 4 : ℝ) ^ K_tail * (3 / 4 : ℝ) := by
          dsimp only [S_cap]; rw [pow_succ, pow_add, pow_mul, mul_pow]; ring
        have hbase1 : ((2 : ℝ) * (3 / 4 : ℝ) ^ 4) ^ W ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        rw [mul_assoc, hrew]
        have hKnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ K_tail := by positivity
        nlinarith only [hbase1, hKnn]
      have h3 : 34 * (Y : ℝ) ^ (-(1 / 100 : ℝ)) ≤ 34 * Real.exp (-(L_floor / 100)) := by
        rw [Real.rpow_def_of_pos hY_pos]
        have hle : Real.log (Y : ℝ) * (-(1 / 100 : ℝ)) ≤ -(L_floor / 100) := by linarith only [hLY_ge_Lfl]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (by norm_num)
      linarith only [h1, h2, h3]
    -- Split `c2 = []` (final cluster!) vs `c2 = j_next :: rest2` (gap `g ≥ G_hi` + IH)!
    cases hc2_eq : c2 with
    | nil =>
      have hc1_eq_js : c1 = js := by rw [← happ, hc2_eq, List.append_nil]
      have hpf := syr_short_block_pushforward hW_pos (show W ≤ S_cap by dsimp only [S_cap]; omega)
        hLY_400 hW_le_floor hm0_le_sqrt hX_cap Z₀ P_c1 (fun _ => True) (p_out := 1) (ε_out := 0)
        (by norm_num) (by norm_num) (by norm_num)
        (fun S hS Z_out => by
          have hS_le : S ≤ S_cap := (Finset.mem_Icc.mp hS).2
          have hts_ge : 8 * ((3 ^ (W + m₀) : ℕ) : ℝ) ≤ targetScale W S Y := by
            unfold targetScale
            have h3ge : (1 : ℝ) ≤ ((3 ^ W : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow W 3 (by decide)
            have hX_R : 8 * ((3 ^ (W + m₀) : ℕ) : ℝ) * ((2 ^ S : ℕ) : ℝ) ≤ (Y : ℝ) := by
              have hnat : 8 * 3 ^ (W + m₀) * 2 ^ S ≤ Y := by
                rw [add_comm W m₀]
                exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hS_le)) hX_cap
              have hcast : ((8 * 3 ^ (W + m₀) * 2 ^ S : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hnat
              simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            push_cast at h3ge hX_R ⊢
            nlinarith only [h3ge, hX_R, hY_pos]
          have hY1_ge8 : 8 * 3 ^ (W + m₀) ≤ ⌊targetScale W S Y⌋₊ :=
            Nat.le_floor (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hts_ge)
          have hcard_pos := card_dyadicOddMod3_pos hY1_ge8 Z_out
          have hprob1 : probDyadicOddMod3 ⌊targetScale W S Y⌋₊ (W + m₀) Z_out (fun _ => True) = 1 := by
            unfold probDyadicOddMod3; simp only [Finset.filter_true]
            exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard_pos))
          rw [hprob1, sub_self, abs_zero])
      have hev_eq : (fun N => P_c1 (syracuseVals W N) ∧ True) =
          (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) := by
        funext N; apply propext; simp only [and_true, hP_c1_iff, hc1_eq_js]
      rw [hev_eq, hlaw_c1, hc1_eq_js, mul_one, zero_add] at hpf
      have hle1 : (1 : ℝ) * ε_step ≤ (js.length : ℝ) * ε_step :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ js.length by omega)) hε_nn
      have hrest_nn : 0 ≤ C_gap * (L_floor ^ (-(A : ℝ)) + (G_lo : ℝ) ^ (-(A : ℝ))) +
          48 * Real.exp (-(L_floor / 2)) + 2 * (3 / 4 : ℝ) ^ K_tail + 34 * Real.exp (-(L_floor / 100)) := by
        positivity
      dsimp only [ε_step] at hle1 ⊢
      linarith only [hpf, hblock_err_le, hle1, hrest_nn]
    | cons j_next rest2 =>
      obtain ⟨hW_gap, hgap_mem, hc2_disj, hc2_gaps_sub⟩ := hc2_spec j_next rest2 hc2_eq
      set g := j_next - W
      have hg_ge_Glo : G_lo ≤ g := by omega
      have hg_ge_Ghi : G_hi ≤ g := by
        have hnot := hgaps g hgap_mem
        omega
      set c2' : List ℕ := (j_next :: rest2).map (· - j_next)
      have hc2'_len : c2'.length = c2.length := by rw [hc2_eq]; exact List.length_map _
      have hc2'_le_m : c2'.length ≤ m := by omega
      have hge_jnext : ∀ x ∈ j_next :: rest2, j_next ≤ x :=
        isDisjointWindows_mem_ge rest2 j_next hc2_disj
      have hc2'_disj : IsDisjointWindows w (k - j_next) c2' := by
        have haux : ∀ (l : List ℕ), (∀ x ∈ l, j_next ≤ x) → IsDisjointWindows w k l →
            IsDisjointWindows w (k - j_next) (l.map (· - j_next)) := by
          intro l; induction l with
          | nil => intro _ _; trivial
          | cons a t iht =>
            intro hge hd
            cases t with
            | nil =>
              simp only [List.map_cons, List.map_nil, IsDisjointWindows] at hd ⊢
              have := hge a (by simp); omega
            | cons b t' =>
              simp only [List.map_cons, IsDisjointWindows] at hd ⊢
              have ha := hge a (by simp); have hb := hge b (by simp)
              exact ⟨by omega, iht (fun x hx => hge x (by simp [hx])) hd.2⟩
        exact haux (j_next :: rest2) hge_jnext hc2_disj
      have hc2'_hd : c2' ≠ [] → c2'.headD 0 < G_lo := by
        intro _; simp only [c2', List.map_cons, List.headD_cons, Nat.sub_self]; omega
      have hc2'_gaps : ∀ g' ∈ windowGapsAux w c2', ¬ (G_lo ≤ g' ∧ g' < G_hi) := by
        intro g' hg'
        rw [windowGapsAux_map_sub (j_next :: rest2) hge_jnext] at hg'
        exact hgaps g' (hc2_gaps_sub g' hg')
      have hlast_js : lastEnd w js = lastEnd w (j_next :: rest2) := by
        have haux : ∀ (l₁ l₂ : List ℕ), l₂ ≠ [] → lastEnd w (l₁ ++ l₂) = lastEnd w l₂ := by
          intro l₁; induction l₁ with
          | nil => intro _ _; rfl
          | cons a t iht =>
            intro l₂ hl₂
            cases t with
            | nil =>
              rcases List.exists_cons_of_ne_nil hl₂ with ⟨b, bs, rfl⟩
              rfl
            | cons b t' => exact iht l₂ hl₂
        rw [← happ, hc2_eq]; exact haux c1 (j_next :: rest2) (List.cons_ne_nil _ _)
      have hlast_c2' : lastEnd w c2' + j_next = lastEnd w js := by
        rw [hlast_js]; exact lastEnd_map_sub (j_next :: rest2) hge_jnext (List.cons_ne_nil _ _)
      have hj_next_eq : j_next = W + g := by omega
      -- Target downstream event `E_term` and gap-shifted event `E_out`!
      let E_term : ℕ → Prop := fun M => ∀ j' ∈ c2', Q (syracuseVals w (syracuseIter j' M))
      let E_out : ℕ → Prop := fun M => E_term (syracuseIter g M)
      set p_out : ℝ := (syrTupleLaw w Q) ^ c2'.length
      have hp0 : 0 ≤ p_out := pow_nonneg (syrTupleLaw_nonneg w Q) _
      have hp1 : p_out ≤ 1 := pow_le_one₀ (syrTupleLaw_nonneg w Q) (syrTupleLaw_le_one w Q)
      set ε_gap : ℝ := (c2'.length : ℝ) * ε_step +
        C_gap * (L_floor ^ (-(A : ℝ)) + (G_lo : ℝ) ^ (-(A : ℝ))) +
        48 * Real.exp (-(L_floor / 2)) + 2 * (3 / 4 : ℝ) ^ K_tail +
        34 * Real.exp (-(L_floor / 100))
      have hεgap_nn : 0 ≤ ε_gap := by
        dsimp only [ε_gap]
        have h1 : 0 ≤ (c2'.length : ℝ) * ε_step := mul_nonneg (Nat.cast_nonneg _) hε_nn
        have h2 : 0 ≤ C_gap * (L_floor ^ (-(A : ℝ)) + (G_lo : ℝ) ^ (-(A : ℝ))) := by positivity
        have h3 : 0 ≤ 48 * Real.exp (-(L_floor / 2)) + 2 * (3 / 4 : ℝ) ^ K_tail +
            34 * Real.exp (-(L_floor / 100)) := by positivity
        linarith only [h1, h2, h3]
      -- For every `S ∈ Icc W S_cap` and `Z_out`, push across gap `g` via `hgap_pf` and invoke `ih`!
      have hnext_block : ∀ S ∈ Finset.Icc W S_cap, ∀ Z_out : ZMod (3 ^ (W + m₀)),
          |probDyadicOddMod3 ⌊targetScale W S Y⌋₊ (W + m₀) Z_out E_out - p_out| ≤ ε_gap := by
        intro S hS Z_out
        obtain ⟨hS_lo, hS_hi⟩ := Finset.mem_Icc.mp hS
        set Y₁ := ⌊targetScale W S Y⌋₊
        have hts_eq : targetScale W S Y = ((3 ^ W : ℕ) : ℝ) * (Y : ℝ) / ((2 ^ S : ℕ) : ℝ) := by
          unfold targetScale; push_cast; ring
        have hts_ge : (Y : ℝ) / ((2 ^ S_cap : ℕ) : ℝ) ≤ targetScale W S Y := by
          rw [hts_eq]
          have h3ge1 : (1 : ℝ) ≤ ((3 ^ W : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow W 3 (by decide)
          have h2le : ((2 ^ S : ℕ) : ℝ) ≤ ((2 ^ S_cap : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide) hS_hi
          calc (Y : ℝ) / ((2 ^ S_cap : ℕ) : ℝ)
              ≤ (Y : ℝ) / ((2 ^ S : ℕ) : ℝ) := div_le_div_of_nonneg_left (le_of_lt hY_pos) (by positivity) h2le
            _ ≤ ((3 ^ W : ℕ) : ℝ) * (Y : ℝ) / ((2 ^ S : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (by nlinarith only [h3ge1, hY_pos]) (by positivity)
        have hts_ge2 : 2 ≤ targetScale W S Y := by
          have h2le_nat : 2 * 2 ^ S_cap ≤ Y := by
            have h1 : 1 ≤ 3 ^ (m₀ + W) := Nat.one_le_pow _ 3 (by decide)
            have h2 : 8 * 2 ^ S_cap ≤ 8 * 3 ^ (m₀ + W) * 2 ^ S_cap := by
              rw [mul_assoc]; exact Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_left _ h1)
            omega
          have h2leY : 2 * ((2 ^ S_cap : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast h2le_nat
          have h1 : 2 ≤ (Y : ℝ) / ((2 ^ S_cap : ℕ) : ℝ) :=
            (le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ S_cap : ℕ) : ℝ))).mpr h2leY
          linarith only [h1, hts_ge]
        have hfl_ge : targetScale W S Y / 2 ≤ (Y₁ : ℝ) := by
          have := Nat.lt_floor_add_one (targetScale W S Y); linarith only [this, hts_ge2]
        have hfl_le : (Y₁ : ℝ) ≤ targetScale W S Y := Nat.floor_le (by linarith only [hts_ge2])
        have hY1_pos : (0 : ℝ) < (Y₁ : ℝ) := by linarith only [hts_ge2, hfl_ge]
        have hLY1_lo : Real.log (Y : ℝ) - (3 * (W : ℝ) + (K_tail : ℝ) + 1) ≤ Real.log (Y₁ : ℝ) := by
          have h1 : (Y : ℝ) / (2 * ((2 ^ S_cap : ℕ) : ℝ)) ≤ (Y₁ : ℝ) := by
            have hdiv : (Y : ℝ) / (2 * ((2 ^ S_cap : ℕ) : ℝ)) = ((Y : ℝ) / ((2 ^ S_cap : ℕ) : ℝ)) / 2 := by ring
            linarith only [hdiv, hts_ge, hfl_ge]
          have h2 := Real.log_le_log (by positivity) h1
          rw [Real.log_div (ne_of_gt hY_pos) (by positivity), Real.log_mul (by norm_num) (by positivity)] at h2
          push_cast at h2; rw [Real.log_pow] at h2
          have hScap_log2 : (S_cap : ℝ) * Real.log 2 ≤ 3 * (W : ℝ) + (K_tail : ℝ) := by
            have hSc : (S_cap : ℝ) = 4 * (W : ℝ) + (K_tail : ℝ) := by exact_mod_cast rfl
            rw [hSc]; nlinarith only [hlog2_lt, show (0 : ℝ) ≤ (W : ℝ) by positivity, show (0 : ℝ) ≤ (K_tail : ℝ) by positivity]
          linarith only [h2, hScap_log2, hlog2_lt]
        have hLY1_hi : Real.log (Y₁ : ℝ) ≤ Real.log (Y : ℝ) + (W : ℝ) * Real.log (3 / 2 : ℝ) := by
          have hts_hi : targetScale W S Y ≤ (Y : ℝ) * (3 / 2 : ℝ) ^ W := by
            rw [hts_eq]
            have h2ge : ((2 ^ W : ℕ) : ℝ) ≤ ((2 ^ S : ℕ) : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right (by decide) hS_lo
            calc ((3 ^ W : ℕ) : ℝ) * (Y : ℝ) / ((2 ^ S : ℕ) : ℝ)
                ≤ ((3 ^ W : ℕ) : ℝ) * (Y : ℝ) / ((2 ^ W : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) h2ge
              _ = (Y : ℝ) * (3 / 2 : ℝ) ^ W := by push_cast; rw [div_pow]; ring
          have h2 := Real.log_le_log hY1_pos (le_trans hfl_le hts_hi)
          rw [Real.log_mul (ne_of_gt hY_pos) (by positivity), Real.log_pow] at h2
          exact h2
        have hLY1_le_top : Real.log (Y₁ : ℝ) ≤ L_top := by
          have hW_le_last : (W : ℝ) ≤ (lastEnd w js : ℝ) := by
            exact_mod_cast (show W ≤ lastEnd w js by omega)
          have h1 : (W : ℝ) * Real.log (3 / 2 : ℝ) ≤ (lastEnd w js : ℝ) * Real.log (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hW_le_last (le_of_lt hlog32_pos)
          linarith only [hLY1_hi, hY_hi, h1]
        set L_out : ℝ := L_floor + (lastEnd w c2' : ℝ) * Real.log (4 / 3 : ℝ) + (c2'.length : ℝ) * Δ_step
        have hLout_ge_fl : L_floor ≤ L_out := by
          dsimp only [L_out]
          have h1 : 0 ≤ (lastEnd w c2' : ℝ) * Real.log (4 / 3 : ℝ) + (c2'.length : ℝ) * Δ_step := by positivity
          linarith only [h1]
        have hLout_L0 : L_0 ≤ L_out := le_trans hLfl_L0 hLout_ge_fl
        -- Check `L_out` budget for `hgap_pf` at `Y₁`!
        have hbudget_Y1 : L_out + (g : ℝ) * Real.log (4 / 3 : ℝ) +
            D_A * Real.sqrt (Real.log (Y₁ : ℝ) * Real.log (Real.log (Y₁ : ℝ))) +
            8 * ρ * Real.log (Y₁ : ℝ) + (K_tail : ℝ) + 12 ≤ Real.log (Y₁ : ℝ) := by
          have hlen_step : (c2'.length : ℝ) + 1 ≤ (js.length : ℝ) := by
            exact_mod_cast (show c2'.length + 1 ≤ js.length by omega)
          have hlast_split : (lastEnd w c2' : ℝ) + (g : ℝ) ≤ (lastEnd w js : ℝ) := by
            exact_mod_cast (show lastEnd w c2' + g ≤ lastEnd w js by omega)
          have hW_R : (W : ℝ) ≤ ((r_max + 1) * (G_lo + w) : ℝ) := by
            have : (W : ℝ) ≤ (W_max : ℝ) := by exact_mod_cast hW_le_max
            dsimp only [W_max] at this; push_cast at this; exact this
          have hLY1_ge_fl_aux : 1 ≤ Real.log (Y₁ : ℝ) := by
            have h1 : (3 * (W : ℝ) + (K_tail : ℝ) + 1) ≤ Δ_step := by
              have h2 : 0 ≤ D_A * Real.sqrt (L_top * Real.log L_top) + 8 * ρ * L_top + (K_tail : ℝ) := by positivity
              linarith only [hΔ, hW_R, h2]
            have h2 : (1 : ℝ) * Δ_step ≤ (js.length : ℝ) * Δ_step :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (show 1 ≤ js.length by omega)) hΔ_nn
            have h3 : 0 ≤ (lastEnd w js : ℝ) * Real.log (4 / 3 : ℝ) := by positivity
            linarith only [hLY1_lo, hY_lo, h1, h2, h3, hLfl_400]
          have hsqrt_mono : Real.sqrt (Real.log (Y₁ : ℝ) * Real.log (Real.log (Y₁ : ℝ))) ≤
              Real.sqrt (L_top * Real.log L_top) := by
            refine Real.sqrt_le_sqrt ?_
            have hlog_le : Real.log (Real.log (Y₁ : ℝ)) ≤ Real.log L_top :=
              Real.log_le_log (by linarith only [hLY1_ge_fl_aux]) hLY1_le_top
            have hlog_nn : 0 ≤ Real.log (Real.log (Y₁ : ℝ)) :=
              Real.log_nonneg hLY1_ge_fl_aux
            exact mul_le_mul hLY1_le_top hlog_le hlog_nn (le_of_lt hLtop_pos)
          have hD_le : D_A * Real.sqrt (Real.log (Y₁ : ℝ) * Real.log (Real.log (Y₁ : ℝ))) ≤
              D_A * Real.sqrt (L_top * Real.log L_top) :=
            mul_le_mul_of_nonneg_left hsqrt_mono (le_of_lt hDA_pos)
          have hrho_le : 8 * ρ * Real.log (Y₁ : ℝ) ≤ 8 * ρ * L_top :=
            mul_le_mul_of_nonneg_left hLY1_le_top (by positivity)
          have hlast_mul : ((lastEnd w c2' : ℝ) + (g : ℝ)) * Real.log (4 / 3 : ℝ) ≤
              (lastEnd w js : ℝ) * Real.log (4 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hlast_split (le_of_lt hlog43_pos)
          have hlen_mul : ((c2'.length : ℝ) + 1) * Δ_step ≤ (js.length : ℝ) * Δ_step :=
            mul_le_mul_of_nonneg_right hlen_step hΔ_nn
          dsimp only [L_out]
          linarith only [hLY1_lo, hY_lo, hΔ, hW_R, hD_le, hrho_le, hlast_mul, hlen_mul]
        have hLY1_ge_fl : L_floor ≤ Real.log (Y₁ : ℝ) := by
          have h1 : 0 ≤ (g : ℝ) * Real.log (4 / 3 : ℝ) +
              D_A * Real.sqrt (Real.log (Y₁ : ℝ) * Real.log (Real.log (Y₁ : ℝ))) +
              8 * ρ * Real.log (Y₁ : ℝ) + (K_tail : ℝ) + 12 := by
            have hLY1_nn : 0 ≤ Real.log (Y₁ : ℝ) := Real.log_natCast_nonneg Y₁
            positivity
          linarith only [hbudget_Y1, hLout_ge_fl, h1]
        have hm_after_sq : (W + m₀) ^ 2 ≤ 100 * g := by
          have h1 : W + m₀ ≤ G_lo + (r_max + 1) * (G_lo + w) := by dsimp only [W_max] at hW_le_max; omega
          calc (W + m₀) ^ 2 ≤ (G_lo + (r_max + 1) * (G_lo + w)) ^ 2 := Nat.pow_le_pow_left h1 2
            _ ≤ 100 * G_hi := hW_sq
            _ ≤ 100 * g := Nat.mul_le_mul_left 100 hg_ge_Ghi
        have hm_after_sqrt : W + m₀ ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y₁ : ℝ))⌋₊ := by
          have h1 : W + m₀ ≤ G_lo + (r_max + 1) * (G_lo + w) := by dsimp only [W_max] at hW_le_max; omega
          refine le_trans h1 (le_trans hW_sqrt (Nat.floor_mono (Real.sqrt_le_sqrt ?_)))
          exact mul_le_mul_of_nonneg_left hLY1_ge_fl (le_min (by norm_num) (by positivity))
        have hres_gap := hgap_pf hLout_L0 hGlo1 hg_ge_Glo
          (le_trans hGlo_rho (mul_le_mul_of_nonneg_left hLY1_ge_fl (le_of_lt _hρ0)))
          hm_after_sq hm_after_sqrt hKt1 hbudget_Y1
          (by
            have hsq := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hLY1_le_top) (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 3)))
            linarith only [hsq, hsqrt_half, hLout_ge_fl])
          (by
            have h1 : 2 * ρ * Real.log (Y₁ : ℝ) ≤ 2 * ρ * L_top := mul_le_mul_of_nonneg_left hLY1_le_top (by positivity)
            have h2 : (1 / 5 : ℝ) * L_floor / Real.log 2 ≤ (1 / 5 : ℝ) * L_out / Real.log 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLout_ge_fl (by norm_num)) (le_of_lt hlog2_pos)
            linarith only [h1, hrho_Lfl, h2])
          Z_out E_term hp0 hp1 (mul_nonneg (Nat.cast_nonneg _) hε_nn)
          (fun Y_next Z₁ hYN_lo hYN_hi => by
            have hYN_top : Real.log (Y_next : ℝ) + (lastEnd w c2' : ℝ) * Real.log (3 / 2 : ℝ) ≤ L_top := by
              have hsum_R : (W : ℝ) + (g : ℝ) + (lastEnd w c2' : ℝ) = (lastEnd w js : ℝ) := by
                exact_mod_cast (show W + g + lastEnd w c2' = lastEnd w js by omega)
              have hmul : ((W : ℝ) + (g : ℝ) + (lastEnd w c2' : ℝ)) * Real.log (3 / 2 : ℝ) =
                  (lastEnd w js : ℝ) * Real.log (3 / 2 : ℝ) := by rw [hsum_R]
              linarith only [hYN_hi, hLY1_hi, hY_hi, hmul]
            exact ih (by omega) c2' (k - j_next) Y_next G_lo Z₁ hc2'_le_m hc2'_disj hc2'_hd hc2'_gaps le_rfl
              hYN_lo hYN_top)
        -- Monotonicity of error terms from `L_out ≥ L_floor`!
        have hLpow : L_out ^ (-(A : ℝ)) ≤ L_floor ^ (-(A : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hLfl_pos hLout_ge_fl (by linarith only [show (0 : ℝ) ≤ (A : ℝ) by positivity])
        have hexp2 : Real.exp (-(L_out / 2)) ≤ Real.exp (-(L_floor / 2)) :=
          Real.exp_le_exp.mpr (by linarith only [hLout_ge_fl])
        have hexp100 : Real.exp (-(L_out / 100)) ≤ Real.exp (-(L_floor / 100)) :=
          Real.exp_le_exp.mpr (by linarith only [hLout_ge_fl])
        dsimp only [E_out, ε_gap] at hres_gap ⊢
        nlinarith only [hres_gap, hLpow, hexp2, hexp100, hCgap_pos]
      -- Apply `syr_short_block_pushforward` and assemble!
      have hpf := syr_short_block_pushforward hW_pos (show W ≤ S_cap by dsimp only [S_cap]; omega)
        hLY_400 hW_le_floor hm0_le_sqrt hX_cap Z₀ P_c1 E_out hp0 hp1 hεgap_nn hnext_block
      have hev_eq : (fun N => P_c1 (syracuseVals W N) ∧ E_out (syracuseIter W N)) =
          (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) := by
        funext N; apply propext
        rw [hP_c1_iff]
        constructor
        · rintro ⟨hc1_ok, hc2_ok⟩ j hj
          rw [← happ, hc2_eq, List.mem_append] at hj
          rcases hj with hj1 | hj2
          · exact hc1_ok j hj1
          · have hge : j_next ≤ j := hge_jnext j hj2
            have hmem' : j - j_next ∈ c2' := List.mem_map.mpr ⟨j, hj2, rfl⟩
            have hres := hc2_ok (j - j_next) hmem'
            rw [← syracuseIter_add_ev, ← syracuseIter_add_ev, show W + (g + (j - j_next)) = j by omega] at hres
            exact hres
        · intro hall
          refine ⟨fun j hj => hall j (by rw [← happ]; exact List.mem_append_left _ hj), ?_⟩
          intro j' hj'
          rcases List.mem_map.mp hj' with ⟨j, hj2, rfl⟩
          have hge : j_next ≤ j := hge_jnext j hj2
          rw [← syracuseIter_add_ev, ← syracuseIter_add_ev, show W + (g + (j - j_next)) = j by omega]
          exact hall j (by rw [← happ, hc2_eq]; exact List.mem_append_right _ hj2)
      have hprod_law : syrTupleLaw W P_c1 * p_out = (syrTupleLaw w Q) ^ js.length := by
        rw [hlaw_c1]; dsimp only [p_out]; rw [← pow_add, hc2'_len, hlen_sum]
      rw [hev_eq, hprod_law] at hpf
      have hlen_ge : ((c2'.length : ℝ) + 1) * ε_step ≤ (js.length : ℝ) * ε_step :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show c2'.length + 1 ≤ js.length by omega)) hε_nn
      dsimp only [ε_gap, ε_step] at hpf hlen_ge ⊢
      linarith only [hpf, hblock_err_le, hlen_ge]

/-- Elementary asymptotic threshold: `Real.log x ≤ a * x ^ b` eventually for any `a > 0, b > 0`. -/
private lemma eventually_log_le_mul_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ≤ a * x ^ b := by
  have h1 := (isLittleO_log_rpow_atTop hb).bound ha
  filter_upwards [h1, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hnn_log : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hnn_pow : 0 ≤ x ^ b := Real.rpow_nonneg (by linarith) b
  rw [Real.norm_of_nonneg hnn_log, Real.norm_of_nonneg hnn_pow] at hx
  exact hx

/-- Elementary asymptotic threshold: `C * x ^ a ≤ b * x ^ d` eventually for `a < d, b > 0`. -/
private lemma eventually_rpow_le_rpow {C a b d : ℝ} (hb : 0 < b) (had : a < d) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ a ≤ b * x ^ d := by
  have h0 : Filter.Tendsto (fun x : ℝ => C * x ^ (a - d)) Filter.atTop (nhds 0) := by
    have hneg : a - d < 0 := by linarith
    have ht := tendsto_rpow_neg_atTop (show 0 < -(a - d) by linarith)
    have hmul := ht.const_mul C
    rw [mul_zero] at hmul
    refine hmul.congr fun x => ?_
    simp [neg_sub]
  filter_upwards [h0.eventually (gt_mem_nhds hb), Filter.eventually_gt_atTop (0 : ℝ)] with x hx hx0
  have hpow : x ^ a = x ^ (a - d) * x ^ d := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [hpow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_lt hx) (le_of_lt (Real.rpow_pos_of_pos hx0 d))

/-- Standalone asymptotic threshold lemma for `syr_r_tuple_pattern_prob_dyadicOddMod3`. -/
private lemma exists_r_tuple_log_threshold
    {δ ρ D_A L_0 : ℝ} {r A : ℕ}
    (hδ_pos : 0 < δ) (hρ0 : 0 < ρ) (hρ_le_δ : ρ ≤ δ / (200 * ((r + 2 : ℕ) : ℝ)))
    (hDA_pos : 0 < D_A) (hr : 1 ≤ r) :
    let β : ℝ := 1 / (4 : ℝ) ^ (r + 2)
    let cm : ℝ := min 1 (100 * ρ)
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      let L : ℝ := Real.log (X : ℝ)
      max (max L_0 400) (4 / δ * max L_0 400) ≤ L ∧
      16 ≤ L ^ β ∧
      3 * Real.log L + 20 ≤ L ^ β / 2 ∧
      ((2 * r + 3 : ℕ) : ℝ) ^ 2 ≤ 50 * L ^ (2 * β) ∧
      ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 1 ≤ Real.sqrt (cm * (δ / 4) * L) ∧
      ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) ≤ (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 ∧
      Real.sqrt (3 * L) * Real.log 3 + 3 ≤ (δ / 8) * L ∧
      2 * ρ * (3 * L) + 3 ≤ (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 ∧
      ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) * (Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
          8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) + Real.log 3 + 4 * Real.log 2) +
          (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) * Real.log 2 + Real.log 80 ≤ (δ / 8) * L ∧
      ((r + 1 : ℕ) : ℝ) * (3 * ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
          D_A * Real.sqrt (3 * L * Real.log (3 * L)) +
          2 * (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) + 16) ≤ (δ / 8) * L ∧
      ((r + 2 : ℕ) : ℝ) * Real.log L ≤ (δ / 400) * L ∧
      (2 : ℝ) ^ A ≤ L ∧
      (4 / δ) ^ A ≤ L ∧
      100 / ρ ≤ (δ / 4) * L := by
  intro β cm
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hcm_pos : 0 < cm := lt_min one_pos (by positivity)
  have h1 : ∀ᶠ L : ℝ in Filter.atTop, max (max L_0 400) (4 / δ * max L_0 400) ≤ L :=
    Filter.eventually_ge_atTop _
  have h2 : ∀ᶠ L : ℝ in Filter.atTop, 16 ≤ L ^ β :=
    (tendsto_rpow_atTop hβ_pos).eventually (Filter.eventually_ge_atTop 16)
  have h3 : ∀ᶠ L : ℝ in Filter.atTop, 3 * Real.log L + 20 ≤ L ^ β / 2 := by
    have ha := eventually_log_le_mul_rpow (a := 1 / 12) (b := β) (by norm_num) hβ_pos
    have hb := (tendsto_rpow_atTop hβ_pos).eventually (Filter.eventually_ge_atTop (80 : ℝ))
    filter_upwards [ha, hb] with L hL1 hL2; linarith
  have h4 : ∀ᶠ L : ℝ in Filter.atTop, ((2 * r + 3 : ℕ) : ℝ) ^ 2 ≤ 50 * L ^ (2 * β) := by
    have ht := (tendsto_rpow_atTop (show 0 < 2 * β by positivity)).const_mul_atTop (by norm_num : (0 : ℝ) < 50)
    exact ht.eventually (Filter.eventually_ge_atTop _)
  have h5 : ∀ᶠ L : ℝ in Filter.atTop,
      ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 1 ≤ Real.sqrt (cm * (δ / 4) * L) := by
    have ha := eventually_rpow_le_rpow (C := ((2 * r + 3 : ℕ) : ℝ) + 1) (a := 1 / 16)
      (b := Real.sqrt (cm * (δ / 4))) (d := 1 / 2) (Real.sqrt_pos.mpr (by positivity)) (by norm_num)
    filter_upwards [ha, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    have h1pow : (1 : ℝ) ≤ L ^ (1 / 16 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hrt : Real.sqrt (cm * (δ / 4) * L) = Real.sqrt (cm * (δ / 4)) * L ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow L]
    rw [hrt]; linarith only [hL, h1pow]
  have h6 : ∀ᶠ L : ℝ in Filter.atTop,
      ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) ≤ (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 := by
    have ha := eventually_rpow_le_rpow (C := ((2 * r + 2 : ℕ) : ℝ)) (a := 1 / 16)
      (b := (1 / 5 : ℝ) * (δ / 4) / Real.log 2) (d := 1) (by positivity) (by norm_num)
    filter_upwards [ha] with L hL
    rw [Real.rpow_one] at hL
    have heq : (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 = (1 / 5 : ℝ) * (δ / 4) / Real.log 2 * L := by ring
    linarith only [hL, heq]
  have h7 : ∀ᶠ L : ℝ in Filter.atTop, Real.sqrt (3 * L) * Real.log 3 + 3 ≤ (δ / 8) * L := by
    have ha := eventually_rpow_le_rpow (C := Real.sqrt 3 * Real.log 3 + 3) (a := 1 / 2)
      (b := δ / 8) (d := 1) (by positivity) (by norm_num)
    filter_upwards [ha, Filter.eventually_ge_atTop (1 : ℝ)] with L hL hL1
    rw [Real.rpow_one] at hL
    have h1pow : (1 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hrt : Real.sqrt (3 * L) = Real.sqrt 3 * L ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow L]
    rw [hrt]; linarith only [hL, h1pow]
  have h8 : ∀ᶠ L : ℝ in Filter.atTop, 2 * ρ * (3 * L) + 3 ≤ (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 := by
    have hcoeff : 6 * ρ < (1 / 5 : ℝ) * (δ / 4) / Real.log 2 := by
      have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have h1' : 6 * ρ ≤ 6 * (δ / (200 * ((r + 2 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left hρ_le_δ (by norm_num)
      have hr2 : (3 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ r + 2)
      have h2' : 6 * (δ / (200 * ((r + 2 : ℕ) : ℝ))) ≤ δ / 100 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hr2, hδ_pos]
      have h3' : (1 / 20 : ℝ) * δ < (1 / 5 : ℝ) * (δ / 4) / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]; nlinarith only [hlog2_lt1, hδ_pos]
      linarith only [h1', h2', h3', hδ_pos]
    filter_upwards [Filter.eventually_ge_atTop (3 / ((1 / 5 : ℝ) * (δ / 4) / Real.log 2 - 6 * ρ))] with L hL
    have hpos : 0 < (1 / 5 : ℝ) * (δ / 4) / Real.log 2 - 6 * ρ := by linarith only [hcoeff]
    have hmul := (div_le_iff₀ hpos).mp hL
    have heq : (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 = (1 / 5 : ℝ) * (δ / 4) / Real.log 2 * L := by ring
    linarith only [hmul, heq]
  have h9 : ∀ᶠ L : ℝ in Filter.atTop,
      ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) * (Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
        8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) + Real.log 3 + 4 * Real.log 2) +
        (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) * Real.log 2 + Real.log 80 ≤ (δ / 8) * L := by
    have ha := eventually_rpow_le_rpow (C := ((2 * r + 3 : ℕ) : ℝ) * (1 + Real.log 3 + 4 * Real.log 2) +
        (8 * ((r + 3 : ℕ) : ℝ) + 2) * Real.log 2 + Real.log 80) (a := 1 / 8)
      (b := δ / 8) (d := 1) (by positivity) (by norm_num)
    have hb := eventually_log_le_mul_rpow (a := 1) (b := 1 / 16) one_pos (by norm_num)
    have hc := eventually_rpow_le_rpow (C := 8 * ((2 * r + 3 : ℕ) : ℝ) + 8 * ((r + 3 : ℕ) : ℝ) + 4)
      (a := 1 / 16) (b := 1) (d := 1 / 2) one_pos (by norm_num)
    have hd := eventually_log_le_mul_rpow (a := 2) (b := 1 / 16) (by norm_num) (by norm_num)
    filter_upwards [ha, hb, hc, hd, Filter.eventually_ge_atTop (2 : ℝ)] with L hLa hLb hLc _hLd hL2
    rw [Real.rpow_one] at hLa
    have hL1 : (1 : ℝ) ≤ L := by linarith only [hL2]
    have hpow16 : (1 : ℝ) ≤ L ^ (1 / 16 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hpow8 : L ^ (1 / 16 : ℝ) ≤ L ^ (1 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hpow_mul : L ^ (1 / 16 : ℝ) * L ^ (1 / 16 : ℝ) = L ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add (by linarith only [hL2])]; norm_num
    have hlog_le16 : Real.log L ≤ L ^ (1 / 16 : ℝ) := by linarith only [hLb]
    have harg_le : 8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4 ≤
        L ^ (1 / 2 : ℝ) := by
      have h1' : 8 * ((r + 3 : ℕ) : ℝ) * Real.log L ≤ 8 * ((r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le16 (by positivity)
      linarith only [h1', hpow16, hLc]
    have hlog_arg : Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
        8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) ≤ L ^ (1 / 16 : ℝ) := by
      have hpos_arg : 0 < 8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
          8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4 := by
        have hnn : 0 ≤ Real.log L := Real.log_nonneg hL1; positivity
      have h1' : Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) ≤
          (1 / 2 : ℝ) * Real.log L := by
        calc Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4)
            ≤ Real.log (L ^ (1 / 2 : ℝ)) := Real.log_le_log hpos_arg harg_le
          _ = (1 / 2 : ℝ) * Real.log L := Real.log_rpow (by linarith only [hL2]) (1 / 2)
      have hnn : 0 ≤ Real.log L := Real.log_nonneg hL1
      linarith only [h1', hlog_le16, hnn]
    have h1pow8 : (1 : ℝ) ≤ L ^ (1 / 8 : ℝ) := le_trans hpow16 hpow8
    have ht1 : ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) * (Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
        8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) + Real.log 3 + 4 * Real.log 2) ≤
        ((2 * r + 3 : ℕ) : ℝ) * (1 + Real.log 3 + 4 * Real.log 2) * L ^ (1 / 8 : ℝ) := by
      have hbr : Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
          8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) + Real.log 3 + 4 * Real.log 2 ≤
          (1 + Real.log 3 + 4 * Real.log 2) * L ^ (1 / 16 : ℝ) := by
        nlinarith only [hlog_arg, hpow16, hlog3_pos, hlog2_pos]
      have hmul := mul_le_mul_of_nonneg_left hbr (show (0 : ℝ) ≤ ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) by positivity)
      have hrhs : ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) * ((1 + Real.log 3 + 4 * Real.log 2) * L ^ (1 / 16 : ℝ)) =
          ((2 * r + 3 : ℕ) : ℝ) * (1 + Real.log 3 + 4 * Real.log 2) * L ^ (1 / 8 : ℝ) := by
        rw [← hpow_mul]; ring
      linarith only [hmul, hrhs]
    have ht2 : (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) * Real.log 2 ≤
        (8 * ((r + 3 : ℕ) : ℝ) + 2) * Real.log 2 * L ^ (1 / 8 : ℝ) := by
      have hlog8 : Real.log L ≤ L ^ (1 / 8 : ℝ) := le_trans hlog_le16 hpow8
      have hbr : 8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2 ≤ (8 * ((r + 3 : ℕ) : ℝ) + 2) * L ^ (1 / 8 : ℝ) := by
        nlinarith only [hlog8, h1pow8, show (0 : ℝ) ≤ ((r + 3 : ℕ) : ℝ) by positivity]
      have hmul := mul_le_mul_of_nonneg_right hbr (le_of_lt hlog2_pos)
      have hrhs : (8 * ((r + 3 : ℕ) : ℝ) + 2) * L ^ (1 / 8 : ℝ) * Real.log 2 =
          (8 * ((r + 3 : ℕ) : ℝ) + 2) * Real.log 2 * L ^ (1 / 8 : ℝ) := by ring
      linarith only [hmul, hrhs]
    have ht3 : Real.log 80 ≤ Real.log 80 * L ^ (1 / 8 : ℝ) := by
      have h80 : 0 ≤ Real.log 80 := Real.log_nonneg (by norm_num)
      nlinarith only [h80, h1pow8]
    linarith only [ht1, ht2, ht3, hLa]
  have h10 : ∀ᶠ L : ℝ in Filter.atTop,
      ((r + 1 : ℕ) : ℝ) * (3 * ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
        D_A * Real.sqrt (3 * L * Real.log (3 * L)) +
        2 * (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) + 16) ≤ (δ / 8) * L := by
    have ha := eventually_rpow_le_rpow
      (C := ((r + 1 : ℕ) : ℝ) * (3 * ((2 * r + 2 : ℕ) : ℝ) + D_A * Real.sqrt 3 + 16 * ((r + 3 : ℕ) : ℝ) + 20))
      (a := 3 / 4) (b := δ / 8) (d := 1) (by positivity) (by norm_num)
    have hb := eventually_log_le_mul_rpow (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    filter_upwards [ha, hb, Filter.eventually_ge_atTop (3 : ℝ)] with L hLa hLb hL3
    rw [Real.rpow_one] at hLa
    have hL1 : (1 : ℝ) ≤ L := by linarith only [hL3]
    have hlog3L : Real.log (3 * L) ≤ L ^ (1 / 2 : ℝ) := by
      have h3le : 3 * L ≤ L ^ 2 := by nlinarith only [hL3]
      have h2' : Real.log (3 * L) ≤ 2 * Real.log L := by
        calc Real.log (3 * L) ≤ Real.log (L ^ 2) := Real.log_le_log (by linarith only [hL3]) h3le
          _ = 2 * Real.log L := by rw [Real.log_pow]; norm_num
      linarith only [hLb, h2']
    have hrt_le : Real.sqrt (3 * L * Real.log (3 * L)) ≤ Real.sqrt 3 * L ^ (3 / 4 : ℝ) := by
      have h1' : 3 * L * Real.log (3 * L) ≤ 3 * L * L ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlog3L (by linarith only [hL3])
      have h2' : Real.sqrt (3 * L * L ^ (1 / 2 : ℝ)) = Real.sqrt 3 * L ^ (3 / 4 : ℝ) := by
        rw [mul_assoc, Real.sqrt_mul (by norm_num)]
        congr 1
        have hmul : L * L ^ (1 / 2 : ℝ) = L ^ (3 / 2 : ℝ) := by
          conv_lhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add (by linarith only [hL3])]; norm_num
        rw [hmul, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith only [hL3])]; norm_num
      exact le_trans (Real.sqrt_le_sqrt h1') (le_of_eq h2')
    have hpow16_le : L ^ (1 / 16 : ℝ) ≤ L ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hpow12_le : L ^ (1 / 2 : ℝ) ≤ L ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have hlog_le : Real.log L ≤ L ^ (3 / 4 : ℝ) := by
      have hnn : 0 ≤ L ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by linarith only [hL3]) _
      linarith only [hLb, hpow12_le, hnn]
    have h1_le : (1 : ℝ) ≤ L ^ (3 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hr1_nn : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by positivity
    have hsum_le : 3 * ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
        D_A * Real.sqrt (3 * L * Real.log (3 * L)) +
        2 * (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) + 16 ≤
        (3 * ((2 * r + 2 : ℕ) : ℝ) + D_A * Real.sqrt 3 + 16 * ((r + 3 : ℕ) : ℝ) + 20) * L ^ (3 / 4 : ℝ) := by
      have h2r2_nn : (0 : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hr3_nn : (0 : ℝ) ≤ ((r + 3 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hDA_pos, hrt_le, hpow16_le, hlog_le, h1_le, h2r2_nn, hr3_nn]
    have hLa' : ((r + 1 : ℕ) : ℝ) *
        ((3 * ((2 * r + 2 : ℕ) : ℝ) + D_A * Real.sqrt 3 + 16 * ((r + 3 : ℕ) : ℝ) + 20) * L ^ (3 / 4 : ℝ)) ≤
        (δ / 8) * L := by rwa [← mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hsum_le hr1_nn) hLa'
  have h11 : ∀ᶠ L : ℝ in Filter.atTop, ((r + 2 : ℕ) : ℝ) * Real.log L ≤ (δ / 400) * L := by
    have ha := eventually_log_le_mul_rpow (a := (δ / 400) / ((r + 2 : ℕ) : ℝ)) (b := 1) (by positivity) one_pos
    filter_upwards [ha] with L hL
    rw [Real.rpow_one] at hL
    have hmul := mul_le_mul_of_nonneg_left hL (show (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) by positivity)
    have hsimp : ((r + 2 : ℕ) : ℝ) * (δ / 400 / ((r + 2 : ℕ) : ℝ) * L) = (δ / 400) * L := by
      field_simp [show ((r + 2 : ℕ) : ℝ) ≠ 0 by positivity]
    linarith only [hmul, hsimp]
  have h12 : ∀ᶠ L : ℝ in Filter.atTop, (2 : ℝ) ^ A ≤ L := Filter.eventually_ge_atTop _
  have h13 : ∀ᶠ L : ℝ in Filter.atTop, (4 / δ) ^ A ≤ L := Filter.eventually_ge_atTop _
  have h14 : ∀ᶠ L : ℝ in Filter.atTop, 100 / ρ ≤ (δ / 4) * L := by
    filter_upwards [Filter.eventually_ge_atTop (400 / (ρ * δ))] with L hL
    have h1' : 400 / (ρ * δ) * (δ / 4) = 100 / ρ := by field_simp [ne_of_gt hρ0, ne_of_gt hδ_pos]; ring
    nlinarith only [hL, h1', hδ_pos]
  have hev_L : ∀ᶠ L : ℝ in Filter.atTop,
      max (max L_0 400) (4 / δ * max L_0 400) ≤ L ∧
      16 ≤ L ^ β ∧
      3 * Real.log L + 20 ≤ L ^ β / 2 ∧
      ((2 * r + 3 : ℕ) : ℝ) ^ 2 ≤ 50 * L ^ (2 * β) ∧
      ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 1 ≤ Real.sqrt (cm * (δ / 4) * L) ∧
      ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) ≤ (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 ∧
      Real.sqrt (3 * L) * Real.log 3 + 3 ≤ (δ / 8) * L ∧
      2 * ρ * (3 * L) + 3 ≤ (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 ∧
      ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) * (Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
          8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) + Real.log 3 + 4 * Real.log 2) +
          (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) * Real.log 2 + Real.log 80 ≤ (δ / 8) * L ∧
      ((r + 1 : ℕ) : ℝ) * (3 * ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
          D_A * Real.sqrt (3 * L * Real.log (3 * L)) +
          2 * (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) + 16) ≤ (δ / 8) * L ∧
      ((r + 2 : ℕ) : ℝ) * Real.log L ≤ (δ / 400) * L ∧
      (2 : ℝ) ^ A ≤ L ∧
      (4 / δ) ^ A ≤ L ∧
      100 / ρ ≤ (δ / 4) * L := by
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
      with L hL1 hL2 hL3 hL4 hL5 hL6 hL7 hL8 hL9 hL10 hL11 hL12 hL13 hL14
    exact ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11, hL12, hL13, hL14⟩
  have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.mp (hlog_top.eventually hev_L)

/-- **Universal `r`-Point `4.82×`-Past-Terras Pattern Correlation Engine on `dyadicOddMod3`**:
for EVERY `0 < c < 1 / log(4/3)` and EVERY `r ≥ 1`, there exist `X₀` and `C > 0` such that
for ALL `X ≥ X₀`, ALL window widths `1 ≤ w ≤ 3 log(log X) + 20`, ALL non-overlapping `r`-tuples
`js` inside `[0, ⌊c log X⌋₊]`, and ALL events `Q : List ℕ → Prop`:
`|probDyadicOddMod3 X 0 0 (∀ j ∈ js, Q (syracuseVals w (S^j N))) - (syrTupleLaw w Q)^r| ≤ C (log X)^{-(r+2)}`. -/
private lemma syr_r_tuple_pattern_prob_dyadicOddMod3
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (X₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (X w : ℕ) (js : List ℕ) (Q : List ℕ → Prop),
        X₀ ≤ X →
        1 ≤ w →
        (w : ℝ) ≤ 3 * Real.log (Real.log (X : ℝ)) + 20 →
        js.length = r →
        IsDisjointWindows w ⌊c * Real.log (X : ℝ)⌋₊ js →
        |probDyadicOddMod3 X 0 0 (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) -
          (syrTupleLaw w Q) ^ r| ≤ C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog43_ge : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    norm_num at this; exact this
  have hlog32_lt : Real.log (3 / 2 : ℝ) < 2 * Real.log (4 / 3 : ℝ) := by
    have hlt : (3 / 2 : ℝ) < (4 / 3 : ℝ) ^ 2 := by norm_num
    have := Real.log_lt_log (by norm_num) hlt
    rwa [Real.log_pow] at this
  have htvBeta_pos : 0 < tvBeta := by unfold tvBeta; positivity
  set δ : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have h1 : c * Real.log (4 / 3 : ℝ) < 1 := (lt_div_iff₀ hlog43_pos).mp hc_hi
    linarith only [h1]
  set ρ : ℝ := min ((2 / 5 : ℝ) * tvBeta) (δ / (200 * ((r + 2 : ℕ) : ℝ)))
  have hρ0 : 0 < ρ := lt_min (mul_pos (by norm_num) htvBeta_pos) (div_pos hδ_pos (by positivity))
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := min_le_left _ _
  have hρ_le_δ : ρ ≤ δ / (200 * ((r + 2 : ℕ) : ℝ)) := min_le_right _ _
  set A : ℕ := 4 ^ (r + 2) * (r + 3)
  have hA1 : 1 ≤ A := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  obtain ⟨D_A, L_0, C_gap, hDA_pos, hL0_400, hCgap_pos, hgap_pf⟩ :=
    syr_any_gap_pushforward A hA1 hρ0 hρle
  set β : ℝ := 1 / (4 : ℝ) ^ (r + 2)
  have hβ_pos : 0 < β := by dsimp only [β]; positivity
  set cm : ℝ := min 1 (100 * ρ)
  have hcm_pos : 0 < cm := lt_min one_pos (by positivity)
  obtain ⟨X₀, hX₀⟩ := exists_r_tuple_log_threshold (A := A) (L_0 := L_0) hδ_pos hρ0 hρ_le_δ hDA_pos hr
  refine ⟨max X₀ 3, ((r + 1 : ℕ) : ℝ) * (2 * C_gap + 122), by positivity, ?_⟩
  intro X w js Q hX_ge hw1 hw_le hlen hdisj
  have hX_X0 : X₀ ≤ X := le_trans (le_max_left _ _) hX_ge
  set L : ℝ := Real.log (X : ℝ)
  have hX_all := hX₀ X hX_X0
  dsimp only at hX_all
  change max (max L_0 400) (4 / δ * max L_0 400) ≤ L ∧
    16 ≤ L ^ β ∧
    3 * Real.log L + 20 ≤ L ^ β / 2 ∧
    ((2 * r + 3 : ℕ) : ℝ) ^ 2 ≤ 50 * L ^ (2 * β) ∧
    ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 1 ≤ Real.sqrt (cm * (δ / 4) * L) ∧
    ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) ≤ (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 ∧
    Real.sqrt (3 * L) * Real.log 3 + 3 ≤ (δ / 8) * L ∧
    2 * ρ * (3 * L) + 3 ≤ (1 / 5 : ℝ) * ((δ / 4) * L) / Real.log 2 ∧
    ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) * (Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
        8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) + Real.log 3 + 4 * Real.log 2) +
        (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) * Real.log 2 + Real.log 80 ≤ (δ / 8) * L ∧
    ((r + 1 : ℕ) : ℝ) * (3 * ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) +
        D_A * Real.sqrt (3 * L * Real.log (3 * L)) +
        2 * (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) + 16) ≤ (δ / 8) * L ∧
    ((r + 2 : ℕ) : ℝ) * Real.log L ≤ (δ / 400) * L ∧
    (2 : ℝ) ^ A ≤ L ∧
    (4 / δ) ^ A ≤ L ∧
    100 / ρ ≤ (δ / 4) * L at hX_all
  obtain ⟨hL_min, hL_16, hL_w, hL_sq, hL_sqrt, hL_fifth, hL_shalf, hL_rho, hL_cap, hL_Δ, hL_exp, hL_2A, hL_δA, hL_2⟩ :=
    hX_all
  have hL_400 : 400 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_min
  have hL_pos : 0 < L := by linarith only [hL_400]
  have hL_ge1 : (1 : ℝ) ≤ L := by linarith only [hL_400]
  set L_floor : ℝ := (δ / 4) * L
  set L_top : ℝ := 3 * L
  have hLfl_L0 : L_0 ≤ L_floor := by
    have h1 : (4 / δ) * L_0 ≤ L := le_trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      (le_trans (le_max_right _ _) hL_min)
    dsimp only [L_floor]
    have h2 : (4 / δ) * L_0 * (δ / 4) = L_0 := by field_simp [ne_of_gt hδ_pos]
    nlinarith only [h1, h2, hδ_pos]
  have hLfl_400 : 400 ≤ L_floor := by
    have h1 : (4 / δ) * 400 ≤ L := le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
      (le_trans (le_max_right _ _) hL_min)
    dsimp only [L_floor]
    have h2 : (4 / δ) * 400 * (δ / 4) = 400 := by field_simp [ne_of_gt hδ_pos]
    nlinarith only [h1, h2, hδ_pos]
  have hLfl_le_top : L_floor ≤ L_top := by
    have hδ_le1 : δ ≤ 1 := by dsimp only [δ]; linarith [mul_pos hc0 hlog43_pos]
    dsimp only [L_floor, L_top]; nlinarith only [hδ_le1, hL_pos]
  -- Define monotone threshold tower `G q := ⌊L ^ (4^q * β)⌋₊` and pick gap-free `q ∈ range (r + 1)`!
  let G : ℕ → ℕ := fun q => ⌊L ^ ((4 : ℝ) ^ q * β)⌋₊
  have hG_mono : ∀ a b, a ≤ b → G a ≤ G b := by
    intro a b hab
    refine Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hL_ge1 ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hab) (le_of_lt hβ_pos)
  obtain ⟨q, hq_mem, hq_free⟩ := exists_gap_free_scale w js G hG_mono
  have hq_le_r : q ≤ r := by have := Finset.mem_range.mp hq_mem; rw [hlen] at this; omega
  set G_lo := G q
  set G_hi := G (q + 1)
  set α : ℝ := (4 : ℝ) ^ q * β
  have hα_ge_β : β ≤ α := by
    dsimp only [α]
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ q := one_le_pow₀ (by norm_num)
    nlinarith only [h1, hβ_pos]
  have hα_le_16 : α ≤ 1 / 16 := by
    dsimp only [α, β]
    have h1 : (4 : ℝ) ^ q ≤ (4 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hq_le_r
    have h2 : (4 : ℝ) ^ (r + 2) = (4 : ℝ) ^ r * 16 := by rw [pow_add]; norm_num
    rw [h2]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hLα_ge16 : 16 ≤ L ^ α := le_trans hL_16 (Real.rpow_le_rpow_of_exponent_le hL_ge1 hα_ge_β)
  have hLα_le16 : L ^ α ≤ L ^ (1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL_ge1 hα_le_16
  have hGlo_lo : L ^ α / 2 ≤ (G_lo : ℝ) := by
    have := Nat.lt_floor_add_one (L ^ α); linarith only [this, hLα_ge16]
  have hGlo_hi : (G_lo : ℝ) ≤ L ^ α := Nat.floor_le (Real.rpow_nonneg (le_of_lt hL_pos) _)
  have hGlo1 : 1 ≤ G_lo := by
    have : (1 : ℝ) ≤ (G_lo : ℝ) := by linarith only [hGlo_lo, hLα_ge16]
    exact_mod_cast this
  have hGlo_le_hi : G_lo ≤ G_hi := hG_mono q (q + 1) (by omega)
  have hL4α_eq : L ^ ((4 : ℝ) ^ (q + 1) * β) = L ^ (4 * α) := by
    congr 1; dsimp only [α]; rw [pow_succ]; ring
  have hGhi_lo : L ^ (4 * α) / 2 ≤ (G_hi : ℝ) := by
    have hge2 : 16 ≤ L ^ (4 * α) := le_trans hLα_ge16 (Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hα_ge_β, hβ_pos]))
    have h1 : L ^ ((4 : ℝ) ^ (q + 1) * β) < (G_hi : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [hL4α_eq] at h1; linarith only [h1, hge2]
  have hw_le_Glo : (w : ℝ) ≤ (G_lo : ℝ) := by
    have h1 : L ^ β / 2 ≤ L ^ α / 2 := by
      linarith only [Real.rpow_le_rpow_of_exponent_le hL_ge1 hα_ge_β]
    linarith only [hw_le, hL_w, h1, hGlo_lo]
  set K_tail : ℕ := ⌈8 * ((r + 3 : ℕ) : ℝ) * Real.log L⌉₊ + 1
  have hKt1 : 1 ≤ K_tail := by dsimp only [K_tail]; omega
  have hKt_lo : 8 * ((r + 3 : ℕ) : ℝ) * Real.log L ≤ (K_tail : ℝ) := by
    have h1 := Nat.le_ceil (8 * ((r + 3 : ℕ) : ℝ) * Real.log L)
    have h2 : (⌈8 * ((r + 3 : ℕ) : ℝ) * Real.log L⌉₊ : ℝ) ≤ (K_tail : ℝ) := by
      dsimp only [K_tail]; push_cast; linarith
    linarith only [h1, h2]
  have hKt_hi : (K_tail : ℝ) ≤ 8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2 := by
    have hnn : 0 ≤ 8 * ((r + 3 : ℕ) : ℝ) * Real.log L := mul_nonneg (by positivity) (Real.log_nonneg hL_ge1)
    have h1 := Nat.ceil_lt_add_one hnn
    have h2 : (K_tail : ℝ) = (⌈8 * ((r + 3 : ℕ) : ℝ) * Real.log L⌉₊ : ℝ) + 1 := by
      dsimp only [K_tail]; push_cast; rfl
    linarith only [h1, h2]
  set W_max : ℕ := (r + 1) * (G_lo + w)
  have hWmax_le : (W_max : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) * (G_lo : ℝ) := by
    have h1 : (G_lo : ℝ) + (w : ℝ) ≤ 2 * (G_lo : ℝ) := by linarith only [hw_le_Glo]
    have h2 : (W_max : ℝ) = ((r + 1 : ℕ) : ℝ) * ((G_lo : ℝ) + (w : ℝ)) := by
      dsimp only [W_max]; push_cast; ring
    have h3 : ((2 * r + 2 : ℕ) : ℝ) = 2 * ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h2, h3]; nlinarith only [h1, show (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by positivity]
  have hGW_le : ((G_lo + W_max : ℕ) : ℝ) ≤ ((2 * r + 3 : ℕ) : ℝ) * (G_lo : ℝ) := by
    have h1 : ((2 * r + 3 : ℕ) : ℝ) = 1 + ((2 * r + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [Nat.cast_add, h1]; linarith only [hWmax_le]
  have hGW_le16 : ((G_lo + W_max : ℕ) : ℝ) ≤ ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) :=
    le_trans hGW_le (mul_le_mul_of_nonneg_left (le_trans hGlo_hi hLα_le16) (by positivity))
  -- Verify all hypotheses of `syr_cluster_chain_dyadicOddMod3`!
  have hLfl_pos : 0 < L_floor := by linarith only [hLfl_400]
  have hW_sqrt : G_lo + W_max ≤ ⌊Real.sqrt (cm * L_floor)⌋₊ := by
    have h1 : ((G_lo + W_max : ℕ) : ℝ) + 1 ≤ Real.sqrt (cm * L_floor) := by
      have : cm * L_floor = cm * (δ / 4) * L := by dsimp only [L_floor]; ring
      rw [this]; linarith only [hGW_le16, hL_sqrt]
    exact Nat.le_floor (by linarith only [h1])
  have hGlo_rho : (G_lo : ℝ) ≤ ρ * L_floor := by
    have h1 : (G_lo : ℝ) ≤ Real.sqrt (cm * L_floor) := by
      have hle : G_lo ≤ ⌊Real.sqrt (cm * L_floor)⌋₊ := le_trans (by omega : G_lo ≤ G_lo + W_max) hW_sqrt
      exact le_trans (by exact_mod_cast hle) (Nat.floor_le (Real.sqrt_nonneg _))
    have h2 : (G_lo : ℝ) ^ 2 ≤ 100 * (ρ * L_floor) := by
      have hGlo_nn : (0 : ℝ) ≤ (G_lo : ℝ) := Nat.cast_nonneg _
      have hrt_nn : 0 ≤ Real.sqrt (cm * L_floor) := Real.sqrt_nonneg _
      have hsq := sq_le_sq' (by linarith only [hrt_nn, hGlo_nn]) h1
      rw [Real.sq_sqrt (mul_nonneg (le_of_lt hcm_pos) (le_of_lt hLfl_pos))] at hsq
      have hcm_le : cm ≤ 100 * ρ := min_le_right _ _
      nlinarith only [hsq, hcm_le, hLfl_pos]
    have h100 : 100 ≤ ρ * L_floor := by
      have h3 : 100 / ρ ≤ L_floor := hL_2
      have h4 := (div_le_iff₀ hρ0).mp h3
      linarith only [h4]
    have hGlo_nn : (0 : ℝ) ≤ (G_lo : ℝ) := Nat.cast_nonneg _
    nlinarith only [h2, h100, hGlo_nn]
  have hW_sq : (G_lo + W_max) ^ 2 ≤ 100 * G_hi := by
    have h1 : ((G_lo + W_max : ℕ) : ℝ) ^ 2 ≤ ((2 * r + 3 : ℕ) : ℝ) ^ 2 * L ^ (2 * α) := by
      have hGW_nn : (0 : ℝ) ≤ ((G_lo + W_max : ℕ) : ℝ) := Nat.cast_nonneg _
      have hRHS_nn : (0 : ℝ) ≤ ((2 * r + 3 : ℕ) : ℝ) * (G_lo : ℝ) := by positivity
      have hsq := sq_le_sq' (by linarith only [hGW_nn, hRHS_nn]) hGW_le
      have hG2 : (G_lo : ℝ) ^ 2 ≤ L ^ (2 * α) := by
        have hGlo_nn : (0 : ℝ) ≤ (G_lo : ℝ) := Nat.cast_nonneg _
        have hrp_nn : 0 ≤ L ^ α := Real.rpow_nonneg (le_of_lt hL_pos) α
        have hsq2 := sq_le_sq' (by linarith only [hGlo_nn, hrp_nn]) hGlo_hi
        have hpow2 : (L ^ α) ^ 2 = L ^ (2 * α) := by
          rw [← Real.rpow_natCast (L ^ α) 2, ← Real.rpow_mul (le_of_lt hL_pos)]; congr 1; ring
        rwa [hpow2] at hsq2
      have hmul : (((2 * r + 3 : ℕ) : ℝ) * (G_lo : ℝ)) ^ 2 = ((2 * r + 3 : ℕ) : ℝ) ^ 2 * (G_lo : ℝ) ^ 2 := by ring
      rw [hmul] at hsq
      exact le_trans hsq (mul_le_mul_of_nonneg_left hG2 (by positivity))
    have h2 : ((2 * r + 3 : ℕ) : ℝ) ^ 2 * L ^ (2 * α) ≤ 50 * L ^ (4 * α) := by
      have hβ2 : L ^ (2 * β) ≤ L ^ (2 * α) := Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hα_ge_β])
      have hadd : L ^ (2 * α) * L ^ (2 * α) = L ^ (4 * α) := by
        rw [← Real.rpow_add hL_pos]; congr 1; ring
      have h3 : ((2 * r + 3 : ℕ) : ℝ) ^ 2 ≤ 50 * L ^ (2 * α) := by linarith only [hL_sq, hβ2]
      have h4 := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (le_of_lt hL_pos) (2 * α))
      linarith only [h4, hadd]
    have hR : ((G_lo + W_max : ℕ) : ℝ) ^ 2 ≤ 100 * (G_hi : ℝ) := by linarith only [h1, h2, hGhi_lo]
    have hR' : (((G_lo + W_max) ^ 2 : ℕ) : ℝ) ≤ ((100 * G_hi : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]; exact hR
    exact_mod_cast hR'
  have hW_fifth : (W_max : ℝ) ≤ (1 / 5 : ℝ) * L_floor / Real.log 2 := by
    have h1 : (W_max : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) :=
      le_trans hWmax_le (mul_le_mul_of_nonneg_left (le_trans hGlo_hi hLα_le16) (by positivity))
    dsimp only [L_floor]; linarith only [h1, hL_fifth]
  have hW_fifth' : ((r + 1) * (G_lo + w) : ℝ) ≤ (1 / 5 : ℝ) * L_floor / Real.log 2 := by
    have hcast : ((r + 1) * (G_lo + w) : ℝ) = (W_max : ℝ) := by dsimp only [W_max]; push_cast; ring
    rwa [hcast]
  have hshalf' : Real.sqrt L_top * Real.log 3 + 3 ≤ L_floor / 2 := by
    dsimp only [L_top, L_floor]; linarith only [hL_shalf]
  have hrho' : 2 * ρ * L_top + 3 ≤ (1 / 5 : ℝ) * L_floor / Real.log 2 := by
    dsimp only [L_top, L_floor]; exact hL_rho
  -- Bound the combined short-block log factor `≤ L_floor / 2` (covers BOTH `hcap_log` and `80 * ... * exp(-L_floor)`)!
  have hlog_block_half :
      Real.log (80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max *
        ((3 ^ (G_lo + W_max) : ℕ) : ℝ) * ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ)) ≤ L_floor / 2 := by
    have hW16 : (W_max : ℝ) ≤ ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) :=
      le_trans (by exact_mod_cast (show W_max ≤ G_lo + W_max by omega)) hGW_le16
    have hbase_le : ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ≤
        8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4 := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have hpos16 : (0 : ℝ) ≤ ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) := by positivity
      linarith only [hW16, hKt_hi, hpos16]
    have hbase_pos : (0 : ℝ) < ((4 * W_max + K_tail + 1 : ℕ) : ℝ) := by positivity
    have hlog_base : Real.log ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ≤
        Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) :=
      Real.log_le_log hbase_pos hbase_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : (W_max : ℝ) * Real.log ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ≤
        ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) *
          Real.log (8 * ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + 8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 4) :=
      mul_le_mul hW16 hlog_base (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * W_max + K_tail + 1))) (by positivity)
    have h2 : ((G_lo + W_max : ℕ) : ℝ) * Real.log 3 ≤
        ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) * Real.log 3 :=
      mul_le_mul_of_nonneg_right hGW_le16 (le_of_lt hlog3_pos)
    have h3 : ((4 * W_max + K_tail : ℕ) : ℝ) * Real.log 2 ≤
        ((2 * r + 3 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) * (4 * Real.log 2) +
        (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) * Real.log 2 := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      nlinarith only [hW16, hKt_hi, hlog2_pos]
    dsimp only [L_floor]
    linarith only [h1, h2, h3, hL_cap]
  have hcap_log : Real.log (8 * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) * ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ)) ≤ L_floor := by
    have hle : 8 * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) * ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) ≤
        80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max *
          ((3 ^ (G_lo + W_max) : ℕ) : ℝ) * ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) := by
      have hpow1 : (1 : ℝ) ≤ ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 4 * W_max + K_tail + 1))
      have hrest_nn : (0 : ℝ) ≤ ((3 ^ (G_lo + W_max) : ℕ) : ℝ) * ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) := by positivity
      nlinarith only [hpow1, hrest_nn]
    have h1 := Real.log_le_log (by positivity) hle
    linarith only [h1, hlog_block_half, hLfl_pos]
  set Δ_step : ℝ := 3 * (W_max : ℝ) + D_A * Real.sqrt (L_top * Real.log L_top) +
      8 * ρ * L_top + 2 * (K_tail : ℝ) + 16
  have hΔ_total : ((r + 1 : ℕ) : ℝ) * Δ_step ≤ (δ / 2) * L := by
    have hW16 : (W_max : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) :=
      le_trans hWmax_le (mul_le_mul_of_nonneg_left (le_trans hGlo_hi hLα_le16) (by positivity))
    have hrho_part : ((r + 1 : ℕ) : ℝ) * (8 * ρ * L_top) ≤ (δ / 4) * L := by
      have h1 : ((r + 1 : ℕ) : ℝ) ≤ ((r + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ r + 2)
      have h2 : ((r + 1 : ℕ) : ℝ) * ρ ≤ δ / 200 := by
        have h3 : ((r + 2 : ℕ) : ℝ) * ρ ≤ δ / 200 := by
          have hmul := mul_le_mul_of_nonneg_left hρ_le_δ (show (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) by positivity)
          have hsimp : ((r + 2 : ℕ) : ℝ) * (δ / (200 * ((r + 2 : ℕ) : ℝ))) = δ / 200 := by
            field_simp [show ((r + 2 : ℕ) : ℝ) ≠ 0 by positivity]
          linarith only [hmul, hsimp]
        nlinarith only [h1, h3, hρ0]
      dsimp only [L_top]; nlinarith only [h2, hL_pos, hδ_pos]
    have hrest_le : 3 * (W_max : ℝ) + D_A * Real.sqrt (L_top * Real.log L_top) + 2 * (K_tail : ℝ) + 16 ≤
        3 * ((2 * r + 2 : ℕ) : ℝ) * L ^ (1 / 16 : ℝ) + D_A * Real.sqrt (3 * L * Real.log (3 * L)) +
          2 * (8 * ((r + 3 : ℕ) : ℝ) * Real.log L + 2) + 16 := by
      dsimp only [L_top]; linarith only [hW16, hKt_hi]
    have hrest_mul := mul_le_mul_of_nonneg_left hrest_le (show (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) by positivity)
    have hsplit : ((r + 1 : ℕ) : ℝ) * Δ_step = ((r + 1 : ℕ) : ℝ) * (8 * ρ * L_top) +
        ((r + 1 : ℕ) : ℝ) * (3 * (W_max : ℝ) + D_A * Real.sqrt (L_top * Real.log L_top) + 2 * (K_tail : ℝ) + 16) := by
      dsimp only [Δ_step]; ring
    dsimp only [L_top] at hL_Δ
    nlinarith only [hsplit, hrho_part, hrest_mul, hL_Δ, hδ_pos, hL_pos]
  -- Check lower and upper `log X` invariants!
  have hlast_le : (lastEnd w js : ℝ) ≤ c * L :=
    le_trans (by exact_mod_cast lastEnd_le_of_disj js hdisj) (Nat.floor_le (by positivity))
  have hX_lo : L_floor + (lastEnd w js : ℝ) * Real.log (4 / 3 : ℝ) + ((r + 1 : ℕ) : ℝ) * Δ_step ≤ L := by
    have h1 : (lastEnd w js : ℝ) * Real.log (4 / 3 : ℝ) ≤ c * Real.log (4 / 3 : ℝ) * L := by
      have := mul_le_mul_of_nonneg_right hlast_le (le_of_lt hlog43_pos); linarith only [this]
    dsimp only [L_floor, δ] at hΔ_total hδ_pos ⊢
    nlinarith only [h1, hΔ_total, hδ_pos, hL_pos]
  have hX_hi : L + (lastEnd w js : ℝ) * Real.log (3 / 2 : ℝ) ≤ L_top := by
    have h1 : (lastEnd w js : ℝ) * Real.log (3 / 2 : ℝ) ≤ c * Real.log (3 / 2 : ℝ) * L := by
      have := mul_le_mul_of_nonneg_right hlast_le (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)))
      linarith only [this]
    have h2 : c * Real.log (3 / 2 : ℝ) ≤ 2 := by
      have hc_lt : c * Real.log (4 / 3 : ℝ) < 1 := (lt_div_iff₀ hlog43_pos).mp hc_hi
      nlinarith only [hc0, hlog32_lt, hc_lt]
    dsimp only [L_top]; nlinarith only [h1, h2, hL_pos]
  -- Bound `ε_step ≤ (2 * C_gap + 122) * L^{-(r + 2)}`!
  set ε_step : ℝ :=
    80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
        Real.exp (-L_floor) +
      C_gap * (L_floor ^ (-(A : ℝ)) + (G_lo : ℝ) ^ (-(A : ℝ))) +
      48 * Real.exp (-(L_floor / 2)) + 4 * (3 / 4 : ℝ) ^ K_tail +
      68 * Real.exp (-(L_floor / 100))
  have hε_step_bd : ε_step ≤ (2 * C_gap + 122) * L ^ (-((r + 2 : ℕ) : ℝ)) := by
    have hexp_100 : Real.exp (-(L_floor / 100)) ≤ L ^ (-((r + 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_def_of_pos hL_pos]
      refine Real.exp_le_exp.mpr ?_
      dsimp only [L_floor]; linarith only [hL_exp]
    have hexp_2 : Real.exp (-(L_floor / 2)) ≤ L ^ (-((r + 2 : ℕ) : ℝ)) :=
      le_trans (Real.exp_le_exp.mpr (by linarith only [hLfl_pos])) hexp_100
    have hblock_term :
        80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
          Real.exp (-L_floor) ≤ L ^ (-((r + 2 : ℕ) : ℝ)) := by
      have h1 : 80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) ≤
          Real.exp (L_floor / 2) := by
        have hle2 : 80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) ≤
            80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
              ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) := by
          have h2ge1 : (1 : ℝ) ≤ ((2 ^ (4 * W_max + K_tail) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
          nlinarith only [h2ge1, show (0 : ℝ) ≤ 80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) by positivity]
        have hexp := Real.exp_le_exp.mpr hlog_block_half
        rw [Real.exp_log (by positivity)] at hexp
        exact le_trans hle2 hexp
      have h2 : Real.exp (L_floor / 2) * Real.exp (-L_floor) = Real.exp (-(L_floor / 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      exact le_trans (by rw [← h2]; exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))) hexp_2
    have h34_term : (3 / 4 : ℝ) ^ K_tail ≤ L ^ (-((r + 2 : ℕ) : ℝ)) := by
      rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_log (show (0 : ℝ) < (3 / 4 : ℝ) ^ K_tail by positivity), Real.log_pow]
      refine Real.exp_le_exp.mpr ?_
      have hlog34 : Real.log (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) := by
        have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        linarith only [hinv, hlog43_ge]
      have hmul : (K_tail : ℝ) * Real.log (3 / 4 : ℝ) ≤ -(2 * ((r + 3 : ℕ) : ℝ) * Real.log L) := by
        nlinarith only [hKt_lo, hlog34]
      have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL_ge1
      have hr2_le : ((r + 2 : ℕ) : ℝ) ≤ 2 * ((r + 3 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith only [hmul, hlogL_nn, hr2_le]
    have hGlo_term : (G_lo : ℝ) ^ (-(A : ℝ)) ≤ L ^ (-((r + 2 : ℕ) : ℝ)) := by
      have h1 : (L ^ β / 2) ≤ (G_lo : ℝ) :=
        le_trans (by linarith only [Real.rpow_le_rpow_of_exponent_le hL_ge1 hα_ge_β]) hGlo_lo
      have hpow_le : (G_lo : ℝ) ^ (-(A : ℝ)) ≤ (L ^ β / 2) ^ (-(A : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith only [show (0 : ℝ) ≤ (A : ℝ) by positivity])
      have hdiv_rpow : (L ^ β / 2) ^ (-(A : ℝ)) = (2 : ℝ) ^ A * L ^ (-((r + 3 : ℕ) : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by positivity), Real.rpow_neg (by norm_num),
          div_inv_eq_mul, inv_eq_one_div, one_div_mul_eq_div, div_eq_mul_inv]
        rw [Real.rpow_natCast, Real.rpow_natCast, ← Real.rpow_natCast (L ^ β) A, ← Real.rpow_mul (le_of_lt hL_pos)]
        have hexp_eq : β * (A : ℝ) = ((r + 3 : ℕ) : ℝ) := by
          dsimp only [β, A]; push_cast; field_simp
        rw [hexp_eq, ← Real.rpow_neg (le_of_lt hL_pos)]
      have h2A_mul : (2 : ℝ) ^ A * L ^ (-((r + 3 : ℕ) : ℝ)) ≤ L ^ (-((r + 2 : ℕ) : ℝ)) := by
        have hrew : L ^ (-((r + 2 : ℕ) : ℝ)) = L * L ^ (-((r + 3 : ℕ) : ℝ)) := by
          conv_rhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; congr 1; push_cast; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hL_2A (Real.rpow_nonneg (le_of_lt hL_pos) _)
      exact le_trans (le_trans hpow_le (le_of_eq hdiv_rpow)) h2A_mul
    have hLfl_term : L_floor ^ (-(A : ℝ)) ≤ L ^ (-((r + 2 : ℕ) : ℝ)) := by
      have hrew : L_floor ^ (-(A : ℝ)) = (4 / δ) ^ A * L ^ (-(A : ℝ)) := by
        dsimp only [L_floor]
        rw [Real.mul_rpow (by positivity) (le_of_lt hL_pos), Real.rpow_neg (by positivity), Real.rpow_natCast,
          div_pow, inv_div, ← div_pow]
      have hA_ge : ((r + 3 : ℕ) : ℝ) ≤ (A : ℝ) := by
        have : r + 3 ≤ A := by
          dsimp only [A]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
        exact_mod_cast this
      have hpow_le : L ^ (-(A : ℝ)) ≤ L ^ (-((r + 3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hL_ge1 (by linarith only [hA_ge])
      have hδA_mul : (4 / δ) ^ A * L ^ (-((r + 3 : ℕ) : ℝ)) ≤ L ^ (-((r + 2 : ℕ) : ℝ)) := by
        have hrew2 : L ^ (-((r + 2 : ℕ) : ℝ)) = L * L ^ (-((r + 3 : ℕ) : ℝ)) := by
          conv_rhs => arg 1; rw [← Real.rpow_one L]
          rw [← Real.rpow_add hL_pos]; congr 1; push_cast; ring
        rw [hrew2]; exact mul_le_mul_of_nonneg_right hL_δA (Real.rpow_nonneg (le_of_lt hL_pos) _)
      rw [hrew]
      exact le_trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hδA_mul
    have hLr2_nn : 0 ≤ L ^ (-((r + 2 : ℕ) : ℝ)) := Real.rpow_nonneg (le_of_lt hL_pos) _
    dsimp only [ε_step]
    nlinarith only [hblock_term, hGlo_term, hLfl_term, hexp_2, h34_term, hexp_100, hCgap_pos, hLr2_nn]
  -- Prepare the `syr_cluster_chain_dyadicOddMod3` call!
  have hΔ_le : 3 * ((r + 1) * (G_lo + w) : ℝ) + D_A * Real.sqrt (L_top * Real.log L_top) +
      8 * ρ * L_top + 2 * (K_tail : ℝ) + 16 ≤ Δ_step := by
    have hcast : ((r + 1) * (G_lo + w) : ℝ) = (W_max : ℝ) := by dsimp only [W_max]; push_cast; ring
    dsimp only [Δ_step]; linarith only [hcast]
  have hchain := syr_cluster_chain_dyadicOddMod3 hA1 hρ0 hDA_pos hCgap_pos hgap_pf
    hw1 hGlo1 hGlo_le_hi hKt1 hLfl_L0 hLfl_400 hLfl_le_top hGlo_rho hW_sq hW_sqrt hW_fifth'
    hcap_log hshalf' hrho' hΔ_le Q
  have hjs_ne : js ≠ [] := by intro h; subst h; simp at hlen; omega
  have hjs_gaps : ∀ g ∈ windowGapsAux w js, ¬ (G_lo ≤ g ∧ g < G_hi) := by
    rcases List.exists_cons_of_ne_nil hjs_ne with ⟨a, rest, hjs_eq⟩
    rw [hjs_eq]
    intro g hg
    exact hq_free g (by rw [hjs_eq]; simp [allWindowGaps, hg])
  have hε_nn : 0 ≤ ε_step := by
    dsimp only [ε_step]
    have h1 : 0 ≤ C_gap * (L_floor ^ (-(A : ℝ)) + (G_lo : ℝ) ^ (-(A : ℝ))) := by positivity
    have h2 : 0 ≤ 80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
        Real.exp (-L_floor) := by positivity
    have h3 : 0 ≤ 48 * Real.exp (-(L_floor / 2)) + 4 * (3 / 4 : ℝ) ^ K_tail + 68 * Real.exp (-(L_floor / 100)) := by
      positivity
    linarith only [h1, h2, h3]
  have hΔ_nn : 0 ≤ Δ_step := by dsimp only [Δ_step]; positivity
  -- Split: initial offset `js.headD 0 < G_lo` (direct chain) vs `≥ G_hi` (1 initial gap-reset + chain)!
  by_cases hhd_lt : js.headD 0 < G_lo
  · have hres := hchain r le_rfl js ⌊c * L⌋₊ X 0 0 (le_of_eq hlen) hdisj (fun _ => hhd_lt) hjs_gaps
      (Nat.zero_le _)
      (by
        have h1 : (js.length : ℝ) * Δ_step ≤ ((r + 1 : ℕ) : ℝ) * Δ_step :=
          mul_le_mul_of_nonneg_right (by rw [hlen]; exact_mod_cast (by omega : r ≤ r + 1)) hΔ_nn
        linarith only [hX_lo, h1])
      hX_hi
    rw [hlen] at hres
    have h1 : (r : ℝ) * ε_step ≤ ((r + 1 : ℕ) : ℝ) * ε_step :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : r ≤ r + 1)) hε_nn
    have h2 : ((r + 1 : ℕ) : ℝ) * ε_step ≤ ((r + 1 : ℕ) : ℝ) * (2 * C_gap + 122) * L ^ (-((r + 2 : ℕ) : ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hε_step_bd (by positivity)
    linarith only [hres, h1, h2]
  · set g₀ := js.headD 0
    have hg0_mem : g₀ ∈ allWindowGaps w js := by
      rcases List.exists_cons_of_ne_nil hjs_ne with ⟨a, rest, hjs_eq⟩
      simp [g₀, hjs_eq, allWindowGaps]
    have hg0_ge_Ghi : G_hi ≤ g₀ := by have := hq_free g₀ hg0_mem; omega
    have hg0_ge_Glo : G_lo ≤ g₀ := le_trans hGlo_le_hi hg0_ge_Ghi
    set js' : List ℕ := js.map (· - g₀)
    have hge_g0 : ∀ x ∈ js, g₀ ≤ x := by
      rcases List.exists_cons_of_ne_nil hjs_ne with ⟨a, rest, hjs_eq⟩
      rw [hjs_eq] at hdisj ⊢
      have hg0_eq : g₀ = a := by simp [g₀, hjs_eq]
      rw [hg0_eq]; exact isDisjointWindows_mem_ge rest a hdisj
    have hjs'_len : js'.length = r := by dsimp only [js']; rw [List.length_map, hlen]
    have hjs'_disj : IsDisjointWindows w (⌊c * L⌋₊ - g₀) js' := by
      have haux : ∀ (l : List ℕ), (∀ x ∈ l, g₀ ≤ x) → IsDisjointWindows w ⌊c * L⌋₊ l →
          IsDisjointWindows w (⌊c * L⌋₊ - g₀) (l.map (· - g₀)) := by
        intro l; induction l with
        | nil => intro _ _; trivial
        | cons a t iht =>
          intro hge hd
          cases t with
          | nil => simp only [List.map_cons, List.map_nil, IsDisjointWindows] at hd ⊢; have := hge a (by simp); omega
          | cons b t' =>
            simp only [List.map_cons, IsDisjointWindows] at hd ⊢
            have ha := hge a (by simp); have hb := hge b (by simp)
            exact ⟨by omega, iht (fun x hx => hge x (by simp [hx])) hd.2⟩
      exact haux js hge_g0 hdisj
    have hjs'_hd : js' ≠ [] → js'.headD 0 < G_lo := by
      rcases List.exists_cons_of_ne_nil hjs_ne with ⟨a, rest, hjs_eq⟩
      have hg0_eq : g₀ = a := by simp [g₀, hjs_eq]
      intro _; simp only [js', hjs_eq, List.map_cons, List.headD_cons, hg0_eq, Nat.sub_self]; omega
    have hjs'_gaps : ∀ g ∈ windowGapsAux w js', ¬ (G_lo ≤ g ∧ g < G_hi) := by
      intro g hg; rw [windowGapsAux_map_sub js hge_g0] at hg; exact hjs_gaps g hg
    have hlast_js' : lastEnd w js' + g₀ = lastEnd w js := lastEnd_map_sub js hge_g0 hjs_ne
    set L_out : ℝ := L_floor + (lastEnd w js' : ℝ) * Real.log (4 / 3 : ℝ) + (r : ℝ) * Δ_step
    have hLout_ge_fl : L_floor ≤ L_out := by
      dsimp only [L_out]
      have h1 : 0 ≤ (lastEnd w js' : ℝ) * Real.log (4 / 3 : ℝ) + (r : ℝ) * Δ_step := by positivity
      linarith only [h1]
    have hbudget_X : L_out + (g₀ : ℝ) * Real.log (4 / 3 : ℝ) +
        D_A * Real.sqrt (L * Real.log L) + 8 * ρ * L + (K_tail : ℝ) + 12 ≤ L := by
      have hlast_R : (lastEnd w js' : ℝ) + (g₀ : ℝ) = (lastEnd w js : ℝ) := by exact_mod_cast hlast_js'
      have hsqrt_le : Real.sqrt (L * Real.log L) ≤ Real.sqrt (L_top * Real.log L_top) := by
        refine Real.sqrt_le_sqrt ?_
        have h1 : L ≤ L_top := by dsimp only [L_top]; linarith only [hL_pos]
        exact mul_le_mul h1 (Real.log_le_log hL_pos h1) (Real.log_nonneg hL_ge1) (by linarith only [h1, hL_pos])
      have hD_le : D_A * Real.sqrt (L * Real.log L) ≤ D_A * Real.sqrt (L_top * Real.log L_top) :=
        mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hDA_pos)
      have hrho_le : 8 * ρ * L ≤ 8 * ρ * L_top := by dsimp only [L_top]; nlinarith only [hρ0, hL_pos]
      have hstep_le : D_A * Real.sqrt (L * Real.log L) + 8 * ρ * L + (K_tail : ℝ) + 12 ≤ Δ_step := by
        dsimp only [Δ_step]
        have h1 : (0 : ℝ) ≤ 3 * (W_max : ℝ) + (K_tail : ℝ) := by positivity
        linarith only [hD_le, hrho_le, h1]
      have hmul : ((r : ℝ) + 1) * Δ_step = ((r + 1 : ℕ) : ℝ) * Δ_step := by push_cast; ring
      have hlast_mul : ((lastEnd w js' : ℝ) + (g₀ : ℝ)) * Real.log (4 / 3 : ℝ) =
          (lastEnd w js : ℝ) * Real.log (4 / 3 : ℝ) := by rw [hlast_R]
      dsimp only [L_out]
      linarith only [hX_lo, hstep_le, hmul, hlast_mul]
    have hres_gap := hgap_pf (le_trans hLfl_L0 hLout_ge_fl) hGlo1 hg0_ge_Glo
      (le_trans hGlo_rho (mul_le_mul_of_nonneg_left (by
        have h1 : L_floor ≤ L := by linarith only [hX_lo, show 0 ≤ (lastEnd w js : ℝ) * Real.log (4 / 3 : ℝ) + ((r + 1 : ℕ) : ℝ) * Δ_step by positivity]
        exact h1) (le_of_lt hρ0)))
      (by simp) (Nat.zero_le _) hKt1 hbudget_X
      (by
        have h1 : Real.sqrt L * Real.log 3 ≤ Real.sqrt L_top * Real.log 3 :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by dsimp only [L_top]; linarith only [hL_pos])) (le_of_lt hlog3_pos)
        linarith only [h1, hshalf', hLout_ge_fl])
      (by
        have h1 : 2 * ρ * L ≤ 2 * ρ * L_top := by dsimp only [L_top]; nlinarith only [hρ0, hL_pos]
        have h2 : (1 / 5 : ℝ) * L_floor / Real.log 2 ≤ (1 / 5 : ℝ) * L_out / Real.log 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLout_ge_fl (by norm_num)) (le_of_lt hlog2_pos)
        linarith only [h1, hrho', h2])
      0 (fun M => ∀ j' ∈ js', Q (syracuseVals w (syracuseIter j' M)))
      (p_out := (syrTupleLaw w Q) ^ r) (ε_out := (r : ℝ) * ε_step)
      (pow_nonneg (syrTupleLaw_nonneg w Q) _) (pow_le_one₀ (syrTupleLaw_nonneg w Q) (syrTupleLaw_le_one w Q))
      (mul_nonneg (Nat.cast_nonneg _) hε_nn)
      (fun Y_next Z₁ hYN_lo hYN_hi => by
        have hYN_top : Real.log (Y_next : ℝ) + (lastEnd w js' : ℝ) * Real.log (3 / 2 : ℝ) ≤ L_top := by
          have hlast_R : (g₀ : ℝ) + (lastEnd w js' : ℝ) = (lastEnd w js : ℝ) := by
            exact_mod_cast (by omega : g₀ + lastEnd w js' = lastEnd w js)
          have hmul : ((g₀ : ℝ) + (lastEnd w js' : ℝ)) * Real.log (3 / 2 : ℝ) =
              (lastEnd w js : ℝ) * Real.log (3 / 2 : ℝ) := by rw [hlast_R]
          linarith only [hYN_hi, hX_hi, hmul]
        have hsub := hchain r le_rfl js' (⌊c * L⌋₊ - g₀) Y_next G_lo Z₁ (le_of_eq hjs'_len)
          hjs'_disj hjs'_hd hjs'_gaps le_rfl (by rwa [hjs'_len]) hYN_top
        rwa [hjs'_len] at hsub)
    have hev_eq : (fun N => ∀ j' ∈ js', Q (syracuseVals w (syracuseIter j' (syracuseIter g₀ N)))) =
        (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) := by
      funext N; apply propext
      constructor
      · intro h j hj
        have hge := hge_g0 j hj
        have h1 := h (j - g₀) (List.mem_map.mpr ⟨j, hj, rfl⟩)
        rwa [← syracuseIter_add_ev, show g₀ + (j - g₀) = j by omega] at h1
      · intro h j' hj'
        rcases List.mem_map.mp hj' with ⟨j, hj, rfl⟩
        have hge := hge_g0 j hj
        rw [← syracuseIter_add_ev, show g₀ + (j - g₀) = j by omega]
        exact h j hj
    rw [hev_eq] at hres_gap
    have hLpow : L_out ^ (-(A : ℝ)) ≤ L_floor ^ (-(A : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hLfl_pos hLout_ge_fl (by linarith only [show (0 : ℝ) ≤ (A : ℝ) by positivity])
    have hexp2 : Real.exp (-(L_out / 2)) ≤ Real.exp (-(L_floor / 2)) :=
      Real.exp_le_exp.mpr (by linarith only [hLout_ge_fl])
    have hexp100 : Real.exp (-(L_out / 100)) ≤ Real.exp (-(L_floor / 100)) :=
      Real.exp_le_exp.mpr (by linarith only [hLout_ge_fl])
    have hrem_nn : 0 ≤ 80 * ((4 * W_max + K_tail + 1 : ℕ) : ℝ) ^ W_max * ((3 ^ (G_lo + W_max) : ℕ) : ℝ) *
        Real.exp (-L_floor) + 2 * (3 / 4 : ℝ) ^ K_tail + 34 * Real.exp (-(L_floor / 100)) := by positivity
    have htot_step : (r : ℝ) * ε_step + C_gap * (L_out ^ (-(A : ℝ)) + (G_lo : ℝ) ^ (-(A : ℝ))) +
        48 * Real.exp (-(L_out / 2)) + 2 * (3 / 4 : ℝ) ^ K_tail + 34 * Real.exp (-(L_out / 100)) ≤
        ((r + 1 : ℕ) : ℝ) * ε_step := by
      have hcast : ((r + 1 : ℕ) : ℝ) * ε_step = (r : ℝ) * ε_step + ε_step := by push_cast; ring
      rw [hcast]; dsimp only [ε_step]
      nlinarith only [hLpow, hexp2, hexp100, hrem_nn, hCgap_pos]
    have h2 : ((r + 1 : ℕ) : ℝ) * ε_step ≤ ((r + 1 : ℕ) : ℝ) * (2 * C_gap + 122) * L ^ (-((r + 2 : ℕ) : ℝ)) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hε_step_bd (by positivity)
    linarith only [hres_gap, htot_step, h2]

/-- **Universal `r`-Point `4.82×`-Past-Terras Pattern Correlation Engine on `oddIcc X`**:
lifts `syr_r_tuple_pattern_prob_dyadicOddMod3` across `K = ⌈(r + 2) log(log X) / log 2⌉₊ + 1`
dyadic shells via `probOddIcc_sub_le_of_dyadic`. -/
private lemma syr_r_tuple_pattern_prob_oddIcc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ)) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (X₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (X w : ℕ) (js : List ℕ) (Q : List ℕ → Prop),
        X₀ ≤ X →
        1 ≤ w →
        (w : ℝ) ≤ 2 * Real.log (Real.log (X : ℝ)) + 15 →
        js.length = r →
        IsDisjointWindows w ⌊c * Real.log (X : ℝ)⌋₊ js →
        |probOddIcc X (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) -
          (syrTupleLaw w Q) ^ r| ≤ C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hc_hi]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_hi : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hc_hi]
  obtain ⟨X₁, C₁, hC1_pos, hdyad⟩ := syr_r_tuple_pattern_prob_dyadicOddMod3 hc'_pos hc'_hi r hr
  -- Asymptotic thresholds for the `K` dyadic shells!
  have hev_L : ∀ᶠ L : ℝ in Filter.atTop,
      4 ≤ L ∧
      Real.log (max (X₁ : ℝ) 4) + (((r + 2 : ℕ) : ℝ) * Real.log L + 2 * Real.log 2 + 2) ≤ L / 2 ∧
      c * L ≤ c' * (L - (((r + 2 : ℕ) : ℝ) * Real.log L + 2 * Real.log 2 + 2)) ∧
      2 * Real.log L + 15 ≤ 3 * Real.log (L / 2) + 20 := by
    have ha := eventually_log_le_mul_rpow (a := (1 / 4 : ℝ) / ((r + 2 : ℕ) : ℝ)) (b := 1) (by positivity) one_pos
    have hb := eventually_log_le_mul_rpow (a := ((c' - c) / (2 * c')) / ((r + 2 : ℕ) : ℝ)) (b := 1)
      (div_pos (div_pos (by linarith only [hc'_gt]) (by positivity)) (by positivity)) one_pos
    have hconst : ∀ᶠ L : ℝ in Filter.atTop,
        max (4 * (Real.log (max (X₁ : ℝ) 4) + 2 * Real.log 2 + 2))
          (max (2 * (2 * Real.log 2 + 2) * c' / (c' - c)) (max (2 * Real.exp (3 * Real.log 2)) 4)) ≤ L :=
      Filter.eventually_ge_atTop _
    filter_upwards [ha, hb, hconst] with L hLa hLb hLc
    rw [Real.rpow_one] at hLa hLb
    have hL4 : 4 ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLc
    have hr2_pos : (0 : ℝ) < ((r + 2 : ℕ) : ℝ) := by positivity
    have h1_log : ((r + 2 : ℕ) : ℝ) * Real.log L ≤ (1 / 4 : ℝ) * L := by
      have hmul := mul_le_mul_of_nonneg_left hLa (le_of_lt hr2_pos)
      have hs : ((r + 2 : ℕ) : ℝ) * ((1 / 4 : ℝ) / ((r + 2 : ℕ) : ℝ) * L) = (1 / 4 : ℝ) * L := by
        field_simp [ne_of_gt hr2_pos]
      linarith only [hmul, hs]
    have h2_log : ((r + 2 : ℕ) : ℝ) * Real.log L ≤ ((c' - c) / (2 * c')) * L := by
      have hmul := mul_le_mul_of_nonneg_left hLb (le_of_lt hr2_pos)
      have hs : ((r + 2 : ℕ) : ℝ) * (((c' - c) / (2 * c')) / ((r + 2 : ℕ) : ℝ) * L) =
          ((c' - c) / (2 * c')) * L := by field_simp [ne_of_gt hr2_pos]
      linarith only [hmul, hs]
    have hL_ge_c1 : Real.log (max (X₁ : ℝ) 4) + 2 * Real.log 2 + 2 ≤ L / 4 := by
      have h1 := le_trans (le_max_left _ _) hLc; linarith only [h1]
    have hL_ge_c2 : 2 * Real.log 2 + 2 ≤ ((c' - c) / (2 * c')) * L := by
      have h1 : 2 * (2 * Real.log 2 + 2) * c' / (c' - c) ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hLc)
      have hsub_pos : 0 < c' - c := by linarith only [hc'_gt]
      have hmul := (div_le_iff₀ hsub_pos).mp h1
      have h2 : ((c' - c) / (2 * c')) * L * (2 * c') = (c' - c) * L := by field_simp [ne_of_gt hc'_pos]
      nlinarith only [hmul, h2, hc'_pos]
    have hc'_ineq : c * L ≤ c' * (L - (((r + 2 : ℕ) : ℝ) * Real.log L + 2 * Real.log 2 + 2)) := by
      have hsum : ((r + 2 : ℕ) : ℝ) * Real.log L + 2 * Real.log 2 + 2 ≤ ((c' - c) / c') * L := by
        have hhalf : ((c' - c) / (2 * c')) * L + ((c' - c) / (2 * c')) * L = ((c' - c) / c') * L := by
          field_simp [ne_of_gt hc'_pos]; ring
        linarith only [h2_log, hL_ge_c2, hhalf]
      have hmul := mul_le_mul_of_nonneg_left hsum (le_of_lt hc'_pos)
      have hsimp : c' * (((c' - c) / c') * L) = (c' - c) * L := by field_simp [ne_of_gt hc'_pos]
      linarith only [hmul, hsimp]
    have hlog_half : 2 * Real.log L + 15 ≤ 3 * Real.log (L / 2) + 20 := by
      have hL_exp : 2 * Real.exp (3 * Real.log 2) ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hLc))
      have h1 : 3 * Real.log 2 ≤ Real.log (L / 2) := by
        have hle : Real.exp (3 * Real.log 2) ≤ L / 2 := by linarith only [hL_exp]
        have := Real.log_le_log (Real.exp_pos _) hle
        rwa [Real.log_exp] at this
      have hdiv : Real.log (L / 2) = Real.log L - Real.log 2 :=
        Real.log_div (by linarith only [hL4]) (by norm_num)
      linarith only [h1, hdiv, hlog2_pos]
    exact ⟨hL4, by linarith only [h1_log, hL_ge_c1], hc'_ineq, hlog_half⟩
  have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hlog_top.eventually hev_L)
  refine ⟨max X₀ (max X₁ 4), C₁ * (2 : ℝ) ^ (r + 2) + 4, by positivity, ?_⟩
  intro X w js Q hX_ge hw1 hw_le hlen hdisj
  have hX_X0 : X₀ ≤ X := le_trans (le_max_left _ _) hX_ge
  have hX_4 : 4 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX_ge)
  set L : ℝ := Real.log (X : ℝ)
  obtain ⟨hL4, hL_half, hL_c', hL_w⟩ := hX₀ X hX_X0
  have hL_pos : 0 < L := by linarith only [hL4]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  set K : ℕ := ⌈((r + 2 : ℕ) : ℝ) * Real.log L / Real.log 2⌉₊ + 1
  have hK_lo : ((r + 2 : ℕ) : ℝ) * Real.log L ≤ (K : ℝ) * Real.log 2 := by
    have h1 := Nat.le_ceil (((r + 2 : ℕ) : ℝ) * Real.log L / Real.log 2)
    have h2 : (⌈((r + 2 : ℕ) : ℝ) * Real.log L / Real.log 2⌉₊ : ℝ) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith
    have h3 : ((r + 2 : ℕ) : ℝ) * Real.log L / Real.log 2 ≤ (K : ℝ) := le_trans h1 h2
    exact (div_le_iff₀ hlog2_pos).mp h3
  have hK_hi : (K : ℝ) * Real.log 2 ≤ ((r + 2 : ℕ) : ℝ) * Real.log L + 2 * Real.log 2 := by
    have hnn : 0 ≤ ((r + 2 : ℕ) : ℝ) * Real.log L / Real.log 2 :=
      div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [hL4]))) (le_of_lt hlog2_pos)
    have h1 := Nat.ceil_lt_add_one hnn
    have h2 : (K : ℝ) = (⌈((r + 2 : ℕ) : ℝ) * Real.log L / Real.log 2⌉₊ : ℝ) + 1 := by
      dsimp only [K]; push_cast; rfl
    have h3 : (K : ℝ) ≤ ((r + 2 : ℕ) : ℝ) * Real.log L / Real.log 2 + 2 := by linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_right h3 (le_of_lt hlog2_pos)
    have h5 : (((r + 2 : ℕ) : ℝ) * Real.log L / Real.log 2 + 2) * Real.log 2 =
        ((r + 2 : ℕ) : ℝ) * Real.log L + 2 * Real.log 2 := by field_simp [ne_of_gt hlog2_pos]
    linarith only [h4, h5]
  -- Apply `probOddIcc_sub_le_of_dyadic` across shells `k < K`!
  have hshells : ∀ k < K,
      |probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) -
        (syrTupleLaw w Q) ^ r| ≤ C₁ * (2 : ℝ) ^ (r + 2) * L ^ (-((r + 2 : ℕ) : ℝ)) := by
    intro k hk
    set Y := X / 2 ^ k
    have hk_le_K : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast (le_of_lt hk)
    have h2k_le : (2 : ℝ) ^ k ≤ (X : ℝ) / (max (X₁ : ℝ) 4 * 2) := by
      have hlog_bd : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((X : ℝ) / (max (X₁ : ℝ) 4 * 2)) := by
        rw [Real.log_pow, Real.log_div (ne_of_gt hX_pos) (by positivity), Real.log_mul (by positivity) (by norm_num)]
        have hk_log2 : (k : ℝ) * Real.log 2 ≤ (K : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hk_le_K (le_of_lt hlog2_pos)
        have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        linarith only [hk_log2, hK_hi, hL_half, hlog2_lt1, hL4]
      have h1 := Real.exp_le_exp.mpr hlog_bd
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h1
    have hY_ge_half : (X : ℝ) / (2 * (2 : ℝ) ^ k) ≤ (Y : ℝ) := by
      have hdiv_ge2 : 2 ≤ (X : ℝ) / (2 : ℝ) ^ k := by
        have hmax4 : 4 ≤ max (X₁ : ℝ) 4 := le_max_right _ _
        have h1 : (2 : ℝ) ^ k * (max (X₁ : ℝ) 4 * 2) ≤ (X : ℝ) := (le_div_iff₀ (by positivity)).mp h2k_le
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [h1, hmax4, show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      have hfl : (X : ℝ) / (2 : ℝ) ^ k < (Y : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt_nat : X < (Y + 1) * 2 ^ k := by
          have hdm := Nat.div_add_mod X (2 ^ k)
          have hmlt := Nat.mod_lt X (Nat.pos_of_ne_zero (by positivity : 2 ^ k ≠ 0))
          dsimp only [Y]; nlinarith only [hdm, hmlt]
        exact_mod_cast hlt_nat
      have hhalf : (X : ℝ) / (2 * (2 : ℝ) ^ k) = ((X : ℝ) / (2 : ℝ) ^ k) / 2 := by ring
      linarith only [hfl, hdiv_ge2, hhalf]
    have hY_ge_X1 : X₁ ≤ Y := by
      have h1 : (X₁ : ℝ) ≤ (X : ℝ) / (2 * (2 : ℝ) ^ k) := by
        have hmax1 : (X₁ : ℝ) ≤ max (X₁ : ℝ) 4 := le_max_left _ _
        have h2 : (2 : ℝ) ^ k * (max (X₁ : ℝ) 4 * 2) ≤ (X : ℝ) := (le_div_iff₀ (by positivity)).mp h2k_le
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [h2, hmax1, show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
      exact_mod_cast le_trans h1 hY_ge_half
    have hLY_lo : L - (((r + 2 : ℕ) : ℝ) * Real.log L + 2 * Real.log 2 + 2) ≤ Real.log (Y : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hY_ge_half
      rw [Real.log_div (ne_of_gt hX_pos) (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow] at h1
      have hk_log2 : (k : ℝ) * Real.log 2 ≤ (K : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hk_le_K (le_of_lt hlog2_pos)
      have hlog2_lt1 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith only [h1, hk_log2, hK_hi, hlog2_lt1]
    have hLY_ge_half : L / 2 ≤ Real.log (Y : ℝ) := by
      have hlog_max_nn : 0 ≤ Real.log (max (X₁ : ℝ) 4) := Real.log_nonneg (by linarith only [le_max_right (X₁ : ℝ) 4])
      linarith only [hLY_lo, hL_half, hlog_max_nn]
    have hw_Y : (w : ℝ) ≤ 3 * Real.log (Real.log (Y : ℝ)) + 20 := by
      have hlog_mono : Real.log (L / 2) ≤ Real.log (Real.log (Y : ℝ)) :=
        Real.log_le_log (by linarith only [hL4]) hLY_ge_half
      linarith only [hw_le, hL_w, hlog_mono]
    have hdisj_Y : IsDisjointWindows w ⌊c' * Real.log (Y : ℝ)⌋₊ js := by
      have hfl_le : ⌊c * L⌋₊ ≤ ⌊c' * Real.log (Y : ℝ)⌋₊ :=
        Nat.floor_mono (le_trans hL_c' (mul_le_mul_of_nonneg_left hLY_lo (le_of_lt hc'_pos)))
      have hmono_disj : ∀ (l : List ℕ) (W₁ W₂ : ℕ), W₁ ≤ W₂ → IsDisjointWindows w W₁ l → IsDisjointWindows w W₂ l := by
        intro l; induction l with
        | nil => intro _ _ _ _; trivial
        | cons a t iht =>
          intro W₁ W₂ hW hd
          cases t with
          | nil => simp only [IsDisjointWindows] at hd ⊢; omega
          | cons b t' => exact ⟨hd.1, iht W₁ W₂ hW hd.2⟩
      exact hmono_disj js ⌊c * L⌋₊ ⌊c' * Real.log (Y : ℝ)⌋₊ hfl_le hdisj
    have hres := hdyad Y w js Q hY_ge_X1 hw1 hw_Y hlen hdisj_Y
    have hpow_le : (Real.log (Y : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (r + 2) * L ^ (-((r + 2 : ℕ) : ℝ)) := by
      have h1 : (Real.log (Y : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) ≤ (L / 2) ^ (-((r + 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith only [hL4]) hLY_ge_half
          (by linarith only [show (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) by positivity])
      have h2 : (L / 2) ^ (-((r + 2 : ℕ) : ℝ)) = (2 : ℝ) ^ (r + 2) * L ^ (-((r + 2 : ℕ) : ℝ)) := by
        rw [Real.div_rpow (le_of_lt hL_pos) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_natCast, div_inv_eq_mul, mul_comm]
      linarith only [h1, h2]
    have hmul := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hC1_pos)
    linarith only [hres, hmul]
  have hodd := probOddIcc_sub_le_of_dyadic (X := X) (K := K) (by omega)
    (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N)))
    (pow_nonneg (syrTupleLaw_nonneg w Q) _) (pow_le_one₀ (syrTupleLaw_nonneg w Q) (syrTupleLaw_le_one w Q))
    (by positivity) hshells
  -- Bound core tail `((oddIcc (X / 2^K)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 4 * L^{-(r + 2)}`!
  have hcore_le : ((oddIcc (X / 2 ^ K)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 4 * L ^ (-((r + 2 : ℕ) : ℝ)) := by
    rw [oddIcc_card_eq, oddIcc_card_eq]
    have h2K_ge : L ^ ((r + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ K := by
      rw [Real.rpow_def_of_pos hL_pos, ← Real.exp_log (show (0 : ℝ) < (2 : ℝ) ^ K by positivity), Real.log_pow]
      exact Real.exp_le_exp.mpr (by linarith only [hK_lo])
    have h2K_leX : (2 : ℝ) ^ K ≤ (X : ℝ) := by
      have hlog_bd : Real.log ((2 : ℝ) ^ K) ≤ L := by
        rw [Real.log_pow]
        have hlog_max_nn : 0 ≤ Real.log (max (X₁ : ℝ) 4) := Real.log_nonneg (by linarith only [le_max_right (X₁ : ℝ) 4])
        linarith only [hK_hi, hL_half, hlog_max_nn, hL4]
      have h1 := Real.exp_le_exp.mpr hlog_bd
      rwa [Real.exp_log (by positivity), Real.exp_log hX_pos] at h1
    have hnum_le : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
      have hdiv_ge1 : 1 ≤ X / 2 ^ K := by
        have h2K_le_nat : 2 ^ K ≤ X := by exact_mod_cast h2K_leX
        exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).mpr (by omega)
      have hnat : (X / 2 ^ K + 1) / 2 ≤ X / 2 ^ K := by omega
      have h1 : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) ≤ ((X / 2 ^ K : ℕ) : ℝ) := by exact_mod_cast hnat
      have h2 : ((X / 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ K ≤ (X : ℝ) := by
        exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le X (2 ^ K))
      exact le_trans h1 ((le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)).mpr h2)
    have hden_ge : (X : ℝ) / 4 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
      have hnat : X ≤ 4 * ((X + 1) / 2) := by omega
      have hR : (X : ℝ) ≤ 4 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hR]
    have hden_pos : (0 : ℝ) < (((X + 1) / 2 : ℕ) : ℝ) := by linarith only [hden_ge, hX_pos]
    calc (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ)
        ≤ ((X : ℝ) / (2 : ℝ) ^ K) / ((X : ℝ) / 4) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 4 / (2 : ℝ) ^ K := by field_simp [ne_of_gt hX_pos]
      _ ≤ 4 / L ^ ((r + 2 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2K_ge
      _ = 4 * L ^ (-((r + 2 : ℕ) : ℝ)) := by rw [Real.rpow_neg (le_of_lt hL_pos), div_eq_mul_inv]
  linarith only [hodd, hcore_le]

/-- **Elementary Alternating Taylor Sandwich for `exp(-x)` (`x ≥ 0`)**:
for ALL `x ≥ 0` and ALL `R ≥ 1`,
`∑_{s < 2R} (-x)^s / s! ≤ exp(-x) ≤ ∑_{s < 2R + 1} (-x)^s / s!`,
with gap `x^(2R) / (2R)!`. -/
private lemma exp_neg_taylor_sandwich {x : ℝ} (hx : 0 ≤ x) (R : ℕ) :
    (∑ s ∈ Finset.range (2 * R), (-x) ^ s / (s.factorial : ℝ)) ≤ Real.exp (-x) ∧
    Real.exp (-x) ≤ (∑ s ∈ Finset.range (2 * R + 1), (-x) ^ s / (s.factorial : ℝ)) := by
  -- Prove by induction on `n : ℕ` that `(-1)^n * (exp(-x) - ∑_{s < n} (-x)^s / s!) ≥ 0` for all `x ≥ 0`!
  have hsign : ∀ (n : ℕ) (y : ℝ), 0 ≤ y →
      0 ≤ (-1 : ℝ) ^ n * (Real.exp (-y) - ∑ s ∈ Finset.range n, (-y) ^ s / (s.factorial : ℝ)) := by
    intro n
    induction n with
    | zero =>
      intro y _; simp [le_of_lt (Real.exp_pos (-y))]
    | succ n ih =>
      intro y hy
      set F : ℝ → ℝ := fun t =>
        (-1 : ℝ) ^ (n + 1) * (Real.exp (-t) - ∑ s ∈ Finset.range (n + 1), (-t) ^ s / (s.factorial : ℝ))
      have hF0 : F 0 = 0 := by
        dsimp only [F]
        rw [neg_zero, Real.exp_zero, Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_pow (Nat.succ_ne_zero _),
          zero_div, Finset.sum_const_zero, zero_add, sub_self, mul_zero]
      have hderiv : ∀ t : ℝ, HasDerivAt F
          ((-1 : ℝ) ^ n * (Real.exp (-t) - ∑ s ∈ Finset.range n, (-t) ^ s / (s.factorial : ℝ))) t := by
        intro t
        have hexp_d : HasDerivAt (fun u => Real.exp (-u)) (-Real.exp (-t)) t := by
          have h1 := ((hasDerivAt_id' t).neg).exp
          convert h1 using 1; dsimp only [Pi.neg_apply]; ring
        have hsum_d : HasDerivAt (fun u => ∑ s ∈ Finset.range (n + 1), (-u) ^ s / (s.factorial : ℝ))
            (-∑ s ∈ Finset.range n, (-t) ^ s / (s.factorial : ℝ)) t := by
          have hterm : ∀ s : ℕ, HasDerivAt (fun u => (-u) ^ s / (s.factorial : ℝ))
              (if s = 0 then 0 else -((-t) ^ (s - 1) / ((s - 1).factorial : ℝ))) t := by
            intro s
            cases s with
            | zero =>
              simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
              exact hasDerivAt_const t (1 : ℝ)
            | succ k =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
              have h1 := (((hasDerivAt_id' t).neg).pow (k + 1)).div_const ((k + 1).factorial : ℝ)
              convert h1 using 1
              rw [Nat.factorial_succ, Nat.cast_mul]
              have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              simp only [Pi.neg_apply, Nat.add_sub_cancel]
              field_simp [hk1, hkf]
          have hd_all := HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun s _ => hterm s
          convert hd_all using 1
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero, Nat.succ_ne_zero, Nat.succ_sub_one, Finset.sum_neg_distrib]
        have hcomb := (hexp_d.sub hsum_d).const_mul ((-1 : ℝ) ^ (n + 1))
        convert hcomb using 1
        rw [pow_succ]; ring
      have hmono : MonotoneOn F (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [(hderiv t).deriv]
            exact ih t (le_of_lt (by simpa [interior_Ici] using ht)))
      have hge := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
      rwa [hF0] at hge
  have h1 := hsign (2 * R) x hx
  have h2 := hsign (2 * R + 1) x hx
  have hev : (-1 : ℝ) ^ (2 * R) = 1 := by rw [pow_mul]; norm_num
  have hodd : (-1 : ℝ) ^ (2 * R + 1) = -1 := by rw [pow_succ, hev]; norm_num
  rw [hev, one_mul] at h1
  rw [hodd] at h2
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

/-- **Non-overlapping `r`-subset count bounds (`nonOverlapping_powersetCard_bounds`)**:
inside `Finset.range k`, the number of `r`-subsets whose sorted elements satisfy
`IsDisjointWindows (t + 1) (k + t)` lies in `[Nat.choose (k - r * t) r, Nat.choose k r]`. -/
private lemma nonOverlapping_powersetCard_bounds (k r t : ℕ) :
    let nonOver := ((Finset.range k).powersetCard r).filter
      (fun S => IsDisjointWindows (t + 1) (k + t) (S.sort (· ≤ ·)))
    Nat.choose (k - r * t) r ≤ nonOver.card ∧ nonOver.card ≤ Nat.choose k r := by
  intro nonOver
  constructor
  · have hcard_dom : ((Finset.range (k - r * t)).powersetCard r).card = Nat.choose (k - r * t) r := by
      rw [Finset.card_powersetCard, Finset.card_range]
    rw [← hcard_dom]
    -- Inject `S ∈ powersetCard r (range (k - r * t))` via `i ↦ S.orderEmbOfFin(i) + i * t`!
    refine Finset.card_le_card_of_injOn
      (fun S =>
        if h : S.card = r then
          Finset.univ.image (fun i : Fin r => S.orderEmbOfFin h i + i.val * t)
        else ∅)
      ?_ ?_
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨hsub, hcard⟩
      simp only [Finset.mem_coe, nonOver, Finset.mem_filter, Finset.mem_powersetCard, hcard, ↓reduceDIte]
      set f : Fin r ↪o ℕ := S.orderEmbOfFin hcard
      let g : Fin r → ℕ := fun i => f i + i.val * t
      have hg_strict : StrictMono g := by
        intro i j hij
        have hf : f i < f j := f.strictMono hij
        have hi : i.val < j.val := hij
        dsimp only [g]
        have hmul : i.val * t ≤ j.val * t := Nat.mul_le_mul_right t (le_of_lt hi)
        omega
      set S' : Finset ℕ := Finset.univ.image g
      have hS'_sub : S' ⊆ Finset.range k := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        have hfi_mem : f i ∈ Finset.range (k - r * t) := hsub (S.orderEmbOfFin_mem hcard i)
        have hfi_lt : f i < k - r * t := Finset.mem_range.mp hfi_mem
        have hi_lt : i.val < r := i.isLt
        have hmul : i.val * t ≤ r * t := Nat.mul_le_mul_right t (le_of_lt hi_lt)
        exact Finset.mem_range.mpr (by dsimp only [g]; omega)
      have hS'_card : S'.card = r := by
        rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_univ, Fintype.card_fin]
      -- Show `S'.sort (· ≤ ·) = List.ofFn g`!
      have hsort_eq : S'.sort (· ≤ ·) = List.ofFn g := by
        have hperm : (S'.sort (· ≤ ·)).Perm (List.ofFn g) := by
          rw [List.perm_ext_iff_of_nodup (S'.sort_nodup (· ≤ ·))
            (List.nodup_ofFn.mpr hg_strict.injective)]
          intro x
          simp only [Finset.mem_sort, S', Finset.mem_image, Finset.mem_univ, true_and, List.mem_ofFn]
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          (S'.pairwise_sort (· ≤ ·)) (List.pairwise_ofFn.mpr fun i j hij => le_of_lt (hg_strict hij))
      have hdisj_S' : IsDisjointWindows (t + 1) (k + t) (S'.sort (· ≤ ·)) := by
        rw [hsort_eq]
        have haux : ∀ (m : ℕ) (h : Fin m → ℕ),
            (∀ i : Fin m, h i < k) →
            (∀ (i j : Fin m), i < j → h i + (t + 1) ≤ h j) →
            IsDisjointWindows (t + 1) (k + t) (List.ofFn h) := by
          intro m; induction m with
          | zero => intro _ _ _; trivial
          | succ m ihm =>
            intro h hlt hsep
            cases m with
            | zero =>
              rw [List.ofFn_succ, List.ofFn_zero]
              simp only [IsDisjointWindows]
              have := hlt 0; omega
            | succ m' =>
              have htail : List.ofFn (fun i : Fin (m' + 1) => h i.succ) =
                  h (Fin.succ 0) :: List.ofFn (fun i : Fin m' => h i.succ.succ) := List.ofFn_succ
              rw [List.ofFn_succ, htail]
              refine ⟨hsep 0 (Fin.succ 0) (by simp), ?_⟩
              rw [← htail]
              exact ihm (fun i => h i.succ) (fun i => hlt i.succ)
                (fun i j hij => hsep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
        refine haux r g ?_ ?_
        · intro i; exact Finset.mem_range.mp (hS'_sub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        · intro i j hij
          have hf : f i < f j := f.strictMono hij
          have hi : i.val + 1 ≤ j.val := hij
          have hmul : i.val * t + t ≤ j.val * t := by
            calc i.val * t + t = (i.val + 1) * t := by ring
              _ ≤ j.val * t := Nat.mul_le_mul_right t hi
          dsimp only [g]; omega
      exact ⟨⟨hS'_sub, hS'_card⟩, hdisj_S'⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have hc1 : S₁.card = r := (Finset.mem_powersetCard.mp hS₁).2
      have hc2 : S₂.card = r := (Finset.mem_powersetCard.mp hS₂).2
      simp only [hc1, hc2, ↓reduceDIte] at hEq
      let g₁ : Fin r → ℕ := fun i => S₁.orderEmbOfFin hc1 i + i.val * t
      let g₂ : Fin r → ℕ := fun i => S₂.orderEmbOfFin hc2 i + i.val * t
      have hg1_st : StrictMono g₁ := fun i j hij => by
        have := (S₁.orderEmbOfFin hc1).strictMono hij
        have := Nat.mul_le_mul_right t (le_of_lt (show i.val < j.val from hij))
        dsimp only [g₁]; omega
      have hg2_st : StrictMono g₂ := fun i j hij => by
        have := (S₂.orderEmbOfFin hc2).strictMono hij
        have := Nat.mul_le_mul_right t (le_of_lt (show i.val < j.val from hij))
        dsimp only [g₂]; omega
      -- Both `List.ofFn g₁` and `List.ofFn g₂` are sorted permutations of the same Finset, hence equal!
      have hlist_eq : List.ofFn g₁ = List.ofFn g₂ := by
        have hperm : (List.ofFn g₁).Perm (List.ofFn g₂) := by
          rw [List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hg1_st.injective)
            (List.nodup_ofFn.mpr hg2_st.injective)]
          intro x
          have hm1 : x ∈ List.ofFn g₁ ↔ x ∈ Finset.univ.image g₁ := by simp [List.mem_ofFn]
          have hm2 : x ∈ List.ofFn g₂ ↔ x ∈ Finset.univ.image g₂ := by simp [List.mem_ofFn]
          rw [hm1, hm2, hEq]
        exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
          (List.pairwise_ofFn.mpr fun i j hij => le_of_lt (hg1_st hij))
          (List.pairwise_ofFn.mpr fun i j hij => le_of_lt (hg2_st hij))
      have hf_eq : ∀ i : Fin r, S₁.orderEmbOfFin hc1 i = S₂.orderEmbOfFin hc2 i := by
        intro i
        have hget := congrArg (fun l : List ℕ => l[i.val]?) hlist_eq
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fin.eta] at hget
        have hg_eq : g₁ i = g₂ i := Option.some.inj hget
        dsimp only [g₁, g₂] at hg_eq; omega
      ext x
      constructor
      · intro hx
        have hx' : x ∈ Set.range (S₁.orderEmbOfFin hc1) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := hx'
        rw [hf_eq i]; exact S₂.orderEmbOfFin_mem hc2 i
      · intro hx
        have hx' : x ∈ Set.range (S₂.orderEmbOfFin hc2) := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        obtain ⟨i, rfl⟩ := hx'
        rw [← hf_eq i]; exact S₁.orderEmbOfFin_mem hc1 i
  · calc nonOver.card ≤ ((Finset.range k).powersetCard r).card := Finset.card_filter_le _ _
      _ = Nat.choose k r := by rw [Finset.card_powersetCard, Finset.card_range]

/-- Helper: if `S ⊆ range k` with `S.card = r` fails `IsDisjointWindows (t + 1) (k + t) (S.sort (· ≤ ·))`,
then `S` contains two elements `j₁ < j₂ < j₁ + (t + 1)`. -/
private lemma exists_overlap_of_not_isDisjointWindows {k t : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ Finset.range k)
    (hnot : ¬ IsDisjointWindows (t + 1) (k + t) (S.sort (· ≤ ·))) :
    ∃ j₁ ∈ S, ∃ j₂ ∈ S, j₁ < j₂ ∧ j₂ < j₁ + (t + 1) := by
  have haux : ∀ (l : List ℕ), l.Pairwise (· ≤ ·) → l.Nodup → (∀ x ∈ l, x < k) →
      ¬ IsDisjointWindows (t + 1) (k + t) l →
      ∃ j₁ ∈ l, ∃ j₂ ∈ l, j₁ < j₂ ∧ j₂ < j₁ + (t + 1) := by
    intro l
    induction l with
    | nil => intro _ _ _ h; exact absurd trivial h
    | cons a rest ih =>
      intro hpw hnd hlt hnot'
      cases rest with
      | nil =>
        exfalso; apply hnot'
        simp only [IsDisjointWindows]
        have := hlt a (by simp); omega
      | cons b rest' =>
        simp only [IsDisjointWindows, not_and] at hnot'
        have hab_le : a ≤ b := (List.pairwise_cons.mp hpw).1 b (by simp)
        have hab_ne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
        have hab : a < b := lt_of_le_of_ne hab_le hab_ne
        by_cases hgap : a + (t + 1) ≤ b
        · obtain ⟨j₁, hj₁, j₂, hj₂, h1, h2⟩ := ih (List.pairwise_cons.mp hpw).2 (List.nodup_cons.mp hnd).2
            (fun x hx => hlt x (by simp [hx])) (hnot' hgap)
          exact ⟨j₁, by simp [hj₁], j₂, by simp [hj₂], h1, h2⟩
        · exact ⟨a, by simp, b, by simp, hab, by omega⟩
  have hpw : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hlt : ∀ x ∈ S.sort (· ≤ ·), x < k := fun x hx =>
    Finset.mem_range.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp hx))
  obtain ⟨j₁, hj₁, j₂, hj₂, h1, h2⟩ := haux _ hpw hnd hlt hnot
  exact ⟨j₁, (Finset.mem_sort (· ≤ ·)).mp hj₁, j₂, (Finset.mem_sort (· ≤ ·)).mp hj₂, h1, h2⟩

/-- Helper: asymptotic convergence of `(Nat.choose (m X) r : ℝ) / (k X : ℝ)^r → 1 / r!`
whenever `k X → ∞` and `(m X : ℝ) / (k X : ℝ) → 1`. -/
private lemma tendsto_choose_div_pow_factorial {k m : ℕ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hm : Filter.Tendsto (fun X : ℕ => (m X : ℝ) / (k X : ℝ)) Filter.atTop (nhds 1))
    (r : ℕ) :
    Filter.Tendsto (fun X : ℕ => ((Nat.choose (m X) r : ℕ) : ℝ) / (k X : ℝ) ^ r)
      Filter.atTop (nhds (1 / (r.factorial : ℝ))) := by
  have hdesc_aux : ∀ (n d : ℕ), ((n.descFactorial d : ℕ) : ℝ) = ∏ i ∈ Finset.range d, ((n : ℝ) - (i : ℝ)) := by
    intro n d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, Nat.descFactorial_succ]
      by_cases hnd : d ≤ n
      · rw [Nat.cast_mul, ih, Nat.cast_sub hnd]; ring
      · have hgt : n < d := by omega
        have h0 : n.descFactorial d = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hgt
        rw [h0, mul_zero, Nat.cast_zero]
        rw [h0, Nat.cast_zero] at ih
        rw [← ih, zero_mul]
  have hdesc : ∀ n : ℕ, ((Nat.choose n r : ℕ) : ℝ) * (r.factorial : ℝ) =
      ∏ i ∈ Finset.range r, ((n : ℝ) - (i : ℝ)) := by
    intro n
    have hR : ((n.descFactorial r : ℕ) : ℝ) = ((r.factorial : ℕ) : ℝ) * ((Nat.choose n r : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n r
    rw [mul_comm, ← hR]; exact hdesc_aux n r
  have hprod_lim : ∀ d : ℕ, Filter.Tendsto
      (fun X : ℕ => ∏ i ∈ Finset.range d, (((m X : ℝ) - (i : ℝ)) / (k X : ℝ)))
      Filter.atTop (nhds 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hterm : Filter.Tendsto (fun X : ℕ => (((m X : ℝ) - (d : ℝ)) / (k X : ℝ))) Filter.atTop (nhds 1) := by
        have hi0 : Filter.Tendsto (fun X : ℕ => (d : ℝ) / (k X : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)
        have hsub := hm.sub hi0
        rw [sub_zero] at hsub
        exact hsub.congr fun X => by rw [sub_div]
      simpa only [Finset.prod_range_succ, mul_one] using ih.mul hterm
  have hdiv_lim : Filter.Tendsto
      (fun X : ℕ => (∏ i ∈ Finset.range r, (((m X : ℝ) - (i : ℝ)) / (k X : ℝ))) / (r.factorial : ℝ))
      Filter.atTop (nhds (1 / (r.factorial : ℝ))) :=
    (hprod_lim r).div_const (r.factorial : ℝ)
  refine hdiv_lim.congr' ?_
  filter_upwards [hk.eventually_ge_atTop 1] with X hX1
  have hk_ne : (k X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← hdesc (m X)]
  field_simp [hk_ne, hfac_ne]

/-- Shifted-scale `oddIcc (X / 2^v)` version of `syr_r_tuple_pattern_prob_oddIcc` (for lifting to `[1, X]`). -/
private lemma syr_r_tuple_pattern_prob_oddIcc_div
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ)) (r : ℕ) (hr : 1 ≤ r) (v : ℕ) :
    ∃ (X₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ (X w : ℕ) (js : List ℕ) (Q : List ℕ → Prop),
        X₀ ≤ X →
        1 ≤ w →
        (w : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 →
        js.length = r →
        IsDisjointWindows w ⌊c * Real.log (X : ℝ)⌋₊ js →
        |probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) -
          (syrTupleLaw w Q) ^ r| ≤ C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c < c' := by dsimp only [c']; linarith only [hc_hi]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_hi : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hc_hi]
  obtain ⟨X₁, C₁, hC1_pos, hodd1⟩ := syr_r_tuple_pattern_prob_oddIcc hc'_pos hc'_hi r hr
  set shift : ℝ := ((v + 1 : ℕ) : ℝ) * Real.log 2
  have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_X : ∀ᶠ X : ℕ in Filter.atTop,
      X₁ ≤ X / 2 ^ v ∧
      4 ≤ Real.log (X : ℝ) ∧
      Real.log (X : ℝ) / 2 ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) ∧
      c * Real.log (X : ℝ) ≤ c' * Real.log ((X / 2 ^ v : ℕ) : ℝ) ∧
      (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 ≤ 2 * Real.log (Real.log ((X / 2 ^ v : ℕ) : ℝ)) + 15 := by
    have h1 : ∀ᶠ X : ℕ in Filter.atTop, (2 ^ v * (max X₁ 4)) ≤ X := Filter.eventually_ge_atTop _
    have h2 : ∀ᶠ X : ℕ in Filter.atTop, max (2 * shift) (max (c' * shift / (c' - c)) (max (2 * Real.exp (4 * Real.log 2)) 4)) ≤
        Real.log (X : ℝ) := hlog_top.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [h1, h2] with X hX1 hXL
    have h2v_pos : 0 < 2 ^ v := Nat.pos_of_ne_zero (by positivity)
    have hdiv_ge : max X₁ 4 ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le h2v_pos).mpr (by rw [mul_comm]; exact hX1)
    have hdiv_X1 : X₁ ≤ X / 2 ^ v := le_trans (le_max_left _ _) hdiv_ge
    have hdiv_4 : 4 ≤ X / 2 ^ v := le_trans (le_max_right _ _) hdiv_ge
    have hL4 : 4 ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hXL
    have hX_pos : (0 : ℝ) < (X : ℝ) := by
      have : 1 ≤ X := by have : 1 ≤ 2 ^ v := Nat.one_le_two_pow; nlinarith [le_max_right X₁ 4]
      exact_mod_cast this
    have hY_ge_half : (X : ℝ) / (2 * (2 : ℝ) ^ v) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
      have hfl : (X : ℝ) / (2 : ℝ) ^ v < ((X / 2 ^ v : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt_nat : X < (X / 2 ^ v + 1) * 2 ^ v := by
          have hdm := Nat.div_add_mod X (2 ^ v)
          have hmlt := Nat.mod_lt X (Nat.pos_of_ne_zero (by positivity : 2 ^ v ≠ 0))
          nlinarith only [hdm, hmlt]
        exact_mod_cast hlt_nat
      have hdiv_ge2 : (2 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (by positivity)]
        have hnat : 2 * 2 ^ v ≤ X := by
          have : 4 * 2 ^ v ≤ X := by rw [mul_comm]; exact le_trans (Nat.mul_le_mul_left _ (le_max_right X₁ 4)) hX1
          omega
        exact_mod_cast hnat
      have hhalf : (X : ℝ) / (2 * (2 : ℝ) ^ v) = ((X : ℝ) / (2 : ℝ) ^ v) / 2 := by ring
      linarith only [hfl, hdiv_ge2, hhalf]
    have hlog_sub : Real.log (X : ℝ) - shift ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
      have hlog := Real.log_le_log (by positivity) hY_ge_half
      rw [Real.log_div (ne_of_gt hX_pos) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog
      dsimp only [shift]; push_cast; linarith only [hlog]
    have hhalf_log : Real.log (X : ℝ) / 2 ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
      have h2s : 2 * shift ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hXL
      linarith only [hlog_sub, h2s]
    have hc'_le : c * Real.log (X : ℝ) ≤ c' * Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
      have hs : c' * shift / (c' - c) ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hXL)
      have hsub_pos : 0 < c' - c := by linarith only [hc'_gt]
      have hmul := (div_le_iff₀ hsub_pos).mp hs
      have hmul2 := mul_le_mul_of_nonneg_left hlog_sub (le_of_lt hc'_pos)
      linarith only [hmul, hmul2]
    have hw_le : (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 ≤ 2 * Real.log (Real.log ((X / 2 ^ v : ℕ) : ℝ)) + 15 := by
      have hL_exp : 2 * Real.exp (4 * Real.log 2) ≤ Real.log (X : ℝ) :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hXL))
      have h1' : 4 * Real.log 2 ≤ Real.log (Real.log (X : ℝ) / 2) := by
        have hle : Real.exp (4 * Real.log 2) ≤ Real.log (X : ℝ) / 2 := by linarith only [hL_exp]
        have := Real.log_le_log (Real.exp_pos _) hle
        rwa [Real.log_exp] at this
      have hdiv : Real.log (Real.log (X : ℝ) / 2) = Real.log (Real.log (X : ℝ)) - Real.log 2 :=
        Real.log_div (by linarith only [hL4]) (by norm_num)
      have hmono : Real.log (Real.log (X : ℝ) / 2) ≤ Real.log (Real.log ((X / 2 ^ v : ℕ) : ℝ)) :=
        Real.log_le_log (by linarith only [hL4]) hhalf_log
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith only [h1', hdiv, hmono, hlog2_pos]
    exact ⟨hdiv_X1, hL4, hhalf_log, hc'_le, hw_le⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev_X
  refine ⟨X₀, C₁ * (2 : ℝ) ^ (r + 2), by positivity, ?_⟩
  intro X w js Q hX hw1 hw_le hlen hdisj
  obtain ⟨hdiv_X1, hL4, hhalf_log, hc'_le, hw_div⟩ := hX₀ X hX
  have hdisj_div : IsDisjointWindows w ⌊c' * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ js := by
    have hfl : ⌊c * Real.log (X : ℝ)⌋₊ ≤ ⌊c' * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := Nat.floor_mono hc'_le
    have hmono : ∀ (l : List ℕ) (W₁ W₂ : ℕ), W₁ ≤ W₂ → IsDisjointWindows w W₁ l → IsDisjointWindows w W₂ l := by
      intro l; induction l with
      | nil => intro _ _ _ _; trivial
      | cons a t iht =>
        intro W₁ W₂ hW hd; cases t with
        | nil => simp only [IsDisjointWindows] at hd ⊢; omega
        | cons b t' => exact ⟨hd.1, iht W₁ W₂ hW hd.2⟩
    exact hmono js _ _ hfl hdisj
  have hres := hodd1 (X / 2 ^ v) w js Q hdiv_X1 hw1 (le_trans hw_le hw_div) hlen hdisj_div
  have hpow : (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (r + 2) * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
    have h1 : (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) ≤
        (Real.log (X : ℝ) / 2) ^ (-((r + 2 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hL4]) hhalf_log
        (by linarith only [show (0 : ℝ) ≤ ((r + 2 : ℕ) : ℝ) by positivity])
    have h2 : (Real.log (X : ℝ) / 2) ^ (-((r + 2 : ℕ) : ℝ)) =
        (2 : ℝ) ^ (r + 2) * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
      rw [Real.div_rpow (by linarith only [hL4]) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_natCast, div_inv_eq_mul, mul_comm]
    linarith only [h1, h2]
  have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hC1_pos)
  linarith only [hres, hmul]

/-- **Universal `4.82×`-Past-Terras Poisson Law for Self-Disjoint Syracuse Patterns on `oddIcc (X / 2^v)`**:
covers BOTH Syracuse valuation exceedances (`t_pat = 0, a₀ = m + 1`) AND compressed longest odd
runs (`t_pat = m - 1, a₀ = 2`), for every `2`-adic slice `v : ℕ`! -/
private lemma syr_pattern_count_poisson_odd_Icc_div
    {c lam : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {k t_pat a₀ : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X + t_pat X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (ha₀_ge2 : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ a₀ X)
    (ht_le : ∀ᶠ X : ℕ in Filter.atTop, ((t_pat X + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12)
    (ht_div : Filter.Tendsto (fun X : ℕ => (t_pat X : ℝ) / (k X : ℝ)) Filter.atTop (nhds 0))
    (hmean : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X))
      Filter.atTop (nhds lam))
    (v t : ℕ) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc (X / 2 ^ v) (fun N =>
        ((Finset.range (k X)).filter (fun j =>
          hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))).card = t))
      Filter.atTop (nhds (poisPMF lam t)) := by
  have hΩ : ∀ᶠ X : ℕ in Filter.atTop, 0 < (oddIcc (X / 2 ^ v)).card := by
    filter_upwards [Filter.eventually_ge_atTop (2 ^ v)] with X hX
    rw [oddIcc_card_eq]
    have h1 : 1 ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero (by positivity))).mpr (by omega)
    omega
  have hmom : ∀ r : ℕ,
      Filter.Tendsto
        (fun X : ℕ => ∑ S ∈ (Finset.range (k X)).powersetCard r,
          (((oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ∈ S,
            hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))).card : ℝ) /
          ((oddIcc (X / 2 ^ v)).card : ℝ))
        Filter.atTop (nhds (lam ^ r / (r.factorial : ℝ))) := by
    intro r
    cases r with
    | zero =>
      simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, Finset.filter_true, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hΩ] with X hX
      exact (div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hX))).symm
    | succ r' =>
      set r := r' + 1
      obtain ⟨X₀, C, hC_pos, hrtup⟩ := syr_r_tuple_pattern_prob_oddIcc_div hc0 hc_hi r (by omega) v
      have hlo_ratio : Filter.Tendsto (fun X : ℕ => ((k X - r * t_pat X : ℕ) : ℝ) / (k X : ℝ))
          Filter.atTop (nhds 1) := by
        have hsub : Filter.Tendsto (fun X : ℕ => 1 - (r : ℝ) * ((t_pat X : ℝ) / (k X : ℝ)))
            Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub (ht_div.const_mul (r : ℝ))
        have hlt1 : ∀ᶠ X : ℕ in Filter.atTop, (r : ℝ) * ((t_pat X : ℝ) / (k X : ℝ)) < 1 := by
          have h0 : Filter.Tendsto (fun X : ℕ => (r : ℝ) * ((t_pat X : ℝ) / (k X : ℝ))) Filter.atTop (nhds 0) := by
            simpa using ht_div.const_mul (r : ℝ)
          exact h0.eventually (gt_mem_nhds zero_lt_one)
        refine hsub.congr' ?_
        filter_upwards [hlt1, hk_top.eventually_ge_atTop 1] with X hlt hX1
        have hk_pos : (0 : ℝ) < (k X : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle_nat : r * t_pat X ≤ k X := by
          have h1 : (r : ℝ) * (t_pat X : ℝ) < (k X : ℝ) := by
            have := mul_lt_mul_of_pos_right hlt hk_pos
            rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hk_pos), one_mul] at this
            exact this
          exact_mod_cast le_of_lt h1
        rw [Nat.cast_sub hle_nat, Nat.cast_mul, sub_div, div_self (ne_of_gt hk_pos), mul_div_assoc]
      have hhi_ratio : Filter.Tendsto (fun X : ℕ => (k X : ℝ) / (k X : ℝ)) Filter.atTop (nhds 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hk_top.eventually_ge_atTop 1] with X hX1
        exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
      have hch_lo := (tendsto_choose_div_pow_factorial hk_top hlo_ratio r).mul (hmean.pow r)
      have hch_hi := (tendsto_choose_div_pow_factorial hk_top hhi_ratio r).mul (hmean.pow r)
      have hlim_val : (1 / (r.factorial : ℝ)) * lam ^ r = lam ^ r / (r.factorial : ℝ) := by ring
      rw [hlim_val] at hch_lo hch_hi
      have herr_zero : Filter.Tendsto
          (fun X : ℕ => C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) Filter.atTop (nhds 0) := by
        have ht := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        simpa using ht.const_mul (C * c ^ r)
      have hlo_tot : Filter.Tendsto
          (fun X : ℕ => ((Nat.choose (k X - r * t_pat X) r : ℕ) : ℝ) / (k X : ℝ) ^ r *
              ((k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r -
            C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
          Filter.atTop (nhds (lam ^ r / (r.factorial : ℝ))) := by
        simpa using hch_lo.sub herr_zero
      have hhi_tot : Filter.Tendsto
          (fun X : ℕ => ((Nat.choose (k X) r : ℕ) : ℝ) / (k X : ℝ) ^ r *
              ((k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r +
            C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
          Filter.atTop (nhds (lam ^ r / (r.factorial : ℝ))) := by
        simpa using hch_hi.add herr_zero
      -- Helper for reducing the `powersetCard r` sum to `nonOver` and bounding each term!
      have hbounds : ∀ᶠ X : ℕ in Filter.atTop,
          ((Nat.choose (k X - r * t_pat X) r : ℕ) : ℝ) / (k X : ℝ) ^ r *
              ((k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r -
            C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
          (∑ S ∈ (Finset.range (k X)).powersetCard r,
            (((oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ∈ S,
              hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))).card : ℝ) /
            ((oddIcc (X / 2 ^ v)).card : ℝ)) ∧
          (∑ S ∈ (Finset.range (k X)).powersetCard r,
            (((oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ∈ S,
              hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))).card : ℝ) /
            ((oddIcc (X / 2 ^ v)).card : ℝ)) ≤
          ((Nat.choose (k X) r : ℕ) : ℝ) / (k X : ℝ) ^ r *
              ((k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r +
            C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop (max X₀ 3), hk_top.eventually_ge_atTop 1,
            hk_hor, ha₀_ge2, ht_le] with X hX hk1 hhor ha2 htle
        set nonOver := ((Finset.range (k X)).powersetCard r).filter
          (fun S => IsDisjointWindows (t_pat X + 1) (k X + t_pat X) (S.sort (· ≤ ·)))
        have hsum_red :
            (∑ S ∈ (Finset.range (k X)).powersetCard r,
              (((oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ∈ S,
                hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))).card : ℝ) /
              ((oddIcc (X / 2 ^ v)).card : ℝ)) =
            ∑ S ∈ nonOver, probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S,
              hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N))) := by
          rw [← Finset.sum_subset (Finset.filter_subset
            (fun S => IsDisjointWindows (t_pat X + 1) (k X + t_pat X) (S.sort (· ≤ ·))) _)]
          · refine Finset.sum_congr rfl fun S _ => by
              unfold probOddIcc; congr 1
              exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))
          · intro S hS hnot
            have hsub : S ⊆ Finset.range (k X) := (Finset.mem_powersetCard.mp hS).1
            have hnot_disj : ¬ IsDisjointWindows (t_pat X + 1) (k X + t_pat X) (S.sort (· ≤ ·)) := by
              intro hd; exact hnot (Finset.mem_filter.mpr ⟨hS, hd⟩)
            obtain ⟨j₁, hj₁, j₂, hj₂, h1, h2⟩ := exists_overlap_of_not_isDisjointWindows hsub hnot_disj
            have hemp : (oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ∈ S,
                hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N))) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro N _ hall
              exact hasSyrPat_self_disjoint ha2 h1 h2 ⟨hall j₁ hj₁, hall j₂ hj₂⟩
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        rw [hsum_red]
        have hper : ∀ S ∈ nonOver,
            |probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S,
                hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N))) -
              ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r| ≤
              C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
          intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSp, hSdisj⟩
          set js := S.sort (· ≤ ·)
          have hjs_len : js.length = r := by rw [Finset.length_sort]; exact (Finset.mem_powersetCard.mp hSp).2
          have hjs_disj : IsDisjointWindows (t_pat X + 1) ⌊c * Real.log (X : ℝ)⌋₊ js := by
            have hmono : ∀ (l : List ℕ) (W₁ W₂ : ℕ), W₁ ≤ W₂ →
                IsDisjointWindows (t_pat X + 1) W₁ l → IsDisjointWindows (t_pat X + 1) W₂ l := by
              intro l; induction l with
              | nil => intro _ _ _ _; trivial
              | cons a t iht =>
                intro W₁ W₂ hW hd; cases t with
                | nil => simp only [IsDisjointWindows] at hd ⊢; omega
                | cons b t' => exact ⟨hd.1, iht W₁ W₂ hW hd.2⟩
            exact hmono js (k X + t_pat X) _ hhor hSdisj
          have hprob_eq : probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S,
                hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N))) =
              probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ js,
                hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N))) := by
            unfold probOddIcc; congr 1
            exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by
              ext N; simp only [Finset.mem_filter, js, Finset.mem_sort]))
          have hres := hrtup X (t_pat X + 1) js (hasSyrPat (t_pat X) (a₀ X))
            (le_trans (le_max_left _ _) hX) (by omega) htle hjs_len hjs_disj
          rw [syrTupleLaw_hasSyrPat (t_pat X) (by omega : 1 ≤ a₀ X)] at hres
          rwa [hprob_eq]
        obtain ⟨hcard_lo, hcard_hi⟩ := nonOverlapping_powersetCard_bounds (k X) r (t_pat X)
        have hcard_le_pow : (nonOver.card : ℝ) ≤ (c * Real.log (X : ℝ)) ^ r := by
          have hch_le : Nat.choose (k X) r ≤ (k X) ^ r := by
            have hdf : ∀ n d : ℕ, n.descFactorial d ≤ n ^ d := by
              intro n d; induction d with
              | zero => simp
              | succ d ih =>
                rw [Nat.descFactorial_succ, pow_succ']
                exact Nat.mul_le_mul (Nat.sub_le n d) ih
            calc Nat.choose (k X) r ≤ r.factorial * Nat.choose (k X) r :=
                  Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
              _ = (k X).descFactorial r := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
              _ ≤ (k X) ^ r := hdf (k X) r
          have h1 : nonOver.card ≤ (k X) ^ r := le_trans hcard_hi hch_le
          have h2 : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (by exact_mod_cast (show k X ≤ ⌊c * Real.log (X : ℝ)⌋₊ by omega))
              (Nat.floor_le (mul_nonneg (le_of_lt hc0) (Real.log_natCast_nonneg X)))
          exact le_trans (by exact_mod_cast h1) (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 r)
        have herr_le : (nonOver.card : ℝ) * (C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) ≤
            C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
          have hLpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
          have hpow_eq : (c * Real.log (X : ℝ)) ^ r * (C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) =
              C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
            rw [mul_pow, ← Real.rpow_natCast (Real.log (X : ℝ)) r]
            have hrp : (Real.log (X : ℝ)) ^ (r : ℝ) * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) =
                (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
              rw [← Real.rpow_add hLpos]; congr 1; push_cast; ring
            calc c ^ r * (Real.log (X : ℝ)) ^ (r : ℝ) * (C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)))
                = C * c ^ r * ((Real.log (X : ℝ)) ^ (r : ℝ) * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) := by ring
              _ = C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by rw [hrp]
          rw [← hpow_eq]
          exact mul_le_mul_of_nonneg_right hcard_le_pow (by positivity)
        have hsum_diff : |∑ S ∈ nonOver, probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S,
              hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N))) -
            (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r| ≤
            C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
          have hrew : (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r =
              ∑ _S ∈ nonOver, ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hrew, ← Finset.sum_sub_distrib]
          calc |∑ S ∈ nonOver, (probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S,
                  hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N))) -
                ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r)|
              ≤ ∑ S ∈ nonOver, |probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S,
                  hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N))) -
                ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _S ∈ nonOver, C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := Finset.sum_le_sum hper
            _ = (nonOver.card : ℝ) * (C * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ C * c ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := herr_le
        have hk_ne : (k X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hcancel : ∀ a : ℝ, a / (k X : ℝ) ^ r * ((k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r =
            a * ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r := fun a => by
          rw [mul_pow]; field_simp [hk_ne]
        have hmain_lo : ((Nat.choose (k X - r * t_pat X) r : ℕ) : ℝ) / (k X : ℝ) ^ r *
              ((k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r ≤
            (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r := by
          rw [hcancel]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_lo) (by positivity)
        have hmain_hi : (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r ≤
            ((Nat.choose (k X) r : ℕ) : ℝ) / (k X : ℝ) ^ r *
              ((k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X)) ^ r := by
          rw [hcancel]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_hi) (by positivity)
        obtain ⟨hd1, hd2⟩ := abs_le.mp hsum_diff
        exact ⟨by linarith only [hd1, hmain_lo], by linarith only [hd2, hmain_hi]⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tot hhi_tot
        (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)
  have hres := bonferroni_poisson_limit (fun X => oddIcc (X / 2 ^ v)) k
    (fun X j N => hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))
    hΩ hmom t
  exact hres.congr fun X => by
    unfold probOddIcc; congr 1
    exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))

/-- Lifting `syr_pattern_count_poisson_odd_Icc_div` to ALL integers `[1, X]` via `probIcc_stripTwos_sub_le`! -/
private lemma syr_pattern_count_poisson_Icc
    {c lam : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ)) (hlam : 0 ≤ lam)
    {k t_pat a₀ : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X + t_pat X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (ha₀_ge2 : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ a₀ X)
    (ht_le : ∀ᶠ X : ℕ in Filter.atTop, ((t_pat X + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12)
    (ht_div : Filter.Tendsto (fun X : ℕ => (t_pat X : ℝ) / (k X : ℝ)) Filter.atTop (nhds 0))
    (hmean : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (a₀ X - 1 + t_pat X))
      Filter.atTop (nhds lam))
    (t : ℕ) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        ((Finset.range (k X)).filter (fun j =>
          hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j (stripTwos n))))).card = t))
      Filter.atTop (nhds (poisPMF lam t)) := by
  have hp0 : 0 ≤ poisPMF lam t := poisPMF_nonneg hlam t
  have hp1 : poisPMF lam t ≤ 1 := by
    have h1 : lam ^ t / (t.factorial : ℝ) ≤ Real.exp lam := by
      have := Real.sum_le_exp_of_nonneg hlam (t + 1)
      have hterm : lam ^ t / (t.factorial : ℝ) ≤ ∑ i ∈ Finset.range (t + 1), lam ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i => lam ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) (Finset.mem_range.mpr (by omega))
      linarith only [this, hterm]
    unfold poisPMF
    rw [Real.exp_neg, inv_mul_eq_div, div_div, mul_comm (Real.exp lam), ← div_div]
    exact (div_le_one (Real.exp_pos lam)).mpr h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `V` with `1 / 2^V < ε / 2`!
  have hpow0 : Filter.Tendsto (fun V : ℕ => 1 / (2 : ℝ) ^ V) Filter.atTop (nhds 0) := by
    simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  have hV_bd : 1 / (2 : ℝ) ^ V < ε / 2 := hV V le_rfl
  -- For each `v < V`, get threshold `X_v` where `|probOddIcc (X / 2^v) ... - poisPMF lam t| ≤ ε / 2`!
  have hev_all : ∀ᶠ X : ℕ in Filter.atTop,
      1 ≤ X ∧ ∀ v < V,
        |probOddIcc (X / 2 ^ v) (fun N =>
          ((Finset.range (k X)).filter (fun j =>
            hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))).card = t) -
          poisPMF lam t| ≤ ε / 2 := by
    have hfin : ∀ᶠ X : ℕ in Filter.atTop, ∀ v ∈ Finset.range V,
        |probOddIcc (X / 2 ^ v) (fun N =>
          ((Finset.range (k X)).filter (fun j =>
            hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))).card = t) -
          poisPMF lam t| ≤ ε / 2 := by
      rw [Filter.eventually_all_finset]
      intro v _
      have hlim := syr_pattern_count_poisson_odd_Icc_div hc0 hc_hi hk_top hk_hor ha₀_ge2 ht_le ht_div hmean v t
      filter_upwards [Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity) |> fun ⟨X₀, h⟩ =>
        Filter.eventually_atTop.mpr ⟨X₀, h⟩] with X hX
      rw [Real.dist_eq] at hX; exact le_of_lt hX
    filter_upwards [Filter.eventually_ge_atTop 1, hfin] with X hX1 hfv
    exact ⟨hX1, fun v hv => hfv v (Finset.mem_range.mpr hv)⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hfv⟩ := hX₀ X hX
  rw [Real.dist_eq]
  have hbd := probIcc_stripTwos_sub_le hX1
    (fun N => ((Finset.range (k X)).filter (fun j =>
      hasSyrPat (t_pat X) (a₀ X) (syracuseVals (t_pat X + 1) (syracuseIter j N)))).card = t)
    hp0 hp1 (by positivity) hfv
  linarith only [hbd, hV_bd]

/-- Elementary factorial-ratio sandwich for `C(k, r)` and `C(k - r * t, r)`. -/
private lemma choose_div_pow_bounds_ev (k r t : ℕ) (hkr : r * t + r ≤ k) :
    ((Nat.choose k r : ℕ) : ℝ) ≤ (k : ℝ) ^ r / (r.factorial : ℝ) ∧
    ((k : ℝ) - ((r * t + r : ℕ) : ℝ)) ^ r / (r.factorial : ℝ) ≤
      ((Nat.choose (k - r * t) r : ℕ) : ℝ) := by
  have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hdesc_le : ∀ n d : ℕ, n.descFactorial d ≤ n ^ d := by
    intro n d; induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.descFactorial_succ, pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le n d) ih
  have hdesc_ge : ∀ n d : ℕ, d ≤ n → (n - d) ^ d ≤ n.descFactorial d := by
    intro n d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hdn
      rw [Nat.descFactorial_succ, pow_succ']
      have h1 : n - (d + 1) ≤ n - d := by omega
      have h2 : (n - (d + 1)) ^ d ≤ (n - d) ^ d := Nat.pow_le_pow_left h1 d
      exact Nat.mul_le_mul h1 (le_trans h2 (ih (by omega)))
  constructor
  · rw [le_div_iff₀ hrf_pos]
    have hnat : Nat.choose k r * r.factorial ≤ k ^ r := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact hdesc_le k r
    exact_mod_cast hnat
  · rw [div_le_iff₀ hrf_pos]
    have hsub_eq : ((k : ℝ) - ((r * t + r : ℕ) : ℝ)) = (((k - r * t - r : ℕ) : ℝ)) := by
      rw [Nat.sub_sub, Nat.cast_sub hkr]
    rw [hsub_eq]
    have hnat : (k - r * t - r) ^ r ≤ Nat.choose (k - r * t) r * r.factorial := by
      rw [Nat.mul_comm ((k - r * t).choose r) r.factorial, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact hdesc_ge (k - r * t) r (by omega)
    exact_mod_cast hnat

/-- Elementary decay `M^(2*R) / (2*R)! → 0`: given `M ≥ 0, ε > 0`, pick `R ≥ 1` with `M^(2*R)/(2*R)! < ε`. -/
private lemma exists_pow_div_factorial_lt_ev {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 1 ≤ R ∧ M ^ (2 * R) / ((2 * R).factorial : ℝ) < ε := by
  set N : ℕ := ⌈2 * M⌉₊ + 1
  have hN_ge : 2 * M ≤ (N : ℝ) := by
    have h1 := Nat.le_ceil (2 * M)
    have h2 : (⌈2 * M⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show ⌈2 * M⌉₊ ≤ N by omega)
    linarith only [h1, h2]
  have hstep : ∀ d : ℕ,
      M ^ (N + d) / ((N + d).factorial : ℝ) ≤ (M ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hfac_pos : (0 : ℝ) < (((N + d) + 1 : ℕ) : ℝ) := by positivity
      have hM_div : M / (((N + d) + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hfac_pos (by norm_num : (0 : ℝ) < 2)]
        have hNd : (N : ℝ) ≤ (((N + d) + 1 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ N + d + 1 by omega)
        linarith only [hN_ge, hNd]
      have hlhs : M ^ (N + (d + 1)) / ((N + (d + 1)).factorial : ℝ) =
          (M ^ (N + d) / ((N + d).factorial : ℝ)) * (M / (((N + d) + 1 : ℕ) : ℝ)) := by
        rw [show N + (d + 1) = (N + d) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        have h1 : (((N + d) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h2 : (((N + d).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h1, h2]
      calc M ^ (N + (d + 1)) / ((N + (d + 1)).factorial : ℝ)
          = (M ^ (N + d) / ((N + d).factorial : ℝ)) * (M / (((N + d) + 1 : ℕ) : ℝ)) := hlhs
        _ ≤ ((M ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ d) * (1 / 2 : ℝ) :=
            mul_le_mul ih hM_div (by positivity) (by positivity)
        _ = (M ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ (d + 1) := by
            rw [mul_assoc, ← pow_succ]
  set C0 : ℝ := M ^ N / (N.factorial : ℝ)
  have hpow0 : Filter.Tendsto (fun d : ℕ => C0 * (1 / 2 : ℝ) ^ d) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul C0
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds hε))
  refine ⟨N + D + 1, by omega, ?_⟩
  have heq : 2 * (N + D + 1) = N + (N + 2 * D + 2) := by omega
  rw [heq]
  exact lt_of_le_of_lt (hstep (N + 2 * D + 2)) (hD _ (by omega))

/-- Uniform `t = 0` Discrete Gumbel Law for any monotone family of self-disjoint Syracuse patterns
`hasSyrPat (t_pat m) (a₀ m)` on `oddIcc (X / 2^v)` (`0 < c < 1 / log(4/3)`). -/
private lemma syr_pattern_zero_gumbel_odd_Icc_div
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {t_pat a₀ : ℕ → ℕ}
    (ha₀_ge2 : ∀ m, 1 ≤ m → 2 ≤ a₀ m)
    (hprob_exp : ∀ m, 1 ≤ m → a₀ m - 1 + t_pat m = m)
    (ht_le : ∀ m, 1 ≤ m → t_pat m ≤ m)
    (hmono : ∀ m₁ m₂, 1 ≤ m₁ → m₁ ≤ m₂ → ∀ N j,
      hasSyrPat (t_pat m₂) (a₀ m₂) (syracuseVals (t_pat m₂ + 1) (syracuseIter j N)) →
      hasSyrPat (t_pat m₁) (a₀ m₁) (syracuseVals (t_pat m₁ + 1) (syracuseIter j N)))
    (v : ℕ) :
    ∀ ε > 0, ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      |probOddIcc (X / 2 ^ v) (fun N =>
          ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N))) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m))| < ε := by
  intro ε hε
  -- Step 1: pick slightly larger horizon `c' ∈ (c, 1 / log(4/3))`, cutoff `M_big`, and Bonferroni order `R`.
  set c' : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc'_pos : 0 < c' := by dsimp only [c']; linarith only [hc0, hc_hi]
  have hc_lt_c' : c < c' := by dsimp only [c']; linarith only [hc_hi]
  have hc'_hi : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hc_hi]
  set M_big : ℝ := max 2 (2 * Real.log (8 / ε) + 2)
  have hM_ge2 : 2 ≤ M_big := le_max_left _ _
  have hM_pos : 0 < M_big := by linarith only [hM_ge2]
  have hexp_M_half : Real.exp (-(M_big / 2)) < ε / 4 := by
    have hlog_lt : Real.log (8 / ε) < M_big / 2 := by
      have h2 : 2 * Real.log (8 / ε) + 2 ≤ M_big := le_max_right _ _
      linarith only [h2]
    have h1 : Real.exp (Real.log (8 / ε)) < Real.exp (M_big / 2) := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity : 0 < 8 / ε)] at h1
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity : 0 < ε / 4)]
    have hinv : (ε / 4)⁻¹ = 4 / ε := by field_simp [ne_of_gt hε]
    rw [hinv]
    have : 4 / ε < 8 / ε := by
      rw [div_lt_div_iff₀ hε hε]; linarith only [hε]
    linarith only [h1, this]
  obtain ⟨R, hR1, hR_tail⟩ := exists_pow_div_factorial_lt_ev (le_of_lt hM_pos) (show 0 < ε / 8 by positivity)
  -- Step 2: collect uniform `r`-tuple bounds for `r = 1 .. 2*R`.
  have hall_r : ∀ r ∈ Finset.Icc 1 (2 * R),
      ∃ Xr : ℕ, ∃ Cr : ℝ, 0 < Cr ∧
        ∀ (X w : ℕ) (js : List ℕ) (Q : List ℕ → Prop),
          Xr ≤ X → 1 ≤ w → (w : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 →
          js.length = r → IsDisjointWindows w ⌊c' * Real.log (X : ℝ)⌋₊ js →
          |probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) -
            (syrTupleLaw w Q) ^ r| ≤ Cr * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
    intro r hr
    exact syr_r_tuple_pattern_prob_oddIcc_div hc'_pos hc'_hi r (Finset.mem_Icc.mp hr).1 v
  choose Xr_fn Cr_fn hCr_pos hrtup_fn using hall_r
  set X_max : ℕ := max 3 ((Finset.Icc 1 (2 * R)).sup (fun r => if h : r ∈ Finset.Icc 1 (2 * R) then Xr_fn r h else 0))
  set C_max : ℝ := 1 + ∑ r ∈ Finset.Icc 1 (2 * R), if h : r ∈ Finset.Icc 1 (2 * R) then Cr_fn r h else 0
  have hC_max_pos : 0 < C_max := by
    have hsum_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (2 * R), if h : r ∈ Finset.Icc 1 (2 * R) then Cr_fn r h else 0 :=
      Finset.sum_nonneg fun r hr => by simp only [hr, ↓reduceDIte]; exact le_of_lt (hCr_pos r hr)
    dsimp only [C_max]; linarith only [hsum_nn]
  have hrtup_unif : ∀ r, 1 ≤ r → r ≤ 2 * R → ∀ (X w : ℕ) (js : List ℕ) (Q : List ℕ → Prop),
      X_max ≤ X → 1 ≤ w → (w : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 →
      js.length = r → IsDisjointWindows w ⌊c' * Real.log (X : ℝ)⌋₊ js →
      |probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ js, Q (syracuseVals w (syracuseIter j N))) -
        (syrTupleLaw w Q) ^ r| ≤ C_max * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
    intro r hr1 hr2 X w js Q hX hw1 hw2 hlen hdisj
    have hmem : r ∈ Finset.Icc 1 (2 * R) := Finset.mem_Icc.mpr ⟨hr1, hr2⟩
    have hXr_le : Xr_fn r hmem ≤ X_max := by
      have hsup : (if h : r ∈ Finset.Icc 1 (2 * R) then Xr_fn r h else 0) ≤
          (Finset.Icc 1 (2 * R)).sup (fun r => if h : r ∈ Finset.Icc 1 (2 * R) then Xr_fn r h else 0) :=
        Finset.le_sup (f := fun r => if h : r ∈ Finset.Icc 1 (2 * R) then Xr_fn r h else 0) hmem
      simp only [hmem, ↓reduceDIte] at hsup
      exact le_trans hsup (le_max_right _ _)
    have hCr_le : Cr_fn r hmem ≤ C_max := by
      have hsingle : (if h : r ∈ Finset.Icc 1 (2 * R) then Cr_fn r h else 0) ≤
          ∑ s ∈ Finset.Icc 1 (2 * R), if h : s ∈ Finset.Icc 1 (2 * R) then Cr_fn s h else 0 :=
        Finset.single_le_sum (f := fun s => if h : s ∈ Finset.Icc 1 (2 * R) then Cr_fn s h else 0)
          (fun s hs => by simp only [hs, ↓reduceDIte]; exact le_of_lt (hCr_pos s hs)) hmem
      simp only [hmem, ↓reduceDIte] at hsingle
      dsimp only [C_max]; linarith only [hsingle]
    have hbd := hrtup_fn r hmem X w js Q (le_trans hXr_le hX) hw1 hw2 hlen hdisj
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by
      have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
      exact_mod_cast (show 1 < X by omega))
    have hrpow_nn : 0 ≤ (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (le_of_lt hlog_pos) _
    exact le_trans hbd (mul_le_mul_of_nonneg_right hCr_le hrpow_nn)
  -- Step 3: upper cutoff `m_hi X = ⌊(3/2) * log (k X) + 5⌋₊` and its asymptotic properties.
  set m_hi : ℕ → ℕ := fun X => ⌊(3 / 2 : ℝ) * Real.log (k X : ℝ) + 5⌋₊
  have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num [log2NumLo]) log2_gt_lo
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) :=
    lt_trans log2_lt_hi (by norm_num [log2NumHi])
  have hlog3_lt : Real.log 3 < (11 / 10 : ℝ) :=
    lt_trans log3_lt_hi (by norm_num [log3NumHi])
  have hc_lt_4 : c < 4 := by
    have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := by
      have h1 : Real.log (4 / 3 : ℝ) = Real.log 4 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith only [h1, h4, hlog2_gt, hlog3_lt]
    have hinv : 1 / Real.log (4 / 3 : ℝ) < 4 := by
      rw [div_lt_iff₀ hlog43_pos]; linarith only [h43_gt]
    linarith only [hc_hi, hinv]
  have hm_hi_le_loglog : ∀ᶠ X : ℕ in Filter.atTop,
      ((m_hi X + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 := by
    filter_upwards [Filter.eventually_ge_atTop 10, hk_top.eventually_ge_atTop 2, hk_hor] with X hX10 hk2 hhor
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hk_le_real : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
      le_trans (by exact_mod_cast hhor) (Nat.floor_le (by positivity))
    have hlog_k_le : Real.log (k X : ℝ) ≤ Real.log c + Real.log (Real.log (X : ℝ)) := by
      rw [← Real.log_mul (ne_of_gt hc0) (ne_of_gt hlogX_pos)]
      exact Real.log_le_log (by positivity) hk_le_real
    have hlogc_lt : Real.log c ≤ 2 := by
      have h1 : Real.log c ≤ Real.log 4 := Real.log_le_log hc0 (le_of_lt hc_lt_4)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith only [h1, h4, hlog2_lt]
    have hm_le : (m_hi X : ℝ) ≤ (3 / 2 : ℝ) * Real.log (k X : ℝ) + 5 :=
      Nat.floor_le (by
        have : 0 ≤ Real.log (k X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k X by omega))
        linarith only [this])
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hm_le, hlog_k_le, hlogc_lt]
  have hk_add_m_hi_le : ∀ᶠ X : ℕ in Filter.atTop, k X + m_hi X ≤ ⌊c' * Real.log (X : ℝ)⌋₊ := by
    have hloglog_div : Filter.Tendsto (fun X : ℕ => ((3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 13) / Real.log (X : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Filter.Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
        h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have h3 : Filter.Tendsto (fun X : ℕ => (13 : ℝ) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have h4 := (h2.const_mul (3 / 2 : ℝ)).add h3
      simp only [mul_zero, add_zero] at h4
      exact h4.congr fun X => by ring
    filter_upwards [Filter.eventually_ge_atTop 10, hk_hor, hm_hi_le_loglog,
      hloglog_div.eventually (gt_mem_nhds (show 0 < c' - c by linarith only [hc_lt_c']))] with X hX10 hhor hmle hsmall
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hmul : (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 13 < (c' - c) * Real.log (X : ℝ) := by
      rwa [div_lt_iff₀ hlogX_pos] at hsmall
    have hk_real : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
      le_trans (by exact_mod_cast hhor) (Nat.floor_le (by positivity))
    have hsum_le : ((k X + m_hi X : ℕ) : ℝ) ≤ c' * Real.log (X : ℝ) := by
      rw [Nat.cast_add]
      have hm_le' : (m_hi X : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 := by
        rw [Nat.cast_add, Nat.cast_one] at hmle; linarith only [hmle]
      linarith only [hk_real, hm_le', hmul]
    exact Nat.le_floor hsum_le
  -- `x_hi X = (k X) * (1/2)^(m_hi X) → 0`
  have hx_hi_zero : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X))
      Filter.atTop (nhds 0) := by
    have hδ_pos : 0 < (3 / 2 : ℝ) * Real.log 2 - 1 := by linarith only [hlog2_gt]
    have htop : Filter.Tendsto (fun X : ℕ => (k X : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hk_top
    have hrpow0 : Filter.Tendsto (fun X : ℕ => (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2 - 1)))
        Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hδ_pos).comp htop
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => by positivity) ?_ hrpow0
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have hm_ge : (3 / 2 : ℝ) * Real.log (k X : ℝ) ≤ (m_hi X : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((3 / 2 : ℝ) * Real.log (k X : ℝ) + 5)
      linarith only [hlt]
    have hpow_le : (1 / 2 : ℝ) ^ (m_hi X) ≤ (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hk_pos]
      apply Real.exp_le_exp.mpr
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith only [hm_ge, hlog2_pos]
    calc (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X)
        ≤ (k X : ℝ) * (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt hk_pos)
      _ = (k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2)) := by rw [Real.rpow_one]
      _ = (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2 - 1)) := by
          rw [← Real.rpow_add hk_pos]; congr 1; ring
  -- `(2 * R * m_hi X + 2 * R) / k X → 0`
  have hm_hi_div_k : Filter.Tendsto (fun X : ℕ => ((2 * R * m_hi X + 2 * R : ℕ) : ℝ) / (k X : ℝ))
      Filter.atTop (nhds 0) := by
    have hlogk_div : Filter.Tendsto (fun X : ℕ => ((3 / 2 : ℝ) * Real.log (k X : ℝ) + 6) / (k X : ℝ))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have htop : Filter.Tendsto (fun X : ℕ => (k X : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp hk_top
      have h2 : Filter.Tendsto (fun X : ℕ => (3 / 2 : ℝ) * (Real.log (k X : ℝ) / (k X : ℝ)))
          Filter.atTop (nhds ((3 / 2 : ℝ) * 0)) := (h1.comp htop).const_mul (3 / 2 : ℝ)
      have h3 : Filter.Tendsto (fun X : ℕ => (6 : ℝ) / (k X : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop htop
      have h4 := h2.add h3
      simp only [mul_zero, add_zero] at h4
      exact h4.congr fun X => by ring
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => by positivity) ?_
      (by simpa only [mul_zero] using hlogk_div.const_mul ((2 * R : ℕ) : ℝ))
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have hm_le : (m_hi X : ℝ) ≤ (3 / 2 : ℝ) * Real.log (k X : ℝ) + 5 :=
      Nat.floor_le (by
        have : 0 ≤ Real.log (k X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k X by omega))
        linarith only [this])
    rw [Nat.cast_add, Nat.cast_mul,
      show ((2 * R : ℕ) : ℝ) * (m_hi X : ℝ) + ((2 * R : ℕ) : ℝ) = ((2 * R : ℕ) : ℝ) * ((m_hi X : ℝ) + 1) by ring,
      mul_div_assoc]
    have h2R_nn : (0 : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by positivity
    have hnum : (m_hi X : ℝ) + 1 ≤ (3 / 2 : ℝ) * Real.log (k X : ℝ) + 6 := by linarith only [hm_le]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (le_of_lt hk_pos)) h2R_nn
  -- Step 4: combine all `X` thresholds into one `∀ᶠ X`!
  set δ_term : ℝ := ε / (8 * ((2 * R + 1 : ℕ) : ℝ))
  have hδ_term_pos : 0 < δ_term := by positivity
  set M_pow_max : ℝ := M_big ^ (2 * R) * ((2 * R : ℕ) : ℝ)
  have hM_pow_pos : 0 < M_pow_max := by positivity
  set c'_pow_max : ℝ := (max 1 c') ^ (2 * R)
  have hc'_pow_pos : 0 < c'_pow_max := by positivity
  have herr_log : Filter.Tendsto (fun X : ℕ => C_max * c'_pow_max * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
      Filter.atTop (nhds 0) := by
    have ht : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ (-(2 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using ht.const_mul (C_max * c'_pow_max)
  have herr_bern : Filter.Tendsto
      (fun X : ℕ => M_pow_max * (((2 * R * m_hi X + 2 * R : ℕ) : ℝ) / (k X : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using hm_hi_div_k.const_mul M_pow_max
  have hexp_hi : Filter.Tendsto (fun X : ℕ => 1 - Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℕ => Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X))))
        Filter.atTop (nhds 1) := by
      have h0 := (Real.continuous_exp.tendsto 0).comp (by simpa only [neg_zero] using hx_hi_zero.neg)
      rwa [Real.exp_zero] at h0
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  filter_upwards [Filter.eventually_ge_atTop (max X_max (2 ^ (v + 1))),
    hk_top.eventually_ge_atTop 2, hm_hi_le_loglog, hk_add_m_hi_le,
    hx_hi_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hm_hi_div_k.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    herr_log.eventually (gt_mem_nhds (show 0 < δ_term / 2 by positivity)),
    herr_bern.eventually (gt_mem_nhds (show 0 < δ_term / 2 by positivity)),
    hexp_hi.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with
    X hX hk2 hm_le_ll hhor_all hx_hi_lt1 hdiv_lt1 herr1 herr2 hexp_hi_small
  have hX_max : X_max ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX_max
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hΩ_pos : 0 < (oddIcc (X / 2 ^ v)).card := by
    rw [oddIcc_card_eq]
    have h2v : 2 ^ (v + 1) ≤ X := le_trans (le_max_right _ _) hX
    have hdiv_ge : 2 ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by
      rw [pow_succ'] at h2v; omega)
    omega
  have hm_hi_ge1 : 1 ≤ m_hi X := by
    dsimp only [m_hi]
    have h0 : 0 ≤ Real.log (k X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k X by omega))
    exact Nat.le_floor (by linarith only [h0])
  have h2R_le_k : 2 * R * m_hi X + 2 * R ≤ k X := by
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have h1 : ((2 * R * m_hi X + 2 * R : ℕ) : ℝ) < (k X : ℝ) := by rwa [div_lt_one hk_pos] at hdiv_lt1
    exact_mod_cast le_of_lt h1
  -- Helper: Middle-regime bound (`1 ≤ m ≤ m_hi X` and `(k X) * (1/2)^m ≤ M_big`) gives `< ε / 2`!
  have hmiddle : ∀ m : ℕ, 1 ≤ m → m ≤ m_hi X → (k X : ℝ) * (1 / 2 : ℝ) ^ m ≤ M_big →
      |probOddIcc (X / 2 ^ v) (fun N =>
          ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N))) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m))| < ε / 2 := by
    intro m hm1 hm_le_hi hx_le_M
    set x : ℝ := (k X : ℝ) * (1 / 2 : ℝ) ^ m
    have hx_nn : 0 ≤ x := by positivity
    set E : ℕ → ℕ → Prop := fun j N =>
      hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N))
    set Sr : ℕ → ℝ := fun r =>
      ∑ S ∈ (Finset.range (k X)).powersetCard r,
        (((oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ∈ S, E j N)).card : ℝ) /
        ((oddIcc (X / 2 ^ v)).card : ℝ)
    -- Event equality with `card = 0`
    have hprob_eq_card0 :
        probOddIcc (X / 2 ^ v) (fun N => ∀ j < k X, ¬ E j N) =
          (((oddIcc (X / 2 ^ v)).filter (fun N =>
            ((Finset.range (k X)).filter (fun j => E j N)).card = 0)).card : ℝ) /
          ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      unfold probOddIcc; congr 1
      refine congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card ?_)
      ext N
      simp only [Finset.mem_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range]
    -- Apply `bonferroni_indicator_sandwich` summed over `oddIcc (X / 2^v)` at `t = 0`!
    have hbonf :
        (∑ r ∈ Finset.range (2 * R), (-1 : ℝ) ^ r * Sr r) ≤
          probOddIcc (X / 2 ^ v) (fun N => ∀ j < k X, ¬ E j N) ∧
        probOddIcc (X / 2 ^ v) (fun N => ∀ j < k X, ¬ E j N) ≤
          (∑ r ∈ Finset.range (2 * R + 1), (-1 : ℝ) ^ r * Sr r) := by
      rw [hprob_eq_card0]
      have hΩ_posR : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr hΩ_pos
      have hpt : ∀ N ∈ oddIcc (X / 2 ^ v),
          (∑ r ∈ Finset.range (2 * R), (-1 : ℝ) ^ r *
              ((Finset.range (k X)).powersetCard r).sum (fun S => if ∀ j ∈ S, E j N then (1 : ℝ) else 0)) ≤
            (if ((Finset.range (k X)).filter (fun j => E j N)).card = 0 then (1 : ℝ) else 0) ∧
          (if ((Finset.range (k X)).filter (fun j => E j N)).card = 0 then (1 : ℝ) else 0) ≤
          (∑ r ∈ Finset.range (2 * R + 1), (-1 : ℝ) ^ r *
              ((Finset.range (k X)).powersetCard r).sum (fun S => if ∀ j ∈ S, E j N then (1 : ℝ) else 0)) := by
        intro N _
        have hs := bonferroni_indicator_sandwich ((Finset.range (k X)).filter (fun j => E j N)).card 0 hR1
        have hch : ∀ r : ℕ, ((Nat.choose ((Finset.range (k X)).filter (fun j => E j N)).card r : ℕ) : ℝ) =
            ((Finset.range (k X)).powersetCard r).sum (fun S => if ∀ j ∈ S, E j N then (1 : ℝ) else 0) := by
          intro r
          rw [← Finset.card_powersetCard, Finset.sum_boole]
          congr 1
          refine congrArg Finset.card ?_
          ext S
          simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
          constructor
          · rintro ⟨hsub, hcard⟩
            exact ⟨⟨fun j hj => (hsub hj).1, hcard⟩, fun j hj => (hsub hj).2⟩
          · rintro ⟨⟨hsub, hcard⟩, hall⟩
            exact ⟨fun j hj => ⟨hsub hj, hall j hj⟩, hcard⟩
        simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, hch] at hs
        exact hs
      have havg_sum : ∀ M : ℕ,
          (∑ N ∈ oddIcc (X / 2 ^ v), ∑ r ∈ Finset.range M, (-1 : ℝ) ^ r *
            ((Finset.range (k X)).powersetCard r).sum (fun S => if ∀ j ∈ S, E j N then (1 : ℝ) else 0)) /
            ((oddIcc (X / 2 ^ v)).card : ℝ) =
          ∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * Sr r := by
        intro M
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, mul_div_assoc]; congr 1
        dsimp only [Sr]
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun S _ => ?_
        congr 1; rw [Finset.sum_boole]
      have hcard_sum :
          (∑ N ∈ oddIcc (X / 2 ^ v),
            if ((Finset.range (k X)).filter (fun j => E j N)).card = 0 then (1 : ℝ) else 0) /
            ((oddIcc (X / 2 ^ v)).card : ℝ) =
          (((oddIcc (X / 2 ^ v)).filter (fun N =>
            ((Finset.range (k X)).filter (fun j => E j N)).card = 0)).card : ℝ) /
            ((oddIcc (X / 2 ^ v)).card : ℝ) := by
        congr 1; rw [Finset.sum_boole]
      constructor
      · rw [← havg_sum (2 * R), ← hcard_sum]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun N hN => (hpt N hN).1) (le_of_lt hΩ_posR)
      · rw [← havg_sum (2 * R + 1), ← hcard_sum]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun N hN => (hpt N hN).2) (le_of_lt hΩ_posR)
    -- Bound each moment `|Sr r - x^r / r!| < δ_term` for `r ≤ 2 * R`!
    have hSr_approx : ∀ r ≤ 2 * R, |Sr r - x ^ r / (r.factorial : ℝ)| < δ_term := by
      intro r hr
      cases r with
      | zero =>
        have hS0 : Sr 0 = 1 := by
          dsimp only [Sr]
          simp only [Finset.powersetCard_zero, Finset.sum_singleton, Finset.notMem_empty,
            IsEmpty.forall_iff, implies_true, Finset.filter_true]
          exact div_self (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hΩ_pos))
        rw [hS0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self, abs_zero]
        exact hδ_term_pos
      | succ r' =>
        set r := r' + 1
        set nonOver := ((Finset.range (k X)).powersetCard r).filter
          (fun S => IsDisjointWindows (t_pat m + 1) (k X + t_pat m) (S.sort (· ≤ ·)))
        have ha2 : 2 ≤ a₀ m := ha₀_ge2 m hm1
        have htm_le : t_pat m ≤ m_hi X := le_trans (ht_le m hm1) hm_le_hi
        have hsum_red : Sr r = ∑ S ∈ nonOver, probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S, E j N) := by
          dsimp only [Sr]
          rw [← Finset.sum_subset (Finset.filter_subset
            (fun S => IsDisjointWindows (t_pat m + 1) (k X + t_pat m) (S.sort (· ≤ ·))) _)]
          · refine Finset.sum_congr rfl fun S _ => by
              unfold probOddIcc; congr 1
              exact congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))
          · intro S hS hnot
            have hsub : S ⊆ Finset.range (k X) := (Finset.mem_powersetCard.mp hS).1
            have hnot_disj : ¬ IsDisjointWindows (t_pat m + 1) (k X + t_pat m) (S.sort (· ≤ ·)) := by
              intro hd; exact hnot (Finset.mem_filter.mpr ⟨hS, hd⟩)
            obtain ⟨j₁, hj₁, j₂, hj₂, h1, h2⟩ := exists_overlap_of_not_isDisjointWindows hsub hnot_disj
            have hemp : (oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ∈ S, E j N) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro N _ hall
              exact hasSyrPat_self_disjoint ha2 h1 h2 ⟨hall j₁ hj₁, hall j₂ hj₂⟩
            rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
        -- Per-tuple approximation via `hrtup_unif`
        have hper : ∀ S ∈ nonOver,
            |probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S, E j N) - ((1 / 2 : ℝ) ^ m) ^ r| ≤
              C_max * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) := by
          intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSp, hSdisj⟩
          set js := S.sort (· ≤ ·)
          have hjs_len : js.length = r := by rw [Finset.length_sort]; exact (Finset.mem_powersetCard.mp hSp).2
          have hhor_m : k X + t_pat m ≤ ⌊c' * Real.log (X : ℝ)⌋₊ := le_trans (by omega) hhor_all
          have hjs_disj : IsDisjointWindows (t_pat m + 1) ⌊c' * Real.log (X : ℝ)⌋₊ js := by
            have hmono_w : ∀ (l : List ℕ) (W₁ W₂ : ℕ), W₁ ≤ W₂ →
                IsDisjointWindows (t_pat m + 1) W₁ l → IsDisjointWindows (t_pat m + 1) W₂ l := by
              intro l; induction l with
              | nil => intro _ _ _ _; trivial
              | cons a t iht =>
                intro W₁ W₂ hW hd; cases t with
                | nil => simp only [IsDisjointWindows] at hd ⊢; omega
                | cons b t' => exact ⟨hd.1, iht W₁ W₂ hW hd.2⟩
            exact hmono_w js (k X + t_pat m) _ hhor_m hSdisj
          have hprob_eq : probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S, E j N) =
              probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ js, E j N) := by
            unfold probOddIcc; congr 1
            exact congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card (by
              ext N; simp only [Finset.mem_filter, js, Finset.mem_sort]))
          have hw_le : ((t_pat m + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 :=
            le_trans (by exact_mod_cast (show t_pat m + 1 ≤ m_hi X + 1 by omega)) hm_le_ll
          have hres := hrtup_unif r (by omega) hr X (t_pat m + 1) js (hasSyrPat (t_pat m) (a₀ m))
            hX_max (by omega) hw_le hjs_len hjs_disj
          rw [syrTupleLaw_hasSyrPat (t_pat m) (by omega : 1 ≤ a₀ m), hprob_exp m hm1] at hres
          rwa [hprob_eq]
        -- Triangle 1: `|Sr r - nonOver.card * (1/2)^(m*r)| < δ_term / 2`
        obtain ⟨hcard_lo, hcard_hi⟩ := nonOverlapping_powersetCard_bounds (k X) r (t_pat m)
        have hrt_le : r * t_pat m + r ≤ k X := by
          have : r * t_pat m + r ≤ 2 * R * m_hi X + 2 * R := by
            have h1 : r * t_pat m ≤ (2 * R) * m_hi X := Nat.mul_le_mul hr htm_le
            omega
          omega
        obtain ⟨hch_hi, hch_lo⟩ := choose_div_pow_bounds_ev (k X) r (t_pat m) hrt_le
        have htri1 : |Sr r - (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r| < δ_term / 2 := by
          rw [hsum_red]
          have hsub_eq : (∑ S ∈ nonOver, probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S, E j N)) -
              (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r =
              ∑ S ∈ nonOver, (probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S, E j N) - ((1 / 2 : ℝ) ^ m) ^ r) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [hsub_eq]
          have hsum_le : |∑ S ∈ nonOver, (probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S, E j N) - ((1 / 2 : ℝ) ^ m) ^ r)| ≤
              (nonOver.card : ℝ) * (C_max * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) := by
            calc |∑ S ∈ nonOver, (probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S, E j N) - ((1 / 2 : ℝ) ^ m) ^ r)|
                ≤ ∑ S ∈ nonOver, |probOddIcc (X / 2 ^ v) (fun N => ∀ j ∈ S, E j N) - ((1 / 2 : ℝ) ^ m) ^ r| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _S ∈ nonOver, (C_max * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) :=
                  Finset.sum_le_sum fun S hS => hper S hS
              _ = (nonOver.card : ℝ) * (C_max * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_le_pow : (nonOver.card : ℝ) ≤ (c' * Real.log (X : ℝ)) ^ r := by
            have h1 : (nonOver.card : ℝ) ≤ ((Nat.choose (k X) r : ℕ) : ℝ) := by exact_mod_cast hcard_hi
            have h2 : (k X : ℝ) ^ r / (r.factorial : ℝ) ≤ (k X : ℝ) ^ r :=
              div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos r)
            have h3 : (k X : ℝ) ≤ c' * Real.log (X : ℝ) :=
              le_trans (by exact_mod_cast (show k X ≤ ⌊c' * Real.log (X : ℝ)⌋₊ by omega))
                (Nat.floor_le (by positivity))
            exact le_trans h1 (le_trans hch_hi (le_trans h2 (pow_le_pow_left₀ (by positivity) h3 r)))
          have hc'_r_le : c' ^ r ≤ c'_pow_max := by
            dsimp only [c'_pow_max]
            calc c' ^ r ≤ (max 1 c') ^ r := pow_le_pow_left₀ (le_of_lt hc'_pos) (le_max_right _ _) r
              _ ≤ (max 1 c') ^ (2 * R) := pow_le_pow_right₀ (le_max_left _ _) hr
          have hrpow_mul : (Real.log (X : ℝ)) ^ r * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)) =
              (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hlogX_pos]; congr 1; push_cast; ring
          have hbd_tot : (nonOver.card : ℝ) * (C_max * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) ≤
              C_max * c'_pow_max * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
            calc (nonOver.card : ℝ) * (C_max * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ)))
                ≤ (c' * Real.log (X : ℝ)) ^ r * (C_max * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_right hcard_le_pow (by positivity)
              _ = C_max * c' ^ r * ((Real.log (X : ℝ)) ^ r * (Real.log (X : ℝ)) ^ (-((r + 2 : ℕ) : ℝ))) := by
                  rw [mul_pow]; ring
              _ = C_max * c' ^ r * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by rw [hrpow_mul]
              _ ≤ C_max * c'_pow_max * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hc'_r_le (le_of_lt hC_max_pos))
                    (Real.rpow_nonneg (le_of_lt hlogX_pos) _)
          exact lt_of_le_of_lt (le_trans hsum_le hbd_tot) herr1
        -- Triangle 2: `|nonOver.card * (1/2)^(m*r) - x^r / r!| < δ_term / 2` via Bernoulli!
        have htri2 : |(nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r - x ^ r / (r.factorial : ℝ)| < δ_term / 2 := by
          have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
          have hhi_side : (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r ≤ x ^ r / (r.factorial : ℝ) := by
            have h1 : (nonOver.card : ℝ) ≤ (k X : ℝ) ^ r / (r.factorial : ℝ) :=
              le_trans (by exact_mod_cast hcard_hi) hch_hi
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((1 / 2 : ℝ) ^ m) ^ r)
            have hrw : (k X : ℝ) ^ r / (r.factorial : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r = x ^ r / (r.factorial : ℝ) := by
              dsimp only [x]; rw [mul_pow, div_mul_eq_mul_div]
            rwa [hrw] at h2
          set u : ℝ := ((r * t_pat m + r : ℕ) : ℝ) / (k X : ℝ)
          have hu_nn : 0 ≤ u := by positivity
          have hu_le1 : u ≤ 1 := by
            dsimp only [u]; rw [div_le_one hk_pos]; exact_mod_cast hrt_le
          have hlo_side : (x ^ r / (r.factorial : ℝ)) * (1 - (r : ℝ) * u) ≤
              (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r := by
            have hbern : 1 - (r : ℝ) * u ≤ (1 - u) ^ r := by
              have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -u by linarith only [hu_le1]) r
              simpa [sub_eq_add_neg, mul_neg] using hb
            have hsub_fac : ((k X : ℝ) - ((r * t_pat m + r : ℕ) : ℝ)) = (k X : ℝ) * (1 - u) := by
              dsimp only [u]; field_simp [ne_of_gt hk_pos]
            have h1 : ((k X : ℝ) - ((r * t_pat m + r : ℕ) : ℝ)) ^ r / (r.factorial : ℝ) ≤ (nonOver.card : ℝ) :=
              le_trans hch_lo (by exact_mod_cast hcard_lo)
            have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((1 / 2 : ℝ) ^ m) ^ r)
            have hrw : ((k X : ℝ) - ((r * t_pat m + r : ℕ) : ℝ)) ^ r / (r.factorial : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r =
                (x ^ r / (r.factorial : ℝ)) * (1 - u) ^ r := by
              rw [hsub_fac, mul_pow]; dsimp only [x]; rw [mul_pow]; ring
            rw [hrw] at h2
            exact le_trans (mul_le_mul_of_nonneg_left hbern (by positivity)) h2
          have hdiff_le : x ^ r / (r.factorial : ℝ) - (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r ≤
              M_pow_max * (((2 * R * m_hi X + 2 * R : ℕ) : ℝ) / (k X : ℝ)) := by
            have h1 : x ^ r / (r.factorial : ℝ) - (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r ≤
                (x ^ r / (r.factorial : ℝ)) * ((r : ℝ) * u) := by linarith only [hlo_side]
            have hx_r : x ^ r / (r.factorial : ℝ) ≤ M_big ^ (2 * R) := by
              have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
              calc x ^ r / (r.factorial : ℝ) ≤ x ^ r := div_le_self (by positivity) hfac1
                _ ≤ M_big ^ r := pow_le_pow_left₀ hx_nn hx_le_M r
                _ ≤ M_big ^ (2 * R) := pow_le_pow_right₀ (by linarith only [hM_ge2]) hr
            have hru_le : (r : ℝ) * u ≤ ((2 * R : ℕ) : ℝ) * (((2 * R * m_hi X + 2 * R : ℕ) : ℝ) / (k X : ℝ)) := by
              have hr_le : (r : ℝ) ≤ ((2 * R : ℕ) : ℝ) := by exact_mod_cast hr
              have hu_le : u ≤ ((2 * R * m_hi X + 2 * R : ℕ) : ℝ) / (k X : ℝ) := by
                dsimp only [u]
                refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_pos)
                exact_mod_cast (show r * t_pat m + r ≤ 2 * R * m_hi X + 2 * R by
                  have := Nat.mul_le_mul hr htm_le; omega)
              exact mul_le_mul hr_le hu_le hu_nn (by positivity)
            calc x ^ r / (r.factorial : ℝ) - (nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r
                ≤ (x ^ r / (r.factorial : ℝ)) * ((r : ℝ) * u) := h1
              _ ≤ M_big ^ (2 * R) * (((2 * R : ℕ) : ℝ) * (((2 * R * m_hi X + 2 * R : ℕ) : ℝ) / (k X : ℝ))) :=
                  mul_le_mul hx_r hru_le (by positivity) (by positivity)
              _ = M_pow_max * (((2 * R * m_hi X + 2 * R : ℕ) : ℝ) / (k X : ℝ)) := by
                  dsimp only [M_pow_max]; ring
          rw [abs_sub_comm, abs_of_nonneg (by linarith only [hhi_side])]
          exact lt_of_le_of_lt hdiff_le herr2
        have htri := abs_sub_le (Sr r) ((nonOver.card : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r) (x ^ r / (r.factorial : ℝ))
        linarith only [htri, htri1, htri2]
    -- Sum `hSr_approx` over `2*R` and `2*R+1`, and combine with `exp_neg_taylor_sandwich`!
    have hsum_err : ∀ M ≤ 2 * R + 1,
        |(∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * Sr r) -
          (∑ r ∈ Finset.range M, (-x) ^ r / (r.factorial : ℝ))| ≤ (M : ℝ) * δ_term := by
      intro M hMle
      have heq : (∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * Sr r) -
          (∑ r ∈ Finset.range M, (-x) ^ r / (r.factorial : ℝ)) =
          ∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * (Sr r - x ^ r / (r.factorial : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [show (-x) ^ r = (-1 : ℝ) ^ r * x ^ r by rw [← mul_pow]; ring]
        ring
      rw [heq]
      calc |∑ r ∈ Finset.range M, (-1 : ℝ) ^ r * (Sr r - x ^ r / (r.factorial : ℝ))|
          ≤ ∑ r ∈ Finset.range M, |(-1 : ℝ) ^ r * (Sr r - x ^ r / (r.factorial : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range M, δ_term := by
            refine Finset.sum_le_sum fun r hr => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact le_of_lt (hSr_approx r (by have := Finset.mem_range.mp hr; omega))
        _ = (M : ℝ) * δ_term := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hM1 : ((2 * R : ℕ) : ℝ) * δ_term < ε / 8 := by
      dsimp only [δ_term]
      have hpos : (0 : ℝ) < ((2 * R + 1 : ℕ) : ℝ) := by positivity
      have hlt : ((2 * R : ℕ) : ℝ) < ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 * R < 2 * R + 1 by omega)
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 8 * ((2 * R + 1 : ℕ) : ℝ))]
      nlinarith only [hε, hlt]
    have hM2 : ((2 * R + 1 : ℕ) : ℝ) * δ_term = ε / 8 := by
      dsimp only [δ_term]
      have hne : ((2 * R + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hse1 := hsum_err (2 * R) (by omega)
    have hse2 := hsum_err (2 * R + 1) le_rfl
    obtain ⟨htay_lo, htay_hi⟩ := exp_neg_taylor_sandwich hx_nn R
    have hgap : (∑ r ∈ Finset.range (2 * R + 1), (-x) ^ r / (r.factorial : ℝ)) -
        (∑ r ∈ Finset.range (2 * R), (-x) ^ r / (r.factorial : ℝ)) < ε / 8 := by
      rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hev : (-x) ^ (2 * R) = x ^ (2 * R) := by
        rw [show (-x) ^ (2 * R) = ((-x) ^ 2) ^ R by rw [← pow_mul], neg_sq, ← pow_mul]
      rw [hev]
      have hle : x ^ (2 * R) / ((2 * R).factorial : ℝ) ≤ M_big ^ (2 * R) / ((2 * R).factorial : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hx_nn hx_le_M _) (by positivity)
      exact lt_of_le_of_lt hle hR_tail
    rw [abs_lt]
    have h1 := (abs_le.mp hse1).1
    have h2 := (abs_le.mp hse2).2
    constructor <;> linarith only [hbonf.1, hbonf.2, h1, h2, hM1, hM2, htay_lo, htay_hi, hgap]
  -- Step 5: dispatch ALL `m ≥ 1` into the 3 regimes!
  intro m hm1
  set x : ℝ := (k X : ℝ) * (1 / 2 : ℝ) ^ m
  by_cases hm_hi_case : m ≤ m_hi X
  · by_cases hx_case : x ≤ M_big
    · exact lt_trans (hmiddle m hm1 hm_hi_case hx_case) (by linarith only [hε])
    · -- Small-`m` regime (`x > M_big`): pick smallest `m_cut ∈ [m, m_hi X]` with `(k X) * (1/2)^m_cut ≤ M_big`!
      set S_set := (Finset.Icc m (m_hi X)).filter (fun j => (k X : ℝ) * (1 / 2 : ℝ) ^ j ≤ M_big)
      have hS_ne : S_set.Nonempty := ⟨m_hi X, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm_hi_case, le_rfl⟩, by linarith only [hx_hi_lt1, hM_ge2]⟩⟩
      set m_cut : ℕ := S_set.min' hS_ne
      have hm_cut_mem := Finset.mem_filter.mp (Finset.min'_mem S_set hS_ne)
      have hm_le_cut : m ≤ m_cut := (Finset.mem_Icc.mp hm_cut_mem.1).1
      have hcut_le_hi : m_cut ≤ m_hi X := (Finset.mem_Icc.mp hm_cut_mem.1).2
      have hcut_le_M : (k X : ℝ) * (1 / 2 : ℝ) ^ m_cut ≤ M_big := hm_cut_mem.2
      have hm_lt_cut : m < m_cut := by
        by_contra hle
        have heq : m_cut = m := by omega
        rw [heq] at hcut_le_M
        exact hx_case hcut_le_M
      have hprev_gt : M_big < (k X : ℝ) * (1 / 2 : ℝ) ^ (m_cut - 1) := by
        by_contra hle
        have hmem_prev : m_cut - 1 ∈ S_set := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, le_of_not_gt hle⟩
        have hmin := Finset.min'_le S_set (m_cut - 1) hmem_prev
        omega
      have hcut_ge_half : M_big / 2 < (k X : ℝ) * (1 / 2 : ℝ) ^ m_cut := by
        have hpow : (1 / 2 : ℝ) ^ m_cut = (1 / 2 : ℝ) ^ (m_cut - 1) * (1 / 2 : ℝ) := by
          conv_lhs => rw [show m_cut = (m_cut - 1) + 1 by omega, pow_succ]
        rw [hpow, ← mul_assoc]; linarith only [hprev_gt]
      have hmid_cut := hmiddle m_cut (by omega) hcut_le_hi hcut_le_M
      have hprob_mono : probOddIcc (X / 2 ^ v) (fun N =>
            ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N))) ≤
          probOddIcc (X / 2 ^ v) (fun N =>
            ∀ j < k X, ¬ hasSyrPat (t_pat m_cut) (a₀ m_cut) (syracuseVals (t_pat m_cut + 1) (syracuseIter j N))) :=
        probOddIcc_mono _ fun N _ hN j hj hpat => hN j hj (hmono m m_cut hm1 hm_le_cut N j hpat)
      have hprob_nn : 0 ≤ probOddIcc (X / 2 ^ v) (fun N =>
          ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N))) :=
        probOddIcc_nonneg _ _
      have hexp_cut_lt : Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m_cut)) < ε / 4 :=
        lt_trans (Real.exp_lt_exp.mpr (by linarith only [hcut_ge_half])) hexp_M_half
      have hexp_x_lt : Real.exp (-x) < ε / 4 := by
        have hx_gt : M_big < x := lt_of_not_ge hx_case
        exact lt_trans (Real.exp_lt_exp.mpr (by linarith only [hx_gt, hM_pos])) hexp_M_half
      have hexp_x_pos : 0 < Real.exp (-x) := Real.exp_pos _
      rw [abs_lt]
      have hmid_hi := (abs_lt.mp hmid_cut).2
      constructor <;> linarith only [hprob_nn, hprob_mono, hmid_hi, hexp_cut_lt, hexp_x_lt, hexp_x_pos, hε]
  · -- Huge-`m` regime (`m > m_hi X`): compare with `m_hi X`!
    have hhi_lt_m : m_hi X ≤ m := by omega
    have hmid_hi := hmiddle (m_hi X) hm_hi_ge1 le_rfl (by linarith only [hx_hi_lt1, hM_ge2])
    have hprob_mono : probOddIcc (X / 2 ^ v) (fun N =>
          ∀ j < k X, ¬ hasSyrPat (t_pat (m_hi X)) (a₀ (m_hi X))
            (syracuseVals (t_pat (m_hi X) + 1) (syracuseIter j N))) ≤
        probOddIcc (X / 2 ^ v) (fun N =>
          ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N))) :=
      probOddIcc_mono _ fun N _ hN j hj hpat => hN j hj (hmono (m_hi X) m hm_hi_ge1 hhi_lt_m N j hpat)
    have hprob_le1 : probOddIcc (X / 2 ^ v) (fun N =>
        ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N))) ≤ 1 :=
      probOddIcc_le_one _ _
    have hx_le_xhi : x ≤ (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hhi_lt_m) (by positivity)
    have hexp_mono : Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X))) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith only [hx_le_xhi])
    have hexp_le1 : Real.exp (-x) ≤ 1 := by
      have : -x ≤ 0 := by linarith only [show (0 : ℝ) ≤ x by positivity]
      simpa using Real.exp_le_exp.mpr this
    rw [abs_lt]
    have hmid_lo := (abs_lt.mp hmid_hi).1
    constructor <;> linarith only [hprob_mono, hprob_le1, hmid_lo, hexp_mono, hexp_le1, hexp_hi_small, hε]

/-- Lifting `syr_pattern_zero_gumbel_odd_Icc_div` uniformly over ALL `m ≥ 1` onto `[1, X]`. -/
private lemma syr_pattern_zero_gumbel_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {t_pat a₀ : ℕ → ℕ}
    (ha₀_ge2 : ∀ m, 1 ≤ m → 2 ≤ a₀ m)
    (hprob_exp : ∀ m, 1 ≤ m → a₀ m - 1 + t_pat m = m)
    (ht_le : ∀ m, 1 ≤ m → t_pat m ≤ m)
    (hmono : ∀ m₁ m₂, 1 ≤ m₁ → m₁ ≤ m₂ → ∀ N j,
      hasSyrPat (t_pat m₂) (a₀ m₂) (syracuseVals (t_pat m₂ + 1) (syracuseIter j N)) →
      hasSyrPat (t_pat m₁) (a₀ m₁) (syracuseVals (t_pat m₁ + 1) (syracuseIter j N))) :
    ∀ ε > 0, ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      |probIcc X (fun n =>
          ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j (stripTwos n)))) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m))| < ε := by
  intro ε hε
  have hpow0 : Filter.Tendsto (fun V : ℕ => 1 / (2 : ℝ) ^ V) Filter.atTop (nhds 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  have hV_bd : 1 / (2 : ℝ) ^ V < ε / 2 := hV V le_rfl
  have hfin : ∀ᶠ X : ℕ in Filter.atTop, ∀ v ∈ Finset.range V, ∀ m : ℕ, 1 ≤ m →
      |probOddIcc (X / 2 ^ v) (fun N =>
          ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N))) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m))| ≤ ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro v _
    filter_upwards [syr_pattern_zero_gumbel_odd_Icc_div hc0 hc_hi hk_top hk_hor
      ha₀_ge2 hprob_exp ht_le hmono v (ε / 2) (by positivity)] with X hX m hm1
    exact le_of_lt (hX m hm1)
  filter_upwards [Filter.eventually_ge_atTop 1, hfin] with X hX1 hfv m hm1
  have hp0 : 0 ≤ Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m)) := le_of_lt (Real.exp_pos _)
  have hp1 : Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have : 0 ≤ (k X : ℝ) * (1 / 2 : ℝ) ^ m := by positivity
      linarith only [this])
  have hbd := probIcc_stripTwos_sub_le hX1
    (fun N => ∀ j < k X, ¬ hasSyrPat (t_pat m) (a₀ m) (syracuseVals (t_pat m + 1) (syracuseIter j N)))
    hp0 hp1 (by positivity : (0 : ℝ) ≤ ε / 2)
    (fun v hv => hfv v (Finset.mem_range.mpr hv) m hm1)
  linarith only [hbd, hV_bd]

/-- Elementary helpers for `probIcc` and `HasNatDensityOne`. -/
private lemma probIcc_nonneg_ev (X : ℕ) (P : ℕ → Prop) : 0 ≤ probIcc X P := by
  unfold probIcc; positivity

private lemma probIcc_le_one_ev {X : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop) : probIcc X P ≤ 1 := by
  unfold probIcc
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_one hXpos]
  have hle : ((Finset.Icc 1 X).filter P).card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
  exact_mod_cast hle

private lemma probIcc_mono_ev (X : ℕ) {P Q : ℕ → Prop} (h : ∀ n ∈ Finset.Icc 1 X, P n → Q n) :
    probIcc X P ≤ probIcc X Q := by
  unfold probIcc
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card (fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hI, hP⟩
    exact Finset.mem_filter.mpr ⟨hI, h n hI hP⟩)

private lemma probIcc_congr_ev (X : ℕ) {P Q : ℕ → Prop} (h : ∀ n ∈ Finset.Icc 1 X, P n ↔ Q n) :
    probIcc X P = probIcc X Q :=
  le_antisymm (probIcc_mono_ev X fun n hn hp => (h n hn).mp hp)
    (probIcc_mono_ev X fun n hn hq => (h n hn).mpr hq)

private lemma probIcc_inter_ge_ev {X : ℕ} (hX : 1 ≤ X) (P Q : ℕ → Prop) :
    probIcc X P + probIcc X Q - 1 ≤ probIcc X (fun n => P n ∧ Q n) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (((Finset.Icc 1 X).filter P).card : ℝ) + (((Finset.Icc 1 X).filter Q).card : ℝ) - (X : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun n => P n ∧ Q n)).card : ℝ) := by
    have hunion := Finset.card_union_add_card_inter ((Finset.Icc 1 X).filter P) ((Finset.Icc 1 X).filter Q)
    have hsub : ((Finset.Icc 1 X).filter P) ∪ ((Finset.Icc 1 X).filter Q) ⊆ Finset.Icc 1 X :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hu_le : (((Finset.Icc 1 X).filter P) ∪ ((Finset.Icc 1 X).filter Q)).card ≤ X := by
      have := Finset.card_le_card hsub; rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    have hinter_eq : ((Finset.Icc 1 X).filter P) ∩ ((Finset.Icc 1 X).filter Q) =
        (Finset.Icc 1 X).filter (fun n => P n ∧ Q n) := by
      ext n; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
    rw [hinter_eq] at hunion
    have hnat : ((Finset.Icc 1 X).filter P).card + ((Finset.Icc 1 X).filter Q).card ≤
        X + ((Finset.Icc 1 X).filter (fun n => P n ∧ Q n)).card := by omega
    have hreal : (((Finset.Icc 1 X).filter P).card : ℝ) + (((Finset.Icc 1 X).filter Q).card : ℝ) ≤
        (X : ℝ) + (((Finset.Icc 1 X).filter (fun n => P n ∧ Q n)).card : ℝ) := by exact_mod_cast hnat
    linarith only [hreal]
  have hrP : probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by unfold probIcc; rfl
  have hrQ : probIcc X Q = (((Finset.Icc 1 X).filter Q).card : ℝ) / (X : ℝ) := by unfold probIcc; rfl
  have hrPQ : probIcc X (fun n => P n ∧ Q n) =
      (((Finset.Icc 1 X).filter (fun n => P n ∧ Q n)).card : ℝ) / (X : ℝ) := by
    unfold probIcc; congr 1
    exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
  rw [hrP, hrQ, hrPQ, show (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) +
      (((Finset.Icc 1 X).filter Q).card : ℝ) / (X : ℝ) - 1 =
      ((((Finset.Icc 1 X).filter P).card : ℝ) + (((Finset.Icc 1 X).filter Q).card : ℝ) - (X : ℝ)) / (X : ℝ) by
    field_simp [ne_of_gt hXpos]]
  exact div_le_div_of_nonneg_right h1 (le_of_lt hXpos)

private lemma probIcc_compl_ev {X : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop) :
    probIcc X (fun n => ¬ P n) = 1 - probIcc X P := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hadd := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X) P
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hadd
  have hreal : (((Finset.Icc 1 X).filter P).card : ℝ) + (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) =
      (X : ℝ) := by exact_mod_cast hadd
  have hr1 : probIcc X (fun n => ¬ P n) = (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) / (X : ℝ) := by
    unfold probIcc; congr 1
    exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
  have hr2 : probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by unfold probIcc; rfl
  rw [hr1, hr2]
  field_simp [ne_of_gt hXpos]; linarith only [hreal]

private lemma probIcc_gt_div_ge_ev {X M : ℕ} (hX : 1 ≤ X) (hM : 1 ≤ M) :
    1 - 1 / (M : ℝ) ≤ probIcc X (fun n => X / M < n) := by
  have hcompl : probIcc X (fun n => ¬ (X / M < n)) ≤ 1 / (M : ℝ) := by
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : (Finset.Icc 1 X).filter (fun n => ¬ (X / M < n)) ⊆ Finset.Icc 1 (X / M) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hle⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, by omega⟩
    have hcard : ((Finset.Icc 1 X).filter (fun n => ¬ (X / M < n))).card ≤ X / M := by
      have := Finset.card_le_card hsub; rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    have hreal : (((Finset.Icc 1 X).filter (fun n => ¬ (X / M < n))).card : ℝ) * (M : ℝ) ≤ (X : ℝ) := by
      have hnat : ((Finset.Icc 1 X).filter (fun n => ¬ (X / M < n))).card * M ≤ X :=
        le_trans (Nat.mul_le_mul_right M hcard) (Nat.div_mul_le_self X M)
      exact_mod_cast hnat
    have hr : probIcc X (fun n => ¬ (X / M < n)) =
        (((Finset.Icc 1 X).filter (fun n => ¬ (X / M < n))).card : ℝ) / (X : ℝ) := by
      unfold probIcc; congr 1
      exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
    rw [hr, div_le_div_iff₀ hXpos hMpos]; linarith only [hreal]
  rw [probIcc_compl_ev hX] at hcompl
  linarith only [hcompl]

private lemma hasNatDensityOne_of_probIcc_tendsto_one_ev {P : ℕ → Prop}
    (hlim : Filter.Tendsto (fun X : ℕ => probIcc X P) Filter.atTop (nhds 1)) :
    HasNatDensityOne P := by
  rw [hasNatDensityOne_iff_tendsto_one]
  exact hlim.congr fun X => by unfold probIcc; rfl

end MultiBlockPatternEngine

/-!
### Public §1 Theorems: Syracuse Extreme `2`-Adic Valuation Discrete Gumbel, LLN, and Poisson Exceedances (`4.82×` Past Terras)
-/

section SyracuseExtremeValues

/-- Helper: `hasSyrPat 0 (m + 1) (syracuseVals 1 N) ↔ m < syracuseVal N`. -/
private lemma hasSyrPat_zero_iff_gt_ev (m N : ℕ) :
    hasSyrPat 0 (m + 1) (syracuseVals 1 N) ↔ m < syracuseVal N := by
  simp only [hasSyrPat, syracuseVals, List.length_cons, List.length_nil, List.headD_cons,
    List.tail_cons, List.replicate_zero, true_and, and_true]
  omega

/-- Helper: `syrMaxVal k n` is monotone in `k`. -/
private lemma syrMaxVal_mono_ev {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) :
    syrMaxVal k₁ n ≤ syrMaxVal k₂ n := by
  unfold syrMaxVal
  exact Finset.sup_mono (Finset.range_mono hk)

/-- Helper: `1 ≤ (3/2) * log (log X) + 12` for all `X ≥ 10`. -/
private lemma one_le_three_halves_log_log_add_twelve_ev :
    ∀ᶠ X : ℕ in Filter.atTop,
      ((0 + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log (Real.log (X : ℝ)) + 12 := by
  have ht : Filter.Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually_ge_atTop (0 : ℝ)] with X hX
  norm_num; linarith only [hX]

/-- **Syracuse Poisson Exceedance Law on Odd Integers (`4.82×` Past Terras)**:
for any `0 < c < 1 / log(4/3)` and `k_X → ∞` with `k_X ≤ ⌊c log X⌋₊` and threshold `m_X ≥ 1`
such that `k_X * 2^{-m_X} → λ ≥ 0`, the exceedance count `#{j < k_X : v_2(3 S^j N + 1) > m_X}`
converges to `Poisson(λ)` on `oddIcc X`. -/
theorem syracuse_exceedance_poisson_odd_Icc
    {c lam : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ)) (_hlam : 0 ≤ lam)
    {k m : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (hm_pos : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ m X)
    (hmean : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m X)) Filter.atTop (nhds lam))
    (t : ℕ) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun N => syrExceedCount (k X) (m X) N = t))
      Filter.atTop (nhds (poisPMF lam t)) := by
  have hres := syr_pattern_count_poisson_odd_Icc_div hc0 hc_hi hk_top
    (by simpa only [add_zero] using hk_hor)
    (hm_pos.mono fun X h => by omega : ∀ᶠ X in Filter.atTop, 2 ≤ m X + 1)
    one_le_three_halves_log_log_add_twelve_ev
    (by simp only [Nat.cast_zero, zero_div]; exact tendsto_const_nhds)
    (by simpa only [Nat.add_sub_cancel, add_zero] using hmean) 0 t
  exact hres.congr fun X => by
    rw [pow_zero, Nat.div_one]
    exact probOddIcc_congr X fun N _ => by
      unfold syrExceedCount
      have hcard : ((Finset.range (k X)).filter (fun j =>
            hasSyrPat 0 (m X + 1) (syracuseVals (0 + 1) (syracuseIter j N)))).card =
          ((Finset.range (k X)).filter (fun j => m X < syracuseVal (syracuseIter j N))).card := by
        refine congrArg Finset.card ?_
        ext j; simp only [Finset.mem_filter, Nat.zero_add, hasSyrPat_zero_iff_gt_ev]
      rw [hcard]

/-- **Syracuse Poisson Exceedance Law on All Positive Integers `[1, X]` (`4.82×` Past Terras)**:
for any `0 < c < 1 / log(4/3)` and `k_X → ∞` with `k_X ≤ ⌊c log X⌋₊` and `k_X * 2^{-m_X} → λ ≥ 0`,
`probIcc X (fun n => syrExceedCount (k X) (m X) (stripTwos n) = t) → poisPMF lam t`. -/
theorem syracuse_exceedance_poisson_Icc
    {c lam : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ)) (hlam : 0 ≤ lam)
    {k m : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (hm_pos : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ m X)
    (hmean : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m X)) Filter.atTop (nhds lam))
    (t : ℕ) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => syrExceedCount (k X) (m X) (stripTwos n) = t))
      Filter.atTop (nhds (poisPMF lam t)) := by
  have hres := syr_pattern_count_poisson_Icc hc0 hc_hi hlam hk_top
    (by simpa only [add_zero] using hk_hor)
    (hm_pos.mono fun X h => by omega : ∀ᶠ X in Filter.atTop, 2 ≤ m X + 1)
    one_le_three_halves_log_log_add_twelve_ev
    (by simp only [Nat.cast_zero, zero_div]; exact tendsto_const_nhds)
    (by simpa only [Nat.add_sub_cancel, add_zero] using hmean) t
  exact hres.congr fun X => probIcc_congr_ev X fun n _ => by
    unfold syrExceedCount
    have hcard : ((Finset.range (k X)).filter (fun j =>
          hasSyrPat 0 (m X + 1) (syracuseVals (0 + 1) (syracuseIter j (stripTwos n))))).card =
        ((Finset.range (k X)).filter (fun j => m X < syracuseVal (syracuseIter j (stripTwos n)))).card := by
      refine congrArg Finset.card ?_
      ext j; simp only [Finset.mem_filter, Nat.zero_add, hasSyrPat_zero_iff_gt_ev]
    rw [hcard]

/-- **Syracuse Extreme-Value Discrete Gumbel Law on Odd Integers (`4.82×` Past Terras)**:
uniformly over ALL thresholds `m ≥ 1`,
`probOddIcc X (fun N => syrMaxVal (k X) N ≤ m) - exp(-k_X * 2^{-m}) → 0`. -/
theorem syracuse_maxVal_gumbel_odd_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ∀ ε > 0, ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      |probOddIcc X (fun N => syrMaxVal (k X) N ≤ m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m))| < ε := by
  intro ε hε
  filter_upwards [syr_pattern_zero_gumbel_odd_Icc_div hc0 hc_hi hk_top hk_hor
    (t_pat := fun _ => 0) (a₀ := fun m => m + 1)
    (fun m hm => by omega) (fun m _ => by omega) (fun m _ => by omega)
    (fun m₁ m₂ _ hm12 N j h => by
      simp only [Nat.zero_add, hasSyrPat_zero_iff_gt_ev] at h ⊢; omega)
    0 ε hε] with X hX m hm1
  have hspec := hX m hm1
  rw [pow_zero, Nat.div_one] at hspec
  have heq : probOddIcc X (fun N =>
        ∀ j < k X, ¬ hasSyrPat 0 (m + 1) (syracuseVals (0 + 1) (syracuseIter j N))) =
      probOddIcc X (fun N => syrMaxVal (k X) N ≤ m) :=
    probOddIcc_congr X fun N _ => by
      rw [syrMaxVal_le_iff]
      simp only [Nat.zero_add, hasSyrPat_zero_iff_gt_ev, not_lt]
  rwa [heq] at hspec

/-- **Syracuse Extreme-Value Discrete Gumbel Law on All Positive Integers `[1, X]` (`4.82×` Past Terras)**:
uniformly over ALL thresholds `m ≥ 1`,
`probIcc X (fun n => syrMaxVal (k X) (stripTwos n) ≤ m) - exp(-k_X * 2^{-m}) → 0`. -/
theorem syracuse_maxVal_gumbel_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ∀ ε > 0, ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      |probIcc X (fun n => syrMaxVal (k X) (stripTwos n) ≤ m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m))| < ε := by
  intro ε hε
  filter_upwards [syr_pattern_zero_gumbel_Icc hc0 hc_hi hk_top hk_hor
    (t_pat := fun _ => 0) (a₀ := fun m => m + 1)
    (fun m hm => by omega) (fun m _ => by omega) (fun m _ => by omega)
    (fun m₁ m₂ _ hm12 N j h => by
      simp only [Nat.zero_add, hasSyrPat_zero_iff_gt_ev] at h ⊢; omega)
    ε hε] with X hX m hm1
  have hspec := hX m hm1
  have heq : probIcc X (fun n =>
        ∀ j < k X, ¬ hasSyrPat 0 (m + 1) (syracuseVals (0 + 1) (syracuseIter j (stripTwos n)))) =
      probIcc X (fun n => syrMaxVal (k X) (stripTwos n) ≤ m) :=
    probIcc_congr_ev X fun n _ => by
      rw [syrMaxVal_le_iff]
      simp only [Nat.zero_add, hasSyrPat_zero_iff_gt_ev, not_lt]
  rwa [heq] at hspec

/-- **Dyadic Discrete Gumbel Law (`k_X = 2^{s_X}`)**:
for every fixed integer shift `r : ℤ`,
`probIcc X (fun n => (syrMaxVal (2^(s X)) (stripTwos n) : ℤ) ≤ (s X : ℤ) + r) → exp(-2^{-r})`. -/
theorem syracuse_maxVal_gumbel_dyadic_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {s : ℕ → ℕ}
    (hs_top : Filter.Tendsto s Filter.atTop Filter.atTop)
    (hs_hor : ∀ᶠ X : ℕ in Filter.atTop, 2 ^ (s X) ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (r : ℤ) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => (syrMaxVal (2 ^ (s X)) (stripTwos n) : ℤ) ≤ (s X : ℤ) + r))
      Filter.atTop (nhds (Real.exp (-((2 : ℝ) ^ (-r))))) := by
  have hk_top : Filter.Tendsto (fun X => 2 ^ (s X)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun X => Nat.le_of_lt (Nat.lt_two_pow_self)) hs_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hs_big : ∀ᶠ X : ℕ in Filter.atTop, (1 : ℤ) ≤ (s X : ℤ) + r := by
    filter_upwards [hs_top.eventually_ge_atTop (r.natAbs + 1)] with X hX
    omega
  have hgumb := syracuse_maxVal_gumbel_Icc hc0 hc_hi hk_top hs_hor ε hε
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hs_big.and hgumb)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hs1, hgu⟩ := hX₀ X hX
  set m : ℕ := ((s X : ℤ) + r).toNat
  have hm_eq : (m : ℤ) = (s X : ℤ) + r := Int.toNat_of_nonneg (by omega)
  have hm1 : 1 ≤ m := by omega
  have hspec := hgu m hm1
  have hprob_eq : probIcc X (fun n => (syrMaxVal (2 ^ (s X)) (stripTwos n) : ℤ) ≤ (s X : ℤ) + r) =
      probIcc X (fun n => syrMaxVal (2 ^ (s X)) (stripTwos n) ≤ m) :=
    probIcc_congr_ev X fun n _ => by rw [← hm_eq]; exact Int.ofNat_le
  have hexp_eq : ((2 ^ (s X) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-r) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← zpow_natCast (2 : ℝ) (s X),
      ← zpow_natCast (2 : ℝ) m, ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [Real.dist_eq, hprob_eq, ← hexp_eq]
  exact hspec

/-- **Syracuse Extreme-Value LLN on `[1, X]` (`4.82×` Past Terras)**:
for `0 < c < 1 / log(4/3)` and `k_X → ∞` with `k_X ≤ ⌊c log X⌋₊`,
`syrMaxVal (k X) (stripTwos n) / log_2 (k X) → 1` in probability on `[1, X]`. -/
theorem syracuse_maxVal_lln_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        |(syrMaxVal (k X) (stripTwos n) : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε))
      Filter.atTop (nhds 1) := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m_lo : ℕ → ℕ := fun X => ⌊(1 - ε') * (Real.log (k X : ℝ) / Real.log 2)⌋₊
  set m_hi : ℕ → ℕ := fun X => ⌊(1 + ε') * (Real.log (k X : ℝ) / Real.log 2)⌋₊
  have hk_topR : Filter.Tendsto (fun X : ℕ => (k X : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have hlogk_top : Filter.Tendsto (fun X : ℕ => Real.log (k X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hk_topR
  -- `k X * (1/2)^(m_lo X) → +∞` so `exp(-...) → 0`
  have hx_lo_top : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m_lo X))
      Filter.atTop Filter.atTop := by
    have hpow_top : Filter.Tendsto (fun X : ℕ => (k X : ℝ) ^ ε') Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε'_pos).comp hk_topR
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hpow_top
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have hlogk_nn : 0 ≤ Real.log (k X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k X by omega))
    have h1m_nn : 0 ≤ 1 - ε' := by linarith only [hε'_half]
    have hmlo_le : (m_lo X : ℝ) ≤ (1 - ε') * (Real.log (k X : ℝ) / Real.log 2) :=
      Nat.floor_le (by positivity)
    have hpow_ge : (k X : ℝ) ^ (-(1 - ε')) ≤ (1 / 2 : ℝ) ^ (m_lo X) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hk_pos]
      apply Real.exp_le_exp.mpr
      have hmul : (m_lo X : ℝ) * Real.log 2 ≤ (1 - ε') * Real.log (k X : ℝ) := by
        have := mul_le_mul_of_nonneg_right hmlo_le (le_of_lt hlog2_pos)
        rwa [mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at this
      linarith only [hmul]
    calc (k X : ℝ) ^ ε'
        = (k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-(1 - ε')) := by
          rw [← Real.rpow_add hk_pos]; congr 1; ring
      _ = (k X : ℝ) * (k X : ℝ) ^ (-(1 - ε')) := by rw [Real.rpow_one]
      _ ≤ (k X : ℝ) * (1 / 2 : ℝ) ^ (m_lo X) := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hk_pos)
  -- `k X * (1/2)^(m_hi X) → 0` so `exp(-...) → 1`
  have hx_hi_zero : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X))
      Filter.atTop (nhds 0) := by
    have hpow_zero : Filter.Tendsto (fun X : ℕ => 2 * (k X : ℝ) ^ (-ε')) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun X : ℕ => (k X : ℝ) ^ (-ε')) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hε'_pos).comp hk_topR
      simpa only [mul_zero] using h1.const_mul 2
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => by positivity) ?_ hpow_zero
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have hmhi_ge : (1 + ε') * (Real.log (k X : ℝ) / Real.log 2) - 1 ≤ (m_hi X : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((1 + ε') * (Real.log (k X : ℝ) / Real.log 2))
      linarith only [hlt]
    have hpow_le : (1 / 2 : ℝ) ^ (m_hi X) ≤ 2 * (k X : ℝ) ^ (-(1 + ε')) := by
      have hlhs : (1 / 2 : ℝ) ^ (m_hi X) = Real.exp (-(m_hi X : ℝ) * Real.log 2) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      have hrhs : 2 * (k X : ℝ) ^ (-(1 + ε')) = Real.exp (Real.log 2 - (1 + ε') * Real.log (k X : ℝ)) := by
        calc 2 * (k X : ℝ) ^ (-(1 + ε'))
            = Real.exp (Real.log 2) * Real.exp (Real.log (k X : ℝ) * -(1 + ε')) := by
              rw [Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hk_pos]
          _ = Real.exp (Real.log 2 - (1 + ε') * Real.log (k X : ℝ)) := by
              rw [← Real.exp_add]; congr 1; ring
      rw [hlhs, hrhs]
      apply Real.exp_le_exp.mpr
      have hmul : (1 + ε') * Real.log (k X : ℝ) - Real.log 2 ≤ (m_hi X : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hmhi_ge (le_of_lt hlog2_pos)
        have hrew : ((1 + ε') * (Real.log (k X : ℝ) / Real.log 2) - 1) * Real.log 2 =
            (1 + ε') * Real.log (k X : ℝ) - Real.log 2 := by
          field_simp [ne_of_gt hlog2_pos]
        linarith only [this, hrew]
      linarith only [hmul]
    calc (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X)
        ≤ (k X : ℝ) * (2 * (k X : ℝ) ^ (-(1 + ε'))) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hk_pos)
      _ = 2 * ((k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-(1 + ε'))) := by rw [Real.rpow_one]; ring
      _ = 2 * (k X : ℝ) ^ (-ε') := by rw [← Real.rpow_add hk_pos]; congr 2; ring
  have hexp_lo0 : Filter.Tendsto (fun X : ℕ => Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_lo X))))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hx_lo_top)
  have hexp_hi1 : Filter.Tendsto (fun X : ℕ => Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X))))
      Filter.atTop (nhds 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp (by simpa only [neg_zero] using hx_hi_zero.neg)
    rwa [Real.exp_zero] at h1
  -- Show `probIcc X (|...| ≤ ε) → 1` via `Metric.tendsto_atTop`!
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hmlo_ge1 : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ m_lo X := by
    filter_upwards [hlogk_top.eventually_ge_atTop (2 * Real.log 2 / (1 - ε'))] with X hX
    dsimp only [m_lo]
    have h1m : 0 < 1 - ε' := by linarith only [hε'_half]
    have hge : ((1 : ℕ) : ℝ) ≤ (1 - ε') * (Real.log (k X : ℝ) / Real.log 2) := by
      have h1 := mul_le_mul_of_nonneg_left hX (le_of_lt h1m)
      have h2 : (1 - ε') * (2 * Real.log 2 / (1 - ε')) = 2 * Real.log 2 := by field_simp [ne_of_gt h1m]
      rw [h2] at h1
      rw [Nat.cast_one, mul_div_assoc', le_div_iff₀ hlog2_pos]; linarith only [h1, hlog2_pos]
    exact Nat.le_floor hge
  have hgumb := syracuse_maxVal_gumbel_Icc hc0 hc_hi hk_top hk_hor (δ / 4) (by positivity)
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      1 ≤ X ∧ 2 ≤ k X ∧ 1 ≤ m_lo X ∧
      (∀ m : ℕ, 1 ≤ m → |probIcc X (fun n => syrMaxVal (k X) (stripTwos n) ≤ m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m))| < δ / 4) ∧
      Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_lo X))) < δ / 4 ∧
      1 - δ / 4 < Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X))) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hk_top.eventually_ge_atTop 2, hmlo_ge1, hgumb,
      hexp_lo0.eventually (gt_mem_nhds (show 0 < δ / 4 by positivity)),
      hexp_hi1.eventually (lt_mem_nhds (show 1 - δ / 4 < 1 by linarith only [hδ]))] with
      X hX1 hk2 hmlo hgu hlo hhi
    exact ⟨hX1, hk2, hmlo, hgu, hlo, hhi⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hk2, hmlo1, hgu, hlo_lt, hhi_gt⟩ := hX₀ X hX
  have hm_le : m_lo X ≤ m_hi X := Nat.floor_mono (by
    have hlogk_nn : 0 ≤ Real.log (k X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k X by omega))
    have hdiv_nn : 0 ≤ Real.log (k X : ℝ) / Real.log 2 := div_nonneg hlogk_nn (le_of_lt hlog2_pos)
    nlinarith only [hε'_pos, hdiv_nn])
  have hgu_lo := hgu (m_lo X) hmlo1
  have hgu_hi := hgu (m_hi X) (le_trans hmlo1 hm_le)
  have hprob_hi : 1 - δ / 2 < probIcc X (fun n => syrMaxVal (k X) (stripTwos n) ≤ m_hi X) := by
    have h1 := (abs_lt.mp hgu_hi).1; linarith only [h1, hhi_gt]
  have hprob_lo : probIcc X (fun n => syrMaxVal (k X) (stripTwos n) ≤ m_lo X) < δ / 2 := by
    have h1 := (abs_lt.mp hgu_lo).2; linarith only [h1, hlo_lt]
  have hprob_gt : 1 - δ / 2 < probIcc X (fun n => m_lo X < syrMaxVal (k X) (stripTwos n)) := by
    have hc := probIcc_compl_ev hX1 (fun n => syrMaxVal (k X) (stripTwos n) ≤ m_lo X)
    have hcongr : probIcc X (fun n => m_lo X < syrMaxVal (k X) (stripTwos n)) =
        probIcc X (fun n => ¬ (syrMaxVal (k X) (stripTwos n) ≤ m_lo X)) :=
      probIcc_congr_ev X fun n _ => by omega
    rw [hcongr, hc]; linarith only [hprob_lo]
  have hinter := probIcc_inter_ge_ev hX1
    (fun n => m_lo X < syrMaxVal (k X) (stripTwos n))
    (fun n => syrMaxVal (k X) (stripTwos n) ≤ m_hi X)
  have hmono_ev : probIcc X (fun n => m_lo X < syrMaxVal (k X) (stripTwos n) ∧
        syrMaxVal (k X) (stripTwos n) ≤ m_hi X) ≤
      probIcc X (fun n =>
        |(syrMaxVal (k X) (stripTwos n) : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε) := by
    refine probIcc_mono_ev X fun n _ ⟨hgt, hle⟩ => ?_
    set L2 : ℝ := Real.log (k X : ℝ) / Real.log 2
    have hL2_pos : 0 < L2 := div_pos (Real.log_pos (by exact_mod_cast (show 1 < k X by omega))) hlog2_pos
    have hM_lo : (1 - ε') * L2 ≤ (syrMaxVal (k X) (stripTwos n) : ℝ) := by
      have h1 : (m_lo X : ℝ) + 1 ≤ (syrMaxVal (k X) (stripTwos n) : ℝ) := by exact_mod_cast hgt
      have h2 := Nat.lt_floor_add_one ((1 - ε') * L2)
      dsimp only [m_lo] at h1; linarith only [h1, h2]
    have hM_hi : (syrMaxVal (k X) (stripTwos n) : ℝ) ≤ (1 + ε') * L2 := by
      have h1 : (syrMaxVal (k X) (stripTwos n) : ℝ) ≤ (m_hi X : ℝ) := by exact_mod_cast hle
      have h2 : (m_hi X : ℝ) ≤ (1 + ε') * L2 := Nat.floor_le (by positivity)
      linarith only [h1, h2]
    rw [abs_le]
    have hdiv_lo : 1 - ε' ≤ (syrMaxVal (k X) (stripTwos n) : ℝ) / L2 := by
      rw [le_div_iff₀ hL2_pos]; exact hM_lo
    have hdiv_hi : (syrMaxVal (k X) (stripTwos n) : ℝ) / L2 ≤ 1 + ε' := by
      rw [div_le_iff₀ hL2_pos]; exact hM_hi
    constructor <;> linarith only [hdiv_lo, hdiv_hi, hε'_le]
  have hle1 : probIcc X (fun n =>
      |(syrMaxVal (k X) (stripTwos n) : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε) ≤ 1 :=
    probIcc_le_one_ev hX1 _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hprob_hi, hprob_gt, hinter, hmono_ev, hle1, hδ]

/-- Reusable lift: for ANY monotone observable `F k n` (`k₁ ≤ k₂ → F k₁ n ≤ F k₂ n`) satisfying the
`log_2 k`-LLN on `[1, X]` for all `k_X → ∞` with `k_X ≤ ⌊c log X⌋₊`, the pointwise observable at
`k(n) = ⌊c log n⌋₊` satisfies the `log_2 k`-LLN with natural density `1`. -/
private lemma lln_natDensityOne_of_monotone_Icc
    {c : ℝ} (hc0 : 0 < c)
    (F : ℕ → ℕ → ℕ)
    (hF_mono : ∀ k₁ k₂ n, k₁ ≤ k₂ → F k₁ n ≤ F k₂ n)
    (hlln : ∀ {k : ℕ → ℕ},
      Filter.Tendsto k Filter.atTop Filter.atTop →
      (∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) →
      ∀ {ε : ℝ}, 0 < ε →
      Filter.Tendsto
        (fun X : ℕ => probIcc X (fun n =>
          |(F (k X) n : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε))
        Filter.atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      |(F ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
        (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε) := by
  refine hasNatDensityOne_of_probIcc_tendsto_one_ev ?_
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε one_pos
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Pick constant `M ≥ 2` with `1 / M < δ / 3`!
  set M : ℕ := max 2 (⌈3 / δ⌉₊ + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_inv : 1 / (M : ℝ) < δ / 3 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hMgt : 3 / δ < (M : ℝ) := by
      have h1 := Nat.le_ceil (3 / δ)
      have h2 : (⌈3 / δ⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast (le_max_right 2 (⌈3 / δ⌉₊ + 1))
      linarith only [h1, h2]
    rw [div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 3)]
    have h3 := (div_lt_iff₀ hδ).mp hMgt
    linarith only [h3]
  set k_lo : ℕ → ℕ := fun X => ⌊c * (Real.log (X : ℝ) - Real.log (M : ℝ))⌋₊
  set k_hi : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
  have hk_lo_top : Filter.Tendsto k_lo Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun X : ℕ => c * (Real.log (X : ℝ) - Real.log (M : ℝ)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc0
        ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  have hk_hi_top : Filter.Tendsto k_hi Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun X : ℕ => c * Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  have hk_lo_hor : ∀ᶠ X : ℕ in Filter.atTop, k_lo X ≤ ⌊c * Real.log (X : ℝ)⌋₊ :=
    Filter.Eventually.of_forall fun X => Nat.floor_mono (by
      have hMlog : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
      nlinarith only [hc0, hMlog])
  have hlln_lo := hlln hk_lo_top hk_lo_hor (show 0 < ε' / 3 by positivity)
  have hlln_hi := hlln hk_hi_top (Filter.Eventually.of_forall fun _ => le_rfl) (show 0 < ε' / 3 by positivity)
  -- `Real.log (k_lo X) / Real.log (k_hi X) → 1`!
  have hratio_log : Filter.Tendsto (fun X : ℕ => Real.log (k_lo X : ℝ) / Real.log (k_hi X : ℝ))
      Filter.atTop (nhds 1) := by
    set D : ℝ := c * Real.log (M : ℝ) + 2
    have hD_pos : 0 < D := by
      have hMlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      dsimp only [D]; nlinarith only [hc0, hMlog]
    have hlog_hi_top : Filter.Tendsto (fun X : ℕ => Real.log (k_hi X : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_hi_top)
    have h0 : Filter.Tendsto (fun X : ℕ => Real.log 2 / Real.log (k_hi X : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_hi_top
    have h1_sub : Filter.Tendsto (fun X : ℕ => 1 - Real.log 2 / Real.log (k_hi X : ℝ)) Filter.atTop (nhds 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1_sub tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 2, hk_lo_top.eventually_ge_atTop (⌈2 * D⌉₊ + 2),
        hk_hi_top.eventually_ge_atTop 2, hk_lo_hor] with X hX2 hklo hkhi hle
      have hkhi_pos : (0 : ℝ) < (k_hi X : ℝ) := by exact_mod_cast (show 0 < k_hi X by omega)
      have hlog_hi_pos : 0 < Real.log (k_hi X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k_hi X by omega))
      have hdiff : (k_hi X : ℝ) - (k_lo X : ℝ) ≤ D := by
        have h1 : (k_hi X : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by
          have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
          positivity)
        have h2 : c * (Real.log (X : ℝ) - Real.log (M : ℝ)) - 1 ≤ (k_lo X : ℝ) := by
          have := Nat.lt_floor_add_one (c * (Real.log (X : ℝ) - Real.log (M : ℝ)))
          dsimp only [k_lo]; linarith only [this]
        dsimp only [D]; linarith only [h1, h2]
      have hklo_ge2D : 2 * D ≤ (k_lo X : ℝ) := by
        have h1 := Nat.le_ceil (2 * D)
        have h2 : (⌈2 * D⌉₊ : ℝ) ≤ (k_lo X : ℝ) := by exact_mod_cast (show ⌈2 * D⌉₊ ≤ k_lo X by omega)
        linarith only [h1, h2]
      have hhalf : (k_hi X : ℝ) / 2 ≤ (k_lo X : ℝ) := by linarith only [hdiff, hklo_ge2D]
      have hlog_ge : Real.log (k_hi X : ℝ) - Real.log 2 ≤ Real.log (k_lo X : ℝ) := by
        rw [← Real.log_div (ne_of_gt hkhi_pos) (by norm_num : (2 : ℝ) ≠ 0)]
        exact Real.log_le_log (by positivity) hhalf
      have hsub_eq : 1 - Real.log 2 / Real.log (k_hi X : ℝ) =
          (Real.log (k_hi X : ℝ) - Real.log 2) / Real.log (k_hi X : ℝ) := by
        field_simp [ne_of_gt hlog_hi_pos]
      rw [hsub_eq]
      exact div_le_div_of_nonneg_right hlog_ge (le_of_lt hlog_hi_pos)
    · filter_upwards [hk_lo_top.eventually_ge_atTop 2, hk_hi_top.eventually_ge_atTop 2, hk_lo_hor] with X hklo hkhi hle
      have hlog_hi_pos : 0 < Real.log (k_hi X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k_hi X by omega))
      rw [div_le_one hlog_hi_pos]
      exact Real.log_le_log (by exact_mod_cast (show 0 < k_lo X by omega)) (by exact_mod_cast hle)
  have hinv_log : Filter.Tendsto (fun X : ℕ => Real.log (k_hi X : ℝ) / Real.log (k_lo X : ℝ))
      Filter.atTop (nhds 1) := by
    have h1 := hratio_log.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    rw [inv_one] at h1
    exact h1.congr fun X => by rw [inv_div]
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      M ≤ X ∧ 2 ≤ k_lo X ∧ k_lo X ≤ k_hi X ∧
      1 - ε' / 6 ≤ Real.log (k_lo X : ℝ) / Real.log (k_hi X : ℝ) ∧
      Real.log (k_hi X : ℝ) / Real.log (k_lo X : ℝ) ≤ 1 + ε' / 6 ∧
      1 - δ / 4 < probIcc X (fun n => |(F (k_lo X) n : ℝ) / (Real.log (k_lo X : ℝ) / Real.log 2) - 1| ≤ ε' / 3) ∧
      1 - δ / 4 < probIcc X (fun n => |(F (k_hi X) n : ℝ) / (Real.log (k_hi X : ℝ) / Real.log 2) - 1| ≤ ε' / 3) := by
    filter_upwards [Filter.eventually_ge_atTop M, hk_lo_top.eventually_ge_atTop 2, hk_lo_hor,
      hratio_log.eventually (lt_mem_nhds (show 1 - ε' / 6 < 1 by linarith only [hε'_pos])),
      hinv_log.eventually (gt_mem_nhds (show 1 < 1 + ε' / 6 by linarith only [hε'_pos])),
      hlln_lo.eventually (lt_mem_nhds (show 1 - δ / 4 < 1 by linarith only [hδ])),
      hlln_hi.eventually (lt_mem_nhds (show 1 - δ / 4 < 1 by linarith only [hδ]))] with
      X hXM hklo hle hrat hinv hplo hphi
    exact ⟨hXM, hklo, hle, le_of_lt hrat, le_of_lt hinv, hplo, hphi⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hXM, hklo2, hkle, hrat_ge, hinv_le, hplo, hphi⟩ := hX₀ X hX
  have hX1 : 1 ≤ X := by omega
  have hpm := probIcc_gt_div_ge_ev hX1 (by omega : 1 ≤ M)
  have hinter1 := probIcc_inter_ge_ev hX1
    (fun n => |(F (k_lo X) n : ℝ) / (Real.log (k_lo X : ℝ) / Real.log 2) - 1| ≤ ε' / 3)
    (fun n => |(F (k_hi X) n : ℝ) / (Real.log (k_hi X : ℝ) / Real.log 2) - 1| ≤ ε' / 3)
  have hinter2 := probIcc_inter_ge_ev hX1
    (fun n => X / M < n)
    (fun n => |(F (k_lo X) n : ℝ) / (Real.log (k_lo X : ℝ) / Real.log 2) - 1| ≤ ε' / 3 ∧
              |(F (k_hi X) n : ℝ) / (Real.log (k_hi X : ℝ) / Real.log 2) - 1| ≤ ε' / 3)
  have hmono_pt : probIcc X (fun n => X / M < n ∧
        (|(F (k_lo X) n : ℝ) / (Real.log (k_lo X : ℝ) / Real.log 2) - 1| ≤ ε' / 3 ∧
         |(F (k_hi X) n : ℝ) / (Real.log (k_hi X : ℝ) / Real.log 2) - 1| ≤ ε' / 3)) ≤
      probIcc X (fun n =>
        |(F ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
          (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε) := by
    refine probIcc_mono_ev X fun n hn ⟨hngt, hlo_n, hhi_n⟩ => ?_
    have hn_ge_1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_le_X : n ≤ X := (Finset.mem_Icc.mp hn).2
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hn_gt_div : (X : ℝ) / (M : ℝ) < (n : ℝ) := by
      rw [div_lt_iff₀ hM_pos]
      have hnat : X < n * M := by
        have h1 : X < (X / M + 1) * M := by
          have := Nat.div_add_mod X M; have := Nat.mod_lt X (show 0 < M by omega); nlinarith
        have h2 : (X / M + 1) * M ≤ n * M := Nat.mul_le_mul_right M hngt
        omega
      exact_mod_cast hnat
    have hlog_lo : Real.log (X : ℝ) - Real.log (M : ℝ) ≤ Real.log (n : ℝ) := by
      rw [← Real.log_div (ne_of_gt hX_pos) (ne_of_gt hM_pos)]
      exact Real.log_le_log (by positivity) (le_of_lt hn_gt_div)
    have hlog_hi : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn_le_X)
    set kn : ℕ := ⌊c * Real.log (n : ℝ)⌋₊
    have hklo_le_kn : k_lo X ≤ kn := Nat.floor_mono (mul_le_mul_of_nonneg_left hlog_lo (le_of_lt hc0))
    have hkn_le_khi : kn ≤ k_hi X := Nat.floor_mono (mul_le_mul_of_nonneg_left hlog_hi (le_of_lt hc0))
    have hF_lo : (F (k_lo X) n : ℝ) ≤ (F kn n : ℝ) := by exact_mod_cast hF_mono _ _ n hklo_le_kn
    have hF_hi : (F kn n : ℝ) ≤ (F (k_hi X) n : ℝ) := by exact_mod_cast hF_mono _ _ n hkn_le_khi
    set L_lo : ℝ := Real.log (k_lo X : ℝ) / Real.log 2
    set L_n : ℝ := Real.log (kn : ℝ) / Real.log 2
    set L_hi : ℝ := Real.log (k_hi X : ℝ) / Real.log 2
    have hL_lo_pos : 0 < L_lo := div_pos (Real.log_pos (by exact_mod_cast (show 1 < k_lo X by omega))) hlog2_pos
    have hL_n_pos : 0 < L_n := div_pos (Real.log_pos (by exact_mod_cast (show 1 < kn by omega))) hlog2_pos
    have hL_hi_pos : 0 < L_hi := div_pos (Real.log_pos (by exact_mod_cast (show 1 < k_hi X by omega))) hlog2_pos
    have hL_lo_le_n : L_lo ≤ L_n :=
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (show 0 < k_lo X by omega)) (by exact_mod_cast hklo_le_kn))
        (le_of_lt hlog2_pos)
    have hL_n_le_hi : L_n ≤ L_hi :=
      div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (show 0 < kn by omega)) (by exact_mod_cast hkn_le_khi))
        (le_of_lt hlog2_pos)
    have hL_rat : L_lo / L_hi = Real.log (k_lo X : ℝ) / Real.log (k_hi X : ℝ) := by
      dsimp only [L_lo, L_hi]; exact div_div_div_cancel_right₀ (ne_of_gt hlog2_pos) _ _
    have hL_inv : L_hi / L_lo = Real.log (k_hi X : ℝ) / Real.log (k_lo X : ℝ) := by
      dsimp only [L_lo, L_hi]; exact div_div_div_cancel_right₀ (ne_of_gt hlog2_pos) _ _
    have hlo_val : 1 - ε' / 3 ≤ (F (k_lo X) n : ℝ) / L_lo := by linarith only [(abs_le.mp hlo_n).1]
    have hhi_val : (F (k_hi X) n : ℝ) / L_hi ≤ 1 + ε' / 3 := by linarith only [(abs_le.mp hhi_n).2]
    have hlower : 1 - ε' ≤ (F kn n : ℝ) / L_n := by
      have h1 : (F (k_lo X) n : ℝ) / L_hi ≤ (F kn n : ℝ) / L_n := by
        calc (F (k_lo X) n : ℝ) / L_hi ≤ (F (k_lo X) n : ℝ) / L_n :=
              div_le_div_of_nonneg_left (by positivity) hL_n_pos hL_n_le_hi
          _ ≤ (F kn n : ℝ) / L_n := div_le_div_of_nonneg_right hF_lo (le_of_lt hL_n_pos)
      have h2 : (F (k_lo X) n : ℝ) / L_hi = ((F (k_lo X) n : ℝ) / L_lo) * (L_lo / L_hi) := by
        field_simp [ne_of_gt hL_lo_pos, ne_of_gt hL_hi_pos]
      rw [h2, hL_rat] at h1
      have h3 : (1 - ε' / 3) * (1 - ε' / 6) ≤ ((F (k_lo X) n : ℝ) / L_lo) * (Real.log (k_lo X : ℝ) / Real.log (k_hi X : ℝ)) :=
        mul_le_mul hlo_val hrat_ge (by linarith only [hε'_le1]) (by linarith only [hlo_val, hε'_le1])
      nlinarith only [h1, h3, hε'_pos, hε'_le1]
    have hupper : (F kn n : ℝ) / L_n ≤ 1 + ε' := by
      have h1 : (F kn n : ℝ) / L_n ≤ (F (k_hi X) n : ℝ) / L_lo := by
        calc (F kn n : ℝ) / L_n ≤ (F (k_hi X) n : ℝ) / L_n :=
              div_le_div_of_nonneg_right hF_hi (le_of_lt hL_n_pos)
          _ ≤ (F (k_hi X) n : ℝ) / L_lo :=
              div_le_div_of_nonneg_left (by positivity) hL_lo_pos hL_lo_le_n
      have h2 : (F (k_hi X) n : ℝ) / L_lo = ((F (k_hi X) n : ℝ) / L_hi) * (L_hi / L_lo) := by
        field_simp [ne_of_gt hL_lo_pos, ne_of_gt hL_hi_pos]
      rw [h2, hL_inv] at h1
      have h3 : ((F (k_hi X) n : ℝ) / L_hi) * (Real.log (k_hi X : ℝ) / Real.log (k_lo X : ℝ)) ≤
          (1 + ε' / 3) * (1 + ε' / 6) :=
        mul_le_mul hhi_val hinv_le (by positivity) (by linarith only [hε'_pos])
      nlinarith only [h1, h3, hε'_pos, hε'_le1]
    rw [abs_le]
    constructor <;> linarith only [hlower, hupper, hε'_le]
  have hle1 : probIcc X (fun n =>
      |(F ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
        (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε) ≤ 1 :=
    probIcc_le_one_ev hX1 _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hM_inv, hpm, hplo, hphi, hinter1, hinter2, hmono_pt, hle1, hδ]

/-- **Syracuse Extreme-Value Natural-Density-1 LLN (`4.82×` Past Terras)**:
for every `0 < c < 1 / log(4/3)` and `ε > 0`, the set of positive integers `n` satisfying
`|syrMaxVal ⌊c log n⌋₊ (stripTwos n) / log_2 ⌊c log n⌋₊ - 1| ≤ ε` has natural density `1`. -/
theorem syracuse_maxVal_lln_natDensityOne
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 1 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      |(syrMaxVal ⌊c * Real.log (n : ℝ)⌋₊ (stripTwos n) : ℝ) /
        (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε) :=
  lln_natDensityOne_of_monotone_Icc hc0 (fun k n => syrMaxVal k (stripTwos n))
    (fun _ _ _ hk => syrMaxVal_mono_ev hk)
    (fun {_} htop hhor {_} hε' => syracuse_maxVal_lln_Icc hc0 hc_hi htop hhor hε') hε

end SyracuseExtremeValues

/-!
## §2. Compressed Collatz Longest Odd Climbing Run `L_k^{odd}` & Longest Even Run `L_k^{even}` (`4.82×` Past Terras)
-/

section CompressedLongestRuns

/-- Predicate: `compIter 0 n, ..., compIter (k - 1) n` contains `m` consecutive odd iterates. -/
def compHasOddRun (k m n : ℕ) : Prop :=
  ∃ j, j + m ≤ k ∧ ∀ r < m, compIter (j + r) n % 2 = 1

/-- Predicate: `compIter 0 n, ..., compIter (k - 1) n` contains `m` consecutive even iterates. -/
def compHasEvenRun (k m n : ℕ) : Prop :=
  ∃ j, j + m ≤ k ∧ ∀ r < m, compIter (j + r) n % 2 = 0

/-- Length `L_k^{odd}(n)` of the longest run of consecutive odd compressed Collatz iterates in `[0, k)`. -/
noncomputable def compMaxOddRun (k n : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter (fun m => compHasOddRun k m n)).sup id

/-- Length `L_k^{even}(n)` of the longest run of consecutive even compressed Collatz iterates in `[0, k)`. -/
noncomputable def compMaxEvenRun (k n : ℕ) : ℕ :=
  ((Finset.range (k + 1)).filter (fun m => compHasEvenRun k m n)).sup id

/-- Exact Terras bit-model probability `q_k(m) = ℙ(L_k^{odd} < m)` over `Fin (2 ^ k)`. -/
noncomputable def noRunProb (m k : ℕ) : ℝ :=
  (((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compMaxOddRun k r.1 < m)).card : ℝ) /
    ((2 ^ k : ℕ) : ℝ)

theorem compHasOddRun_zero (k n : ℕ) : compHasOddRun k 0 n :=
  ⟨0, Nat.zero_le k, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem compHasEvenRun_zero (k n : ℕ) : compHasEvenRun k 0 n :=
  ⟨0, Nat.zero_le k, fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem compHasOddRun_le_of_le {k m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) (h : compHasOddRun k m₂ n) :
    compHasOddRun k m₁ n := by
  rcases h with ⟨j, hj, hall⟩
  exact ⟨j, by omega, fun r hr => hall r (by omega)⟩

theorem compHasEvenRun_le_of_le {k m₁ m₂ n : ℕ} (hm : m₁ ≤ m₂) (h : compHasEvenRun k m₂ n) :
    compHasEvenRun k m₁ n := by
  rcases h with ⟨j, hj, hall⟩
  exact ⟨j, by omega, fun r hr => hall r (by omega)⟩

theorem compMaxOddRun_lt_iff (k m n : ℕ) :
    compMaxOddRun k n < m ↔ ¬ compHasOddRun k m n := by
  constructor
  · intro hlt hrun
    rcases hrun with ⟨j, hj, hall⟩
    have hm_mem : m ∈ (Finset.range (k + 1)).filter (fun m' => compHasOddRun k m' n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, hj, hall⟩⟩
    have hle : m ≤ compMaxOddRun k n := Finset.le_sup (f := id) hm_mem
    omega
  · intro hnot
    by_contra hge
    have hm_le : m ≤ compMaxOddRun k n := by omega
    by_cases hm0 : m = 0
    · exact hnot (hm0 ▸ compHasOddRun_zero k n)
    · have hsup_ne : ((Finset.range (k + 1)).filter (fun m' => compHasOddRun k m' n)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), compHasOddRun_zero k n⟩⟩
      obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup _ hsup_ne id
      have hm₀_run : compHasOddRun k m₀ n := (Finset.mem_filter.mp hm₀_mem).2
      have hm_le_m₀ : m ≤ m₀ := by dsimp only [id, compMaxOddRun] at hm_le hm₀_eq; omega
      exact hnot (compHasOddRun_le_of_le hm_le_m₀ hm₀_run)

theorem compMaxEvenRun_lt_iff (k m n : ℕ) :
    compMaxEvenRun k n < m ↔ ¬ compHasEvenRun k m n := by
  constructor
  · intro hlt hrun
    rcases hrun with ⟨j, hj, hall⟩
    have hm_mem : m ∈ (Finset.range (k + 1)).filter (fun m' => compHasEvenRun k m' n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨j, hj, hall⟩⟩
    have hle : m ≤ compMaxEvenRun k n := Finset.le_sup (f := id) hm_mem
    omega
  · intro hnot
    by_contra hge
    have hm_le : m ≤ compMaxEvenRun k n := by omega
    by_cases hm0 : m = 0
    · exact hnot (hm0 ▸ compHasEvenRun_zero k n)
    · have hsup_ne : ((Finset.range (k + 1)).filter (fun m' => compHasEvenRun k m' n)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), compHasEvenRun_zero k n⟩⟩
      obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.exists_mem_eq_sup _ hsup_ne id
      have hm₀_run : compHasEvenRun k m₀ n := (Finset.mem_filter.mp hm₀_mem).2
      have hm_le_m₀ : m ≤ m₀ := by dsimp only [id, compMaxEvenRun] at hm_le hm₀_eq; omega
      exact hnot (compHasEvenRun_le_of_le hm_le_m₀ hm₀_run)

theorem le_compMaxOddRun_iff (k m n : ℕ) :
    m ≤ compMaxOddRun k n ↔ compHasOddRun k m n := by
  rw [← not_lt, compMaxOddRun_lt_iff, not_not]

theorem le_compMaxEvenRun_iff (k m n : ℕ) :
    m ≤ compMaxEvenRun k n ↔ compHasEvenRun k m n := by
  rw [← not_lt, compMaxEvenRun_lt_iff, not_not]

private lemma compMaxOddRun_mono_ev {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) :
    compMaxOddRun k₁ n ≤ compMaxOddRun k₂ n := by
  by_contra hlt
  have h1 : compHasOddRun k₁ (compMaxOddRun k₁ n) n :=
    (le_compMaxOddRun_iff k₁ (compMaxOddRun k₁ n) n).mp le_rfl
  rcases h1 with ⟨j, hj, hall⟩
  have h2 : compHasOddRun k₂ (compMaxOddRun k₁ n) n := ⟨j, by omega, hall⟩
  have h3 := (le_compMaxOddRun_iff k₂ (compMaxOddRun k₁ n) n).mpr h2
  omega

private lemma compMaxEvenRun_mono_ev {k₁ k₂ n : ℕ} (hk : k₁ ≤ k₂) :
    compMaxEvenRun k₁ n ≤ compMaxEvenRun k₂ n := by
  by_contra hlt
  have h1 : compHasEvenRun k₁ (compMaxEvenRun k₁ n) n :=
    (le_compMaxEvenRun_iff k₁ (compMaxEvenRun k₁ n) n).mp le_rfl
  rcases h1 with ⟨j, hj, hall⟩
  have h2 : compHasEvenRun k₂ (compMaxEvenRun k₁ n) n := ⟨j, by omega, hall⟩
  have h3 := (le_compMaxEvenRun_iff k₂ (compMaxEvenRun k₁ n) n).mpr h2
  omega

/-- Bit-vector predicate: `v : Fin k → Bool` has NO run of `m` consecutive `true`s. -/
private def vecNoTrueRun (k m : ℕ) (v : Fin k → Bool) : Prop :=
  ¬ ∃ j, ∃ (hj : j + m ≤ k), ∀ r (hr : r < m), v ⟨j + r, by omega⟩ = true

/-- Count of `m`-true-run-free length-`k` bit vectors. -/
private noncomputable def noRunCard (m k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin k → Bool)).filter (vecNoTrueRun k m)).card

private lemma noRunProb_eq_noRunCard_ev (m k : ℕ) :
    noRunProb m k = (noRunCard m k : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
  unfold noRunProb noRunCard
  congr 1
  exact_mod_cast (show ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compMaxOddRun k r.1 < m)).card =
      ((Finset.univ : Finset (Fin k → Bool)).filter (vecNoTrueRun k m)).card by
    have hbij := compParityVec_bijective k
    refine Finset.card_bij (fun r _ => compParityVec k r.1) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [compMaxOddRun_lt_iff] at hr
      intro ⟨j, hj, hall⟩
      refine hr ⟨j, hj, fun r' hr' => ?_⟩
      have h1 := hall r' hr'
      simp only [compParityVec, decide_eq_true_eq] at h1
      exact h1
    · intro r₁ _ r₂ _ heq; exact hbij.1 heq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨r, hr⟩ := hbij.2 v
      dsimp only at hr
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hr⟩
      rw [compMaxOddRun_lt_iff]
      intro ⟨j, hj, hall⟩
      refine hv ⟨j, hj, fun r' hr' => ?_⟩
      have h1 : compParityVec k r.1 ⟨j + r', by omega⟩ = true := by
        simp only [compParityVec, decide_eq_true_eq]; exact hall r' hr'
      rwa [hr] at h1)

/-- **Bit-Flip Symmetry (`noRunProb_even_eq_odd`)**:
on `Fin (2 ^ k)`, the longest even run has the EXACT same distribution as the longest odd run. -/
theorem noRunProb_even_eq_odd (m k : ℕ) :
    (((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compMaxEvenRun k r.1 < m)).card : ℝ) /
      ((2 ^ k : ℕ) : ℝ) = noRunProb m k := by
  rw [noRunProb_eq_noRunCard_ev]
  congr 1
  unfold noRunCard
  exact_mod_cast (show ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compMaxEvenRun k r.1 < m)).card =
      ((Finset.univ : Finset (Fin k → Bool)).filter (vecNoTrueRun k m)).card by
    have hbij := compParityVec_bijective k
    refine Finset.card_bij (fun r _ => fun i => !(compParityVec k r.1 i)) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [compMaxEvenRun_lt_iff] at hr
      intro ⟨j, hj, hall⟩
      refine hr ⟨j, hj, fun r' hr' => ?_⟩
      have h1 := hall r' hr'
      simp only [compParityVec, Bool.not_eq_true', decide_eq_false_iff_not] at h1
      omega
    · intro r₁ _ r₂ _ heq
      apply hbij.1
      funext i
      have h1 := congrFun heq i
      exact Bool.not_inj h1
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨r, hr⟩ := hbij.2 (fun i => !(v i))
      dsimp only at hr
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [compMaxEvenRun_lt_iff]
        intro ⟨j, hj, hall⟩
        refine hv ⟨j, hj, fun r' hr' => ?_⟩
        have h1 : compParityVec k r.1 ⟨j + r', by omega⟩ = false := by
          simp only [compParityVec, decide_eq_false_iff_not]; have := hall r' hr'; omega
        have h2 := congrFun hr ⟨j + r', by omega⟩
        rw [h1] at h2
        cases hval : v ⟨j + r', by omega⟩ <;> simp [hval] at h2 ⊢
      · funext i; have h2 := congrFun hr i; rw [h2, Bool.not_not])

private lemma noRunCard_lt_ev {m k : ℕ} (hk : k < m) : noRunCard m k = 2 ^ k := by
  unfold noRunCard
  have hfilt : (Finset.univ : Finset (Fin k → Bool)).filter (vecNoTrueRun k m) = Finset.univ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro ⟨j, hj, _⟩; omega
  rw [hfilt, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma noRunCard_self_ev {m : ℕ} (_hm : 1 ≤ m) : noRunCard m m = 2 ^ m - 1 := by
  unfold noRunCard
  have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → Bool))) (vecNoTrueRun m m)
  have htot : (Finset.univ : Finset (Fin m → Bool)).card = 2 ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcomp : ((Finset.univ : Finset (Fin m → Bool)).filter (fun v => ¬ vecNoTrueRun m m v)) =
      {fun _ => true} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, vecNoTrueRun, not_not]
    constructor
    · intro ⟨j, hj, hall⟩
      have hj0 : j = 0 := by omega
      funext i
      simpa [hj0] using hall i.1 i.2
    · intro hv; subst hv; exact ⟨0, by omega, fun _ _ => rfl⟩
  rw [htot, hcomp, Finset.card_singleton] at hadd
  omega

private lemma noRunCard_rec_nat_ev {m k : ℕ} (hm : 1 ≤ m) (hk : m + 1 ≤ k) :
    noRunCard m k + noRunCard m (k - m - 1) = 2 * noRunCard m (k - 1) := by
  -- Set `A_n = {v : Fin n → Bool | vecNoTrueRun n m v}`.
  -- Bijection between `(A (k - 1)) × Bool` and `(A k) ⊔ (A (k - m - 1))`!
  set Ak := (Finset.univ : Finset (Fin k → Bool)).filter (vecNoTrueRun k m)
  set Ak1 := (Finset.univ : Finset (Fin (k - 1) → Bool)).filter (vecNoTrueRun (k - 1) m)
  set Akm := (Finset.univ : Finset (Fin (k - m - 1) → Bool)).filter (vecNoTrueRun (k - m - 1) m)
  -- Partition `Ak1 ×ˢ univ_Bool` into `Good` (extension stays in `Ak`) and `Bad` (extension creates a run)!
  let extVec : (Fin (k - 1) → Bool) × Bool → (Fin k → Bool) := fun p i =>
    if hi : i.1 < k - 1 then p.1 ⟨i.1, hi⟩ else p.2
  have hext_inj : Function.Injective extVec := by
    intro p₁ p₂ heq
    apply Prod.ext
    · funext i
      have h1 := congrFun heq ⟨i.1, by omega⟩
      simp only [extVec, i.2, ↓reduceDIte] at h1
      exact h1
    · have h2 := congrFun heq ⟨k - 1, by omega⟩
      simp only [extVec, lt_irrefl, ↓reduceDIte] at h2
      exact h2
  set ProdSet := Ak1 ×ˢ (Finset.univ : Finset Bool)
  have hprod_card : ProdSet.card = 2 * Ak1.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  set Good := ProdSet.filter (fun p => vecNoTrueRun k m (extVec p))
  set Bad := ProdSet.filter (fun p => ¬ vecNoTrueRun k m (extVec p))
  have hpart : Good.card + Bad.card = ProdSet.card :=
    Finset.card_filter_add_card_filter_not _
  -- Bijection `Good ≃ Ak` via `extVec`!
  have hgood_eq : Good.card = Ak.card := by
    refine Finset.card_bij (fun p _ => extVec p) ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    · intro p₁ _ p₂ _ h; exact hext_inj h
    · intro v hv
      have hv_no : vecNoTrueRun k m v := (Finset.mem_filter.mp hv).2
      let p : (Fin (k - 1) → Bool) × Bool := (fun i => v ⟨i.1, by omega⟩, v ⟨k - 1, by omega⟩)
      have hp_ext : extVec p = v := by
        funext i
        dsimp only [extVec, p]
        by_cases hi : i.1 < k - 1
        · simp only [hi, ↓reduceDIte]
        · simp only [hi, ↓reduceDIte]
          have hieq : i.1 = k - 1 := by omega
          exact congrArg v (Fin.ext hieq.symm)
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_univ _⟩, hp_ext ▸ hv_no⟩, hp_ext⟩
      intro ⟨j, hj, hall⟩
      exact hv_no ⟨j, by omega, fun r hr => hall r hr⟩
  -- Bijection `Bad ≃ Akm` via taking the prefix of length `k - m - 1`!
  have hbad_eq : Bad.card = Akm.card := by
    refine Finset.card_bij (fun p _ => fun i : Fin (k - m - 1) => p.1 ⟨i.1, by omega⟩) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, _⟩
      have hp1 : vecNoTrueRun (k - 1) m p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨j, hj, hall⟩ => ?_⟩
      exact hp1 ⟨j, by omega, fun r hr => hall r hr⟩
    · -- Injectivity on `Bad`: every `p ∈ Bad` MUST have `p.2 = true`, `p.1 (k - m - 1) = false`, and `p.1 i = true` for `k - m ≤ i < k - 1`!
      have hbad_char : ∀ p ∈ Bad, p.2 = true ∧
          p.1 ⟨k - m - 1, by omega⟩ = false ∧
          ∀ i : Fin (k - 1), k - m ≤ i.1 → p.1 i = true := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hnot⟩
        have hp1 : vecNoTrueRun (k - 1) m p.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
        have hrun : ∃ j, ∃ (hj : j + m ≤ k), ∀ r (hr : r < m), extVec p ⟨j + r, by omega⟩ = true := by
          unfold vecNoTrueRun at hnot; exact not_not.mp hnot
        rcases hrun with ⟨j, hj, hall⟩
        have hj_eq : j = k - m := by
          by_contra hne
          have hlt : j + m ≤ k - 1 := by omega
          refine hp1 ⟨j, hlt, fun r hr => ?_⟩
          have h1 := hall r hr
          simp only [extVec, show j + r < k - 1 by omega, ↓reduceDIte] at h1
          exact h1
        have hp2 : p.2 = true := by
          have h1 := hall (m - 1) (by omega)
          have hidx : ¬ j + (m - 1) < k - 1 := by omega
          simp only [extVec, hidx, ↓reduceDIte] at h1
          exact h1
        have htail : ∀ i : Fin (k - 1), k - m ≤ i.1 → p.1 i = true := by
          intro i hi
          have h1 := hall (i.1 - j) (by omega)
          have hlt : j + (i.1 - j) < k - 1 := by omega
          simp only [extVec, hlt, ↓reduceDIte] at h1
          have hfeq : (⟨j + (i.1 - j), hlt⟩ : Fin (k - 1)) = i := Fin.ext (by dsimp only; omega)
          rwa [hfeq] at h1
        have hsep : p.1 ⟨k - m - 1, by omega⟩ = false := by
          cases hval : p.1 ⟨k - m - 1, by omega⟩
          · rfl
          · exfalso
            refine hp1 ⟨k - m - 1, by omega, fun r hr => ?_⟩
            by_cases hr0 : r = 0
            · subst hr0; simpa using hval
            · exact htail ⟨k - m - 1 + r, by omega⟩ (by dsimp only; omega)
        exact ⟨hp2, hsep, htail⟩
      intro p₁ hp₁ p₂ hp₂ hpre
      obtain ⟨h1_2, h1_s, h1_t⟩ := hbad_char p₁ hp₁
      obtain ⟨h2_2, h2_s, h2_t⟩ := hbad_char p₂ hp₂
      apply Prod.ext
      · funext i
        by_cases hlt : i.1 < k - m - 1
        · exact congrFun hpre ⟨i.1, hlt⟩
        · by_cases heq : i.1 = k - m - 1
          · have hfeq : i = ⟨k - m - 1, by omega⟩ := Fin.ext heq
            rw [hfeq, h1_s, h2_s]
          · rw [h1_t i (by omega), h2_t i (by omega)]
      · rw [h1_2, h2_2]
    · intro u hu
      have hu_no : vecNoTrueRun (k - m - 1) m u := (Finset.mem_filter.mp hu).2
      let w : Fin (k - 1) → Bool := fun i =>
        if h1 : i.1 < k - m - 1 then u ⟨i.1, h1⟩
        else if i.1 = k - m - 1 then false
        else true
      let p : (Fin (k - 1) → Bool) × Bool := (w, true)
      have hw_no : vecNoTrueRun (k - 1) m w := by
        intro ⟨j, hj, hall⟩
        by_cases hj1 : j + m ≤ k - m - 1
        · refine hu_no ⟨j, hj1, fun r hr => ?_⟩
          have h1 := hall r hr
          simp only [w, show j + r < k - m - 1 by omega, ↓reduceDIte] at h1
          exact h1
        · by_cases hj2 : j ≤ k - m - 1
          · have h1 := hall (k - m - 1 - j) (by omega)
            have heq : j + (k - m - 1 - j) = k - m - 1 := by omega
            dsimp only [w] at h1
            simp only [heq, lt_irrefl, ↓reduceDIte, ↓reduceIte] at h1
            exact Bool.false_ne_true h1
          · omega
      have hp_bad : ¬ vecNoTrueRun k m (extVec p) := by
        unfold vecNoTrueRun; rw [not_not]
        refine ⟨k - m, by omega, fun r hr => ?_⟩
        by_cases hlt : k - m + r < k - 1
        · simp only [extVec, hlt, ↓reduceDIte, p, w,
            show ¬ (k - m + r < k - m - 1) by omega, show k - m + r ≠ k - m - 1 by omega, ↓reduceIte]
        · simp only [extVec, hlt, ↓reduceDIte, p]
      refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_no⟩,
        Finset.mem_univ _⟩, hp_bad⟩, ?_⟩
      funext i; simp only [p, w, i.2, ↓reduceDIte]
  change Ak.card + Akm.card = 2 * Ak1.card
  omega

/-- **Exact 1-Line Longest-Run Recurrence (`noRunProb_rec`)**:
for ALL `m ≥ 1` and `k ≥ m + 1`,
`noRunProb m k = noRunProb m (k - 1) - (1 / 2) ^ (m + 1) * noRunProb m (k - m - 1)`. -/
theorem noRunProb_rec {m k : ℕ} (hm : 1 ≤ m) (hk : m + 1 ≤ k) :
    noRunProb m k = noRunProb m (k - 1) - (1 / 2 : ℝ) ^ (m + 1) * noRunProb m (k - m - 1) := by
  rw [noRunProb_eq_noRunCard_ev, noRunProb_eq_noRunCard_ev, noRunProb_eq_noRunCard_ev]
  have hrec : (noRunCard m k : ℝ) + (noRunCard m (k - m - 1) : ℝ) = 2 * (noRunCard m (k - 1) : ℝ) := by
    exact_mod_cast noRunCard_rec_nat_ev hm hk
  have h2k : ((2 ^ k : ℕ) : ℝ) = 2 * ((2 ^ (k - 1) : ℕ) : ℝ) := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    exact_mod_cast this
  have h2km : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) * ((2 ^ (k - m - 1) : ℕ) : ℝ) := by
    have : 2 ^ k = 2 ^ (m + 1) * 2 ^ (k - m - 1) := by
      rw [← pow_add]; congr 1; omega
    exact_mod_cast this
  have hpos1 : ((2 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hpos2 : ((2 ^ (k - m - 1) : ℕ) : ℝ) ≠ 0 := by positivity
  have hposk : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
  have h1 : (noRunCard m k : ℝ) / ((2 ^ k : ℕ) : ℝ) +
      (noRunCard m (k - m - 1) : ℝ) / ((2 ^ k : ℕ) : ℝ) =
      (noRunCard m (k - 1) : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ) := by
    rw [← add_div, hrec, h2k]; field_simp [hpos1]
  have h2 : (noRunCard m (k - m - 1) : ℝ) / ((2 ^ k : ℕ) : ℝ) =
      (1 / 2 : ℝ) ^ (m + 1) * ((noRunCard m (k - m - 1) : ℝ) / ((2 ^ (k - m - 1) : ℕ) : ℝ)) := by
    rw [h2km, one_div, inv_pow]; field_simp [hpos2]
  linarith only [h1, h2]

private lemma noRunProb_nonneg_ev (m k : ℕ) : 0 ≤ noRunProb m k := by
  unfold noRunProb; positivity

private lemma noRunProb_antitone_ev (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    noRunProb m k₂ ≤ noRunProb m k₁ := by
  induction hk with
  | refl => exact le_rfl
  | @step k hk ih =>
    refine le_trans ?_ ih
    by_cases hm0 : m = 0
    · subst hm0
      rw [noRunProb_eq_noRunCard_ev, noRunProb_eq_noRunCard_ev]
      have h0 : ∀ n, noRunCard 0 n = 0 := fun n => by
        unfold noRunCard; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hv; exact hv ⟨0, Nat.zero_le n, fun _ h => absurd h (Nat.not_lt_zero _)⟩
      rw [h0, h0]; simp
    · rw [Nat.succ_eq_add_one]
      by_cases hlt : k + 1 < m
      · rw [noRunProb_eq_noRunCard_ev, noRunProb_eq_noRunCard_ev,
          noRunCard_lt_ev hlt, noRunCard_lt_ev (by omega)]
        rw [div_self (by positivity), div_self (by positivity)]
      · by_cases heq : k + 1 = m
        · rw [noRunProb_eq_noRunCard_ev, noRunProb_eq_noRunCard_ev,
            heq, noRunCard_self_ev (by omega), noRunCard_lt_ev (by omega)]
          rw [div_self (by positivity), div_le_one (by positivity)]
          exact_mod_cast Nat.sub_le (2 ^ m) 1
        · rw [noRunProb_rec (by omega) (by omega), Nat.add_sub_cancel]
          have hnn : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) * noRunProb m (k + 1 - m - 1) :=
            mul_nonneg (by positivity) (noRunProb_nonneg_ev _ _)
          linarith only [hnn]

/-- **Report AV's 4-Line Bernoulli-Induction Gumbel Sandwich (`noRunProb_bernoulli_sandwich`)**:
for ALL `m ≥ 4` and ALL `k ≥ m`, letting `r = 2^{-(m+1)}` and `β = r / (1 - 2 * m * r)`:
`(1 - 2 * r) * (1 - β) ^ (k - m) ≤ noRunProb m k ≤ (1 - 2 * r) * (1 - r) ^ (k - m)`. -/
theorem noRunProb_bernoulli_sandwich {m k : ℕ} (hm : 4 ≤ m) (hk : m ≤ k) :
    let r : ℝ := (1 / 2 : ℝ) ^ (m + 1)
    let β : ℝ := r / (1 - 2 * (m : ℝ) * r)
    (1 - 2 * r) * (1 - β) ^ (k - m) ≤ noRunProb m k ∧
      noRunProb m k ≤ (1 - 2 * r) * (1 - r) ^ (k - m) := by
  intro r β
  have hr_pos : 0 < r := by positivity
  have h2m_pow : 4 * m ≤ 2 ^ m := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hk
    induction d with
    | zero => norm_num
    | succ d ih =>
      rw [show 4 + (d + 1) = (4 + d) + 1 by omega, pow_succ]
      have hih := ih (by omega) (by positivity)
      omega
  have h2mr_le : 2 * (m : ℝ) * r ≤ 1 / 4 := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hnatR : 4 * (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h2m_pow
    have heq : 2 * (m : ℝ) * r = (m : ℝ) / (2 : ℝ) ^ m := by
      dsimp only [r]; rw [pow_succ, one_div, inv_pow]; ring
    rw [heq, div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 4)]
    linarith only [hnatR]
  have hden_ge : (3 / 4 : ℝ) ≤ 1 - 2 * (m : ℝ) * r := by linarith only [h2mr_le]
  have hden_pos : 0 < 1 - 2 * (m : ℝ) * r := by linarith only [hden_ge]
  have hβ_pos : 0 < β := div_pos hr_pos hden_pos
  have hβ_le : β ≤ (4 / 3 : ℝ) * r := by
    dsimp only [β]; rw [div_le_iff₀ hden_pos]; nlinarith only [hr_pos, hden_ge]
  have hr_le_132 : r ≤ 1 / 32 := by
    dsimp only [r]
    have h1 : (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    norm_num at h1 ⊢; exact h1
  have hβ_lt1 : β ≤ 1 := by linarith only [hβ_le, hr_le_132]
  have h1mβ_nn : 0 ≤ 1 - β := by linarith only [hβ_lt1]
  have hbase : noRunProb m m = 1 - 2 * r := by
    rw [noRunProb_eq_noRunCard_ev, noRunCard_self_ev (by omega)]
    have h2m_ge1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.cast_sub h2m_ge1, Nat.cast_one, sub_div, div_self (by positivity)]
    dsimp only [r]; rw [pow_succ, one_div, one_div, inv_pow, Nat.cast_pow, Nat.cast_ofNat]; ring
  -- Step 1: Upper bound by direct induction on `k ≥ m`!
  have hupper : ∀ n : ℕ, m ≤ n → noRunProb m n ≤ (1 - 2 * r) * (1 - r) ^ (n - m) := by
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simpa using le_of_eq hbase
    | succ d ih =>
      rw [show m + (d + 1) = (m + d) + 1 by omega, noRunProb_rec (by omega) (by omega),
        Nat.add_sub_cancel]
      have hanti : noRunProb m (m + d) ≤ noRunProb m (m + d + 1 - m - 1) :=
        noRunProb_antitone_ev m (by omega)
      have hstep : noRunProb m (m + d) - r * noRunProb m (m + d + 1 - m - 1) ≤
          (1 - r) * noRunProb m (m + d) := by nlinarith only [hr_pos, hanti]
      calc noRunProb m (m + d) - r * noRunProb m (m + d + 1 - m - 1)
          ≤ (1 - r) * noRunProb m (m + d) := hstep
        _ ≤ (1 - r) * ((1 - 2 * r) * (1 - r) ^ d) :=
            mul_le_mul_of_nonneg_left ih (by linarith only [hr_le_132])
        _ = (1 - 2 * r) * (1 - r) ^ (d + 1) := by rw [pow_succ]; ring
  -- Step 2: Strong induction proving `noRunProb m n ≥ (1 - β) * noRunProb m (n - 1)` for EVERY `n ≥ m + 1`!
  have hstep_lb : ∀ n : ℕ, m + 1 ≤ n → (1 - β) * noRunProb m (n - 1) ≤ noRunProb m n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      -- Iterate `ih` over any interval `[a, b]` with `m ≤ a ≤ b < n`!
      have hiter : ∀ a b : ℕ, m ≤ a → a ≤ b → b < n →
          (1 - β) ^ (b - a) * noRunProb m a ≤ noRunProb m b := by
        intro a b hma hab hbn
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        rw [Nat.add_sub_cancel_left]
        induction t with
        | zero => simp
        | succ t iht =>
          have h1 := ih (a + t + 1) (by omega) (by omega)
          rw [Nat.add_sub_cancel] at h1
          calc (1 - β) ^ (t + 1) * noRunProb m a
              = (1 - β) * ((1 - β) ^ t * noRunProb m a) := by rw [pow_succ]; ring
            _ ≤ (1 - β) * noRunProb m (a + t) := mul_le_mul_of_nonneg_left (iht (by omega)) h1mβ_nn
            _ ≤ noRunProb m (a + (t + 1)) := by rw [show a + (t + 1) = a + t + 1 by omega]; exact h1
      -- Show `(1 - 2 * m * r) * noRunProb m (n - m - 1) ≤ noRunProb m (n - 1)` in BOTH cases!
      have hlag : (1 - 2 * (m : ℝ) * r) * noRunProb m (n - m - 1) ≤ noRunProb m (n - 1) := by
        by_cases hcase : m ≤ n - m - 1
        · have h1 := hiter (n - m - 1) (n - 1) hcase (by omega) (by omega)
          rw [show n - 1 - (n - m - 1) = m by omega] at h1
          have hbern : 1 - (m : ℝ) * β ≤ (1 - β) ^ m := by
            have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -β by linarith only [hβ_lt1]) m
            simpa [sub_eq_add_neg, mul_neg] using hb
          have hcoef : 1 - 2 * (m : ℝ) * r ≤ 1 - (m : ℝ) * β := by
            have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
            nlinarith only [hβ_le, hm_nn, hr_pos]
          exact le_trans (mul_le_mul_of_nonneg_right (le_trans hcoef hbern) (noRunProb_nonneg_ev _ _)) h1
        · have hlt : n - m - 1 < m := by omega
          have hval1 : noRunProb m (n - m - 1) = 1 := by
            rw [noRunProb_eq_noRunCard_ev, noRunCard_lt_ev hlt, div_self (by positivity)]
          rw [hval1, mul_one]
          have h1 := hiter m (n - 1) le_rfl (by omega) (by omega)
          rw [hbase] at h1
          have hexp_le : n - 1 - m ≤ m - 1 := by omega
          have hpow_ge : (1 - β) ^ (m - 1) ≤ (1 - β) ^ (n - 1 - m) :=
            pow_le_pow_of_le_one h1mβ_nn (by linarith only [hβ_pos]) hexp_le
          have hbern : 1 - ((m - 1 : ℕ) : ℝ) * β ≤ (1 - β) ^ (m - 1) := by
            have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -β by linarith only [hβ_lt1]) (m - 1)
            simpa [sub_eq_add_neg, mul_neg] using hb
          have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          have hcoef : 1 - 2 * (m : ℝ) * r ≤ (1 - 2 * r) * (1 - ((m - 1 : ℕ) : ℝ) * β) := by
            rw [hcast]
            have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            have hprod : ((m : ℝ) - 1) * β ≤ (4 / 3 : ℝ) * ((m : ℝ) - 1) * r := by
              have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith only [hm4]
              nlinarith only [hβ_le, hm1]
            have hprod2 : 0 ≤ 2 * r * (((m : ℝ) - 1) * β) := by
              have hm1 : 0 ≤ (m : ℝ) - 1 := by linarith only [hm4]
              positivity
            nlinarith only [hprod, hprod2, hr_pos, hm4]
          calc 1 - 2 * (m : ℝ) * r
              ≤ (1 - 2 * r) * (1 - ((m - 1 : ℕ) : ℝ) * β) := hcoef
            _ ≤ (1 - 2 * r) * (1 - β) ^ (m - 1) :=
                mul_le_mul_of_nonneg_left hbern (by linarith only [hr_le_132])
            _ ≤ (1 - 2 * r) * (1 - β) ^ (n - 1 - m) :=
                mul_le_mul_of_nonneg_left hpow_ge (by linarith only [hr_le_132])
            _ = (1 - β) ^ (n - 1 - m) * (1 - 2 * r) := mul_comm _ _
            _ ≤ noRunProb m (n - 1) := h1
      have hr_le_β : r * noRunProb m (n - m - 1) ≤ β * noRunProb m (n - 1) := by
        dsimp only [β]
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        nlinarith only [hr_pos, hlag]
      rw [noRunProb_rec (by omega) hn]
      linarith only [hr_le_β]
  -- Step 3: Conclude lower bound for `k ≥ m` from `hstep_lb`!
  have hlower : (1 - 2 * r) * (1 - β) ^ (k - m) ≤ noRunProb m k := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    clear hk
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simpa using le_of_eq hbase.symm
    | succ d ih =>
      have h1 := hstep_lb (m + d + 1) (by omega)
      rw [Nat.add_sub_cancel] at h1
      calc (1 - 2 * r) * (1 - β) ^ (d + 1)
          = (1 - β) * ((1 - 2 * r) * (1 - β) ^ d) := by rw [pow_succ]; ring
        _ ≤ (1 - β) * noRunProb m (m + d) := mul_le_mul_of_nonneg_left ih h1mβ_nn
        _ ≤ noRunProb m (m + (d + 1)) := by rw [show m + (d + 1) = m + d + 1 by omega]; exact h1
  exact ⟨hlower, hupper k hk⟩

/-- **Exact Renewal Identity (`syrSumLaw_le_eq_binom_tail_ev`)**:
for every `m ≥ 1` and `L : ℕ`, `ℙ(S_m ≤ L) = ℙ(Bin(L, 1/2) ≥ m)`. -/
private lemma syrSumLaw_le_eq_binom_tail_ev {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    syrSumLaw m (fun S => S ≤ L) =
      (∑ j ∈ (Finset.range (L + 1)).filter (fun j => m ≤ j), ((Nat.choose L j : ℕ) : ℝ)) *
        (1 / 2 : ℝ) ^ L := by
  induction L with
  | zero =>
    rw [syrSumLaw_eq_trunc_of_bdd (L := 1) (fun S hS => by omega)]
    unfold syrSumLawTrunc
    have hlhs0 : ∀ (inst : DecidablePred (fun S => S ≤ 0)),
        ∑ S ∈ @Finset.filter ℕ (fun S => S ≤ 0) inst (Finset.range 1), syrSumProb m S = syrSumProb m 0 := by
      intro inst
      rw [← Finset.sum_singleton (f := syrSumProb m) 0]
      exact Finset.sum_congr (by ext S; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega)
        fun _ _ => rfl
    have hrhs0 : (∑ j ∈ (Finset.range (0 + 1)).filter (fun j => m ≤ j), ((Nat.choose 0 j : ℕ) : ℝ)) = 0 := by
      rw [← Finset.sum_empty (f := fun j => ((Nat.choose 0 j : ℕ) : ℝ))]
      exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega)
        fun _ _ => rfl
    rw [hlhs0 _, hrhs0, zero_mul]
    unfold syrSumProb
    simp [show m ≠ 0 by omega, show 0 < m by omega]
  | succ L ih =>
    have hlhs : syrSumLaw m (fun S => S ≤ L + 1) =
        syrSumLaw m (fun S => S ≤ L) + syrSumProb m (L + 1) := by
      rw [syrSumLaw_eq_trunc_of_bdd (L := L + 2) (fun S hS => by omega),
          syrSumLaw_eq_trunc_of_bdd (L := L + 1) (fun S hS => by omega)]
      unfold syrSumLawTrunc
      have h1 : ∀ (n : ℕ) (inst : DecidablePred (fun S => S ≤ n)),
          @Finset.filter ℕ (fun S => S ≤ n) inst (Finset.range (n + 1)) = Finset.range (n + 1) := by
        intro n inst; ext S; simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; omega
      rw [h1 (L + 1) _, h1 L _, Finset.sum_range_succ]
    rw [hlhs, ih]
    -- Pascal identity in pure `ℕ`: `∑_{j ∈ [m, L+1]} C(L+1, j) = C(L, m-1) + 2 * ∑_{j ∈ [m, L]} C(L, j)`!
    have hpascal :
        ∑ j ∈ (Finset.range (L + 2)).filter (fun j => m ≤ j), Nat.choose (L + 1) j =
          Nat.choose L (m - 1) +
            2 * ∑ j ∈ (Finset.range (L + 1)).filter (fun j => m ≤ j), Nat.choose L j := by
      have hIcc1 : (Finset.range (L + 2)).filter (fun j => m ≤ j) = Finset.Icc m (L + 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      have hIcc2 : (Finset.range (L + 1)).filter (fun j => m ≤ j) = Finset.Icc m L := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [hIcc1, hIcc2]
      by_cases hLm : L + 1 < m
      · have he1 : Finset.Icc m (L + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        have he2 : Finset.Icc m L = ∅ := Finset.Icc_eq_empty (by omega)
        rw [he1, he2, Finset.sum_empty, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
        norm_num
      · have hsplit : ∀ j ∈ Finset.Icc m (L + 1),
            Nat.choose (L + 1) j = Nat.choose L (j - 1) + Nat.choose L j := by
          intro j hj
          have hj1 : 1 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
          conv_lhs => rw [show j = (j - 1) + 1 by omega]
          rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        have hsum1 : ∑ j ∈ Finset.Icc m (L + 1), Nat.choose L (j - 1) =
            Nat.choose L (m - 1) + ∑ j ∈ Finset.Icc m L, Nat.choose L j := by
          have hshift : ∑ j ∈ Finset.Icc m (L + 1), Nat.choose L (j - 1) =
              ∑ i ∈ Finset.Icc (m - 1) L, Nat.choose L i := by
            refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
            · intro i hi; refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
                by have := (Finset.mem_Icc.mp hi).2; omega⟩, by omega⟩
            · intro _ _; rfl
          rw [hshift]
          have hcons : Finset.Icc (m - 1) L = insert (m - 1) (Finset.Icc m L) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hcons, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        have hsum2 : ∑ j ∈ Finset.Icc m (L + 1), Nat.choose L j =
            ∑ j ∈ Finset.Icc m L, Nat.choose L j := by
          have hcons : Finset.Icc m (L + 1) = insert (L + 1) (Finset.Icc m L) := by
            ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hcons, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
            Nat.choose_eq_zero_of_lt (by omega), zero_add]
        rw [hsum1, hsum2]; omega
    have hpascalR :
        (∑ j ∈ (Finset.range (L + 2)).filter (fun j => m ≤ j), ((Nat.choose (L + 1) j : ℕ) : ℝ)) =
          ((Nat.choose L (m - 1) : ℕ) : ℝ) +
            2 * (∑ j ∈ (Finset.range (L + 1)).filter (fun j => m ≤ j), ((Nat.choose L j : ℕ) : ℝ)) := by
      exact_mod_cast hpascal
    have hsyr_eq : syrSumProb m (L + 1) = ((Nat.choose L (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (L + 1) := by
      unfold syrSumProb
      simp only [show m ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
      split_ifs with hlt
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
      · rfl
    rw [hpascalR, hsyr_eq, pow_succ]
    ring

/-- **Symmetric Binomial Tail Concentration** for `syrSumLaw J` around `2 * J` via `card_bad_residues_le`. -/
private lemma syrSumLaw_tail_concentration_ev {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {k J_lo J_hi : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hJ_lo : ∀ᶠ X : ℕ in Filter.atTop, (J_lo X : ℝ) ≤ ((1 - δ) / 2) * (k X : ℝ))
    (hJ_lo_pos : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ J_lo X)
    (hJ_hi : ∀ᶠ X : ℕ in Filter.atTop, ((1 + δ) / 2) * (k X : ℝ) ≤ (J_hi X : ℝ))
    (v : ℕ) :
    Filter.Tendsto (fun X : ℕ => syrSumLaw (J_lo X) (fun S => k X < v + S)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun X : ℕ => syrSumLaw (J_hi X) (fun S => v + S < k X)) Filter.atTop (nhds 0) := by
  -- Pick integer `A ≥ 1` with `1 / (2 * A) < δ / 4`, i.e., `(A + 1) / (2 * A) < (1 + δ / 2) / 2`!
  set A : ℕ := ⌈2 / δ⌉₊ + 1
  have hA_pos : 0 < A := by omega
  have hA_bound : (1 : ℝ) / (A : ℝ) < δ / 2 := by
    have hA_gt : 2 / δ < (A : ℝ) := by
      have h1 := Nat.le_ceil (2 / δ)
      have h2 : (⌈2 / δ⌉₊ : ℝ) + 1 = (A : ℝ) := by exact_mod_cast rfl
      linarith only [h1, h2]
    have hA_posR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    rw [div_lt_div_iff₀ hA_posR (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hδ0).mp hA_gt
    linarith only [this]
  -- Helper: `(∑_{j ∈ (range (L+1)).filter (2*A*j > (A+1)*L)} C(L, j)) / 2^L ≤ A^2 / L` from `card_bad_residues_le`!
  have hbinom_cheb : ∀ L : ℕ, 1 ≤ L →
      (∑ j ∈ (Finset.range (L + 1)).filter (fun j => (A + 1) * L < 2 * A * j),
          ((Nat.choose L j : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ L ≤ ((A : ℝ) ^ 2) / (L : ℝ) := by
    intro L hL1
    have hcheb := card_bad_residues_le L A (by omega) hA_pos
    have hcard_eq :
        ((Finset.univ : Finset (Fin (2 ^ L))).filter
          (fun r => (A + 1) * L < 2 * A * compOddCount L r.1)).card =
        ∑ j ∈ (Finset.range (L + 1)).filter (fun j => (A + 1) * L < 2 * A * j), Nat.choose L j := by
      have hbi :
          ((Finset.univ : Finset (Fin (2 ^ L))).filter
            (fun r => (A + 1) * L < 2 * A * compOddCount L r.1)) =
          ((Finset.range (L + 1)).filter (fun j => (A + 1) * L < 2 * A * j)).biUnion
            (fun j => (Finset.univ : Finset (Fin (2 ^ L))).filter (fun r => compOddCount L r.1 = j)) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · intro hr; exact ⟨compOddCount L r.1, ⟨Nat.lt_succ_of_le (compOddCount_le L r.1), hr⟩, rfl⟩
        · rintro ⟨j, ⟨_, hj⟩, rfl⟩; exact hj
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun j _ => card_compOddCount_eq L j
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun r hr₁ hr₂ =>
          hne ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2)
    rw [hcard_eq] at hcheb
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    have hreal : (∑ j ∈ (Finset.range (L + 1)).filter (fun j => (A + 1) * L < 2 * A * j),
        ((Nat.choose L j : ℕ) : ℝ)) * (L : ℝ) ≤ (A : ℝ) ^ 2 * (2 : ℝ) ^ L := by
      exact_mod_cast hcheb
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ h2L_pos hL_pos]
    exact hreal
  have hA2_div_zero : Filter.Tendsto (fun X : ℕ => ((A : ℝ) ^ 2) / ((k X - v : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hsub_top : Filter.Tendsto (fun X : ℕ => ((k X - v : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hk_top.eventually_ge_atTop (⌈b⌉₊ + v + 1))
      refine ⟨X₀, fun X hX => ?_⟩
      have h1 : ⌈b⌉₊ ≤ k X - v := by have := hX₀ X hX; omega
      exact le_trans (Nat.le_ceil b) (by exact_mod_cast h1)
    exact tendsto_const_nhds.div_atTop hsub_top
  constructor
  · -- Tail 1: `syrSumLaw (J_lo X) (k X < v + S) → 0`
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => syrSumLaw_nonneg _ _) ?_ hA2_div_zero
    filter_upwards [hk_top.eventually_ge_atTop (max (v + 2) (⌈(4 * (v : ℝ) + 8) / δ⌉₊ + 1)),
      hJ_lo, hJ_lo_pos] with X hkbig hJlo hJlo1
    set L : ℕ := k X - v
    have hL1 : 1 ≤ L := by have := le_trans (le_max_left _ _) hkbig; omega
    have hcompl : syrSumLaw (J_lo X) (fun S => k X < v + S) = 1 - syrSumLaw (J_lo X) (fun S => S ≤ L) := by
      have h1 := syrSumLaw_add_compl (J_lo X) (fun S => S ≤ L)
      have hcongr : syrSumLaw (J_lo X) (fun S => ¬ (S ≤ L)) = syrSumLaw (J_lo X) (fun S => k X < v + S) :=
        syrSumLaw_congr _ fun S => by omega
      rw [hcongr] at h1; linarith only [h1]
    rw [hcompl, syrSumLaw_le_eq_binom_tail_ev hJlo1 L]
    -- `1 - (∑_{j ≥ J_lo} C(L, j)) * (1/2)^L = (∑_{j < J_lo} C(L, j)) * (1/2)^L = (∑_{i > L - J_lo} C(L, i)) * (1/2)^L`!
    have hsum_all : (∑ j ∈ Finset.range (L + 1), ((Nat.choose L j : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ L = 1 := by
      have h1 : (∑ j ∈ Finset.range (L + 1), Nat.choose L j) = 2 ^ L := Nat.sum_range_choose L
      have h2 : (∑ j ∈ Finset.range (L + 1), ((Nat.choose L j : ℕ) : ℝ)) = (2 : ℝ) ^ L := by exact_mod_cast h1
      rw [h2, one_div, inv_pow, mul_inv_cancel₀ (by positivity)]
    have hpart : (∑ j ∈ (Finset.range (L + 1)).filter (fun j => J_lo X ≤ j), ((Nat.choose L j : ℕ) : ℝ)) +
        (∑ j ∈ (Finset.range (L + 1)).filter (fun j => ¬ (J_lo X ≤ j)), ((Nat.choose L j : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range (L + 1), ((Nat.choose L j : ℕ) : ℝ) :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hdiff_eq : 1 - (∑ j ∈ (Finset.range (L + 1)).filter (fun j => J_lo X ≤ j), ((Nat.choose L j : ℕ) : ℝ)) *
          (1 / 2 : ℝ) ^ L =
        (∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J_lo X), ((Nat.choose L j : ℕ) : ℝ)) *
          (1 / 2 : ℝ) ^ L := by
      have hf : (Finset.range (L + 1)).filter (fun j => ¬ (J_lo X ≤ j)) =
          (Finset.range (L + 1)).filter (fun j => j < J_lo X) := by
        ext j; simp only [Finset.mem_filter, not_le]
      rw [hf] at hpart
      have hmul := congrArg (fun x => x * (1 / 2 : ℝ) ^ L) hpart
      rw [add_mul, hsum_all] at hmul
      linarith only [hmul]
    rw [hdiff_eq]
    -- Pre-compute `J_lo X ≤ L` cleanly before symmetry!
    have hA_posR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    have hk_ge : (4 * (v : ℝ) + 8) / δ ≤ (k X : ℝ) := by
      have h1 := Nat.le_ceil ((4 * (v : ℝ) + 8) / δ)
      have h2 : (⌈(4 * (v : ℝ) + 8) / δ⌉₊ : ℝ) ≤ (k X : ℝ) := by
        exact_mod_cast (show ⌈(4 * (v : ℝ) + 8) / δ⌉₊ ≤ k X by
          have := le_trans (le_max_right _ _) hkbig; omega)
      linarith only [h1, h2]
    have hδk : 4 * (v : ℝ) + 8 ≤ δ * (k X : ℝ) := by
      have h1 := (div_le_iff₀ hδ0).mp hk_ge; linarith only [h1]
    have hL_eq : (L : ℝ) = (k X : ℝ) - (v : ℝ) := by
      have hnat : L + v = k X := by omega
      have hreal : (L : ℝ) + (v : ℝ) = (k X : ℝ) := by exact_mod_cast hnat
      linarith only [hreal]
    have hJlo_le_L : (J_lo X : ℝ) ≤ (L : ℝ) := by nlinarith only [hJlo, hL_eq, hδk, hδ0]
    have hJlo_nat : J_lo X ≤ L := by exact_mod_cast hJlo_le_L
    -- Symmetry `j ↦ L - j` maps `{j < J_lo X}` into `{i ≤ L | (A + 1) * L < 2 * A * i}`!
    have hsymm : ∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J_lo X), ((Nat.choose L j : ℕ) : ℝ) ≤
        ∑ i ∈ (Finset.range (L + 1)).filter (fun i => (A + 1) * L < 2 * A * i), ((Nat.choose L i : ℕ) : ℝ) := by
      have hsub_sum : ∑ j ∈ (Finset.range (L + 1)).filter (fun j => j < J_lo X), ((Nat.choose L j : ℕ) : ℝ) =
          ∑ i ∈ (Finset.range (L + 1)).filter (fun i => L - J_lo X < i), ((Nat.choose L i : ℕ) : ℝ) := by
        refine Finset.sum_bij (fun j _ => L - j) ?_ ?_ ?_ ?_
        · intro j hj
          rcases Finset.mem_filter.mp hj with ⟨hr, hlt⟩
          have hjL : j ≤ L := by have := Finset.mem_range.mp hr; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro j₁ hj₁ j₂ hj₂ h
          have h1 : j₁ ≤ L := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1; omega
          have h2 : j₂ ≤ L := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1; omega
          omega
        · intro i hi
          rcases Finset.mem_filter.mp hi with ⟨hr, hgt⟩
          have hiL : i ≤ L := by have := Finset.mem_range.mp hr; omega
          exact ⟨L - i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
        · intro j hj
          have hjL : j ≤ L := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
          rw [Nat.choose_symm hjL]
      rw [hsub_sum]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hr, hgt⟩
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      have hi_gt : (L : ℝ) - (J_lo X : ℝ) < (i : ℝ) := by
        have hnat : L - J_lo X < i := hgt
        have h1 : ((L - J_lo X : ℕ) : ℝ) < (i : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub hJlo_nat] at h1
      have hA_ineq : 2 < δ * (A : ℝ) := by
        have h1 := (div_lt_iff₀ hA_posR).mp hA_bound
        linarith only [h1]
      have hreal_ineq : ((A + 1 : ℕ) : ℝ) * (L : ℝ) < 2 * (A : ℝ) * (i : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
        have h2 : ((1 + δ / 2) / 2) * (L : ℝ) < (i : ℝ) := by
          nlinarith only [hi_gt, hJlo, hL_eq, hδk, hδ0, hδ1]
        nlinarith only [h2, hA_ineq, hA_posR, hL_pos]
      exact_mod_cast hreal_ineq
    exact le_trans (mul_le_mul_of_nonneg_right hsymm (by positivity)) (hbinom_cheb L hL1)
  · -- Tail 2: `syrSumLaw (J_hi X) (v + S < k X) → 0`
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => syrSumLaw_nonneg _ _) ?_ hA2_div_zero
    filter_upwards [hk_top.eventually_ge_atTop (max (v + 2) (⌈(4 * (v : ℝ) + 8) / δ⌉₊ + 1)),
      hJ_hi] with X hkbig hJhi
    set L : ℕ := k X - v
    have hL1 : 1 ≤ L := by have := le_trans (le_max_left _ _) hkbig; omega
    have hJhi1 : 1 ≤ J_hi X := by
      have hk_pos : (2 : ℝ) ≤ (k X : ℝ) := by
        exact_mod_cast (show 2 ≤ k X by have := le_trans (le_max_left _ _) hkbig; omega)
      have hge1 : (1 : ℝ) ≤ (J_hi X : ℝ) := by nlinarith only [hJhi, hk_pos, hδ0]
      exact_mod_cast hge1
    have hmono_le : syrSumLaw (J_hi X) (fun S => v + S < k X) ≤ syrSumLaw (J_hi X) (fun S => S ≤ L) :=
      syrSumLaw_mono _ fun S hS => by omega
    rw [syrSumLaw_le_eq_binom_tail_ev hJhi1 L] at hmono_le
    refine le_trans hmono_le (le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hbinom_cheb L hL1))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hr, hge⟩
    refine Finset.mem_filter.mpr ⟨hr, ?_⟩
    have hA_posR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    have hA_ineq : 2 < δ * (A : ℝ) := by
      have h1 := (div_lt_iff₀ hA_posR).mp hA_bound; linarith only [h1]
    have hL_le_k : (L : ℝ) ≤ (k X : ℝ) := by exact_mod_cast Nat.sub_le (k X) v
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have hj_ge : ((1 + δ) / 2) * (L : ℝ) ≤ (j : ℝ) := by
      have hjR : (J_hi X : ℝ) ≤ (j : ℝ) := by exact_mod_cast hge
      nlinarith only [hjR, hJhi, hL_le_k, hδ0]
    have hreal_ineq : ((A + 1 : ℕ) : ℝ) * (L : ℝ) < 2 * (A : ℝ) * (j : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith only [hj_ge, hA_ineq, hA_posR, hL_pos]
    exact_mod_cast hreal_ineq

/-- **Compressed-Horizon Syracuse-Count Concentration (`4.82×` Past Terras)**:
for `0 < c < 2 / log(4/3)`, `k_X → ∞`, `k_X ≤ ⌊c log X⌋₊`, and tiny `δ > 0` with `(1 + δ) * c / 2 < 1 / log(4/3)`:
`probIcc X (fun n => twoVal n + (syracuseVals J_lo (stripTwos n)).sum ≤ k X ∧ k X ≤ twoVal n + (syracuseVals J_hi (stripTwos n)).sum) → 1`. -/
private lemma comp_horizon_syr_sandwich_ev
    {c δ : ℝ} (hc0 : 0 < c) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hc_hi : (1 + δ) * (c / 2) < 1 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    let J_lo : ℕ → ℕ := fun X => ⌊((1 - δ) / 2) * (k X : ℝ)⌋₊
    let J_hi : ℕ → ℕ := fun X => ⌈((1 + δ) / 2) * (k X : ℝ)⌉₊
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        twoVal n + (syracuseVals (J_lo X) (stripTwos n)).sum ≤ k X ∧
        k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum))
      Filter.atTop (nhds 1) := by
  intro J_lo J_hi
  set c_syr : ℝ := ((1 + δ) * (c / 2) + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc_syr_gt : (1 + δ) * (c / 2) < c_syr := by dsimp only [c_syr]; linarith only [hc_hi]
  have hc_syr_pos : 0 < c_syr := by
    have : 0 < (1 + δ) * (c / 2) := by positivity
    linarith only [this, hc_syr_gt]
  have hc_syr_lt : c_syr < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_syr]; linarith only [hc_hi]
  obtain ⟨K_tv, hK_tv_pos, htv⟩ := tv_fixed_horizon_odd_Icc 1 le_rfl hc_syr_pos hc_syr_lt
  have hJ_lo_le : ∀ X : ℕ, (J_lo X : ℝ) ≤ ((1 - δ) / 2) * (k X : ℝ) := fun X =>
    Nat.floor_le (mul_nonneg (by linarith only [hδ1]) (Nat.cast_nonneg _))
  have hJ_hi_ge : ∀ X : ℕ, ((1 + δ) / 2) * (k X : ℝ) ≤ (J_hi X : ℝ) := fun X => Nat.le_ceil _
  have hJ_lo_pos : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ J_lo X := by
    filter_upwards [hk_top.eventually_ge_atTop (⌈4 / (1 - δ)⌉₊ + 1)] with X hX
    have h1 : 4 / (1 - δ) ≤ (k X : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 / (1 - δ)⌉₊ ≤ k X by omega))
    have h1md : 0 < 1 - δ := by linarith only [hδ1]
    have h2 : 4 ≤ (1 - δ) * (k X : ℝ) := by have := (div_le_iff₀ h1md).mp h1; linarith only [this]
    exact Nat.le_floor (by rw [Nat.cast_one]; linarith only [h2])
  -- Show on each fixed `v`, `probOddIcc (X / 2^v) (v + S_{J_lo} ≤ k X ∧ k X ≤ v + S_{J_hi}) → 1`!
  have hodd_lim : ∀ v : ℕ,
      Filter.Tendsto
        (fun X : ℕ => probOddIcc (X / 2 ^ v) (fun N =>
          v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum))
        Filter.atTop (nhds 1) := by
    intro v
    obtain ⟨htail_lo, htail_hi⟩ := syrSumLaw_tail_concentration_ev hδ0 (by linarith only [hδ1])
      hk_top (Filter.Eventually.of_forall hJ_lo_le) hJ_lo_pos (Filter.Eventually.of_forall hJ_hi_ge) v
    -- Eventually `J_lo X ≤ J_hi X ≤ ⌊c_syr * log (X / 2^v)⌋₊`!
    have hhor_div : ∀ᶠ X : ℕ in Filter.atTop,
        2 ≤ X / 2 ^ v ∧ J_lo X ≤ ⌊c_syr * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ ∧
        J_hi X ≤ ⌊c_syr * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
      have hgap_pos : 0 < c_syr - (1 + δ) * (c / 2) := by linarith only [hc_syr_gt]
      have hdiv_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop (max (2 ^ (v + 2)) 10), hk_hor,
        hdiv_top.eventually_ge_atTop ((c_syr * Real.log ((2 ^ (v + 1) : ℕ) : ℝ) + 4) / (c_syr - (1 + δ) * (c / 2)))] with
        X hX hhor hlogbig
      have h2v2 : 2 ^ (v + 2) ≤ X := le_trans (le_max_left _ _) hX
      have hdiv2 : 2 ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by
        rw [pow_succ, pow_succ] at h2v2; omega)
      have hlog_div_ge : Real.log (X : ℝ) - Real.log ((2 ^ (v + 1) : ℕ) : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
        have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        have h2pos : (0 : ℝ) < ((2 ^ (v + 1) : ℕ) : ℝ) := by positivity
        rw [← Real.log_div (ne_of_gt hXpos) (ne_of_gt h2pos)]
        refine Real.log_le_log (by positivity) ?_
        rw [div_le_iff₀ h2pos]
        have hnat : X ≤ (X / 2 ^ v) * 2 ^ (v + 1) := by
          have h1 := Nat.div_add_mod X (2 ^ v)
          have h2 := Nat.mod_lt X (Nat.two_pow_pos v)
          have h3 : 1 ≤ X / 2 ^ v := by omega
          rw [pow_succ]; nlinarith
        exact_mod_cast hnat
      have hk_real : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (by exact_mod_cast hhor) (Nat.floor_le (by
          have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
          positivity))
      have hJhi_real : (J_hi X : ℝ) ≤ ((1 + δ) / 2) * (k X : ℝ) + 1 := by
        have h1 := Nat.ceil_lt_add_one (show 0 ≤ ((1 + δ) / 2) * (k X : ℝ) by positivity)
        dsimp only [J_hi]; linarith only [h1]
      have hmul_gap : c_syr * Real.log ((2 ^ (v + 1) : ℕ) : ℝ) + 4 ≤
          (c_syr - (1 + δ) * (c / 2)) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hgap_pos).mp hlogbig; linarith only [this]
      have hJhi_le_rhs : (J_hi X : ℝ) ≤ c_syr * Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
        have h1 : ((1 + δ) / 2) * (k X : ℝ) ≤ (1 + δ) * (c / 2) * Real.log (X : ℝ) := by
          nlinarith only [hk_real, hδ0]
        nlinarith only [hJhi_real, h1, hlog_div_ge, hmul_gap, hc_syr_pos]
      have hJlo_le_Jhi : J_lo X ≤ J_hi X := by
        have h1 := hJ_lo_le X; have h2 := hJ_hi_ge X
        have h3 : (J_lo X : ℝ) ≤ (J_hi X : ℝ) := by nlinarith only [h1, h2, hδ0]
        exact_mod_cast h3
      exact ⟨hdiv2, le_trans hJlo_le_Jhi (Nat.le_floor hJhi_le_rhs), Nat.le_floor hJhi_le_rhs⟩
    have htv_err0 : Filter.Tendsto
        (fun X : ℕ => K_tv * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      have hdiv_top : Filter.Tendsto (fun X : ℕ => ((X / 2 ^ v : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨(⌈b⌉₊ + 1) * 2 ^ v, fun X hX => ?_⟩
        have h1 : ⌈b⌉₊ + 1 ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr hX
        exact le_trans (Nat.le_ceil b) (by exact_mod_cast (show ⌈b⌉₊ ≤ X / 2 ^ v by omega))
      have ht : Filter.Tendsto (fun X : ℕ => (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(1 : ℝ)))
          Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop one_pos).comp (Real.tendsto_log_atTop.comp hdiv_top)
      simpa only [mul_zero] using ht.const_mul K_tv
    have hfail_zero : Filter.Tendsto
        (fun X : ℕ => 1 - probOddIcc (X / 2 ^ v) (fun N =>
          v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum))
        Filter.atTop (nhds 0) := by
      have hbound_top : Filter.Tendsto
          (fun X : ℕ => (syrSumLaw (J_lo X) (fun S => k X < v + S) +
              K_tv * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(1 : ℝ))) +
            (syrSumLaw (J_hi X) (fun S => v + S < k X) +
              K_tv * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(1 : ℝ))))
          Filter.atTop (nhds 0) := by
        simpa only [add_zero] using (htail_lo.add htv_err0).add (htail_hi.add htv_err0)
      refine squeeze_zero' (Filter.Eventually.of_forall fun X => by
        have hle1 := probOddIcc_le_one (X / 2 ^ v)
          (fun N => v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)
        linarith only [hle1]) ?_ hbound_top
      filter_upwards [hhor_div] with X ⟨hdiv2, hlo_hor, hhi_hor⟩
      have htv1 := htv hdiv2 hlo_hor (fun S => k X < v + S)
      have htv2 := htv hdiv2 hhi_hor (fun S => v + S < k X)
      have hunion : 1 - probOddIcc (X / 2 ^ v) (fun N =>
            v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum) ≤
          probOddIcc (X / 2 ^ v) (fun N => k X < v + (syracuseVals (J_lo X) N).sum) +
          probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals (J_hi X) N).sum < k X) := by
        unfold probOddIcc
        have hΩ_pos : 0 < (oddIcc (X / 2 ^ v)).card := by rw [oddIcc_card_eq]; omega
        have hΩ_posR : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr hΩ_pos
        have hadd := Finset.card_filter_add_card_filter_not (s := oddIcc (X / 2 ^ v))
          (fun N => v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)
        have hsub : (oddIcc (X / 2 ^ v)).filter (fun N => ¬ (v + (syracuseVals (J_lo X) N).sum ≤ k X ∧
              k X ≤ v + (syracuseVals (J_hi X) N).sum)) ⊆
            ((oddIcc (X / 2 ^ v)).filter (fun N => k X < v + (syracuseVals (J_lo X) N).sum)) ∪
            ((oddIcc (X / 2 ^ v)).filter (fun N => v + (syracuseVals (J_hi X) N).sum < k X)) := by
          intro N hN
          rcases Finset.mem_filter.mp hN with ⟨hI, hnot⟩
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          by_cases h1 : v + (syracuseVals (J_lo X) N).sum ≤ k X
          · right; exact ⟨hI, by omega⟩
          · left; exact ⟨hI, by omega⟩
        have hcard_le := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        have hnat : (oddIcc (X / 2 ^ v)).card ≤
            ((oddIcc (X / 2 ^ v)).filter (fun N =>
              v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)).card +
            ((oddIcc (X / 2 ^ v)).filter (fun N => k X < v + (syracuseVals (J_lo X) N).sum)).card +
            ((oddIcc (X / 2 ^ v)).filter (fun N => v + (syracuseVals (J_hi X) N).sum < k X)).card := by omega
        have hreal : ((oddIcc (X / 2 ^ v)).card : ℝ) ≤
            (((oddIcc (X / 2 ^ v)).filter (fun N =>
              v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)).card : ℝ) +
            (((oddIcc (X / 2 ^ v)).filter (fun N => k X < v + (syracuseVals (J_lo X) N).sum)).card : ℝ) +
            (((oddIcc (X / 2 ^ v)).filter (fun N => v + (syracuseVals (J_hi X) N).sum < k X)).card : ℝ) := by
          exact_mod_cast hnat
        have hdiv := div_le_div_of_nonneg_right hreal (le_of_lt hΩ_posR)
        rw [div_self (ne_of_gt hΩ_posR), add_div, add_div] at hdiv
        have hce : ∀ (R : ℕ → Prop) (inst1 inst2 : DecidablePred R),
            ((@Finset.filter ℕ R inst1 (oddIcc (X / 2 ^ v))).card : ℝ) =
            ((@Finset.filter ℕ R inst2 (oddIcc (X / 2 ^ v))).card : ℝ) := fun R inst1 inst2 =>
          congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))
        rw [hce _ _ inferInstance, hce (fun N => k X < v + (syracuseVals (J_lo X) N).sum) _ inferInstance,
            hce (fun N => v + (syracuseVals (J_hi X) N).sum < k X) _ inferInstance]
        linarith only [hdiv]
      have hb1 := (abs_le.mp htv1).2
      have hb2 := (abs_le.mp htv2).2
      rw [Nat.cast_one] at hb1 hb2
      linarith only [hunion, hb1, hb2]
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail_zero
    simp only [sub_zero] at h1
    exact h1.congr fun X => by ring
  -- Lift from `oddIcc (X / 2^v)` to `[1, X]` by summing shells `v < V`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow0 : Filter.Tendsto (fun V : ℕ => 1 / (2 : ℝ) ^ V) Filter.atTop (nhds 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  have hV_bd : 1 / (2 : ℝ) ^ V < ε / 2 := hV V le_rfl
  have hfin : ∀ᶠ X : ℕ in Filter.atTop, ∀ v ∈ Finset.range V,
      1 - ε / 2 ≤ probOddIcc (X / 2 ^ v) (fun N =>
        v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum) := by
    rw [Filter.eventually_all_finset]
    intro v _
    filter_upwards [(hodd_lim v).eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith only [hε]))] with X hX
    exact le_of_lt hX
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop (max 1 (2 ^ V))).and hfin)
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hXbig, hfv⟩ := hX₀ X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXbig
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  -- Decompose `[1, X]` by `twoVal n = v`: sum lower bounds for `v < V`!
  set P : ℕ → Prop := fun n =>
    twoVal n + (syracuseVals (J_lo X) (stripTwos n)).sum ≤ k X ∧
    k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum
  have hsum_shells :
      (∑ v ∈ Finset.range V,
        (((oddIcc (X / 2 ^ v)).filter (fun N =>
          v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)).card : ℝ)) ≤
      (((Finset.Icc 1 X).filter P).card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range V) : Set ℕ) (fun v =>
        ((oddIcc (X / 2 ^ v)).filter (fun N =>
          v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)).image
          (fun N => 2 ^ v * N)) := by
      intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      rcases Finset.mem_image.mp hn₁ with ⟨N₁, hN₁, rfl⟩
      rcases Finset.mem_image.mp hn₂ with ⟨N₂, hN₂, heq⟩
      have hN₁_odd : Odd N₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hN₁).1).2
      have hN₂_odd : Odd N₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hN₂).1).2
      have hv1 : twoVal (2 ^ v₁ * N₁) = v₁ := by
        rw [twoVal_eq_factorization, Nat.factorization_mul (by positivity) (by rcases hN₁_odd with ⟨m, rfl⟩; omega),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        have h0 : N₁.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by rcases hN₁_odd with ⟨m, rfl⟩; omega)
        omega
      have hv2 : twoVal (2 ^ v₂ * N₂) = v₂ := by
        rw [twoVal_eq_factorization, Nat.factorization_mul (by positivity) (by rcases hN₂_odd with ⟨m, rfl⟩; omega),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        have h0 : N₂.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by rcases hN₂_odd with ⟨m, rfl⟩; omega)
        omega
      exact hne (by rw [← hv1, ← hv2, heq])
    have hsub : (Finset.range V).biUnion (fun v =>
        ((oddIcc (X / 2 ^ v)).filter (fun N =>
          v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)).image
          (fun N => 2 ^ v * N)) ⊆ (Finset.Icc 1 X).filter P := by
      intro n hn
      rcases Finset.mem_biUnion.mp hn with ⟨v, _, hn'⟩
      rcases Finset.mem_image.mp hn' with ⟨N, hN, rfl⟩
      rcases Finset.mem_filter.mp hN with ⟨hN_oddIcc, hN_cond⟩
      rcases Finset.mem_filter.mp hN_oddIcc with ⟨hN_Icc, hN_odd⟩
      rcases Finset.mem_Icc.mp hN_Icc with ⟨hN1, hNle⟩
      have h2v_pos : 0 < 2 ^ v := Nat.two_pow_pos v
      have hn_le_X : 2 ^ v * N ≤ X := le_trans (Nat.mul_le_mul_left _ hNle) (Nat.mul_div_le X (2 ^ v))
      have hv_eq : twoVal (2 ^ v * N) = v := by
        rw [twoVal_eq_factorization, Nat.factorization_mul (by omega) (by omega),
          Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        have h0 : N.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by rcases hN_odd with ⟨m, rfl⟩; omega)
        omega
      have hs_eq : stripTwos (2 ^ v * N) = N := by
        rw [stripTwos_eq_div, hv_eq, Nat.mul_div_cancel_left N h2v_pos]
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos h2v_pos hN1, hn_le_X⟩, ?_⟩
      dsimp only [P]; rwa [hv_eq, hs_eq]
    have hcard_bi : ((Finset.range V).biUnion (fun v =>
        ((oddIcc (X / 2 ^ v)).filter (fun N =>
          v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)).image
          (fun N => 2 ^ v * N))).card =
        ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).filter (fun N =>
          v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)).card := by
      rw [Finset.card_biUnion hdisj]
      refine Finset.sum_congr rfl fun v _ => Finset.card_image_of_injective _ (mul_right_injective₀ (by positivity))
    exact_mod_cast (hcard_bi ▸ Finset.card_le_card hsub)
  have hsum_oddIcc : (X : ℝ) * (1 - 1 / (2 : ℝ) ^ V) ≤
      ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    -- Exact identity `∑_{v < V} oddIcc (X / 2^v).card = X - X / 2^V`!
    have hexact : ∀ m : ℕ, ∑ v ∈ Finset.range m, (oddIcc (X / 2 ^ v)).card = X - X / 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, oddIcc_card_eq]
        have hdiv : X / 2 ^ (m + 1) = (X / 2 ^ m) / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
        have hle : X / 2 ^ m ≤ X := Nat.div_le_self X _
        omega
    have h1 := hexact V
    have hsubR : (X : ℝ) - ((X / 2 ^ V : ℕ) : ℝ) = ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      have hle : X / 2 ^ V ≤ X := Nat.div_le_self X _
      rw [← Nat.cast_sub hle, ← h1]; push_cast; rfl
    have hdiv_le : ((X / 2 ^ V : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ V := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ V)]
      exact_mod_cast Nat.div_mul_le_self X (2 ^ V)
    have hrew : (X : ℝ) * (1 - 1 / (2 : ℝ) ^ V) = (X : ℝ) - (X : ℝ) / (2 : ℝ) ^ V := by ring
    rw [← hsubR, hrew]; linarith only [hdiv_le]
  have hprob_ge : (1 - ε / 2) * (1 - 1 / (2 : ℝ) ^ V) ≤ probIcc X P := by
    have h1 : (1 - ε / 2) * ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) ≤
        ∑ v ∈ Finset.range V, (((oddIcc (X / 2 ^ v)).filter (fun N =>
          v + (syracuseVals (J_lo X) N).sum ≤ k X ∧ k X ≤ v + (syracuseVals (J_hi X) N).sum)).card : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hbd := hfv v hv
      unfold probOddIcc at hbd
      have h2v : 2 ^ V ≤ X := le_trans (le_max_right _ _) hXbig
      have hΩ_pos : 0 < (oddIcc (X / 2 ^ v)).card := by
        rw [oddIcc_card_eq]
        have hvlt : v < V := Finset.mem_range.mp hv
        have hpow_le : 2 ^ v ≤ 2 ^ V := Nat.pow_le_pow_right (by omega) (le_of_lt hvlt)
        have : 1 ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by omega)
        omega
      have hΩ_posR : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr hΩ_pos
      have hmul := (le_div_iff₀ hΩ_posR).mp hbd
      convert hmul using 1
      exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))
    have hprob_eq : probIcc X P = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
      unfold probIcc; congr 1
      exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
    rw [hprob_eq, le_div_iff₀ hX_pos]
    by_cases hε2 : ε / 2 ≤ 1
    · calc (1 - ε / 2) * (1 - 1 / (2 : ℝ) ^ V) * (X : ℝ)
          = (1 - ε / 2) * ((X : ℝ) * (1 - 1 / (2 : ℝ) ^ V)) := by ring
        _ ≤ (1 - ε / 2) * ∑ v ∈ Finset.range V, ((oddIcc (X / 2 ^ v)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_oddIcc (by linarith only [hε2])
        _ ≤ (((Finset.Icc 1 X).filter P).card : ℝ) := le_trans h1 hsum_shells
    · have hneg : (1 - ε / 2) * (1 - 1 / (2 : ℝ) ^ V) * (X : ℝ) ≤ 0 := by
        have h1m : 0 ≤ 1 - 1 / (2 : ℝ) ^ V := by
          have : 1 / (2 : ℝ) ^ V ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)
          linarith only [this]
        have h1m_neg : 1 - ε / 2 ≤ 0 := by linarith only [hε2]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1m_neg h1m) (le_of_lt hX_pos)
      exact le_trans hneg (by positivity)
  have hle1 : probIcc X P ≤ 1 := probIcc_le_one_ev hX1 P
  rw [Real.dist_eq, abs_lt]
  have hpow_nn : 0 ≤ 1 / (2 : ℝ) ^ V := by positivity
  constructor <;> nlinarith only [hprob_ge, hle1, hV_bd, hpow_nn, hε]

/-- Exact action of `compIter` on multiples of powers of `2`. -/
private lemma compIter_two_pow_mul_ev (a m : ℕ) : ∀ r ≤ a, compIter r (2 ^ a * m) = 2 ^ (a - r) * m := by
  intro r
  induction r with
  | zero => intro _; simp [compIter_zero]
  | succ r ih =>
    intro hr
    rw [compIter_succ', ih (by omega)]
    have hev : (2 ^ (a - r) * m) % 2 = 0 := by
      have h1 : 2 ^ (a - r) = 2 * 2 ^ (a - r - 1) := by
        conv_lhs => rw [show a - r = (a - r - 1) + 1 by omega, pow_succ']
      rw [h1, mul_assoc]; omega
    rw [compStep_even hev]
    have h1 : 2 ^ (a - r) * m = 2 * (2 ^ (a - (r + 1)) * m) := by
      have h2 : 2 ^ (a - r) = 2 * 2 ^ (a - (r + 1)) := by
        conv_lhs => rw [show a - r = (a - (r + 1)) + 1 by omega, pow_succ']
      rw [h2, mul_assoc]
    rw [h1, Nat.mul_div_cancel_left _ (by norm_num)]

/-- Exact compressed-Collatz structure within one Syracuse epoch `j`:
at `S_j`, `compIter` is `syracuseIter j N` (odd); for `1 ≤ r < a_j`, `compIter (S_j + r) N` is
`2^(a_j - r) * syracuseIter (j + 1) N` (even and `≥ syracuseIter (j + 1) N`). -/
private lemma compIter_syracuse_epoch_ev {N : ℕ} (hodd : N % 2 = 1) (j : ℕ) :
    compIter (syracuseVals j N).sum N = syracuseIter j N ∧
    compIter (syracuseVals j N).sum N % 2 = 1 ∧
    ∀ r, 1 ≤ r → r < syracuseVal (syracuseIter j N) →
      compIter ((syracuseVals j N).sum + r) N =
        2 ^ (syracuseVal (syracuseIter j N) - r) * syracuseIter (j + 1) N ∧
      compIter ((syracuseVals j N).sum + r) N % 2 = 0 := by
  have heq : compIter (syracuseVals j N).sum N = syracuseIter j N := compIter_syracuseVals_eq hodd j
  have hmod : syracuseIter j N % 2 = 1 := syracuseIter_mod_two hodd j
  refine ⟨heq, heq ▸ hmod, fun r hr1 hrlt => ?_⟩
  set M := syracuseIter j N
  set a := syracuseVal M
  have hfac : 2 ^ a * syracuseStep M = 3 * M + 1 := syracuseVal_mul_syracuseStep M
  have hstep : compStep M = 2 ^ (a - 1) * syracuseStep M := by
    rw [compStep_odd hmod, ← hfac]
    have h2 : 2 ^ a * syracuseStep M = 2 * (2 ^ (a - 1) * syracuseStep M) := by
      have h3 : 2 ^ a = 2 * 2 ^ (a - 1) := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
      rw [h3, mul_assoc]
    rw [h2, Nat.mul_div_cancel_left _ (by norm_num)]
  have hcomp_eq : compIter ((syracuseVals j N).sum + r) N = 2 ^ (a - r) * syracuseIter (j + 1) N := by
    rw [add_comm, compIter_add, heq, show r = (r - 1) + 1 by omega, compIter_succ, hstep,
      compIter_two_pow_mul_ev (a - 1) (syracuseStep M) (r - 1) (by omega), syracuseIter_succ']
    congr 2; omega
  refine ⟨hcomp_eq, ?_⟩
  rw [hcomp_eq]
  have h2 : 2 ^ (a - r) = 2 * 2 ^ (a - r - 1) := by
    conv_lhs => rw [show a - r = (a - r - 1) + 1 by omega, pow_succ']
  rw [h2, mul_assoc]; omega

/-- For any `n ≥ 1` and `t ≥ twoVal n`, decompose `t = twoVal n + (syracuseVals j (stripTwos n)).sum + r`
with `r < syracuseVal (syracuseIter j (stripTwos n))`, characterizing parity and orbit values. -/
private lemma compIter_decompose_ev {n : ℕ} (hn : 1 ≤ n) (t : ℕ) (ht : twoVal n ≤ t) :
    ∃ j r, r < syracuseVal (syracuseIter j (stripTwos n)) ∧
      t = twoVal n + (syracuseVals j (stripTwos n)).sum + r ∧
      (compIter t n % 2 = 1 ↔ r = 0) ∧
      (r = 0 → compIter t n = syracuseIter j (stripTwos n)) ∧
      (1 ≤ r → syracuseIter (j + 1) (stripTwos n) ≤ compIter t n) := by
  set v := twoVal n
  set N := stripTwos n
  have hN_odd : N % 2 = 1 := stripTwos_mod_two (by omega)
  have hv_comp : compIter v n = N := by
    have hmul : 2 ^ v * N = n := twoVal_mul_stripTwos n
    rw [← hmul, compIter_two_pow_mul_ev v N v le_rfl, Nat.sub_self, pow_zero, one_mul]
  have hsum_ge : ∀ i : ℕ, i ≤ (syracuseVals i N).sum := by
    intro i; induction i with
    | zero => simp [syracuseVals]
    | succ i ih =>
      rw [syracuseVals_sum_succ]
      have hpos : 1 ≤ syracuseVal (syracuseIter i N) := syracuseVal_pos (syracuseIter_mod_two hN_odd i)
      omega
  set S_set := (Finset.range (t + 1)).filter (fun i => v + (syracuseVals i N).sum ≤ t)
  have hS_ne : S_set.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    simp [syracuseVals]; exact ht⟩⟩
  set j := S_set.max' hS_ne
  have hj_mem := Finset.mem_filter.mp (Finset.max'_mem S_set hS_ne)
  have hj_le : v + (syracuseVals j N).sum ≤ t := hj_mem.2
  have hj_next : t < v + (syracuseVals (j + 1) N).sum := by
    by_contra hle
    have hj1_le_t : j + 1 ≤ t := by have := hsum_ge (j + 1); omega
    have hmem1 : j + 1 ∈ S_set := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    have hmax := Finset.le_max' S_set (j + 1) hmem1
    omega
  rw [syracuseVals_sum_succ] at hj_next
  set r := t - (v + (syracuseVals j N).sum)
  have hr_lt : r < syracuseVal (syracuseIter j N) := by omega
  have ht_eq : t = v + (syracuseVals j N).sum + r := by omega
  have hcomp_t : compIter t n = compIter ((syracuseVals j N).sum + r) N := by
    rw [show t = ((syracuseVals j N).sum + r) + v by omega, compIter_add, hv_comp]
  obtain ⟨heq0, hmod0, hmid⟩ := compIter_syracuse_epoch_ev hN_odd j
  refine ⟨j, r, hr_lt, ht_eq, ?_, ?_, ?_⟩
  · constructor
    · intro hodd_t
      by_contra hr0
      have h1 := (hmid r (by omega) hr_lt).2
      rw [hcomp_t] at hodd_t; omega
    · intro hr0; rw [hcomp_t, hr0, add_zero]; exact hmod0
  · intro hr0; rw [hcomp_t, hr0, add_zero]; exact heq0
  · intro hr1
    rw [hcomp_t, (hmid r hr1 hr_lt).1]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

/-- Exact minimum-orbit transfer: for `n ≥ 1` and every `t ≤ twoVal n + (syracuseVals J (stripTwos n)).sum`,
there exists `j ≤ J` with `syracuseIter j (stripTwos n) ≤ compIter t n`. -/
private lemma syracuseIter_min_le_compIter_ev {n J t : ℕ} (hn : 1 ≤ n)
    (ht : t ≤ twoVal n + (syracuseVals J (stripTwos n)).sum) :
    ∃ j ≤ J, syracuseIter j (stripTwos n) ≤ compIter t n := by
  set v := twoVal n
  set N := stripTwos n
  have hN_odd : N % 2 = 1 := stripTwos_mod_two (by omega)
  have hsum_strict : ∀ a b : ℕ, a < b → (syracuseVals a N).sum < (syracuseVals b N).sum := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b by omega)
    clear hab
    induction d with
    | zero =>
      rw [add_zero, syracuseVals_sum_succ]
      have h1 := syracuseVal_pos (syracuseIter_mod_two hN_odd a); omega
    | succ d ih =>
      rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega, syracuseVals_sum_succ]
      have h1 := syracuseVal_pos (syracuseIter_mod_two hN_odd (a + 1 + d)); omega
  by_cases htv : t < v
  · refine ⟨0, Nat.zero_le J, ?_⟩
    rw [syracuseIter_zero]
    have hmul : 2 ^ v * N = n := twoVal_mul_stripTwos n
    rw [← hmul, compIter_two_pow_mul_ev v N t (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  · obtain ⟨j, r, _, ht_eq, _, hr0, hr1⟩ := compIter_decompose_ev hn t (by omega)
    change t = v + (syracuseVals j N).sum + r at ht_eq
    have hj_le_J : j ≤ J := by
      by_contra hgt
      have hlt := hsum_strict J j (by omega)
      omega
    by_cases hr_zero : r = 0
    · exact ⟨j, hj_le_J, le_of_eq (hr0 hr_zero).symm⟩
    · have hj_lt_J : j < J := by
        by_contra hge
        have hjeq : j = J := by omega
        subst hjeq; omega
      exact ⟨j + 1, by omega, hr1 (by omega)⟩

/-- Deterministic two-sided sandwich for `compMaxEvenRun` vs `syrMaxVal`. -/
private lemma compHasEvenRun_syr_sandwich_ev {n k m J_lo J_hi : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hv : twoVal n < m)
    (hlo : twoVal n + (syracuseVals J_lo (stripTwos n)).sum ≤ k)
    (hhi : k ≤ twoVal n + (syracuseVals J_hi (stripTwos n)).sum) :
    (syrMaxVal J_hi (stripTwos n) ≤ m → compMaxEvenRun k n < m) ∧
    (compMaxEvenRun k n < m → syrMaxVal J_lo (stripTwos n) ≤ m) := by
  set v := twoVal n
  set N := stripTwos n
  have hN_odd : N % 2 = 1 := stripTwos_mod_two (by omega)
  have hsum_strict : ∀ a b : ℕ, a < b → (syracuseVals a N).sum < (syracuseVals b N).sum := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b by omega)
    clear hab
    induction d with
    | zero =>
      rw [add_zero, syracuseVals_sum_succ]
      have h1 := syracuseVal_pos (syracuseIter_mod_two hN_odd a); omega
    | succ d ih =>
      rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega, syracuseVals_sum_succ]
      have h1 := syracuseVal_pos (syracuseIter_mod_two hN_odd (a + 1 + d)); omega
  have hv_comp : compIter v n = N := by
    have hmul : 2 ^ v * N = n := twoVal_mul_stripTwos n
    rw [← hmul, compIter_two_pow_mul_ev v N v le_rfl, Nat.sub_self, pow_zero, one_mul]
  constructor
  · intro hmax
    rw [compMaxEvenRun_lt_iff]
    intro ⟨t, htk, hall⟩
    -- Since `v < m` and `compIter v n = N` is odd, we must have `v < t`!
    have hvt : v < t := by
      by_contra hle
      have hv_in : v - t < m := by omega
      have h1 := hall (v - t) hv_in
      rw [show t + (v - t) = v by omega, hv_comp] at h1
      omega
    obtain ⟨j, r, hrlt, ht_eq, hpar, _, _⟩ := compIter_decompose_ev hn t (by omega)
    change t = v + (syracuseVals j N).sum + r at ht_eq
    change r < syracuseVal (syracuseIter j N) at hrlt
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have h0 : r = 0 := by omega
      have hodd_t := hpar.mpr h0
      have hev_t := hall 0 (by omega)
      rw [add_zero] at hev_t; omega
    have hj_lt : j < J_hi := by
      by_contra hge
      have hle_sum : (syracuseVals J_hi N).sum ≤ (syracuseVals j N).sum := by
        rcases eq_or_lt_of_le (show J_hi ≤ j by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hsum_strict J_hi j hlt)
      omega
    -- Cannot reach `v + S_{j+1}` inside `[t, t + m)` because `compIter (v + S_{j+1}) n` is odd!
    have htm_le : t + m ≤ v + (syracuseVals (j + 1) N).sum := by
      have hs1 : (syracuseVals (j + 1) N).sum = (syracuseVals j N).sum + syracuseVal (syracuseIter j N) :=
        syracuseVals_sum_succ j N
      by_contra hgt
      have hstep_in : v + (syracuseVals (j + 1) N).sum - t < m := by omega
      have hev := hall (v + (syracuseVals (j + 1) N).sum - t) hstep_in
      rw [show t + (v + (syracuseVals (j + 1) N).sum - t) = (syracuseVals (j + 1) N).sum + v by omega,
        compIter_add, hv_comp, (compIter_syracuse_epoch_ev hN_odd (j + 1)).1] at hev
      have hodd := syracuseIter_mod_two hN_odd (j + 1)
      omega
    rw [syracuseVals_sum_succ] at htm_le
    have ha_le : syracuseVal (syracuseIter j N) ≤ m := (syrMaxVal_le_iff J_hi m N).mp hmax j hj_lt
    omega
  · intro heven
    rw [compMaxEvenRun_lt_iff] at heven
    rw [syrMaxVal_le_iff]
    intro j hj
    by_contra hgt
    refine heven ⟨v + (syracuseVals j N).sum + 1, ?_, ?_⟩
    · have hj1 : j + 1 ≤ J_lo := by omega
      have hsum_le : (syracuseVals (j + 1) N).sum ≤ (syracuseVals J_lo N).sum := by
        rcases eq_or_lt_of_le hj1 with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hsum_strict (j + 1) J_lo hlt)
      rw [syracuseVals_sum_succ] at hsum_le
      omega
    · intro r hr
      rw [show v + (syracuseVals j N).sum + 1 + r = ((syracuseVals j N).sum + (1 + r)) + v by omega,
        compIter_add, hv_comp]
      exact (compIter_syracuse_epoch_ev hN_odd j).2.2 (1 + r) (by omega) (by omega) |>.2

/-- Deterministic two-sided sandwich for `compMaxOddRun` vs `hasSyrPat (m - 1) 2`. -/
private lemma compHasOddRun_syr_sandwich_ev {n k m J_lo J_lo_s J_hi : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m)
    (hshift : J_lo_s + m + 1 ≤ J_lo)
    (hlo : twoVal n + (syracuseVals J_lo (stripTwos n)).sum ≤ k)
    (hhi : k ≤ twoVal n + (syracuseVals J_hi (stripTwos n)).sum) :
    ((compParityVec m (stripTwos n) ≠ fun _ => true) →
      (∀ j < J_hi, ¬ hasSyrPat (m - 1) 2 (syracuseVals m (syracuseIter j (stripTwos n)))) →
      compMaxOddRun k n < m) ∧
    (compMaxOddRun k n < m →
      ∀ j < J_lo_s, ¬ hasSyrPat (m - 1) 2 (syracuseVals m (syracuseIter j (stripTwos n)))) := by
  set v := twoVal n
  set N := stripTwos n
  have hN_odd : N % 2 = 1 := stripTwos_mod_two (by omega)
  have hsum_strict : ∀ a b : ℕ, a < b → (syracuseVals a N).sum < (syracuseVals b N).sum := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ b by omega)
    clear hab
    induction d with
    | zero =>
      rw [add_zero, syracuseVals_sum_succ]
      have h1 := syracuseVal_pos (syracuseIter_mod_two hN_odd a); omega
    | succ d ih =>
      rw [show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega, syracuseVals_sum_succ]
      have h1 := syracuseVal_pos (syracuseIter_mod_two hN_odd (a + 1 + d)); omega
  have hv_comp : compIter v n = N := by
    have hmul : 2 ^ v * N = n := twoVal_mul_stripTwos n
    rw [← hmul, compIter_two_pow_mul_ev v N v le_rfl, Nat.sub_self, pow_zero, one_mul]
  -- Helper characterization of `hasSyrPat (m - 1) 2 (syracuseVals m M)`!
  have hpat_iff : ∀ M : ℕ,
      hasSyrPat (m - 1) 2 (syracuseVals m M) ↔
        2 ≤ syracuseVal M ∧ ∀ i < m - 1, syracuseVal (syracuseIter (i + 1) M) = 1 := by
    intro M
    unfold hasSyrPat
    have hlen : (syracuseVals m M).length = m := syracuseVals_length m M
    have hm_eq : m - 1 + 1 = m := by omega
    have hcons : syracuseVals m M = syracuseVal M :: syracuseVals (m - 1) (syracuseStep M) := by
      conv_lhs => rw [← hm_eq]; unfold syracuseVals; rfl
    rw [hlen, hm_eq, hcons, List.headD_cons, List.tail_cons]
    simp only [true_and]
    constructor
    · intro ⟨h2, hrep⟩
      refine ⟨h2, fun i hi => ?_⟩
      have hget := congrArg (fun l => l[i]?) hrep
      rw [List.getElem?_eq_getElem (by rw [syracuseVals_length]; exact hi),
          List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hi),
          List.getElem_replicate, syracuseVals_getElem_ev (m - 1) i (syracuseStep M) hi] at hget
      have hval := Option.some.inj hget
      rwa [← syracuseIter_succ] at hval
    · intro ⟨h2, hall⟩
      refine ⟨h2, ?_⟩
      refine List.ext_getElem (by rw [syracuseVals_length, List.length_replicate]) fun i hi₁ hi₂ => ?_
      have hi : i < m - 1 := by rw [List.length_replicate] at hi₂; exact hi₂
      rw [syracuseVals_getElem_ev (m - 1) i (syracuseStep M) hi, List.getElem_replicate, ← syracuseIter_succ]
      exact hall i hi
  constructor
  · intro hnot_all hno_pat
    rw [compMaxOddRun_lt_iff]
    intro ⟨t, htk, hall⟩
    have htv : v ≤ t := by
      by_contra hlt
      have hmul : 2 ^ v * N = n := twoVal_mul_stripTwos n
      have hev : compIter t n % 2 = 0 := by
        rw [← hmul, compIter_two_pow_mul_ev v N t (by omega)]
        have h2 : 2 ^ (v - t) = 2 * 2 ^ (v - t - 1) := by
          conv_lhs => rw [show v - t = (v - t - 1) + 1 by omega, pow_succ']
        rw [h2, mul_assoc]; omega
      have h0 := hall 0 (by omega); rw [add_zero] at h0; omega
    obtain ⟨j₀, r₀, _, ht_eq, hpar, _, _⟩ := compIter_decompose_ev hn t htv
    change t = v + (syracuseVals j₀ N).sum + r₀ at ht_eq
    have hr₀0 : r₀ = 0 := hpar.mp (by simpa using hall 0 (by omega))
    subst hr₀0; rw [add_zero] at ht_eq
    -- Prove by induction on `d < m` that `t + d = v + S_{j₀ + d}` and for `d < m - 1`, `a_{j₀ + d} = 1`!
    have hrun_vals : ∀ d < m - 1, syracuseVal (syracuseIter (j₀ + d) N) = 1 ∧
        t + (d + 1) = v + (syracuseVals (j₀ + (d + 1)) N).sum := by
      intro d hd
      induction d with
      | zero =>
        have ha1 : syracuseVal (syracuseIter j₀ N) = 1 := by
          have hpos := syracuseVal_pos (syracuseIter_mod_two hN_odd j₀)
          by_contra hne
          have hge2 : 2 ≤ syracuseVal (syracuseIter j₀ N) := by omega
          have hev := (compIter_syracuse_epoch_ev hN_odd j₀).2.2 1 le_rfl (by omega) |>.2
          have hodd1 := hall 1 (by omega)
          rw [ht_eq, show v + (syracuseVals j₀ N).sum + 1 = ((syracuseVals j₀ N).sum + 1) + v by omega,
            compIter_add, hv_comp] at hodd1
          omega
        refine ⟨by rwa [add_zero], ?_⟩
        rw [zero_add, syracuseVals_sum_succ, ha1, ht_eq]
        omega
      | succ d ih =>
        obtain ⟨_, hprev⟩ := ih (by omega)
        have ha1 : syracuseVal (syracuseIter (j₀ + (d + 1)) N) = 1 := by
          have hpos := syracuseVal_pos (syracuseIter_mod_two hN_odd (j₀ + (d + 1)))
          by_contra hne
          have hge2 : 2 ≤ syracuseVal (syracuseIter (j₀ + (d + 1)) N) := by omega
          have hev := (compIter_syracuse_epoch_ev hN_odd (j₀ + (d + 1))).2.2 1 le_rfl (by omega) |>.2
          have hodd1 := hall (d + 2) (by omega)
          rw [show t + (d + 2) = (t + (d + 1)) + 1 by omega, hprev,
            show v + (syracuseVals (j₀ + (d + 1)) N).sum + 1 =
              ((syracuseVals (j₀ + (d + 1)) N).sum + 1) + v by omega,
            compIter_add, hv_comp] at hodd1
          omega
        refine ⟨ha1, ?_⟩
        rw [show t + (d + 1 + 1) = (t + (d + 1)) + 1 by omega, hprev,
          show j₀ + (d + 1 + 1) = (j₀ + (d + 1)) + 1 by omega, syracuseVals_sum_succ, ha1]
        omega
    have hj₀_lt : j₀ < J_hi := by
      by_contra hge
      have hle_sum : (syracuseVals J_hi N).sum ≤ (syracuseVals j₀ N).sum := by
        rcases eq_or_lt_of_le (show J_hi ≤ j₀ by omega) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hsum_strict J_hi j₀ hlt)
      omega
    -- Let `i₀ ≤ j₀` be the smallest index with `∀ u, i₀ ≤ u → u < j₀ → a_u = 1`!
    set S_i := (Finset.range (j₀ + 1)).filter (fun i => ∀ u, i ≤ u → u < j₀ → syracuseVal (syracuseIter u N) = 1)
    have hSi_ne : S_i.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun _ h1 h2 => by omega⟩⟩
    set i₀ := S_i.min' hSi_ne
    have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_i hSi_ne)
    have hi₀_le : i₀ ≤ j₀ := by have := Finset.mem_range.mp hi₀_mem.1; omega
    have hi₀_ones : ∀ u, i₀ ≤ u → u < j₀ + (m - 1) → syracuseVal (syracuseIter u N) = 1 := by
      intro u hu1 hu2
      by_cases huj : u < j₀
      · exact hi₀_mem.2 u hu1 huj
      · have hd : u - j₀ < m - 1 := by omega
        have h1 := (hrun_vals (u - j₀) hd).1
        rwa [show j₀ + (u - j₀) = u by omega] at h1
    by_cases hi0 : i₀ = 0
    · -- Boundary case: `∀ u < m - 1, syracuseVal (syracuseIter u N) = 1` ⇒ `compParityVec m N = fun _ => true`!
      refine hnot_all ?_
      funext idx
      simp only [compParityVec, decide_eq_true_eq]
      -- By induction on `idx.1 < m`, `(syracuseVals idx.1 N).sum = idx.1`!
      have hsum_id : ∀ d < m, (syracuseVals d N).sum = d := by
        intro d hd; induction d with
        | zero => simp [syracuseVals]
        | succ d ih =>
          rw [syracuseVals_sum_succ, ih (by omega), hi₀_ones d (by omega) (by omega)]
      rw [← hsum_id idx.1 idx.2, compIter_syracuseVals_eq hN_odd idx.1]
      exact syracuseIter_mod_two hN_odd idx.1
    · -- Interior case: `i₀ ≥ 1`, so `syracuseVal (syracuseIter (i₀ - 1) N) ≥ 2` and `hasSyrPat (m - 1) 2` holds at `j = i₀ - 1 < J_hi`!
      have ha_prev : 2 ≤ syracuseVal (syracuseIter (i₀ - 1) N) := by
        have hpos := syracuseVal_pos (syracuseIter_mod_two hN_odd (i₀ - 1))
        by_contra hlt
        have heq1 : syracuseVal (syracuseIter (i₀ - 1) N) = 1 := by omega
        have hmem_prev : i₀ - 1 ∈ S_i := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun u hu1 hu2 => by
          by_cases hu_eq : u = i₀ - 1
          · exact hu_eq ▸ heq1
          · exact hi₀_mem.2 u (by omega) hu2⟩
        have hmin := Finset.min'_le S_i (i₀ - 1) hmem_prev
        omega
      refine hno_pat (i₀ - 1) (by omega) ((hpat_iff (syracuseIter (i₀ - 1) N)).mpr ⟨ha_prev, fun i hi => ?_⟩)
      rw [← syracuseIter_add_ev, show (i₀ - 1) + (i + 1) = i₀ + i by omega]
      exact hi₀_ones (i₀ + i) (by omega) (by omega)
  · intro hodd_lt j hj hpat
    rw [compMaxOddRun_lt_iff] at hodd_lt
    obtain ⟨_, hones⟩ := (hpat_iff (syracuseIter j N)).mp hpat
    refine hodd_lt ⟨v + (syracuseVals (j + 1) N).sum, ?_, ?_⟩
    · -- Show `v + S_{j + 1} + m ≤ v + S_{J_lo} ≤ k`!
      have hsum_step : ∀ d ≤ m - 1, (syracuseVals (j + 1 + d) N).sum = (syracuseVals (j + 1) N).sum + d := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih =>
          rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, syracuseVals_sum_succ, ih (by omega)]
          have h1 := hones d (by omega)
          rw [← syracuseIter_add_ev, show j + (d + 1) = j + 1 + d by omega] at h1
          omega
      have hm_sum := hsum_step (m - 1) le_rfl
      have hj_next_le : (syracuseVals (j + m) N).sum + 1 ≤ (syracuseVals (j + m + 1) N).sum := by
        rw [syracuseVals_sum_succ]
        have hpos := syracuseVal_pos (syracuseIter_mod_two hN_odd (j + m)); omega
      have hle_Jlo : (syracuseVals (j + m + 1) N).sum ≤ (syracuseVals J_lo N).sum := by
        rcases eq_or_lt_of_le (show j + m + 1 ≤ J_lo by omega) with heq | hlt
        · rw [heq]
        · exact le_of_lt (hsum_strict _ _ hlt)
      rw [show j + 1 + (m - 1) = j + m by omega] at hm_sum
      omega
    · intro r hr
      have hsum_step : ∀ d < m, (syracuseVals (j + 1 + d) N).sum = (syracuseVals (j + 1) N).sum + d := by
        intro d hd; induction d with
        | zero => simp
        | succ d ih =>
          rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by omega, syracuseVals_sum_succ, ih (by omega)]
          have h1 := hones d (by omega)
          rw [← syracuseIter_add_ev, show j + (d + 1) = j + 1 + d by omega] at h1
          omega
      rw [show v + (syracuseVals (j + 1) N).sum + r = (syracuseVals (j + 1 + r) N).sum + v by
          rw [hsum_step r hr]; omega,
        compIter_add, hv_comp, compIter_syracuseVals_eq hN_odd (j + 1 + r)]
      exact syracuseIter_mod_two hN_odd (j + 1 + r)

/-- Exact bound `probIcc X (fun n => m ≤ twoVal n) ≤ 1 / 2^m`. -/
private lemma probIcc_twoVal_ge_le_ev {X m : ℕ} (hX : 1 ≤ X) :
    probIcc X (fun n => m ≤ twoVal n) ≤ 1 / (2 : ℝ) ^ m := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsub : (Finset.Icc 1 X).filter (fun n => m ≤ twoVal n) ⊆
      (Finset.Icc 1 (X / 2 ^ m)).image (fun q => 2 ^ m * q) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hge⟩
    rcases Finset.mem_Icc.mp hI with ⟨hn1, hnX⟩
    have hdvd : 2 ^ m ∣ n := by
      have hmul : 2 ^ twoVal n * stripTwos n = n := twoVal_mul_stripTwos n
      have hpow : 2 ^ m ∣ 2 ^ twoVal n := Nat.pow_dvd_pow 2 hge
      exact dvd_trans hpow ⟨stripTwos n, hmul.symm⟩
    rcases hdvd with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra h0
      have hq0 : q = 0 := by omega
      subst hq0
      simp at hq
      omega
    have hqle : q ≤ X / 2 ^ m := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr (by rw [mul_comm]; omega)
    exact Finset.mem_image.mpr ⟨q, Finset.mem_Icc.mpr ⟨hq1, hqle⟩, hq.symm⟩
  have hcard : ((Finset.Icc 1 X).filter (fun n => m ≤ twoVal n)).card ≤ X / 2 ^ m := by
    calc ((Finset.Icc 1 X).filter (fun n => m ≤ twoVal n)).card
        ≤ ((Finset.Icc 1 (X / 2 ^ m)).image (fun q => 2 ^ m * q)).card := Finset.card_le_card hsub
      _ ≤ (Finset.Icc 1 (X / 2 ^ m)).card := Finset.card_image_le
      _ = X / 2 ^ m := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hprob_eq : probIcc X (fun n => m ≤ twoVal n) =
      (((Finset.Icc 1 X).filter (fun n => m ≤ twoVal n)).card : ℝ) / (X : ℝ) := by
    unfold probIcc; congr 1
    exact congrArg (fun k : ℕ => (k : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
  rw [hprob_eq, div_le_div_iff₀ hXpos h2m_pos, one_mul]
  have hnat : ((Finset.Icc 1 X).filter (fun n => m ≤ twoVal n)).card * 2 ^ m ≤ X :=
    le_trans (Nat.mul_le_mul_right _ hcard) (Nat.div_mul_le_self X (2 ^ m))
  exact_mod_cast hnat

/-- Boundary bound for the initial all-odd prefix:
`probIcc X (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true) ≤ 2 / 2^m + V / X`. -/
private lemma probIcc_parityVec_all_true_le_ev {X V m : ℕ} (hX : 1 ≤ X) :
    probIcc X (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true) ≤
      2 / (2 : ℝ) ^ m + (V : ℝ) / (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  obtain ⟨r₀, hr₀⟩ := (compParityVec_bijective m).2 (fun _ => true)
  dsimp only at hr₀
  have hmod_eq : ∀ N : ℕ, compParityVec m N = (fun _ => true) → N % 2 ^ m = r₀.1 := by
    intro N hN
    let rN : Fin (2 ^ m) := ⟨N % 2 ^ m, Nat.mod_lt N (Nat.two_pow_pos m)⟩
    have h1 : compParityVec m rN.1 = compParityVec m r₀.1 := by
      dsimp only [rN]; rw [compParityVec_mod, hN, hr₀]
    exact congrArg Fin.val ((compParityVec_bijective m).1 h1)
  have hsub : (Finset.Icc 1 X).filter (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true) ⊆
      (Finset.range V).biUnion (fun v =>
        ((Finset.range ((X / 2 ^ v) / 2 ^ m + 1)).image (fun q => 2 ^ v * (r₀.1 + 2 ^ m * q)))) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hv_lt, hvec⟩
    rcases Finset.mem_Icc.mp hI with ⟨hn1, hnX⟩
    set v := twoVal n
    set N := stripTwos n
    have hN_le : N ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by
      rw [mul_comm, twoVal_mul_stripTwos]; exact hnX)
    have hN_mod : N % 2 ^ m = r₀.1 := hmod_eq N hvec
    set q := N / 2 ^ m
    have hq_le : q ≤ (X / 2 ^ v) / 2 ^ m := Nat.div_le_div_right hN_le
    refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_range.mpr hv_lt, Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr (by omega), ?_⟩⟩
    have hN_eq : r₀.1 + 2 ^ m * q = N := by
      rw [← hN_mod]; exact Nat.mod_add_div N (2 ^ m)
    rw [hN_eq]; exact twoVal_mul_stripTwos n
  have hcard : ((Finset.Icc 1 X).filter (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)).card ≤
      ∑ v ∈ Finset.range V, ((X / 2 ^ v) / 2 ^ m + 1) := by
    calc ((Finset.Icc 1 X).filter (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)).card
        ≤ ((Finset.range V).biUnion (fun v =>
            (Finset.range ((X / 2 ^ v) / 2 ^ m + 1)).image (fun q => 2 ^ v * (r₀.1 + 2 ^ m * q)))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ v ∈ Finset.range V, ((Finset.range ((X / 2 ^ v) / 2 ^ m + 1)).image
            (fun q => 2 ^ v * (r₀.1 + 2 ^ m * q))).card := Finset.card_biUnion_le
      _ ≤ ∑ v ∈ Finset.range V, ((X / 2 ^ v) / 2 ^ m + 1) := by
          refine Finset.sum_le_sum fun v _ => le_trans Finset.card_image_le (by rw [Finset.card_range])
  have hsum_real : (∑ v ∈ Finset.range V, (((X / 2 ^ v) / 2 ^ m + 1 : ℕ) : ℝ)) ≤
      2 * (X : ℝ) / (2 : ℝ) ^ m + (V : ℝ) := by
    have hterm : ∀ v : ℕ, (((X / 2 ^ v) / 2 ^ m + 1 : ℕ) : ℝ) ≤
        ((X : ℝ) / (2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ v + 1 := by
      intro v
      rw [Nat.cast_add, Nat.cast_one]
      have hdiv : (((X / 2 ^ v) / 2 ^ m : ℕ) : ℝ) ≤ ((X : ℝ) / (2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ v := by
        rw [Nat.div_div_eq_div_mul]
        have h1 : (((X / (2 ^ v * 2 ^ m) : ℕ) : ℝ)) ≤ (X : ℝ) / ((2 : ℝ) ^ m * (2 : ℝ) ^ v) := by
          rw [le_div_iff₀ (by positivity)]
          have hnat : (X / (2 ^ v * 2 ^ m)) * (2 ^ m * 2 ^ v) ≤ X := by
            rw [mul_comm (2 ^ m) (2 ^ v)]; exact Nat.div_mul_le_self X (2 ^ v * 2 ^ m)
          exact_mod_cast hnat
        have hrw : (X : ℝ) / ((2 : ℝ) ^ m * (2 : ℝ) ^ v) = ((X : ℝ) / (2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ v := by
          rw [one_div, inv_pow, div_mul_eq_div_div, div_eq_mul_inv]
        rwa [hrw] at h1
      linarith only [hdiv]
    calc (∑ v ∈ Finset.range V, (((X / 2 ^ v) / 2 ^ m + 1 : ℕ) : ℝ))
        ≤ ∑ v ∈ Finset.range V, (((X : ℝ) / (2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ v + 1) :=
          Finset.sum_le_sum fun v _ => hterm v
      _ = ((X : ℝ) / (2 : ℝ) ^ m) * (∑ v ∈ Finset.range V, (1 / 2 : ℝ) ^ v) + (V : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      _ ≤ ((X : ℝ) / (2 : ℝ) ^ m) * 2 + (V : ℝ) := by
          have hgeom : ∑ v ∈ Finset.range V, (1 / 2 : ℝ) ^ v ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have hrw : ((1 / 2 : ℝ) ^ V - 1) / ((1 / 2 : ℝ) - 1) = 2 - 2 * (1 / 2 : ℝ) ^ V := by ring
            rw [hrw]
            have hnn : 0 ≤ (1 / 2 : ℝ) ^ V := by positivity
            linarith only [hnn]
          nlinarith only [hgeom, show 0 ≤ (X : ℝ) / (2 : ℝ) ^ m by positivity]
      _ = 2 * (X : ℝ) / (2 : ℝ) ^ m + (V : ℝ) := by ring
  have hprob_eq : probIcc X (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true) =
      (((Finset.Icc 1 X).filter (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)).card : ℝ) /
        (X : ℝ) := by
    unfold probIcc; congr 1
    exact congrArg (fun k : ℕ => (k : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
  rw [hprob_eq]
  have hcardR : (((Finset.Icc 1 X).filter (fun n => twoVal n < V ∧
      compParityVec m (stripTwos n) = fun _ => true)).card : ℝ) ≤
      2 * (X : ℝ) / (2 : ℝ) ^ m + (V : ℝ) :=
    le_trans (by exact_mod_cast hcard) hsum_real
  calc (((Finset.Icc 1 X).filter (fun n => twoVal n < V ∧
          compParityVec m (stripTwos n) = fun _ => true)).card : ℝ) / (X : ℝ)
      ≤ (2 * (X : ℝ) / (2 : ℝ) ^ m + (V : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right hcardR (le_of_lt hXpos)
    _ = 2 / (2 : ℝ) ^ m + (V : ℝ) / (X : ℝ) := by
        have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [ne_of_gt hXpos, h2m_ne]

/-- Uniform exponential-scaling perturbation bound: for ALL `x ≥ 0` and `0 ≤ δ ≤ 1/2`,
`|exp(-(1 ± δ) x) - exp(-x)| ≤ 2 * δ`. -/
private lemma exp_neg_scale_diff_le_ev {x δ : ℝ} (hx : 0 ≤ x) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    |Real.exp (-((1 + δ) * x)) - Real.exp (-x)| ≤ 2 * δ ∧
    |Real.exp (-((1 - δ) * x)) - Real.exp (-x)| ≤ 2 * δ := by
  have hstep : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ Real.exp (-a) * (b - a) := by
    intro a b _ hab
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      have := Real.add_one_le_exp (-(b - a)); linarith only [this]
    have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    nlinarith only [h1, Real.exp_pos (-a)]
  have hxe : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-y) ≤ 1 := by
    intro y hy
    have h1 : y ≤ Real.exp y := by have := Real.add_one_le_exp y; linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos (-y)))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  constructor
  · have hle : Real.exp (-((1 + δ) * x)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith only [hx, hδ0])
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle])]
    have h1 := hstep x ((1 + δ) * x) hx (by nlinarith only [hx, hδ0])
    have h2 : Real.exp (-x) * ((1 + δ) * x - x) = δ * (x * Real.exp (-x)) := by ring
    rw [h2] at h1
    have h3 := hxe x hx
    nlinarith only [h1, h3, hδ0]
  · have hle : Real.exp (-x) ≤ Real.exp (-((1 - δ) * x)) := Real.exp_le_exp.mpr (by nlinarith only [hx, hδ0])
    rw [abs_of_nonneg (by linarith only [hle])]
    have h1 := hstep ((1 - δ) * x) x (by nlinarith only [hx, hδ1]) (by nlinarith only [hx, hδ0])
    have h2 : Real.exp (-((1 - δ) * x)) ≤ Real.exp (-(x / 2)) :=
      Real.exp_le_exp.mpr (by nlinarith only [hx, hδ1])
    have h3 : (x / 2) * Real.exp (-(x / 2)) ≤ 1 := hxe (x / 2) (by linarith only [hx])
    have h4 : Real.exp (-((1 - δ) * x)) * (x - (1 - δ) * x) ≤ (2 * δ) * ((x / 2) * Real.exp (-(x / 2))) := by
      have hrw : Real.exp (-((1 - δ) * x)) * (x - (1 - δ) * x) = (2 * δ) * ((x / 2) * Real.exp (-((1 - δ) * x))) := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by linarith only [hx])) (by linarith only [hδ0])
    nlinarith only [h1, h3, h4, hδ0]

/-- **Compressed Collatz Longest Even Run Discrete Gumbel Law (`4.82×` Past Terras)**:
for EVERY `0 < c < 2 / log(4/3)` and `k_X → ∞` with `k_X ≤ ⌊c log X⌋₊`, uniformly over ALL `m ≥ 1`:
`probIcc X (fun n => compMaxEvenRun (k X) n < m) - exp(-k_X * 2^{-(m + 1)}) → 0`. -/
theorem compressed_maxEvenRun_gumbel_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ∀ ε > 0, ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      |probIcc X (fun n => compMaxEvenRun (k X) n < m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < ε := by
  intro ε hε
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc_half_lt : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
    have h2 : 2 / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) := by ring
    linarith only [hc_hi, h2]
  -- Pick `δ > 0` small enough that `(1 + δ) * (c / 2) < 1 / log(4/3)` and `2 * δ < ε / 16`!
  set δ : ℝ := min (min (ε / 40) (1 / 4)) ((1 / Real.log (4 / 3 : ℝ) - c / 2) / (2 * c))
  have hδ0 : 0 < δ := by
    have h1 : 0 < (1 / Real.log (4 / 3 : ℝ) - c / 2) / (2 * c) :=
      div_pos (by linarith only [hc_half_lt]) (by positivity)
    exact lt_min (lt_min (by positivity) (by norm_num)) h1
  have hδ_ε : 2 * δ ≤ ε / 20 := by
    have h1 : δ ≤ ε / 40 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith only [h1]
  have hδ_quarter : δ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_c : (1 + δ) * (c / 2) < 1 / Real.log (4 / 3 : ℝ) := by
    have h1 : δ ≤ (1 / Real.log (4 / 3 : ℝ) - c / 2) / (2 * c) := min_le_right _ _
    have h2 : δ * (2 * c) ≤ 1 / Real.log (4 / 3 : ℝ) - c / 2 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hc0, hc_half_lt]
  set c_hi : ℝ := ((1 + δ) * (c / 2) + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc_hi_pos : 0 < c_hi := by dsimp only [c_hi]; positivity
  have hc_hi_gt : (1 + δ) * (c / 2) < c_hi := by dsimp only [c_hi]; linarith only [hδ_c]
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hi]; linarith only [hδ_c]
  set J_lo : ℕ → ℕ := fun X => ⌊((1 - δ) / 2) * (k X : ℝ)⌋₊
  set J_hi : ℕ → ℕ := fun X => ⌈((1 + δ) / 2) * (k X : ℝ)⌉₊
  have hJ_lo_top : Filter.Tendsto J_lo Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 : Filter.Tendsto (fun X : ℕ => ((1 - δ) / 2) * (k X : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith only [hδ_quarter]) (tendsto_natCast_atTop_atTop.comp hk_top)
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  have hJ_hi_top : Filter.Tendsto J_hi Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 : Filter.Tendsto (fun X : ℕ => ((1 + δ) / 2) * (k X : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hk_top)
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => le_trans (Nat.le_floor (hX₀ X hX)) (Nat.floor_le_ceil _)⟩
  have hJ_hor : ∀ᶠ X : ℕ in Filter.atTop, J_lo X ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ ∧ J_hi X ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ := by
    have hgap : 0 < c_hi - (1 + δ) * (c / 2) := by linarith only [hc_hi_gt]
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2, hk_hor,
      hlog_top.eventually_ge_atTop (2 / (c_hi - (1 + δ) * (c / 2)))] with X hX2 hhor hlogbig
    have hk_real : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
      le_trans (by exact_mod_cast hhor) (Nat.floor_le (by
        have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
        positivity))
    have hJhi_real : (J_hi X : ℝ) ≤ ((1 + δ) / 2) * (k X : ℝ) + 1 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ ((1 + δ) / 2) * (k X : ℝ) by positivity)
      dsimp only [J_hi]; linarith only [h1]
    have hmul : 2 ≤ (c_hi - (1 + δ) * (c / 2)) * Real.log (X : ℝ) := by
      have h1 := (div_le_iff₀ hgap).mp hlogbig; rw [mul_comm] at h1; exact h1
    have hJhi_le : (J_hi X : ℝ) ≤ c_hi * Real.log (X : ℝ) := by
      have h1 : ((1 + δ) / 2) * (k X : ℝ) ≤ (1 + δ) * (c / 2) * Real.log (X : ℝ) := by nlinarith only [hk_real, hδ0]
      linarith only [hJhi_real, h1, hmul]
    have hJlo_le_Jhi : J_lo X ≤ J_hi X := by
      have h1 : (J_lo X : ℝ) ≤ ((1 - δ) / 2) * (k X : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith only [hδ_quarter]) (Nat.cast_nonneg _))
      have h2 : ((1 + δ) / 2) * (k X : ℝ) ≤ (J_hi X : ℝ) := Nat.le_ceil _
      have h3 : (J_lo X : ℝ) ≤ (J_hi X : ℝ) := by nlinarith only [h1, h2, hδ0]
      exact_mod_cast h3
    exact ⟨le_trans hJlo_le_Jhi (Nat.le_floor hJhi_le), Nat.le_floor hJhi_le⟩
  -- Cutoff `M_big` for the active/huge regime (`k X * 2^{-(m+1)} ≤ M_big`) vs small-`m` regime!
  set M_big : ℝ := max 2 (2 * Real.log (8 / ε) + 2)
  have hM_ge2 : 2 ≤ M_big := le_max_left _ _
  have hM_pos : 0 < M_big := by linarith only [hM_ge2]
  have hexp_M_half : Real.exp (-(M_big / 2)) < ε / 4 := by
    have hlog_lt : Real.log (8 / ε) < M_big / 2 := by
      have h2 : 2 * Real.log (8 / ε) + 2 ≤ M_big := le_max_right _ _
      linarith only [h2]
    have h1 : Real.exp (Real.log (8 / ε)) < Real.exp (M_big / 2) := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity : 0 < 8 / ε)] at h1
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity : 0 < ε / 4)]
    have hinv : (ε / 4)⁻¹ = 4 / ε := by field_simp [ne_of_gt hε]
    rw [hinv]
    have : 4 / ε < 8 / ε := by rw [div_lt_div_iff₀ hε hε]; linarith only [hε]
    linarith only [h1, this]
  have hsyr_lo := syracuse_maxVal_gumbel_Icc hc_hi_pos hc_hi_lt hJ_lo_top (hJ_hor.mono fun _ h => h.1) (ε / 16) (by positivity)
  have hsyr_hi := syracuse_maxVal_gumbel_Icc hc_hi_pos hc_hi_lt hJ_hi_top (hJ_hor.mono fun _ h => h.2) (ε / 16) (by positivity)
  have hconc := comp_horizon_syr_sandwich_ev hc0 hδ0 (by linarith only [hδ_quarter]) hδ_c hk_top hk_hor
  -- Threshold `k_X` large enough so `2 * M_big / k_X < ε / 16` AND `2 / k_X < δ`!
  set K_min : ℕ := max 16 (max (⌈32 * M_big / ε⌉₊ + 1) (⌈4 / δ⌉₊ + 1))
  filter_upwards [Filter.eventually_ge_atTop 1, hk_top.eventually_ge_atTop K_min,
    hsyr_lo, hsyr_hi, hconc.eventually (lt_mem_nhds (show 1 - ε / 16 < 1 by linarith only [hε]))] with
    X hX1 hkbig hgu_lo hgu_hi hconcX
  have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by have := le_trans (le_max_left _ _) hkbig; omega)
  have h2M_div : 2 * M_big / (k X : ℝ) < ε / 16 := by
    have h1 : 32 * M_big / ε < (k X : ℝ) := by
      have ha := Nat.le_ceil (32 * M_big / ε)
      have hb : (⌈32 * M_big / ε⌉₊ : ℝ) + 1 ≤ (k X : ℝ) := by
        exact_mod_cast (show ⌈32 * M_big / ε⌉₊ + 1 ≤ k X by
          have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hkbig); omega)
      linarith only [ha, hb]
    rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 16)]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith only [h2]
  have h4_div : 4 ≤ δ * (k X : ℝ) := by
    have h1 : 4 / δ ≤ (k X : ℝ) := le_trans (Nat.le_ceil _) (by
      exact_mod_cast (show ⌈4 / δ⌉₊ ≤ k X by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hkbig); omega))
    have h2 := (div_le_iff₀ hδ0).mp h1
    linarith only [h2]
  -- Active/huge regime (`k X * 2^{-(m+1)} ≤ M_big`) gives `< ε / 2`!
  have hactive : ∀ m : ℕ, 1 ≤ m → (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ M_big →
      |probIcc X (fun n => compMaxEvenRun (k X) n < m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < ε / 2 := by
    intro m hm1 hx_le
    set x : ℝ := (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)
    have hx_nn : 0 ≤ x := by positivity
    -- Show `1 / 2^m ≤ 2 * M_big / k X < ε / 16`!
    have h2m_small : 1 / (2 : ℝ) ^ m < ε / 16 := by
      have h1 : (k X : ℝ) * (1 / (2 : ℝ) ^ m) ≤ 2 * M_big := by
        have hrw : (1 / 2 : ℝ) ^ (m + 1) = (1 / (2 : ℝ) ^ m) * (1 / 2) := by
          rw [pow_succ, one_div, inv_pow, one_div]
        have hx' : (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ M_big := hx_le
        rw [hrw] at hx'
        have h4 : (k X : ℝ) * (2 / (2 : ℝ) ^ m) = 4 * ((k X : ℝ) * (1 / (2 : ℝ) ^ m * (1 / 2))) := by ring
        linarith only [hx', h4]
      have h2 : 1 / (2 : ℝ) ^ m ≤ 2 * M_big / (k X : ℝ) := by
        rw [le_div_iff₀ hk_pos]; linarith only [h1]
      exact lt_of_le_of_lt h2 h2M_div
    have htwoVal_ok : 1 - ε / 16 < probIcc X (fun n => twoVal n < m) := by
      have hc := probIcc_compl_ev hX1 (fun n => m ≤ twoVal n)
      have hcongr : probIcc X (fun n => twoVal n < m) = probIcc X (fun n => ¬ (m ≤ twoVal n)) :=
        probIcc_congr_ev X fun n _ => by omega
      rw [hcongr, hc]
      linarith only [probIcc_twoVal_ge_le_ev (m := m) hX1, h2m_small]
    -- Sandwich `probIcc X (compMaxEvenRun < m)` using `compHasEvenRun_syr_sandwich_ev`!
    set Good : ℕ → Prop := fun n =>
      twoVal n < m ∧
      (twoVal n + (syracuseVals (J_lo X) (stripTwos n)).sum ≤ k X ∧
       k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum)
    have hGood : 1 - ε / 8 < probIcc X Good := by
      have hi := probIcc_inter_ge_ev hX1 (fun n => twoVal n < m)
        (fun n => twoVal n + (syracuseVals (J_lo X) (stripTwos n)).sum ≤ k X ∧
          k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum)
      linarith only [hi, htwoVal_ok, hconcX]
    have hprob_lo : probIcc X (fun n => syrMaxVal (J_hi X) (stripTwos n) ≤ m) - ε / 8 <
        probIcc X (fun n => compMaxEvenRun (k X) n < m) := by
      have hi := probIcc_inter_ge_ev hX1 Good (fun n => syrMaxVal (J_hi X) (stripTwos n) ≤ m)
      have hmono := probIcc_mono_ev X (P := fun n => Good n ∧ syrMaxVal (J_hi X) (stripTwos n) ≤ m)
        (Q := fun n => compMaxEvenRun (k X) n < m) fun n hn ⟨⟨hv, hlo, hhi⟩, hmax⟩ =>
          (compHasEvenRun_syr_sandwich_ev (Finset.mem_Icc.mp hn).1 hm1 hv hlo hhi).1 hmax
      linarith only [hi, hGood, hmono]
    have hprob_hi : probIcc X (fun n => compMaxEvenRun (k X) n < m) <
        probIcc X (fun n => syrMaxVal (J_lo X) (stripTwos n) ≤ m) + ε / 8 := by
      have hi := probIcc_inter_ge_ev hX1 Good (fun n => compMaxEvenRun (k X) n < m)
      have hmono := probIcc_mono_ev X (P := fun n => Good n ∧ compMaxEvenRun (k X) n < m)
        (Q := fun n => syrMaxVal (J_lo X) (stripTwos n) ≤ m) fun n hn ⟨⟨hv, hlo, hhi⟩, hrun⟩ =>
          (compHasEvenRun_syr_sandwich_ev (Finset.mem_Icc.mp hn).1 hm1 hv hlo hhi).2 hrun
      linarith only [hi, hGood, hmono]
    -- Compare `exp(-(J_lo X) * 2^{-m})` and `exp(-(J_hi X) * 2^{-m})` with `exp(-x)` via `exp_neg_scale_diff_le_ev`!
    have hJlo_ge : (1 - 2 * δ) * x ≤ (J_lo X : ℝ) * (1 / 2 : ℝ) ^ m := by
      have h1 : ((1 - δ) / 2) * (k X : ℝ) - 1 ≤ (J_lo X : ℝ) := by
        have := Nat.lt_floor_add_one (((1 - δ) / 2) * (k X : ℝ)); dsimp only [J_lo]; linarith only [this]
      have h2 : ((1 - 2 * δ) / 2) * (k X : ℝ) ≤ (J_lo X : ℝ) := by linarith only [h1, h4_div]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)
      have hrw : ((1 - 2 * δ) / 2) * (k X : ℝ) * (1 / 2 : ℝ) ^ m = (1 - 2 * δ) * x := by
        dsimp only [x]; rw [pow_succ]; ring
      rwa [hrw] at h3
    have hJhi_le : (J_hi X : ℝ) * (1 / 2 : ℝ) ^ m ≤ (1 + 2 * δ) * x := by
      have h1 : (J_hi X : ℝ) ≤ ((1 + δ) / 2) * (k X : ℝ) + 1 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ ((1 + δ) / 2) * (k X : ℝ) by positivity)
        dsimp only [J_hi]; linarith only [this]
      have h2 : (J_hi X : ℝ) ≤ ((1 + 2 * δ) / 2) * (k X : ℝ) := by linarith only [h1, h4_div]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)
      have hrw : ((1 + 2 * δ) / 2) * (k X : ℝ) * (1 / 2 : ℝ) ^ m = (1 + 2 * δ) * x := by
        dsimp only [x]; rw [pow_succ]; ring
      rwa [hrw] at h3
    obtain ⟨hscale_p, hscale_m⟩ := exp_neg_scale_diff_le_ev hx_nn (by positivity : 0 ≤ 2 * δ) (by linarith only [hδ_quarter])
    have hexp_lo_ub : Real.exp (-((J_lo X : ℝ) * (1 / 2 : ℝ) ^ m)) ≤ Real.exp (-x) + 4 * δ := by
      have h1 : Real.exp (-((J_lo X : ℝ) * (1 / 2 : ℝ) ^ m)) ≤ Real.exp (-((1 - 2 * δ) * x)) :=
        Real.exp_le_exp.mpr (by linarith only [hJlo_ge])
      have h2 := (abs_le.mp hscale_m).2
      linarith only [h1, h2]
    have hexp_hi_lb : Real.exp (-x) - 4 * δ ≤ Real.exp (-((J_hi X : ℝ) * (1 / 2 : ℝ) ^ m)) := by
      have h1 : Real.exp (-((1 + 2 * δ) * x)) ≤ Real.exp (-((J_hi X : ℝ) * (1 / 2 : ℝ) ^ m)) :=
        Real.exp_le_exp.mpr (by linarith only [hJhi_le])
      have h2 := (abs_le.mp hscale_p).1
      linarith only [h1, h2]
    have hg1 := (abs_lt.mp (hgu_hi m hm1)).1
    have hg2 := (abs_lt.mp (hgu_lo m hm1)).2
    rw [abs_lt]
    constructor <;> linarith only [hprob_lo, hprob_hi, hexp_lo_ub, hexp_hi_lb, hg1, hg2, hδ_ε, hε]
  -- Dispatch ALL `m ≥ 1` into active/huge vs small-`m` (monotonicity to `m_cut`)!
  intro m hm1
  by_cases hx_case : (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ M_big
  · exact lt_trans (hactive m hm1 hx_case) (by linarith only [hε])
  · -- Pick `m_top ≥ m` with `(k X) * (1/2)^(m_top + 1) ≤ M_big` (e.g. `m_top = m + k X`)!
    have hm_top_ok : (k X : ℝ) * (1 / 2 : ℝ) ^ (m + k X + 1) ≤ M_big := by
      have hpow_ge : (k X : ℝ) ≤ (2 : ℝ) ^ (m + k X + 1) := by
        have hnat : k X ≤ 2 ^ (m + k X + 1) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
          (Nat.pow_le_pow_right (by omega) (by omega))
        exact_mod_cast hnat
      have h1 : (k X : ℝ) * (1 / 2 : ℝ) ^ (m + k X + 1) ≤ 1 := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]; exact hpow_ge
      linarith only [h1, hM_ge2]
    set S_set := (Finset.Icc m (m + k X)).filter (fun j => (k X : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤ M_big)
    have hS_ne : S_set.Nonempty := ⟨m + k X, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hm_top_ok⟩⟩
    set m_cut := S_set.min' hS_ne
    have hm_cut_mem := Finset.mem_filter.mp (Finset.min'_mem S_set hS_ne)
    have hm_le_cut : m ≤ m_cut := (Finset.mem_Icc.mp hm_cut_mem.1).1
    have hcut_le_M : (k X : ℝ) * (1 / 2 : ℝ) ^ (m_cut + 1) ≤ M_big := hm_cut_mem.2
    have hm_lt_cut : m < m_cut := by
      by_contra hle
      have heq : m_cut = m := by omega
      rw [heq] at hcut_le_M
      exact hx_case hcut_le_M
    have hprev_gt : M_big < (k X : ℝ) * (1 / 2 : ℝ) ^ m_cut := by
      by_contra hle
      have hmem_prev : m_cut - 1 ∈ S_set := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hm_cut_mem.1).2; omega⟩, by
          rw [show m_cut - 1 + 1 = m_cut by omega]; exact le_of_not_gt hle⟩
      have := Finset.min'_le S_set (m_cut - 1) hmem_prev; omega
    have hcut_gt_half : M_big / 2 < (k X : ℝ) * (1 / 2 : ℝ) ^ (m_cut + 1) := by
      rw [pow_succ, ← mul_assoc]; linarith only [hprev_gt]
    have hact := hactive m_cut (by omega) hcut_le_M
    have hprob_mono : probIcc X (fun n => compMaxEvenRun (k X) n < m) ≤
        probIcc X (fun n => compMaxEvenRun (k X) n < m_cut) :=
      probIcc_mono_ev X fun n _ h => lt_of_lt_of_le h hm_le_cut
    have hprob_nn := probIcc_nonneg_ev X (fun n => compMaxEvenRun (k X) n < m)
    have hexp_cut : Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_cut + 1))) < ε / 4 :=
      lt_trans (Real.exp_lt_exp.mpr (by linarith only [hcut_gt_half])) hexp_M_half
    have hexp_m : Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1))) < ε / 4 :=
      lt_trans (Real.exp_lt_exp.mpr (by have := lt_of_not_ge hx_case; linarith only [this, hM_pos])) hexp_M_half
    have hexp_pos : 0 < Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1))) := Real.exp_pos _
    rw [abs_lt]
    have hact_hi := (abs_lt.mp hact).2
    constructor <;> linarith only [hprob_nn, hprob_mono, hact_hi, hexp_cut, hexp_m, hexp_pos, hε]

/-- **Compressed Collatz Longest Odd Climbing Run Discrete Gumbel Law (`4.82×` Past Terras)**:
for EVERY `0 < c < 2 / log(4/3)` and `k_X → ∞` with `k_X ≤ ⌊c log X⌋₊`, uniformly over ALL `m ≥ 1`:
`probIcc X (fun n => compMaxOddRun (k X) n < m) - exp(-k_X * 2^{-(m + 1)}) → 0`. -/
theorem compressed_maxOddRun_gumbel_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ}
    (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) :
    ∀ ε > 0, ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      |probIcc X (fun n => compMaxOddRun (k X) n < m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < ε := by
  intro ε hε
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc_half_lt : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
    have h2 : 2 / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) := by ring
    linarith only [hc_hi, h2]
  set δ : ℝ := min (min (ε / 40) (1 / 4)) ((1 / Real.log (4 / 3 : ℝ) - c / 2) / (2 * c))
  have hδ0 : 0 < δ := by
    have h1 : 0 < (1 / Real.log (4 / 3 : ℝ) - c / 2) / (2 * c) :=
      div_pos (by linarith only [hc_half_lt]) (by positivity)
    exact lt_min (lt_min (by positivity) (by norm_num)) h1
  have hδ_ε : 2 * δ ≤ ε / 20 := by
    have h1 : δ ≤ ε / 40 := le_trans (min_le_left _ _) (min_le_left _ _)
    linarith only [h1]
  have hδ_quarter : δ ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ_c : (1 + δ) * (c / 2) < 1 / Real.log (4 / 3 : ℝ) := by
    have h1 : δ ≤ (1 / Real.log (4 / 3 : ℝ) - c / 2) / (2 * c) := min_le_right _ _
    have h2 : δ * (2 * c) ≤ 1 / Real.log (4 / 3 : ℝ) - c / 2 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hc0, hc_half_lt]
  set c_hi : ℝ := ((1 + δ) * (c / 2) + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc_hi_pos : 0 < c_hi := by dsimp only [c_hi]; positivity
  have hc_hi_gt : (1 + δ) * (c / 2) < c_hi := by dsimp only [c_hi]; linarith only [hδ_c]
  have hc_hi_lt : c_hi < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hi]; linarith only [hδ_c]
  set m_hi : ℕ → ℕ := fun X => ⌊(3 / 2 : ℝ) * Real.log (k X : ℝ) + 5⌋₊
  set J_lo : ℕ → ℕ := fun X => ⌊((1 - δ) / 2) * (k X : ℝ)⌋₊
  set J_lo_s : ℕ → ℕ := fun X => J_lo X - (m_hi X + 2)
  set J_hi : ℕ → ℕ := fun X => ⌈((1 + δ) / 2) * (k X : ℝ)⌉₊
  -- `(m_hi X + 2) / k X → 0`
  have hm_hi_div0 : Filter.Tendsto (fun X : ℕ => ((m_hi X + 2 : ℕ) : ℝ) / (k X : ℝ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have htop : Filter.Tendsto (fun X : ℕ => (k X : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hk_top
    have h2 : Filter.Tendsto (fun X : ℕ => (3 / 2 : ℝ) * (Real.log (k X : ℝ) / (k X : ℝ)) + 7 / (k X : ℝ))
        Filter.atTop (nhds 0) := by
      have h1' : Filter.Tendsto (fun X : ℕ => Real.log (k X : ℝ) / (k X : ℝ)) Filter.atTop (nhds 0) := h1.comp htop
      have ha : Filter.Tendsto (fun X : ℕ => (3 / 2 : ℝ) * (Real.log (k X : ℝ) / (k X : ℝ))) Filter.atTop (nhds 0) := by
        simpa only [mul_zero] using h1'.const_mul (3 / 2 : ℝ)
      have hb : Filter.Tendsto (fun X : ℕ => (7 : ℝ) / (k X : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop htop
      simpa only [add_zero] using ha.add hb
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => by positivity) ?_ h2
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have hm_le : (m_hi X : ℝ) ≤ (3 / 2 : ℝ) * Real.log (k X : ℝ) + 5 :=
      Nat.floor_le (by
        have : 0 ≤ Real.log (k X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k X by omega))
        linarith only [this])
    rw [Nat.cast_add, Nat.cast_ofNat]
    have hrw : (3 / 2 : ℝ) * (Real.log (k X : ℝ) / (k X : ℝ)) + 7 / (k X : ℝ) =
        ((3 / 2 : ℝ) * Real.log (k X : ℝ) + 7) / (k X : ℝ) := by ring
    rw [hrw]
    exact div_le_div_of_nonneg_right (by linarith only [hm_le]) (le_of_lt hk_pos)
  have hJ_lo_s_ge : ∀ᶠ X : ℕ in Filter.atTop,
      ((1 - 2 * δ) / 2) * (k X : ℝ) ≤ (J_lo_s X : ℝ) ∧ m_hi X + 2 ≤ J_lo X := by
    filter_upwards [hk_top.eventually_ge_atTop (⌈4 / δ⌉₊ + 2),
      hm_hi_div0.eventually (gt_mem_nhds (show 0 < δ / 4 by positivity))] with X hkbig hsmall
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have h4 : 4 ≤ δ * (k X : ℝ) := by
      have h1 : 4 / δ ≤ (k X : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 / δ⌉₊ ≤ k X by omega))
      have h2 := (div_le_iff₀ hδ0).mp h1; linarith only [h2]
    have hm_sm : ((m_hi X + 2 : ℕ) : ℝ) < (δ / 4) * (k X : ℝ) := (div_lt_iff₀ hk_pos).mp hsmall
    have hJlo_ge : ((1 - δ) / 2) * (k X : ℝ) - 1 ≤ (J_lo X : ℝ) := by
      have := Nat.lt_floor_add_one (((1 - δ) / 2) * (k X : ℝ)); dsimp only [J_lo]; linarith only [this]
    have hle_nat : m_hi X + 2 ≤ J_lo X := by
      have hreal : ((m_hi X + 2 : ℕ) : ℝ) ≤ (J_lo X : ℝ) := by nlinarith only [hm_sm, hJlo_ge, h4, hδ_quarter, hk_pos]
      exact_mod_cast hreal
    refine ⟨?_, hle_nat⟩
    dsimp only [J_lo_s]; rw [Nat.cast_sub hle_nat]
    linarith only [hJlo_ge, hm_sm, h4]
  have hJ_lo_s_top : Filter.Tendsto J_lo_s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 : Filter.Tendsto (fun X : ℕ => ((1 - 2 * δ) / 2) * (k X : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith only [hδ_quarter]) (tendsto_natCast_atTop_atTop.comp hk_top)
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp ((h1.eventually_ge_atTop (b : ℝ)).and hJ_lo_s_ge)
    refine ⟨X₀, fun X hX => ?_⟩
    have hreal : (b : ℝ) ≤ (J_lo_s X : ℝ) := le_trans (hX₀ X hX).1 (hX₀ X hX).2.1
    exact_mod_cast hreal
  have hJ_hi_top : Filter.Tendsto J_hi Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 : Filter.Tendsto (fun X : ℕ => ((1 + δ) / 2) * (k X : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) (tendsto_natCast_atTop_atTop.comp hk_top)
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => le_trans (Nat.le_floor (hX₀ X hX)) (Nat.floor_le_ceil _)⟩
  have hJ_hor : ∀ᶠ X : ℕ in Filter.atTop,
      J_lo_s X ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ ∧ J_hi X ≤ ⌊c_hi * Real.log (X : ℝ)⌋₊ := by
    have hgap : 0 < c_hi - (1 + δ) * (c / 2) := by linarith only [hc_hi_gt]
    have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2, hk_hor,
      hlog_top.eventually_ge_atTop (2 / (c_hi - (1 + δ) * (c / 2)))] with X hX2 hhor hlogbig
    have hk_real : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
      le_trans (by exact_mod_cast hhor) (Nat.floor_le (by
        have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
        positivity))
    have hJhi_real : (J_hi X : ℝ) ≤ ((1 + δ) / 2) * (k X : ℝ) + 1 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ ((1 + δ) / 2) * (k X : ℝ) by positivity)
      dsimp only [J_hi]; linarith only [h1]
    have hmul : 2 ≤ (c_hi - (1 + δ) * (c / 2)) * Real.log (X : ℝ) := by
      have h1 := (div_le_iff₀ hgap).mp hlogbig; rw [mul_comm] at h1; exact h1
    have hJhi_le : (J_hi X : ℝ) ≤ c_hi * Real.log (X : ℝ) := by
      have h1 : ((1 + δ) / 2) * (k X : ℝ) ≤ (1 + δ) * (c / 2) * Real.log (X : ℝ) := by nlinarith only [hk_real, hδ0]
      linarith only [hJhi_real, h1, hmul]
    have hJlo_le_Jhi : J_lo_s X ≤ J_hi X := by
      have h1 : (J_lo X : ℝ) ≤ ((1 - δ) / 2) * (k X : ℝ) :=
        Nat.floor_le (mul_nonneg (by linarith only [hδ_quarter]) (Nat.cast_nonneg _))
      have h2 : ((1 + δ) / 2) * (k X : ℝ) ≤ (J_hi X : ℝ) := Nat.le_ceil _
      have h3 : J_lo X ≤ J_hi X := by exact_mod_cast (show (J_lo X : ℝ) ≤ (J_hi X : ℝ) by nlinarith only [h1, h2, hδ0])
      exact le_trans (Nat.sub_le _ _) h3
    exact ⟨le_trans hJlo_le_Jhi (Nat.le_floor hJhi_le), Nat.le_floor hJhi_le⟩
  -- Monotonicity of `hasSyrPat (m - 1) 2`!
  have hpat_mono : ∀ m₁ m₂, 1 ≤ m₁ → m₁ ≤ m₂ → ∀ N j,
      hasSyrPat (m₂ - 1) 2 (syracuseVals (m₂ - 1 + 1) (syracuseIter j N)) →
      hasSyrPat (m₁ - 1) 2 (syracuseVals (m₁ - 1 + 1) (syracuseIter j N)) := by
    intro m₁ m₂ hm1 hm12 N j ⟨hlen, hhd, htail⟩
    have hlen1 : (syracuseVals (m₁ - 1 + 1) (syracuseIter j N)).length = m₁ - 1 + 1 := syracuseVals_length _ _
    refine ⟨hlen1, ?_, ?_⟩
    · have hc1 : syracuseVals (m₁ - 1 + 1) (syracuseIter j N) =
          syracuseVal (syracuseIter j N) :: syracuseVals (m₁ - 1) (syracuseStep (syracuseIter j N)) := rfl
      have hc2 : syracuseVals (m₂ - 1 + 1) (syracuseIter j N) =
          syracuseVal (syracuseIter j N) :: syracuseVals (m₂ - 1) (syracuseStep (syracuseIter j N)) := rfl
      rw [hc2, List.headD_cons] at hhd; rw [hc1, List.headD_cons]; exact hhd
    · have hc1 : syracuseVals (m₁ - 1 + 1) (syracuseIter j N) =
          syracuseVal (syracuseIter j N) :: syracuseVals (m₁ - 1) (syracuseStep (syracuseIter j N)) := rfl
      have hc2 : syracuseVals (m₂ - 1 + 1) (syracuseIter j N) =
          syracuseVal (syracuseIter j N) :: syracuseVals (m₂ - 1) (syracuseStep (syracuseIter j N)) := rfl
      rw [hc2, List.tail_cons] at htail; rw [hc1, List.tail_cons]
      have htake := congrArg (List.take (m₁ - 1)) htail
      rw [syracuseVals_take_ev (m₁ - 1) (m₂ - 1) _ (by omega), List.take_replicate, Nat.min_eq_left (by omega)] at htake
      exact htake
  -- Apply `syr_pattern_zero_gumbel_Icc` at `J_lo_s` and `J_hi`!
  have hgu_lo_all := syr_pattern_zero_gumbel_Icc hc_hi_pos hc_hi_lt hJ_lo_s_top (hJ_hor.mono fun _ h => h.1)
    (t_pat := fun m => m - 1) (a₀ := fun _ => 2)
    (fun _ _ => le_rfl) (fun m hm => by omega) (fun m _ => by omega) hpat_mono (ε / 16) (by positivity)
  have hgu_hi_all := syr_pattern_zero_gumbel_Icc hc_hi_pos hc_hi_lt hJ_hi_top (hJ_hor.mono fun _ h => h.2)
    (t_pat := fun m => m - 1) (a₀ := fun _ => 2)
    (fun _ _ => le_rfl) (fun m hm => by omega) (fun m _ => by omega) hpat_mono (ε / 16) (by positivity)
  have hconc := comp_horizon_syr_sandwich_ev hc0 hδ0 (by linarith only [hδ_quarter]) hδ_c hk_top hk_hor
  -- Pick cutoff `M_big` and `V` (for boundary `twoVal n < V`)!
  set M_big : ℝ := max 2 (2 * Real.log (8 / ε) + 2)
  have hM_ge2 : 2 ≤ M_big := le_max_left _ _
  have hM_pos : 0 < M_big := by linarith only [hM_ge2]
  have hexp_M_half : Real.exp (-(M_big / 2)) < ε / 4 := by
    have hlog_lt : Real.log (8 / ε) < M_big / 2 := by
      have h2 : 2 * Real.log (8 / ε) + 2 ≤ M_big := le_max_right _ _
      linarith only [h2]
    have h1 : Real.exp (Real.log (8 / ε)) < Real.exp (M_big / 2) := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (by positivity : 0 < 8 / ε)] at h1
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity : 0 < ε / 4)]
    have hinv : (ε / 4)⁻¹ = 4 / ε := by field_simp [ne_of_gt hε]
    rw [hinv]
    have : 4 / ε < 8 / ε := by rw [div_lt_div_iff₀ hε hε]; linarith only [hε]
    linarith only [h1, this]
  have hpow0 : Filter.Tendsto (fun V : ℕ => 1 / (2 : ℝ) ^ V) Filter.atTop (nhds 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (show 0 < ε / 64 by positivity)))
  have hV_bd : 1 / (2 : ℝ) ^ V < ε / 64 := hV V le_rfl
  -- `k X * 2^{-(m_hi X + 1)} → 0`
  have hx_hi_zero : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1)) Filter.atTop (nhds 0) := by
    have hlog2_gt : (69 / 100 : ℝ) < Real.log 2 := lt_trans (by norm_num [log2NumLo]) log2_gt_lo
    have hδ_pos : 0 < (3 / 2 : ℝ) * Real.log 2 - 1 := by linarith only [hlog2_gt]
    have htop : Filter.Tendsto (fun X : ℕ => (k X : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hk_top
    have hrpow0 : Filter.Tendsto (fun X : ℕ => (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2 - 1)))
        Filter.atTop (nhds 0) := (tendsto_rpow_neg_atTop hδ_pos).comp htop
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => by positivity) ?_ hrpow0
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have hm_ge : (3 / 2 : ℝ) * Real.log (k X : ℝ) ≤ (m_hi X : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((3 / 2 : ℝ) * Real.log (k X : ℝ) + 5)
      linarith only [hlt]
    have hpow_le : (1 / 2 : ℝ) ^ (m_hi X + 1) ≤ (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2)) := by
      have hstep : (1 / 2 : ℝ) ^ (m_hi X + 1) ≤ (1 / 2 : ℝ) ^ (m_hi X) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      refine le_trans hstep ?_
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hk_pos]
      apply Real.exp_le_exp.mpr
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith only [hm_ge, hlog2_pos]
    calc (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1)
        ≤ (k X : ℝ) * (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2)) :=
          mul_le_mul_of_nonneg_left hpow_le (le_of_lt hk_pos)
      _ = (k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2)) := by rw [Real.rpow_one]
      _ = (k X : ℝ) ^ (-((3 / 2 : ℝ) * Real.log 2 - 1)) := by rw [← Real.rpow_add hk_pos]; congr 1; ring
  have hexp_hi_0 : Filter.Tendsto (fun X : ℕ => 1 - Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1))))
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℕ => Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1))))
        Filter.atTop (nhds 1) := by
      have h0 := (Real.continuous_exp.tendsto 0).comp (by simpa only [neg_zero] using hx_hi_zero.neg)
      rwa [Real.exp_zero] at h0
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  set K_min : ℕ := max 32 (max (⌈256 * M_big / ε⌉₊ + 1) (max (⌈4 / δ⌉₊ + 1) (⌈8 * M_big⌉₊ + 1)))
  set X_V : ℕ := max 1 (⌈64 * (V : ℝ) / ε⌉₊ + 1)
  filter_upwards [Filter.eventually_ge_atTop X_V, hk_top.eventually_ge_atTop K_min,
    hJ_lo_s_ge, hgu_lo_all, hgu_hi_all,
    hconc.eventually (lt_mem_nhds (show 1 - ε / 16 < 1 by linarith only [hε])),
    hx_hi_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hexp_hi_0.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))] with
    X hXbig hkbig ⟨hJlos_ge, hJlos_sub⟩ hgu_lo hgu_hi hconcX hx_hi_lt1 hexp_hi_sm
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXbig
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by have := le_trans (le_max_left _ _) hkbig; omega)
  have hV_div : (V : ℝ) / (X : ℝ) < ε / 64 := by
    have h1 : 64 * (V : ℝ) / ε < (X : ℝ) := by
      have ha := Nat.le_ceil (64 * (V : ℝ) / ε)
      have hb : (⌈64 * (V : ℝ) / ε⌉₊ : ℝ) + 1 ≤ (X : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hXbig)
      linarith only [ha, hb]
    rw [div_lt_div_iff₀ hXpos (by norm_num : (0 : ℝ) < 64)]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith only [h2]
  have h4M_div : 4 * M_big / (k X : ℝ) < ε / 64 := by
    have h1 : 256 * M_big / ε < (k X : ℝ) := by
      have ha := Nat.le_ceil (256 * M_big / ε)
      have hb : (⌈256 * M_big / ε⌉₊ : ℝ) + 1 ≤ (k X : ℝ) := by
        exact_mod_cast (show ⌈256 * M_big / ε⌉₊ + 1 ≤ k X by
          have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hkbig); omega)
      linarith only [ha, hb]
    rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℝ) < 64)]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith only [h2]
  have h4_div : 4 ≤ δ * (k X : ℝ) := by
    have h1 : 4 / δ ≤ (k X : ℝ) := le_trans (Nat.le_ceil _) (by
      exact_mod_cast (show ⌈4 / δ⌉₊ ≤ k X by
        have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hkbig)); omega))
    have h2 := (div_le_iff₀ hδ0).mp h1; linarith only [h2]
  have hk_ge_8M : 8 * M_big < (k X : ℝ) := by
    have ha := Nat.le_ceil (8 * M_big)
    have hb : (⌈8 * M_big⌉₊ : ℝ) + 1 ≤ (k X : ℝ) := by
      exact_mod_cast (show ⌈8 * M_big⌉₊ + 1 ≤ k X by
        have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hkbig)); omega)
    linarith only [ha, hb]
  have hm_hi_ge2 : 2 ≤ m_hi X := by
    dsimp only [m_hi]
    have h0 : 0 ≤ Real.log (k X : ℝ) := Real.log_nonneg (by
      have := le_trans (le_max_left _ _) hkbig; exact_mod_cast (show 1 ≤ k X by omega))
    exact Nat.le_floor (by rw [Nat.cast_ofNat]; linarith only [h0])
  -- Middle regime (`1 ≤ m ≤ m_hi X` and `(k X) * 2^{-(m+1)} ≤ M_big`) gives `< ε / 2`!
  have hmiddle : ∀ m : ℕ, 1 ≤ m → m ≤ m_hi X → (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ M_big →
      |probIcc X (fun n => compMaxOddRun (k X) n < m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < ε / 2 := by
    intro m hm1 hm_le_hi hx_le
    set x : ℝ := (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)
    have hx_nn : 0 ≤ x := by positivity
    -- Automatically `m ≥ 2` since `k X > 8 M_big` and `k X * 2^{-(m+1)} ≤ M_big` ⇒ `2^{m+1} > 8`!
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm_eq1 : m = 1 := by omega
      have hx' : (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ M_big := hx_le
      rw [hm_eq1] at hx'; norm_num at hx'; linarith only [hx', hk_ge_8M]
    -- Boundary event `twoVal n ≥ V ∨ compParityVec m (stripTwos n) = fun _ => true` has prob `< ε / 16`!
    have h2m_small : 2 / (2 : ℝ) ^ m < ε / 64 := by
      have h1 : (k X : ℝ) * (2 / (2 : ℝ) ^ m) ≤ 4 * M_big := by
        have hrw : (1 / 2 : ℝ) ^ (m + 1) = (1 / (2 : ℝ) ^ m) * (1 / 2) := by
          rw [pow_succ, one_div, inv_pow, one_div]
        have hx' : (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1) ≤ M_big := hx_le
        rw [hrw] at hx'
        have h4 : (k X : ℝ) * (2 / (2 : ℝ) ^ m) = 4 * ((k X : ℝ) * (1 / (2 : ℝ) ^ m * (1 / 2))) := by ring
        linarith only [hx', h4]
      have h2 : 2 / (2 : ℝ) ^ m ≤ 4 * M_big / (k X : ℝ) := by
        rw [le_div_iff₀ hk_pos]; linarith only [h1]
      exact lt_of_le_of_lt h2 h4M_div
    have hnot_bd : 1 - ε / 16 < probIcc X (fun n => compParityVec m (stripTwos n) ≠ fun _ => true) := by
      have hsub : probIcc X (fun n => compParityVec m (stripTwos n) = fun _ => true) ≤
          probIcc X (fun n => V ≤ twoVal n) +
          probIcc X (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true) := by
        have hinc : probIcc X (fun n => compParityVec m (stripTwos n) = fun _ => true) ≤
            probIcc X (fun n => V ≤ twoVal n ∨ (twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)) :=
          probIcc_mono_ev X fun n _ h => by by_cases hv : V ≤ twoVal n <;> [exact Or.inl hv; exact Or.inr ⟨by omega, h⟩]
        have hunion : probIcc X (fun n => V ≤ twoVal n ∨ (twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)) ≤
            probIcc X (fun n => V ≤ twoVal n) +
            probIcc X (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true) := by
          have hr1 : probIcc X (fun n => V ≤ twoVal n ∨ (twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)) =
              (((Finset.Icc 1 X).filter (fun n => V ≤ twoVal n ∨ (twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true))).card : ℝ) / (X : ℝ) := by
            unfold probIcc; congr 1
            exact congrArg (fun j : ℕ => (j : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
          have hr2 : probIcc X (fun n => V ≤ twoVal n) =
              (((Finset.Icc 1 X).filter (fun n => V ≤ twoVal n)).card : ℝ) / (X : ℝ) := by
            unfold probIcc; congr 1
            exact congrArg (fun j : ℕ => (j : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
          have hr3 : probIcc X (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true) =
              (((Finset.Icc 1 X).filter (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)).card : ℝ) / (X : ℝ) := by
            unfold probIcc; congr 1
            exact congrArg (fun j : ℕ => (j : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
          rw [hr1, hr2, hr3, ← add_div]
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hXpos)
          have hsub_f : (Finset.Icc 1 X).filter (fun n => V ≤ twoVal n ∨ (twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)) ⊆
              ((Finset.Icc 1 X).filter (fun n => V ≤ twoVal n)) ∪
              ((Finset.Icc 1 X).filter (fun n => twoVal n < V ∧ compParityVec m (stripTwos n) = fun _ => true)) := by
            intro n hn
            rcases Finset.mem_filter.mp hn with ⟨hI, h1 | h2⟩
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, h1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, h2⟩)
          have hnat := le_trans (Finset.card_le_card hsub_f) (Finset.card_union_le _ _)
          exact_mod_cast hnat
        exact le_trans hinc hunion
      have hbad_lt : probIcc X (fun n => compParityVec m (stripTwos n) = fun _ => true) < ε / 16 := by
        have h1 := probIcc_twoVal_ge_le_ev (m := V) hX1
        have h2 := probIcc_parityVec_all_true_le_ev (V := V) (m := m) hX1
        linarith only [hsub, h1, h2, hV_bd, h2m_small, hV_div, hε]
      rw [show probIcc X (fun n => compParityVec m (stripTwos n) ≠ fun _ => true) =
          probIcc X (fun n => ¬ (compParityVec m (stripTwos n) = fun _ => true)) from rfl,
        probIcc_compl_ev hX1]
      linarith only [hbad_lt]
    set Good : ℕ → Prop := fun n =>
      (compParityVec m (stripTwos n) ≠ fun _ => true) ∧
      (twoVal n + (syracuseVals (J_lo X) (stripTwos n)).sum ≤ k X ∧
       k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum)
    have hGood : 1 - ε / 8 < probIcc X Good := by
      have hi := probIcc_inter_ge_ev hX1 (fun n => compParityVec m (stripTwos n) ≠ fun _ => true)
        (fun n => twoVal n + (syracuseVals (J_lo X) (stripTwos n)).sum ≤ k X ∧
          k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum)
      linarith only [hi, hnot_bd, hconcX]
    have hshift_ok : J_lo_s X + m + 1 ≤ J_lo X := by dsimp only [J_lo_s]; omega
    have hm_sub_add : m - 1 + 1 = m := by omega
    have hprob_lo : probIcc X (fun n => ∀ j < J_hi X,
            ¬ hasSyrPat (m - 1) 2 (syracuseVals (m - 1 + 1) (syracuseIter j (stripTwos n)))) - ε / 8 <
        probIcc X (fun n => compMaxOddRun (k X) n < m) := by
      have hi := probIcc_inter_ge_ev hX1 Good (fun n => ∀ j < J_hi X,
        ¬ hasSyrPat (m - 1) 2 (syracuseVals (m - 1 + 1) (syracuseIter j (stripTwos n))))
      have hmono := probIcc_mono_ev X
        (P := fun n => Good n ∧ ∀ j < J_hi X,
          ¬ hasSyrPat (m - 1) 2 (syracuseVals (m - 1 + 1) (syracuseIter j (stripTwos n))))
        (Q := fun n => compMaxOddRun (k X) n < m) fun n hn ⟨⟨hnb, hlo, hhi⟩, hno⟩ => by
          rw [hm_sub_add] at hno
          exact (compHasOddRun_syr_sandwich_ev (Finset.mem_Icc.mp hn).1 hm2 hshift_ok hlo hhi).1 hnb hno
      linarith only [hi, hGood, hmono]
    have hprob_hi : probIcc X (fun n => compMaxOddRun (k X) n < m) <
        probIcc X (fun n => ∀ j < J_lo_s X,
            ¬ hasSyrPat (m - 1) 2 (syracuseVals (m - 1 + 1) (syracuseIter j (stripTwos n)))) + ε / 8 := by
      have hi := probIcc_inter_ge_ev hX1 Good (fun n => compMaxOddRun (k X) n < m)
      have hmono := probIcc_mono_ev X (P := fun n => Good n ∧ compMaxOddRun (k X) n < m)
        (Q := fun n => ∀ j < J_lo_s X,
          ¬ hasSyrPat (m - 1) 2 (syracuseVals (m - 1 + 1) (syracuseIter j (stripTwos n))))
        fun n hn ⟨⟨_, hlo, hhi⟩, hrun⟩ => by
          rw [hm_sub_add]
          exact (compHasOddRun_syr_sandwich_ev (Finset.mem_Icc.mp hn).1 hm2 hshift_ok hlo hhi).2 hrun
      linarith only [hi, hGood, hmono]
    have hJlos_x : (1 - 2 * δ) * x ≤ (J_lo_s X : ℝ) * (1 / 2 : ℝ) ^ m := by
      have h3 := mul_le_mul_of_nonneg_right hJlos_ge (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)
      have hrw : ((1 - 2 * δ) / 2) * (k X : ℝ) * (1 / 2 : ℝ) ^ m = (1 - 2 * δ) * x := by
        dsimp only [x]; rw [pow_succ]; ring
      rwa [hrw] at h3
    have hJhi_x : (J_hi X : ℝ) * (1 / 2 : ℝ) ^ m ≤ (1 + 2 * δ) * x := by
      have h1 : (J_hi X : ℝ) ≤ ((1 + δ) / 2) * (k X : ℝ) + 1 := by
        have := Nat.ceil_lt_add_one (show 0 ≤ ((1 + δ) / 2) * (k X : ℝ) by positivity)
        dsimp only [J_hi]; linarith only [this]
      have h2 : (J_hi X : ℝ) ≤ ((1 + 2 * δ) / 2) * (k X : ℝ) := by linarith only [h1, h4_div]
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m)
      have hrw : ((1 + 2 * δ) / 2) * (k X : ℝ) * (1 / 2 : ℝ) ^ m = (1 + 2 * δ) * x := by
        dsimp only [x]; rw [pow_succ]; ring
      rwa [hrw] at h3
    obtain ⟨hscale_p, hscale_m⟩ := exp_neg_scale_diff_le_ev hx_nn (by positivity : 0 ≤ 2 * δ) (by linarith only [hδ_quarter])
    have hexp_lo_ub : Real.exp (-((J_lo_s X : ℝ) * (1 / 2 : ℝ) ^ m)) ≤ Real.exp (-x) + 4 * δ := by
      have h1 : Real.exp (-((J_lo_s X : ℝ) * (1 / 2 : ℝ) ^ m)) ≤ Real.exp (-((1 - 2 * δ) * x)) :=
        Real.exp_le_exp.mpr (by linarith only [hJlos_x])
      linarith only [h1, (abs_le.mp hscale_m).2]
    have hexp_hi_lb : Real.exp (-x) - 4 * δ ≤ Real.exp (-((J_hi X : ℝ) * (1 / 2 : ℝ) ^ m)) := by
      have h1 : Real.exp (-((1 + 2 * δ) * x)) ≤ Real.exp (-((J_hi X : ℝ) * (1 / 2 : ℝ) ^ m)) :=
        Real.exp_le_exp.mpr (by linarith only [hJhi_x])
      linarith only [h1, (abs_le.mp hscale_p).1]
    have hg1 := (abs_lt.mp (hgu_hi m hm1)).1
    have hg2 := (abs_lt.mp (hgu_lo m hm1)).2
    rw [abs_lt]
    constructor <;> linarith only [hprob_lo, hprob_hi, hexp_lo_ub, hexp_hi_lb, hg1, hg2, hδ_ε, hε]
  -- Dispatch ALL `m ≥ 1` into the 3 regimes!
  intro m hm1
  set x : ℝ := (k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)
  by_cases hm_hi_case : m ≤ m_hi X
  · by_cases hx_case : x ≤ M_big
    · exact lt_trans (hmiddle m hm1 hm_hi_case hx_case) (by linarith only [hε])
    · set S_set := (Finset.Icc m (m_hi X)).filter (fun j => (k X : ℝ) * (1 / 2 : ℝ) ^ (j + 1) ≤ M_big)
      have hS_ne : S_set.Nonempty := ⟨m_hi X, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hm_hi_case, le_rfl⟩, by linarith only [hx_hi_lt1, hM_ge2]⟩⟩
      set m_cut := S_set.min' hS_ne
      have hm_cut_mem := Finset.mem_filter.mp (Finset.min'_mem S_set hS_ne)
      have hm_le_cut : m ≤ m_cut := (Finset.mem_Icc.mp hm_cut_mem.1).1
      have hcut_le_hi : m_cut ≤ m_hi X := (Finset.mem_Icc.mp hm_cut_mem.1).2
      have hcut_le_M : (k X : ℝ) * (1 / 2 : ℝ) ^ (m_cut + 1) ≤ M_big := hm_cut_mem.2
      have hm_lt_cut : m < m_cut := by
        by_contra hle
        have heq : m_cut = m := by omega
        rw [heq] at hcut_le_M
        exact hx_case hcut_le_M
      have hprev_gt : M_big < (k X : ℝ) * (1 / 2 : ℝ) ^ m_cut := by
        by_contra hle
        have hmem_prev : m_cut - 1 ∈ S_set := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by
            rw [show m_cut - 1 + 1 = m_cut by omega]; exact le_of_not_gt hle⟩
        have := Finset.min'_le S_set (m_cut - 1) hmem_prev; omega
      have hcut_gt_half : M_big / 2 < (k X : ℝ) * (1 / 2 : ℝ) ^ (m_cut + 1) := by
        rw [pow_succ, ← mul_assoc]; linarith only [hprev_gt]
      have hmid_cut := hmiddle m_cut (by omega) hcut_le_hi hcut_le_M
      have hprob_mono : probIcc X (fun n => compMaxOddRun (k X) n < m) ≤
          probIcc X (fun n => compMaxOddRun (k X) n < m_cut) :=
        probIcc_mono_ev X fun n _ h => lt_of_lt_of_le h hm_le_cut
      have hprob_nn := probIcc_nonneg_ev X (fun n => compMaxOddRun (k X) n < m)
      have hexp_cut : Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_cut + 1))) < ε / 4 :=
        lt_trans (Real.exp_lt_exp.mpr (by linarith only [hcut_gt_half])) hexp_M_half
      have hexp_m : Real.exp (-x) < ε / 4 :=
        lt_trans (Real.exp_lt_exp.mpr (by have := lt_of_not_ge hx_case; linarith only [this, hM_pos])) hexp_M_half
      have hexp_pos : 0 < Real.exp (-x) := Real.exp_pos _
      rw [abs_lt]
      have hmid_hi := (abs_lt.mp hmid_cut).2
      constructor <;> linarith only [hprob_nn, hprob_mono, hmid_hi, hexp_cut, hexp_m, hexp_pos, hε]
  · -- Huge-`m` regime (`m > m_hi X`): compare with `m_hi X`!
    have hhi_le_m : m_hi X ≤ m := by omega
    have hmid_hi := hmiddle (m_hi X) (by omega) le_rfl (by linarith only [hx_hi_lt1, hM_ge2])
    have hprob_mono : probIcc X (fun n => compMaxOddRun (k X) n < m_hi X) ≤
        probIcc X (fun n => compMaxOddRun (k X) n < m) :=
      probIcc_mono_ev X fun n _ h => lt_of_lt_of_le h hhi_le_m
    have hprob_le1 := probIcc_le_one_ev hX1 (fun n => compMaxOddRun (k X) n < m)
    have hx_le_xhi : x ≤ (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    have hexp_mono : Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1))) ≤ Real.exp (-x) :=
      Real.exp_le_exp.mpr (by linarith only [hx_le_xhi])
    have hexp_le1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [show (0 : ℝ) ≤ x by positivity])
    rw [abs_lt]
    have hmid_lo := (abs_lt.mp hmid_hi).1
    constructor <;> linarith only [hprob_mono, hprob_le1, hmid_lo, hexp_mono, hexp_le1, hexp_hi_sm, hε]

/-- Reusable dyadic Gumbel specialization `k_X = 2^{s_X}` → `exp(-2^{-(t + 1)})`. -/
private lemma comp_run_dyadic_of_gumbel_ev (F : ℕ → ℕ → ℕ)
    {s : ℕ → ℕ} (hs_top : Filter.Tendsto s Filter.atTop Filter.atTop)
    (hgumb : ∀ ε > 0, ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      |probIcc X (fun n => F (2 ^ (s X)) n < m) -
        Real.exp (-(((2 ^ (s X) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < ε)
    (t : ℤ) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => (F (2 ^ (s X)) n : ℤ) < (s X : ℤ) + t))
      Filter.atTop (nhds (Real.exp (-((2 : ℝ) ^ (-(t + 1)))))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hs_big : ∀ᶠ X : ℕ in Filter.atTop, (1 : ℤ) ≤ (s X : ℤ) + t := by
    filter_upwards [hs_top.eventually_ge_atTop (t.natAbs + 1)] with X hX; omega
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hs_big.and (hgumb ε hε))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hs1, hgu⟩ := hX₀ X hX
  set m : ℕ := ((s X : ℤ) + t).toNat
  have hm_eq : (m : ℤ) = (s X : ℤ) + t := Int.toNat_of_nonneg (by omega)
  have hspec := hgu m (by omega)
  have hprob_eq : probIcc X (fun n => (F (2 ^ (s X)) n : ℤ) < (s X : ℤ) + t) =
      probIcc X (fun n => F (2 ^ (s X)) n < m) :=
    probIcc_congr_ev X fun n _ => by rw [← hm_eq]; exact Int.ofNat_lt
  have hexp_eq : ((2 ^ (s X) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (-(t + 1)) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, inv_pow, ← zpow_natCast (2 : ℝ) (s X),
      ← zpow_natCast (2 : ℝ) (m + 1), ← zpow_neg, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [Real.dist_eq, hprob_eq, ← hexp_eq]
  exact hspec

/-- Reusable LLN `F (k X) n / log_2 (k X) → 1` from uniform shifted Gumbel `exp(-k * 2^{-(m+1)})`. -/
private lemma comp_run_lln_of_gumbel_ev (F : ℕ → ℕ → ℕ)
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hgumb : ∀ ε > 0, ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
      |probIcc X (fun n => F (k X) n < m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < ε)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        |(F (k X) n : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε))
      Filter.atTop (nhds 1) := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set m_lo : ℕ → ℕ := fun X => ⌈(1 - ε') * (Real.log (k X : ℝ) / Real.log 2)⌉₊
  set m_hi : ℕ → ℕ := fun X => ⌊(1 + ε') * (Real.log (k X : ℝ) / Real.log 2)⌋₊ + 1
  have hk_topR : Filter.Tendsto (fun X : ℕ => (k X : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hk_top
  have hlogk_top : Filter.Tendsto (fun X : ℕ => Real.log (k X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hk_topR
  have hx_lo_top : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m_lo X + 1)) Filter.atTop Filter.atTop := by
    have hpow_top : Filter.Tendsto (fun X : ℕ => (1 / 4 : ℝ) * (k X : ℝ) ^ ε') Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) ((tendsto_rpow_atTop hε'_pos).comp hk_topR)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hpow_top
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have h1m_nn : 0 ≤ 1 - ε' := by linarith only [hε'_half]
    have hlogk_nn : 0 ≤ Real.log (k X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ k X by omega))
    have hmlo_le : ((m_lo X + 1 : ℕ) : ℝ) ≤ (1 - ε') * (Real.log (k X : ℝ) / Real.log 2) + 2 := by
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ (1 - ε') * (Real.log (k X : ℝ) / Real.log 2) by positivity)
      rw [Nat.cast_add, Nat.cast_one]; dsimp only [m_lo]; linarith only [h1]
    have hpow_ge : (1 / 4 : ℝ) * (k X : ℝ) ^ (-(1 - ε')) ≤ (1 / 2 : ℝ) ^ (m_lo X + 1) := by
      have hlhs : (1 / 4 : ℝ) * (k X : ℝ) ^ (-(1 - ε')) = Real.exp (-(2 * Real.log 2 + (1 - ε') * Real.log (k X : ℝ))) := by
        calc (1 / 4 : ℝ) * (k X : ℝ) ^ (-(1 - ε'))
            = Real.exp (-(2 * Real.log 2)) * Real.exp (Real.log (k X : ℝ) * -(1 - ε')) := by
              rw [Real.rpow_def_of_pos hk_pos, Real.exp_neg, show 2 * Real.log 2 = Real.log 4 by
                rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num,
                Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
          _ = Real.exp (-(2 * Real.log 2 + (1 - ε') * Real.log (k X : ℝ))) := by
              rw [← Real.exp_add]; congr 1; ring
      have hrhs : (1 / 2 : ℝ) ^ (m_lo X + 1) = Real.exp (-(((m_lo X + 1 : ℕ) : ℝ) * Real.log 2)) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      rw [hlhs, hrhs]
      apply Real.exp_le_exp.mpr
      have hmul : ((m_lo X + 1 : ℕ) : ℝ) * Real.log 2 ≤ (1 - ε') * Real.log (k X : ℝ) + 2 * Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_right hmlo_le (le_of_lt hlog2_pos)
        have hrw : ((1 - ε') * (Real.log (k X : ℝ) / Real.log 2) + 2) * Real.log 2 =
            (1 - ε') * Real.log (k X : ℝ) + 2 * Real.log 2 := by field_simp [ne_of_gt hlog2_pos]
        linarith only [h1, hrw]
      linarith only [hmul]
    calc (1 / 4 : ℝ) * (k X : ℝ) ^ ε'
        = (k X : ℝ) * ((1 / 4 : ℝ) * (k X : ℝ) ^ (-(1 - ε'))) := by
          have : (k X : ℝ) ^ ε' = (k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-(1 - ε')) := by
            rw [← Real.rpow_add hk_pos]; congr 1; ring
          rw [this, Real.rpow_one]; ring
      _ ≤ (k X : ℝ) * (1 / 2 : ℝ) ^ (m_lo X + 1) := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hk_pos)
  have hx_hi_zero : Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1)) Filter.atTop (nhds 0) := by
    have hpow_zero : Filter.Tendsto (fun X : ℕ => (k X : ℝ) ^ (-ε')) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hε'_pos).comp hk_topR
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => by positivity) ?_ hpow_zero
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hk_pos : (0 : ℝ) < (k X : ℝ) := by exact_mod_cast (show 0 < k X by omega)
    have hmhi_ge : (1 + ε') * (Real.log (k X : ℝ) / Real.log 2) ≤ ((m_hi X + 1 : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one ((1 + ε') * (Real.log (k X : ℝ) / Real.log 2))
      dsimp only [m_hi]; push_cast; linarith only [h1]
    have hpow_le : (1 / 2 : ℝ) ^ (m_hi X + 1) ≤ (k X : ℝ) ^ (-(1 + ε')) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hk_pos]
      apply Real.exp_le_exp.mpr
      have hmul : (1 + ε') * Real.log (k X : ℝ) ≤ ((m_hi X + 1 : ℕ) : ℝ) * Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_right hmhi_ge (le_of_lt hlog2_pos)
        rwa [mul_div_assoc', div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h1
      linarith only [hmul]
    calc (k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1)
        ≤ (k X : ℝ) * (k X : ℝ) ^ (-(1 + ε')) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hk_pos)
      _ = (k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-(1 + ε')) := by rw [Real.rpow_one]
      _ = (k X : ℝ) ^ (-ε') := by rw [← Real.rpow_add hk_pos]; congr 1; ring
  have hexp_lo0 : Filter.Tendsto (fun X : ℕ => Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_lo X + 1)))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hx_lo_top)
  have hexp_hi1 : Filter.Tendsto (fun X : ℕ => Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1)))) Filter.atTop (nhds 1) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp (by simpa only [neg_zero] using hx_hi_zero.neg)
    rwa [Real.exp_zero] at h1
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have hmlo_ge1 : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ m_lo X := by
    filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
    have hpos : 0 < (1 - ε') * (Real.log (k X : ℝ) / Real.log 2) :=
      mul_pos (by linarith only [hε'_half]) (div_pos (Real.log_pos (by exact_mod_cast (show 1 < k X by omega))) hlog2_pos)
    exact Nat.ceil_pos.mpr hpos
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      1 ≤ X ∧ 2 ≤ k X ∧ 1 ≤ m_lo X ∧
      (∀ m : ℕ, 1 ≤ m → |probIcc X (fun n => F (k X) n < m) -
        Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < δ / 4) ∧
      Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_lo X + 1))) < δ / 4 ∧
      1 - δ / 4 < Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m_hi X + 1))) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hk_top.eventually_ge_atTop 2, hmlo_ge1,
      hgumb (δ / 4) (by positivity),
      hexp_lo0.eventually (gt_mem_nhds (show 0 < δ / 4 by positivity)),
      hexp_hi1.eventually (lt_mem_nhds (show 1 - δ / 4 < 1 by linarith only [hδ]))] with
      X hX1 hk2 hmlo hgu hlo hhi
    exact ⟨hX1, hk2, hmlo, hgu, hlo, hhi⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hk2, hmlo1, hgu, hlo_lt, hhi_gt⟩ := hX₀ X hX
  have hprob_hi : 1 - δ / 2 < probIcc X (fun n => F (k X) n < m_hi X) := by
    have h1 := (abs_lt.mp (hgu (m_hi X) (by dsimp only [m_hi]; omega))).1
    linarith only [h1, hhi_gt]
  have hprob_lo : probIcc X (fun n => F (k X) n < m_lo X) < δ / 2 := by
    have h1 := (abs_lt.mp (hgu (m_lo X) hmlo1)).2
    linarith only [h1, hlo_lt]
  have hprob_ge : 1 - δ / 2 < probIcc X (fun n => m_lo X ≤ F (k X) n) := by
    have hc := probIcc_compl_ev hX1 (fun n => F (k X) n < m_lo X)
    have hcongr : probIcc X (fun n => m_lo X ≤ F (k X) n) = probIcc X (fun n => ¬ (F (k X) n < m_lo X)) :=
      probIcc_congr_ev X fun n _ => by omega
    rw [hcongr, hc]; linarith only [hprob_lo]
  have hinter := probIcc_inter_ge_ev hX1 (fun n => m_lo X ≤ F (k X) n) (fun n => F (k X) n < m_hi X)
  have hmono_ev : probIcc X (fun n => m_lo X ≤ F (k X) n ∧ F (k X) n < m_hi X) ≤
      probIcc X (fun n => |(F (k X) n : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε) := by
    refine probIcc_mono_ev X fun n _ ⟨hge, hlt⟩ => ?_
    set L2 : ℝ := Real.log (k X : ℝ) / Real.log 2
    have hL2_pos : 0 < L2 := div_pos (Real.log_pos (by exact_mod_cast (show 1 < k X by omega))) hlog2_pos
    have hF_lo : (1 - ε') * L2 ≤ (F (k X) n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hge)
    have hF_hi : (F (k X) n : ℝ) ≤ (1 + ε') * L2 := by
      have h1 : F (k X) n ≤ ⌊(1 + ε') * L2⌋₊ := by
        change F (k X) n < ⌊(1 + ε') * L2⌋₊ + 1 at hlt; omega
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    rw [abs_le]
    have hdiv_lo : 1 - ε' ≤ (F (k X) n : ℝ) / L2 := (le_div_iff₀ hL2_pos).mpr hF_lo
    have hdiv_hi : (F (k X) n : ℝ) / L2 ≤ 1 + ε' := (div_le_iff₀ hL2_pos).mpr hF_hi
    constructor <;> linarith only [hdiv_lo, hdiv_hi, hε'_le]
  have hle1 := probIcc_le_one_ev hX1 (fun n => |(F (k X) n : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hprob_hi, hprob_ge, hinter, hmono_ev, hle1, hδ]

/-- **Dyadic Longest Odd Run Gumbel Law (`k_X = 2^{s_X}` → `exp(-2^{-(t + 1)})`)**. -/
theorem compressed_maxOddRun_gumbel_dyadic_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {s : ℕ → ℕ} (hs_top : Filter.Tendsto s Filter.atTop Filter.atTop)
    (hs_hor : ∀ᶠ X : ℕ in Filter.atTop, 2 ^ (s X) ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (t : ℤ) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => (compMaxOddRun (2 ^ (s X)) n : ℤ) < (s X : ℤ) + t))
      Filter.atTop (nhds (Real.exp (-((2 : ℝ) ^ (-(t + 1)))))) :=
  comp_run_dyadic_of_gumbel_ev compMaxOddRun hs_top
    (compressed_maxOddRun_gumbel_Icc hc0 hc_hi
      (Filter.tendsto_atTop_mono (fun _ => Nat.le_of_lt Nat.lt_two_pow_self) hs_top) hs_hor) t

/-- **Dyadic Longest Even Run Gumbel Law (`k_X = 2^{s_X}` → `exp(-2^{-(t + 1)})`)**. -/
theorem compressed_maxEvenRun_gumbel_dyadic_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {s : ℕ → ℕ} (hs_top : Filter.Tendsto s Filter.atTop Filter.atTop)
    (hs_hor : ∀ᶠ X : ℕ in Filter.atTop, 2 ^ (s X) ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    (t : ℤ) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => (compMaxEvenRun (2 ^ (s X)) n : ℤ) < (s X : ℤ) + t))
      Filter.atTop (nhds (Real.exp (-((2 : ℝ) ^ (-(t + 1)))))) :=
  comp_run_dyadic_of_gumbel_ev compMaxEvenRun hs_top
    (compressed_maxEvenRun_gumbel_Icc hc0 hc_hi
      (Filter.tendsto_atTop_mono (fun _ => Nat.le_of_lt Nat.lt_two_pow_self) hs_top) hs_hor) t

/-- **Compressed Longest Odd Run LLN on `[1, X]` (`4.82×` Past Terras)**. -/
theorem compressed_maxOddRun_lln_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        |(compMaxOddRun (k X) n : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε))
      Filter.atTop (nhds 1) :=
  comp_run_lln_of_gumbel_ev compMaxOddRun hk_top (compressed_maxOddRun_gumbel_Icc hc0 hc_hi hk_top hk_hor) hε

/-- **Compressed Longest Even Run LLN on `[1, X]` (`4.82×` Past Terras)**. -/
theorem compressed_maxEvenRun_lln_Icc
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        |(compMaxEvenRun (k X) n : ℝ) / (Real.log (k X : ℝ) / Real.log 2) - 1| ≤ ε))
      Filter.atTop (nhds 1) :=
  comp_run_lln_of_gumbel_ev compMaxEvenRun hk_top (compressed_maxEvenRun_gumbel_Icc hc0 hc_hi hk_top hk_hor) hε

/-- **Compressed Longest Odd Climbing Run Natural-Density-1 LLN (`4.82×` Past Terras)**. -/
theorem compressed_maxOddRun_lln_natDensityOne
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      |(compMaxOddRun ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
        (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε) :=
  lln_natDensityOne_of_monotone_Icc hc0 compMaxOddRun
    (fun _ _ _ hk => compMaxOddRun_mono_ev hk)
    (fun {_} htop hhor {_} hε' => compressed_maxOddRun_lln_Icc hc0 hc_hi htop hhor hε') hε

/-- **Compressed Longest Even Run Natural-Density-1 LLN (`4.82×` Past Terras)**. -/
theorem compressed_maxEvenRun_lln_natDensityOne
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      |(compMaxEvenRun ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
        (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε) :=
  lln_natDensityOne_of_monotone_Icc hc0 compMaxEvenRun
    (fun _ _ _ hk => compMaxEvenRun_mono_ev hk)
    (fun {_} htop hhor {_} hε' => compressed_maxEvenRun_lln_Icc hc0 hc_hi htop hhor hε') hε

/-- Reusable helper: minimum orbit lower bound on `[1, X]` for ALL compressed iterates up to `⌊c log X⌋₊`
(`0 < c < 2 / log(4/3)`): for ANY constant `B : ℕ`, `probIcc X (∀ t ≤ ⌊c log X⌋₊, B ≤ compIter t n) → 1`. -/
private lemma comp_min_orbit_ge_const_Icc_ev
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ)) (B : ℕ) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => ∀ t ≤ ⌊c * Real.log (X : ℝ)⌋₊, B ≤ compIter t n))
      Filter.atTop (nhds 1) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hc_half_lt : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
    have h2 : 2 / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) := by ring
    linarith only [hc_hi, h2]
  set δ : ℝ := min (1 / 4) ((1 / Real.log (4 / 3 : ℝ) - c / 2) / (2 * c))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith only [hc_half_lt]) (by positivity))
  have hδ_q : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_c : (1 + δ) * (c / 2) < 1 / Real.log (4 / 3 : ℝ) := by
    have h1 : δ ≤ (1 / Real.log (4 / 3 : ℝ) - c / 2) / (2 * c) := min_le_right _ _
    have h2 : δ * (2 * c) ≤ 1 / Real.log (4 / 3 : ℝ) - c / 2 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith only [h2, hc0, hc_half_lt]
  set c_syr : ℝ := ((1 + δ) * (c / 2) + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc_syr_gt : (1 + δ) * (c / 2) < c_syr := by dsimp only [c_syr]; linarith only [hδ_c]
  have hc_syr_pos : 0 < c_syr := by dsimp only [c_syr]; positivity
  have hc_syr_lt : c_syr < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_syr]; linarith only [hδ_c]
  set k : ℕ → ℕ := fun X => ⌊c * Real.log (X : ℝ)⌋₊
  have hk_top : Filter.Tendsto k Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 := Filter.Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  set J_hi : ℕ → ℕ := fun X => ⌈((1 + δ) / 2) * (k X : ℝ)⌉₊
  have hconc := comp_horizon_syr_sandwich_ev hc0 hδ0 (by linarith only [hδ_q]) hδ_c hk_top
    (Filter.Eventually.of_forall fun _ => le_rfl)
  obtain ⟨K_min, hK_min_pos, hmin_odd⟩ := probOddIcc_min_orbit_ge 1 le_rfl hc_syr_pos hc_syr_lt
  set γ : ℝ := (1 - c_syr * Real.log (4 / 3 : ℝ)) / 3
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; have := (lt_div_iff₀ hlog43_pos).mp hc_syr_lt; linarith only [this]
  -- Show `probIcc X (∀ j ≤ J_hi X, B ≤ syracuseIter j (stripTwos n)) → 1` via `probIcc_stripTwos_sub_le`!
  have hsyr_min_lim : Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => ∀ j ≤ J_hi X, B ≤ syracuseIter j (stripTwos n)))
      Filter.atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hpow0 : Filter.Tendsto (fun V : ℕ => 1 / (2 : ℝ) ^ V) Filter.atTop (nhds 0) := by
      simpa only [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    obtain ⟨V, hV⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
    have hV_bd : 1 / (2 : ℝ) ^ V < ε / 2 := hV V le_rfl
    have hfin : ∀ᶠ X : ℕ in Filter.atTop, ∀ v ∈ Finset.range V,
        |probOddIcc (X / 2 ^ v) (fun N => ∀ j ≤ J_hi X, B ≤ syracuseIter j N) - 1| ≤ ε / 2 := by
      rw [Filter.eventually_all_finset]
      intro v _
      have hdiv_top : Filter.Tendsto (fun X : ℕ => ((X / 2 ^ v : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]; intro b
        refine ⟨(⌈b⌉₊ + 1) * 2 ^ v, fun X hX => ?_⟩
        have h1 : ⌈b⌉₊ + 1 ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr hX
        exact le_trans (Nat.le_ceil b) (by exact_mod_cast (show ⌈b⌉₊ ≤ X / 2 ^ v by omega))
      have hpow_top : Filter.Tendsto (fun X : ℕ => ((X / 2 ^ v : ℕ) : ℝ) ^ γ) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hγ_pos).comp hdiv_top
      have herr0 : Filter.Tendsto (fun X : ℕ => K_min * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(1 : ℝ)))
          Filter.atTop (nhds 0) := by
        have ht : Filter.Tendsto (fun X : ℕ => (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(1 : ℝ)))
            Filter.atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop one_pos).comp (Real.tendsto_log_atTop.comp hdiv_top)
        simpa only [mul_zero] using ht.const_mul K_min
      have hgap : 0 < c_syr - (1 + δ) * (c / 2) := by linarith only [hc_syr_gt]
      have hlog_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      filter_upwards [Filter.eventually_ge_atTop (max (2 ^ (v + 2)) 10),
        hlog_top.eventually_ge_atTop ((c_syr * Real.log ((2 ^ (v + 1) : ℕ) : ℝ) + 4) / (c_syr - (1 + δ) * (c / 2))),
        hpow_top.eventually_ge_atTop ((B : ℝ) + 1),
        herr0.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))] with X hX hlogbig hBbig herr
      have h2v2 : 2 ^ (v + 2) ≤ X := le_trans (le_max_left _ _) hX
      have hdiv2 : 2 ≤ X / 2 ^ v := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by
        rw [pow_succ, pow_succ] at h2v2; omega)
      have hJhi_hor : J_hi X ≤ ⌊c_syr * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
        have hlog_div_ge : Real.log (X : ℝ) - Real.log ((2 ^ (v + 1) : ℕ) : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
          have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
          have h2pos : (0 : ℝ) < ((2 ^ (v + 1) : ℕ) : ℝ) := by positivity
          rw [← Real.log_div (ne_of_gt hXpos) (ne_of_gt h2pos)]
          refine Real.log_le_log (by positivity) ?_
          rw [div_le_iff₀ h2pos]
          have hnat : X ≤ (X / 2 ^ v) * 2 ^ (v + 1) := by
            have h1 := Nat.div_add_mod X (2 ^ v); have h2 := Nat.mod_lt X (Nat.two_pow_pos v)
            have h3 : 1 ≤ X / 2 ^ v := by omega
            rw [pow_succ]; nlinarith
          exact_mod_cast hnat
        have hk_real : (k X : ℝ) ≤ c * Real.log (X : ℝ) :=
          Nat.floor_le (mul_nonneg (le_of_lt hc0) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))))
        have hJhi_real : (J_hi X : ℝ) ≤ ((1 + δ) / 2) * (k X : ℝ) + 1 := by
          have := Nat.ceil_lt_add_one (show 0 ≤ ((1 + δ) / 2) * (k X : ℝ) by positivity)
          dsimp only [J_hi]; linarith only [this]
        have hmul_gap : c_syr * Real.log ((2 ^ (v + 1) : ℕ) : ℝ) + 4 ≤
            (c_syr - (1 + δ) * (c / 2)) * Real.log (X : ℝ) := by
          have h1 := (div_le_iff₀ hgap).mp hlogbig
          dsimp only [Function.comp_apply] at h1
          linarith only [h1]
        have h1 : ((1 + δ) / 2) * (k X : ℝ) ≤ (1 + δ) * (c / 2) * Real.log (X : ℝ) := by nlinarith only [hk_real, hδ0]
        exact Nat.le_floor (by nlinarith only [hJhi_real, h1, hlog_div_ge, hmul_gap, hc_syr_pos])
      have hbad := hmin_odd hdiv2 hJhi_hor
      rw [Nat.cast_one] at hbad
      have hbad_B : probOddIcc (X / 2 ^ v) (fun N => ¬ ∀ j ≤ J_hi X, B ≤ syracuseIter j N) ≤
          probOddIcc (X / 2 ^ v) (fun N => ∃ j ≤ J_hi X, (syracuseIter j N : ℝ) < ((X / 2 ^ v : ℕ) : ℝ) ^ γ) := by
        refine probOddIcc_mono _ fun N _ hnot => ?_
        have hex : ∃ j ≤ J_hi X, syracuseIter j N < B := by
          by_contra hall; refine hnot fun j hj => ?_; by_contra hlt; exact hall ⟨j, hj, by omega⟩
        rcases hex with ⟨j, hj, hlt⟩
        have hreal : (syracuseIter j N : ℝ) < (B : ℝ) := by exact_mod_cast hlt
        exact ⟨j, hj, by linarith only [hreal, hBbig]⟩
      have hcompl : probOddIcc (X / 2 ^ v) (fun N => ∀ j ≤ J_hi X, B ≤ syracuseIter j N) =
          1 - probOddIcc (X / 2 ^ v) (fun N => ¬ ∀ j ≤ J_hi X, B ≤ syracuseIter j N) := by
        have hΩ_pos : 0 < (oddIcc (X / 2 ^ v)).card := by rw [oddIcc_card_eq]; omega
        have hΩ_posR : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr hΩ_pos
        have hadd := Finset.card_filter_add_card_filter_not (s := oddIcc (X / 2 ^ v))
          (fun N => ∀ j ≤ J_hi X, B ≤ syracuseIter j N)
        have hreal : (((oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ≤ J_hi X, B ≤ syracuseIter j N)).card : ℝ) +
            (((oddIcc (X / 2 ^ v)).filter (fun N => ¬ ∀ j ≤ J_hi X, B ≤ syracuseIter j N)).card : ℝ) =
            ((oddIcc (X / 2 ^ v)).card : ℝ) := by exact_mod_cast hadd
        have hr1 : probOddIcc (X / 2 ^ v) (fun N => ∀ j ≤ J_hi X, B ≤ syracuseIter j N) =
            (((oddIcc (X / 2 ^ v)).filter (fun N => ∀ j ≤ J_hi X, B ≤ syracuseIter j N)).card : ℝ) /
              ((oddIcc (X / 2 ^ v)).card : ℝ) := by
          unfold probOddIcc; congr 1
          exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))
        have hr2 : probOddIcc (X / 2 ^ v) (fun N => ¬ ∀ j ≤ J_hi X, B ≤ syracuseIter j N) =
            (((oddIcc (X / 2 ^ v)).filter (fun N => ¬ ∀ j ≤ J_hi X, B ≤ syracuseIter j N)).card : ℝ) /
              ((oddIcc (X / 2 ^ v)).card : ℝ) := by
          unfold probOddIcc; congr 1
          exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))
        rw [hr1, hr2]; field_simp [ne_of_gt hΩ_posR]; linarith only [hreal]
      rw [hcompl, abs_le]
      have hnn := probOddIcc_nonneg (X / 2 ^ v) (fun N => ¬ ∀ j ≤ J_hi X, B ≤ syracuseIter j N)
      constructor <;> linarith only [hbad, hbad_B, herr, hnn]
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop 1).and hfin)
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨hX1, hfv⟩ := hX₀ X hX
    rw [Real.dist_eq]
    have hbd := probIcc_stripTwos_sub_le hX1 (fun N => ∀ j ≤ J_hi X, B ≤ syracuseIter j N)
      zero_le_one le_rfl (by positivity : (0 : ℝ) ≤ ε / 2)
      (fun v hv => hfv v (Finset.mem_range.mpr hv))
    linarith only [hbd, hV_bd]
  -- Combine `hsyr_min_lim` + `hconc` via `syracuseIter_min_le_compIter_ev`!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and
      ((hsyr_min_lim.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith only [hε]))).and
       (hconc.eventually (lt_mem_nhds (show 1 - ε / 2 < 1 by linarith only [hε])))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hminX, hconcX⟩ := hX₀ X hX
  have hinter := probIcc_inter_ge_ev hX1
    (fun n => ∀ j ≤ J_hi X, B ≤ syracuseIter j (stripTwos n))
    (fun n => twoVal n + (syracuseVals (⌊((1 - δ) / 2) * (k X : ℝ)⌋₊) (stripTwos n)).sum ≤ k X ∧
      k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum)
  have hmono := probIcc_mono_ev X
    (P := fun n => (∀ j ≤ J_hi X, B ≤ syracuseIter j (stripTwos n)) ∧
      (twoVal n + (syracuseVals (⌊((1 - δ) / 2) * (k X : ℝ)⌋₊) (stripTwos n)).sum ≤ k X ∧
       k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum))
    (Q := fun n => ∀ t ≤ k X, B ≤ compIter t n)
    fun n hn ⟨hmin_n, _, hhi_n⟩ t ht => by
      obtain ⟨j, hj, hle⟩ := syracuseIter_min_le_compIter_ev (Finset.mem_Icc.mp hn).1 (le_trans ht hhi_n)
      exact le_trans (hmin_n j hj) hle
  have hle1 := probIcc_le_one_ev hX1 (fun n => ∀ t ≤ k X, B ≤ compIter t n)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hminX, hconcX, hinter, hmono, hle1, hε]

/-- **Collatz Climbing-Streak Multiplier Theorem (`compressed_climbing_streak_multiplier_natDensityOne`, `4.82×` Past Terras)**:
for every `0 < c < 2 / log(4/3)` and `ε > 0`, with natural density `1` over `n ∈ ℕ`,
the longest odd climbing streak of length `L = compMaxOddRun ⌊c log n⌋₊ n` in `[0, ⌊c log n⌋₊)`
satisfies `|L / log_2 ⌊c log n⌋₊ - 1| ≤ ε` AND multiplies the iterate `compIter j n` by
`(3 / 2)^((1 ± ε) * log_2 ⌊c log n⌋₊)`. -/
theorem compressed_climbing_streak_multiplier_natDensityOne
    {c : ℝ} (hc0 : 0 < c) (hc_hi : c < 2 / Real.log (4 / 3 : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n : ℕ =>
      let k := ⌊c * Real.log (n : ℝ)⌋₊
      let L := compMaxOddRun k n
      |(L : ℝ) / (Real.log (k : ℝ) / Real.log 2) - 1| ≤ ε ∧
      ∃ j, j + L ≤ k ∧ (∀ r < L, compIter (j + r) n % 2 = 1) ∧
        (3 / 2 : ℝ) ^ ((1 - ε) * (Real.log (k : ℝ) / Real.log 2)) * (compIter j n : ℝ) ≤
          (compIter (j + L) n : ℝ) ∧
        (compIter (j + L) n : ℝ) ≤
          (3 / 2 : ℝ) ^ ((1 + ε) * (Real.log (k : ℝ) / Real.log 2)) * (compIter j n : ℝ)) := by
  set ε' : ℝ := min (ε / 4) (1 / 4)
  have hε'_pos : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'_4 : 4 * ε' ≤ ε := by have := min_le_left (ε / 4) (1 / 4); linarith only [this]
  have hε'_q : ε' ≤ 1 / 4 := min_le_right _ _
  -- Pick constant `B ≥ 1` with `1 + 1 / (3 * B) ≤ (3 / 2) ^ ε'`!
  have h32_gt1 : 1 < (3 / 2 : ℝ) ^ ε' := Real.one_lt_rpow (by norm_num) hε'_pos
  set B : ℕ := ⌈1 / (3 * ((3 / 2 : ℝ) ^ ε' - 1))⌉₊ + 1
  have hB1 : 1 ≤ B := by omega
  have hB_fac : (3 * (B : ℝ) + 1) / (2 * (B : ℝ)) ≤ (3 / 2 : ℝ) ^ (1 + ε') := by
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hdiff_pos : 0 < (3 / 2 : ℝ) ^ ε' - 1 := by linarith only [h32_gt1]
    have hB_ge : 1 / (3 * ((3 / 2 : ℝ) ^ ε' - 1)) ≤ (B : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈1 / (3 * ((3 / 2 : ℝ) ^ ε' - 1))⌉₊ ≤ B by omega))
    have hinv : 1 / (3 * (B : ℝ)) ≤ (3 / 2 : ℝ) ^ ε' - 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (B : ℝ))]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * ((3 / 2 : ℝ) ^ ε' - 1))).mp hB_ge
      linarith only [h1]
    have hlhs : (3 * (B : ℝ) + 1) / (2 * (B : ℝ)) = (3 / 2 : ℝ) * (1 + 1 / (3 * (B : ℝ))) := by
      field_simp [ne_of_gt hB_pos]
    rw [hlhs, Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (by linarith only [hinv]) (by norm_num)
  -- Deterministic lower bound along ANY odd climbing streak: `(3/2)^r * x ≤ compIter r x`!
  have hodd_lb : ∀ (x r : ℕ), (∀ i < r, compIter i x % 2 = 1) →
      (3 / 2 : ℝ) ^ r * (x : ℝ) ≤ (compIter r x : ℝ) := by
    intro x r
    induction r with
    | zero => intro _; simp [compIter_zero]
    | succ r ih =>
      intro hall
      have h1 := ih fun i hi => hall i (by omega)
      have hodd_r : compIter r x % 2 = 1 := hall r (by omega)
      rw [compIter_succ', compStep_odd hodd_r]
      have hstep_nat : 3 * compIter r x ≤ 2 * ((3 * compIter r x + 1) / 2) := by omega
      have hstep_R : (3 / 2 : ℝ) * (compIter r x : ℝ) ≤ (((3 * compIter r x + 1) / 2 : ℕ) : ℝ) := by
        have hR : 3 * (compIter r x : ℝ) ≤ 2 * (((3 * compIter r x + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hstep_nat
        linarith only [hR]
      calc (3 / 2 : ℝ) ^ (r + 1) * (x : ℝ)
          = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ r * (x : ℝ)) := by rw [pow_succ]; ring
        _ ≤ (3 / 2 : ℝ) * (compIter r x : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ (((3 * compIter r x + 1) / 2 : ℕ) : ℝ) := hstep_R
  -- Combine `compressed_maxOddRun_lln_natDensityOne` (at `ε'`) and `comp_min_orbit_ge_const_Icc_ev`!
  have hlln_d1 := (hasNatDensityOne_iff_tendsto_one _).mp
    (compressed_maxOddRun_lln_natDensityOne hc0 hc_hi hε'_pos)
  have hlln_prob : Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        |(compMaxOddRun ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
          (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε'))
      Filter.atTop (nhds 1) :=
    hlln_d1.congr fun X => by unfold probIcc; rfl
  have hmin_prob := comp_min_orbit_ge_const_Icc_ev hc0 hc_hi B
  refine hasNatDensityOne_of_probIcc_tendsto_one_ev ?_
  rw [Metric.tendsto_atTop]
  intro δ hδ
  -- Also exclude tiny `n ≤ N_0` where `⌊c log n⌋₊ < 2`!
  set N_min : ℕ := max 2 (⌈Real.exp (2 / c)⌉₊ + 1)
  have hN_small : Filter.Tendsto (fun X : ℕ => (N_min : ℝ) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (max 1 N_min)).and
      ((hlln_prob.eventually (lt_mem_nhds (show 1 - δ / 3 < 1 by linarith only [hδ]))).and
       ((hmin_prob.eventually (lt_mem_nhds (show 1 - δ / 3 < 1 by linarith only [hδ]))).and
        (hN_small.eventually (gt_mem_nhds (show 0 < δ / 3 by positivity))))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hXbig, hllnX, hminX, hNsm⟩ := hX₀ X hX
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXbig
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hgtN : 1 - δ / 3 < probIcc X (fun n => N_min < n) := by
    have hcompl : probIcc X (fun n => ¬ (N_min < n)) ≤ (N_min : ℝ) / (X : ℝ) := by
      have hr : probIcc X (fun n => ¬ (N_min < n)) =
          (((Finset.Icc 1 X).filter (fun n => ¬ (N_min < n))).card : ℝ) / (X : ℝ) := by
        unfold probIcc; congr 1
        exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
      rw [hr]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hXpos)
      have hsub : (Finset.Icc 1 X).filter (fun n => ¬ (N_min < n)) ⊆ Finset.Icc 1 N_min := fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hI, hle⟩
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, by omega⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
      exact_mod_cast hcard
    rw [probIcc_compl_ev hX1] at hcompl; linarith only [hcompl, hNsm]
  have hinter1 := probIcc_inter_ge_ev hX1
    (fun n => |(compMaxOddRun ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
      (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε')
    (fun n => ∀ t ≤ ⌊c * Real.log (X : ℝ)⌋₊, B ≤ compIter t n)
  have hinter2 := probIcc_inter_ge_ev hX1 (fun n => N_min < n)
    (fun n => |(compMaxOddRun ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
      (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε' ∧
      ∀ t ≤ ⌊c * Real.log (X : ℝ)⌋₊, B ≤ compIter t n)
  have hmono := probIcc_mono_ev X
    (P := fun n => N_min < n ∧
      (|(compMaxOddRun ⌊c * Real.log (n : ℝ)⌋₊ n : ℝ) /
        (Real.log (⌊c * Real.log (n : ℝ)⌋₊ : ℝ) / Real.log 2) - 1| ≤ ε' ∧
       ∀ t ≤ ⌊c * Real.log (X : ℝ)⌋₊, B ≤ compIter t n))
    (Q := fun n =>
      let k := ⌊c * Real.log (n : ℝ)⌋₊
      let L := compMaxOddRun k n
      |(L : ℝ) / (Real.log (k : ℝ) / Real.log 2) - 1| ≤ ε ∧
      ∃ j, j + L ≤ k ∧ (∀ r < L, compIter (j + r) n % 2 = 1) ∧
        (3 / 2 : ℝ) ^ ((1 - ε) * (Real.log (k : ℝ) / Real.log 2)) * (compIter j n : ℝ) ≤
          (compIter (j + L) n : ℝ) ∧
        (compIter (j + L) n : ℝ) ≤
          (3 / 2 : ℝ) ^ ((1 + ε) * (Real.log (k : ℝ) / Real.log 2)) * (compIter j n : ℝ))
    fun n hn ⟨hn_big, hlln_n, hmin_n⟩ => by
      dsimp only
      set kn := ⌊c * Real.log (n : ℝ)⌋₊
      set L := compMaxOddRun kn n
      have hn_le_X : n ≤ X := (Finset.mem_Icc.mp hn).2
      have hkn_le_X : kn ≤ ⌊c * Real.log (X : ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by exact_mod_cast hn_le_X)) (le_of_lt hc0))
      have hkn_ge2 : 2 ≤ kn := by
        have h1 : Real.exp (2 / c) < (n : ℝ) := by
          have ha := Nat.le_ceil (Real.exp (2 / c))
          have hb : (⌈Real.exp (2 / c)⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
            exact_mod_cast (show ⌈Real.exp (2 / c)⌉₊ + 1 ≤ n by have := le_max_right 2 (⌈Real.exp (2 / c)⌉₊ + 1); omega)
          linarith only [ha, hb]
        have h2 : 2 / c ≤ Real.log (n : ℝ) := by
          rw [← Real.log_exp (2 / c)]; exact Real.log_le_log (Real.exp_pos _) (le_of_lt h1)
        have h3 : 2 ≤ c * Real.log (n : ℝ) := by have := (div_le_iff₀ hc0).mp h2; linarith only [this]
        exact Nat.le_floor (by rw [Nat.cast_ofNat]; exact h3)
      set L2 : ℝ := Real.log (kn : ℝ) / Real.log 2
      have hL2_pos : 0 < L2 := div_pos (Real.log_pos (by exact_mod_cast (show 1 < kn by omega))) (Real.log_pos (by norm_num))
      have hL_lo : (1 - ε') * L2 ≤ (L : ℝ) := by
        have h1 : 1 - ε' ≤ (L : ℝ) / L2 := by linarith only [(abs_le.mp hlln_n).1]
        exact (le_div_iff₀ hL2_pos).mp h1
      have hL_hi : (L : ℝ) ≤ (1 + ε') * L2 := by
        have h1 : (L : ℝ) / L2 ≤ 1 + ε' := by linarith only [(abs_le.mp hlln_n).2]
        exact (div_le_iff₀ hL2_pos).mp h1
      refine ⟨le_trans hlln_n (by linarith only [hε'_4, hε'_pos]), ?_⟩
      obtain ⟨j, hjL, hall_odd⟩ := (le_compMaxOddRun_iff kn L n).mp le_rfl
      refine ⟨j, hjL, hall_odd, ?_, ?_⟩
      · -- Lower bound via `hodd_lb`!
        have hlb1 : (3 / 2 : ℝ) ^ L * (compIter j n : ℝ) ≤ (compIter (j + L) n : ℝ) := by
          have h1 := hodd_lb (compIter j n) L fun i hi => by
            rw [← compIter_add, add_comm]; exact hall_odd i hi
          rwa [← compIter_add, add_comm] at h1
        have hpow_le : (3 / 2 : ℝ) ^ ((1 - ε) * L2) ≤ (3 / 2 : ℝ) ^ L := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [hL_lo, hε'_4, hε'_pos, hL2_pos])
        exact le_trans (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hlb1
      · -- Upper bound via `comp_telescoping_bound` + `hB_fac`!
        have hall_B : ∀ i < L, B ≤ compIter i (compIter j n) := by
          intro i hi; rw [← compIter_add, add_comm]; exact hmin_n (j + i) (by omega)
        have htel := comp_telescoping_bound L (compIter j n) B hall_B
        have hodd_eq : compOddCount L (compIter j n) = L := by
          have haux : ∀ d ≤ L, compOddCount d (compIter j n) = d := by
            intro d hd; induction d with
            | zero => simp [compOddCount]
            | succ d ih =>
              rw [compOddCount_succ_right, ih (by omega), ← compIter_add, add_comm d j]
              have h1 : compIter (j + d) n % 2 = 1 := hall_odd d (by omega)
              have hne0 : compIter (j + d) n % 2 ≠ 0 := by omega
              simp only [hne0, ↓reduceIte]
          exact haux L le_rfl
        rw [hodd_eq, ← compIter_add, add_comm] at htel
        have htelR : (2 : ℝ) ^ L * (B : ℝ) ^ L * (compIter (j + L) n : ℝ) ≤
            (3 * (B : ℝ) + 1) ^ L * (compIter j n : ℝ) := by exact_mod_cast htel
        have hden_pos : (0 : ℝ) < (2 * (B : ℝ)) ^ L := by
          have : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1; positivity
        have hub1 : (compIter (j + L) n : ℝ) ≤ ((3 * (B : ℝ) + 1) / (2 * (B : ℝ))) ^ L * (compIter j n : ℝ) := by
          rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_pow]
          linarith only [htelR]
        have hub2 : ((3 * (B : ℝ) + 1) / (2 * (B : ℝ))) ^ L ≤ (3 / 2 : ℝ) ^ ((1 + ε) * L2) := by
          calc ((3 * (B : ℝ) + 1) / (2 * (B : ℝ))) ^ L
              ≤ ((3 / 2 : ℝ) ^ (1 + ε')) ^ L := pow_le_pow_left₀ (by positivity) hB_fac L
            _ = (3 / 2 : ℝ) ^ ((1 + ε') * (L : ℝ)) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
            _ ≤ (3 / 2 : ℝ) ^ ((1 + ε) * L2) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
                  have h1 : (1 + ε') * (L : ℝ) ≤ (1 + ε') * ((1 + ε') * L2) :=
                    mul_le_mul_of_nonneg_left hL_hi (by positivity)
                  have hsq : (1 + ε') * (1 + ε') ≤ 1 + ε := by nlinarith only [hε'_4, hε'_q, hε'_pos]
                  nlinarith only [h1, hsq, hL2_pos])
        exact le_trans hub1 (mul_le_mul_of_nonneg_right hub2 (Nat.cast_nonneg _))
  have hle1 : probIcc X (fun n =>
      let k := ⌊c * Real.log (n : ℝ)⌋₊
      let L := compMaxOddRun k n
      |(L : ℝ) / (Real.log (k : ℝ) / Real.log 2) - 1| ≤ ε ∧
      ∃ j, j + L ≤ k ∧ (∀ r < L, compIter (j + r) n % 2 = 1) ∧
        (3 / 2 : ℝ) ^ ((1 - ε) * (Real.log (k : ℝ) / Real.log 2)) * (compIter j n : ℝ) ≤
          (compIter (j + L) n : ℝ) ∧
        (compIter (j + L) n : ℝ) ≤
          (3 / 2 : ℝ) ^ ((1 + ε) * (Real.log (k : ℝ) / Real.log 2)) * (compIter j n : ℝ)) ≤ 1 :=
    probIcc_le_one_ev hX1 _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hllnX, hminX, hgtN, hinter1, hinter2, hmono, hle1, hδ]

end CompressedLongestRuns

/-!
## §3. Erdős–Rényi (1970) New Law of Large Numbers & Exact Maximal Upward-Excursion Thresholds (`4.82×` Past Terras)
-/

section ErdosRenyiNewLLN

/-- Maximum odd-step count over all length-`L` sliding windows `[j, j + L)` inside `[0, k)`. -/
def compWindowMaxOdd (k L n : ℕ) : ℕ :=
  (Finset.range (k + 1 - L)).sup (fun j => compOddCount L (compIter j n))

theorem compWindowMaxOdd_le_iff {k L m n : ℕ} (hLk : L ≤ k) :
    compWindowMaxOdd k L n ≤ m ↔ ∀ j, j + L ≤ k → compOddCount L (compIter j n) ≤ m := by
  unfold compWindowMaxOdd
  simp only [Finset.sup_le_iff, Finset.mem_range]
  constructor
  · intro h j hj; exact h j (by omega)
  · intro h j hj; exact h j (by omega)

private lemma compWindowMaxOdd_mono_k_ev {k₁ k₂ L n : ℕ} (hk : k₁ ≤ k₂) :
    compWindowMaxOdd k₁ L n ≤ compWindowMaxOdd k₂ L n := by
  unfold compWindowMaxOdd
  exact Finset.sup_mono (Finset.range_mono (by omega))

private lemma compWindowMaxOdd_le_L_ev (k L n : ℕ) : compWindowMaxOdd k L n ≤ L := by
  unfold compWindowMaxOdd
  rw [Finset.sup_le_iff]
  intro j _
  exact compOddCount_le L _

private lemma compWindowMaxOdd_succ_L_bounds_ev {k L n : ℕ} (hLk : L + 1 ≤ k) :
    compWindowMaxOdd (k - 1) L n ≤ compWindowMaxOdd k (L + 1) n ∧
    compWindowMaxOdd k (L + 1) n ≤ compWindowMaxOdd k L n + 1 := by
  constructor
  · unfold compWindowMaxOdd
    rw [Finset.sup_le_iff]
    intro j hj
    have hj_mem : j ∈ Finset.range (k + 1 - (L + 1)) := by
      rw [Finset.mem_range] at hj ⊢; omega
    have hstep : compOddCount L (compIter j n) ≤ compOddCount (L + 1) (compIter j n) := by
      rw [compOddCount_succ_right]; omega
    exact le_trans hstep (Finset.le_sup (f := fun j => compOddCount (L + 1) (compIter j n)) hj_mem)
  · unfold compWindowMaxOdd
    rw [Finset.sup_le_iff]
    intro j hj
    have hj_mem : j ∈ Finset.range (k + 1 - L) := by
      rw [Finset.mem_range] at hj ⊢; omega
    have hstep : compOddCount (L + 1) (compIter j n) ≤ compOddCount L (compIter j n) + 1 := by
      rw [compOddCount_succ_right]; split_ifs <;> omega
    exact le_trans hstep (Nat.add_le_add_right (Finset.le_sup (f := fun j => compOddCount L (compIter j n)) hj_mem) 1)

/-- Existence of the unique Erdős–Rényi root `α ∈ (1/2, 1)` of `binRate α = 1 / c` for `c > 1 / log 2`. -/
theorem exists_erdosRenyi_root {c : ℝ} (hc : 1 / Real.log 2 < c) :
    ∃ α : ℝ, 1 / 2 < α ∧ α < 1 ∧ binRate α = 1 / c := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := lt_trans (div_pos one_pos hlog2_pos) hc
  have hinv_pos : 0 < 1 / c := div_pos one_pos hc_pos
  have hinv_lt : 1 / c < Real.log 2 := by
    rw [div_lt_iff₀ hc_pos]
    have h1 := (div_lt_iff₀ hlog2_pos).mp hc
    linarith only [h1]
  have hcont : ContinuousOn binRate (Set.Icc (1 / 2 : ℝ) 1) :=
    continuousOn_binRate.mono (Set.Icc_subset_Icc_left (by norm_num))
  have hivt := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont
  have hmem : (1 / c) ∈ Set.Icc (binRate (1 / 2 : ℝ)) (binRate 1) := by
    rw [binRate_half, binRate_one]; exact ⟨le_of_lt hinv_pos, le_of_lt hinv_lt⟩
  obtain ⟨α, hα_mem, hα_eq⟩ := hivt hmem
  have hα_gt : 1 / 2 < α := by
    rcases eq_or_lt_of_le hα_mem.1 with h1 | h1
    · exfalso; rw [← h1, binRate_half] at hα_eq; linarith only [hinv_pos, hα_eq]
    · exact h1
  have hα_lt : α < 1 := by
    rcases eq_or_lt_of_le hα_mem.2 with h1 | h1
    · exfalso; rw [h1, binRate_one] at hα_eq; linarith only [hinv_lt, hα_eq]
    · exact h1
  exact ⟨α, hα_gt, hα_lt, hα_eq⟩

/-- **Erdős–Rényi (1970) Critical Density `erdosRenyiAlpha c`**:
equals `1` for `c ≤ 1 / log 2`, and the unique `α ∈ (1/2, 1)` solving `binRate α = 1 / c` for `c > 1 / log 2`. -/
noncomputable def erdosRenyiAlpha (c : ℝ) : ℝ :=
  if h : 1 / Real.log 2 < c then Classical.choose (exists_erdosRenyi_root h) else 1

theorem erdosRenyiAlpha_eq_one {c : ℝ} (hc : c ≤ 1 / Real.log 2) : erdosRenyiAlpha c = 1 := by
  unfold erdosRenyiAlpha
  have hnot : ¬ (1 / Real.log 2 < c) := not_lt.mpr hc
  simp only [hnot, ↓reduceDIte]

theorem erdosRenyiAlpha_spec {c : ℝ} (hc : 1 / Real.log 2 < c) :
    1 / 2 < erdosRenyiAlpha c ∧ erdosRenyiAlpha c < 1 ∧ binRate (erdosRenyiAlpha c) = 1 / c := by
  unfold erdosRenyiAlpha
  simp only [hc, ↓reduceDIte]
  exact Classical.choose_spec (exists_erdosRenyi_root hc)

theorem erdosRenyiAlpha_bounds {c : ℝ} (_hc : 0 < c) :
    1 / 2 < erdosRenyiAlpha c ∧ erdosRenyiAlpha c ≤ 1 := by
  by_cases h : 1 / Real.log 2 < c
  · obtain ⟨h1, h2, _⟩ := erdosRenyiAlpha_spec h; exact ⟨h1, le_of_lt h2⟩
  · rw [erdosRenyiAlpha_eq_one (le_of_not_gt h)]; norm_num

theorem binRate_erdosRenyiAlpha_le {c : ℝ} (hc : 0 < c) :
    binRate (erdosRenyiAlpha c) ≤ 1 / c := by
  by_cases h : 1 / Real.log 2 < c
  · exact le_of_eq (erdosRenyiAlpha_spec h).2.2
  · rw [erdosRenyiAlpha_eq_one (le_of_not_gt h), binRate_one]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hle : c ≤ 1 / Real.log 2 := le_of_not_gt h
    rw [le_div_iff₀ hc]
    have h1 := (le_div_iff₀ hlog2_pos).mp hle
    linarith only [h1]

theorem erdosRenyiAlpha_lt_iff {c p : ℝ} (hc : 0 < c) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    erdosRenyiAlpha c < p ↔ 1 / binRate p < c := by
  have hbr_pos : 0 < binRate p := by
    rw [← binRate_half]; exact binRate_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hp1, le_of_lt hp2⟩ hp1
  have hbr_lt : binRate p < Real.log 2 := by
    rw [← binRate_one]; exact binRate_strictMonoOn ⟨le_of_lt hp1, le_of_lt hp2⟩ ⟨by norm_num, le_rfl⟩ hp2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hlt
    have hc_gt : 1 / Real.log 2 < c := by
      by_contra hle
      rw [erdosRenyiAlpha_eq_one (le_of_not_gt hle)] at hlt
      linarith only [hlt, hp2]
    obtain ⟨hα1, hα2, hα_eq⟩ := erdosRenyiAlpha_spec hc_gt
    have hbr_lt' : 1 / c < binRate p := by
      rw [← hα_eq]
      exact binRate_strictMonoOn ⟨le_of_lt hα1, le_of_lt hα2⟩ ⟨le_of_lt hp1, le_of_lt hp2⟩ hlt
    rw [div_lt_iff₀ hbr_pos]
    have h1 := (div_lt_iff₀ hc).mp hbr_lt'
    linarith only [h1]
  · intro hgt
    have hc_gt : 1 / Real.log 2 < c := by
      have h1 : 1 / Real.log 2 < 1 / binRate p := one_div_lt_one_div_of_lt hbr_pos hbr_lt
      linarith only [h1, hgt]
    obtain ⟨hα1, hα2, hα_eq⟩ := erdosRenyiAlpha_spec hc_gt
    have hbr_lt' : binRate (erdosRenyiAlpha c) < binRate p := by
      rw [hα_eq, div_lt_iff₀ hc]
      have h1 := (div_lt_iff₀ hbr_pos).mp hgt
      linarith only [h1]
    by_contra hge
    have hmono := binRate_strictMonoOn.monotoneOn ⟨le_of_lt hp1, le_of_lt hp2⟩ ⟨le_of_lt hα1, le_of_lt hα2⟩ (le_of_not_gt hge)
    linarith only [hbr_lt', hmono]

theorem erdosRenyiAlpha_gt_iff {c p : ℝ} (hc : 0 < c) (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    p < erdosRenyiAlpha c ↔ c < 1 / binRate p := by
  have hbr_pos : 0 < binRate p := by
    rw [← binRate_half]; exact binRate_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hp1, le_of_lt hp2⟩ hp1
  have hbr_lt : binRate p < Real.log 2 := by
    rw [← binRate_one]; exact binRate_strictMonoOn ⟨le_of_lt hp1, le_of_lt hp2⟩ ⟨by norm_num, le_rfl⟩ hp2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro hgt
    by_cases h : 1 / Real.log 2 < c
    · obtain ⟨hα1, hα2, hα_eq⟩ := erdosRenyiAlpha_spec h
      have hbr_gt' : binRate p < 1 / c := by
        rw [← hα_eq]
        exact binRate_strictMonoOn ⟨le_of_lt hp1, le_of_lt hp2⟩ ⟨le_of_lt hα1, le_of_lt hα2⟩ hgt
      rw [lt_div_iff₀ hbr_pos]
      have h1 := (lt_div_iff₀ hc).mp hbr_gt'
      linarith only [h1]
    · have h1 : 1 / Real.log 2 < 1 / binRate p := one_div_lt_one_div_of_lt hbr_pos hbr_lt
      linarith only [h1, le_of_not_gt h]
  · intro hlt
    by_cases h : 1 / Real.log 2 < c
    · obtain ⟨hα1, hα2, hα_eq⟩ := erdosRenyiAlpha_spec h
      have hbr_gt' : binRate p < binRate (erdosRenyiAlpha c) := by
        rw [hα_eq, lt_div_iff₀ hc]
        have h1 := (lt_div_iff₀ hbr_pos).mp hlt
        linarith only [h1]
      by_contra hle
      have hmono := binRate_strictMonoOn.monotoneOn ⟨le_of_lt hα1, le_of_lt hα2⟩ ⟨le_of_lt hp1, le_of_lt hp2⟩ (le_of_not_gt hle)
      linarith only [hbr_gt', hmono]
    · rw [erdosRenyiAlpha_eq_one (le_of_not_gt h)]; exact hp2

/-- Exact compressed-Collatz upward-excursion critical duration `c_crit^T = 1 / binRate(log 2 / log 3) ≈ 28.828259`. -/
noncomputable def cCritCompressed : ℝ := 1 / binRate (Real.log 2 / Real.log 3)

/-- Exact Syracuse upward-excursion critical duration `c_crit^S = c_crit^T / (log 3 / log 2) ≈ 18.188607`. -/
noncomputable def cCritSyracuse : ℝ := cCritCompressed / (Real.log 3 / Real.log 2)

theorem cCritSyracuse_eq_inv_syrRate :
    cCritSyracuse = 1 / syrRate (Real.log 3 / Real.log 2) := by
  unfold cCritSyracuse cCritCompressed
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hge1 : 1 ≤ Real.log 3 / Real.log 2 := by
    rw [one_le_div hlog2_pos]; exact Real.log_le_log (by norm_num) (by norm_num)
  rw [syrRate_eq_mul_binRate hge1, one_div_div, div_div, mul_comm (binRate _)]

/-- Certified `6`-digit bracket `630929/1000000 < Real.log 2 / Real.log 3 < 630930/1000000`. -/
private lemma log2_div_log3_brackets_ev :
    (630929 / 1000000 : ℝ) < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < (630930 / 1000000 : ℝ) := by
  have h2lo := log2_gt_lo
  have h2hi := log2_lt_hi
  have h3lo := log3_gt_lo
  have h3hi := log3_lt_hi
  have h3pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1000000) h3pos]
    have hnum : (630929 : ℝ) * ((log3NumHi : ℝ) / 10 ^ 50) < ((log2NumLo : ℝ) / 10 ^ 50) * 1000000 := by
      norm_num [log2NumLo, log3NumHi]
    nlinarith only [h2lo, h3hi, hnum]
  · rw [div_lt_div_iff₀ h3pos (by norm_num : (0 : ℝ) < 1000000)]
    have hnum : ((log2NumHi : ℝ) / 10 ^ 50) * 1000000 < (630930 : ℝ) * ((log3NumLo : ℝ) / 10 ^ 50) := by
      norm_num [log2NumHi, log3NumLo]
    nlinarith only [h2hi, h3lo, hnum]

/-- Helper: `binRate p = p * log(2p) - (1 - p) * log(1 / (2(1 - p)))` for `p ∈ (0, 1)`. -/
private lemma binRate_eq_sub_log_inv_ev {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binRate p = p * Real.log (2 * p) - (1 - p) * Real.log (1 / (2 * (1 - p))) := by
  unfold binRate
  have h2p : 0 < 2 * p := by positivity
  have h21p : 0 < 2 * (1 - p) := by linarith only [hp1]
  have hnot0 : ¬ (p ≤ 0) := not_le.mpr hp0
  have hnot1 : ¬ (1 ≤ p) := not_le.mpr hp1
  simp only [hnot0, hnot1, ↓reduceIte]
  rw [Real.log_mul (by norm_num) (ne_of_gt hp0),
      Real.log_div one_ne_zero (ne_of_gt h21p), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) (by linarith only [hp1])]
  ring

/-- **Certified Rational Bracket for Compressed Upward-Excursion Critical Duration**:
`2882 / 100 < cCritCompressed < 2883 / 100` (`cCritCompressed = 28.828259...`). -/
theorem cCritCompressed_brackets :
    (2882 / 100 : ℝ) < cCritCompressed ∧ cCritCompressed < (2883 / 100 : ℝ) := by
  obtain ⟨hp_lo, hp_hi⟩ := log2_div_log3_brackets_ev
  set p := Real.log 2 / Real.log 3
  set q1 : ℝ := 630929 / 1000000
  set q2 : ℝ := 630930 / 1000000
  -- 3-term `atanh` bounds on `binRate q1` (lower) and `binRate q2` (upper)!
  have hbr_q1 : (100 / 2883 : ℝ) < binRate q1 := by
    rw [binRate_eq_sub_log_inv_ev (by dsimp only [q1]; norm_num) (by dsimp only [q1]; norm_num)]
    set t1 : ℝ := (2 * q1 - 1) / (2 * q1 + 1)
    set t2 : ℝ := (2 * q1 - 1) / (3 - 2 * q1)
    have hq1_eq1 : (1 + t1) / (1 - t1) = 2 * q1 := by dsimp only [t1, q1]; norm_num
    have hq1_eq2 : (1 + t2) / (1 - t2) = 1 / (2 * (1 - q1)) := by dsimp only [t2, q1]; norm_num
    have ht1_0 : 0 < t1 := by dsimp only [t1, q1]; norm_num
    have ht1_1 : t1 < 1 := by dsimp only [t1, q1]; norm_num
    have ht2_0 : 0 < t2 := by dsimp only [t2, q1]; norm_num
    have ht2_1 : t2 < 1 := by dsimp only [t2, q1]; norm_num
    have hlog1 : atanhPoly 3 t1 < Real.log (2 * q1) := by
      rw [← hq1_eq1]; exact atanhPoly_lt_log_div 3 ht1_0 ht1_1
    have hlog2 := log_div_lt_atanhPoly_add_tail 3 ht2_0 ht2_1
    rw [hq1_eq2] at hlog2
    have hnum : (100 / 2883 : ℝ) <
        q1 * atanhPoly 3 t1 - (1 - q1) * (atanhPoly 3 t2 + 2 * t2 ^ (2 * 3 + 1) / ((2 * 3 + 1 : ℝ) * (1 - t2 ^ 2))) := by
      unfold atanhPoly
      dsimp only [t1, t2, q1]
      norm_num [Finset.sum_range_succ]
    have hq1_pos : (0 : ℝ) < q1 := by dsimp only [q1]; norm_num
    have h1q1_pos : (0 : ℝ) < 1 - q1 := by dsimp only [q1]; norm_num
    exact lt_trans hnum (sub_lt_sub (mul_lt_mul_of_pos_left hlog1 hq1_pos) (mul_lt_mul_of_pos_left hlog2 h1q1_pos))
  have hbr_q2 : binRate q2 < (100 / 2882 : ℝ) := by
    rw [binRate_eq_sub_log_inv_ev (by dsimp only [q2]; norm_num) (by dsimp only [q2]; norm_num)]
    set t1 : ℝ := (2 * q2 - 1) / (2 * q2 + 1)
    set t2 : ℝ := (2 * q2 - 1) / (3 - 2 * q2)
    have hq2_eq1 : (1 + t1) / (1 - t1) = 2 * q2 := by dsimp only [t1, q2]; norm_num
    have hq2_eq2 : (1 + t2) / (1 - t2) = 1 / (2 * (1 - q2)) := by dsimp only [t2, q2]; norm_num
    have ht1_0 : 0 < t1 := by dsimp only [t1, q2]; norm_num
    have ht1_1 : t1 < 1 := by dsimp only [t1, q2]; norm_num
    have ht2_0 : 0 < t2 := by dsimp only [t2, q2]; norm_num
    have ht2_1 : t2 < 1 := by dsimp only [t2, q2]; norm_num
    have hlog1 := log_div_lt_atanhPoly_add_tail 3 ht1_0 ht1_1
    rw [hq2_eq1] at hlog1
    have hlog2 : atanhPoly 3 t2 < Real.log (1 / (2 * (1 - q2))) := by
      rw [← hq2_eq2]; exact atanhPoly_lt_log_div 3 ht2_0 ht2_1
    have hnum : q2 * (atanhPoly 3 t1 + 2 * t1 ^ (2 * 3 + 1) / ((2 * 3 + 1 : ℝ) * (1 - t1 ^ 2))) -
        (1 - q2) * atanhPoly 3 t2 < (100 / 2882 : ℝ) := by
      unfold atanhPoly
      dsimp only [t1, t2, q2]
      norm_num [Finset.sum_range_succ]
    have hq2_pos : (0 : ℝ) < q2 := by dsimp only [q2]; norm_num
    have h1q2_pos : (0 : ℝ) < 1 - q2 := by dsimp only [q2]; norm_num
    exact lt_trans (sub_lt_sub (mul_lt_mul_of_pos_left hlog1 hq2_pos) (mul_lt_mul_of_pos_left hlog2 h1q2_pos)) hnum
  have hq1_mem : q1 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by dsimp only [q1]; norm_num, by dsimp only [q1]; norm_num⟩
  have hq2_mem : q2 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by dsimp only [q2]; norm_num, by dsimp only [q2]; norm_num⟩
  have hp_mem : p ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_trans hq1_mem.1 (le_of_lt hp_lo), le_trans (le_of_lt hp_hi) hq2_mem.2⟩
  have hbr_lo : (100 / 2883 : ℝ) < binRate p :=
    lt_trans hbr_q1 (binRate_strictMonoOn hq1_mem hp_mem hp_lo)
  have hbr_hi : binRate p < (100 / 2882 : ℝ) :=
    lt_trans (binRate_strictMonoOn hp_mem hq2_mem hp_hi) hbr_q2
  have hbr_pos : 0 < binRate p := lt_trans (by norm_num) hbr_lo
  unfold cCritCompressed
  constructor
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 100) hbr_pos]; linarith only [hbr_hi]
  · rw [div_lt_div_iff₀ hbr_pos (by norm_num : (0 : ℝ) < 100)]; linarith only [hbr_lo]

/-- **Certified Rational Bracket for Syracuse Upward-Excursion Critical Duration**:
`1818 / 100 < cCritSyracuse < 1819 / 100` (`cCritSyracuse = 18.188607...`). -/
theorem cCritSyracuse_brackets :
    (1818 / 100 : ℝ) < cCritSyracuse ∧ cCritSyracuse < (1819 / 100 : ℝ) := by
  obtain ⟨hc_lo, hc_hi⟩ := cCritCompressed_brackets
  obtain ⟨hp_lo, hp_hi⟩ := log2_div_log3_brackets_ev
  have hrew : cCritSyracuse = cCritCompressed * (Real.log 2 / Real.log 3) := by
    unfold cCritSyracuse
    rw [div_div_eq_mul_div, mul_div_assoc]
  rw [hrew]
  constructor
  · have h1 : (2882 / 100 : ℝ) * (630929 / 1000000 : ℝ) < cCritCompressed * (Real.log 2 / Real.log 3) :=
      mul_lt_mul'' hc_lo hp_lo (by norm_num) (by norm_num)
    linarith only [h1]
  · have h1 : cCritCompressed * (Real.log 2 / Real.log 3) < (2883 / 100 : ℝ) * (630930 / 1000000 : ℝ) :=
      mul_lt_mul'' hc_hi hp_hi (by linarith only [hc_lo]) (by linarith only [hp_lo])
    linarith only [h1]

/-- Elementary 8-line Binomial Chernoff bound via `add_pow`:
for `M ≥ 1`, `p ∈ (1/2, 1)`, and `r` with `p * M ≤ r`,
`(∑_{j ∈ [r, M]} C(M, j)) * (1/2)^M ≤ exp(-M * binRate p)`. -/
private lemma binom_tail_le_exp_neg_binRate_ev {M r : ℕ} {p : ℝ}
    (hp1 : 1 / 2 < p) (hp2 : p < 1) (hr : p * (M : ℝ) ≤ (r : ℝ)) :
    (∑ j ∈ (Finset.range (M + 1)).filter (fun j => r ≤ j), ((Nat.choose M j : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ M ≤
      Real.exp (-(M : ℝ) * binRate p) := by
  have hp0 : 0 < p := by linarith only [hp1]
  have h1mp : 0 < 1 - p := by linarith only [hp2]
  set θ : ℝ := p / (1 - p)
  have hθ_gt1 : 1 < θ := (one_lt_div h1mp).mpr (by linarith only [hp1])
  have hθ_pos : 0 < θ := lt_trans zero_lt_one hθ_gt1
  have hsum_le : θ ^ r * (∑ j ∈ (Finset.range (M + 1)).filter (fun j => r ≤ j), ((Nat.choose M j : ℕ) : ℝ)) ≤
      (1 + θ) ^ M := by
    rw [Finset.mul_sum]
    calc (∑ j ∈ (Finset.range (M + 1)).filter (fun j => r ≤ j), θ ^ r * ((Nat.choose M j : ℕ) : ℝ))
        ≤ ∑ j ∈ (Finset.range (M + 1)).filter (fun j => r ≤ j), θ ^ j * ((Nat.choose M j : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hrj : r ≤ j := (Finset.mem_filter.mp hj).2
          exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_of_lt hθ_gt1) hrj) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ Finset.range (M + 1), θ ^ j * ((Nat.choose M j : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (θ + 1) ^ M := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => by simp only [one_pow, mul_one]
      _ = (1 + θ) ^ M := by rw [add_comm]
  have hθ_rpow : θ ^ (p * (M : ℝ)) ≤ θ ^ r := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hθ_gt1) hr
  have h1pθ : 1 + θ = 1 / (1 - p) := by dsimp only [θ]; field_simp [ne_of_gt h1mp]; ring
  have hmain : (∑ j ∈ (Finset.range (M + 1)).filter (fun j => r ≤ j), ((Nat.choose M j : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ M ≤
      ((1 / (2 * (1 - p))) ^ M) / (θ ^ (p * (M : ℝ))) := by
    have h1 : θ ^ (p * (M : ℝ)) * (∑ j ∈ (Finset.range (M + 1)).filter (fun j => r ≤ j), ((Nat.choose M j : ℕ) : ℝ)) ≤
        (1 / (1 - p)) ^ M := by
      rw [← h1pθ]
      exact le_trans (mul_le_mul_of_nonneg_right hθ_rpow (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) hsum_le
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hθ_pos _)]
    calc (∑ j ∈ (Finset.range (M + 1)).filter (fun j => r ≤ j), ((Nat.choose M j : ℕ) : ℝ)) * (1 / 2 : ℝ) ^ M *
            θ ^ (p * (M : ℝ))
        = (θ ^ (p * (M : ℝ)) * (∑ j ∈ (Finset.range (M + 1)).filter (fun j => r ≤ j), ((Nat.choose M j : ℕ) : ℝ))) *
            (1 / 2 : ℝ) ^ M := by ring
      _ ≤ (1 / (1 - p)) ^ M * (1 / 2 : ℝ) ^ M := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / (2 * (1 - p))) ^ M := by rw [← mul_pow]; congr 1; field_simp [ne_of_gt h1mp]
  have hrhs_eq : ((1 / (2 * (1 - p))) ^ M) / (θ ^ (p * (M : ℝ))) = Real.exp (-(M : ℝ) * binRate p) := by
    have hden_pos : 0 < 2 * (1 - p) := by positivity
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (div_pos one_pos hden_pos),
        Real.rpow_def_of_pos hθ_pos, ← Real.exp_sub]
    congr 1
    rw [binRate_eq_sub_log_inv_ev hp0 hp2, Real.log_div one_ne_zero (ne_of_gt hden_pos), Real.log_one, zero_sub]
    dsimp only [θ]
    rw [Real.log_div (ne_of_gt hp0) (ne_of_gt h1mp),
        show Real.log (2 * p) = Real.log 2 + Real.log p from Real.log_mul (by norm_num) (ne_of_gt hp0),
        show Real.log (2 * (1 - p)) = Real.log 2 + Real.log (1 - p) from Real.log_mul (by norm_num) (ne_of_gt h1mp)]
    ring
  rwa [hrhs_eq] at hmain

/-- **Shifted-Block Syracuse Sum TV Transfer (`syr_shifted_sum_tv_odd_Icc_ev`)**:
for any `0 < c_syr < 1 / log(4/3)`, there exists `K_sh > 0` such that for ALL `Y ≥ 2`,
ALL `i₀` with `(1/10) * log_2 Y ≤ i₀`, ALL `d` with `i₀ + d ≤ ⌊c_syr * log Y⌋₊`,
and EVERY predicate `E : ℕ → Prop`,
`|probOddIcc Y (E ∘ S_d ∘ syracuseIter i₀) - syrSumLaw d E| ≤ K_sh * (log Y)^(-2)`. -/
private lemma syr_shifted_sum_tv_odd_Icc_ev {c_syr : ℝ}
    (hc0 : 0 < c_syr) (hc_lt : c_syr < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K_sh : ℝ, 0 < K_sh ∧
      ∀ {Y i₀ d : ℕ}, 2 ≤ Y →
        (1 / 10 : ℝ) * Real.log (Y : ℝ) / Real.log 2 ≤ (i₀ : ℝ) →
        i₀ + d ≤ ⌊c_syr * Real.log (Y : ℝ)⌋₊ →
        ∀ E : ℕ → Prop,
          |probOddIcc Y (fun N => E (syracuseVals d (syracuseIter i₀ N)).sum) - syrSumLaw d E| ≤
            K_sh * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h := log2_lt_hi; have hnum : (log2NumHi : ℝ) / 10 ^ 50 < 1 := by norm_num [log2NumHi]
    linarith only [h, hnum]
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c' : ℝ := (c_syr + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c_syr < c' := by dsimp only [c']; linarith only [hc_lt]
  have hc'_pos : 0 < c' := lt_trans hc0 hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith only [hc_lt]
  set η : ℝ := min (1 / 4) (1 - c_syr / c')
  have hη_pos : 0 < η := lt_min (by norm_num) (by rw [sub_pos, div_lt_one hc'_pos]; exact hc'_gt)
  have hη_le_q : η ≤ 1 / 4 := min_le_left _ _
  have hη_le_c : η ≤ 1 - c_syr / c' := min_le_right _ _
  set δ : ℝ := 1 - c' * Real.log (4 / 3 : ℝ)
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; have := (lt_div_iff₀ hlog43_pos).mp hc'_lt; linarith only [this]
  obtain ⟨D_p, L_p, C_p, hD_p, hL_p, hC_p, hpush⟩ := dynamic_pushforward_transfer 2 (by omega)
  obtain ⟨D_t, L_t, C_t, hD_t, hL_t, hC_t, htv⟩ := tv_dynamic_dyadicOddMod3 2 (by omega)
  set D_max : ℝ := max D_p D_t
  have hD_max_pos : 0 < D_max := lt_of_lt_of_le hD_p (le_max_left _ _)
  set L_req : ℝ := max (max (4 * L_p / δ) (4 * L_t / δ)) (max 400 ((16 * D_max / δ) ^ (4 : ℕ)))
  set L_thr : ℝ := max (2 * L_req) (max 400 ((32 / η) ^ (4 : ℕ)))
  have hL_thr_ge400 : 400 ≤ L_thr := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL_thr_pos : 0 < L_thr := by linarith only [hL_thr_ge400]
  set C_dy : ℝ := C_p * (δ / 2) ^ (-(2 : ℝ)) + C_t * (δ / 4) ^ (-(2 : ℝ))
  have hC_dy_pos : 0 < C_dy := by
    have h1 : 0 < C_p * (δ / 2) ^ (-(2 : ℝ)) := mul_pos hC_p (Real.rpow_pos_of_pos (by positivity) _)
    have h2 : 0 < C_t * (δ / 4) ^ (-(2 : ℝ)) := mul_pos hC_t (Real.rpow_pos_of_pos (by positivity) _)
    linarith only [h1, h2]
  set K_sh : ℝ := max (L_thr ^ (2 : ℝ)) (C_dy * (1 - η / 2) ^ (-(2 : ℝ)) + 4)
  have hK_sh_pos : 0 < K_sh := lt_of_lt_of_le (Real.rpow_pos_of_pos hL_thr_pos _) (le_max_left _ _)
  refine ⟨K_sh, hK_sh_pos, fun {Y i₀ d} hY2 hi₀ hid E => ?_⟩
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr hY1
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  -- Elementary bound `log x ≤ 4 * x^(1/4)` for `x ≥ 1`.
  have hlog_quarter : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    intro x hx
    have hx0 : 0 < x := by linarith only [hx]
    have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 _)
    rw [Real.log_rpow hx0] at h1
    linarith only [h1]
  by_cases hlarge : L_thr ≤ Real.log (Y : ℝ)
  · have hL400 : 400 ≤ Real.log (Y : ℝ) := le_trans hL_thr_ge400 hlarge
    have hL_2req : 2 * L_req ≤ Real.log (Y : ℝ) := le_trans (le_max_left _ _) hlarge
    have hL_η : (32 / η) ^ (4 : ℕ) ≤ Real.log (Y : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlarge
    set K_shell : ℕ := ⌊2 * Real.log (Real.log (Y : ℝ)) / Real.log 2⌋₊ + 1
    have hK_log2_ge : 2 * Real.log (Real.log (Y : ℝ)) ≤ (K_shell : ℝ) * Real.log 2 := by
      have hfl := Nat.lt_floor_add_one (2 * Real.log (Real.log (Y : ℝ)) / Real.log 2)
      have h1 : 2 * Real.log (Real.log (Y : ℝ)) / Real.log 2 ≤ (K_shell : ℝ) := by
        dsimp only [K_shell]; push_cast; linarith only [hfl]
      exact (div_le_iff₀ hlog2_pos).mp h1
    have hK_log2_le : (K_shell : ℝ) * Real.log 2 + 2 ≤ (η / 2) * Real.log (Y : ℝ) := by
      have hq : 32 / η ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hL_η (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
        exact h
      have h32 : 32 ≤ η * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp hq; linarith only [this]
      have hloglog : Real.log (Real.log (Y : ℝ)) ≤ 4 * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) :=
        hlog_quarter _ (by linarith only [hL400])
      have hhalf : (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (Y : ℝ) := by
        rw [← Real.rpow_add hlogY_pos]
        calc (Real.log (Y : ℝ)) ^ (1 / 4 + 1 / 4 : ℝ)
            ≤ (Real.log (Y : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL400]) (by norm_num)
          _ = Real.log (Y : ℝ) := Real.rpow_one _
      have h2ll : 2 * Real.log (Real.log (Y : ℝ)) ≤ (η / 4) * Real.log (Y : ℝ) := by
        have ha : 2 * Real.log (Real.log (Y : ℝ)) ≤ 8 * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := by linarith only [hloglog]
        have hb : 8 * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) ≤
            (η / 4) * ((Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h32 (show 0 ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) by positivity)
          linarith only [this]
        have hc := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ η / 4 by positivity)
        linarith only [ha, hb, hc]
      have hK_fl : ((⌊2 * Real.log (Real.log (Y : ℝ)) / Real.log 2⌋₊ : ℕ) : ℝ) ≤
          2 * Real.log (Real.log (Y : ℝ)) / Real.log 2 :=
        Nat.floor_le (div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith only [hL400]))) (le_of_lt hlog2_pos))
      have hK_mul : (K_shell : ℝ) * Real.log 2 ≤ 2 * Real.log (Real.log (Y : ℝ)) + Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_right hK_fl (le_of_lt hlog2_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h1
        dsimp only [K_shell]; push_cast; linarith only [h1]
      have hηY : 32 ≤ η * Real.log (Y : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith only [hL400]) (by norm_num)
        have hle1 : (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (Y : ℝ) := by
          calc (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ)
              ≤ (Real.log (Y : ℝ)) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hL400]) (by norm_num)
            _ = Real.log (Y : ℝ) := Real.rpow_one _
        have := mul_le_mul_of_nonneg_left hle1 (le_of_lt hη_pos)
        linarith only [h32, this]
      linarith only [hK_mul, h2ll, hηY, hlog2_lt1]
    have h1η2_pos : 0 < 1 - η / 2 := by linarith only [hη_le_q]
    have hshells : ∀ k < K_shell,
        |probDyadicOddMod3 (Y / 2 ^ k) 0 0 (fun N => E (syracuseVals d (syracuseIter i₀ N)).sum) - syrSumLaw d E| ≤
          C_dy * (1 - η / 2) ^ (-(2 : ℝ)) * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by
      intro k hk
      set Xk := Y / 2 ^ k
      have hk_log2 : (k : ℝ) * Real.log 2 ≤ (K_shell : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt hk)) (le_of_lt hlog2_pos)
      have hdiv_ge : (Y : ℝ) / ((2 ^ k : ℕ) : ℝ) - 1 ≤ (Xk : ℝ) := by
        have hnat : Y < 2 ^ k * (Xk + 1) := by
          dsimp only [Xk]
          have := Nat.lt_div_mul_add (a := Y) (b := 2 ^ k) (Nat.two_pow_pos k)
          linarith only [this, Nat.mul_comm (Y / 2 ^ k) (2 ^ k)]
        have hR : (Y : ℝ) < ((2 ^ k : ℕ) : ℝ) * ((Xk : ℝ) + 1) := by exact_mod_cast hnat
        have h2k : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have hlt : (Y : ℝ) / ((2 ^ k : ℕ) : ℝ) < (Xk : ℝ) + 1 := (div_lt_iff₀ h2k).mpr (by linarith only [hR])
        linarith only [hlt]
      have h2k_le : ((2 ^ k : ℕ) : ℝ) ≤ Real.exp ((η / 2) * Real.log (Y : ℝ) - 2) := by
        have hcast : ((2 ^ k : ℕ) : ℝ) = Real.exp ((k : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]
        rw [hcast]; exact Real.exp_le_exp.mpr (by linarith only [hk_log2, hK_log2_le])
      have hratio_ge : Real.exp ((1 - η / 2) * Real.log (Y : ℝ) + 2) ≤ (Y : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        calc Real.exp ((1 - η / 2) * Real.log (Y : ℝ) + 2) * ((2 ^ k : ℕ) : ℝ)
            ≤ Real.exp ((1 - η / 2) * Real.log (Y : ℝ) + 2) * Real.exp ((η / 2) * Real.log (Y : ℝ) - 2) :=
              mul_le_mul_of_nonneg_left h2k_le (le_of_lt (Real.exp_pos _))
          _ = Real.exp (Real.log (Y : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ = (Y : ℝ) := Real.exp_log hY_pos
      have hexp_ge_sub : Real.exp ((1 - η / 2) * Real.log (Y : ℝ)) ≤ (Xk : ℝ) := by
        have hexp2 : (2 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith only [this]
        have h1 : Real.exp ((1 - η / 2) * Real.log (Y : ℝ)) * 2 ≤ Real.exp ((1 - η / 2) * Real.log (Y : ℝ) + 2) := by
          rw [Real.exp_add]; exact mul_le_mul_of_nonneg_left hexp2 (le_of_lt (Real.exp_pos _))
        have hge1 : 1 ≤ Real.exp ((1 - η / 2) * Real.log (Y : ℝ)) :=
          Real.one_le_exp (mul_nonneg (le_of_lt h1η2_pos) (le_of_lt hlogY_pos))
        linarith only [hdiv_ge, hratio_ge, h1, hge1]
      have hXk_pos : (0 : ℝ) < (Xk : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp_ge_sub
      have hlogXk_ge : (1 - η / 2) * Real.log (Y : ℝ) ≤ Real.log (Xk : ℝ) := by
        rw [← Real.log_exp ((1 - η / 2) * Real.log (Y : ℝ))]
        exact Real.log_le_log (Real.exp_pos _) hexp_ge_sub
      have hlogXk_le : Real.log (Xk : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log hXk_pos (by exact_mod_cast Nat.div_le_self Y (2 ^ k))
      have hlogXk_ge_req : L_req ≤ Real.log (Xk : ℝ) := by
        have h1 : (1 / 2 : ℝ) ≤ 1 - η / 2 := by linarith only [hη_le_q]
        have h2 : (1 / 2 : ℝ) * Real.log (Y : ℝ) ≤ (1 - η / 2) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hlogY_pos)
        linarith only [hL_2req, h2, hlogXk_ge]
      have hlogXk_400 : 400 ≤ Real.log (Xk : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogXk_ge_req
      have hlogXk_pos : 0 < Real.log (Xk : ℝ) := by linarith only [hlogXk_400]
      -- Verify `i₀ + d ≤ c' * log Xk`, `D_max * sqrt(log Xk * log log Xk) ≤ (δ / 4) * log Xk`, and `(2/5)*tvBeta*log Xk ≤ i₀`!
      have hid_le : ((i₀ : ℝ) + (d : ℝ)) ≤ c' * Real.log (Xk : ℝ) := by
        have h1 : ((i₀ : ℝ) + (d : ℝ)) ≤ c_syr * Real.log (Y : ℝ) := by
          have := le_trans (Nat.cast_le.mpr hid) (Nat.floor_le (by positivity))
          push_cast at this; exact this
        have h2 : c_syr ≤ c' * (1 - η / 2) := by
          have ha : c_syr / c' ≤ 1 - η := by linarith only [hη_le_c]
          have hb : c_syr ≤ (1 - η) * c' := (div_le_iff₀ hc'_pos).mp ha
          nlinarith only [hb, hη_pos, hc'_pos]
        have h3 : c_syr * Real.log (Y : ℝ) ≤ c' * ((1 - η / 2) * Real.log (Y : ℝ)) := by
          have := mul_le_mul_of_nonneg_right h2 (le_of_lt hlogY_pos); linarith only [this]
        have h4 := mul_le_mul_of_nonneg_left hlogXk_ge (le_of_lt hc'_pos)
        linarith only [h1, h3, h4]
      have hrt_le : D_max * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
          (δ / 4) * Real.log (Xk : ℝ) := by
        have hL_D : (16 * D_max / δ) ^ (4 : ℕ) ≤ Real.log (Xk : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogXk_ge_req
        have hq : 16 * D_max / δ ≤ (Real.log (Xk : ℝ)) ^ (1 / 4 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity) hL_D (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] at h
          exact h
        have h16D : 16 * D_max ≤ δ * (Real.log (Xk : ℝ)) ^ (1 / 4 : ℝ) := by
          have := (div_le_iff₀ hδ_pos).mp hq; linarith only [this]
        have hll : Real.log (Real.log (Xk : ℝ)) ≤ 4 * (Real.log (Xk : ℝ)) ^ (1 / 4 : ℝ) :=
          hlog_quarter _ (by linarith only [hlogXk_400])
        have hrt_sq : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤
            (2 * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 := by
          have ha := mul_le_mul_of_nonneg_left hll (le_of_lt hlogXk_pos)
          have hb : Real.log (Xk : ℝ) * (4 * (Real.log (Xk : ℝ)) ^ (1 / 4 : ℝ)) =
              4 * (Real.log (Xk : ℝ)) ^ (5 / 4 : ℝ) := by
            have : Real.log (Xk : ℝ) * (Real.log (Xk : ℝ)) ^ (1 / 4 : ℝ) = (Real.log (Xk : ℝ)) ^ (5 / 4 : ℝ) := by
              rw [← Real.rpow_one_add' (le_of_lt hlogXk_pos) (by norm_num)]; norm_num
            linarith only [this]
          have hc : (2 * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 = 4 * (Real.log (Xk : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [mul_pow, ← Real.rpow_natCast ((Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ)) 2,
              ← Real.rpow_mul (le_of_lt hlogXk_pos)]
            norm_num
          have hd : (Real.log (Xk : ℝ)) ^ (5 / 4 : ℝ) ≤ (Real.log (Xk : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogXk_400]) (by norm_num)
          linarith only [ha, hb, hc, hd]
        have hrt_bd : Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
            2 * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ) := by
          calc Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)))
              ≤ Real.sqrt ((2 * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ)) ^ 2) := Real.sqrt_le_sqrt hrt_sq
            _ = 2 * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ) := Real.sqrt_sq (by positivity)
        calc D_max * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)))
            ≤ D_max * (2 * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hrt_bd (le_of_lt hD_max_pos)
          _ = (1 / 8 : ℝ) * (16 * D_max) * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ) := by ring
          _ ≤ (1 / 8 : ℝ) * (δ * (Real.log (Xk : ℝ)) ^ (1 / 4 : ℝ)) * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h16D (by norm_num)) (by positivity)
          _ = (δ / 8) * ((Real.log (Xk : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (Xk : ℝ)) ^ (3 / 4 : ℝ)) := by ring
          _ = (δ / 8) * Real.log (Xk : ℝ) := by rw [← Real.rpow_add hlogXk_pos]; norm_num
          _ ≤ (δ / 4) * Real.log (Xk : ℝ) := by nlinarith only [hδ_pos, hlogXk_pos]
      set L_cur : ℝ := (d : ℝ) * Real.log (4 / 3 : ℝ) + (δ / 2) * Real.log (Xk : ℝ)
      set L_term : ℝ := (δ / 4) * Real.log (Xk : ℝ)
      have hL_cur_ge_half : (δ / 2) * Real.log (Xk : ℝ) ≤ L_cur := by
        dsimp only [L_cur]
        have hnn : 0 ≤ (d : ℝ) * Real.log (4 / 3 : ℝ) := by positivity
        linarith only [hnn]
      have hL_term_ge : L_t ≤ L_term := by
        have h1 : 4 * L_t / δ ≤ Real.log (Xk : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogXk_ge_req
        have h2 := (div_le_iff₀ hδ_pos).mp h1
        dsimp only [L_term]; linarith only [h2]
      have hL_cur_ge : L_p ≤ L_cur := by
        have h1 : 4 * L_p / δ ≤ Real.log (Xk : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogXk_ge_req
        have h2 := (div_le_iff₀ hδ_pos).mp h1
        have hmul : (δ / 2) * Real.log (Xk : ℝ) = (Real.log (Xk : ℝ) * δ) / 2 := by ring
        linarith only [h2, hL_cur_ge_half, hmul, hL_p]
      have hslack_p : L_cur + D_p * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
          Real.log (Xk : ℝ) - (i₀ : ℝ) * Real.log (4 / 3 : ℝ) := by
        have hDp_le : D_p * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
            D_max * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
        have hid_log : ((i₀ : ℝ) + (d : ℝ)) * Real.log (4 / 3 : ℝ) ≤ c' * Real.log (Xk : ℝ) * Real.log (4 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right hid_le (le_of_lt hlog43_pos)
        have hδ_mul : δ * Real.log (Xk : ℝ) = Real.log (Xk : ℝ) - c' * Real.log (Xk : ℝ) * Real.log (4 / 3 : ℝ) := by
          dsimp only [δ]; ring
        have hdist : ((i₀ : ℝ) + (d : ℝ)) * Real.log (4 / 3 : ℝ) =
            (i₀ : ℝ) * Real.log (4 / 3 : ℝ) + (d : ℝ) * Real.log (4 / 3 : ℝ) := by ring
        have hδlog_nn : 0 ≤ δ * Real.log (Xk : ℝ) := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hlogXk_pos)
        dsimp only [L_cur, L_term] at hrt_le ⊢
        linarith only [hDp_le, hrt_le, hid_log, hδ_mul, hdist, hδlog_nn]
      have hi₀_ge : (2 / 5 : ℝ) * tvBeta * Real.log (Xk : ℝ) ≤ (i₀ : ℝ) := by
        have h1 : (2 / 5 : ℝ) * tvBeta * Real.log (Xk : ℝ) = (2 / 25 : ℝ) * Real.log (Xk : ℝ) / Real.log 2 := by
          unfold tvBeta; ring
        rw [h1]
        have h2 : (2 / 25 : ℝ) * Real.log (Xk : ℝ) / Real.log 2 ≤ (1 / 10 : ℝ) * Real.log (Y : ℝ) / Real.log 2 := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
          linarith only [hlogXk_le, hlogXk_pos]
        linarith only [h2, hi₀]
      have hterm_bd : ∀ (Y' m' : ℕ) (Z' : ZMod (3 ^ m')),
          L_cur ≤ Real.log (Y' : ℝ) → Real.log (Y' : ℝ) ≤ Real.log (Xk : ℝ) →
          m' ≤ ⌊Real.sqrt (Real.log (Y' : ℝ))⌋₊ →
          |probDyadicOddMod3 Y' m' Z' (fun M => E (syracuseVals d M).sum) - syrSumLaw d E| ≤
            C_t * L_term ^ (-(2 : ℝ)) := by
        intro Y' m' Z' hY'_lo hY'_hi hm'
        have hY'_ge400 : 400 ≤ Real.log (Y' : ℝ) := le_trans (le_trans hL_p hL_cur_ge) hY'_lo
        have hrt_mono : Real.sqrt (Real.log (Y' : ℝ) * Real.log (Real.log (Y' : ℝ))) ≤
            Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) := by
          refine Real.sqrt_le_sqrt (mul_le_mul hY'_hi
            (Real.log_le_log (by linarith only [hY'_ge400]) hY'_hi)
            (Real.log_nonneg (by linarith only [hY'_ge400])) (le_of_lt hlogXk_pos))
        have hDt_le : D_t * Real.sqrt (Real.log (Y' : ℝ) * Real.log (Real.log (Y' : ℝ))) ≤
            (δ / 4) * Real.log (Xk : ℝ) :=
          le_trans (mul_le_mul (le_max_right D_p D_t) hrt_mono (Real.sqrt_nonneg _) (le_of_lt hD_max_pos)) hrt_le
        have hslack_t : L_term + D_t * Real.sqrt (Real.log (Y' : ℝ) * Real.log (Real.log (Y' : ℝ))) ≤
            Real.log (Y' : ℝ) - (d : ℝ) * Real.log (4 / 3 : ℝ) := by
          dsimp only [L_term, L_cur] at *
          linarith only [hY'_lo, hDt_le]
        exact htv hL_term_ge hslack_t hm' Z' E
      have hres := hpush hL_cur_ge hslack_p (Or.inr hi₀_ge) (Nat.zero_le _) (0 : ZMod (3 ^ 0))
        (fun M => E (syracuseVals d M).sum) (syrSumLaw d E) (C_t * L_term ^ (-(2 : ℝ)))
        (syrSumLaw_nonneg d E) (syrSumLaw_le_one d E) (by positivity) hterm_bd
      have hL_cur_rpow : L_cur ^ (-(2 : ℝ)) ≤ ((δ / 2) * Real.log (Xk : ℝ)) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hL_cur_ge_half (by norm_num)
      have hrw1 : ((δ / 2) * Real.log (Xk : ℝ)) ^ (-(2 : ℝ)) =
          (δ / 2) ^ (-(2 : ℝ)) * (Real.log (Xk : ℝ)) ^ (-(2 : ℝ)) :=
        Real.mul_rpow (by positivity) (le_of_lt hlogXk_pos)
      have hrw2 : L_term ^ (-(2 : ℝ)) = (δ / 4) ^ (-(2 : ℝ)) * (Real.log (Xk : ℝ)) ^ (-(2 : ℝ)) := by
        dsimp only [L_term]; exact Real.mul_rpow (by positivity) (le_of_lt hlogXk_pos)
      have hlogXk_rpow : (Real.log (Xk : ℝ)) ^ (-(2 : ℝ)) ≤
          (1 - η / 2) ^ (-(2 : ℝ)) * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by
        rw [← Real.mul_rpow (le_of_lt h1η2_pos) (le_of_lt hlogY_pos)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hlogXk_ge (by norm_num)
      have hstep1 : C_p * L_cur ^ (-(2 : ℝ)) + C_t * L_term ^ (-(2 : ℝ)) ≤
          C_dy * (Real.log (Xk : ℝ)) ^ (-(2 : ℝ)) := by
        have ha := mul_le_mul_of_nonneg_left hL_cur_rpow (le_of_lt hC_p)
        rw [hrw1] at ha; rw [hrw2]; dsimp only [C_dy]; linarith only [ha]
      have hstep2 : C_dy * (Real.log (Xk : ℝ)) ^ (-(2 : ℝ)) ≤
          C_dy * (1 - η / 2) ^ (-(2 : ℝ)) * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hlogXk_rpow (le_of_lt hC_dy_pos); linarith only [this]
      exact le_trans hres (le_trans hstep1 hstep2)
    have hlift := probOddIcc_sub_le_of_dyadic hY1 (fun N => E (syracuseVals d (syracuseIter i₀ N)).sum)
      (syrSumLaw_nonneg d E) (syrSumLaw_le_one d E) (by positivity) hshells
    -- Bound the core shell `(oddIcc (Y / 2^K_shell)).card / (oddIcc Y).card ≤ 4 * (log Y)^(-2)`!
    have hcore : ((oddIcc (Y / 2 ^ K_shell)).card : ℝ) / ((oddIcc Y).card : ℝ) ≤
        4 * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by
      rw [oddIcc_card_eq, oddIcc_card_eq]
      have hden_ge : (Y : ℝ) / 2 ≤ (((Y + 1) / 2 : ℕ) : ℝ) := by
        have hnat : Y ≤ 2 * ((Y + 1) / 2) := by omega
        have hR : (Y : ℝ) ≤ 2 * (((Y + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith only [hR]
      have hnum_le : (((Y / 2 ^ K_shell + 1) / 2 : ℕ) : ℝ) ≤ (Y : ℝ) / ((2 ^ K_shell : ℕ) : ℝ) + 1 := by
        have hnat1 : (Y / 2 ^ K_shell + 1) / 2 ≤ Y / 2 ^ K_shell + 1 := Nat.div_le_self _ 2
        have hR1 : (((Y / 2 ^ K_shell + 1) / 2 : ℕ) : ℝ) ≤ ((Y / 2 ^ K_shell : ℕ) : ℝ) + 1 := by exact_mod_cast hnat1
        have hR2 : ((Y / 2 ^ K_shell : ℕ) : ℝ) ≤ (Y : ℝ) / ((2 ^ K_shell : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self Y (2 ^ K_shell)
        linarith only [hR1, hR2]
      have h2K_ge : (Real.log (Y : ℝ)) ^ (2 : ℝ) ≤ ((2 ^ K_shell : ℕ) : ℝ) := by
        rw [Real.rpow_def_of_pos hlogY_pos,
            show ((2 ^ K_shell : ℕ) : ℝ) = Real.exp ((K_shell : ℝ) * Real.log 2) by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.exp_nat_mul, Real.exp_log (by norm_num)]]
        exact Real.exp_le_exp.mpr (by linarith only [hK_log2_ge])
      have hY_ge : (Real.log (Y : ℝ)) ^ (2 : ℝ) ≤ (Y : ℝ) := by
        rw [Real.rpow_def_of_pos hlogY_pos]
        conv_rhs => rw [← Real.exp_log hY_pos]
        apply Real.exp_le_exp.mpr
        have hll := hlog_quarter (Real.log (Y : ℝ)) (by linarith only [hL400])
        have hpow_le : (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (Y : ℝ)) / 8 := by
          have h1 : (8 : ℝ) ^ (4 : ℕ) ≤ (Real.log (Y : ℝ)) ^ (3 : ℕ) := by
            have h400 : (400 : ℝ) ^ (3 : ℕ) ≤ (Real.log (Y : ℝ)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) hL400 3
            linarith only [h400, show (8 : ℝ) ^ (4 : ℕ) ≤ (400 : ℝ) ^ (3 : ℕ) by norm_num]
          have h2 : (8 : ℝ) ≤ (Real.log (Y : ℝ)) ^ (3 / 4 : ℝ) := by
            have h := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast (8 : ℝ) 4, ← Real.rpow_natCast (Real.log (Y : ℝ)) 3,
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (le_of_lt hlogY_pos)] at h
            norm_num at h; exact h
          have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (Real.log (Y : ℝ)) ^ (1 / 4 : ℝ) by positivity)
          rw [← Real.rpow_add hlogY_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at h3
          linarith only [h3]
        linarith only [hll, hpow_le]
      have hinv2K : (1 : ℝ) / ((2 ^ K_shell : ℕ) : ℝ) ≤ (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogY_pos), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlogY_pos _) h2K_ge
      have hinvY : (1 : ℝ) / (Y : ℝ) ≤ (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg (le_of_lt hlogY_pos), one_div]
        exact inv_anti₀ (Real.rpow_pos_of_pos hlogY_pos _) hY_ge
      calc (((Y / 2 ^ K_shell + 1) / 2 : ℕ) : ℝ) / (((Y + 1) / 2 : ℕ) : ℝ)
          ≤ ((Y : ℝ) / ((2 ^ K_shell : ℕ) : ℝ) + 1) / ((Y : ℝ) / 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
        _ = 2 * (1 / ((2 ^ K_shell : ℕ) : ℝ)) + 2 * (1 / (Y : ℝ)) := by
            have h2K_ne : ((2 ^ K_shell : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [ne_of_gt hY_pos, h2K_ne]
        _ ≤ 4 * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by linarith only [hinv2K, hinvY]
    have hK_right : C_dy * (1 - η / 2) ^ (-(2 : ℝ)) + 4 ≤ K_sh := le_max_right _ _
    have hfin := mul_le_mul_of_nonneg_right hK_right (show 0 ≤ (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) by positivity)
    linarith only [hlift, hcore, hfin]
  · have hlt : Real.log (Y : ℝ) < L_thr := not_le.mp hlarge
    have habs_le1 : |probOddIcc Y (fun N => E (syracuseVals d (syracuseIter i₀ N)).sum) - syrSumLaw d E| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [probOddIcc_nonneg Y (fun N => E (syracuseVals d (syracuseIter i₀ N)).sum),
        syrSumLaw_le_one d E],
        by linarith only [probOddIcc_le_one Y (fun N => E (syracuseVals d (syracuseIter i₀ N)).sum),
        syrSumLaw_nonneg d E]⟩
    have hone_le : (1 : ℝ) ≤ L_thr ^ (2 : ℝ) * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) := by
      have hpow : (Real.log (Y : ℝ)) ^ (2 : ℝ) ≤ L_thr ^ (2 : ℝ) :=
        Real.rpow_le_rpow (le_of_lt hlogY_pos) (le_of_lt hlt) (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) by positivity)
      rw [← Real.rpow_add hlogY_pos, add_neg_cancel, Real.rpow_zero] at hmul
      exact hmul
    have hK_le : L_thr ^ (2 : ℝ) * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) ≤ K_sh * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith only [habs_le1, hone_le, hK_le]

/-- Universal quotient-remainder lift on `[1, X]` for ANY predicate `Q : (Fin d → Bool) → Prop`
on `compParityVec d n`: `probIcc X (Q ∘ compParityVec d) ≤ card {v | Q v} / 2^d + 2^d / X`. -/
private lemma probIcc_parityVec_le_ev {X d : ℕ} (hX : 1 ≤ X) (Q : (Fin d → Bool) → Prop) [DecidablePred Q] :
    probIcc X (fun n => Q (compParityVec d n)) ≤
      (((Finset.univ : Finset (Fin d → Bool)).filter Q).card : ℝ) / (2 : ℝ) ^ d + (2 : ℝ) ^ d / (X : ℝ) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  set S_res := (Finset.univ : Finset (Fin (2 ^ d))).filter (fun r => Q (compParityVec d r.1))
  have hS_eq : S_res.card = ((Finset.univ : Finset (Fin d → Bool)).filter Q).card := by
    refine Finset.card_bij (fun r _ => compParityVec d r.1) ?_ ?_ ?_
    · intro r hr; simp only [S_res, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr
    · intro r₁ _ r₂ _ h; exact (compParityVec_bijective d).1 h
    · intro v hv
      obtain ⟨r, hr⟩ := (compParityVec_bijective d).2 v
      dsimp only at hr
      refine ⟨r, ?_, hr⟩
      simp only [S_res, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [hr]
  have hsub : (Finset.Icc 1 X).filter (fun n => Q (compParityVec d n)) ⊆
      (S_res ×ˢ Finset.range (X / 2 ^ d + 1)).image (fun p => p.1.1 + 2 ^ d * p.2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hI, hQ⟩
    have hnX : n ≤ X := (Finset.mem_Icc.mp hI).2
    let r : Fin (2 ^ d) := ⟨n % 2 ^ d, Nat.mod_lt n (Nat.two_pow_pos d)⟩
    have hr_mem : r ∈ S_res := by
      simp only [S_res, Finset.mem_filter, Finset.mem_univ, true_and, r]
      rwa [compParityVec_mod]
    have hq_mem : n / 2 ^ d ∈ Finset.range (X / 2 ^ d + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnX))
    refine Finset.mem_image.mpr ⟨(r, n / 2 ^ d), Finset.mem_product.mpr ⟨hr_mem, hq_mem⟩, ?_⟩
    exact Nat.mod_add_div n (2 ^ d)
  have hcard_le : ((Finset.Icc 1 X).filter (fun n => Q (compParityVec d n))).card ≤
      S_res.card * (X / 2 ^ d + 1) := by
    calc ((Finset.Icc 1 X).filter (fun n => Q (compParityVec d n))).card
        ≤ ((S_res ×ˢ Finset.range (X / 2 ^ d + 1)).image (fun p => p.1.1 + 2 ^ d * p.2)).card :=
          Finset.card_le_card hsub
      _ ≤ (S_res ×ˢ Finset.range (X / 2 ^ d + 1)).card := Finset.card_image_le
      _ = S_res.card * (X / 2 ^ d + 1) := by rw [Finset.card_product, Finset.card_range]
  have hS_le_2d : S_res.card ≤ 2 ^ d := by
    calc S_res.card ≤ (Finset.univ : Finset (Fin (2 ^ d))).card := Finset.card_filter_le _ _
      _ = 2 ^ d := by simp
  have hdiv_le : ((X / 2 ^ d : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ d := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self X (2 ^ d)
  have hcardR : (((Finset.Icc 1 X).filter (fun n => Q (compParityVec d n))).card : ℝ) ≤
      (S_res.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ d) + (2 : ℝ) ^ d := by
    have h1 : (((Finset.Icc 1 X).filter (fun n => Q (compParityVec d n))).card : ℝ) ≤
        (S_res.card : ℝ) * ((X / 2 ^ d : ℕ) : ℝ) + (S_res.card : ℝ) := by
      have : (((Finset.Icc 1 X).filter (fun n => Q (compParityVec d n))).card : ℝ) ≤
          (S_res.card : ℝ) * (((X / 2 ^ d : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_le
      linarith only [this]
    have h2 : (S_res.card : ℝ) * ((X / 2 ^ d : ℕ) : ℝ) ≤ (S_res.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ d) :=
      mul_le_mul_of_nonneg_left hdiv_le (Nat.cast_nonneg _)
    have h3 : (S_res.card : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hS_le_2d
    linarith only [h1, h2, h3]
  have hprob_eq : probIcc X (fun n => Q (compParityVec d n)) =
      (((Finset.Icc 1 X).filter (fun n => Q (compParityVec d n))).card : ℝ) / (X : ℝ) := by
    unfold probIcc
    exact congrArg (fun k : ℕ => (k : ℝ) / (X : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
  rw [hprob_eq, ← hS_eq]
  calc (((Finset.Icc 1 X).filter (fun n => Q (compParityVec d n))).card : ℝ) / (X : ℝ)
      ≤ ((S_res.card : ℝ) * ((X : ℝ) / (2 : ℝ) ^ d) + (2 : ℝ) ^ d) / (X : ℝ) :=
        div_le_div_of_nonneg_right hcardR (le_of_lt hXpos)
    _ = (S_res.card : ℝ) / (2 : ℝ) ^ d + (2 : ℝ) ^ d / (X : ℝ) := by
        have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
        field_simp [ne_of_gt hXpos, h2d_ne]

/-- Shifted odd count expressed directly as a coordinate slice of `compParityVec d n`. -/
private lemma compOddCount_iter_eq_card_true_ev {d j L : ℕ} (hjL : j + L ≤ d) (n : ℕ) :
    compOddCount L (compIter j n) =
      ((Finset.univ : Finset (Fin L)).filter (fun i => compParityVec d n ⟨j + i.1, by omega⟩ = true)).card := by
  rw [compOddCount_eq_card_true L (compIter j n)]
  congr 1; ext i
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, compParityVec, ← compIter_add, add_comm j i.1]

/-- Exact Hamming-weight cardinality on `Fin L → Bool`: `#{u | weight u = t} = Nat.choose L t`. -/
private lemma card_boolVec_weight_eq_ev (L t : ℕ) :
    ((Finset.univ : Finset (Fin L → Bool)).filter
      (fun u => ((Finset.univ : Finset (Fin L)).filter (fun i => u i = true)).card = t)).card =
      Nat.choose L t := by
  rw [← card_compOddCount_eq L t]
  symm
  refine Finset.card_bij (fun r _ => compParityVec L r.1) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rwa [← compOddCount_eq_card_true]
  · intro r₁ _ r₂ _ h; exact (compParityVec_bijective L).1 h
  · intro u hu
    obtain ⟨r, hr⟩ := (compParityVec_bijective L).2 u
    dsimp only at hr
    refine ⟨r, ?_, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rw [compOddCount_eq_card_true, hr]; exact hu

/-- Exact sliding-window binomial tail cardinality inside `Fin d → Bool`. -/
private lemma comp_window_oddCount_card_ev {d j L r : ℕ} (hjL : j + L ≤ d) :
    ((Finset.univ : Finset (Fin d → Bool)).filter
      (fun v => r ≤ ((Finset.univ : Finset (Fin L)).filter (fun i => v ⟨j + i.1, by omega⟩ = true)).card)).card =
      2 ^ (d - L) * ∑ t ∈ (Finset.range (L + 1)).filter (fun t => r ≤ t), Nat.choose L t := by
  let e : (Fin d → Bool) ≃ (Fin L → Bool) × (Fin (d - L) → Bool) :=
    { toFun := fun v =>
        (fun i => v ⟨j + i.1, by omega⟩,
         fun i => v ⟨if i.1 < j then i.1 else i.1 + L, by split_ifs <;> omega⟩)
      invFun := fun uw t =>
        if h1 : t.1 < j then uw.2 ⟨t.1, by omega⟩
        else if h2 : t.1 < j + L then uw.1 ⟨t.1 - j, by omega⟩
        else uw.2 ⟨t.1 - L, by omega⟩
      left_inv := fun v => by
        funext t
        by_cases h1 : t.1 < j
        · simp only [h1, ↓reduceDIte, ↓reduceIte]
        · by_cases h2 : t.1 < j + L
          · simp only [h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
          · have h3 : ¬ (t.1 - L < j) := by omega
            simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
            congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun uw => by
        rcases uw with ⟨u, w⟩
        apply Prod.ext
        · funext i
          have h1 : ¬ (j + i.1 < j) := by omega
          have h2 : j + i.1 < j + L := by omega
          simp only [h1, h2, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
        · funext i
          by_cases h1 : i.1 < j
          · simp only [h1, ↓reduceIte, ↓reduceDIte]
          · have h2 : ¬ (i.1 + L < j) := by omega
            have h3 : ¬ (i.1 + L < j + L) := by omega
            simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega }
  set A_L := (Finset.univ : Finset (Fin L → Bool)).filter
    (fun u => r ≤ ((Finset.univ : Finset (Fin L)).filter (fun i => u i = true)).card)
  have hbij : ((Finset.univ : Finset (Fin d → Bool)).filter
      (fun v => r ≤ ((Finset.univ : Finset (Fin L)).filter (fun i => v ⟨j + i.1, by omega⟩ = true)).card)).card =
      (A_L ×ˢ (Finset.univ : Finset (Fin (d - L) → Bool))).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Finset.mem_univ _⟩
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro uw huw
      rcases Finset.mem_product.mp huw with ⟨hu, _⟩
      have hu' := (Finset.mem_filter.mp hu).2
      refine ⟨e.symm uw, ?_, e.apply_symm_apply uw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfst : (e (e.symm uw)).1 = uw.1 := congrArg Prod.fst (e.apply_symm_apply uw)
      simpa only [e, Equiv.coe_fn_mk] using (by rw [← hfst] at hu'; exact hu')
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, mul_comm]
  congr 1
  -- Partition `A_L` by Hamming weight `t ∈ [r, L]`.
  have hpart : A_L = ((Finset.range (L + 1)).filter (fun t => r ≤ t)).biUnion (fun t =>
      (Finset.univ : Finset (Fin L → Bool)).filter
        (fun u => ((Finset.univ : Finset (Fin L)).filter (fun i => u i = true)).card = t)) := by
    ext u
    simp only [A_L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hr
      refine ⟨((Finset.univ : Finset (Fin L)).filter (fun i => u i = true)).card, ⟨?_, hr⟩, rfl⟩
      have hle : ((Finset.univ : Finset (Fin L)).filter (fun i => u i = true)).card ≤ L := by
        calc _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_filter_le _ _
          _ = L := by simp
      omega
    · rintro ⟨t, ⟨_, hrt⟩, hteq⟩; omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun t _ => card_boolVec_weight_eq_ev L t
  · intro t₁ _ t₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    exact hne (by rw [← (Finset.mem_filter.mp hu1).2, (Finset.mem_filter.mp hu2).2])

/-- Exact independence cardinality for `M` disjoint length-`L` blocks inside `Fin d → Bool`. -/
private lemma comp_disjoint_blocks_all_lt_card_ev {d M L r : ℕ} (hL1 : 1 ≤ L) (hML : M * L ≤ d) :
    ((Finset.univ : Finset (Fin d → Bool)).filter
      (fun v => ∀ b : Fin M,
        ((Finset.univ : Finset (Fin L)).filter (fun i => v ⟨b.1 * L + i.1, by nlinarith [b.2, i.2]⟩ = true)).card < r)).card =
      2 ^ (d - M * L) *
        (((Finset.univ : Finset (Fin L → Bool)).filter
          (fun u => ((Finset.univ : Finset (Fin L)).filter (fun i => u i = true)).card < r)).card) ^ M := by
  have hL0 : 0 < L := by omega
  let e : (Fin d → Bool) ≃ (Fin M → (Fin L → Bool)) × (Fin (d - M * L) → Bool) :=
    { toFun := fun v =>
        (fun b i => v ⟨b.1 * L + i.1, by nlinarith [b.2, i.2]⟩,
         fun i => v ⟨M * L + i.1, by omega⟩)
      invFun := fun uw t =>
        if h : t.1 < M * L then
          uw.1 ⟨t.1 / L, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨t.1 % L, Nat.mod_lt t.1 hL0⟩
        else uw.2 ⟨t.1 - M * L, by omega⟩
      left_inv := fun v => by
        funext t
        by_cases h : t.1 < M * L
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only
          rw [mul_comm (t.1 / L) L, Nat.div_add_mod]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun uw => by
        rcases uw with ⟨u, w⟩
        apply Prod.ext
        · funext b i
          have h1 : b.1 * L + i.1 < M * L := by nlinarith [b.2, i.2]
          simp only [h1, ↓reduceDIte]
          have hdiv : (b.1 * L + i.1) / L = b.1 := by
            rw [mul_comm, Nat.mul_add_div hL0, Nat.div_eq_of_lt i.2, add_zero]
          have hmod : (b.1 * L + i.1) % L = i.1 := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
          congr 1
          · exact Fin.ext hdiv
          · exact Fin.ext hmod
        · funext i
          have h1 : ¬ (M * L + i.1 < M * L) := by omega
          simp only [h1, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  set B_L := (Finset.univ : Finset (Fin L → Bool)).filter
    (fun u => ((Finset.univ : Finset (Fin L)).filter (fun i => u i = true)).card < r)
  set P_M : Finset (Fin M → (Fin L → Bool)) := Fintype.piFinset (fun _ : Fin M => B_L)
  have hbij : ((Finset.univ : Finset (Fin d → Bool)).filter
      (fun v => ∀ b : Fin M,
        ((Finset.univ : Finset (Fin L)).filter (fun i => v ⟨b.1 * L + i.1, by nlinarith [b.2, i.2]⟩ = true)).card < r)).card =
      (P_M ×ˢ (Finset.univ : Finset (Fin (d - M * L) → Bool))).card := by
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun b => ?_, Finset.mem_univ _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv b⟩
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro uw huw
      rcases Finset.mem_product.mp huw with ⟨hu, _⟩
      have hu' := Fintype.mem_piFinset.mp hu
      refine ⟨e.symm uw, ?_, e.apply_symm_apply uw⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro b
      have hfst : (e (e.symm uw)).1 b = uw.1 b := congrFun (congrArg Prod.fst (e.apply_symm_apply uw)) b
      have hb := (Finset.mem_filter.mp (hu' b)).2
      simpa only [e, Equiv.coe_fn_mk] using (by rw [← hfst] at hb; exact hb)
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Additive splitting of `syracuseVals` sum: `S_{a + b}(N) = S_a(N) + S_b(S^a N)`. -/
private lemma syracuseVals_sum_add_ev (a b N : ℕ) :
    (syracuseVals (a + b) N).sum = (syracuseVals a N).sum + (syracuseVals b (syracuseIter a N)).sum := by
  induction b with
  | zero => simp [syracuseVals]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, syracuseVals_sum_succ, syracuseVals_sum_succ,
        ih, syracuseIter_add_ev, add_assoc]

/-- Deterministic late-window bridge from compressed Collatz odd counts to shifted Syracuse sums:
if `[j, j + L)` starts after `d_block - L`, ends within `k`, and has `≥ r ≥ 2` odd steps, then
under `v + S_{J_lo_cut}(N) ≤ d_block - L` and `k ≤ v + S_{J_hi}(N)`, there exists
`i₀ ∈ [J_lo_cut, J_hi)` with `(syracuseVals (r - 1) (syracuseIter i₀ N)).sum ≤ L - 1`. -/
private lemma comp_late_window_syr_bridge_ev {n k L r d_block J_lo_cut J_hi : ℕ}
    (hn : 1 ≤ n) (hr2 : 2 ≤ r) (hLd : L ≤ d_block)
    (hlo : twoVal n + (syracuseVals J_lo_cut (stripTwos n)).sum ≤ d_block - L)
    (hhi : k ≤ twoVal n + (syracuseVals J_hi (stripTwos n)).sum)
    (hw : ∃ j, d_block < j + L ∧ j + L ≤ k ∧ r ≤ compOddCount L (compIter j n)) :
    ∃ i₀ ∈ Finset.Ico J_lo_cut J_hi,
      (syracuseVals (r - 1) (syracuseIter i₀ (stripTwos n))).sum ≤ L - 1 := by
  obtain ⟨j, hj_gt, hj_le, hodd_ge⟩ := hw
  set v := twoVal n
  set N := stripTwos n
  have hN_odd : N % 2 = 1 := stripTwos_mod_two (by omega)
  let φ : ℕ → ℕ := fun i => v + (syracuseVals i N).sum
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    dsimp only [φ]
    rw [syracuseVals_sum_succ]
    have hpos : 1 ≤ syracuseVal (syracuseIter i N) := syracuseVal_pos (syracuseIter_mod_two hN_odd i)
    omega
  have hv_lt_j : v < j := by dsimp only [v, N] at *; omega
  set S_odd := (Finset.range L).filter (fun s => compIter (j + s) n % 2 = 1)
  have hS_card : S_odd.card = compOddCount L (compIter j n) := by
    rw [compOddCount_eq_card_true]
    refine Finset.card_bij (fun s hs => ⟨s, Finset.mem_range.mp (Finset.mem_filter.mp hs).1⟩) ?_ ?_ ?_
    · intro s hs
      have h1 := (Finset.mem_filter.mp hs).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, compParityVec, ← compIter_add, add_comm s j, h1, decide_true]
    · intro s₁ _ s₂ _ h; exact congrArg Fin.val h
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, compParityVec, ← compIter_add, add_comm i.1 j,
        decide_eq_true_eq] at hi
      exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi⟩, Fin.ext rfl⟩
  have hS_ge_r : r ≤ S_odd.card := by omega
  have hS_ne : S_odd.Nonempty := Finset.card_pos.mp (by omega)
  set s₀ := S_odd.min' hS_ne
  have hs₀_mem := Finset.mem_filter.mp (Finset.min'_mem S_odd hS_ne)
  have hs₀_lt : s₀ < L := Finset.mem_range.mp hs₀_mem.1
  have hs₀_odd : compIter (j + s₀) n % 2 = 1 := hs₀_mem.2
  -- Every `s ∈ S_odd` has `j + s = φ(i)` for a unique `i`.
  have hex_i : ∀ s ∈ S_odd, ∃ i : ℕ, j + s = φ i := by
    intro s hs
    have hodd_s := (Finset.mem_filter.mp hs).2
    obtain ⟨i, rem, _, ht_eq, hpar, _, _⟩ := compIter_decompose_ev hn (j + s) (by omega)
    have hrem0 : rem = 0 := hpar.mp hodd_s
    exact ⟨i, by dsimp only [φ, v, N]; omega⟩
  obtain ⟨i₀, hi₀_eq⟩ := hex_i s₀ (Finset.min'_mem S_odd hS_ne)
  have hi₀_ge : J_lo_cut ≤ i₀ := by
    have h1 : φ J_lo_cut < φ i₀ := by dsimp only [φ, v, N] at *; omega
    exact le_of_lt (hφ_strict.lt_iff_lt.mp h1)
  have hi₀_lt : i₀ < J_hi := by
    have h1 : φ i₀ < φ J_hi := by dsimp only [φ, v, N] at *; omega
    exact hφ_strict.lt_iff_lt.mp h1
  have hφ_next_lt : φ (i₀ + (r - 1)) < j + L := by
    by_contra hge
    have hge' : j + L ≤ φ (i₀ + (r - 1)) := by omega
    have hcard_le : S_odd.card ≤ (Finset.Ico i₀ (i₀ + (r - 1))).card := by
      refine Finset.card_le_card_of_injOn (fun s => if h : s ∈ S_odd then Classical.choose (hex_i s h) else 0) ?_ ?_
      · intro s hs
        have hs' : s ∈ S_odd := Finset.mem_coe.mp hs
        dsimp only
        simp only [hs', ↓reduceDIte]
        set i_s := Classical.choose (hex_i s hs')
        have hi_s_eq : j + s = φ i_s := Classical.choose_spec (hex_i s hs')
        have hs_ge : s₀ ≤ s := Finset.min'_le S_odd s hs'
        have hs_lt : s < L := Finset.mem_range.mp (Finset.mem_filter.mp hs').1
        have hlo_i : i₀ ≤ i_s := hφ_strict.le_iff_le.mp (by omega)
        have hhi_i : i_s < i₀ + (r - 1) := hφ_strict.lt_iff_lt.mp (by omega)
        dsimp only [i_s] at hlo_i hhi_i
        exact Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨hlo_i, hhi_i⟩)
      · intro s₁ hs₁ s₂ hs₂ heq
        have hs₁' : s₁ ∈ S_odd := Finset.mem_coe.mp hs₁
        have hs₂' : s₂ ∈ S_odd := Finset.mem_coe.mp hs₂
        dsimp only at heq
        simp only [hs₁', hs₂', ↓reduceDIte] at heq
        have h1 : j + s₁ = φ (Classical.choose (hex_i s₁ hs₁')) := Classical.choose_spec (hex_i s₁ hs₁')
        have h2 : j + s₂ = φ (Classical.choose (hex_i s₂ hs₂')) := Classical.choose_spec (hex_i s₂ hs₂')
        rw [heq] at h1; omega
    rw [Nat.card_Ico] at hcard_le
    omega
  refine ⟨i₀, Finset.mem_Ico.mpr ⟨hi₀_ge, hi₀_lt⟩, ?_⟩
  have hadd := syracuseVals_sum_add_ev i₀ (r - 1) (stripTwos n)
  dsimp only [φ, v, N, s₀] at hi₀_eq hφ_next_lt hs₀_lt ⊢
  rw [hadd] at hφ_next_lt
  omega

/-- Upper bound half of the Erdős–Rényi (1970) New LLN on `[1, X]` (`4.82×` past Terras). -/
private lemma compressed_erdos_renyi_upper_Icc_ev
    {c_hor c : ℝ} (hc_hor0 : 0 < c_hor) (hc_hor_hi : c_hor < 2 / Real.log (4 / 3 : ℝ))
    (hc0 : 0 < c) {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c_hor * Real.log (X : ℝ)⌋₊)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        let L := ⌊c * Real.log (k X : ℝ)⌋₊
        (compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ) ≤ erdosRenyiAlpha c + ε))
      Filter.atTop (nhds 1) := by
  set α := erdosRenyiAlpha c
  set L : ℕ → ℕ := fun X => ⌊c * Real.log (k X : ℝ)⌋₊
  have hL_top : Filter.Tendsto L Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 := Filter.Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_top))
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  by_cases htriv : 1 ≤ α + ε
  · -- Trivial regime `α + ε ≥ 1`: `compWindowMaxOdd ≤ L`, so ratio `≤ 1 ≤ α + ε` for ALL `n`!
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hL_top.eventually_ge_atTop 1] with X hX1 hL1
    symm
    have h1 : probIcc X (fun _ => True) = 1 := by
      unfold probIcc
      have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
      simp only [Finset.filter_true, Nat.card_Icc, Nat.add_sub_cancel]
      exact div_self (ne_of_gt hXpos)
    rw [← h1]
    refine probIcc_congr_ev X fun n _ => ?_
    simp only [iff_true]
    have hLpos : (0 : ℝ) < (L X : ℝ) := Nat.cast_pos.mpr hL1
    have hle1 : (compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ) ≤ 1 :=
      (div_le_one hLpos).mpr (Nat.cast_le.mpr (compWindowMaxOdd_le_L_ev _ _ _))
    linarith only [hle1, htriv]
  · -- Non-trivial regime `α + ε < 1`, so `α < 1`, `c > 1 / log 2`, and `binRate α = 1 / c`!
    have hα_lt1 : α < 1 := by linarith only [htriv, hε]
    have hc_gt : 1 / Real.log 2 < c := by
      by_contra hle
      have h1 := erdosRenyiAlpha_eq_one (le_of_not_gt hle)
      dsimp only [α] at hα_lt1; linarith only [h1, hα_lt1]
    obtain ⟨hα_gt, _, hα_rate⟩ := erdosRenyiAlpha_spec hc_gt
    set α_hi : ℝ := α + ε / 2
    have hα_hi_gt : 1 / 2 < α_hi := by dsimp only [α_hi]; linarith only [hα_gt, hε]
    have hα_hi_lt : α_hi < 1 := by dsimp only [α_hi]; linarith only [htriv, hε]
    have hbr_gt : 1 / c < binRate α_hi := by
      rw [← hα_rate]
      exact binRate_strictMonoOn ⟨le_of_lt hα_gt, le_of_lt hα_lt1⟩ ⟨le_of_lt hα_hi_gt, le_of_lt hα_hi_lt⟩
        (by dsimp only [α_hi]; linarith only [hε])
    set η : ℝ := c * binRate α_hi - 1
    have hη_pos : 0 < η := by
      dsimp only [η]; have := (div_lt_iff₀ hc0).mp hbr_gt; linarith only [this]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hbr_nn : 0 ≤ binRate α_hi := le_of_lt (lt_trans (div_pos one_pos hc0) hbr_gt)
    -- Parameters for Part 1 (Terras prefix `d_block`) and Part 2 (Syracuse shifted TV)!
    set r : ℕ → ℕ := fun X => ⌈(α + ε) * (L X : ℝ)⌉₊
    set d_block : ℕ → ℕ := fun X => ⌊(1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
    set d_use : ℕ → ℕ := fun X => min (k X) (d_block X)
    set J_lo_cut : ℕ → ℕ := fun X => ⌊(1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
    have hc_half_lt : c_hor / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      have h2 : 2 / Real.log (4 / 3 : ℝ) = 2 * (1 / Real.log (4 / 3 : ℝ)) := by ring
      linarith only [hc_hor_hi, h2]
    set δ : ℝ := min (1 / 4) ((1 / Real.log (4 / 3 : ℝ) - c_hor / 2) / (2 * c_hor))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (by linarith only [hc_half_lt]) (by positivity))
    have hδ_q : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_c : (1 + δ) * (c_hor / 2) < 1 / Real.log (4 / 3 : ℝ) := by
      have h1 : δ ≤ (1 / Real.log (4 / 3 : ℝ) - c_hor / 2) / (2 * c_hor) := min_le_right _ _
      have h2 := (le_div_iff₀ (show 0 < 2 * c_hor by positivity)).mp h1
      nlinarith only [h2, hc_hor0, hc_half_lt]
    set c_syr : ℝ := ((1 + δ) * (c_hor / 2) + 1 / Real.log (4 / 3 : ℝ)) / 2
    have hc_syr_gt : (1 + δ) * (c_hor / 2) < c_syr := by dsimp only [c_syr]; linarith only [hδ_c]
    have hc_syr_pos : 0 < c_syr := by dsimp only [c_syr]; positivity
    have hc_syr_lt : c_syr < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_syr]; linarith only [hδ_c]
    set J_hi : ℕ → ℕ := fun X => ⌈((1 + δ) / 2) * (k X : ℝ)⌉₊
    -- Concentration 1: `k X ≤ twoVal n + S_{J_hi}(stripTwos n)` with prob `→ 1`.
    have hconc_hi := comp_horizon_syr_sandwich_ev hc_hor0 hδ0 (by linarith only [hδ_q]) hδ_c hk_top hk_hor
    -- Concentration 2: `twoVal n + S_{J_lo_cut}(stripTwos n) ≤ d_block X - L X` with prob `→ 1`.
    set k_cut : ℕ → ℕ := fun X => d_block X - L X
    have hL_div_logX : Filter.Tendsto (fun X : ℕ => (L X : ℝ) / Real.log (X : ℝ)) Filter.atTop (nhds 0) := by
      have hlog_div : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
        simpa only [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Filter.Tendsto (fun X : ℕ => c * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (hlog_div.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul c
      have h2 : Filter.Tendsto (fun X : ℕ => (c * |Real.log c_hor|) / Real.log (X : ℝ))
          Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      have hsum : Filter.Tendsto (fun X : ℕ =>
          c * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) + (c * |Real.log c_hor|) / Real.log (X : ℝ))
          Filter.atTop (nhds 0) := by
        simpa only [add_zero] using h1.add h2
      refine squeeze_zero' (Filter.Eventually.of_forall fun X => by
        by_cases hX2 : 2 ≤ X
        · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (Real.log_pos (by exact_mod_cast (show 1 < X by omega))))
        · have h01 : X = 0 ∨ X = 1 := by omega
          rcases h01 with rfl | rfl <;> simp) ?_ hsum
      filter_upwards [Filter.eventually_ge_atTop 3, hk_hor, hk_top.eventually_ge_atTop 1] with X hX3 hkX hk1
      have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hk_pos : (0 : ℝ) < (k X : ℝ) := Nat.cast_pos.mpr hk1
      have hL_le : (L X : ℝ) ≤ c * Real.log (k X : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt hc0) (Real.log_nonneg (by exact_mod_cast hk1)))
      have hk_le_R : (k X : ℝ) ≤ c_hor * Real.log (X : ℝ) :=
        le_trans (Nat.cast_le.mpr hkX) (Nat.floor_le (by positivity))
      have hlogk_le : Real.log (k X : ℝ) ≤ Real.log c_hor + Real.log (Real.log (X : ℝ)) := by
        rw [← Real.log_mul (ne_of_gt hc_hor0) (ne_of_gt hlogX_pos)]
        exact Real.log_le_log hk_pos hk_le_R
      have hlogc_le : Real.log c_hor ≤ |Real.log c_hor| := le_abs_self _
      have hnum_le : (L X : ℝ) ≤ c * Real.log (Real.log (X : ℝ)) + c * |Real.log c_hor| := by
        have := mul_le_mul_of_nonneg_left (show Real.log (k X : ℝ) ≤ Real.log (Real.log (X : ℝ)) + |Real.log c_hor| by
          linarith only [hlogk_le, hlogc_le]) (le_of_lt hc0)
        linarith only [hL_le, this]
      have hdiv := div_le_div_of_nonneg_right hnum_le (le_of_lt hlogX_pos)
      calc (L X : ℝ) / Real.log (X : ℝ)
          ≤ (c * Real.log (Real.log (X : ℝ)) + c * |Real.log c_hor|) / Real.log (X : ℝ) := hdiv
        _ = c * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) + (c * |Real.log c_hor|) / Real.log (X : ℝ) := by ring
    have hk_cut_ge : ∀ᶠ X : ℕ in Filter.atTop,
        (2 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 ≤ (k_cut X : ℝ) ∧ L X ≤ d_block X ∧
        J_lo_cut X ≤ ⌊((1 - 1 / 5 : ℝ) / 2) * (k_cut X : ℝ)⌋₊ := by
      have hinv0 : Filter.Tendsto (fun X : ℕ => (1 : ℝ) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [Filter.eventually_ge_atTop 3,
        hL_div_logX.eventually (gt_mem_nhds (show 0 < 1 / (20 * Real.log 2) by positivity)),
        hinv0.eventually (gt_mem_nhds (show 0 < 1 / (20 * Real.log 2) by positivity))] with X hX3 hLsm h1sm
      have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hL_lt : (L X : ℝ) < (1 / (20 * Real.log 2)) * Real.log (X : ℝ) := (div_lt_iff₀ hlogX_pos).mp hLsm
      have h1_lt : (1 : ℝ) < (1 / (20 * Real.log 2)) * Real.log (X : ℝ) := (div_lt_iff₀ hlogX_pos).mp h1sm
      have hd_ge : (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 - 1 ≤ (d_block X : ℝ) := by
        have := Nat.sub_one_lt_floor ((1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2)
        dsimp only [d_block]; linarith only [this]
      have hLd_R : (L X : ℝ) + (2 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 ≤ (d_block X : ℝ) := by
        have hrw1 : (1 / (20 * Real.log 2)) * Real.log (X : ℝ) = (1 / 20 : ℝ) * (Real.log (X : ℝ) / Real.log 2) := by ring
        have hrw2 : (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 = (1 / 2 : ℝ) * (Real.log (X : ℝ) / Real.log 2) := by ring
        have hrw3 : (2 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 = (2 / 5 : ℝ) * (Real.log (X : ℝ) / Real.log 2) := by ring
        rw [hrw1] at hL_lt h1_lt; rw [hrw2] at hd_ge; rw [hrw3]
        linarith only [hd_ge, hL_lt, h1_lt]
      have hLd : L X ≤ d_block X := by
        have : (L X : ℝ) ≤ (d_block X : ℝ) := by
          have : 0 ≤ (2 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by positivity
          linarith only [hLd_R, this]
        exact_mod_cast this
      have hkcut_R : (2 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2 ≤ (k_cut X : ℝ) := by
        dsimp only [k_cut]; rw [Nat.cast_sub hLd]; linarith only [hLd_R]
      refine ⟨hkcut_R, hLd, ?_⟩
      apply Nat.floor_mono
      have h25 : ((1 - 1 / 5 : ℝ) / 2) * ((2 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2) =
          (4 / 25 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by ring
      have hmul := mul_le_mul_of_nonneg_left hkcut_R (by norm_num : (0 : ℝ) ≤ (1 - 1 / 5 : ℝ) / 2)
      rw [h25] at hmul
      have h18 : (1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2 ≤ (4 / 25 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hlog2_pos)
        linarith only [hlogX_pos]
      linarith only [h18, hmul]
    have hk_cut_top : Filter.Tendsto k_cut Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b
      have hlin : Filter.Tendsto (fun X : ℕ => (2 / 5 : ℝ) * Real.log (X : ℝ) / Real.log 2)
          Filter.atTop Filter.atTop :=
        (Filter.Tendsto.const_mul_atTop (by positivity : (0 : ℝ) < 2 / 5 / Real.log 2)
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr fun X => by
            dsimp only [Function.comp_apply]; ring
      obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hk_cut_ge.and (hlin.eventually_ge_atTop (b : ℝ)))
      refine ⟨X₀, fun X hX => ?_⟩
      have hR : (b : ℝ) ≤ (k_cut X : ℝ) := le_trans (hX₀ X hX).2 (hX₀ X hX).1.1
      exact_mod_cast hR
    set c_cut : ℝ := 1 / (2 * Real.log 2)
    have hc_cut0 : 0 < c_cut := by dsimp only [c_cut]; positivity
    have hc_cut_hi : (1 + 1 / 5 : ℝ) * (c_cut / 2) < 1 / Real.log (4 / 3 : ℝ) := by
      dsimp only [c_cut]
      have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by
        have h := log2_gt_lo; have hnum : (69 / 100 : ℝ) < (log2NumLo : ℝ) / 10 ^ 50 := by norm_num [log2NumLo]
        linarith only [h, hnum]
      have hlog43_hi : Real.log (4 / 3 : ℝ) < 1 / 3 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
        have hne : (4 / 3 : ℝ) ≠ 1 := by norm_num
        have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3) hne
        linarith only [hlt]
      have h1 : (1 + 1 / 5 : ℝ) * (1 / (2 * Real.log 2) / 2) = 3 / (10 * Real.log 2) := by ring
      rw [h1, div_lt_div_iff₀ (by positivity) hlog43_pos]
      nlinarith only [hlog2_lo, hlog43_hi]
    have hk_cut_hor : ∀ᶠ X : ℕ in Filter.atTop, k_cut X ≤ ⌊c_cut * Real.log (X : ℝ)⌋₊ := by
      filter_upwards with X
      have h1 : k_cut X ≤ d_block X := Nat.sub_le _ _
      have h2 : d_block X = ⌊c_cut * Real.log (X : ℝ)⌋₊ := by
        dsimp only [d_block, c_cut]; congr 1; ring
      omega
    have hconc_cut := comp_horizon_syr_sandwich_ev hc_cut0 (by norm_num : (0 : ℝ) < 1 / 5)
      (by norm_num : (1 / 5 : ℝ) < 1 / 2) hc_cut_hi hk_cut_top hk_cut_hor
    -- Obtain shifted Syracuse sum TV engine!
    obtain ⟨K_sh, hK_sh_pos, hsh_tv⟩ := syr_shifted_sum_tv_odd_Icc_ev hc_syr_pos hc_syr_lt
    -- Show the bad event `probIcc X (compWindowMaxOdd > (α + ε) * L) → 0`!
    have hbad_zero : Filter.Tendsto
        (fun X : ℕ => probIcc X (fun n => ¬ ((compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ) ≤ α + ε)))
        Filter.atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro ε_p hε_p
      -- Pick `V` so `1 / 2^V < ε_p / 8`.
      have hpow0 : Filter.Tendsto (fun V : ℕ => (1 : ℝ) / (2 : ℝ) ^ V) Filter.atTop (nhds 0) := by
        simpa only [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      obtain ⟨V, hV_lt⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (show 0 < ε_p / 8 by positivity)))
      have hV_bd : (1 : ℝ) / (2 : ℝ) ^ V < ε_p / 8 := hV_lt V le_rfl
      -- Asymptotic decay helpers:
      -- (A) `Real.exp (2 * binRate α_hi) * (k X : ℝ)^(-η) → 0`
      have hk_neg_η : Filter.Tendsto (fun X : ℕ => Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-η))
          Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun y : ℝ => y ^ (-η)) Filter.atTop (nhds 0) :=
          tendsto_rpow_neg_atTop hη_pos
        simpa only [Function.comp_apply, mul_zero] using (h1.comp (tendsto_natCast_atTop_atTop.comp hk_top)).const_mul _
      -- (B) `X^(-1/2) → 0`
      have hX_half : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
      -- (C) For each fixed `v < V`, Part 2 odd-`Icc` union bound `< ε_p / 8` eventually!
      have hpart2_v : ∀ v < V, ∀ᶠ X : ℕ in Filter.atTop,
          probOddIcc (X / 2 ^ v) (fun N =>
            ∃ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
              (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1) ≤ ε_p / 8 := by
        intro v hv
        -- `Real.log (X / 2^v) ≥ (1/2) * Real.log X` and `J_hi X + L X ≤ ⌊c_syr * log (X / 2^v)⌋₊`!
        have hlogX_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
          Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
        have hdiv_log : Filter.Tendsto (fun X : ℕ => (4 * c_syr * K_sh) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hlogX_top
        have hgap : 0 < c_syr - (1 + δ) * (c_hor / 2) := by linarith only [hc_syr_gt]
        set γ_v : ℝ := min (1 / 2) ((c_syr - (1 + δ) * (c_hor / 2)) / (4 * c_syr))
        have hγ_v_pos : 0 < γ_v := lt_min (by norm_num) (div_pos hgap (by positivity))
        have hγ_v_half : γ_v ≤ 1 / 2 := min_le_left _ _
        have hγ_v_c : c_syr * γ_v ≤ (c_syr - (1 + δ) * (c_hor / 2)) / 4 := by
          have h1 : γ_v ≤ (c_syr - (1 + δ) * (c_hor / 2)) / (4 * c_syr) := min_le_right _ _
          have h2 := (le_div_iff₀ (show 0 < 4 * c_syr by positivity)).mp h1
          linarith only [h2]
        have hinv_log : Filter.Tendsto (fun X : ℕ => ((v : ℝ) * Real.log 2 + 2) / Real.log (X : ℝ))
            Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hlogX_top
        have hconst_log : Filter.Tendsto (fun X : ℕ => (4 : ℝ) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hlogX_top
        filter_upwards [Filter.eventually_ge_atTop (max 4 (4 * 2 ^ v)),
          hk_top.eventually_ge_atTop 4, hk_hor,
          hL_top.eventually_ge_atTop (max 4 (⌈2 / ε⌉₊ + 2)),
          hk_neg_η.eventually (gt_mem_nhds (show 0 < ε_p / 16 by positivity)),
          hdiv_log.eventually (gt_mem_nhds (show 0 < ε_p / 16 by positivity)),
          hinv_log.eventually (gt_mem_nhds hγ_v_pos),
          hL_div_logX.eventually (gt_mem_nhds (show 0 < (c_syr - (1 + δ) * (c_hor / 2)) / 4 by positivity)),
          hconst_log.eventually (gt_mem_nhds (show 0 < min (1 / (40 * Real.log 2)) ((c_syr - (1 + δ) * (c_hor / 2)) / 4) by positivity))] with
            X hXbig hk4 hkX hLbig hη_sm hlog_sm hv_sm hLlog_sm h4_sm
        have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hXbig
        have hXv2 : 2 ≤ X / 2 ^ v := by
          have h1 : 4 * 2 ^ v ≤ X := le_trans (le_max_right _ _) hXbig
          exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (by linarith only [h1])
        have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
        have hYv_pos : (0 : ℝ) < ((X / 2 ^ v : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hYv_le_X : ((X / 2 ^ v : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X (2 ^ v)
        have hlogYv_le : Real.log ((X / 2 ^ v : ℕ) : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hYv_pos hYv_le_X
        have hlogYv_ge : (1 - γ_v) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
          have hdiv_ge : (X : ℝ) / ((2 ^ v : ℕ) : ℝ) - 1 ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
            have hnat : X < 2 ^ v * (X / 2 ^ v + 1) := by
              have := Nat.lt_div_mul_add (a := X) (b := 2 ^ v) (Nat.two_pow_pos v)
              linarith only [this, Nat.mul_comm (X / 2 ^ v) (2 ^ v)]
            have hR : (X : ℝ) < ((2 ^ v : ℕ) : ℝ) * (((X / 2 ^ v : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ))).mpr (by rw [mul_comm]; exact hR)
            linarith only [this]
          have hhalf_div : (X : ℝ) / (2 * ((2 ^ v : ℕ) : ℝ)) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
            have h1 : 4 * 2 ^ v ≤ X := le_trans (le_max_right _ _) hXbig
            have h1R : 4 * ((2 ^ v : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
            have h2v_pos : (0 : ℝ) < ((2 ^ v : ℕ) : ℝ) := by positivity
            have h2 : (2 : ℝ) ≤ (X : ℝ) / ((2 ^ v : ℕ) : ℝ) := (le_div_iff₀ h2v_pos).mpr (by linarith only [h1R])
            have h3 : (X : ℝ) / (2 * ((2 ^ v : ℕ) : ℝ)) = ((X : ℝ) / ((2 ^ v : ℕ) : ℝ)) / 2 := by ring
            linarith only [hdiv_ge, h2, h3]
          have hlog_ge1 : Real.log (X : ℝ) - ((v : ℝ) * Real.log 2 + 2) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
            have hlog_sub : Real.log ((X : ℝ) / (2 * ((2 ^ v : ℕ) : ℝ))) =
                Real.log (X : ℝ) - (Real.log 2 + (v : ℝ) * Real.log 2) := by
              rw [Real.log_div (ne_of_gt hXpos) (by positivity),
                  Real.log_mul (by norm_num) (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
            have hlog2_lt2 : Real.log 2 < 2 := by
              have h := log2_lt_hi; have hnum : (log2NumHi : ℝ) / 10 ^ 50 < 2 := by norm_num [log2NumHi]
              linarith only [h, hnum]
            have hle := Real.log_le_log (by positivity) hhalf_div
            linarith only [hle, hlog_sub, hlog2_lt2]
          have h1 : (v : ℝ) * Real.log 2 + 2 < γ_v * Real.log (X : ℝ) := (div_lt_iff₀ hlogX_pos).mp hv_sm
          linarith only [hlog_ge1, h1]
        have hlogYv_half : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
          have := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - γ_v by linarith only [hγ_v_half]) (le_of_lt hlogX_pos)
          linarith only [this, hlogYv_ge]
        have hlogYv_pos : 0 < Real.log ((X / 2 ^ v : ℕ) : ℝ) := by linarith only [hlogYv_half, hlogX_pos]
        -- Check `r X ≥ 2`, `r X ≤ L X`, `α_hi * (L X - 1) ≤ r X - 1`, `J_hi X ≤ k X`, `J_hi X + r X ≤ ⌊c_syr * log (X / 2^v)⌋₊`!
        have hL4 : 4 ≤ L X := le_trans (le_max_left _ _) hLbig
        have hL_eps : ⌈2 / ε⌉₊ + 2 ≤ L X := le_trans (le_max_right _ _) hLbig
        have hr_ge2 : 2 ≤ r X := by
          have h1 : (2 : ℝ) ≤ (α + ε) * (L X : ℝ) := by
            have hL4R : (4 : ℝ) ≤ (L X : ℝ) := by exact_mod_cast hL4
            nlinarith only [hα_gt, hε, hL4R]
          exact_mod_cast le_trans h1 (Nat.le_ceil _)
        have hr_le_L : r X ≤ L X := by
          dsimp only [r]
          exact Nat.ceil_le.mpr (by nlinarith only [htriv, show (0 : ℝ) ≤ (L X : ℝ) from Nat.cast_nonneg _])
        have hα_hi_cond : α_hi * (((L X - 1 : ℕ) : ℝ)) ≤ (((r X - 1 : ℕ) : ℝ)) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          have hr_ge : (α + ε) * (L X : ℝ) ≤ (r X : ℝ) := Nat.le_ceil _
          have h2eps : 2 / ε ≤ (L X : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈2 / ε⌉₊ ≤ L X by omega))
          have hεL : 2 ≤ ε * (L X : ℝ) := by have := (div_le_iff₀ hε).mp h2eps; linarith only [this]
          dsimp only [α_hi] at hα_hi_gt hα_hi_lt ⊢
          nlinarith only [hr_ge, hεL, hα_hi_gt, hα_hi_lt]
        have hJ_hi_le_k : J_hi X ≤ k X := by
          dsimp only [J_hi]
          exact Nat.ceil_le.mpr (by
            have hkR : (4 : ℝ) ≤ (k X : ℝ) := by exact_mod_cast hk4
            nlinarith only [hδ_q, hkR])
        have hJ_hi_le_csyr : (J_hi X : ℝ) ≤ c_syr * Real.log (X : ℝ) := by
          have hkR : (k X : ℝ) ≤ c_hor * Real.log (X : ℝ) :=
            le_trans (Nat.cast_le.mpr hkX) (Nat.floor_le (by positivity))
          have hceil : (J_hi X : ℝ) ≤ ((1 + δ) / 2) * (k X : ℝ) + 1 := by
            dsimp only [J_hi]; linarith only [Nat.ceil_lt_add_one (show 0 ≤ ((1 + δ) / 2) * (k X : ℝ) by positivity)]
          have h4lt : (4 : ℝ) < ((c_syr - (1 + δ) * (c_hor / 2)) / 4) * Real.log (X : ℝ) :=
            (div_lt_iff₀ hlogX_pos).mp (lt_of_lt_of_le h4_sm (min_le_right _ _))
          have hmul : ((1 + δ) / 2) * (k X : ℝ) ≤ ((1 + δ) * (c_hor / 2)) * Real.log (X : ℝ) := by
            have := mul_le_mul_of_nonneg_left hkR (show 0 ≤ (1 + δ) / 2 by positivity)
            linarith only [this]
          linarith only [hceil, hmul, h4lt]
        -- Union bound over `i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X)` on `oddIcc (X / 2^v)`!
        have hunion : probOddIcc (X / 2 ^ v) (fun N =>
            ∃ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
              (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1) ≤
            ∑ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
              probOddIcc (X / 2 ^ v) (fun N =>
                (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1) := by
          unfold probOddIcc
          rw [← Finset.sum_div]
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have hsub : (oddIcc (X / 2 ^ v)).filter (fun N =>
              ∃ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
                (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1) ⊆
              (Finset.Ico (J_lo_cut X) (J_hi X)).biUnion (fun i₀ =>
                (oddIcc (X / 2 ^ v)).filter (fun N =>
                  (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1)) := by
            intro N hN
            rcases Finset.mem_filter.mp hN with ⟨hN_odd, i₀, hi₀, hsum⟩
            exact Finset.mem_biUnion.mpr ⟨i₀, hi₀, Finset.mem_filter.mpr ⟨hN_odd, hsum⟩⟩
          have hcard_nat := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          have hcard_R : (((oddIcc (X / 2 ^ v)).filter (fun N =>
              ∃ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
                (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1)).card : ℝ) ≤
              ∑ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
                (((oddIcc (X / 2 ^ v)).filter (fun N =>
                  (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1)).card : ℝ) := by
            rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hcard_nat
          refine le_trans (le_of_eq ?_) (le_trans hcard_R (le_of_eq ?_))
          · exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))
          · exact Finset.sum_congr rfl fun i₀ _ =>
              congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext N; simp only [Finset.mem_filter]))
        -- Bound every summand `i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X)`!
        have hterm : ∀ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
            probOddIcc (X / 2 ^ v) (fun N => (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1) ≤
              Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) +
                K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ)) := by
          intro i₀ hi₀
          rcases Finset.mem_Ico.mp hi₀ with ⟨hi₀_lo, hi₀_hi⟩
          have hi₀_cond : (1 / 10 : ℝ) * Real.log ((X / 2 ^ v : ℕ) : ℝ) / Real.log 2 ≤ (i₀ : ℝ) := by
            have h1 : (1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2 - 1 ≤ (J_lo_cut X : ℝ) := by
              have := Nat.sub_one_lt_floor ((1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2)
              dsimp only [J_lo_cut]; linarith only [this]
            have h4lt : (4 : ℝ) < (1 / (40 * Real.log 2)) * Real.log (X : ℝ) :=
              (div_lt_iff₀ hlogX_pos).mp (lt_of_lt_of_le h4_sm (min_le_left _ _))
            have h1lt : (1 : ℝ) < (1 / 40 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by
              have hrw : (1 / (40 * Real.log 2)) * Real.log (X : ℝ) = (1 / 40 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by ring
              linarith only [h4lt, hrw]
            have hle_i : (J_lo_cut X : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast hi₀_lo
            have hle_log : (1 / 10 : ℝ) * Real.log ((X / 2 ^ v : ℕ) : ℝ) / Real.log 2 ≤
                (1 / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogYv_le (by norm_num)) (le_of_lt hlog2_pos)
            have hdiff : (1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2 - (1 / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2 =
                (1 / 40 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by ring
            linarith only [h1, h1lt, hle_i, hle_log, hdiff]
          have hid_cond : i₀ + (r X - 1) ≤ ⌊c_syr * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
            apply Nat.le_floor
            have h1 : ((i₀ + (r X - 1) : ℕ) : ℝ) ≤ (J_hi X : ℝ) + (L X : ℝ) := by
              exact_mod_cast (show i₀ + (r X - 1) ≤ J_hi X + L X by omega)
            have hkR : (k X : ℝ) ≤ c_hor * Real.log (X : ℝ) :=
              le_trans (Nat.cast_le.mpr hkX) (Nat.floor_le (by positivity))
            have hceil : (J_hi X : ℝ) ≤ ((1 + δ) / 2) * (k X : ℝ) + 1 := by
              dsimp only [J_hi]; linarith only [Nat.ceil_lt_add_one (show 0 ≤ ((1 + δ) / 2) * (k X : ℝ) by positivity)]
            have hJ_R : ((1 + δ) / 2) * (k X : ℝ) ≤ (1 + δ) * (c_hor / 2) * Real.log (X : ℝ) := by
              have := mul_le_mul_of_nonneg_left hkR (show 0 ≤ (1 + δ) / 2 by positivity)
              linarith only [this]
            have hL_R : (L X : ℝ) < ((c_syr - (1 + δ) * (c_hor / 2)) / 4) * Real.log (X : ℝ) :=
              (div_lt_iff₀ hlogX_pos).mp hLlog_sm
            have h4_R : (4 : ℝ) < ((c_syr - (1 + δ) * (c_hor / 2)) / 4) * Real.log (X : ℝ) :=
              (div_lt_iff₀ hlogX_pos).mp (lt_of_lt_of_le h4_sm (min_le_right _ _))
            have hcsyr_Yv : c_syr * ((1 - γ_v) * Real.log (X : ℝ)) ≤ c_syr * Real.log ((X / 2 ^ v : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hlogYv_ge (le_of_lt hc_syr_pos)
            have hcsyr_expand : c_syr * ((1 - γ_v) * Real.log (X : ℝ)) =
                c_syr * Real.log (X : ℝ) - (c_syr * γ_v) * Real.log (X : ℝ) := by ring
            have hγ_term : (c_syr * γ_v) * Real.log (X : ℝ) ≤
                ((c_syr - (1 + δ) * (c_hor / 2)) / 4) * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_right hγ_v_c (le_of_lt hlogX_pos)
            linarith only [h1, hceil, hJ_R, hL_R, h4_R, hcsyr_Yv, hcsyr_expand, hγ_term]
          have htv := hsh_tv hXv2 hi₀_cond hid_cond (fun S => S ≤ L X - 1)
          have hlaw : syrSumLaw (r X - 1) (fun S => S ≤ L X - 1) ≤
              Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) := by
            rw [syrSumLaw_le_eq_binom_tail_ev (by omega)]
            have hch := binom_tail_le_exp_neg_binRate_ev hα_hi_gt hα_hi_lt hα_hi_cond
            have hL_ge : c * Real.log (k X : ℝ) - 2 ≤ ((L X - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_one]
              have := Nat.sub_one_lt_floor (c * Real.log (k X : ℝ))
              dsimp only [L]; linarith only [this]
            have hexp_le : Real.exp (-(((L X - 1 : ℕ) : ℝ)) * binRate α_hi) ≤
                Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) := by
              have hk_pos : (0 : ℝ) < (k X : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have h1 := mul_le_mul_of_nonneg_right hL_ge hbr_nn
              dsimp only [η]; nlinarith only [h1]
            exact le_trans hch hexp_le
          linarith only [(abs_le.mp htv).2, hlaw]
        have hsum_le : ∑ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
            probOddIcc (X / 2 ^ v) (fun N => (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1) ≤
            (J_hi X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) +
              K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) := by
          calc ∑ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
                probOddIcc (X / 2 ^ v) (fun N => (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1)
              ≤ ∑ _i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
                  (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) +
                    K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) := Finset.sum_le_sum hterm
            _ = (((Finset.Ico (J_lo_cut X) (J_hi X)).card : ℕ) : ℝ) *
                  (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) +
                    K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (J_hi X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) +
                  K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) := by
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le (J_hi X) (J_lo_cut X)
        have hpieceA : (J_hi X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η))) < ε_p / 16 := by
          have hk_pos : (0 : ℝ) < (k X : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1 : (J_hi X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η))) ≤
              (k X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_hi_le_k) (by positivity)
          have h2 : (k X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η))) =
              Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-η) := by
            have hk_rpow : (k X : ℝ) * (k X : ℝ) ^ (-(1 + η)) = (k X : ℝ) ^ (-η) := by
              calc (k X : ℝ) * (k X : ℝ) ^ (-(1 + η))
                  = (k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-(1 + η)) := by rw [Real.rpow_one]
                _ = (k X : ℝ) ^ ((1 : ℝ) + -(1 + η)) := (Real.rpow_add hk_pos _ _).symm
                _ = (k X : ℝ) ^ (-η) := by congr 1; ring
            calc (k X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)))
                = Real.exp (2 * binRate α_hi) * ((k X : ℝ) * (k X : ℝ) ^ (-(1 + η))) := by ring
              _ = Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-η) := by rw [hk_rpow]
          linarith only [h1, h2, hη_sm]
        have hpieceB : (J_hi X : ℝ) * (K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) < ε_p / 16 := by
          have hrpow : (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ)) ≤
              4 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (1 / 2 : ℝ) * Real.log (X : ℝ))
              hlogYv_half (by norm_num : (-(2 : ℝ)) ≤ 0)
            rw [Real.mul_rpow (by norm_num) (le_of_lt hlogX_pos)] at h1
            have h2 : (1 / 2 : ℝ) ^ (-(2 : ℝ)) = 4 := by
              rw [show (-(2 : ℝ)) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num
            rwa [h2] at h1
          have h1 : (J_hi X : ℝ) * (K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) ≤
              (c_syr * Real.log (X : ℝ)) * (K_sh * (4 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))) :=
            mul_le_mul hJ_hi_le_csyr (mul_le_mul_of_nonneg_left hrpow (le_of_lt hK_sh_pos))
              (by positivity) (by positivity)
          have h2 : (c_syr * Real.log (X : ℝ)) * (K_sh * (4 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))) =
              (4 * c_syr * K_sh) / Real.log (X : ℝ) := by
            have hrw : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = (Real.log (X : ℝ))⁻¹ := by
              calc Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
                  = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by rw [Real.rpow_one]
                _ = (Real.log (X : ℝ)) ^ ((1 : ℝ) + -(2 : ℝ)) := (Real.rpow_add hlogX_pos _ _).symm
                _ = (Real.log (X : ℝ)) ^ (-(1 : ℝ)) := by congr 1; norm_num
                _ = (Real.log (X : ℝ))⁻¹ := Real.rpow_neg_one _
            calc (c_syr * Real.log (X : ℝ)) * (K_sh * (4 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))))
                = (4 * c_syr * K_sh) * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by ring
              _ = (4 * c_syr * K_sh) / Real.log (X : ℝ) := by rw [hrw, div_eq_mul_inv]
          linarith only [h1, h2, hlog_sm]
        have hdist : (J_hi X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) +
            K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) =
            (J_hi X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η))) +
            (J_hi X : ℝ) * (K_sh * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) := by ring
        linarith only [hunion, hsum_le, hdist, hpieceA, hpieceB]
      have hpart2_all : ∀ᶠ X : ℕ in Filter.atTop,
          ∀ v ∈ Finset.range V,
            probOddIcc (X / 2 ^ v) (fun N =>
              ∃ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
                (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1) ≤ ε_p / 8 := by
        rw [Filter.eventually_all_finset]
        intro v hv; exact hpart2_v v (Finset.mem_range.mp hv)
      -- Assemble Part 1 + Concentration 1 + Concentration 2 + Part 2!
      obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
        ((Filter.eventually_ge_atTop 4).and
          ((hk_top.eventually_ge_atTop 4).and
            ((hL_top.eventually_ge_atTop (max 4 (⌈2 / ε⌉₊ + 2))).and
              ((hk_cut_ge).and
                ((hk_neg_η.eventually (gt_mem_nhds (show 0 < ε_p / 8 by positivity))).and
                  ((hX_half.eventually (gt_mem_nhds (show 0 < ε_p / 8 by positivity))).and
                    ((hconc_hi.eventually (lt_mem_nhds (show 1 - ε_p / 8 < 1 by linarith only [hε_p]))).and
                      ((hconc_cut.eventually (lt_mem_nhds (show 1 - ε_p / 8 < 1 by linarith only [hε_p]))).and
                        (hpart2_all)))))))))
      refine ⟨X₀, fun X hX => ?_⟩
      obtain ⟨hX4, hk4, hLbig, ⟨_, hLd, hJlocut_le⟩, hη_sm, hXh_sm, hchiX, hccutX, hp2_all⟩ := hX₀ X hX
      have hX1 : 1 ≤ X := by omega
      have hL4 : 4 ≤ L X := le_trans (le_max_left _ _) hLbig
      have hL_eps : ⌈2 / ε⌉₊ + 2 ≤ L X := le_trans (le_max_right _ _) hLbig
      have hLpos : (0 : ℝ) < (L X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hr_ge2 : 2 ≤ r X := by
        have h1 : (2 : ℝ) ≤ (α + ε) * (L X : ℝ) := by
          have hL4R : (4 : ℝ) ≤ (L X : ℝ) := by exact_mod_cast hL4
          nlinarith only [hα_gt, hε, hL4R]
        exact_mod_cast le_trans h1 (Nat.le_ceil _)
      -- Part 1 bound on `E1 := ∃ j, j + L X ≤ d_use X ∧ r X ≤ compOddCount (L X) (compIter j n)`:
      have hp1 : probIcc X (fun n => ∃ j, j + L X ≤ d_use X ∧ r X ≤ compOddCount (L X) (compIter j n)) < ε_p / 4 := by
        by_cases hL_duse : L X ≤ d_use X
        · let Q1 : (Fin (d_use X) → Bool) → Prop := fun v =>
            ∃ j : Fin (d_use X + 1 - L X),
              r X ≤ ((Finset.univ : Finset (Fin (L X))).filter
                (fun i => v ⟨j.1 + i.1, by omega⟩ = true)).card
          have hmono1 : probIcc X (fun n => ∃ j, j + L X ≤ d_use X ∧ r X ≤ compOddCount (L X) (compIter j n)) ≤
              probIcc X (fun n => Q1 (compParityVec (d_use X) n)) := by
            refine probIcc_mono_ev X fun n _ ⟨j, hjL, hodd⟩ => ?_
            refine ⟨⟨j, by omega⟩, ?_⟩
            rwa [← compOddCount_iter_eq_card_true_ev hjL n]
          have hlift1 := probIcc_parityVec_le_ev hX1 Q1
          have hcardQ1 : (((Finset.univ : Finset (Fin (d_use X) → Bool)).filter Q1).card : ℝ) / (2 : ℝ) ^ (d_use X) ≤
              Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-η) := by
            have hsub : (Finset.univ : Finset (Fin (d_use X) → Bool)).filter Q1 ⊆
                (Finset.univ : Finset (Fin (d_use X + 1 - L X))).biUnion (fun j =>
                  (Finset.univ : Finset (Fin (d_use X) → Bool)).filter
                    (fun v => r X ≤ ((Finset.univ : Finset (Fin (L X))).filter
                      (fun i => v ⟨j.1 + i.1, by omega⟩ = true)).card)) := by
              intro v hv
              rcases (Finset.mem_filter.mp hv).2 with ⟨j, hj⟩
              exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hj⟩⟩
            have hcard_nat : ((Finset.univ : Finset (Fin (d_use X) → Bool)).filter Q1).card ≤
                (d_use X + 1 - L X) * (2 ^ (d_use X - L X) *
                  ∑ t ∈ (Finset.range (L X + 1)).filter (fun t => r X ≤ t), Nat.choose (L X) t) := by
              calc ((Finset.univ : Finset (Fin (d_use X) → Bool)).filter Q1).card
                  ≤ _ := Finset.card_le_card hsub
                _ ≤ ∑ j : Fin (d_use X + 1 - L X), _ := Finset.card_biUnion_le
                _ = ∑ _j : Fin (d_use X + 1 - L X), (2 ^ (d_use X - L X) *
                      ∑ t ∈ (Finset.range (L X + 1)).filter (fun t => r X ≤ t), Nat.choose (L X) t) :=
                    Finset.sum_congr rfl fun j _ => comp_window_oddCount_card_ev (by omega)
                _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            have hcard_R : (((Finset.univ : Finset (Fin (d_use X) → Bool)).filter Q1).card : ℝ) / (2 : ℝ) ^ (d_use X) ≤
                ((d_use X + 1 - L X : ℕ) : ℝ) *
                  ((∑ t ∈ (Finset.range (L X + 1)).filter (fun t => r X ≤ t), ((Nat.choose (L X) t : ℕ) : ℝ)) *
                    (1 / 2 : ℝ) ^ (L X)) := by
              have hR : (((Finset.univ : Finset (Fin (d_use X) → Bool)).filter Q1).card : ℝ) ≤
                  ((d_use X + 1 - L X : ℕ) : ℝ) * ((2 : ℝ) ^ (d_use X - L X) *
                    ∑ t ∈ (Finset.range (L X + 1)).filter (fun t => r X ≤ t), ((Nat.choose (L X) t : ℕ) : ℝ)) := by
                exact_mod_cast hcard_nat
              have hdiv := div_le_div_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d_use X))
              have hpow_split : (2 : ℝ) ^ (d_use X) = (2 : ℝ) ^ (d_use X - L X) * (2 : ℝ) ^ (L X) := by
                rw [← pow_add, Nat.sub_add_cancel hL_duse]
              have hrw : ((d_use X + 1 - L X : ℕ) : ℝ) * ((2 : ℝ) ^ (d_use X - L X) *
                  ∑ t ∈ (Finset.range (L X + 1)).filter (fun t => r X ≤ t), ((Nat.choose (L X) t : ℕ) : ℝ)) /
                  (2 : ℝ) ^ (d_use X) =
                  ((d_use X + 1 - L X : ℕ) : ℝ) *
                    ((∑ t ∈ (Finset.range (L X + 1)).filter (fun t => r X ≤ t), ((Nat.choose (L X) t : ℕ) : ℝ)) *
                      (1 / 2 : ℝ) ^ (L X)) := by
                rw [hpow_split, one_div, inv_pow]
                have h2a : (2 : ℝ) ^ (d_use X - L X) ≠ 0 := by positivity
                have h2b : (2 : ℝ) ^ (L X) ≠ 0 := by positivity
                field_simp [h2a, h2b]
              rwa [hrw] at hdiv
            have hch := binom_tail_le_exp_neg_binRate_ev hα_hi_gt hα_hi_lt (M := L X) (r := r X) (by
              have hr_ge : (α + ε) * (L X : ℝ) ≤ (r X : ℝ) := Nat.le_ceil _
              dsimp only [α_hi]; nlinarith only [hr_ge, hε, hLpos])
            have hcnt_le : ((d_use X + 1 - L X : ℕ) : ℝ) ≤ (k X : ℝ) := by
              have hle_k : d_use X ≤ k X := Nat.min_le_left (k X) (d_block X)
              have : d_use X + 1 - L X ≤ k X := by omega
              exact_mod_cast this
            have hexp_le : Real.exp (-(L X : ℝ) * binRate α_hi) ≤
                Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)) := by
              have hk_pos : (0 : ℝ) < (k X : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [Real.rpow_def_of_pos hk_pos, ← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hL_ge : c * Real.log (k X : ℝ) - 1 ≤ (L X : ℝ) := by
                have := Nat.sub_one_lt_floor (c * Real.log (k X : ℝ))
                dsimp only [L]; linarith only [this]
              have h1 := mul_le_mul_of_nonneg_right hL_ge hbr_nn
              dsimp only [η]; nlinarith only [h1, hbr_nn]
            have hk_pos : (0 : ℝ) < (k X : ℝ) := Nat.cast_pos.mpr (by omega)
            have hk_rpow : (k X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η))) =
                Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-η) := by
              have h1 : (k X : ℝ) * (k X : ℝ) ^ (-(1 + η)) = (k X : ℝ) ^ (-η) := by
                calc (k X : ℝ) * (k X : ℝ) ^ (-(1 + η))
                    = (k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-(1 + η)) := by rw [Real.rpow_one]
                  _ = (k X : ℝ) ^ ((1 : ℝ) + -(1 + η)) := (Real.rpow_add hk_pos _ _).symm
                  _ = (k X : ℝ) ^ (-η) := by congr 1; ring
              calc (k X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η)))
                  = Real.exp (2 * binRate α_hi) * ((k X : ℝ) * (k X : ℝ) ^ (-(1 + η))) := by ring
                _ = Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-η) := by rw [h1]
            calc (((Finset.univ : Finset (Fin (d_use X) → Bool)).filter Q1).card : ℝ) / (2 : ℝ) ^ (d_use X)
                ≤ ((d_use X + 1 - L X : ℕ) : ℝ) * Real.exp (-(L X : ℝ) * binRate α_hi) :=
                  le_trans hcard_R (mul_le_mul_of_nonneg_left hch (Nat.cast_nonneg _))
              _ ≤ (k X : ℝ) * (Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-(1 + η))) :=
                  mul_le_mul hcnt_le hexp_le (le_of_lt (Real.exp_pos _)) (Nat.cast_nonneg _)
              _ = Real.exp (2 * binRate α_hi) * (k X : ℝ) ^ (-η) := hk_rpow
          have h2d_le : (2 : ℝ) ^ (d_use X) / (X : ℝ) ≤ (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
            have h2d : (2 : ℝ) ^ (d_use X) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
              rw [Real.rpow_def_of_pos hXpos,
                  show (2 : ℝ) ^ (d_use X) = Real.exp ((d_use X : ℝ) * Real.log 2) by
                    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
              apply Real.exp_le_exp.mpr
              have h1 : (d_use X : ℝ) ≤ (d_block X : ℝ) := by exact_mod_cast Nat.min_le_right (k X) (d_block X)
              have h2 : (d_block X : ℝ) ≤ (1 / 2 : ℝ) * Real.log (X : ℝ) / Real.log 2 :=
                Nat.floor_le (by
                  have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
                  positivity)
              have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hlog2_pos)
              rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h3; linarith only [h3]
            calc (2 : ℝ) ^ (d_use X) / (X : ℝ)
                ≤ (X : ℝ) ^ (1 / 2 : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right h2d (le_of_lt hXpos)
              _ = (X : ℝ) ^ (-(1 / 2 : ℝ)) := by
                  rw [div_eq_mul_inv, show (X : ℝ)⁻¹ = (X : ℝ) ^ (-(1 : ℝ)) from (Real.rpow_neg_one _).symm,
                      ← Real.rpow_add hXpos]; congr 1; norm_num
          linarith only [hmono1, hlift1, hcardQ1, h2d_le, hη_sm, hXh_sm]
        · -- `d_use X < L X`: set of `j` with `j + L X ≤ d_use X` is EMPTY!
          have hzero : probIcc X (fun n => ∃ j, j + L X ≤ d_use X ∧ r X ≤ compOddCount (L X) (compIter j n)) = 0 := by
            have hcongr : probIcc X (fun n => ∃ j, j + L X ≤ d_use X ∧ r X ≤ compOddCount (L X) (compIter j n)) =
                probIcc X (fun _ => False) :=
              probIcc_congr_ev X fun _ _ => ⟨fun ⟨j, hj, _⟩ => by omega, False.elim⟩
            rw [hcongr]; unfold probIcc; simp
          rw [hzero]; positivity
      -- Part 2 bound via `probIcc_stripTwos_sub_le` at `p = 0`:
      have hp2 : probIcc X (fun n =>
          ∃ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
            (syracuseVals (r X - 1) (syracuseIter i₀ (stripTwos n))).sum ≤ L X - 1) < ε_p / 4 := by
        have hlift2 := probIcc_stripTwos_sub_le hX1 (V := V)
          (fun N => ∃ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
            (syracuseVals (r X - 1) (syracuseIter i₀ N)).sum ≤ L X - 1)
          (p := 0) (ε := ε_p / 8) le_rfl (by norm_num) (by positivity) fun v hv => by
            rw [sub_zero, abs_of_nonneg (probOddIcc_nonneg _ _)]
            exact hp2_all v (Finset.mem_range.mpr hv)
        rw [sub_zero, abs_of_nonneg (probIcc_nonneg_ev _ _)] at hlift2
        linarith only [hlift2, hV_bd]
      -- Concentration bad events:
      have hbad_hi : probIcc X (fun n => ¬ (k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum)) < ε_p / 8 := by
        have h1 : probIcc X (fun n => k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum) > 1 - ε_p / 8 :=
          lt_of_lt_of_le hchiX (probIcc_mono_ev X fun _ _ h => h.2)
        rw [probIcc_compl_ev hX1]; linarith only [h1]
      have hbad_lo : probIcc X (fun n => ¬ (twoVal n + (syracuseVals (J_lo_cut X) (stripTwos n)).sum ≤ d_block X - L X)) < ε_p / 8 := by
        have hsum_mono : ∀ N : ℕ, (syracuseVals (J_lo_cut X) N).sum ≤
            (syracuseVals ⌊((1 - 1 / 5 : ℝ) / 2) * (k_cut X : ℝ)⌋₊ N).sum := by
          intro N
          set b := ⌊((1 - 1 / 5 : ℝ) / 2) * (k_cut X : ℝ)⌋₊
          have hadd := syracuseVals_sum_add_ev (J_lo_cut X) (b - J_lo_cut X) N
          rw [Nat.add_sub_cancel' hJlocut_le] at hadd; omega
        have h1 : probIcc X (fun n => twoVal n + (syracuseVals (J_lo_cut X) (stripTwos n)).sum ≤ d_block X - L X) > 1 - ε_p / 8 :=
          lt_of_lt_of_le hccutX (probIcc_mono_ev X fun n _ h => le_trans (Nat.add_le_add_left (hsum_mono _) _) h.1)
        rw [probIcc_compl_ev hX1]; linarith only [h1]
      -- Combine: if `compWindowMaxOdd > (α + ε) * L`, then EITHER Part 1 OR `¬ conc_hi` OR `¬ conc_lo` OR Part 2!
      set BadAll : ℕ → Prop := fun n => ¬ ((compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ) ≤ α + ε)
      set B1 : ℕ → Prop := fun n => ∃ j, j + L X ≤ d_use X ∧ r X ≤ compOddCount (L X) (compIter j n)
      set B2 : ℕ → Prop := fun n => ¬ (k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum)
      set B3 : ℕ → Prop := fun n => ¬ (twoVal n + (syracuseVals (J_lo_cut X) (stripTwos n)).sum ≤ d_block X - L X)
      set B4 : ℕ → Prop := fun n => ∃ i₀ ∈ Finset.Ico (J_lo_cut X) (J_hi X),
        (syracuseVals (r X - 1) (syracuseIter i₀ (stripTwos n))).sum ≤ L X - 1
      have hcov : ∀ n ∈ Finset.Icc 1 X, BadAll n → B1 n ∨ B2 n ∨ B3 n ∨ B4 n := by
        intro n hn hbad
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        -- `compWindowMaxOdd (k X) (L X) n ≥ r X`, so `L X ≤ k X` and some `j + L X ≤ k X` has `r X ≤ compOddCount`!
        have hge_r : r X ≤ compWindowMaxOdd (k X) (L X) n := by
          have hgt : α + ε < (compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ) := lt_of_not_ge hbad
          have hmul : (α + ε) * (L X : ℝ) < (compWindowMaxOdd (k X) (L X) n : ℝ) := (lt_div_iff₀ hLpos).mp hgt
          exact Nat.ceil_le.mpr (le_of_lt hmul)
        have hLk : L X ≤ k X := by
          by_contra hlt
          have h0 : compWindowMaxOdd (k X) (L X) n = 0 := by
            unfold compWindowMaxOdd
            rw [show k X + 1 - L X = 0 by omega]; simp
          omega
        have hex_j : ∃ j, j + L X ≤ k X ∧ r X ≤ compOddCount (L X) (compIter j n) := by
          by_contra hall
          have hle : compWindowMaxOdd (k X) (L X) n ≤ r X - 1 :=
            (compWindowMaxOdd_le_iff hLk).mpr fun j hj => by
              have hnot : ¬ (r X ≤ compOddCount (L X) (compIter j n)) := fun h => hall ⟨j, hj, h⟩
              omega
          omega
        obtain ⟨j, hjL, hodd⟩ := hex_j
        by_cases h1 : j + L X ≤ d_use X
        · exact Or.inl ⟨j, h1, hodd⟩
        · by_cases h2 : k X ≤ twoVal n + (syracuseVals (J_hi X) (stripTwos n)).sum
          · by_cases h3 : twoVal n + (syracuseVals (J_lo_cut X) (stripTwos n)).sum ≤ d_block X - L X
            · right; right; right
              have hduse_eq : d_use X = d_block X := by
                have hlt_k : d_use X < k X := by omega
                dsimp only [d_use] at hlt_k ⊢
                by_cases hle : k X ≤ d_block X
                · rw [min_eq_left hle] at hlt_k; omega
                · exact min_eq_right (le_of_not_ge hle)
              have hj_gt : d_block X < j + L X := by omega
              exact comp_late_window_syr_bridge_ev hn1 hr_ge2 hLd h3 h2 ⟨j, hj_gt, hjL, hodd⟩
            · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inl h2)
      -- 4-way union bound on `probIcc X`!
      have hunion4 : probIcc X BadAll ≤ probIcc X B1 + probIcc X B2 + probIcc X B3 + probIcc X B4 := by
        have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
        have hr : ∀ (P : ℕ → Prop) (inst : DecidablePred P),
            probIcc X P = ((@Finset.filter ℕ P inst (Finset.Icc 1 X)).card : ℝ) / (X : ℝ) := fun P inst => by
          unfold probIcc
          exact congrArg (fun m : ℕ => (m : ℝ) / (X : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
        rw [hr BadAll _, hr B1 _, hr B2 _, hr B3 _, hr B4 _, ← add_div, ← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hXpos)
        have hsub : (Finset.Icc 1 X).filter BadAll ⊆
            ((Finset.Icc 1 X).filter B1) ∪ ((Finset.Icc 1 X).filter B2) ∪
            ((Finset.Icc 1 X).filter B3) ∪ ((Finset.Icc 1 X).filter B4) := by
          intro n hn
          rcases Finset.mem_filter.mp hn with ⟨hI, hB⟩
          rcases hcov n hI hB with h1 | h2 | h3 | h4
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, h1⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, h2⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, h3⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, h4⟩)
        have hnat : ((Finset.Icc 1 X).filter BadAll).card ≤
            ((Finset.Icc 1 X).filter B1).card + ((Finset.Icc 1 X).filter B2).card +
            ((Finset.Icc 1 X).filter B3).card + ((Finset.Icc 1 X).filter B4).card := by
          calc ((Finset.Icc 1 X).filter BadAll).card
              ≤ _ := Finset.card_le_card hsub
            _ ≤ (((Finset.Icc 1 X).filter B1) ∪ ((Finset.Icc 1 X).filter B2) ∪ ((Finset.Icc 1 X).filter B3)).card +
                  ((Finset.Icc 1 X).filter B4).card := Finset.card_union_le _ _
            _ ≤ (((Finset.Icc 1 X).filter B1) ∪ ((Finset.Icc 1 X).filter B2)).card +
                  ((Finset.Icc 1 X).filter B3).card + ((Finset.Icc 1 X).filter B4).card :=
                Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        exact_mod_cast hnat
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg_ev _ _)]
      linarith only [hunion4, hp1, hbad_hi, hbad_lo, hp2, hε_p]
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hbad_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    have hcomp := probIcc_compl_ev hX1 (fun n => (compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ) ≤ α + ε)
    linarith only [hcomp]

/-- Lower bound half of the Erdős–Rényi (1970) New LLN on `[1, X]` (`4.82×` past Terras):
pure Terras disjoint-block independence on `d X := min (k X) ⌊(1/4) log_2 X⌋₊` + Stirling lower bound! -/
private lemma compressed_erdos_renyi_lower_Icc_ev
    {c_hor c : ℝ} (hc_hor0 : 0 < c_hor) (_hc_hor_hi : c_hor < 2 / Real.log (4 / 3 : ℝ))
    (hc0 : 0 < c) {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c_hor * Real.log (X : ℝ)⌋₊)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        let L := ⌊c * Real.log (k X : ℝ)⌋₊
        erdosRenyiAlpha c - ε ≤ (compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set α := erdosRenyiAlpha c
  obtain ⟨hα_gt, hα_le1⟩ := erdosRenyiAlpha_bounds hc0
  have hbr_α_le : binRate α ≤ 1 / c := binRate_erdosRenyiAlpha_le hc0
  set α_lo : ℝ := max ((1 / 2 + α) / 2) (α - ε)
  have hα_lo_gt : 1 / 2 < α_lo := lt_of_lt_of_le (by linarith only [hα_gt]) (le_max_left _ _)
  have hα_lo_lt : α_lo < α := max_lt (by linarith only [hα_gt]) (by linarith only [hε])
  have hα_lo_lt1 : α_lo < 1 := lt_of_lt_of_le hα_lo_lt hα_le1
  have hα_lo_ge : α - ε ≤ α_lo := le_max_right _ _
  have hbr_lo_lt : binRate α_lo < 1 / c :=
    lt_of_lt_of_le (binRate_strictMonoOn ⟨le_of_lt hα_lo_gt, le_of_lt hα_lo_lt1⟩ ⟨le_of_lt hα_gt, hα_le1⟩ hα_lo_lt) hbr_α_le
  set η : ℝ := 1 - c * binRate α_lo
  have hη_pos : 0 < η := by
    dsimp only [η]; have := (lt_div_iff₀ hc0).mp hbr_lo_lt; linarith only [this]
  set L : ℕ → ℕ := fun X => ⌊c * Real.log (k X : ℝ)⌋₊
  have hL_top : Filter.Tendsto L Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 := Filter.Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk_top))
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  -- Stirling lower bound along `r_of m := ⌈α_lo * m⌉₊`:
  let r_of : ℕ → ℕ := fun m => ⌈α_lo * (m : ℝ)⌉₊
  have hr_le : ∀ᶠ m : ℕ in Filter.atTop, r_of m ≤ m := by
    filter_upwards [Filter.eventually_ge_atTop (⌈1 / (1 - α_lo)⌉₊ + 1)] with m hm
    dsimp only [r_of]
    exact Nat.ceil_le.mpr (by nlinarith only [hα_lo_lt1, show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg _])
  have hr_lim : Filter.Tendsto (fun m : ℕ => (r_of m : ℝ) / (m : ℝ)) Filter.atTop (nhds α_lo) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Filter.Tendsto (fun m : ℕ => α_lo + 1 / (m : ℝ)) Filter.atTop (nhds α_lo) by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := α_lo)).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      exact (le_div_iff₀ hm_pos).mpr (Nat.le_ceil _)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h1 : (r_of m : ℝ) ≤ α_lo * (m : ℝ) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (by linarith only [hα_lo_gt]) (Nat.cast_nonneg _)))
      have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hm_pos)
      rwa [add_div, mul_div_cancel_right₀ _ (ne_of_gt hm_pos)] at hdiv
  have hstirling := tendsto_log_choose_div_pow_two (by linarith only [hα_lo_gt]) (le_of_lt hα_lo_lt1) hr_le hr_lim
  have hchoose_lb : ∀ᶠ m : ℕ in Filter.atTop,
      Real.exp (-(m : ℝ) * (binRate α_lo + η / (2 * c))) ≤ (Nat.choose m (r_of m) : ℝ) / (2 : ℝ) ^ m := by
    have hgap_lt : -(binRate α_lo + η / (2 * c)) < -binRate α_lo := by
      have hpos : 0 < η / (2 * c) := by positivity
      linarith only [hpos]
    filter_upwards [Filter.eventually_ge_atTop 1, hr_le, hstirling.eventually (lt_mem_nhds hgap_lt)] with m hm hr_m hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hmul := mul_lt_mul_of_pos_left hlt hm_pos
    rw [show (m : ℝ) * (1 / (m : ℝ) * Real.log ((Nat.choose m (r_of m) : ℝ) / (2 : ℝ) ^ m)) =
        Real.log ((Nat.choose m (r_of m) : ℝ) / (2 : ℝ) ^ m) by field_simp [ne_of_gt hm_pos]] at hmul
    have hch_pos : (0 : ℝ) < (Nat.choose m (r_of m) : ℝ) / (2 : ℝ) ^ m :=
      div_pos (Nat.cast_pos.mpr (Nat.choose_pos hr_m)) (by positivity)
    rw [← Real.exp_log hch_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hmul])
  -- Disjoint-block parameters inside `d X := min (k X) ⌊(1/4) log_2 X⌋₊`!
  set d : ℕ → ℕ := fun X => min (k X) ⌊(1 / 4 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
  set M : ℕ → ℕ := fun X => d X / L X
  set c_min : ℝ := min (1 / 2) (1 / (8 * c_hor * Real.log 2))
  have hc_min_pos : 0 < c_min := lt_min (by norm_num) (by positivity)
  -- Show `(M X : ℝ) * p_L X → +∞`!
  have hMp_top : Filter.Tendsto (fun X : ℕ =>
      (M X : ℝ) * Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c)))) Filter.atTop Filter.atTop := by
    -- Lower bound: `(M X) * exp(...) ≥ (c_min / (2 * c)) * (k X)^(η/2) / log(k X) → +∞`!
    have hpow_log : Filter.Tendsto (fun y : ℝ => y ^ (η / 2) / Real.log y) Filter.atTop Filter.atTop := by
      have hlog_div : Filter.Tendsto (fun z : ℝ => Real.log z / z) Filter.atTop (nhds 0) := by
        simpa only [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 : Filter.Tendsto (fun y : ℝ => Real.log y / y ^ (η / 2)) Filter.atTop (nhds 0) := by
        have hcomp := (hlog_div.comp (tendsto_rpow_atTop (show 0 < η / 2 by positivity))).const_mul (2 / η)
        rw [mul_zero] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
        dsimp only [Function.comp_apply]
        rw [Real.log_rpow (by linarith only [hy])]
        field_simp [ne_of_gt hη_pos]
      rw [Filter.tendsto_atTop_atTop]
      intro B
      set B' := max 1 B
      have hB'_pos : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp
        ((Filter.eventually_ge_atTop (2 : ℝ)).and (h1.eventually (gt_mem_nhds (div_pos one_pos hB'_pos))))
      refine ⟨Y₀, fun y hy => ?_⟩
      obtain ⟨hy2, hlt⟩ := hY₀ y hy
      have hlog_pos : 0 < Real.log y := Real.log_pos (by linarith only [hy2])
      have hrpow_pos : 0 < y ^ (η / 2) := Real.rpow_pos_of_pos (by linarith only [hy2]) _
      have h2 := (div_lt_iff₀ hrpow_pos).mp hlt
      have h3 : B' ≤ y ^ (η / 2) / Real.log y := by
        rw [le_div_iff₀ hlog_pos]
        have := mul_le_mul_of_nonneg_left (le_of_lt h2) (le_of_lt hB'_pos)
        rw [show B' * (1 / B' * y ^ (η / 2)) = y ^ (η / 2) by field_simp [ne_of_gt hB'_pos]] at this
        linarith only [this]
      exact le_trans (le_max_right 1 B) h3
    have hcomp := (hpow_log.comp (tendsto_natCast_atTop_atTop.comp hk_top)).const_mul_atTop
      (show 0 < c_min / (2 * c) by positivity)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hcomp
    have hL_div_k : Filter.Tendsto (fun X : ℕ => (L X : ℝ) / (k X : ℝ)) Filter.atTop (nhds 0) := by
      have hlog_div : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
        simpa only [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h1 := (hlog_div.comp (tendsto_natCast_atTop_atTop.comp hk_top)).const_mul c
      rw [mul_zero] at h1
      refine squeeze_zero' (Filter.Eventually.of_forall fun X => by positivity) ?_ h1
      filter_upwards [hk_top.eventually_ge_atTop 2] with X hk2
      have hk_pos : (0 : ℝ) < (k X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hL_le : (L X : ℝ) ≤ c * Real.log (k X : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt hc0) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k X by omega))))
      calc (L X : ℝ) / (k X : ℝ) ≤ (c * Real.log (k X : ℝ)) / (k X : ℝ) := div_le_div_of_nonneg_right hL_le (le_of_lt hk_pos)
        _ = c * (Real.log (k X : ℝ) / (k X : ℝ)) := by ring
    filter_upwards [Filter.eventually_ge_atTop (⌈Real.exp (8 * Real.log 2)⌉₊ + 2),
      hk_top.eventually_ge_atTop 2, hk_hor, hL_top.eventually_ge_atTop 1,
      hL_div_k.eventually (gt_mem_nhds (show 0 < c_min / 2 by positivity))] with X hXbig hk2 hkX hL1 hLk_sm
    have hk_pos : (0 : ℝ) < (k X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_pos : (0 : ℝ) < (L X : ℝ) := Nat.cast_pos.mpr hL1
    have hlogk_pos : 0 < Real.log (k X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k X by omega))
    -- Show `d X ≥ c_min * k X`!
    have hd_ge : c_min * (k X : ℝ) ≤ (d X : ℝ) := by
      dsimp only [d]
      by_cases hle : k X ≤ ⌊(1 / 4 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊
      · rw [min_eq_left hle]
        have : c_min ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
        nlinarith only [this, hk_pos]
      · rw [min_eq_right (le_of_not_ge hle)]
        have hX_gt : Real.exp (8 * Real.log 2) < (X : ℝ) := by
          have ha := Nat.le_ceil (Real.exp (8 * Real.log 2))
          have hb : (⌈Real.exp (8 * Real.log 2)⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hXbig
          linarith only [ha, hb]
        have hlogX_ge : 8 * Real.log 2 ≤ Real.log (X : ℝ) := by
          rw [← Real.log_exp (8 * Real.log 2)]; exact Real.log_le_log (Real.exp_pos _) (le_of_lt hX_gt)
        have hfl_ge : (1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2 ≤
            (⌊(1 / 4 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ : ℝ) := by
          have h1 := Nat.sub_one_lt_floor ((1 / 4 : ℝ) * Real.log (X : ℝ) / Real.log 2)
          have h2 : (1 : ℝ) ≤ (1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by
            rw [le_div_iff₀ hlog2_pos]; linarith only [hlogX_ge]
          have hdouble : (1 / 4 : ℝ) * Real.log (X : ℝ) / Real.log 2 =
              2 * ((1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2) := by ring
          linarith only [h1, h2, hdouble]
        have hk_le : (k X : ℝ) ≤ c_hor * Real.log (X : ℝ) :=
          le_trans (Nat.cast_le.mpr hkX) (Nat.floor_le (by
            have : 0 ≤ Real.log (X : ℝ) := by linarith only [hlogX_ge, hlog2_pos]
            positivity))
        have hcmin_le : c_min ≤ 1 / (8 * c_hor * Real.log 2) := min_le_right _ _
        have h3 : c_min * (k X : ℝ) ≤ (1 / (8 * c_hor * Real.log 2)) * (c_hor * Real.log (X : ℝ)) :=
          mul_le_mul hcmin_le hk_le (le_of_lt hk_pos) (by positivity)
        have h4 : (1 / (8 * c_hor * Real.log 2)) * (c_hor * Real.log (X : ℝ)) =
            (1 / 8 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by
          field_simp [ne_of_gt hc_hor0, ne_of_gt hlog2_pos]
        linarith only [h3, h4, hfl_ge]
    -- Show `M X ≥ (c_min / (2 * c)) * (k X / log (k X))`!
    have hM_ge : (c_min / (2 * c)) * ((k X : ℝ) / Real.log (k X : ℝ)) ≤ (M X : ℝ) := by
      have hdiv_ge : (d X : ℝ) / (L X : ℝ) - 1 ≤ (M X : ℝ) := by
        have hnat : d X < L X * (M X + 1) := by
          dsimp only [M]; have := Nat.lt_div_mul_add (a := d X) (b := L X) hL1
          linarith only [this, Nat.mul_comm (d X / L X) (L X)]
        have hR : (d X : ℝ) < (L X : ℝ) * ((M X : ℝ) + 1) := by exact_mod_cast hnat
        have := (div_lt_iff₀ hL_pos).mpr (by rw [mul_comm]; exact hR)
        linarith only [this]
      have hL_lt : (L X : ℝ) < (c_min / 2) * (k X : ℝ) := (div_lt_iff₀ hk_pos).mp hLk_sm
      have hL_le : (L X : ℝ) ≤ c * Real.log (k X : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt hc0) (le_of_lt hlogk_pos))
      have h1 : (c_min / 2) * (k X : ℝ) / (L X : ℝ) ≤ (d X : ℝ) / (L X : ℝ) - 1 := by
        have ha : (L X : ℝ) / (L X : ℝ) = 1 := div_self (ne_of_gt hL_pos)
        rw [← ha, ← sub_div]
        exact div_le_div_of_nonneg_right (by linarith only [hd_ge, hL_lt]) (le_of_lt hL_pos)
      have h2 : (c_min / (2 * c)) * ((k X : ℝ) / Real.log (k X : ℝ)) ≤ (c_min / 2) * (k X : ℝ) / (L X : ℝ) := by
        have hrw : (c_min / (2 * c)) * ((k X : ℝ) / Real.log (k X : ℝ)) =
            ((c_min / 2) * (k X : ℝ)) / (c * Real.log (k X : ℝ)) := by
          field_simp [ne_of_gt hc0, ne_of_gt hlogk_pos]
        rw [hrw]
        exact div_le_div_of_nonneg_left (by positivity) hL_pos hL_le
      linarith only [hdiv_ge, h1, h2]
    -- Show `exp(-L * (binRate α_lo + η / (2c))) ≥ (k X)^(-(1 - η / 2))`!
    have hexp_ge : (k X : ℝ) ^ (-(1 - η / 2)) ≤ Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c))) := by
      rw [Real.rpow_def_of_pos hk_pos]
      apply Real.exp_le_exp.mpr
      have hL_le : (L X : ℝ) ≤ c * Real.log (k X : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt hc0) (le_of_lt hlogk_pos))
      have hbr_nn : 0 ≤ binRate α_lo := by
        rw [← binRate_half]
        exact binRate_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hα_lo_gt, le_of_lt hα_lo_lt1⟩ (le_of_lt hα_lo_gt)
      have hcoeff_pos : 0 ≤ binRate α_lo + η / (2 * c) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hL_le hcoeff_pos
      have h2 : c * (binRate α_lo + η / (2 * c)) = 1 - η / 2 := by
        dsimp only [η]; field_simp [ne_of_gt hc0]; ring
      have h3 : (c * Real.log (k X : ℝ)) * (binRate α_lo + η / (2 * c)) =
          Real.log (k X : ℝ) * (1 - η / 2) := by
        calc (c * Real.log (k X : ℝ)) * (binRate α_lo + η / (2 * c))
            = Real.log (k X : ℝ) * (c * (binRate α_lo + η / (2 * c))) := by ring
          _ = Real.log (k X : ℝ) * (1 - η / 2) := by rw [h2]
      linarith only [h1, h3]
    calc c_min / (2 * c) * ((k X : ℝ) ^ (η / 2) / Real.log (k X : ℝ))
        = (c_min / (2 * c)) * ((k X : ℝ) / Real.log (k X : ℝ)) * (k X : ℝ) ^ (-(1 - η / 2)) := by
          have hrpow : (k X : ℝ) * (k X : ℝ) ^ (-(1 - η / 2)) = (k X : ℝ) ^ (η / 2) := by
            calc (k X : ℝ) * (k X : ℝ) ^ (-(1 - η / 2))
                = (k X : ℝ) ^ (1 : ℝ) * (k X : ℝ) ^ (-(1 - η / 2)) := by rw [Real.rpow_one]
              _ = (k X : ℝ) ^ ((1 : ℝ) + -(1 - η / 2)) := (Real.rpow_add hk_pos _ _).symm
              _ = (k X : ℝ) ^ (η / 2) := by congr 1; ring
          calc c_min / (2 * c) * ((k X : ℝ) ^ (η / 2) / Real.log (k X : ℝ))
              = c_min / (2 * c) * (((k X : ℝ) * (k X : ℝ) ^ (-(1 - η / 2))) / Real.log (k X : ℝ)) := by rw [hrpow]
            _ = (c_min / (2 * c)) * ((k X : ℝ) / Real.log (k X : ℝ)) * (k X : ℝ) ^ (-(1 - η / 2)) := by ring
      _ ≤ (M X : ℝ) * Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c))) :=
          mul_le_mul hM_ge hexp_ge (by positivity) (Nat.cast_nonneg _)
  -- Bad event `compWindowMaxOdd / L < α - ε` has probability `→ 0`!
  have hbad_zero : Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n => ¬ (α - ε ≤ (compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ))))
      Filter.atTop (nhds 0) := by
    have hexp_zero : Filter.Tendsto (fun X : ℕ =>
        Real.exp (-((M X : ℝ) * Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c)))))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hMp_top
    have hX_rem : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp tendsto_natCast_atTop_atTop
    have hsum_zero : Filter.Tendsto (fun X : ℕ =>
        Real.exp (-((M X : ℝ) * Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c))))) +
          (X : ℝ) ^ (-(3 / 4 : ℝ))) Filter.atTop (nhds 0) := by
      simpa only [add_zero] using hexp_zero.add hX_rem
    refine squeeze_zero' (Filter.Eventually.of_forall fun X => probIcc_nonneg_ev _ _) ?_ hsum_zero
    filter_upwards [Filter.eventually_ge_atTop 2, hL_top.eventually_ge_atTop 1,
      hL_top.eventually hr_le, hL_top.eventually hchoose_lb] with X hX2 hL1 hrX hchX
    have hX1 : 1 ≤ X := by omega
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hLpos : (0 : ℝ) < (L X : ℝ) := Nat.cast_pos.mpr hL1
    have hML : M X * L X ≤ d X := Nat.div_mul_le_self (d X) (L X)
    let Q_lo : (Fin (d X) → Bool) → Prop := fun v =>
      ∀ b : Fin (M X),
        ((Finset.univ : Finset (Fin (L X))).filter
          (fun i => v ⟨b.1 * L X + i.1, by nlinarith [b.2, i.2, hML]⟩ = true)).card < r_of (L X)
    have hmono_lo : probIcc X (fun n => ¬ (α - ε ≤ (compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ))) ≤
        probIcc X (fun n => Q_lo (compParityVec (d X) n)) := by
      refine probIcc_mono_ev X fun n _ hbad b => ?_
      have hlt : (compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ) < α - ε := lt_of_not_ge hbad
      have hlt_r : compWindowMaxOdd (k X) (L X) n < r_of (L X) := by
        have h1 : (compWindowMaxOdd (k X) (L X) n : ℝ) < (α - ε) * (L X : ℝ) := (div_lt_iff₀ hLpos).mp hlt
        have h2 : (α - ε) * (L X : ℝ) ≤ (r_of (L X) : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right hα_lo_ge (le_of_lt hLpos)) (Nat.le_ceil _)
        exact_mod_cast lt_of_lt_of_le h1 h2
      have hjb_le_d : b.1 * L X + L X ≤ d X := by
        have h1 : (b.1 + 1) * L X ≤ M X * L X := Nat.mul_le_mul_right (L X) (by omega)
        linarith only [h1, hML]
      have hjb_le_k : b.1 * L X + L X ≤ k X := le_trans hjb_le_d (Nat.min_le_left _ _)
      have hLk : L X ≤ k X := by omega
      have hodd_le : compOddCount (L X) (compIter (b.1 * L X) n) ≤ compWindowMaxOdd (k X) (L X) n :=
        (compWindowMaxOdd_le_iff hLk).mp le_rfl (b.1 * L X) hjb_le_k
      rw [← compOddCount_iter_eq_card_true_ev hjb_le_d n]
      omega
    have hlift := probIcc_parityVec_le_ev hX1 Q_lo
    -- Evaluate `card {v | Q_lo v} / 2^(d X)` via `comp_disjoint_blocks_all_lt_card_ev`!
    have hcard_lt : (((Finset.univ : Finset (Fin (d X) → Bool)).filter Q_lo).card : ℝ) / (2 : ℝ) ^ (d X) ≤
        Real.exp (-((M X : ℝ) * Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c))))) := by
      have hcard_eq := comp_disjoint_blocks_all_lt_card_ev (d := d X) (M := M X) (L := L X) (r := r_of (L X)) hL1 hML
      set B_L := (Finset.univ : Finset (Fin (L X) → Bool)).filter
        (fun u => ((Finset.univ : Finset (Fin (L X))).filter (fun i => u i = true)).card < r_of (L X))
      set E_L := (Finset.univ : Finset (Fin (L X) → Bool)).filter
        (fun u => ((Finset.univ : Finset (Fin (L X))).filter (fun i => u i = true)).card = r_of (L X))
      have hdisj : Disjoint B_L E_L := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have h1 := (Finset.mem_filter.mp hu1).2
        have h2 := (Finset.mem_filter.mp hu2).2
        omega
      have hsum_le_2L : B_L.card + E_L.card ≤ 2 ^ (L X) := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc (B_L ∪ E_L).card ≤ (Finset.univ : Finset (Fin (L X) → Bool)).card := Finset.card_le_univ _
          _ = 2 ^ (L X) := by simp
      have hEL_card : E_L.card = Nat.choose (L X) (r_of (L X)) := card_boolVec_weight_eq_ev (L X) (r_of (L X))
      have hBL_div : (B_L.card : ℝ) / (2 : ℝ) ^ (L X) ≤
          1 - (Nat.choose (L X) (r_of (L X)) : ℝ) / (2 : ℝ) ^ (L X) := by
        have hR : (B_L.card : ℝ) + (Nat.choose (L X) (r_of (L X)) : ℝ) ≤ (2 : ℝ) ^ (L X) := by
          rw [← hEL_card]; exact_mod_cast hsum_le_2L
        rw [le_sub_iff_add_le, ← add_div, div_le_one (by positivity)]
        exact hR
      have hfrac_eq : (((Finset.univ : Finset (Fin (d X) → Bool)).filter Q_lo).card : ℝ) / (2 : ℝ) ^ (d X) =
          ((B_L.card : ℝ) / (2 : ℝ) ^ (L X)) ^ (M X) := by
        rw [hcard_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have hpow_split : (2 : ℝ) ^ (d X) = (2 : ℝ) ^ (d X - M X * L X) * ((2 : ℝ) ^ (L X)) ^ (M X) := by
          rw [← pow_mul, mul_comm (L X) (M X), ← pow_add, Nat.sub_add_cancel hML]
        rw [hpow_split, div_pow]
        have h2a : (2 : ℝ) ^ (d X - M X * L X) ≠ 0 := by positivity
        have h2b : ((2 : ℝ) ^ (L X)) ^ (M X) ≠ 0 := by positivity
        field_simp [h2a, h2b]
      rw [hfrac_eq]
      have h1_sub_exp : (B_L.card : ℝ) / (2 : ℝ) ^ (L X) ≤
          Real.exp (-Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c)))) := by
        have h1 : (B_L.card : ℝ) / (2 : ℝ) ^ (L X) ≤ 1 - Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c))) := by
          linarith only [hBL_div, hchX]
        have h2 := Real.add_one_le_exp (-Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c))))
        linarith only [h1, h2]
      calc ((B_L.card : ℝ) / (2 : ℝ) ^ (L X)) ^ (M X)
          ≤ (Real.exp (-Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c))))) ^ (M X) :=
            pow_le_pow_left₀ (by positivity) h1_sub_exp (M X)
        _ = Real.exp (-((M X : ℝ) * Real.exp (-(L X : ℝ) * (binRate α_lo + η / (2 * c))))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    have h2d_le : (2 : ℝ) ^ (d X) / (X : ℝ) ≤ (X : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have h2d : (2 : ℝ) ^ (d X) ≤ (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hXpos,
            show (2 : ℝ) ^ (d X) = Real.exp ((d X : ℝ) * Real.log 2) by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
        apply Real.exp_le_exp.mpr
        have h1 : (d X : ℝ) ≤ (⌊(1 / 4 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ : ℝ) := by
          exact_mod_cast Nat.min_le_right _ _
        have h2 : (⌊(1 / 4 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ : ℝ) ≤
            (1 / 4 : ℝ) * Real.log (X : ℝ) / Real.log 2 :=
          Nat.floor_le (by
            have : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX1)
            positivity)
        have h3 := mul_le_mul_of_nonneg_right (le_trans h1 h2) (le_of_lt hlog2_pos)
        rw [div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h3; linarith only [h3]
      calc (2 : ℝ) ^ (d X) / (X : ℝ)
          ≤ (X : ℝ) ^ (1 / 4 : ℝ) / (X : ℝ) := div_le_div_of_nonneg_right h2d (le_of_lt hXpos)
        _ = (X : ℝ) ^ (-(3 / 4 : ℝ)) := by
            rw [div_eq_mul_inv, show (X : ℝ)⁻¹ = (X : ℝ) ^ (-(1 : ℝ)) from (Real.rpow_neg_one _).symm,
                ← Real.rpow_add hXpos]; congr 1; norm_num
    linarith only [hmono_lo, hlift, hcard_lt, h2d_le]
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hbad_zero
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
  have hcomp := probIcc_compl_ev hX1 (fun n => α - ε ≤ (compWindowMaxOdd (k X) (L X) n : ℝ) / (L X : ℝ))
  linarith only [hcomp]

/-- **Unconditional Erdős–Rényi (1970) New Law of Large Numbers on `[1, X]` (`4.82×` Past Terras)**:
for EVERY horizon `0 < c_hor < 2 / log(4/3)`, EVERY logarithmic window scale `c > 0`,
EVERY `k X → ∞` with `k X ≤ ⌊c_hor * log X⌋₊`, and EVERY `ε > 0`,
the maximum odd-step density over all length-`⌊c log (k X)⌋₊` sliding windows in `[0, k X)`
concentrates in probability around `erdosRenyiAlpha c`. -/
theorem compressed_erdos_renyi_lln_Icc
    {c_hor c : ℝ} (hc_hor0 : 0 < c_hor) (hc_hor_hi : c_hor < 2 / Real.log (4 / 3 : ℝ))
    (hc0 : 0 < c) {k : ℕ → ℕ} (hk_top : Filter.Tendsto k Filter.atTop Filter.atTop)
    (hk_hor : ∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c_hor * Real.log (X : ℝ)⌋₊)
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun X : ℕ => probIcc X (fun n =>
        let L := ⌊c * Real.log (k X : ℝ)⌋₊
        |(compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε))
      Filter.atTop (nhds 1) := by
  have hup := compressed_erdos_renyi_upper_Icc_ev hc_hor0 hc_hor_hi hc0 hk_top hk_hor hε
  have hlo := compressed_erdos_renyi_lower_Icc_ev hc_hor0 hc_hor_hi hc0 hk_top hk_hor hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 1).and
      ((hup.eventually (lt_mem_nhds (show 1 - δ / 2 < 1 by linarith only [hδ]))).and
       (hlo.eventually (lt_mem_nhds (show 1 - δ / 2 < 1 by linarith only [hδ])))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX1, hupX, hloX⟩ := hX₀ X hX
  set L := ⌊c * Real.log (k X : ℝ)⌋₊
  have hinter := probIcc_inter_ge_ev hX1
    (fun n => (compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ) ≤ erdosRenyiAlpha c + ε)
    (fun n => erdosRenyiAlpha c - ε ≤ (compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ))
  have hmono := probIcc_mono_ev X
    (P := fun n => (compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ) ≤ erdosRenyiAlpha c + ε ∧
      erdosRenyiAlpha c - ε ≤ (compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ))
    (Q := fun n => |(compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε)
    fun _ _ ⟨h1, h2⟩ => abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩
  have hle1 := probIcc_le_one_ev hX1 (fun n => |(compWindowMaxOdd (k X) L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hupX, hloX, hinter, hmono, hle1, hδ]

/-- **Unconditional Natural-Density-`1` Erdős–Rényi (1970) New LLN (`4.82×` Past Terras)**:
for EVERY `0 < c_hor < 2 / log(4/3)`, EVERY `c > 0`, and EVERY `ε > 0`,
a natural-density-`1` set of positive integers `n` satisfies
`|(compWindowMaxOdd k L n : ℝ) / L - erdosRenyiAlpha c| ≤ ε`
with `k = ⌊c_hor * log n⌋₊` and `L = ⌊c * log k⌋₊`. -/
theorem compressed_erdos_renyi_lln_natDensityOne
    {c_hor c : ℝ} (hc_hor0 : 0 < c_hor) (hc_hor_hi : c_hor < 2 / Real.log (4 / 3 : ℝ))
    (hc0 : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    HasNatDensityOne (fun n =>
      let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
      let L := ⌊c * Real.log (k : ℝ)⌋₊
      |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε) := by
  refine hasNatDensityOne_of_probIcc_tendsto_one_ev ?_
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set α := erdosRenyiAlpha c
  obtain ⟨hα_gt, hα_le1⟩ := erdosRenyiAlpha_bounds hc0
  set c_hor' : ℝ := (c_hor + 2 / Real.log (4 / 3 : ℝ)) / 2
  have hc_hor'_gt : c_hor < c_hor' := by dsimp only [c_hor']; linarith only [hc_hor_hi]
  have hc_hor'_pos : 0 < c_hor' := lt_trans hc_hor0 hc_hor'_gt
  have hc_hor'_lt : c_hor' < 2 / Real.log (4 / 3 : ℝ) := by dsimp only [c_hor']; linarith only [hc_hor_hi]
  set M : ℕ := max 2 (⌈4 / δ⌉₊ + 1)
  have hM1 : 1 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  have hM_inv : 1 / (M : ℝ) < δ / 4 := by
    have h1 : 4 / δ < (M : ℝ) := by
      have ha := Nat.le_ceil (4 / δ)
      have hb : (⌈4 / δ⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast le_max_right 2 (⌈4 / δ⌉₊ + 1)
      linarith only [ha, hb]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    rw [div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 4)]
    have := (div_lt_iff₀ hδ).mp h1
    linarith only [this]
  set k_lo : ℕ → ℕ := fun X => ⌊c_hor * Real.log ((X / M : ℕ) : ℝ)⌋₊
  set k_hi : ℕ → ℕ := fun X => ⌊c_hor * Real.log (X : ℝ)⌋₊
  set k₁ : ℕ → ℕ := fun X => k_lo X - 2
  set k₂ : ℕ → ℕ := fun X => k_hi X + 1
  set L₁ : ℕ → ℕ := fun X => ⌊c * Real.log (k₁ X : ℝ)⌋₊
  set L₂ : ℕ → ℕ := fun X => ⌊c * Real.log (k₂ X : ℝ)⌋₊
  have hk_lo_top : Filter.Tendsto k_lo Filter.atTop Filter.atTop := by
    have hdiv_top : Filter.Tendsto (fun X : ℕ => X / M) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]; intro b
      exact ⟨b * M, fun X hX => (Nat.le_div_iff_mul_le hM1).mpr hX⟩
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 := Filter.Tendsto.const_mul_atTop hc_hor0
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hdiv_top))
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  have hk₁_top : Filter.Tendsto k₁ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hk_lo_top.eventually_ge_atTop (b + 2))
    exact ⟨X₀, fun X hX => by dsimp only [k₁]; have := hX₀ X hX; omega⟩
  have hk₂_top : Filter.Tendsto k₂ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (hk_lo_top.eventually_ge_atTop b)
    refine ⟨X₀, fun X hX => ?_⟩
    have hle : k_lo X ≤ k_hi X := by
      by_cases hXM : X / M = 0
      · dsimp only [k_lo]; rw [hXM]; simp
      · exact Nat.floor_mono (mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hXM)) (by exact_mod_cast Nat.div_le_self X M))
          (le_of_lt hc_hor0))
    have := hX₀ X hX; dsimp only [k₂]; omega
  have hk₁_hor : ∀ᶠ X : ℕ in Filter.atTop, k₁ X ≤ ⌊c_hor' * Real.log (X : ℝ)⌋₊ := by
    filter_upwards [Filter.eventually_ge_atTop (2 * M)] with X hX
    have hXM1 : 1 ≤ X / M := (Nat.le_div_iff_mul_le hM1).mpr (by linarith only [hX])
    have h1 : k₁ X ≤ k_lo X := Nat.sub_le _ _
    have h2 : k_lo X ≤ ⌊c_hor' * Real.log (X : ℝ)⌋₊ := Nat.floor_mono (by
      have hlog_le : Real.log ((X / M : ℕ) : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hXM1) (by exact_mod_cast Nat.div_le_self X M)
      have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
      nlinarith only [hlog_le, hc_hor'_gt, hc_hor0, hlog_nn])
    omega
  have hk₂_hor : ∀ᶠ X : ℕ in Filter.atTop, k₂ X ≤ ⌊c_hor' * Real.log (X : ℝ)⌋₊ := by
    have hlogX_top := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 2,
      hlogX_top.eventually_ge_atTop (2 / (c_hor' - c_hor))] with X hX2 hlogX
    have hgap : 0 < c_hor' - c_hor := by linarith only [hc_hor'_gt]
    have h2 : 2 ≤ (c_hor' - c_hor) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hgap).mp hlogX; dsimp only [Function.comp_apply] at this; linarith only [this]
    have hkh : (k_hi X : ℝ) ≤ c_hor * Real.log (X : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt hc_hor0) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))))
    exact Nat.le_floor (by dsimp only [k₂]; push_cast; linarith only [hkh, h2])
  have hL₁_top : Filter.Tendsto L₁ Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b
    have h1 := Filter.Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hk₁_top))
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩
  -- Key sandwich property: eventually `L₂ X ≤ L₁ X + 1` (since `k₂ X - k₁ X = O(1)` and `k₁ X → ∞`)!
  have hL_gap : ∀ᶠ X : ℕ in Filter.atTop, L₂ X ≤ L₁ X + 1 := by
    set C_M : ℝ := c_hor * Real.log (2 * (M : ℝ)) + 5
    have hC_M_pos : 0 < C_M := by
      have : 0 < Real.log (2 * (M : ℝ)) := Real.log_pos (by exact_mod_cast (show 1 < 2 * M by omega))
      dsimp only [C_M]; positivity
    filter_upwards [Filter.eventually_ge_atTop (2 * M),
      hk₁_top.eventually_ge_atTop (⌈c * C_M * 2⌉₊ + 4)] with X hX2M hk₁big
    have hXM1 : 1 ≤ X / M := (Nat.le_div_iff_mul_le hM1).mpr (by linarith only [hX2M])
    have hXM_ge : (X : ℝ) / (2 * (M : ℝ)) ≤ ((X / M : ℕ) : ℝ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      have hdiv_ge : (X : ℝ) / (M : ℝ) - 1 ≤ ((X / M : ℕ) : ℝ) := by
        have hnat : X < M * (X / M + 1) := by
          have := Nat.lt_div_mul_add (a := X) (b := M) hM1; linarith only [this, Nat.mul_comm (X / M) M]
        have hR : (X : ℝ) < (M : ℝ) * (((X / M : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
        have := (div_lt_iff₀ hM_pos).mpr (by rw [mul_comm]; exact hR)
        linarith only [this]
      have h2 : (2 : ℝ) ≤ (X : ℝ) / (M : ℝ) := (le_div_iff₀ hM_pos).mpr (by exact_mod_cast hX2M)
      have hrw : (X : ℝ) / (2 * (M : ℝ)) = ((X : ℝ) / (M : ℝ)) / 2 := by ring
      linarith only [hdiv_ge, h2, hrw]
    have hdiff_k : (k₂ X : ℝ) ≤ (k₁ X : ℝ) + C_M := by
      have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_le : Real.log (X : ℝ) ≤ Real.log ((X / M : ℕ) : ℝ) + Real.log (2 * (M : ℝ)) := by
        have h1 := Real.log_le_log (by positivity : 0 < (X : ℝ) / (2 * (M : ℝ))) hXM_ge
        rw [Real.log_div (ne_of_gt hXpos) (by positivity)] at h1; linarith only [h1]
      have hkh : (k_hi X : ℝ) ≤ c_hor * Real.log (X : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt hc_hor0) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))))
      have hkl : c_hor * Real.log ((X / M : ℕ) : ℝ) - 1 ≤ (k_lo X : ℝ) := by
        have := Nat.sub_one_lt_floor (c_hor * Real.log ((X / M : ℕ) : ℝ))
        dsimp only [k_lo]; linarith only [this]
      have hk1_eq : (k₁ X : ℝ) = (k_lo X : ℝ) - 2 := by
        dsimp only [k₁] at hk₁big ⊢; rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hc_hor0)
      dsimp only [k₂, C_M]; push_cast; linarith only [hkh, hkl, hk1_eq, hmul]
    have hk₁_pos : (0 : ℝ) < (k₁ X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_diff : c * Real.log (k₂ X : ℝ) - c * Real.log (k₁ X : ℝ) < 1 := by
      have h1 : Real.log (k₂ X : ℝ) - Real.log (k₁ X : ℝ) = Real.log ((k₂ X : ℝ) / (k₁ X : ℝ)) :=
        (Real.log_div (by positivity) (ne_of_gt hk₁_pos)).symm
      have h2 : Real.log ((k₂ X : ℝ) / (k₁ X : ℝ)) ≤ (k₂ X : ℝ) / (k₁ X : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h3 : (k₂ X : ℝ) / (k₁ X : ℝ) - 1 ≤ C_M / (k₁ X : ℝ) := by
        rw [div_sub_one (ne_of_gt hk₁_pos)]
        exact div_le_div_of_nonneg_right (by linarith only [hdiff_k]) (le_of_lt hk₁_pos)
      have h4 : c * (C_M / (k₁ X : ℝ)) < 1 := by
        have ha : c * C_M * 2 < (k₁ X : ℝ) := by
          have := Nat.le_ceil (c * C_M * 2)
          have hb : (⌈c * C_M * 2⌉₊ : ℝ) + 4 ≤ (k₁ X : ℝ) := by exact_mod_cast hk₁big
          linarith only [this, hb]
        rw [mul_div_assoc', div_lt_one hk₁_pos]
        nlinarith only [ha, hc0, hC_M_pos]
      have h5 := mul_le_mul_of_nonneg_left (le_trans h2 h3) (le_of_lt hc0)
      rw [← h1] at h5; linarith only [h5, h4]
    have hL₁_gt : c * Real.log (k₁ X : ℝ) - 1 < (L₁ X : ℝ) := Nat.sub_one_lt_floor _
    have hL₂_le : (L₂ X : ℝ) ≤ c * Real.log (k₂ X : ℝ) :=
      Nat.floor_le (mul_nonneg (le_of_lt hc0) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k₂ X by dsimp only [k₂]; omega))))
    have hlt_R : (L₂ X : ℝ) < (L₁ X : ℝ) + 2 := by linarith only [hL₂_le, hL₁_gt, hlog_diff]
    have hlt_N : L₂ X < L₁ X + 2 := by exact_mod_cast hlt_R
    omega
  have hlln1 := compressed_erdos_renyi_lln_Icc hc_hor'_pos hc_hor'_lt hc0 hk₁_top hk₁_hor (show 0 < ε / 2 by positivity)
  have hlln2 := compressed_erdos_renyi_lln_Icc hc_hor'_pos hc_hor'_lt hc0 hk₂_top hk₂_hor (show 0 < ε / 2 by positivity)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop (2 * M)).and
      ((hk₁_top.eventually_ge_atTop 4).and
        ((hL₁_top.eventually_ge_atTop (max 4 (⌈4 / ε⌉₊ + 2))).and
          ((hL_gap).and
            ((hlln1.eventually (lt_mem_nhds (show 1 - δ / 4 < 1 by linarith only [hδ]))).and
             (hlln2.eventually (lt_mem_nhds (show 1 - δ / 4 < 1 by linarith only [hδ]))))))))
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hX2M, hk₁4, hL₁big, hLgapX, h1X, h2X⟩ := hX₀ X hX
  have hX1 : 1 ≤ X := by omega
  have hL₁4 : 4 ≤ L₁ X := le_trans (le_max_left _ _) hL₁big
  have hL₁ε : ⌈4 / ε⌉₊ + 2 ≤ L₁ X := le_trans (le_max_right _ _) hL₁big
  have hL₁_pos : (0 : ℝ) < (L₁ X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL₂_ge : L₁ X ≤ L₂ X := by
    have hk12 : k₁ X ≤ k₂ X := by
      have hXM1 : 1 ≤ X / M := (Nat.le_div_iff_mul_le hM1).mpr (by linarith only [hX2M])
      have hlo_hi : k_lo X ≤ k_hi X := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr hXM1) (by exact_mod_cast Nat.div_le_self X M)) (le_of_lt hc_hor0))
      dsimp only [k₁, k₂]; omega
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hk12)) (le_of_lt hc0))
  have hL₂_pos : (0 : ℝ) < (L₂ X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgt_M := probIcc_gt_div_ge_ev hX1 hM1
  have hinter1 := probIcc_inter_ge_ev hX1
    (fun n => |(compWindowMaxOdd (k₁ X) (L₁ X) n : ℝ) / (L₁ X : ℝ) - α| ≤ ε / 2)
    (fun n => |(compWindowMaxOdd (k₂ X) (L₂ X) n : ℝ) / (L₂ X : ℝ) - α| ≤ ε / 2)
  have hinter2 := probIcc_inter_ge_ev hX1 (fun n => X / M < n)
    (fun n => |(compWindowMaxOdd (k₁ X) (L₁ X) n : ℝ) / (L₁ X : ℝ) - α| ≤ ε / 2 ∧
      |(compWindowMaxOdd (k₂ X) (L₂ X) n : ℝ) / (L₂ X : ℝ) - α| ≤ ε / 2)
  have hmono := probIcc_mono_ev X
    (P := fun n => X / M < n ∧
      (|(compWindowMaxOdd (k₁ X) (L₁ X) n : ℝ) / (L₁ X : ℝ) - α| ≤ ε / 2 ∧
       |(compWindowMaxOdd (k₂ X) (L₂ X) n : ℝ) / (L₂ X : ℝ) - α| ≤ ε / 2))
    (Q := fun n =>
      let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
      let L := ⌊c * Real.log (k : ℝ)⌋₊
      |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - α| ≤ ε)
    fun n hn ⟨hn_gt, h1n, h2n⟩ => by
      dsimp only
      set kn := ⌊c_hor * Real.log (n : ℝ)⌋₊
      set Ln := ⌊c * Real.log (kn : ℝ)⌋₊
      have hn_le_X : n ≤ X := (Finset.mem_Icc.mp hn).2
      have hXM1 : 1 ≤ X / M := (Nat.le_div_iff_mul_le hM1).mpr (by linarith only [hX2M])
      have hklo_le_kn : k_lo X ≤ kn := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr hXM1) (by exact_mod_cast le_of_lt hn_gt)) (le_of_lt hc_hor0))
      have hkn_le_khi : kn ≤ k_hi X := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hn_le_X)) (le_of_lt hc_hor0))
      have hk1_le : k₁ X + 1 ≤ kn := by dsimp only [k₁] at hk₁4 ⊢; omega
      have hk2_ge : kn + 1 ≤ k₂ X := by dsimp only [k₂]; omega
      have hL1_le_Ln : L₁ X ≤ Ln := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show k₁ X ≤ kn by omega))) (le_of_lt hc0))
      have hLn_le_L2 : Ln ≤ L₂ X := Nat.floor_mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast (show kn ≤ k₂ X by omega))) (le_of_lt hc0))
      have hLn_pos : (0 : ℝ) < (Ln : ℝ) := Nat.cast_pos.mpr (by omega)
      -- Sandwich `compWindowMaxOdd (k₁ X) (L₁ X) n ≤ compWindowMaxOdd kn Ln n ≤ compWindowMaxOdd (k₂ X) (L₂ X) n`!
      have hW_lo : compWindowMaxOdd (k₁ X) (L₁ X) n ≤ compWindowMaxOdd kn Ln n := by
        by_cases hEq : Ln = L₁ X
        · rw [hEq]; exact compWindowMaxOdd_mono_k_ev (by omega)
        · have hSucc : Ln = L₁ X + 1 := by omega
          rw [hSucc]
          by_cases hL1k : L₁ X + 1 ≤ kn
          · exact le_trans (compWindowMaxOdd_mono_k_ev (by omega)) (compWindowMaxOdd_succ_L_bounds_ev hL1k).1
          · -- If `kn < L₁ X + 1`, then `k₁ X < L₁ X`, so `compWindowMaxOdd (k₁ X) (L₁ X) n = 0`!
            have h0 : compWindowMaxOdd (k₁ X) (L₁ X) n = 0 := by
              unfold compWindowMaxOdd; rw [show k₁ X + 1 - L₁ X = 0 by omega]; simp
            rw [h0]; exact Nat.zero_le _
      have hW_hi : compWindowMaxOdd kn Ln n ≤ compWindowMaxOdd (k₂ X) (L₂ X) n := by
        by_cases hEq : Ln = L₂ X
        · rw [hEq]; exact compWindowMaxOdd_mono_k_ev (by omega)
        · have hL2s : L₂ X = Ln + 1 := by omega
          rw [hL2s]
          by_cases hLnk : Ln + 1 ≤ k₂ X
          · exact le_trans (compWindowMaxOdd_mono_k_ev (by omega)) (compWindowMaxOdd_succ_L_bounds_ev hLnk).1
          · have h0 : compWindowMaxOdd kn Ln n = 0 := by
              unfold compWindowMaxOdd; rw [show kn + 1 - Ln = 0 by omega]; simp
            rw [h0]; exact Nat.zero_le _
      -- Compare ratios using `|L₁ - Ln| ≤ 1`, `|L₂ - Ln| ≤ 1`, `4 / ε ≤ L₁`!
      have h4_le : 4 / ε ≤ (L₁ X : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈4 / ε⌉₊ ≤ L₁ X by omega))
      have hεL₁ : 4 ≤ ε * (L₁ X : ℝ) := by have := (div_le_iff₀ hε).mp h4_le; linarith only [this]
      have hlo_n : α - ε ≤ (compWindowMaxOdd kn Ln n : ℝ) / (Ln : ℝ) := by
        have h1 : (α - ε / 2) * (L₁ X : ℝ) ≤ (compWindowMaxOdd (k₁ X) (L₁ X) n : ℝ) :=
          (le_div_iff₀ hL₁_pos).mp (by linarith only [(abs_le.mp h1n).1])
        have h2 : (compWindowMaxOdd (k₁ X) (L₁ X) n : ℝ) ≤ (compWindowMaxOdd kn Ln n : ℝ) := by exact_mod_cast hW_lo
        have hLn_le : (Ln : ℝ) ≤ (L₁ X : ℝ) + 1 := by exact_mod_cast (show Ln ≤ L₁ X + 1 by omega)
        rw [le_div_iff₀ hLn_pos]
        nlinarith only [h1, h2, hLn_le, hεL₁, hα_le1, hε, hL₁_pos]
      have hhi_n : (compWindowMaxOdd kn Ln n : ℝ) / (Ln : ℝ) ≤ α + ε := by
        have h1 : (compWindowMaxOdd (k₂ X) (L₂ X) n : ℝ) ≤ (α + ε / 2) * (L₂ X : ℝ) :=
          (div_le_iff₀ hL₂_pos).mp (by linarith only [(abs_le.mp h2n).2])
        have h2 : (compWindowMaxOdd kn Ln n : ℝ) ≤ (compWindowMaxOdd (k₂ X) (L₂ X) n : ℝ) := by exact_mod_cast hW_hi
        have hL2_le : (L₂ X : ℝ) ≤ (Ln : ℝ) + 1 := by exact_mod_cast (show L₂ X ≤ Ln + 1 by omega)
        have hL1_le_LnR : (L₁ X : ℝ) ≤ (Ln : ℝ) := by exact_mod_cast hL1_le_Ln
        rw [div_le_iff₀ hLn_pos]
        by_cases hε2 : ε ≤ 2
        · have hstep : (α + ε / 2) * (L₂ X : ℝ) ≤ (α + ε / 2) * ((Ln : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hL2_le (by linarith only [hα_gt, hε])
          have hεLn : 4 ≤ ε * (Ln : ℝ) := le_trans hεL₁ (mul_le_mul_of_nonneg_left hL1_le_LnR (le_of_lt hε))
          linarith only [h1, h2, hstep, hεLn, hα_le1, hε2]
        · have hle1 : (compWindowMaxOdd kn Ln n : ℝ) ≤ (Ln : ℝ) := by exact_mod_cast compWindowMaxOdd_le_L_ev kn Ln n
          nlinarith only [hle1, hα_gt, hε2, hLn_pos]
      exact abs_le.mpr ⟨by linarith only [hlo_n], by linarith only [hhi_n]⟩
  have hle1 := probIcc_le_one_ev hX1 (fun n =>
    let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
    let L := ⌊c * Real.log (k : ℝ)⌋₊
    |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - α| ≤ ε)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [h1X, h2X, hgt_M, hM_inv, hinter1, hinter2, hmono, hle1, hδ]

/-- Positive orbits stay strictly positive under `compIter`. -/
private lemma compIter_pos_of_pos_ev {n : ℕ} (hn : 1 ≤ n) : ∀ t : ℕ, 1 ≤ compIter t n := by
  intro t; induction t with
  | zero => simpa [compIter_zero] using hn
  | succ t ih =>
    rw [compIter_succ']
    by_cases heven : compIter t n % 2 = 0
    · rw [compStep_even heven]; omega
    · rw [compStep_odd (by omega)]; omega

/-- Deterministic lower bound for any length-`L` compressed Collatz window:
`3^(compOddCount L x) * x ≤ 2^L * compIter L x`. -/
private lemma compIter_lower_by_oddCount_ev (L x : ℕ) :
    3 ^ compOddCount L x * x ≤ 2 ^ L * compIter L x := by
  induction L with
  | zero => simp [compOddCount, compIter_zero]
  | succ L ih =>
    rw [compOddCount_succ_right, compIter_succ']
    by_cases heven : compIter L x % 2 = 0
    · simp only [heven, ↓reduceIte, add_zero]
      have h2 : 2 * compStep (compIter L x) = compIter L x := by rw [compStep_even heven]; omega
      calc 3 ^ compOddCount L x * x
          ≤ 2 ^ L * compIter L x := ih
        _ = 2 ^ L * (2 * compStep (compIter L x)) := by rw [h2]
        _ = 2 ^ (L + 1) * compStep (compIter L x) := by ring
    · have hodd : compIter L x % 2 = 1 := by omega
      simp only [heven, ↓reduceIte]
      have h2 : 2 * compStep (compIter L x) = 3 * compIter L x + 1 := by rw [compStep_odd hodd]; omega
      calc 3 ^ (compOddCount L x + 1) * x
          = 3 * (3 ^ compOddCount L x * x) := by ring
        _ ≤ 3 * (2 ^ L * compIter L x) := Nat.mul_le_mul_left 3 ih
        _ = 2 ^ L * (3 * compIter L x) := by ring
        _ ≤ 2 ^ L * (3 * compIter L x + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ L * (2 * compStep (compIter L x)) := by rw [h2]
        _ = 2 ^ (L + 1) * compStep (compIter L x) := by ring

/-- **Exact Collatz Maximal Upward-Excursion Phase Transition (`collatz_max_climbing_window_threshold`)**:
at the exact critical window scale `cCritCompressed = 1 / binRate(log 2 / log 3) ∈ (2882/100, 2883/100)`
and ANY horizon `0 < c_hor < 2 / log(4/3)` (`4.82×` past Terras):
1. **Subcritical (`0 < c < cCritCompressed`)**: a natural-density-`1` set of positive integers `n`
   DOES contain a length-`L = ⌊c log k⌋₊` sliding window `[j, j + L) ⊆ [0, k)` (`k = ⌊c_hor log n⌋₊`)
   with strict upward drift `(compOddCount L (compIter j n) : ℝ) / L > log 2 / log 3` AND strict net
   orbit growth `compIter j n < compIter (j + L) n`!
2. **Supercritical (`cCritCompressed < c`)**: for a natural-density-`1` set of positive integers `n`,
   EVERY length-`L = ⌊c log k⌋₊` sliding window `[j, j + L) ⊆ [0, k)` has strictly negative drift
   `(compOddCount L (compIter j n) : ℝ) / L < log 2 / log 3` AND strict net orbit contraction
   `compIter (j + L) n < compIter j n`! -/
theorem collatz_max_climbing_window_threshold
    {c_hor : ℝ} (hc_hor0 : 0 < c_hor) (hc_hor_hi : c_hor < 2 / Real.log (4 / 3 : ℝ)) :
    (∀ {c : ℝ}, 0 < c → c < cCritCompressed →
      HasNatDensityOne (fun n =>
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        ∃ j, j + L ≤ k ∧
          Real.log 2 / Real.log 3 < (compOddCount L (compIter j n) : ℝ) / (L : ℝ) ∧
          compIter j n < compIter (j + L) n)) ∧
    (∀ {c : ℝ}, cCritCompressed < c →
      HasNatDensityOne (fun n =>
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        ∀ j, j + L ≤ k →
          (compOddCount L (compIter j n) : ℝ) / (L : ℝ) < Real.log 2 / Real.log 3 ∧
          compIter (j + L) n < compIter j n)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨hp_lo, hp_hi⟩ := log2_div_log3_brackets_ev
  have hp1 : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 := by linarith only [hp_lo]
  have hp2 : Real.log 2 / Real.log 3 < 1 := by linarith only [hp_hi]
  have hcrit_pos : 0 < cCritCompressed := lt_trans (by norm_num) cCritCompressed_brackets.1
  constructor
  · -- Part 1: Subcritical `0 < c < cCritCompressed`!
    intro c hc0 hc_lt
    have hα_gt : Real.log 2 / Real.log 3 < erdosRenyiAlpha c :=
      (erdosRenyiAlpha_gt_iff hc0 hp1 hp2).mpr hc_lt
    set ε : ℝ := (erdosRenyiAlpha c - Real.log 2 / Real.log 3) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith only [hα_gt]
    have hlln := (hasNatDensityOne_iff_tendsto_one _).mp (compressed_erdos_renyi_lln_natDensityOne hc_hor0 hc_hor_hi hc0 hε)
    have hlln_prob : Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε)) Filter.atTop (nhds 1) :=
      hlln.congr fun X => by unfold probIcc; rfl
    -- Choose `N_min` so `n > N_min → 1 ≤ L ≤ k`!
    have hLk_ev : ∀ᶠ n : ℕ in Filter.atTop,
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        1 ≤ L ∧ L ≤ k := by
      have hk_top : Filter.Tendsto (fun n : ℕ => ⌊c_hor * Real.log (n : ℝ)⌋₊) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]; intro b
        have h1 := Filter.Tendsto.const_mul_atTop hc_hor0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
        exact ⟨N₀, fun n hn => Nat.le_floor (hN₀ n hn)⟩
      have hlog_div : Filter.Tendsto (fun y : ℝ => c * (Real.log y / y)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun y : ℝ => Real.log y / y) Filter.atTop (nhds 0) := by
          simpa only [pow_one, one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simpa only [mul_zero] using h1.const_mul c
      filter_upwards [hk_top.eventually_ge_atTop (max 2 (⌈Real.exp (2 / c)⌉₊ + 1)),
        (hlog_div.comp (tendsto_natCast_atTop_atTop.comp hk_top)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hkn hsm
      set k := ⌊c_hor * Real.log (n : ℝ)⌋₊
      have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hkn
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : Real.exp (2 / c) < (k : ℝ) := by
        have ha := Nat.le_ceil (Real.exp (2 / c))
        have hb : (⌈Real.exp (2 / c)⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hkn
        linarith only [ha, hb]
      have h2 : 2 ≤ c * Real.log (k : ℝ) := by
        have hlog : 2 / c ≤ Real.log (k : ℝ) := by
          rw [← Real.log_exp (2 / c)]; exact Real.log_le_log (Real.exp_pos _) (le_of_lt h1)
        have := (div_le_iff₀ hc0).mp hlog; linarith only [this]
      refine ⟨Nat.le_floor (by rw [Nat.cast_one]; linarith only [h2]), ?_⟩
      have hL_le : (⌊c * Real.log (k : ℝ)⌋₊ : ℝ) ≤ c * Real.log (k : ℝ) :=
        Nat.floor_le (by linarith only [h2])
      have h3 : c * Real.log (k : ℝ) < (1 / 2 : ℝ) * (k : ℝ) := by
        dsimp only [Function.comp_apply] at hsm
        have hmul_div : c * (Real.log (k : ℝ) / (k : ℝ)) = (c * Real.log (k : ℝ)) / (k : ℝ) := by ring
        rw [hmul_div] at hsm; exact (div_lt_iff₀ hk_pos).mp hsm
      have hle_R : (⌊c * Real.log (k : ℝ)⌋₊ : ℝ) ≤ (k : ℝ) :=
        le_of_lt (lt_of_le_of_lt hL_le (by linarith only [h3, hk_pos]))
      exact_mod_cast hle_R
    obtain ⟨N_min, hN_min⟩ := Filter.eventually_atTop.mp hLk_ev
    refine hasNatDensityOne_of_probIcc_tendsto_one_ev ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hN_small : Filter.Tendsto (fun X : ℕ => (N_min : ℝ) / (X : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop (max 1 N_min)).and
        ((hlln_prob.eventually (lt_mem_nhds (show 1 - δ / 2 < 1 by linarith only [hδ]))).and
         (hN_small.eventually (gt_mem_nhds (show 0 < δ / 2 by positivity)))))
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨hXbig, hllnX, hNsm⟩ := hX₀ X hX
    have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXbig
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hgtN : 1 - δ / 2 < probIcc X (fun n => N_min < n) := by
      have hcompl : probIcc X (fun n => ¬ (N_min < n)) ≤ (N_min : ℝ) / (X : ℝ) := by
        have hr : probIcc X (fun n => ¬ (N_min < n)) =
            (((Finset.Icc 1 X).filter (fun n => ¬ (N_min < n))).card : ℝ) / (X : ℝ) := by
          unfold probIcc; congr 1
          exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
        rw [hr]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hXpos)
        have hsub : (Finset.Icc 1 X).filter (fun n => ¬ (N_min < n)) ⊆ Finset.Icc 1 N_min := fun n hn => by
          rcases Finset.mem_filter.mp hn with ⟨hI, hle⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, by omega⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard; exact_mod_cast hcard
      rw [probIcc_compl_ev hX1] at hcompl; linarith only [hcompl, hNsm]
    have hinter := probIcc_inter_ge_ev hX1 (fun n => N_min < n) (fun n =>
      let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
      let L := ⌊c * Real.log (k : ℝ)⌋₊
      |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε)
    have hmono := probIcc_mono_ev X
      (P := fun n => N_min < n ∧
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε)
      (Q := fun n =>
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        ∃ j, j + L ≤ k ∧
          Real.log 2 / Real.log 3 < (compOddCount L (compIter j n) : ℝ) / (L : ℝ) ∧
          compIter j n < compIter (j + L) n)
      fun n hn ⟨hn_gt, hlln_n⟩ => by
        dsimp only at hlln_n ⊢
        set kn := ⌊c_hor * Real.log (n : ℝ)⌋₊
        set Ln := ⌊c * Real.log (kn : ℝ)⌋₊
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        obtain ⟨hLn1, hLnk⟩ : 1 ≤ Ln ∧ Ln ≤ kn := hN_min n (le_of_lt hn_gt)
        have hne : (Finset.range (kn + 1 - Ln)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
        obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_sup (Finset.range (kn + 1 - Ln)) hne
          (fun j => compOddCount Ln (compIter j n))
        have hjL : j + Ln ≤ kn := by have := Finset.mem_range.mp hj_mem; omega
        have hodd_eq : compOddCount Ln (compIter j n) = compWindowMaxOdd kn Ln n := hj_eq.symm
        have hratio_gt : Real.log 2 / Real.log 3 < (compOddCount Ln (compIter j n) : ℝ) / (Ln : ℝ) := by
          rw [hodd_eq]; dsimp only [ε] at hlln_n; linarith only [(abs_le.mp hlln_n).1, hα_gt]
        refine ⟨j, hjL, hratio_gt, ?_⟩
        -- Strict upward growth `compIter j n < compIter (j + Ln) n` via `compIter_lower_by_oddCount_ev`!
        have hLn_pos : (0 : ℝ) < (Ln : ℝ) := Nat.cast_pos.mpr hLn1
        have hmul_log : (Ln : ℝ) * Real.log 2 < (compOddCount Ln (compIter j n) : ℝ) * Real.log 3 := by
          have h1 := (div_lt_div_iff₀ hlog3_pos hLn_pos).mp hratio_gt
          linarith only [h1]
        have hpow_R : (2 : ℝ) ^ Ln < (3 : ℝ) ^ compOddCount Ln (compIter j n) := by
          have h2 : (2 : ℝ) ^ Ln = Real.exp ((Ln : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          have h3 : (3 : ℝ) ^ compOddCount Ln (compIter j n) =
              Real.exp ((compOddCount Ln (compIter j n) : ℝ) * Real.log 3) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [h2, h3]; exact Real.exp_lt_exp.mpr hmul_log
        have hpow_N : 2 ^ Ln < 3 ^ compOddCount Ln (compIter j n) := by exact_mod_cast hpow_R
        have hj_pos : 1 ≤ compIter j n := compIter_pos_of_pos_ev hn1 j
        have hlb := compIter_lower_by_oddCount_ev Ln (compIter j n)
        rw [← compIter_add, add_comm] at hlb
        have hlt_mul : 2 ^ Ln * compIter j n < 2 ^ Ln * compIter (j + Ln) n :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpow_N (by omega)) hlb
        exact Nat.lt_of_mul_lt_mul_left hlt_mul
    have hle1 := probIcc_le_one_ev hX1 (fun n =>
      let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
      let L := ⌊c * Real.log (k : ℝ)⌋₊
      ∃ j, j + L ≤ k ∧
        Real.log 2 / Real.log 3 < (compOddCount L (compIter j n) : ℝ) / (L : ℝ) ∧
        compIter j n < compIter (j + L) n)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hllnX, hgtN, hinter, hmono, hle1, hδ]
  · -- Part 2: Supercritical `cCritCompressed < c`!
    intro c hc_gt
    have hc0 : 0 < c := lt_trans hcrit_pos hc_gt
    have hα_lt : erdosRenyiAlpha c < Real.log 2 / Real.log 3 :=
      (erdosRenyiAlpha_lt_iff hc0 hp1 hp2).mpr hc_gt
    set ε : ℝ := (Real.log 2 / Real.log 3 - erdosRenyiAlpha c) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith only [hα_lt]
    set p_hi : ℝ := erdosRenyiAlpha c + ε
    have hp_hi_lt : p_hi < Real.log 2 / Real.log 3 := by dsimp only [p_hi, ε]; linarith only [hα_lt]
    have hp_hi_pos : 0 < p_hi := lt_trans (by linarith only [(erdosRenyiAlpha_bounds hc0).1]) (by dsimp only [p_hi]; linarith only [hε])
    have hp_hi_lt1 : p_hi < 1 := lt_trans hp_hi_lt hp2
    set Δ : ℝ := Real.log 2 - p_hi * Real.log 3
    have hΔ_pos : 0 < Δ := by
      dsimp only [Δ]; have := (lt_div_iff₀ hlog3_pos).mp hp_hi_lt; linarith only [this]
    -- Choose constant `B ≥ 1` so `p_hi * log (3 + 1 / B) < log 2`!
    set B : ℕ := max 1 (⌈2 / Δ⌉₊ + 1)
    have hB1 : 1 ≤ B := le_max_left _ _
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB1
    have hB_log : p_hi * Real.log ((3 * (B : ℝ) + 1) / (B : ℝ)) < Real.log 2 := by
      have hrw : (3 * (B : ℝ) + 1) / (B : ℝ) = 3 * (1 + 1 / (3 * (B : ℝ))) := by field_simp [ne_of_gt hB_pos]
      rw [hrw, Real.log_mul (by norm_num) (by positivity)]
      have hlog_le : Real.log (1 + 1 / (3 * (B : ℝ))) ≤ 1 / (3 * (B : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (B : ℝ)) by positivity)
        linarith only [this]
      have hB_gt : 2 / Δ < (B : ℝ) := by
        have ha := Nat.le_ceil (2 / Δ)
        have hb : (⌈2 / Δ⌉₊ : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast le_max_right 1 (⌈2 / Δ⌉₊ + 1)
        linarith only [ha, hb]
      have hinvB : 1 / (3 * (B : ℝ)) < Δ / 2 := by
        have h1 : 2 < (B : ℝ) * Δ := by have := (div_lt_iff₀ hΔ_pos).mp hB_gt; linarith only [this]
        rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith only [h1, hΔ_pos, hB_pos]
      have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hp_hi_pos)
      have hmul2 : p_hi * (1 / (3 * (B : ℝ))) < Δ / 2 := by nlinarith only [hinvB, hp_hi_pos, hp_hi_lt1, hΔ_pos]
      dsimp only [Δ] at *
      nlinarith only [hmul, hmul2, hΔ_pos]
    have hlln := (hasNatDensityOne_iff_tendsto_one _).mp (compressed_erdos_renyi_lln_natDensityOne hc_hor0 hc_hor_hi hc0 hε)
    have hlln_prob : Filter.Tendsto (fun X : ℕ => probIcc X (fun n =>
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε)) Filter.atTop (nhds 1) :=
      hlln.congr fun X => by unfold probIcc; rfl
    have hmin_prob := comp_min_orbit_ge_const_Icc_ev hc_hor0 hc_hor_hi B
    have hL1_ev : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ ⌊c * Real.log ((⌊c_hor * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ)⌋₊ := by
      have hk_top : Filter.Tendsto (fun n : ℕ => ⌊c_hor * Real.log (n : ℝ)⌋₊) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]; intro b
        have h1 := Filter.Tendsto.const_mul_atTop hc_hor0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (h1.eventually_ge_atTop (b : ℝ))
        exact ⟨N₀, fun n hn => Nat.le_floor (hN₀ n hn)⟩
      filter_upwards [hk_top.eventually_ge_atTop (⌈Real.exp (2 / c)⌉₊ + 1)] with n hkn
      have h1 : Real.exp (2 / c) < ((⌊c_hor * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) := by
        have ha := Nat.le_ceil (Real.exp (2 / c))
        have hb : (⌈Real.exp (2 / c)⌉₊ : ℝ) + 1 ≤ ((⌊c_hor * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hkn
        linarith only [ha, hb]
      have h2 : 2 / c ≤ Real.log ((⌊c_hor * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) := by
        rw [← Real.log_exp (2 / c)]; exact Real.log_le_log (Real.exp_pos _) (le_of_lt h1)
      have h3 : 2 ≤ c * Real.log ((⌊c_hor * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) := by
        have := (div_le_iff₀ hc0).mp h2; linarith only [this]
      exact Nat.le_floor (by rw [Nat.cast_one]; linarith only [h3])
    obtain ⟨N_min, hN_min⟩ := Filter.eventually_atTop.mp hL1_ev
    refine hasNatDensityOne_of_probIcc_tendsto_one_ev ?_
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hN_small : Filter.Tendsto (fun X : ℕ => (N_min : ℝ) / (X : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
      ((Filter.eventually_ge_atTop (max 1 N_min)).and
        ((hlln_prob.eventually (lt_mem_nhds (show 1 - δ / 3 < 1 by linarith only [hδ]))).and
         ((hmin_prob.eventually (lt_mem_nhds (show 1 - δ / 3 < 1 by linarith only [hδ]))).and
          (hN_small.eventually (gt_mem_nhds (show 0 < δ / 3 by positivity))))))
    refine ⟨X₀, fun X hX => ?_⟩
    obtain ⟨hXbig, hllnX, hminX, hNsm⟩ := hX₀ X hX
    have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hXbig
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hgtN : 1 - δ / 3 < probIcc X (fun n => N_min < n) := by
      have hcompl : probIcc X (fun n => ¬ (N_min < n)) ≤ (N_min : ℝ) / (X : ℝ) := by
        have hr : probIcc X (fun n => ¬ (N_min < n)) =
            (((Finset.Icc 1 X).filter (fun n => ¬ (N_min < n))).card : ℝ) / (X : ℝ) := by
          unfold probIcc; congr 1
          exact congrArg (fun m : ℕ => (m : ℝ)) (congrArg Finset.card (by ext n; simp only [Finset.mem_filter]))
        rw [hr]
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hXpos)
        have hsub : (Finset.Icc 1 X).filter (fun n => ¬ (N_min < n)) ⊆ Finset.Icc 1 N_min := fun n hn => by
          rcases Finset.mem_filter.mp hn with ⟨hI, hle⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1, by omega⟩
        have hcard := Finset.card_le_card hsub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard; exact_mod_cast hcard
      rw [probIcc_compl_ev hX1] at hcompl; linarith only [hcompl, hNsm]
    have hinter1 := probIcc_inter_ge_ev hX1
      (fun n =>
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε)
      (fun n => ∀ t ≤ ⌊c_hor * Real.log (X : ℝ)⌋₊, B ≤ compIter t n)
    have hinter2 := probIcc_inter_ge_ev hX1 (fun n => N_min < n)
      (fun n =>
        (let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
         let L := ⌊c * Real.log (k : ℝ)⌋₊
         |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε) ∧
        ∀ t ≤ ⌊c_hor * Real.log (X : ℝ)⌋₊, B ≤ compIter t n)
    have hmono := probIcc_mono_ev X
      (P := fun n => N_min < n ∧
        ((let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
          let L := ⌊c * Real.log (k : ℝ)⌋₊
          |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε) ∧
         ∀ t ≤ ⌊c_hor * Real.log (X : ℝ)⌋₊, B ≤ compIter t n))
      (Q := fun n =>
        let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
        let L := ⌊c * Real.log (k : ℝ)⌋₊
        ∀ j, j + L ≤ k →
          (compOddCount L (compIter j n) : ℝ) / (L : ℝ) < Real.log 2 / Real.log 3 ∧
          compIter (j + L) n < compIter j n)
      fun n hn ⟨hn_gt, hlln_n, hmin_n⟩ => by
        dsimp only at hlln_n ⊢
        set kn := ⌊c_hor * Real.log (n : ℝ)⌋₊
        set Ln := ⌊c * Real.log (kn : ℝ)⌋₊
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_le_X : n ≤ X := (Finset.mem_Icc.mp hn).2
        have hLn1 : 1 ≤ Ln := hN_min n (le_of_lt hn_gt)
        have hLn_pos : (0 : ℝ) < (Ln : ℝ) := Nat.cast_pos.mpr hLn1
        have hkn_le_X : kn ≤ ⌊c_hor * Real.log (X : ℝ)⌋₊ := Nat.floor_mono (mul_le_mul_of_nonneg_left
          (Real.log_le_log (Nat.cast_pos.mpr hn1) (by exact_mod_cast hn_le_X)) (le_of_lt hc_hor0))
        intro j hjL
        have hodd_le : compOddCount Ln (compIter j n) ≤ compWindowMaxOdd kn Ln n :=
          (compWindowMaxOdd_le_iff (by omega)).mp le_rfl j hjL
        have hratio_le : (compOddCount Ln (compIter j n) : ℝ) / (Ln : ℝ) ≤ p_hi := by
          have h1 : (compOddCount Ln (compIter j n) : ℝ) / (Ln : ℝ) ≤
              (compWindowMaxOdd kn Ln n : ℝ) / (Ln : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hodd_le) (le_of_lt hLn_pos)
          have h2 : (compWindowMaxOdd kn Ln n : ℝ) / (Ln : ℝ) ≤ p_hi := by
            dsimp only [p_hi]; linarith only [(abs_le.mp hlln_n).2]
          linarith only [h1, h2]
        refine ⟨lt_of_le_of_lt hratio_le hp_hi_lt, ?_⟩
        -- Strict contraction `compIter (j + Ln) n < compIter j n` via `comp_telescoping_bound`!
        set m := compOddCount Ln (compIter j n)
        have hall_B : ∀ i < Ln, B ≤ compIter i (compIter j n) := by
          intro i hi; rw [← compIter_add, add_comm]; exact hmin_n (j + i) (by omega)
        have htel := comp_telescoping_bound Ln (compIter j n) B hall_B
        rw [← compIter_add, add_comm] at htel
        have hm_le_phiL : (m : ℝ) ≤ p_hi * (Ln : ℝ) := (div_le_iff₀ hLn_pos).mp hratio_le
        have hlog_fac_pos : 0 < Real.log ((3 * (B : ℝ) + 1) / (B : ℝ)) := by
          apply Real.log_pos; rw [one_lt_div hB_pos]; linarith only [hB_pos]
        have hmul_lt : (m : ℝ) * Real.log ((3 * (B : ℝ) + 1) / (B : ℝ)) < (Ln : ℝ) * Real.log 2 := by
          have h1 := mul_le_mul_of_nonneg_right hm_le_phiL (le_of_lt hlog_fac_pos)
          have h2 := mul_lt_mul_of_pos_left hB_log hLn_pos
          linarith only [h1, h2]
        have hpow_R : ((3 * (B : ℝ) + 1) / (B : ℝ)) ^ m < (2 : ℝ) ^ Ln := by
          have ha : ((3 * (B : ℝ) + 1) / (B : ℝ)) ^ m =
              Real.exp ((m : ℝ) * Real.log ((3 * (B : ℝ) + 1) / (B : ℝ))) := by
            rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
          have hb : (2 : ℝ) ^ Ln = Real.exp ((Ln : ℝ) * Real.log 2) := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
          rw [ha, hb]; exact Real.exp_lt_exp.mpr hmul_lt
        have hpow_N : (3 * B + 1) ^ m < 2 ^ Ln * B ^ m := by
          have hR : (3 * (B : ℝ) + 1) ^ m < (2 : ℝ) ^ Ln * (B : ℝ) ^ m := by
            rw [div_pow, div_lt_iff₀ (by positivity)] at hpow_R; exact hpow_R
          exact_mod_cast hR
        have hj_pos : 1 ≤ compIter j n := compIter_pos_of_pos_ev hn1 j
        have hlt_mul : 2 ^ Ln * B ^ m * compIter (j + Ln) n < 2 ^ Ln * B ^ m * compIter j n :=
          lt_of_le_of_lt htel (Nat.mul_lt_mul_of_pos_right hpow_N (by omega))
        exact Nat.lt_of_mul_lt_mul_left hlt_mul
    have hle1 := probIcc_le_one_ev hX1 (fun n =>
      let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
      let L := ⌊c * Real.log (k : ℝ)⌋₊
      ∀ j, j + L ≤ k →
        (compOddCount L (compIter j n) : ℝ) / (L : ℝ) < Real.log 2 / Real.log 3 ∧
        compIter (j + L) n < compIter j n)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith only [hllnX, hminX, hgtN, hinter1, hinter2, hmono, hle1, hδ]

end ErdosRenyiNewLLN

/-!
## §4. Master Capstone — Unconditional Extreme-Value Theory & Erdős–Rényi Laws for Collatz Orbits (`4.82×` Past Terras)
-/

section MasterCapstone

/-- **Master Capstone (`collatz_extreme_values_and_erdos_renyi_master`)**:
unconditionally combines ALL THREE pillars of Extreme-Value Theory and Erdős–Rényi Laws for
Syracuse (`S`) and compressed Collatz (`T`) orbits up to `4.82×` past Terras's barrier
(pure finite combinatorics, elementary finite sums, zero infinite series):
1. **Syracuse Extreme `2`-Adic Valuations (`0 < c_syr < 1 / log(4/3)`)**:
   uniform Discrete Gumbel Law (`syracuse_maxVal_gumbel_Icc`), natural-density-`1` LLN
   `syrMaxVal / log_2 k → 1` (`syracuse_maxVal_lln_natDensityOne`), and Le Cam Poisson
   exceedance limit law (`syracuse_exceedance_poisson_Icc`), backed by `discrete_gumbel_approx`
   and `le_cam_poisson_finite_tv`;
2. **Compressed Collatz Longest Climbing & Descending Runs (`0 < c_comp < 2 / log(4/3)`)**:
   uniform Bernoulli-induction Gumbel Laws for `L_k^{odd}` and `L_k^{even}`
   (`compressed_maxOddRun_gumbel_Icc`, `compressed_maxEvenRun_gumbel_Icc`), natural-density-`1` LLNs
   (`compressed_maxOddRun_lln_natDensityOne`, `compressed_maxEvenRun_lln_natDensityOne`),
   and the exact `(3/2)^{(1 ± ε) log_2 k}` climbing-streak multiplier
   (`compressed_climbing_streak_multiplier_natDensityOne`);
3. **Erdős–Rényi (1970) New LLN & Exact Maximal Upward-Excursion Threshold (`0 < c_comp < 2 / log(4/3)`)**:
   natural-density-`1` Erdős–Rényi New LLN for every `c > 0`
   (`compressed_erdos_renyi_lln_natDensityOne`), certified rational brackets
   `2882/100 < cCritCompressed < 2883/100` & `1818/100 < cCritSyracuse < 1819/100`,
   and the sharp upward-excursion phase transition at `cCritCompressed`
   (`collatz_max_climbing_window_threshold`). -/
theorem collatz_extreme_values_and_erdos_renyi_master :
    -- Pillar 1: Syracuse Extreme Valuations & Le Cam Poisson Exceedances (`4.82×` past Terras)
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      (∀ {k : ℕ → ℕ}, Filter.Tendsto k Filter.atTop Filter.atTop →
        (∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) →
        ∀ {ε : ℝ}, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
          |probIcc X (fun n => syrMaxVal (k X) (stripTwos n) ≤ m) -
            Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ m))| < ε) ∧
      (∀ {ε : ℝ}, 0 < ε →
        HasNatDensityOne (fun n =>
          let k := ⌊c * Real.log (n : ℝ)⌋₊
          |(syrMaxVal k (stripTwos n) : ℝ) / (Real.log (k : ℝ) / Real.log 2) - 1| ≤ ε)) ∧
      (∀ {k m : ℕ → ℕ} {lam : ℝ}, 0 < lam →
        Filter.Tendsto k Filter.atTop Filter.atTop →
        (∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) →
        Filter.Tendsto (fun X : ℕ => (k X : ℝ) * (1 / 2 : ℝ) ^ (m X)) Filter.atTop (nhds lam) →
        ∀ t : ℕ, Filter.Tendsto
          (fun X : ℕ => probIcc X (fun n => syrExceedCount (k X) (m X) (stripTwos n) = t))
          Filter.atTop (nhds (poisPMF lam t)))) ∧
    -- Pillar 2: Compressed Collatz Longest Climbing & Descending Runs (`4.82×` past Terras)
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      (∀ {k : ℕ → ℕ}, Filter.Tendsto k Filter.atTop Filter.atTop →
        (∀ᶠ X : ℕ in Filter.atTop, k X ≤ ⌊c * Real.log (X : ℝ)⌋₊) →
        ∀ {ε : ℝ}, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, ∀ m : ℕ, 1 ≤ m →
          |probIcc X (fun n => compMaxOddRun (k X) n < m) -
            Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < ε ∧
          |probIcc X (fun n => compMaxEvenRun (k X) n < m) -
            Real.exp (-((k X : ℝ) * (1 / 2 : ℝ) ^ (m + 1)))| < ε) ∧
      (∀ {ε : ℝ}, 0 < ε →
        HasNatDensityOne (fun n =>
          let k := ⌊c * Real.log (n : ℝ)⌋₊
          |(compMaxOddRun k n : ℝ) / (Real.log (k : ℝ) / Real.log 2) - 1| ≤ ε) ∧
        HasNatDensityOne (fun n =>
          let k := ⌊c * Real.log (n : ℝ)⌋₊
          |(compMaxEvenRun k n : ℝ) / (Real.log (k : ℝ) / Real.log 2) - 1| ≤ ε)) ∧
      (∀ {ε : ℝ}, 0 < ε →
        HasNatDensityOne (fun n =>
          let k := ⌊c * Real.log (n : ℝ)⌋₊
          let L := compMaxOddRun k n
          |(L : ℝ) / (Real.log (k : ℝ) / Real.log 2) - 1| ≤ ε ∧
          ∃ j, j + L ≤ k ∧ (∀ r < L, compIter (j + r) n % 2 = 1) ∧
            (3 / 2 : ℝ) ^ ((1 - ε) * (Real.log (k : ℝ) / Real.log 2)) * (compIter j n : ℝ) ≤
              (compIter (j + L) n : ℝ) ∧
            (compIter (j + L) n : ℝ) ≤
              (3 / 2 : ℝ) ^ ((1 + ε) * (Real.log (k : ℝ) / Real.log 2)) * (compIter j n : ℝ)))) ∧
    -- Pillar 3: Erdős–Rényi (1970) New LLN & Exact Maximal Upward-Excursion Threshold (`4.82×` past Terras)
    (((2882 / 100 : ℝ) < cCritCompressed ∧ cCritCompressed < (2883 / 100 : ℝ)) ∧
     ((1818 / 100 : ℝ) < cCritSyracuse ∧ cCritSyracuse < (1819 / 100 : ℝ)) ∧
     (∀ {c_hor : ℝ}, 0 < c_hor → c_hor < 2 / Real.log (4 / 3 : ℝ) →
      (∀ {c ε : ℝ}, 0 < c → 0 < ε →
        HasNatDensityOne (fun n =>
          let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
          let L := ⌊c * Real.log (k : ℝ)⌋₊
          |(compWindowMaxOdd k L n : ℝ) / (L : ℝ) - erdosRenyiAlpha c| ≤ ε)) ∧
      (∀ {c : ℝ}, 0 < c → c < cCritCompressed →
        HasNatDensityOne (fun n =>
          let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
          let L := ⌊c * Real.log (k : ℝ)⌋₊
          ∃ j, j + L ≤ k ∧
            Real.log 2 / Real.log 3 < (compOddCount L (compIter j n) : ℝ) / (L : ℝ) ∧
            compIter j n < compIter (j + L) n)) ∧
      (∀ {c : ℝ}, cCritCompressed < c →
        HasNatDensityOne (fun n =>
          let k := ⌊c_hor * Real.log (n : ℝ)⌋₊
          let L := ⌊c * Real.log (k : ℝ)⌋₊
          ∀ j, j + L ≤ k →
            (compOddCount L (compIter j n) : ℝ) / (L : ℝ) < Real.log 2 / Real.log 3 ∧
            compIter (j + L) n < compIter j n)))) := by
  refine ⟨fun hc0 hc_hi => ⟨fun {_} hk_top hk_hor {ε} hε => syracuse_maxVal_gumbel_Icc hc0 hc_hi hk_top hk_hor ε hε,
      fun {_} hε => syracuse_maxVal_lln_natDensityOne hc0 hc_hi hε,
      fun {k m lam} hlam hk_top hk_hor hkm t => by
        have hm_pos : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ m X := by
          filter_upwards [hk_top.eventually_ge_atTop (⌈lam + 1⌉₊ + 1),
            hkm.eventually (gt_mem_nhds (show lam < lam + 1 by linarith only [hlam]))] with X hkX hlt
          by_contra hm0
          have hm_eq : m X = 0 := by omega
          rw [hm_eq, pow_zero, mul_one] at hlt
          have hge : lam + 1 ≤ (k X : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈lam + 1⌉₊ ≤ k X by omega))
          linarith only [hlt, hge]
        exact syracuse_exceedance_poisson_Icc hc0 hc_hi (le_of_lt hlam) hk_top hk_hor hm_pos hkm t⟩,
    fun hc0 hc_hi => ⟨fun {_} hk_top hk_hor {ε} hε => by
        filter_upwards [compressed_maxOddRun_gumbel_Icc hc0 hc_hi hk_top hk_hor ε hε,
          compressed_maxEvenRun_gumbel_Icc hc0 hc_hi hk_top hk_hor ε hε] with X h1 h2 m hm
        exact ⟨h1 m hm, h2 m hm⟩,
      fun {_} hε => ⟨compressed_maxOddRun_lln_natDensityOne hc0 hc_hi hε,
        compressed_maxEvenRun_lln_natDensityOne hc0 hc_hi hε⟩,
      fun {_} hε => compressed_climbing_streak_multiplier_natDensityOne hc0 hc_hi hε⟩,
    ⟨cCritCompressed_brackets, cCritSyracuse_brackets, fun hc_hor0 hc_hor_hi =>
      ⟨fun hc0 hε => compressed_erdos_renyi_lln_natDensityOne hc_hor0 hc_hor_hi hc0 hε,
       (collatz_max_climbing_window_threshold hc_hor0 hc_hor_hi).1,
       (collatz_max_climbing_window_threshold hc_hor0 hc_hor_hi).2⟩⟩⟩

end MasterCapstone

end
