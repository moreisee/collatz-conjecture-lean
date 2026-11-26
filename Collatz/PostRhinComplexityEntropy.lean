module

public import Collatz.CycleAmplitudeComplexity
public import Collatz.DeepCycleBound
public import Collatz.Log23CF
public import Collatz.RhinLog23
public import Collatz.TaoCycleBounds

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Post-Rhin 3-Adic Resolution Entropy, Super-Polynomial Amplitude Complexity Elimination & Unbounded-Wave Families

Combining our audited unconditional Rhin measure `Collatz/RhinLog23.lean`
(`10 ^ (-13) * k ^ (-133 / 10) ≤ |S * log 2 - k * log 3|`, `(1 / 8) * n_min ^ (10 / 143) < k`)
with the 3-adic memory injection (`Collatz/CycleAmplitudeComplexity.lean`), `DeepCycleBound`
(`k ≥ 2966`, `n_min ≥ 917,505`), and the certified 50-digit Farey engine (`Collatz/Log23CF.lean`),
this module proves **100% unconditionally** (strictly standard Lean foundations `{propext, Classical.choice, Quot.sound}`,
pure finite elementary real analysis):

1. **Unconstrained-Amplitude Universal Post-Rhin Laws (§1)**:
   - `syracuse_cycle_min_lt_rhin_sharp`: `3 * n_min < 10 ^ 13 * k ^ (143 / 10)`.
   - `syracuse_cycle_ascentCount_poly_lower`: `(1 / 20) * n_min ^ (10 / 143) < syrCycleAscentCount n₀ k`.
   - `syracuse_cycle_reduced_period_poly_lower` & `syracuse_cycle_reduced_period_ge_2966`:
     the reduced period `r = k / gcd(S, k)` itself obeys `(1 / 8) * n_min ^ (10 / 143) < r` and `2966 ≤ r`!
2. **Mandatory Positive `3`-Adic Resolution Entropy & Master Complexity–Amplitude Eliminations (§2)**:
   - `syracuse_cycle_factorCount_exp_lower`: for any polynomial-amplitude cycle `n_max ≤ C₀ * n_min ^ B`
     (`B ≥ 1, C₀ ≥ 1`), at its critical 3-adic resolution scale `r_C` we have mandatory exponential factor growth
     `p_C(r_C) > (1 / 8) * (2 / (3 * C₀)) ^ (10 / (143 * B)) * (3 ^ (10 / (143 * B))) ^ r_C`.
   - `syracuse_cycle_poly_complexity_poly_amp_finite`: effective finiteness for EVERY polynomial complexity class
     `p_C(r) ≤ A * r ^ d` at EVERY polynomial amplitude `n_max ≤ C₀ * n_min ^ B`.
   - `syracuse_cycle_subexp_complexity_poly_amp_finite`: effective finiteness for EVERY sub-exponential complexity
     `p_C(r) ≤ A * exp(c₁ * r ^ γ)` (`0 < γ < 1`) at EVERY polynomial amplitude `n_max ≤ C₀ * n_min ^ B`.
   - `syracuse_cycle_poly_complexity_stretched_exp_finite`: effective finiteness even at **stretched-exponential
     amplitude** `n_max ≤ n_min * exp(c₀ * n_min ^ δ)` whenever `δ * d < 10 / 143`!
3. **Concrete Unconditional `False` Regimes — Zero-CF & 1-Step `Log23CF` Farey (§3)**:
   - `no_nontrivial_cycle_linear_complexity_quad_amp` (`p_C(r) ≤ 10 * r`, `n_max ≤ 2 * n_min ^ 2 → False`, Zero-CF!)
   - `no_nontrivial_cycle_linear_stretched_exp` (`p_C(r) ≤ r`, `n_max ≤ n_min * exp(n_min ^ (1 / 25)) → False`, Zero-CF!)
   - `no_nontrivial_cycle_quad_complexity_const_amp_1000` (**morphic** `p_C(r) ≤ r ^ 2`, `n_max ≤ 1000 * n_min → False`, 1-step CF!)
   - `no_nontrivial_cycle_quad_complexity_quad_amp` (**quadratic** `p_C(r) ≤ r ^ 2`, `n_max ≤ 2 * n_min ^ 2 → False`, 1-step CF!)
   - `no_nontrivial_cycle_defect_sturmian_le_50` (**ALL `d`-defect Sturmian `1 ≤ d ≤ 50`**, amplitude up to `2 ^ 51` → `False`, 1-step CF!)
4. **4-Line Exact `3`-Adic Jensen Shannon-Entropy & Order-1 Markov-Entropy Engine (§4)**:
   - `syracuse_cycle_log_k_le_r_mul_cross_entropy`: pure finite Jensen `log k ≤ r * (-(1/k) ∑ log q(a_j))` (zero ergodic theory!).
   - `syracuse_cycle_log_k_le_r_mul_emp_entropy` & `syracuse_cycle_entropy_amp_uncertainty`:
     `log k ≤ r * H_emp(C)` and universal Entropy–Amplitude Uncertainty Principle for unconstrained amplitude!
   - `syracuse_cycle_log_k_le_markov_cross_entropy`: order-1 Markov generalization for ANY initial distribution `π`
     and transition kernel `P` (pure finite Jensen via `Real.log_le_sub_one_of_pos`).
5. **Unbounded-`m` Families A1 & A2 Beyond Amplitude `2.15` (§5)**:
   - **Family A1 (Sparse Descents at Arbitrary Constant Amplitude `n_max ≤ C₀ * n_min`)**:
     * `syracuse_cycle_twoVal_ge41_finite` (`a_j ∈ {1, B}`, `B ≥ 41`)
     * `no_nontrivial_cycle_twoVal_ge45_amp1000` (`a_j ∈ {1, B}`, `B ≥ 45`, `n_max ≤ 1000 * n_min → False`, 1-step CF!)
     * `syracuse_cycle_ge61_tail_finite` (**infinite-alphabet** `a_j ∈ {1} ∪ [B, ∞)`, `B ≥ 61`, via explicit geometric tilt `q_{89/100}`)
   - **Family A2 (Sticky `{1, 2}` Cycles with POSITIVE-DENSITY LINEAR-IN-`k` Run Count `R = α k`)**:
     * `syracuse_cycle_sticky_binary_finite` (`a_j ∈ {1, 2}`, `R / k ≤ 73 / 10000`, `n_max ≤ C₀ * n_min`, via symmetric 2-state Markov kernel!)
     * `no_nontrivial_cycle_sticky_binary_amp1000` (`a_j ∈ {1, 2}`, `R / k ≤ 4 / 1000`, `n_max ≤ 1000 * n_min → False`, Zero-CF!)
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## 0. Local Elementary Helpers (Log Brackets, `917,505` / `2,966` Bridges, Pure-Finite Jensen, Certified Farey Pairs)
-/

section LocalHelpers

private theorem log2_gt_693147_ce : (693147 / 1000000 : ℝ) < Real.log 2 := by
  have h := log2_gt_lo
  have hnum : (693147 / 1000000 : ℝ) < (log2NumLo : ℝ) / (10 : ℝ) ^ 50 := by
    norm_num [log2NumLo]
  linarith

private theorem log2_lt_693148_ce : Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h := log2_lt_hi
  have hnum : (log2NumHi : ℝ) / (10 : ℝ) ^ 50 < (693148 / 1000000 : ℝ) := by
    norm_num [log2NumHi]
  linarith

private theorem log3_gt_1098612_ce : (1098612 / 1000000 : ℝ) < Real.log 3 := by
  have h := log3_gt_lo
  have hnum : (1098612 / 1000000 : ℝ) < (log3NumLo : ℝ) / (10 : ℝ) ^ 50 := by
    norm_num [log3NumLo]
  linarith

private theorem log3_lt_1098613_ce : Real.log 3 < (1098613 / 1000000 : ℝ) := by
  have h := log3_lt_hi
  have hnum : (log3NumHi : ℝ) / (10 : ℝ) ^ 50 < (1098613 / 1000000 : ℝ) := by
    norm_num [log3NumHi]
  linarith

private theorem log_ten_lt_ce : Real.log 10 < (2311 / 1000 : ℝ) := by
  have h5 : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
  have hl5 := Real.log_lt_log (by positivity) h5
  rw [Real.log_pow, Real.log_pow] at hl5; push_cast at hl5
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith [log2_lt_693148_ce]

private theorem log_le_rpow_div_ce {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private theorem syracuseIter_mod_period_ce {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    syracuseIter (j % k) n₀ = syracuseIter j n₀ := by
  have hmul : ∀ q r : ℕ, syracuseIter (r + q * k) n₀ = syracuseIter r n₀ := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * k = (r + q * k) + k by ring, syracuseIter_add_period hcyc, ih]
  conv_rhs => rw [← Nat.mod_add_div j k, mul_comm]
  exact (hmul (j / k) (j % k)).symm

private theorem syrCycleMin_ge_917505_ce {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    917505 ≤ syrCycleMin n₀ k := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, _, himin_eq⟩
  have hgt1 : 1 < syrCycleMin n₀ k := by
    rw [← himin_eq]; exact syracuseIter_gt_one_of_cycle hn hodd hk hcyc imin
  have hodd_m : Odd (syrCycleMin n₀ k) := by
    rw [← himin_eq]; exact syracuseIter_odd hodd imin
  have hper : SyracusePeriodic (syrCycleMin n₀ k) := by
    refine ⟨k, hk, ?_⟩
    rw [← himin_eq, ← syracuseIter_add, add_comm, syracuseIter_add, hcyc]
  by_contra hlt; push Not at hlt
  have heq1 := syracuse_no_nontrivial_cycle_le_917504 hodd_m (by omega) hper
  omega

private theorem syracuse_cycle_k_ge_2966_ce {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    2966 ≤ k :=
  (nontrivial_cycle_length_ge_2966 hn hodd hk hcyc).2.1

/-- Minimal critical 3-adic resolution scale `r_C ≥ 1` satisfying `nmax - nmin < 2 * 3 ^ r_C`
and `2 * 3 ^ (r_C - 1) ≤ nmax - nmin` (for `nmax - nmin ≥ 2`, which holds on every nontrivial cycle!). -/
private theorem exists_critical_three_adic_scale {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    ∃ r : ℕ, 1 ≤ r ∧
      syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r ∧
      2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k - syrCycleMin n₀ k := by
  set span := syrCycleMax n₀ k - syrCycleMin n₀ k
  have hnmin917 : 917505 ≤ syrCycleMin n₀ k := syrCycleMin_ge_917505_ce hn hodd hk hcyc
  -- From `no_nontrivial_cycle_amplitude_le_202`, `101 * nmin < 50 * nmax`, so `span > nmin ≥ 917505 ≥ 2`!
  have hgt202 : 101 * syrCycleMin n₀ k < 50 * syrCycleMax n₀ k := by
    by_contra hle; push Not at hle
    exact no_nontrivial_cycle_amplitude_le_202 hn hodd hk hcyc hle
  have hspan_ge2 : 2 ≤ span := by omega
  have hex : ∃ r : ℕ, 1 ≤ r ∧ span < 2 * 3 ^ r := by
    refine ⟨span + 1, by omega, ?_⟩
    have := Nat.lt_pow_self (a := 3) (n := span + 1) (by decide)
    omega
  set r := Nat.find hex
  have hr_spec : 1 ≤ r ∧ span < 2 * 3 ^ r := Nat.find_spec hex
  refine ⟨r, hr_spec.1, hr_spec.2, ?_⟩
  by_cases hr1 : r = 1
  · rw [hr1]; simp; omega
  · have hmin := Nat.find_min hex (show r - 1 < r by omega)
    push Not at hmin
    exact hmin (by omega)

/-- Elementary 6-line finite Jensen inequality for `Real.log` (pure elementary `log x ≤ x - 1`):
for any `k ≥ 1` and strictly positive `f : ℕ → ℝ`,
`(1 / k) * ∑ j ∈ range k, Real.log (f j) ≤ Real.log ((1 / k) * ∑ j ∈ range k, f j)`. -/
private theorem avg_log_le_log_avg {k : ℕ} (hk : 0 < k) {f : ℕ → ℝ}
    (hf : ∀ j < k, 0 < f j) :
    ((1 : ℝ) / (k : ℝ)) * (∑ j ∈ Finset.range k, Real.log (f j)) ≤
      Real.log (((1 : ℝ) / (k : ℝ)) * (∑ j ∈ Finset.range k, f j)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set avg : ℝ := ((1 : ℝ) / (k : ℝ)) * (∑ j ∈ Finset.range k, f j)
  have hsum_pos : 0 < ∑ j ∈ Finset.range k, f j :=
    Finset.sum_pos (fun j hj => hf j (Finset.mem_range.mp hj))
      ⟨0, Finset.mem_range.mpr hk⟩
  have havg_pos : 0 < avg := mul_pos (by positivity) hsum_pos
  have hpt : ∀ j ∈ Finset.range k, Real.log (f j) - Real.log avg ≤ f j / avg - 1 := by
    intro j hj
    have hfj := hf j (Finset.mem_range.mp hj)
    rw [← Real.log_div (ne_of_gt hfj) (ne_of_gt havg_pos)]
    exact Real.log_le_sub_one_of_pos (div_pos hfj havg_pos)
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hdiv_eq : (∑ j ∈ Finset.range k, f j) / avg = (k : ℝ) := by
    dsimp only [avg]
    field_simp [ne_of_gt hk_pos, ne_of_gt hsum_pos]
  rw [hdiv_eq, sub_self] at hsum
  have hmul := mul_le_mul_of_nonneg_left (show ∑ j ∈ Finset.range k, Real.log (f j) ≤ (k : ℝ) * Real.log avg by linarith)
    (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
  have hrhs : ((1 : ℝ) / (k : ℝ)) * ((k : ℝ) * Real.log avg) = Real.log avg := by
    field_simp [ne_of_gt hk_pos]
  linarith

/-- Certified 1-step Farey bootstrap at Pair `(13, 14)` (`(301994, 190537)` / `(16785921, 10590737)`):
any nontrivial odd Syracuse cycle with `10 ^ 12 ≤ syrCycleMin n₀ k` satisfies `10781274 ≤ k`! -/
private theorem syracuse_cycle_k_ge_10781274_of_min_ge {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin : (10 : ℝ) ^ (12 : ℕ) ≤ (syrCycleMin n₀ k : ℝ)) :
    10781274 ≤ k := by
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k n₀ := syracuse_cycle_pow_lt hk hcyc
  have hpos : 0 < (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hlow : (16785921 : ℝ) * Real.log 2 < (10590737 : ℝ) * Real.log 3 := by
    have h2 := log2_lt_hi
    have h3 := log3_gt_lo
    have hnum : (16785921 : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) <
        (10590737 : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) := by
      norm_num [log2NumHi, log3NumLo]
    nlinarith
  have hg13 : (64507 / 1000000000000 : ℝ) < (301994 : ℝ) * Real.log 2 - (190537 : ℝ) * Real.log 3 := by
    have h2 := log2_gt_lo
    have h3 := log3_lt_hi
    have hnum : (64507 / 1000000000000 : ℝ) <
        (301994 : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) -
          (190537 : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) := by
      norm_num [log2NumLo, log3NumHi]
    nlinarith
  have hbound : (190537 : ℝ) * ((syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((301994 : ℝ) * Real.log 2 - (190537 : ℝ) * Real.log 3) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1 : (190537 : ℝ) * ((k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) ≤
        (k : ℝ) * (64507 / 1000000000000 : ℝ) := by
      have hdiv : (190537 : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ (64507 / 1000000000000 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc
        (190537 : ℝ) * ((k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)))
            = (k : ℝ) * ((190537 : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) := by ring
        _ ≤ (k : ℝ) * (64507 / 1000000000000 : ℝ) :=
            mul_le_mul_of_nonneg_left hdiv (le_of_lt hk_pos)
    have h2 : (190537 : ℝ) * ((syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
        (190537 : ℝ) * ((k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) :=
      mul_lt_mul_of_pos_left hgap (by norm_num)
    have h3 : (k : ℝ) * (64507 / 1000000000000 : ℝ) <
        (k : ℝ) * ((301994 : ℝ) * Real.log 2 - (190537 : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left hg13 hk_pos
    linarith
  have hstep := real_farey_sandwich_step (p₀ := 16785921) (q₀ := 10590737)
    (p₁ := 301994) (q₁ := 190537) (by norm_num) hlow hk hpos hbound
  omega

/-- Certified 1-step Farey bootstrap at Pair `(25, 26)` (`(8573543875303, 5409303924479)` /
`(9767196315401, 6162414764360)`): any nontrivial odd Syracuse cycle with
`10 ^ 26 ≤ syrCycleMin n₀ k` satisfies `11571718688839 ≤ k`! -/
private theorem syracuse_cycle_k_ge_11571718688839_of_min_ge {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hmin : (10 : ℝ) ^ (26 : ℕ) ≤ (syrCycleMin n₀ k : ℝ)) :
    11571718688839 ≤ k := by
  have hpow : 3 ^ k < 2 ^ syracuseExpSum k n₀ := syracuse_cycle_pow_lt hk hcyc
  have hpos : 0 < (syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hlow : (9767196315401 : ℝ) * Real.log 2 < (6162414764360 : ℝ) * Real.log 3 := by
    have h2 := log2_lt_hi
    have h3 := log3_gt_lo
    have hnum : (9767196315401 : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) <
        (6162414764360 : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) := by
      norm_num [log2NumHi, log3NumLo]
    nlinarith
  have hg25 : (659 / 10000000000000000 : ℝ) <
      (8573543875303 : ℝ) * Real.log 2 - (5409303924479 : ℝ) * Real.log 3 := by
    have h2 := log2_gt_lo
    have h3 := log3_lt_hi
    have hnum : (659 / 10000000000000000 : ℝ) <
        (8573543875303 : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) -
          (5409303924479 : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) := by
      norm_num [log2NumLo, log3NumHi]
    nlinarith
  have hbound : (5409303924479 : ℝ) * ((syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
      (k : ℝ) * ((8573543875303 : ℝ) * Real.log 2 - (5409303924479 : ℝ) * Real.log 3) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1 : (5409303924479 : ℝ) * ((k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) ≤
        (k : ℝ) * (659 / 10000000000000000 : ℝ) := by
      have hdiv : (5409303924479 : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ (659 / 10000000000000000 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      calc
        (5409303924479 : ℝ) * ((k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)))
            = (k : ℝ) * ((5409303924479 : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) := by ring
        _ ≤ (k : ℝ) * (659 / 10000000000000000 : ℝ) :=
            mul_le_mul_of_nonneg_left hdiv (le_of_lt hk_pos)
    have h2 : (5409303924479 : ℝ) * ((syracuseExpSum k n₀ : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3) <
        (5409303924479 : ℝ) * ((k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) :=
      mul_lt_mul_of_pos_left hgap (by norm_num)
    have h3 : (k : ℝ) * (659 / 10000000000000000 : ℝ) <
        (k : ℝ) * ((8573543875303 : ℝ) * Real.log 2 - (5409303924479 : ℝ) * Real.log 3) :=
      mul_lt_mul_of_pos_left hg25 hk_pos
    linarith
  have hstep := real_farey_sandwich_step (p₀ := 9767196315401) (q₀ := 6162414764360)
    (p₁ := 8573543875303) (q₁ := 5409303924479) (by norm_num) hlow hk hpos hbound
  omega

end LocalHelpers

/-!
## 1. Unconstrained-Amplitude Universal Post-Rhin Laws
-/

section UnconstrainedLaws

/-- **Sharp Post-Rhin Period–Minimum Law**:
for EVERY nontrivial positive odd Syracuse cycle (arbitrary amplitude, arbitrary wave count `m`),
`3 * syrCycleMin n₀ k < 10 ^ 13 * k ^ (143 / 10)`. -/
theorem syracuse_cycle_min_lt_rhin_sharp {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    3 * (syrCycleMin n₀ k : ℝ) < (10 : ℝ) ^ (13 : ℕ) * (k : ℝ) ^ ((143 : ℝ) / 10) := by
  set S := syracuseExpSum k n₀
  have hpow : 3 ^ k < 2 ^ S := syracuse_cycle_pow_lt hk hcyc
  have hS1 : 1 ≤ S := by
    by_contra h0; have hS0 : S = 0 := by omega
    rw [hS0, pow_zero] at hpow
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num); omega
  have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow
  have hgap_lt := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hrhin := rhin_linear_form_log2_log3 k S hk hS1
  rw [abs_of_pos hgap_pos] at hrhin
  have hlt := lt_of_le_of_lt hrhin hgap_lt
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [lt_div_iff₀ (by positivity)] at hlt
  have hmul := mul_lt_mul_of_pos_right hlt
    (by positivity : (0 : ℝ) < (10 : ℝ) ^ (13 : ℕ) * (k : ℝ) ^ ((133 : ℝ) / 10))
  have hlhs : (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (syrCycleMin n₀ k : ℝ)) *
      ((10 : ℝ) ^ (13 : ℕ) * (k : ℝ) ^ ((133 : ℝ) / 10)) = 3 * (syrCycleMin n₀ k : ℝ) := by
    have h10 : (10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hk1 : (k : ℝ) ^ (-(133 / 10 : ℝ)) * (k : ℝ) ^ ((133 : ℝ) / 10) = 1 := by
      rw [← Real.rpow_add hk_pos]; norm_num
    calc
      (10 : ℝ) ^ (-13 : ℤ) * (k : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (syrCycleMin n₀ k : ℝ)) *
          ((10 : ℝ) ^ (13 : ℕ) * (k : ℝ) ^ ((133 : ℝ) / 10))
          = ((10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ)) *
            ((k : ℝ) ^ (-(133 / 10 : ℝ)) * (k : ℝ) ^ ((133 : ℝ) / 10)) * (3 * (syrCycleMin n₀ k : ℝ)) := by ring
      _ = 1 * 1 * (3 * (syrCycleMin n₀ k : ℝ)) := by rw [h10, hk1]
      _ = 3 * (syrCycleMin n₀ k : ℝ) := by ring
  have hrhs : (k : ℝ) * ((10 : ℝ) ^ (13 : ℕ) * (k : ℝ) ^ ((133 : ℝ) / 10)) =
      (10 : ℝ) ^ (13 : ℕ) * (k : ℝ) ^ ((143 : ℝ) / 10) := by
    have h1 : (k : ℝ) * (k : ℝ) ^ ((133 : ℝ) / 10) = (k : ℝ) ^ ((143 : ℝ) / 10) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (k : ℝ)]
      rw [← Real.rpow_add hk_pos]; congr 1; norm_num
    linarith
  linarith

/-- **Universal Polynomial Ascent-Count Lower Bound**:
for EVERY nontrivial positive odd Syracuse cycle (unconstrained amplitude, arbitrary `m`),
`(1 / 20) * (syrCycleMin n₀ k) ^ (10 / 143) < syrCycleAscentCount n₀ k`. -/
theorem syracuse_cycle_ascentCount_poly_lower {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 20 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) < (syrCycleAscentCount n₀ k : ℝ) := by
  -- Step 1: `2 * k - syracuseExpSum k n₀ ≤ syrCycleAscentCount n₀ k`.
  have hS_ge : 2 * k ≤ syracuseExpSum k n₀ + syrCycleAscentCount n₀ k := by
    rw [syracuseExpSum_eq_sum]
    set P := fun j => syracuseVal (syracuseIter j n₀) = 1
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k) P
      (fun j => syracuseVal (syracuseIter j n₀))
    have h1 : ∑ j ∈ (Finset.range k).filter P, syracuseVal (syracuseIter j n₀) =
        syrCycleAscentCount n₀ k := by
      unfold syrCycleAscentCount
      have hcongr : ∑ j ∈ (Finset.range k).filter P, syracuseVal (syracuseIter j n₀) =
          ∑ _ ∈ (Finset.range k).filter P, 1 :=
        Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      rw [hcongr]; simp [P]
    have h2 : 2 * ((Finset.range k).filter (fun j => ¬ P j)).card ≤
        ∑ j ∈ (Finset.range k).filter (fun j => ¬ P j), syracuseVal (syracuseIter j n₀) := by
      calc
        2 * ((Finset.range k).filter (fun j => ¬ P j)).card
            = ∑ _ ∈ (Finset.range k).filter (fun j => ¬ P j), 2 := by simp [mul_comm]
        _ ≤ ∑ j ∈ (Finset.range k).filter (fun j => ¬ P j), syracuseVal (syracuseIter j n₀) := by
              apply Finset.sum_le_sum; intro j hj
              have hge1 := syracuseVal_pos_of_odd (syracuseIter_odd hodd j)
              have hne1 : syracuseVal (syracuseIter j n₀) ≠ 1 := (Finset.mem_filter.mp hj).2
              omega
    have hcard : syrCycleAscentCount n₀ k + ((Finset.range k).filter (fun j => ¬ P j)).card = k := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range k) P (fun _ => (1 : ℕ))
      simpa [syrCycleAscentCount, P] using this
    rw [← hsplit, h1]; omega
  -- Step 2: `S * log 2 < k * log 3 + k / (3 * 917505)` ⇒ `S < (159 / 100) * k` ⇒ `k₁ > (41 / 100) * k`!
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hnmin917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast syrCycleMin_ge_917505_ce hn hodd hk hcyc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hS_ub : (syracuseExpSum k n₀ : ℝ) < (159 / 100 : ℝ) * (k : ℝ) := by
    have h1 : (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ (k : ℝ) / (3 * 917505) :=
      div_le_div_of_nonneg_left (le_of_lt hk_pos) (by norm_num) (by linarith)
    have h2 := log2_gt_693147_ce
    have h3 := log3_lt_1098613_ce
    have hS_nn : (0 : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hk1_ge : (41 / 100 : ℝ) * (k : ℝ) < (syrCycleAscentCount n₀ k : ℝ) := by
    have hS_geR : 2 * (k : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) + (syrCycleAscentCount n₀ k : ℝ) := by
      exact_mod_cast hS_ge
    linarith
  have hpoly := syracuse_cycle_period_poly_lower hn hodd hk hcyc
  have hrpow_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) := by positivity
  nlinarith

/-- **Universal Reduced-Denominator Polynomial Period Law**:
writing `g = Nat.gcd (syracuseExpSum k n₀) k`, the reduced denominator `r = k / g` itself satisfies
`(1 / 8) * (syrCycleMin n₀ k) ^ (10 / 143) < r`! -/
theorem syracuse_cycle_reduced_period_poly_lower {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (1 / 8 : ℝ) * (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) <
      ((k / Nat.gcd (syracuseExpSum k n₀) k : ℕ) : ℝ) := by
  set S := syracuseExpSum k n₀
  set g := Nat.gcd S k
  set r := k / g
  set s := S / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right S hk
  have hk_eq : k = g * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_right S k)).symm
  have hS_eq : S = g * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left S k)).symm
  have hr_pos : 0 < r :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right S k)) hg_pos
  have hpow : 3 ^ k < 2 ^ S := syracuse_cycle_pow_lt hk hcyc
  have hpow_r : 3 ^ r < 2 ^ s := by
    by_contra hle; push Not at hle
    have hpowg := Nat.pow_le_pow_left hle g
    rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, ← hS_eq, ← hk_eq] at hpowg
    omega
  have hs_pos : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · rw [hs0, pow_zero] at hpow_r
      have : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by norm_num); omega
    · exact hs_pos
  have hgap_pos_r : 0 < (s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow_r
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hgap_r : (s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3 < (r : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := by
    have hg_R : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hmul : (g : ℝ) * ((s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3) <
        (g : ℝ) * ((r : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) := by
      have hSR : (S : ℝ) = (g : ℝ) * (s : ℝ) := by exact_mod_cast hS_eq
      have hkR : (k : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hk_eq
      calc
        (g : ℝ) * ((s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3)
            = (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by rw [hSR, hkR]; ring
        _ < (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := hgap
        _ = (g : ℝ) * ((r : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) := by rw [hkR]; ring
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hg_R)
  have hrhin := rhin_linear_form_log2_log3 r s hr_pos hs_pos
  rw [abs_of_pos hgap_pos_r] at hrhin
  have hlt := lt_of_le_of_lt hrhin hgap_r
  have hr_R : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  rw [lt_div_iff₀ (by positivity)] at hlt
  have h3nmin : 3 * (syrCycleMin n₀ k : ℝ) < (10 : ℝ) ^ (13 : ℕ) * (r : ℝ) ^ ((143 : ℝ) / 10) := by
    have hmul := mul_lt_mul_of_pos_right hlt
      (by positivity : (0 : ℝ) < (10 : ℝ) ^ (13 : ℕ) * (r : ℝ) ^ ((133 : ℝ) / 10))
    have h10 : (10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hr1 : (r : ℝ) ^ (-(133 / 10 : ℝ)) * (r : ℝ) ^ ((133 : ℝ) / 10) = 1 := by
      rw [← Real.rpow_add hr_R]; norm_num
    have hlhs : (10 : ℝ) ^ (-13 : ℤ) * (r : ℝ) ^ (-(133 / 10 : ℝ)) * (3 * (syrCycleMin n₀ k : ℝ)) *
        ((10 : ℝ) ^ (13 : ℕ) * (r : ℝ) ^ ((133 : ℝ) / 10)) = 3 * (syrCycleMin n₀ k : ℝ) := by
      calc
        _ = ((10 : ℝ) ^ (-13 : ℤ) * (10 : ℝ) ^ (13 : ℕ)) *
            ((r : ℝ) ^ (-(133 / 10 : ℝ)) * (r : ℝ) ^ ((133 : ℝ) / 10)) * (3 * (syrCycleMin n₀ k : ℝ)) := by ring
        _ = 1 * 1 * (3 * (syrCycleMin n₀ k : ℝ)) := by rw [h10, hr1]
        _ = 3 * (syrCycleMin n₀ k : ℝ) := by ring
    have hrhs : (r : ℝ) * ((10 : ℝ) ^ (13 : ℕ) * (r : ℝ) ^ ((133 : ℝ) / 10)) =
        (10 : ℝ) ^ (13 : ℕ) * (r : ℝ) ^ ((143 : ℝ) / 10) := by
      have h1 : (r : ℝ) * (r : ℝ) ^ ((133 : ℝ) / 10) = (r : ℝ) ^ ((143 : ℝ) / 10) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (r : ℝ)]
        rw [← Real.rpow_add hr_R]; congr 1; norm_num
      linarith
    linarith
  -- Same 10th-power reduction as `RhinIntegral.syracuse_cycle_period_poly_lower_of_lcm`!
  have h10 : (3 : ℝ) ^ (10 : ℕ) * (syrCycleMin n₀ k : ℝ) ^ (10 : ℕ) <
      (10 : ℝ) ^ (130 : ℕ) * (r : ℝ) ^ (143 : ℕ) := by
    have hp := pow_lt_pow_left₀ h3nmin (by positivity) (by norm_num : 10 ≠ 0)
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast ((r : ℝ) ^ ((143 : ℝ) / 10)) 10,
        ← Real.rpow_mul (le_of_lt hr_R),
        show ((143 : ℝ) / 10) * (10 : ℕ) = ((143 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
    exact hp
  have hconst : (10 : ℝ) ^ (130 : ℕ) ≤ (3 : ℝ) ^ (10 : ℕ) * (8 : ℝ) ^ (143 : ℕ) := by norm_num
  have hpow143 : (syrCycleMin n₀ k : ℝ) ^ (10 : ℕ) < (8 : ℝ) ^ (143 : ℕ) * (r : ℝ) ^ (143 : ℕ) := by
    have h1 : (3 : ℝ) ^ (10 : ℕ) * (syrCycleMin n₀ k : ℝ) ^ (10 : ℕ) <
        (3 : ℝ) ^ (10 : ℕ) * ((8 : ℝ) ^ (143 : ℕ) * (r : ℝ) ^ (143 : ℕ)) := by
      have := mul_le_mul_of_nonneg_right hconst (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ (143 : ℕ))
      linarith
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  by_contra hle; push Not at hle
  have h143 := pow_le_pow_left₀ (by positivity) hle 143
  rw [mul_pow, ← Real.rpow_natCast ((syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143)) 143,
      ← Real.rpow_mul (le_of_lt hnmin_pos),
      show ((10 : ℝ) / 143) * (143 : ℕ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h143
  have hmul := mul_le_mul_of_nonneg_left h143 (by positivity : (0 : ℝ) ≤ (8 : ℝ) ^ (143 : ℕ))
  have hlhs : (8 : ℝ) ^ (143 : ℕ) * ((1 / 8 : ℝ) ^ (143 : ℕ) * (syrCycleMin n₀ k : ℝ) ^ (10 : ℕ)) =
      (syrCycleMin n₀ k : ℝ) ^ (10 : ℕ) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  linarith

/-- **Unconditional Reduced-Denominator Floor (`2966 ≤ k / gcd(S, k)`)**:
even after dividing out `g = gcd(S, k)`, the reduced period `r = k / g` obeys `2966 ≤ r`! -/
theorem syracuse_cycle_reduced_period_ge_2966 {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    2966 ≤ k / Nat.gcd (syracuseExpSum k n₀) k := by
  set S := syracuseExpSum k n₀
  set g := Nat.gcd S k
  set r := k / g
  set s := S / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right S hk
  have hk_eq : k = g * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_right S k)).symm
  have hS_eq : S = g * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_left S k)).symm
  have hr_pos : 0 < r :=
    Nat.div_pos (Nat.le_of_dvd hk (Nat.gcd_dvd_right S k)) hg_pos
  have hpow : 3 ^ k < 2 ^ S := syracuse_cycle_pow_lt hk hcyc
  have hpow_r : 3 ^ r < 2 ^ s := by
    by_contra hle; push Not at hle
    have hpowg := Nat.pow_le_pow_left hle g
    rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, ← hS_eq, ← hk_eq] at hpowg
    omega
  have hpos_r : 0 < (s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3 :=
    real_log_sub_pos_of_pow_lt hpow_r
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hgap_r : (s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3 < (r : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := by
    have hg_R : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hSR : (S : ℝ) = (g : ℝ) * (s : ℝ) := by exact_mod_cast hS_eq
    have hkR : (k : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast hk_eq
    have hmul : (g : ℝ) * ((s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3) <
        (g : ℝ) * ((r : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) := by
      calc
        (g : ℝ) * ((s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3)
            = (S : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by rw [hSR, hkR]; ring
        _ < (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) := hgap
        _ = (g : ℝ) * ((r : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) := by rw [hkR]; ring
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hg_R)
  have hnmin917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast syrCycleMin_ge_917505_ce hn hodd hk hcyc
  have hlow : (1054 : ℝ) * Real.log 2 < (665 : ℝ) * Real.log 3 := by
    have h2 := log2_lt_hi; have h3 := log3_gt_lo
    have hnum : (1054 : ℝ) * ((log2NumHi : ℝ) / (10 : ℝ) ^ 50) <
        (665 : ℝ) * ((log3NumLo : ℝ) / (10 : ℝ) ^ 50) := by norm_num [log2NumHi, log3NumLo]
    nlinarith
  have hg2301 : (89 / 100000 : ℝ) < (3647 : ℝ) * Real.log 2 - (2301 : ℝ) * Real.log 3 := by
    have h2 := log2_gt_lo; have h3 := log3_lt_hi
    have hnum : (89 / 100000 : ℝ) <
        (3647 : ℝ) * ((log2NumLo : ℝ) / (10 : ℝ) ^ 50) -
          (2301 : ℝ) * ((log3NumHi : ℝ) / (10 : ℝ) ^ 50) := by norm_num [log2NumLo, log3NumHi]
    nlinarith
  have hbound : (2301 : ℝ) * ((s : ℝ) * Real.log 2 - (r : ℝ) * Real.log 3) <
      (r : ℝ) * ((3647 : ℝ) * Real.log 2 - (2301 : ℝ) * Real.log 3) := by
    have hr_R : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hdiv : (2301 : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ 89 / 100000 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h1 : (2301 : ℝ) * ((r : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) ≤ (r : ℝ) * (89 / 100000 : ℝ) := by
      calc
        (2301 : ℝ) * ((r : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)))
            = (r : ℝ) * ((2301 : ℝ) / (3 * (syrCycleMin n₀ k : ℝ))) := by ring
        _ ≤ (r : ℝ) * (89 / 100000 : ℝ) := mul_le_mul_of_nonneg_left hdiv (le_of_lt hr_R)
    have h2 := mul_lt_mul_of_pos_left hgap_r (by norm_num : (0 : ℝ) < 2301)
    have h3 := mul_lt_mul_of_pos_left hg2301 hr_R
    linarith
  exact (real_farey_sandwich_step (p₀ := 1054) (q₀ := 665) (p₁ := 3647) (q₁ := 2301)
    (by norm_num) hlow hr_pos hpos_r hbound).2.1

end UnconstrainedLaws

/-!
## 2. Mandatory Positive `3`-Adic Resolution Entropy & Master Complexity–Amplitude Eliminations
-/

section MasterComplexityAmplitude

/-- **Theorem 2.1 (Mandatory Positive `3`-Adic Resolution Entropy for Polynomial-Amplitude Cycles)**:
for EVERY primitive nontrivial odd Syracuse cycle with polynomial amplitude
`(syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) ^ B` (`1 ≤ B`, `1 ≤ C₀`), there exists
its critical 3-adic resolution scale `r ≥ 1` (`nmax - nmin < 2 * 3 ^ r`, `2 * 3 ^ (r - 1) ≤ nmax - nmin`)
at which the valuation factor count grows **exponentially** in `r`:
`(1 / 8) * (2 / (3 * C₀)) ^ (10 / (143 * B)) * ((3 : ℝ) ^ (10 / (143 * B))) ^ r < syrCycleValFactorCount n₀ k r`! -/
theorem syracuse_cycle_factorCount_exp_lower {n₀ k : ℕ} {B C₀ : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hB : 1 ≤ B) (hC₀ : 1 ≤ C₀)
    (hamp : (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) ^ B) :
    ∃ r : ℕ, 1 ≤ r ∧
      syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r ∧
      (1 / 8 : ℝ) * (2 / (3 * C₀)) ^ ((10 : ℝ) / (143 * B)) *
          ((3 : ℝ) ^ ((10 : ℝ) / (143 * B))) ^ r < (syrCycleValFactorCount n₀ k r : ℝ) := by
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  refine ⟨r, hr1, hlt, ?_⟩
  have hk_le_p : k ≤ syrCycleValFactorCount n₀ k r :=
    syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt
  have hpoly := syracuse_cycle_period_poly_lower hn hodd hk hcyc
  -- From `2 * 3^(r-1) ≤ nmax - nmin ≤ nmax ≤ C₀ * nmin^B`, get `(2 / (3 * C₀)) * 3^r ≤ nmin^B`!
  have h3r_le : (2 / (3 * C₀)) * (3 : ℝ) ^ r ≤ (syrCycleMin n₀ k : ℝ) ^ B := by
    have hgeR : (2 : ℝ) * (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by
      have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
      exact_mod_cast h1
    have h3split : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have hcomb : (2 : ℝ) * (3 : ℝ) ^ r ≤ 3 * C₀ * (syrCycleMin n₀ k : ℝ) ^ B := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hpow := Real.rpow_le_rpow (by positivity) h3r_le (by positivity : (0 : ℝ) ≤ 10 / (143 * B))
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hrhs_eq : ((syrCycleMin n₀ k : ℝ) ^ B) ^ ((10 : ℝ) / (143 * B)) =
      (syrCycleMin n₀ k : ℝ) ^ ((10 : ℝ) / 143) := by
    rw [← Real.rpow_mul (le_of_lt hnmin_pos)]
    congr 1; field_simp [ne_of_gt (by linarith : 0 < B)]
  have hlhs_eq : ((2 / (3 * C₀)) * (3 : ℝ) ^ r) ^ ((10 : ℝ) / (143 * B)) =
      (2 / (3 * C₀)) ^ ((10 : ℝ) / (143 * B)) * ((3 : ℝ) ^ ((10 : ℝ) / (143 * B))) ^ r := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (3 : ℝ) r,
        ← Real.rpow_mul (by norm_num), mul_comm (r : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
  rw [hlhs_eq, hrhs_eq] at hpow
  have hk_le_pR : (k : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by exact_mod_cast hk_le_p
  linarith

/-- **Theorem 2.2 (Effective Finiteness for ALL Polynomial Complexity Classes at ALL Polynomial Amplitudes)**:
for EVERY degree `d : ℕ`, EVERY `A ≥ 1`, EVERY amplitude exponent `B ≥ 1`, and EVERY `C₀ ≥ 1`,
there exists an explicit effective bound `K_max` such that EVERY primitive nontrivial odd Syracuse cycle
satisfying `n_max ≤ C₀ * n_min ^ B` and `p_C(r) ≤ A * r ^ d` (for all `r ≥ 1`) obeys `k ≤ K_max`! -/
theorem syracuse_cycle_poly_complexity_poly_amp_finite (d : ℕ) {A B C₀ : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC₀ : 1 ≤ C₀) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) ^ B →
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * (r : ℝ) ^ d) →
      k ≤ K_max := by
  -- Use `r ≤ B * log_3 n_min + log_3 C₀ + 1`, `log n_min ≤ n_min ^ α / α` with `α = 10 / (286 * (d + 1))`!
  set α : ℝ := (10 : ℝ) / (286 * ((d + 1 : ℕ) : ℝ))
  have hα_pos : 0 < α := by positivity
  set L_c : ℝ := B / (Real.log 3 * α) + Real.log C₀ / Real.log 3 + 1
  have hL_pos : 0 < L_c := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
    positivity
  set M_cap : ℝ := (8 * A * L_c ^ d) ^ ((286 : ℝ) / 10)
  have hM_pos : 0 < M_cap := by positivity
  set K_cap : ℕ := ⌈A * (L_c * M_cap ^ α) ^ d⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hamp hcomp => ?_⟩
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_p : (k : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
    exact_mod_cast syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt
  have hpoly := syracuse_cycle_period_poly_lower hn hodd hk hcyc
  set nmin := syrCycleMin n₀ k
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by
    have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; exact_mod_cast (show 1 ≤ nmin by omega)
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by linarith
  -- Upper bound `r ≤ B * log n_min / log 3 + log C₀ / log 3 + 1 ≤ L_c * n_min ^ α`.
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr_le_log : (r : ℝ) ≤ B * Real.log (nmin : ℝ) / Real.log 3 + Real.log C₀ / Real.log 3 + 1 := by
    have h3r1 : (3 : ℝ) ^ (r - 1) ≤ C₀ * (nmin : ℝ) ^ B := by
      have h1 : 3 ^ (r - 1) ≤ syrCycleMax n₀ k := by have := Nat.sub_le (syrCycleMax n₀ k) nmin; omega
      have h1R : (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h3r1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_rpow hnmin_pos] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog3_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hlog3_pos), add_div] at hdiv
    linarith
  have hnα_ge1 : (1 : ℝ) ≤ (nmin : ℝ) ^ α := Real.one_le_rpow hnmin_ge1 (le_of_lt hα_pos)
  have hr_le_rpow : (r : ℝ) ≤ L_c * (nmin : ℝ) ^ α := by
    have hlog_ub := log_le_rpow_div_ce hα_pos hnmin_pos
    have h1 : B * Real.log (nmin : ℝ) / Real.log 3 ≤ (B / (Real.log 3 * α)) * (nmin : ℝ) ^ α := by
      have hm := mul_le_mul_of_nonneg_left hlog_ub (by linarith : 0 ≤ B)
      have hd := div_le_div_of_nonneg_right hm (le_of_lt hlog3_pos)
      have hrew : B * ((nmin : ℝ) ^ α / α) / Real.log 3 = (B / (Real.log 3 * α)) * (nmin : ℝ) ^ α := by
        field_simp [ne_of_gt hlog3_pos, ne_of_gt hα_pos]
      linarith
    have h2 : Real.log C₀ / Real.log 3 + 1 ≤ (Real.log C₀ / Real.log 3 + 1) * (nmin : ℝ) ^ α := by
      have : 0 ≤ Real.log C₀ / Real.log 3 + 1 := by
        have := Real.log_nonneg hC₀; positivity
      exact le_mul_of_one_le_right this hnα_ge1
    dsimp only [L_c]; linarith
  have hk_le_rpow : (k : ℝ) ≤ A * L_c ^ d * (nmin : ℝ) ^ ((d : ℝ) * α) := by
    have h1 := hcomp r hr1
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_rpow d
    rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ α) d, ← Real.rpow_mul (le_of_lt hnmin_pos),
        mul_comm α (d : ℝ)] at hpow
    have h2 := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ A)
    linarith
  -- Since `d * α < 10 / 286 = (1/2) * (10/143)`, we get `nmin ^ (10/286) < 8 * A * L_c ^ d`!
  have hdα_le : (d : ℝ) * α ≤ (10 : ℝ) / 286 := by
    dsimp only [α]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  have hnmin_le_M : (nmin : ℝ) ≤ M_cap := by
    have hlt1 : (1 / 8 : ℝ) * (nmin : ℝ) ^ ((10 : ℝ) / 143) <
        A * L_c ^ d * (nmin : ℝ) ^ ((10 : ℝ) / 286) := by
      have hmon : (nmin : ℝ) ^ ((d : ℝ) * α) ≤ (nmin : ℝ) ^ ((10 : ℝ) / 286) :=
        Real.rpow_le_rpow_of_exponent_le hnmin_ge1 hdα_le
      have hmul := mul_le_mul_of_nonneg_left hmon (by positivity : 0 ≤ A * L_c ^ d)
      linarith
    have hsplit : (nmin : ℝ) ^ ((10 : ℝ) / 143) =
        (nmin : ℝ) ^ ((10 : ℝ) / 286) * (nmin : ℝ) ^ ((10 : ℝ) / 286) := by
      rw [← Real.rpow_add hnmin_pos]; congr 1; norm_num
    have hhalf_lt : (nmin : ℝ) ^ ((10 : ℝ) / 286) < 8 * A * L_c ^ d := by
      have h1 : (nmin : ℝ) ^ ((10 : ℝ) / 286) * (nmin : ℝ) ^ ((10 : ℝ) / 286) <
          (8 * A * L_c ^ d) * (nmin : ℝ) ^ ((10 : ℝ) / 286) := by
        rw [← hsplit]; linarith
      exact lt_of_mul_lt_mul_right h1 (by positivity)
    have hpow := Real.rpow_lt_rpow (by positivity) hhalf_lt (by norm_num : (0 : ℝ) < 286 / 10)
    rw [← Real.rpow_mul (le_of_lt hnmin_pos),
        show ((10 : ℝ) / 286) * (286 / 10) = 1 by norm_num, Real.rpow_one] at hpow
    exact le_of_lt hpow
  have hk_le_M : (k : ℝ) ≤ A * (L_c * M_cap ^ α) ^ d := by
    have h1 : (nmin : ℝ) ^ α ≤ M_cap ^ α := Real.rpow_le_rpow (le_of_lt hnmin_pos) hnmin_le_M (le_of_lt hα_pos)
    have h2 : (r : ℝ) ≤ L_c * M_cap ^ α := le_trans hr_le_rpow (mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos))
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg r) h2 d
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ A)
    exact le_trans (le_trans hk_le_p (hcomp r hr1)) h4
  have hk_lt_cap : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (A * (L_c * M_cap ^ α) ^ d)
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt_cap)

/-- **Theorem 2.3 (Effective Finiteness for ALL Sub-Exponential Complexity `p_C(r) ≤ A * exp(c₁ * r ^ γ)`, `0 < γ < 1`, at ALL Polynomial Amplitudes)**:
proves that NO sub-exponential symbolic-complexity class can contain infinitely many polynomial-amplitude Collatz cycles! -/
theorem syracuse_cycle_subexp_complexity_poly_amp_finite {A B C₀ c₁ γ : ℝ}
    (hA : 1 ≤ A) (hB : 1 ≤ B) (hC₀ : 1 ≤ C₀) (hc₁ : 0 < c₁) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) ^ B →
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * Real.exp (c₁ * (r : ℝ) ^ γ)) →
      k ≤ K_max := by
  -- Use `u^γ ≤ u / t^(1-γ) + t^γ` (Young's inequality / concavity via `u^γ / t^γ ≤ 1 + (u/t - 1)` when `u ≥ t`,
  -- or simply `r ^ γ ≤ ε * r + M_ε` for `ε = (10 * log 3) / (286 * B * c₁)`!).
  set ε : ℝ := (10 : ℝ) * Real.log 3 / (286 * B * c₁)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hε_pos : 0 < ε := by positivity
  -- Elementary bound: for ALL `r > 0`, `r ^ γ ≤ ε * r + ε ^ (-γ / (1 - γ))` (split `r ≤ T` vs `r ≥ T` at `T = ε ^ (-1 / (1 - γ))`!).
  set T : ℝ := ε ^ (-(1 : ℝ) / (1 - γ))
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hε_pos _
  have hr_split : ∀ r : ℝ, 0 < r → r ^ γ ≤ ε * r + T ^ γ := by
    intro r hr
    by_cases hle : r ≤ T
    · have : r ^ γ ≤ T ^ γ := Real.rpow_le_rpow (le_of_lt hr) hle (le_of_lt hγ0)
      linarith [mul_pos hε_pos hr]
    · push Not at hle
      have h1 : T ^ (1 - γ) = ε⁻¹ := by
        dsimp only [T]
        rw [← Real.rpow_mul (le_of_lt hε_pos),
            show -(1 : ℝ) / (1 - γ) * (1 - γ) = -1 by field_simp [ne_of_gt (by linarith : 0 < 1 - γ)],
            Real.rpow_neg_one]
      have h2 : T ^ (1 - γ) ≤ r ^ (1 - γ) :=
        Real.rpow_le_rpow (le_of_lt hT_pos) (le_of_lt hle) (by linarith)
      have h3 : r ^ γ = r / r ^ (1 - γ) := by
        rw [eq_div_iff (ne_of_gt (Real.rpow_pos_of_pos hr _)), ← Real.rpow_add hr]
        norm_num
      have h4 : r / r ^ (1 - γ) ≤ r / T ^ (1 - γ) :=
        div_le_div_of_nonneg_left (le_of_lt hr) (Real.rpow_pos_of_pos hT_pos _) h2
      rw [h1, div_inv_eq_mul, mul_comm] at h4
      linarith [Real.rpow_pos_of_pos hT_pos γ]
  -- Plug `c₁ * r^γ ≤ (10 * log 3 / (286 * B)) * r + c₁ * T^γ` and `r ≤ B * log n_min / log 3 + log C₀ / log 3 + 1`!
  set C_exp : ℝ := 8 * A * Real.exp (c₁ * T ^ γ + ((10 : ℝ) * Real.log 3 / (286 * B)) * (Real.log C₀ / Real.log 3 + 1))
  have hCexp_pos : 0 < C_exp := by positivity
  set M_cap : ℝ := C_exp ^ ((286 : ℝ) / 10)
  have hM_pos : 0 < M_cap := by positivity
  set R_cap : ℝ := B * Real.log M_cap / Real.log 3 + Real.log C₀ / Real.log 3 + 1
  set K_cap : ℕ := ⌈A * Real.exp (c₁ * (max R_cap 1) ^ γ)⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hamp hcomp => ?_⟩
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_p : (k : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
    exact_mod_cast syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt
  have hpoly := syracuse_cycle_period_poly_lower hn hodd hk hcyc
  set nmin := syrCycleMin n₀ k
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hr_le_log : (r : ℝ) ≤ B * Real.log (nmin : ℝ) / Real.log 3 + Real.log C₀ / Real.log 3 + 1 := by
    have h3r1 : (3 : ℝ) ^ (r - 1) ≤ C₀ * (nmin : ℝ) ^ B := by
      have h1 : 3 ^ (r - 1) ≤ syrCycleMax n₀ k := by have := Nat.sub_le (syrCycleMax n₀ k) nmin; omega
      have h1R : (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h3r1
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_rpow hnmin_pos] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog3_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hlog3_pos), add_div] at hdiv
    linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hce : c₁ * (r : ℝ) ^ γ ≤ ((10 : ℝ) / 286) * Real.log (nmin : ℝ) +
      (c₁ * T ^ γ + ((10 : ℝ) * Real.log 3 / (286 * B)) * (Real.log C₀ / Real.log 3 + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left (hr_split (r : ℝ) hr_pos) (le_of_lt hc₁)
    have hc1ε : c₁ * ε = (10 : ℝ) * Real.log 3 / (286 * B) := by
      dsimp only [ε]; field_simp [ne_of_gt hc₁, ne_of_gt (by linarith : 0 < B)]
    have h2 : c₁ * (ε * (r : ℝ)) = ((10 : ℝ) * Real.log 3 / (286 * B)) * (r : ℝ) := by
      rw [← mul_assoc, hc1ε]
    have h3 := mul_le_mul_of_nonneg_left hr_le_log (by positivity : 0 ≤ (10 : ℝ) * Real.log 3 / (286 * B))
    have h4 : ((10 : ℝ) * Real.log 3 / (286 * B)) * (B * Real.log (nmin : ℝ) / Real.log 3) =
        ((10 : ℝ) / 286) * Real.log (nmin : ℝ) := by
      field_simp [ne_of_gt hlog3_pos, ne_of_gt (by linarith : 0 < B)]
    linarith
  have hk_ub : (k : ℝ) ≤ A * Real.exp (c₁ * T ^ γ +
      ((10 : ℝ) * Real.log 3 / (286 * B)) * (Real.log C₀ / Real.log 3 + 1)) *
      (nmin : ℝ) ^ ((10 : ℝ) / 286) := by
    have hexp := Real.exp_le_exp.mpr hce
    rw [Real.exp_add, show Real.exp (((10 : ℝ) / 286) * Real.log (nmin : ℝ)) = (nmin : ℝ) ^ ((10 : ℝ) / 286) by
      rw [Real.rpow_def_of_pos hnmin_pos, mul_comm]] at hexp
    have h1 := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ A)
    have h2 := le_trans hk_le_p (hcomp r hr1)
    linarith
  have hnmin_le_M : (nmin : ℝ) ≤ M_cap := by
    have hsplit : (nmin : ℝ) ^ ((10 : ℝ) / 143) =
        (nmin : ℝ) ^ ((10 : ℝ) / 286) * (nmin : ℝ) ^ ((10 : ℝ) / 286) := by
      rw [← Real.rpow_add hnmin_pos]; congr 1; norm_num
    have hlt1 : (nmin : ℝ) ^ ((10 : ℝ) / 286) * (nmin : ℝ) ^ ((10 : ℝ) / 286) <
        C_exp * (nmin : ℝ) ^ ((10 : ℝ) / 286) := by
      rw [← hsplit]; dsimp only [C_exp]; linarith
    have hhalf := lt_of_mul_lt_mul_right hlt1 (by positivity)
    have hpow := Real.rpow_lt_rpow (by positivity) hhalf (by norm_num : (0 : ℝ) < 286 / 10)
    rw [← Real.rpow_mul (le_of_lt hnmin_pos),
        show ((10 : ℝ) / 286) * (286 / 10) = 1 by norm_num, Real.rpow_one] at hpow
    exact le_of_lt hpow
  have hr_le_cap : (r : ℝ) ≤ max R_cap 1 := by
    have hlogM := Real.log_le_log hnmin_pos hnmin_le_M
    have h1 : (r : ℝ) ≤ R_cap := by
      dsimp only [R_cap]
      have hm := mul_le_mul_of_nonneg_left hlogM (by linarith : 0 ≤ B)
      have hd := div_le_div_of_nonneg_right hm (le_of_lt hlog3_pos)
      linarith
    exact le_trans h1 (le_max_left _ _)
  have hk_le_cap : (k : ℝ) ≤ A * Real.exp (c₁ * (max R_cap 1) ^ γ) := by
    have h1 := Real.rpow_le_rpow (le_of_lt hr_pos) hr_le_cap (le_of_lt hγ0)
    have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 (le_of_lt hc₁))
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ A)
    exact le_trans (le_trans hk_le_p (hcomp r hr1)) h3
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (A * Real.exp (c₁ * (max R_cap 1) ^ γ))
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

/-- **Theorem 2.4 (Effective Finiteness at STRETCHED-EXPONENTIAL Amplitude `n_max ≤ n_min * exp(c₀ * n_min ^ δ)`)**:
for EVERY `d : ℕ`, `A ≥ 1`, `c₀ > 0`, and `0 < δ` satisfying `δ * d < 10 / 143`, there exists an explicit
upper bound `K_max` on the period of EVERY primitive nontrivial odd Syracuse cycle with stretched-exponential
amplitude `n_max ≤ n_min * exp(c₀ * n_min ^ δ)` and polynomial complexity `p_C(r) ≤ A * r ^ d`! -/
theorem syracuse_cycle_poly_complexity_stretched_exp_finite (d : ℕ) {A c₀ δ : ℝ}
    (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hδ0 : 0 < δ) (hδd : δ * (d : ℝ) < (10 : ℝ) / 143) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ (syrCycleMin n₀ k : ℝ) * Real.exp (c₀ * (syrCycleMin n₀ k : ℝ) ^ δ) →
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * (r : ℝ) ^ d) →
      k ≤ K_max := by
  set gap : ℝ := (10 : ℝ) / 143 - δ * (d : ℝ)
  have hgap_pos : 0 < gap := sub_pos.mpr hδd
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set L_c : ℝ := (1 / δ + c₀) / Real.log 3 + 1
  have hL_pos : 0 < L_c := by positivity
  set M_cap : ℝ := (8 * A * L_c ^ d) ^ (1 / gap)
  have hM_pos : 0 < M_cap := by positivity
  set K_cap : ℕ := ⌈A * (L_c * M_cap ^ δ) ^ d⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hamp hcomp => ?_⟩
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_p : (k : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
    exact_mod_cast syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt
  have hpoly := syracuse_cycle_period_poly_lower hn hodd hk hcyc
  set nmin := syrCycleMin n₀ k
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by
    have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; exact_mod_cast (show 1 ≤ nmin by omega)
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by linarith
  -- Bound `r ≤ (log nmin + c₀ * nmin^δ) / log 3 + 1 ≤ L_c * nmin ^ δ`.
  have hr_le : (r : ℝ) ≤ L_c * (nmin : ℝ) ^ δ := by
    have h3r1 : (3 : ℝ) ^ (r - 1) ≤ (nmin : ℝ) * Real.exp (c₀ * (nmin : ℝ) ^ δ) := by
      have h1 : 3 ^ (r - 1) ≤ syrCycleMax n₀ k := by have := Nat.sub_le (syrCycleMax n₀ k) nmin; omega
      have h1R : (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h3r1
    rw [Real.log_pow, Real.log_mul (ne_of_gt hnmin_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog3_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hlog3_pos)] at hdiv
    have hlog_ub := log_le_rpow_div_ce hδ0 hnmin_pos
    have hnδ_ge1 : (1 : ℝ) ≤ (nmin : ℝ) ^ δ := Real.one_le_rpow hnmin_ge1 (le_of_lt hδ0)
    have hstep : (Real.log (nmin : ℝ) + c₀ * (nmin : ℝ) ^ δ) / Real.log 3 ≤
        ((1 / δ + c₀) / Real.log 3) * (nmin : ℝ) ^ δ := by
      have h1 : Real.log (nmin : ℝ) + c₀ * (nmin : ℝ) ^ δ ≤ (1 / δ + c₀) * (nmin : ℝ) ^ δ := by
        have hrew : (nmin : ℝ) ^ δ / δ = (1 / δ) * (nmin : ℝ) ^ δ := by ring
        linarith
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hlog3_pos)
      rwa [mul_div_right_comm] at h2
    dsimp only [L_c]; linarith
  have hk_ub : (k : ℝ) ≤ A * L_c ^ d * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le d
    rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ δ) d, ← Real.rpow_mul (le_of_lt hnmin_pos)] at hpow
    have h2 := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ A)
    exact le_trans (le_trans hk_le_p (hcomp r hr1)) (by linarith)
  have hnmin_le_M : (nmin : ℝ) ≤ M_cap := by
    have hsplit : (nmin : ℝ) ^ ((10 : ℝ) / 143) =
        (nmin : ℝ) ^ gap * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
      rw [← Real.rpow_add hnmin_pos]; congr 1; dsimp only [gap]; ring
    have hlt1 : (nmin : ℝ) ^ gap * (nmin : ℝ) ^ (δ * (d : ℝ)) <
        (8 * A * L_c ^ d) * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
      rw [← hsplit]; linarith
    have hgap_lt := lt_of_mul_lt_mul_right hlt1 (by positivity)
    have hpow := Real.rpow_lt_rpow (by positivity) hgap_lt (by positivity : 0 < 1 / gap)
    rw [← Real.rpow_mul (le_of_lt hnmin_pos),
        show gap * (1 / gap) = 1 by field_simp [ne_of_gt hgap_pos], Real.rpow_one] at hpow
    exact le_of_lt hpow
  have hk_le_cap : (k : ℝ) ≤ A * (L_c * M_cap ^ δ) ^ d := by
    have h1 : (nmin : ℝ) ^ δ ≤ M_cap ^ δ := Real.rpow_le_rpow (le_of_lt hnmin_pos) hnmin_le_M (le_of_lt hδ0)
    have h2 : (r : ℝ) ≤ L_c * M_cap ^ δ := le_trans hr_le (mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos))
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg r) h2 d
    have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ A)
    exact le_trans (le_trans hk_le_p (hcomp r hr1)) h4
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (A * (L_c * M_cap ^ δ) ^ d)
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

end MasterComplexityAmplitude

/-!
## 3. Concrete Unconditional `False` Regimes (Zero-CF & 1-Step `Log23CF` Farey)
-/

section ConcreteComplexityFalse

/-- **Concrete Zero-CF `False` 1 (Linear Complexity `p_C(r) ≤ 10 * r` at QUADRATIC Amplitude `n_max ≤ 2 * n_min ^ 2`)**:
NO primitive nontrivial odd Syracuse cycle (arbitrary wave count `m`) has quadratic amplitude `n_max ≤ 2 * n_min ^ 2`
and linear factor complexity `p_C(r) ≤ 10 * r`! -/
theorem no_nontrivial_cycle_linear_complexity_quad_amp {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : syrCycleMax n₀ k ≤ 2 * (syrCycleMin n₀ k) ^ 2)
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ 10 * r) : False := by
  have hk2966 : 2966 ≤ k := syracuse_cycle_k_ge_2966_ce hn hodd hk hcyc
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_10r : k ≤ 10 * r := le_trans
    (syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt)
    (hcomp r hr1)
  have h3nmin := syracuse_cycle_min_lt_rhin_sharp hn hodd hk hcyc
  -- From `2 * 3^(r-1) ≤ nmax ≤ 2 * nmin^2`, `3^(r-1) ≤ nmin^2`, so `(r - 1) * log 3 ≤ 2 * log nmin`!
  have hr_log : ((r : ℝ) - 1) * Real.log 3 ≤ 2 * Real.log (syrCycleMin n₀ k : ℝ) := by
    have h1 : 3 ^ (r - 1) ≤ (syrCycleMin n₀ k) ^ 2 := by
      have hsub := Nat.sub_le (syrCycleMax n₀ k) (syrCycleMin n₀ k)
      omega
    have h1R : (3 : ℝ) ^ (r - 1) ≤ (syrCycleMin n₀ k : ℝ) ^ (2 : ℕ) := by exact_mod_cast h1
    have hlog := Real.log_le_log (by positivity) h1R
    rw [Real.log_pow, Real.log_pow] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog; push_cast at hlog; exact hlog
  -- From `3 * nmin < 10^13 * k^(143/10)`, take `log`: `log 3 + log nmin < 13 * log 10 + (143/10) * log k`.
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hlog_rhin : Real.log 3 + Real.log (syrCycleMin n₀ k : ℝ) <
      13 * Real.log 10 + ((143 : ℝ) / 10) * Real.log (k : ℝ) := by
    have hlog := Real.log_lt_log (by positivity) h3nmin
    rw [Real.log_mul (by norm_num) (ne_of_gt hnmin_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hk_pos] at hlog
    push_cast at hlog; exact hlog
  -- Combine: `k * (log 3 / 10) ≤ r * log 3 ≤ 2 * log nmin + log 3 < 26 * log 10 - log 3 + 28.6 * log k`!
  -- Linearize `log k ≤ k / 2966 + log 2966 - 1` (`log 2966 < 2 * log 2 + 6 * log 3 + 50/2916 < 8.00`):
  have hlog2966 : Real.log (2966 : ℝ) < 8 := by
    have hsplit : Real.log (2966 : ℝ) = Real.log 2916 + Real.log ((2966 : ℝ) / 2916) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2916 : Real.log (2916 : ℝ) = 2 * Real.log 2 + 6 * Real.log 3 := by
      rw [show (2916 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (6 : ℕ) by norm_num,
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; ring
    have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2966 : ℝ) / 2916)
    linarith [log2_lt_693148_ce, log3_lt_1098613_ce]
  have hlogk : Real.log (k : ℝ) ≤ (k : ℝ) / 2966 + Real.log 2966 - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hk_pos (by norm_num : (0 : ℝ) < 2966))
    rw [Real.log_div (ne_of_gt hk_pos) (by norm_num)] at h
    linarith
  have hk_le_10rR : (k : ℝ) ≤ 10 * (r : ℝ) := by exact_mod_cast hk_le_10r
  have hk2966R : (2966 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2966
  have h3gt := log3_gt_1098612_ce
  have h10lt := log_ten_lt_ce
  have hkr : (k : ℝ) * Real.log 3 ≤ 10 * (r : ℝ) * Real.log 3 := by
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    nlinarith
  have h10r : 10 * (r : ℝ) * Real.log 3 < 260 * Real.log 10 + 286 * Real.log (k : ℝ) := by
    nlinarith only [hr_log, hlog_rhin, h3gt]
  nlinarith only [hkr, h10r, hlogk, hlog2966, hk2966R, h3gt, h10lt]

/-- **Concrete Zero-CF `False` 2 (Linear Complexity `p_C(r) ≤ r` at STRETCHED-EXPONENTIAL Amplitude
`n_max ≤ n_min * exp(n_min ^ (1 / 25))`)**:
NO primitive nontrivial odd Syracuse cycle has linear factor complexity `p_C(r) ≤ r` even at
stretched-exponential amplitude `n_max ≤ n_min * exp(n_min ^ (1 / 25))`! -/
theorem no_nontrivial_cycle_linear_stretched_exp {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : (syrCycleMax n₀ k : ℝ) ≤
      (syrCycleMin n₀ k : ℝ) * Real.exp ((syrCycleMin n₀ k : ℝ) ^ ((1 : ℝ) / 25)))
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ r) : False := by
  have hk2966 : 2966 ≤ k := syracuse_cycle_k_ge_2966_ce hn hodd hk hcyc
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_r : k ≤ r := le_trans
    (syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt)
    (hcomp r hr1)
  have h3nmin := syracuse_cycle_min_lt_rhin_sharp hn hodd hk hcyc
  set nmin := syrCycleMin n₀ k
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by
    have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; exact_mod_cast (show 1 ≤ nmin by omega)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- `r - 1 ≤ (log nmin + nmin^(1/25)) / log 3`:
  have hr_ub : ((r : ℝ) - 1) * Real.log 3 ≤ Real.log (nmin : ℝ) + (nmin : ℝ) ^ ((1 : ℝ) / 25) := by
    have h1 : 3 ^ (r - 1) ≤ syrCycleMax n₀ k := by have := Nat.sub_le (syrCycleMax n₀ k) nmin; omega
    have h1R : (3 : ℝ) ^ (r - 1) ≤ (nmin : ℝ) * Real.exp ((nmin : ℝ) ^ ((1 : ℝ) / 25)) :=
      le_trans (by exact_mod_cast h1) hamp
    have hlog := Real.log_le_log (by positivity) h1R
    rw [Real.log_pow, Real.log_mul (ne_of_gt hnmin_pos) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rwa [hr1_cast] at hlog
  -- From `k ≥ 2966` and `k ≤ r`, `r ≥ 2966`, so `log nmin + nmin^(1/25) ≥ 2965 * log 3 > 3257`!
  -- Meanwhile `log nmin ≤ 25 * nmin^(1/25)` (since `log x ≤ x^(1/25) / (1/25)`), so `26 * nmin^(1/25) > 3257 ⇒ nmin^(1/25) > 125`!
  have hlog_nmin : Real.log (nmin : ℝ) ≤ 25 * (nmin : ℝ) ^ ((1 : ℝ) / 25) := by
    have h := log_le_rpow_div_ce (α := (1 : ℝ) / 25) (x := (nmin : ℝ)) (by norm_num) hnmin_pos
    linarith
  have hk2966R : (2966 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2966
  have hkrR : (k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hk_le_r
  have hn25_gt : (125 : ℝ) < (nmin : ℝ) ^ ((1 : ℝ) / 25) := by
    have h3gt := log3_gt_1098612_ce
    nlinarith only [hr_ub, hlog_nmin, hk2966R, hkrR, h3gt]
  -- Now compare `k > (1/8) * nmin^(10/143)` with `k ≤ r ≤ (26 / log 3) * nmin^(1/25) + 1 < 25 * nmin^(1/25)`!
  have hpoly := syracuse_cycle_period_poly_lower hn hodd hk hcyc
  have hk_lt_25 : (k : ℝ) < 25 * (nmin : ℝ) ^ ((1 : ℝ) / 25) := by
    have h3gt := log3_gt_1098612_ce
    nlinarith only [hr_ub, hlog_nmin, hkrR, hn25_gt, h3gt]
  -- So `(nmin : ℝ) ^ (10/143 - 1/25) = (nmin : ℝ) ^ (107/3575) < 200`!
  -- Check: `(nmin^(1/25)) ^ (107/143) > 125 ^ (107/143)` vs `200`: raise both to `143`: `125^107` vs `200^143`!
  -- Wait: `125^(107/143) = 37.06 < 200`! That's because `25 * nmin^(1/25)` was too loose for `log nmin`!
  -- Tighter: `log nmin ≤ 100 * nmin^(1/100)` — even simpler: at `nmin^(1/25) = 125`, `nmin = 125^25 ≈ 10^52.4`,
  -- so `log nmin ≈ 120.7` (LESS than `nmin^(1/25) = 125`!!)!
  -- Prove `log nmin ≤ nmin^(1/25)` for ALL `nmin^(1/25) ≥ 125`:
  -- Let `t = nmin^(1/25) > 125`. Then `log nmin = 25 * log t ≤ 25 * (t / 125 + log 125 - 1) < t / 5 + 25 * (7 * log 2 - 1) < t / 5 + 97 < t`!
  set t : ℝ := (nmin : ℝ) ^ ((1 : ℝ) / 25)
  have ht_pos : 0 < t := by positivity
  have hlog_nmin_tight : Real.log (nmin : ℝ) < t := by
    have h25 : Real.log (nmin : ℝ) = 25 * Real.log t := by
      dsimp only [t]; rw [Real.log_rpow hnmin_pos]; ring
    have hlogt : Real.log t ≤ t / 125 + Real.log 125 - 1 := by
      have h := Real.log_le_sub_one_of_pos (div_pos ht_pos (by norm_num : (0 : ℝ) < 125))
      rw [Real.log_div (ne_of_gt ht_pos) (by norm_num)] at h; linarith
    have h125 : Real.log (125 : ℝ) < 7 * Real.log 2 := by
      have hpow : (125 : ℝ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have h := Real.log_lt_log (by norm_num) hpow
      rw [Real.log_pow] at h; push_cast at h; exact h
    have h2 := log2_lt_693148_ce
    nlinarith only [h25, hlogt, h125, hn25_gt, h2]
  -- Now `2 * t > 2965 * log 3 > 3257 ⇒ t > 1628`!
  have ht_gt_1628 : (1628 : ℝ) < t := by
    have h3gt := log3_gt_1098612_ce
    nlinarith only [hr_ub, hlog_nmin_tight, hk2966R, hkrR, h3gt]
  -- And `k ≤ r ≤ (2 * t) / log 3 + 1 < 2 * t`!
  have hk_lt_2t : (k : ℝ) < 2 * t := by
    have h3gt := log3_gt_1098612_ce
    nlinarith only [hr_ub, hlog_nmin_tight, hkrR, ht_gt_1628, h3gt]
  -- Combine with `(1/8) * t^(250/143) = (1/8) * nmin^(10/143) < k < 2 * t` ⇒ `t^(107/143) < 16`!
  -- Check `1628 ^ 107 > 16 ^ 143` (since `1628 > 2^10 = 1024`, `1024^107 = 2^1070 > 2^572 = 16^143`!!)!
  have ht_rpow : t ^ ((107 : ℝ) / 143) < 16 := by
    have htn : (nmin : ℝ) ^ ((10 : ℝ) / 143) = t ^ ((107 : ℝ) / 143) * t := by
      dsimp only [t]
      conv_rhs => rw [← Real.rpow_mul (le_of_lt hnmin_pos), ← Real.rpow_add hnmin_pos]
      congr 1; norm_num
    have h1 : t ^ ((107 : ℝ) / 143) * t < 16 * t := by
      rw [← htn]; linarith only [hpoly, hk_lt_2t]
    exact lt_of_mul_lt_mul_right h1 (le_of_lt ht_pos)
  have h1024_lt : (2 : ℝ) ^ (10 : ℕ) < t := by norm_num; linarith only [ht_gt_1628]
  have hpow143 := pow_lt_pow_left₀ ht_rpow (by positivity) (by norm_num : 143 ≠ 0)
  rw [← Real.rpow_natCast (t ^ ((107 : ℝ) / 143)) 143, ← Real.rpow_mul (le_of_lt ht_pos),
      show ((107 : ℝ) / 143) * (143 : ℕ) = ((107 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hpow143
  have hbig : (16 : ℝ) ^ (143 : ℕ) < t ^ (107 : ℕ) := by
    calc
      (16 : ℝ) ^ (143 : ℕ) = ((2 : ℝ) ^ (4 : ℕ)) ^ (143 : ℕ) := by norm_num
      _ ≤ ((2 : ℝ) ^ (10 : ℕ)) ^ (107 : ℕ) := by
          -- Avoid `Nat.pow` > 256: `((2^4)^143) = (2^4)^107 * (2^4)^36 < (2^10)^107` via `(2^4)^36 = (2^6)^24 < (2^6)^107`!
          have h1 : ((2 : ℝ) ^ (4 : ℕ)) ^ (143 : ℕ) =
              ((2 : ℝ) ^ (4 : ℕ)) ^ (107 : ℕ) * ((2 : ℝ) ^ (4 : ℕ)) ^ (36 : ℕ) := by
            rw [← pow_add]
          have h2 : ((2 : ℝ) ^ (10 : ℕ)) ^ (107 : ℕ) =
              ((2 : ℝ) ^ (4 : ℕ)) ^ (107 : ℕ) * ((2 : ℝ) ^ (6 : ℕ)) ^ (107 : ℕ) := by
            rw [← mul_pow]; congr 1; norm_num
          rw [h1, h2]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc
            ((2 : ℝ) ^ (4 : ℕ)) ^ (36 : ℕ) = (2 : ℝ) ^ (144 : ℕ) := by rw [← pow_mul]
            _ = ((2 : ℝ) ^ (6 : ℕ)) ^ (24 : ℕ) := by rw [← pow_mul]
            _ ≤ ((2 : ℝ) ^ (6 : ℕ)) ^ (107 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ < t ^ (107 : ℕ) := pow_lt_pow_left₀ h1024_lt (by positivity) (by norm_num)
  linarith

/-- **Concrete 1-Step CF `False` 3 (Quadratic / Morphic Complexity `p_C(r) ≤ r ^ 2` at Amplitude `n_max ≤ 1000 * n_min`)**:
NO primitive nontrivial odd Syracuse cycle (arbitrary wave count `m`) has `n_max ≤ 1000 * n_min`
and quadratic factor complexity `p_C(r) ≤ r ^ 2`! -/
theorem no_nontrivial_cycle_quad_complexity_const_amp_1000 {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : syrCycleMax n₀ k ≤ 1000 * syrCycleMin n₀ k)
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ r ^ 2) : False := by
  have hk2966 : 2966 ≤ k := syracuse_cycle_k_ge_2966_ce hn hodd hk hcyc
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_r2 : k ≤ r ^ 2 := le_trans
    (syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt)
    (hcomp r hr1)
  -- Step 1: `k ≥ 2966 ⇒ r ≥ 55 ⇒ 2 * 3^54 ≤ 1000 * n_min ⇒ n_min ≥ 10^12 ⇒ k ≥ 10,781,274`!
  have hr55 : 55 ≤ r := by nlinarith
  have hnmin_1e12 : (10 : ℝ) ^ (12 : ℕ) ≤ (syrCycleMin n₀ k : ℝ) := by
    have h3_54 : 2 * 3 ^ 54 ≤ 1000 * syrCycleMin n₀ k := by
      have h1 : 3 ^ 54 ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := Nat.sub_le (syrCycleMax n₀ k) (syrCycleMin n₀ k)
      omega
    have hnum : 1000 * 10 ^ 12 ≤ 2 * 3 ^ 54 := by norm_num
    have hnat : 10 ^ 12 ≤ syrCycleMin n₀ k := by omega
    exact_mod_cast hnat
  have hk_big : 10781274 ≤ k := syracuse_cycle_k_ge_10781274_of_min_ge hn hodd hk hcyc hnmin_1e12
  -- Step 2: Contradict `k ≥ 10,781,274` with `RhinLog23` (`r ≥ 3284` ⇒ `nmin ≥ 3^3283 / 500`, contradicting `3 nmin < 10^13 k^(14.3)`!)
  have h3nmin := syracuse_cycle_min_lt_rhin_sharp hn hodd hk hcyc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hr_log : ((r : ℝ) - 1) * Real.log 3 ≤ Real.log 500 + Real.log (syrCycleMin n₀ k : ℝ) := by
    have h1 : 2 * 3 ^ (r - 1) ≤ 1000 * syrCycleMin n₀ k := by
      have := Nat.sub_le (syrCycleMax n₀ k) (syrCycleMin n₀ k); omega
    have h2 : (3 : ℝ) ^ (r - 1) ≤ 500 * (syrCycleMin n₀ k : ℝ) := by
      have : 3 ^ (r - 1) ≤ 500 * syrCycleMin n₀ k := by omega
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hnmin_pos)] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rwa [hr1_cast] at hlog
  have hlog_rhin : Real.log 3 + Real.log (syrCycleMin n₀ k : ℝ) <
      13 * Real.log 10 + ((143 : ℝ) / 10) * Real.log (k : ℝ) := by
    have hlog := Real.log_lt_log (by positivity) h3nmin
    rw [Real.log_mul (by norm_num) (ne_of_gt hnmin_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hk_pos] at hlog
    push_cast at hlog; exact hlog
  have hlogk_r : Real.log (k : ℝ) ≤ 2 * Real.log (r : ℝ) := by
    have h1 : (k : ℝ) ≤ (r : ℝ) ^ (2 : ℕ) := by exact_mod_cast hk_le_r2
    have h2 := Real.log_le_log hk_pos h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  -- From `k ≥ 10,781,274` and `k ≤ r^2`, we have `r ≥ 3284`!
  have hr3284 : (3284 : ℝ) ≤ (r : ℝ) := by
    have : 3284 ≤ r := by nlinarith
    exact_mod_cast this
  -- Linearize `log r ≤ r / 3284 + log 3284 - 1` (`3284 < 2^12 = 4096`, so `log 3284 < 12 * log 2 < 8.32`)!
  have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) / 3284 + 12 * Real.log 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (r : ℝ)) (by norm_num : (0 : ℝ) < 3284))
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have h3284 : Real.log (3284 : ℝ) < 12 * Real.log 2 := by
      have hp : (3284 : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by norm_num
      have hl := Real.log_lt_log (by norm_num) hp
      rw [Real.log_pow] at hl; push_cast at hl; exact hl
    linarith
  have hlog500 : Real.log (500 : ℝ) < 9 * Real.log 2 := by
    have hp : (500 : ℝ) < (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by norm_num) hp
    rw [Real.log_pow] at hl; push_cast at hl; exact hl
  have h2lt := log2_lt_693148_ce
  have h3gt := log3_gt_1098612_ce
  have h10lt := log_ten_lt_ce
  nlinarith only [hr_log, hlog_rhin, hlogk_r, hlogr, hlog500, hr3284, h2lt, h3gt, h10lt]

/-- **Concrete 1-Step CF `False` 4 (Quadratic Complexity `p_C(r) ≤ r ^ 2` at QUADRATIC Amplitude `n_max ≤ 2 * n_min ^ 2`)**:
NO primitive nontrivial odd Syracuse cycle (arbitrary wave count `m`) has quadratic amplitude `n_max ≤ 2 * n_min ^ 2`
and quadratic factor complexity `p_C(r) ≤ r ^ 2`! -/
theorem no_nontrivial_cycle_quad_complexity_quad_amp {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : syrCycleMax n₀ k ≤ 2 * (syrCycleMin n₀ k) ^ 2)
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ r ^ 2) : False := by
  have hk2966 : 2966 ≤ k := syracuse_cycle_k_ge_2966_ce hn hodd hk hcyc
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_r2 : k ≤ r ^ 2 := le_trans
    (syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt)
    (hcomp r hr1)
  -- Step 1: `k ≥ 2966 ⇒ r ≥ 55 ⇒ 3^54 ≤ n_min^2 ⇒ n_min ≥ 3^27 = 7.625e12 ≥ 10^12 ⇒ k ≥ 10,781,274`!
  have hr55 : 55 ≤ r := by nlinarith
  have hnmin_1e12 : (10 : ℝ) ^ (12 : ℕ) ≤ (syrCycleMin n₀ k : ℝ) := by
    have h3_54 : 3 ^ 54 ≤ (syrCycleMin n₀ k) ^ 2 := by
      have h1 : 3 ^ 54 ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := Nat.sub_le (syrCycleMax n₀ k) (syrCycleMin n₀ k)
      omega
    have hsq : (10 ^ 12) ^ 2 ≤ 3 ^ 54 := by norm_num
    have hnat : 10 ^ 12 ≤ syrCycleMin n₀ k := by nlinarith
    exact_mod_cast hnat
  have hk_big : 10781274 ≤ k := syracuse_cycle_k_ge_10781274_of_min_ge hn hodd hk hcyc hnmin_1e12
  -- Step 2: `r ≥ 3284` vs `((r - 1) * log 3) ≤ 2 * log n_min < 26 * log 10 + 57.2 * log r`!
  have h3nmin := syracuse_cycle_min_lt_rhin_sharp hn hodd hk hcyc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hr_log : ((r : ℝ) - 1) * Real.log 3 ≤ 2 * Real.log (syrCycleMin n₀ k : ℝ) := by
    have h1 : 3 ^ (r - 1) ≤ (syrCycleMin n₀ k) ^ 2 := by
      have := Nat.sub_le (syrCycleMax n₀ k) (syrCycleMin n₀ k); omega
    have h1R : (3 : ℝ) ^ (r - 1) ≤ (syrCycleMin n₀ k : ℝ) ^ (2 : ℕ) := by exact_mod_cast h1
    have hlog := Real.log_le_log (by positivity) h1R
    rw [Real.log_pow, Real.log_pow] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog; push_cast at hlog; exact hlog
  have hlog_rhin : Real.log 3 + Real.log (syrCycleMin n₀ k : ℝ) <
      13 * Real.log 10 + ((143 : ℝ) / 10) * Real.log (k : ℝ) := by
    have hlog := Real.log_lt_log (by positivity) h3nmin
    rw [Real.log_mul (by norm_num) (ne_of_gt hnmin_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hk_pos] at hlog
    push_cast at hlog; exact hlog
  have hlogk_r : Real.log (k : ℝ) ≤ 2 * Real.log (r : ℝ) := by
    have h1 : (k : ℝ) ≤ (r : ℝ) ^ (2 : ℕ) := by exact_mod_cast hk_le_r2
    have h2 := Real.log_le_log hk_pos h1
    rw [Real.log_pow] at h2; push_cast at h2; exact h2
  have hr3284 : (3284 : ℝ) ≤ (r : ℝ) := by
    have : 3284 ≤ r := by nlinarith
    exact_mod_cast this
  have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) / 3284 + 12 * Real.log 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (r : ℝ)) (by norm_num : (0 : ℝ) < 3284))
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have h3284 : Real.log (3284 : ℝ) < 12 * Real.log 2 := by
      have hp : (3284 : ℝ) < (2 : ℝ) ^ (12 : ℕ) := by norm_num
      have hl := Real.log_lt_log (by norm_num) hp
      rw [Real.log_pow] at hl; push_cast at hl; exact hl
    linarith
  have h2lt := log2_lt_693148_ce
  have h3gt := log3_gt_1098612_ce
  have h10lt := log_ten_lt_ce
  nlinarith only [hr_log, hlog_rhin, hlogk_r, hlogr, hr3284, h2lt, h3gt, h10lt]

/-- **Concrete 1-Step CF `False` 5 (ALL `d`-Defect Sturmian Cycles for `d ≤ 50`, Amplitude up to `2 ^ 51`!)**:
NO primitive nontrivial odd Syracuse cycle (arbitrary wave count `m`) with `d ≤ 50`,
`syrCycleMax n₀ k ≤ 2 ^ (d + 1) * syrCycleMin n₀ k`, and `p_C(r) ≤ (d + 1) * r + 1` exists! -/
theorem no_nontrivial_cycle_defect_sturmian_le_50 {n₀ k d : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hd : d ≤ 50)
    (hamp : syrCycleMax n₀ k ≤ 2 ^ (d + 1) * syrCycleMin n₀ k)
    (hcomp : ∀ r : ℕ, 1 ≤ r → syrCycleValFactorCount n₀ k r ≤ (d + 1) * r + 1) : False := by
  have hk2966 : 2966 ≤ k := syracuse_cycle_k_ge_2966_ce hn hodd hk hcyc
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hk_le_dr : k ≤ 51 * r + 1 := by
    have h1 := syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hlt
    have h2 := hcomp r hr1
    nlinarith
  -- Step 1: `k ≥ 2966 ⇒ r ≥ 59 ⇒ 2 * 3^58 ≤ 2^51 * n_min ⇒ n_min ≥ 3^58 / 2^50 = 4.18e12 ≥ 10^12 ⇒ k ≥ 10,781,274`!
  have hr59 : 59 ≤ r := by omega
  have hamp51 : syrCycleMax n₀ k ≤ 2 ^ 51 * syrCycleMin n₀ k := by
    have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show d + 1 ≤ 51 by omega)
    exact le_trans hamp (Nat.mul_le_mul_right _ hpow)
  have hnmin_1e12 : (10 : ℝ) ^ (12 : ℕ) ≤ (syrCycleMin n₀ k : ℝ) := by
    have h3_58 : 2 * 3 ^ 58 ≤ 2 ^ 51 * syrCycleMin n₀ k := by
      have h1 : 3 ^ 58 ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := Nat.sub_le (syrCycleMax n₀ k) (syrCycleMin n₀ k)
      omega
    have hnum : 2 ^ 51 * 10 ^ 12 ≤ 2 * 3 ^ 58 := by norm_num
    have hnat : 10 ^ 12 ≤ syrCycleMin n₀ k := by omega
    exact_mod_cast hnat
  have hk_big : 10781274 ≤ k := syracuse_cycle_k_ge_10781274_of_min_ge hn hodd hk hcyc hnmin_1e12
  -- Step 2: `k ≥ 10,781,274 ⇒ r ≥ 211,397`, contradicting `RhinLog23` (`(r - 1) * log 3 ≤ 50 * log 2 + log n_min < ...`)!
  have hr_big : (211397 : ℝ) ≤ (r : ℝ) := by
    have : 211397 ≤ r := by omega
    exact_mod_cast this
  have h3nmin := syracuse_cycle_min_lt_rhin_sharp hn hodd hk hcyc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hr_log : ((r : ℝ) - 1) * Real.log 3 ≤ 50 * Real.log 2 + Real.log (syrCycleMin n₀ k : ℝ) := by
    have h1 : 3 ^ (r - 1) ≤ 2 ^ 50 * syrCycleMin n₀ k := by
      have := Nat.sub_le (syrCycleMax n₀ k) (syrCycleMin n₀ k); omega
    have h1R : (3 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (50 : ℕ) * (syrCycleMin n₀ k : ℝ) := by exact_mod_cast h1
    have hlog := Real.log_le_log (by positivity) h1R
    rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hnmin_pos), Real.log_pow] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog; push_cast at hlog; exact hlog
  have hlog_rhin : Real.log 3 + Real.log (syrCycleMin n₀ k : ℝ) <
      13 * Real.log 10 + ((143 : ℝ) / 10) * Real.log (k : ℝ) := by
    have hlog := Real.log_lt_log (by positivity) h3nmin
    rw [Real.log_mul (by norm_num) (ne_of_gt hnmin_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hk_pos] at hlog
    push_cast at hlog; exact hlog
  have hlogk_ub : Real.log (k : ℝ) ≤ Real.log 52 + Real.log (r : ℝ) := by
    have h1 : (k : ℝ) ≤ 52 * (r : ℝ) := by
      have : k ≤ 52 * r := by omega
      exact_mod_cast this
    have h2 := Real.log_le_log hk_pos h1
    rwa [Real.log_mul (by norm_num) (by positivity)] at h2
  have hlogr : Real.log (r : ℝ) ≤ (r : ℝ) / 211397 + 18 * Real.log 2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (r : ℝ)) (by norm_num : (0 : ℝ) < 211397))
    rw [Real.log_div (by positivity) (by norm_num)] at h
    have h211 : Real.log (211397 : ℝ) < 18 * Real.log 2 := by
      have hp : (211397 : ℝ) < (2 : ℝ) ^ (18 : ℕ) := by norm_num
      have hl := Real.log_lt_log (by norm_num) hp
      rw [Real.log_pow] at hl; push_cast at hl; exact hl
    linarith
  have hlog52 : Real.log (52 : ℝ) < 6 * Real.log 2 := by
    have hp : (52 : ℝ) < (2 : ℝ) ^ (6 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by norm_num) hp
    rw [Real.log_pow] at hl; push_cast at hl; exact hl
  have h2lt := log2_lt_693148_ce
  have h3gt := log3_gt_1098612_ce
  have h10lt := log_ten_lt_ce
  nlinarith only [hr_log, hlog_rhin, hlogk_ub, hlogr, hlog52, hr_big, h2lt, h3gt, h10lt]

end ConcreteComplexityFalse

/-!
## 4. The 4-Line Exact `3`-Adic Jensen Shannon-Entropy & Order-1 Markov-Entropy Engine
-/

section Exact3AdicEntropyEngine

/-- The finite alphabet `A ⊆ ℕ` of valuations appearing along a `k`-step Syracuse cycle. -/
def syrCycleValAlphabet (n₀ k : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun j => syracuseVal (syracuseIter j n₀))

/-- Empirical frequency `p_a = #{j < k | a_j = a} / k` of valuation `a` along a `k`-step cycle. -/
noncomputable def syrCycleValFreq (n₀ k a : ℕ) : ℝ :=
  (((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)).card : ℝ) / (k : ℝ)

/-- Exact empirical Shannon entropy `H_emp(C) = -∑_{a ∈ A} p_a * log p_a` of a `k`-step Syracuse cycle. -/
noncomputable def syrCycleEmpEntropy (n₀ k : ℕ) : ℝ :=
  -∑ a ∈ syrCycleValAlphabet n₀ k, syrCycleValFreq n₀ k a * Real.log (syrCycleValFreq n₀ k a)

/-- Product weight `Q(w) = ∏_{t < r} q(w_t)` of a valuation word `w : List ℕ` (length `r`). -/
private def wordProdWeight (q : ℕ → ℝ) (w : List ℕ) : ℝ :=
  (w.map q).prod

/-- Exact finite sum of `wordProdWeight q` over all length-`r` words in `A`: equals `(∑_{a ∈ A} q a) ^ r`! -/
private theorem sum_wordProdWeight_le_pow {A : Finset ℕ} {q : ℕ → ℝ}
    (hq_nn : ∀ a ∈ A, 0 ≤ q a) (r : ℕ) :
    ∀ F : Finset (List ℕ), (∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, a ∈ A) →
      ∑ w ∈ F, wordProdWeight q w ≤ (∑ a ∈ A, q a) ^ r := by
  induction r with
  | zero =>
    intro F hF
    have hsub : F ⊆ {[]} := by
      intro w hw
      simp only [Finset.mem_singleton]
      exact List.eq_nil_of_length_eq_zero (hF w hw).1
    have hnn : ∀ w ∈ ({[]} : Finset (List ℕ)), 0 ≤ wordProdWeight q w := by
      intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; simp [wordProdWeight]
    calc
      ∑ w ∈ F, wordProdWeight q w ≤ ∑ w ∈ ({[]} : Finset (List ℕ)), wordProdWeight q w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => hnn w hw
      _ = 1 := by simp [wordProdWeight]
      _ = (∑ a ∈ A, q a) ^ 0 := by simp
  | succ r ih =>
    intro F hF
    -- Partition `F` by head symbol `a ∈ A`:
    have hF_nn : ∀ w ∈ F, 0 ≤ wordProdWeight q w := by
      intro w hw
      unfold wordProdWeight
      exact List.prod_nonneg (fun x hx => by
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact hq_nn a ((hF w hw).2 a ha))
    -- Group `F` by `w.head? = some a`:
    have hpart : ∑ w ∈ F, wordProdWeight q w =
        ∑ a ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some a), wordProdWeight q w := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hw
          cases w with
          | nil => have := (hF [] hw).1; simp at this
          | cons a tl =>
            refine ⟨a, (hF (a :: tl) hw).2 a (by simp), hw, by simp⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hwa hwb
        have ha := (Finset.mem_filter.mp hwa).2
        have hb := (Finset.mem_filter.mp hwb).2
        rw [ha] at hb; exact hab (Option.some.inj hb)
    rw [hpart, pow_succ']
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    let Fa : Finset (List ℕ) := (F.filter (fun w => w.head? = some a)).image List.tail
    have htail_inj : Set.InjOn List.tail ((F.filter (fun w => w.head? = some a)) : Set (List ℕ)) := by
      intro w₁ hw₁ w₂ hw₂ htl
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      cases w₁ with
      | nil => simp at h1
      | cons a₁ t₁ =>
        cases w₂ with
        | nil => simp at h2
        | cons a₂ t₂ =>
          simp only [List.head?_cons, Option.some.injEq] at h1 h2
          simp only [List.tail_cons] at htl
          rw [h1, h2, htl]
    have hsum_eq : ∑ w ∈ F.filter (fun w => w.head? = some a), wordProdWeight q w =
        q a * ∑ t ∈ Fa, wordProdWeight q t := by
      rw [Finset.mul_sum]
      dsimp only [Fa]
      rw [Finset.sum_image htail_inj]
      apply Finset.sum_congr rfl
      intro w hw
      have hh := (Finset.mem_filter.mp hw).2
      cases w with
      | nil => simp at hh
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        simp [wordProdWeight]
    rw [hsum_eq]
    apply mul_le_mul_of_nonneg_left _ (hq_nn a ha)
    apply ih Fa
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
    have hwF := (Finset.mem_filter.mp hw).1
    have hh := (Finset.mem_filter.mp hw).2
    cases w with
    | nil => simp at hh
    | cons hd tl =>
      have hlen := (hF (hd :: tl) hwF).1
      refine ⟨by simpa using hlen, fun b hb => (hF (hd :: tl) hwF).2 b (List.mem_cons_of_mem hd hb)⟩

/-- Cyclic shift invariance on `Finset.range k`: `∑ j < k, g ((j + t) % k) = ∑ i < k, g i`. -/
private theorem sum_range_add_mod_eq {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range k, g ((j + t) % k) = ∑ i ∈ Finset.range k, g i := by
  have hbij : Finset.sum (Finset.range k) (fun j => g ((j + t) % k)) =
      Finset.sum (Finset.range k) g := by
    refine Finset.sum_nbij (fun j => (j + t) % k) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hk)
    · intro a ha b hb hab
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      have hmod : Nat.ModEq k a b := Nat.ModEq.add_right_cancel' t hab
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
    · intro y hy
      have hy' := Finset.mem_range.mp hy
      let j := (y + (k - t % k)) % k
      refine ⟨j, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
      dsimp only [j]
      rw [Nat.mod_add_mod, add_assoc]
      have hdiv := Nat.div_add_mod t k
      have hlt : t % k < k := Nat.mod_lt t hk
      have heq : k - t % k + t = k * (t / k + 1) := by rw [mul_add, mul_one]; omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy']
  exact hbij

/-- **Theorem 4.1 (The 4-Line Exact `3`-Adic Jensen Cross-Entropy Inequality — Zero Ergodic Theory!)**:
for ANY primitive nontrivial odd Syracuse `k`-cycle, ANY `r ≥ 1` with `n_max - n_min < 2 * 3 ^ r`,
and ANY sub-probability weight `q : ℕ → ℝ` (`0 ≤ q a`, `∑_{a ∈ A} q a ≤ 1`, `∀ j < k, 0 < q (a_j)`):
`Real.log k ≤ r * (-(1 / k) * ∑ j ∈ range k, Real.log (q (a_j)))`! -/
theorem syracuse_cycle_log_k_le_r_mul_cross_entropy {n₀ k r : ℕ} {q : ℕ → ℝ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hspan : syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r)
    (hq_pos : ∀ j < k, 0 < q (syracuseVal (syracuseIter j n₀)))
    (hq_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, q a ≤ 1) :
    Real.log (k : ℝ) ≤
      (r : ℝ) * (-((1 : ℝ) / (k : ℝ)) *
        ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  -- 1. Injectivity of `j ↦ syrValWord n₀ r j` on `range k`.
  have hk_le_fc : k ≤ ((Finset.range k).image (fun j => syrValWord n₀ r j)).card :=
    syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hspan
  have hinj : Set.InjOn (fun j => syrValWord n₀ r j) (Finset.range k : Set ℕ) := by
    have hcard_eq : ((Finset.range k).image (fun j => syrValWord n₀ r j)).card = (Finset.range k).card := by
      have hle := Finset.card_image_le (s := Finset.range k) (f := fun j => syrValWord n₀ r j)
      simp only [Finset.card_range] at hle ⊢
      omega
    exact Finset.injOn_of_card_image_eq hcard_eq
  -- 2. Total weight `∑_{j < k} Q(w_j) ≤ (∑_{a ∈ A} q a) ^ r ≤ 1`.
  have hq_nn_A : ∀ a ∈ syrCycleValAlphabet n₀ k, 0 ≤ q a := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    exact le_of_lt (hq_pos j (Finset.mem_range.mp hj))
  let F := (Finset.range k).image (fun j => syrValWord n₀ r j)
  have hsum_Q_le1 : ∑ j ∈ Finset.range k, wordProdWeight q (syrValWord n₀ r j) ≤ 1 := by
    have heq : ∑ j ∈ Finset.range k, wordProdWeight q (syrValWord n₀ r j) =
        ∑ w ∈ F, wordProdWeight q w := (Finset.sum_image hinj).symm
    rw [heq]
    have hF_valid : ∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, a ∈ syrCycleValAlphabet n₀ k := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
      refine ⟨by simp [syrValWord], fun a ha => ?_⟩
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
      refine Finset.mem_image.mpr ⟨(j + i.1) % k, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
      rw [syracuseIter_mod_period_ce hcyc]
    have hpow := sum_wordProdWeight_le_pow hq_nn_A r F hF_valid
    have hsum_nn : 0 ≤ ∑ a ∈ syrCycleValAlphabet n₀ k, q a := Finset.sum_nonneg hq_nn_A
    exact le_trans hpow (pow_le_one₀ hsum_nn hq_sum)
  -- 3. Finite Jensen: `(1/k) ∑_{j < k} log Q(w_j) ≤ log(1/k) = -log k`.
  have hQ_pos : ∀ j < k, 0 < wordProdWeight q (syrValWord n₀ r j) := by
    intro j _
    unfold wordProdWeight syrValWord
    apply List.prod_pos
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    rw [← syracuseIter_mod_period_ce hcyc (j + i.1)]
    exact hq_pos _ (Nat.mod_lt _ hk)
  have hjensen := avg_log_le_log_avg hk hQ_pos
  have hlog_ub : Real.log (((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k, wordProdWeight q (syrValWord n₀ r j)) ≤
      -Real.log (k : ℝ) := by
    have h1 : ((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k, wordProdWeight q (syrValWord n₀ r j) ≤
        (1 : ℝ) / (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsum_Q_le1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
      simpa using this
    have hsum_pos : 0 < ∑ j ∈ Finset.range k, wordProdWeight q (syrValWord n₀ r j) :=
      Finset.sum_pos (fun j hj => hQ_pos j (Finset.mem_range.mp hj)) ⟨0, Finset.mem_range.mpr hk⟩
    have h2 := Real.log_le_log (by positivity) h1
    have hlog_rhs : Real.log ((1 : ℝ) / (k : ℝ)) = -Real.log (k : ℝ) := by
      rw [one_div, Real.log_inv]
    rwa [hlog_rhs] at h2
  -- 4. Cyclic double-summation: `∑_{j < k} log Q(w_j) = r * ∑_{i < k} log q(a_i)`!
  have hlog_Q : ∀ j < k, Real.log (wordProdWeight q (syrValWord n₀ r j)) =
      ∑ t ∈ Finset.range r, Real.log (q (syracuseVal (syracuseIter ((j + t) % k) n₀))) := by
    intro j _
    have hmap : ∀ l : List ℕ, (∀ a ∈ l, 0 < q a) →
        Real.log (wordProdWeight q l) = ((l.map (fun a => Real.log (q a))).sum) := by
      intro l
      induction l with
      | nil => intro _; simp [wordProdWeight]
      | cons a tl ih =>
        intro hl
        have ha : 0 < q a := hl a List.mem_cons_self
        have htl_pos : 0 < wordProdWeight q tl := by
          unfold wordProdWeight
          exact List.prod_pos fun x hx => by
            rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
            exact hl b (List.mem_cons_of_mem a hb)
        rw [show wordProdWeight q (a :: tl) = q a * wordProdWeight q tl by simp [wordProdWeight],
            List.map_cons, List.sum_cons, Real.log_mul (ne_of_gt ha) (ne_of_gt htl_pos)]
        congr 1
        exact ih fun b hb => hl b (List.mem_cons_of_mem a hb)
    have hl_pos : ∀ a ∈ syrValWord n₀ r j, 0 < q a := by
      intro a ha
      rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
      rw [← syracuseIter_mod_period_ce hcyc (j + i.1)]
      exact hq_pos _ (Nat.mod_lt _ hk)
    rw [hmap _ hl_pos]
    unfold syrValWord
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun t => Real.log (q (syracuseVal (syracuseIter (j + t) n₀))))]
    apply Finset.sum_congr rfl
    intro t _
    rw [syracuseIter_mod_period_ce hcyc]
  have hdouble : ∑ j ∈ Finset.range k, Real.log (wordProdWeight q (syrValWord n₀ r j)) =
      (r : ℝ) * ∑ i ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter i n₀))) := by
    calc
      ∑ j ∈ Finset.range k, Real.log (wordProdWeight q (syrValWord n₀ r j))
          = ∑ j ∈ Finset.range k, ∑ t ∈ Finset.range r,
              Real.log (q (syracuseVal (syracuseIter ((j + t) % k) n₀))) :=
            Finset.sum_congr rfl fun j hj => hlog_Q j (Finset.mem_range.mp hj)
      _ = ∑ t ∈ Finset.range r, ∑ j ∈ Finset.range k,
            Real.log (q (syracuseVal (syracuseIter ((j + t) % k) n₀))) := Finset.sum_comm
      _ = ∑ _t ∈ Finset.range r, ∑ i ∈ Finset.range k,
            Real.log (q (syracuseVal (syracuseIter i n₀))) :=
            Finset.sum_congr rfl fun t _ =>
              sum_range_add_mod_eq hk (fun i => Real.log (q (syracuseVal (syracuseIter i n₀)))) t
      _ = (r : ℝ) * ∑ i ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter i n₀))) := by
            simp [Finset.sum_const]
  have hcomb : ((1 : ℝ) / (k : ℝ)) *
      ((r : ℝ) * ∑ i ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter i n₀)))) ≤ -Real.log (k : ℝ) := by
    rw [← hdouble]; exact le_trans hjensen hlog_ub
  linarith

/-- **Corollary 4.2 (Exact `3`-Adic Shannon-Entropy Law)**:
for EVERY primitive nontrivial odd Syracuse cycle and EVERY `r` with `n_max - n_min < 2 * 3 ^ r`,
`Real.log k ≤ r * syrCycleEmpEntropy n₀ k`! -/
theorem syracuse_cycle_log_k_le_r_mul_emp_entropy {n₀ k r : ℕ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hspan : syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r) :
    Real.log (k : ℝ) ≤ (r : ℝ) * syrCycleEmpEntropy n₀ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq_pos : ∀ j < k, 0 < syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀)) := by
    intro j hj
    unfold syrCycleValFreq
    apply div_pos _ hk_pos
    have hmem : j ∈ (Finset.range k).filter (fun i => syracuseVal (syracuseIter i n₀) = syracuseVal (syracuseIter j n₀)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, rfl⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hmem⟩)
  have hq_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, syrCycleValFreq n₀ k a ≤ 1 := by
    unfold syrCycleValFreq
    rw [← Finset.sum_div, div_le_one hk_pos]
    have hcard : ∑ a ∈ syrCycleValAlphabet n₀ k,
        ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)).card = k := by
      rw [← Finset.card_biUnion]
      · have heq : (syrCycleValAlphabet n₀ k).biUnion
            (fun a => (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)) =
            Finset.range k := by
          ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, syrCycleValAlphabet, Finset.mem_image]
          constructor
          · rintro ⟨_, _, hj, _⟩; exact hj
          · intro hj; exact ⟨syracuseVal (syracuseIter j n₀), ⟨j, hj, rfl⟩, hj, rfl⟩
        rw [heq, Finset.card_range]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro j hja hjb
        have ha := (Finset.mem_filter.mp hja).2
        have hb := (Finset.mem_filter.mp hjb).2
        exact hab (ha.symm.trans hb)
    exact_mod_cast le_of_eq hcard
  have hcross := syracuse_cycle_log_k_le_r_mul_cross_entropy hodd hk hcyc hprim hspan hq_pos hq_sum
  -- Show `- (1/k) ∑_{j < k} log p(a_j) = syrCycleEmpEntropy n₀ k` by grouping `range k` by fibers of `a_j`.
  have hgroup : ((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀))) =
      ∑ a ∈ syrCycleValAlphabet n₀ k, syrCycleValFreq n₀ k a * Real.log (syrCycleValFreq n₀ k a) := by
    have hpart : ∑ j ∈ Finset.range k, Real.log (syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀))) =
        ∑ a ∈ syrCycleValAlphabet n₀ k,
          (((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)).card : ℝ) *
            Real.log (syrCycleValFreq n₀ k a) := by
      have heq : (syrCycleValAlphabet n₀ k).biUnion
          (fun a => (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)) =
          Finset.range k := by
        ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, syrCycleValAlphabet, Finset.mem_image]
        constructor
        · rintro ⟨_, _, hj, _⟩; exact hj
        · intro hj; exact ⟨syracuseVal (syracuseIter j n₀), ⟨j, hj, rfl⟩, hj, rfl⟩
      conv_lhs => rw [← heq]
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro a _
        have hcongr : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a),
            Real.log (syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀))) =
            ∑ _j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a),
              Real.log (syrCycleValFreq n₀ k a) :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro j hja hjb
        exact hab ((Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2)
    rw [hpart, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    unfold syrCycleValFreq; ring
  have hrhs : (r : ℝ) * (-((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀)))) =
      (r : ℝ) * syrCycleEmpEntropy n₀ k := by
    unfold syrCycleEmpEntropy; rw [← hgroup]; ring
  rwa [hrhs] at hcross

/-- **Corollary 4.3 (Universal Entropy–Amplitude Uncertainty Principle — Unconstrained Amplitude, Arbitrary `m`)**:
for EVERY primitive nontrivial odd Syracuse cycle,
`((10 : ℝ) / 143) * Real.log (syrCycleMin n₀ k) - Real.log 8 < syrCycleEmpEntropy n₀ k * (Real.log (syrCycleMax n₀ k / 2) / Real.log 3 + 1)`! -/
theorem syracuse_cycle_entropy_amp_uncertainty {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) :
    ((10 : ℝ) / 143) * Real.log (syrCycleMin n₀ k : ℝ) - Real.log 8 <
      syrCycleEmpEntropy n₀ k * (Real.log ((syrCycleMax n₀ k : ℝ) / 2) / Real.log 3 + 1) := by
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hent := syracuse_cycle_log_k_le_r_mul_emp_entropy hodd hk hcyc hprim hlt
  have hpoly := syracuse_cycle_period_poly_lower hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hlog_poly : ((10 : ℝ) / 143) * Real.log (syrCycleMin n₀ k : ℝ) - Real.log 8 < Real.log (k : ℝ) := by
    have hlog := Real.log_lt_log (by positivity) hpoly
    rw [Real.log_mul (by norm_num) (by positivity), one_div, Real.log_inv,
        Real.log_rpow hnmin_pos] at hlog
    linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr_ub : (r : ℝ) ≤ Real.log ((syrCycleMax n₀ k : ℝ) / 2) / Real.log 3 + 1 := by
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h2 : (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) / 2 := by
      have h1R : 2 * (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog3_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hlog3_pos)] at hdiv
    linarith
  have hent_nn : 0 ≤ syrCycleEmpEntropy n₀ k := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hr_ub hent_nn
  linarith

/-- Order-1 Markov weight of a nonempty list `w = a :: tl`: `π(a) * ∏ P(w_t, w_{t+1})`. -/
private def markovTailWeight (P : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | prev, b :: tl => P prev b * markovTailWeight P b tl

private def markovWordWeight (π : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | a :: tl => π a * markovTailWeight P a tl

private theorem sum_markovTailWeight_le_one {A : Finset ℕ} {P : ℕ → ℕ → ℝ}
    (hP_nn : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ P a b)
    (hP_sum : ∀ a ∈ A, ∑ b ∈ A, P a b ≤ 1) :
    ∀ r : ℕ, ∀ prev ∈ A, ∀ F : Finset (List ℕ),
      (∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, a ∈ A) →
      ∑ w ∈ F, markovTailWeight P prev w ≤ 1 := by
  intro r
  induction r with
  | zero =>
    intro prev _ F hF
    have hsub : F ⊆ {[]} := by
      intro w hw; simp only [Finset.mem_singleton]
      exact List.eq_nil_of_length_eq_zero (hF w hw).1
    calc
      ∑ w ∈ F, markovTailWeight P prev w
          ≤ ∑ w ∈ ({[]} : Finset (List ℕ)), markovTailWeight P prev w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => by
              simp only [Finset.mem_singleton] at hw; subst hw; simp [markovTailWeight]
      _ = 1 := by simp [markovTailWeight]
  | succ r ih =>
    intro prev hprev F hF
    have hpart : ∑ w ∈ F, markovTailWeight P prev w =
        ∑ b ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some b), markovTailWeight P prev w := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hw
          cases w with
          | nil => have := (hF [] hw).1; simp at this
          | cons b tl => exact ⟨b, (hF (b :: tl) hw).2 b (by simp), hw, by simp⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro w hwa hwb
        have ha := (Finset.mem_filter.mp hwa).2
        have hb := (Finset.mem_filter.mp hwb).2
        rw [ha] at hb; exact hab (Option.some.inj hb)
    rw [hpart]
    calc
      ∑ b ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some b), markovTailWeight P prev w
          ≤ ∑ b ∈ A, P prev b := by
            apply Finset.sum_le_sum; intro b hb
            let Fb := (F.filter (fun w => w.head? = some b)).image List.tail
            have hinj : Set.InjOn List.tail ((F.filter (fun w => w.head? = some b)) : Set (List ℕ)) := by
              intro w₁ hw₁ w₂ hw₂ htl
              have h1 := (Finset.mem_filter.mp hw₁).2
              have h2 := (Finset.mem_filter.mp hw₂).2
              cases w₁ with
              | nil => simp at h1
              | cons a₁ t₁ =>
                cases w₂ with
                | nil => simp at h2
                | cons a₂ t₂ =>
                  simp only [List.head?_cons, Option.some.injEq] at h1 h2
                  simp only [List.tail_cons] at htl; rw [h1, h2, htl]
            have hrew : ∑ w ∈ F.filter (fun w => w.head? = some b), markovTailWeight P prev w =
                P prev b * ∑ t ∈ Fb, markovTailWeight P b t := by
              rw [Finset.mul_sum]; dsimp only [Fb]; rw [Finset.sum_image hinj]
              apply Finset.sum_congr rfl; intro w hw
              have hh := (Finset.mem_filter.mp hw).2
              cases w with
              | nil => simp at hh
              | cons hd tl =>
                simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
                simp [markovTailWeight]
            rw [hrew]
            have hFb_valid : ∀ t ∈ Fb, t.length = r ∧ ∀ c ∈ t, c ∈ A := by
              intro t ht
              rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
              have hwF := (Finset.mem_filter.mp hw).1
              have hh := (Finset.mem_filter.mp hw).2
              cases w with
              | nil => simp at hh
              | cons hd tl =>
                exact ⟨by simpa using (hF (hd :: tl) hwF).1,
                  fun c hc => (hF (hd :: tl) hwF).2 c (List.mem_cons_of_mem hd hc)⟩
            have hle1 := ih b hb Fb hFb_valid
            calc
              P prev b * ∑ t ∈ Fb, markovTailWeight P b t ≤ P prev b * 1 :=
                mul_le_mul_of_nonneg_left hle1 (hP_nn prev hprev b hb)
              _ = P prev b := mul_one _
      _ ≤ 1 := hP_sum prev hprev

/-- **Theorem 4.4 (Order-1 Markov Exact `3`-Adic Jensen Inequality)**:
for ANY primitive nontrivial odd Syracuse `k`-cycle, ANY `r ≥ 1` with `n_max - n_min < 2 * 3 ^ r`,
ANY initial sub-probability `π : ℕ → ℝ`, and ANY Markov sub-kernel `P : ℕ → ℕ → ℝ` (`∑_{b ∈ A} P a b ≤ 1`),
`Real.log k ≤ (-(1/k) ∑_{j < k} log π(a_j)) + (r - 1) * (-(1/k) ∑_{j < k} log P(a_j, a_{j+1}))`! -/
theorem syracuse_cycle_log_k_le_markov_cross_entropy {n₀ k r : ℕ} {π : ℕ → ℝ} {P : ℕ → ℕ → ℝ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hr1 : 1 ≤ r)
    (hspan : syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r)
    (hπ_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, 0 < π a)
    (hπ_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, π a ≤ 1)
    (hP_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, ∀ b ∈ syrCycleValAlphabet n₀ k, 0 < P a b)
    (hP_sum : ∀ a ∈ syrCycleValAlphabet n₀ k, ∑ b ∈ syrCycleValAlphabet n₀ k, P a b ≤ 1) :
    Real.log (k : ℝ) ≤
      -((1 : ℝ) / (k : ℝ)) * (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
      ((r - 1 : ℕ) : ℝ) * (-((1 : ℝ) / (k : ℝ)) *
        ∑ j ∈ Finset.range k,
          Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let A := syrCycleValAlphabet n₀ k
  have ha_mem : ∀ m : ℕ, syracuseVal (syracuseIter m n₀) ∈ A := by
    intro m
    refine Finset.mem_image.mpr ⟨m % k, Finset.mem_range.mpr (Nat.mod_lt m hk), ?_⟩
    rw [syracuseIter_mod_period_ce hcyc]
  -- 1. Injectivity of `j ↦ syrValWord n₀ r j` on `range k`.
  have hk_le_fc : k ≤ ((Finset.range k).image (fun j => syrValWord n₀ r j)).card :=
    syracuse_cycle_period_le_factorCount hodd hk hcyc hprim
      (fun _ hj => syrCycleMin_le hj) (fun _ hj => le_syrCycleMax hj) hspan
  have hinj : Set.InjOn (fun j => syrValWord n₀ r j) (Finset.range k : Set ℕ) := by
    have hcard_eq : ((Finset.range k).image (fun j => syrValWord n₀ r j)).card = (Finset.range k).card := by
      have hle := Finset.card_image_le (s := Finset.range k) (f := fun j => syrValWord n₀ r j)
      simp only [Finset.card_range] at hle ⊢; omega
    exact Finset.injOn_of_card_image_eq hcard_eq
  -- 2. Total Markov weight `∑_{j < k} markovWordWeight π P (w_j) ≤ 1`.
  let F := (Finset.range k).image (fun j => syrValWord n₀ r j)
  have hF_valid : ∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, a ∈ A := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    refine ⟨by simp [syrValWord], fun a ha => ?_⟩
    rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
    exact ha_mem (j + i.1)
  have hsum_M_le1 : ∑ j ∈ Finset.range k, markovWordWeight π P (syrValWord n₀ r j) ≤ 1 := by
    have heq : ∑ j ∈ Finset.range k, markovWordWeight π P (syrValWord n₀ r j) =
        ∑ w ∈ F, markovWordWeight π P w := (Finset.sum_image hinj).symm
    rw [heq]
    have hpart : ∑ w ∈ F, markovWordWeight π P w =
        ∑ a ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some a), markovWordWeight π P w := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hw
          cases w with
          | nil => have := (hF_valid [] hw).1; simp at this; omega
          | cons a tl => exact ⟨a, (hF_valid (a :: tl) hw).2 a (by simp), hw, by simp⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro w hwa hwb
        have ha := (Finset.mem_filter.mp hwa).2
        have hb := (Finset.mem_filter.mp hwb).2
        rw [ha] at hb; exact hab (Option.some.inj hb)
    rw [hpart]
    calc
      ∑ a ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some a), markovWordWeight π P w
          ≤ ∑ a ∈ A, π a := by
            apply Finset.sum_le_sum; intro a ha
            let Fa := (F.filter (fun w => w.head? = some a)).image List.tail
            have htl_inj : Set.InjOn List.tail ((F.filter (fun w => w.head? = some a)) : Set (List ℕ)) := by
              intro w₁ hw₁ w₂ hw₂ htl
              have h1 := (Finset.mem_filter.mp hw₁).2
              have h2 := (Finset.mem_filter.mp hw₂).2
              cases w₁ with
              | nil => simp at h1
              | cons a₁ t₁ =>
                cases w₂ with
                | nil => simp at h2
                | cons a₂ t₂ =>
                  simp only [List.head?_cons, Option.some.injEq] at h1 h2
                  simp only [List.tail_cons] at htl; rw [h1, h2, htl]
            have hrew : ∑ w ∈ F.filter (fun w => w.head? = some a), markovWordWeight π P w =
                π a * ∑ t ∈ Fa, markovTailWeight P a t := by
              rw [Finset.mul_sum]; dsimp only [Fa]; rw [Finset.sum_image htl_inj]
              apply Finset.sum_congr rfl; intro w hw
              have hh := (Finset.mem_filter.mp hw).2
              cases w with
              | nil => simp at hh
              | cons hd tl =>
                simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
                simp [markovWordWeight]
            rw [hrew]
            have hFa_valid : ∀ t ∈ Fa, t.length = r - 1 ∧ ∀ b ∈ t, b ∈ A := by
              intro t ht
              rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
              have hwF := (Finset.mem_filter.mp hw).1
              have hh := (Finset.mem_filter.mp hw).2
              cases w with
              | nil => simp at hh
              | cons hd tl =>
                have hlen := (hF_valid (hd :: tl) hwF).1
                exact ⟨by simp [List.tail_cons] at hlen ⊢; omega, fun b hb => (hF_valid (hd :: tl) hwF).2 b (List.mem_cons_of_mem hd hb)⟩
            have hle1 := sum_markovTailWeight_le_one
              (fun x hx y hy => le_of_lt (hP_pos x hx y hy)) hP_sum (r - 1) a ha Fa hFa_valid
            calc
              π a * ∑ t ∈ Fa, markovTailWeight P a t ≤ π a * 1 :=
                mul_le_mul_of_nonneg_left hle1 (le_of_lt (hπ_pos a ha))
              _ = π a := mul_one _
      _ ≤ 1 := hπ_sum
  -- 3. Positivity & exact log expansion of `markovWordWeight π P (syrValWord n₀ r j)`.
  have htail_pos : ∀ prev ∈ A, ∀ l : List ℕ, (∀ b ∈ l, b ∈ A) → 0 < markovTailWeight P prev l := by
    intro prev hprev l
    induction l generalizing prev with
    | nil => intro _; simp [markovTailWeight]
    | cons b tl ih =>
      intro hl
      have hb : b ∈ A := hl b List.mem_cons_self
      simp only [markovTailWeight]
      exact mul_pos (hP_pos prev hprev b hb) (ih b hb fun c hc => hl c (List.mem_cons_of_mem b hc))
  have htail_log : ∀ (j m : ℕ),
      Real.log (markovTailWeight P (syracuseVal (syracuseIter j n₀))
        (List.ofFn (fun i : Fin m => syracuseVal (syracuseIter (j + 1 + i.1) n₀)))) =
      ∑ t ∈ Finset.range m,
        Real.log (P (syracuseVal (syracuseIter ((j + t) % k) n₀))
          (syracuseVal (syracuseIter ((j + t) % k + 1) n₀))) := by
    intro j m
    induction m generalizing j with
    | zero => simp [markovTailWeight]
    | succ m ih =>
      rw [List.ofFn_succ, markovTailWeight]
      have hpos1 : 0 < P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀)) :=
        hP_pos _ (ha_mem j) _ (ha_mem (j + 1))
      have hpos2 : 0 < markovTailWeight P (syracuseVal (syracuseIter (j + 1) n₀))
          (List.ofFn fun i : Fin m => syracuseVal (syracuseIter (j + 1 + (i.1 + 1)) n₀)) := by
        apply htail_pos _ (ha_mem (j + 1))
        intro b hb; rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩; exact ha_mem _
      have hsimp : (fun i : Fin m => syracuseVal (syracuseIter (j + 1 + (i.1 + 1)) n₀)) =
          (fun i : Fin m => syracuseVal (syracuseIter ((j + 1) + 1 + i.1) n₀)) := by
        funext i; congr 2; omega
      simp only [Fin.val_zero, add_zero, Fin.val_succ]
      rw [Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2), hsimp, ih (j + 1), Finset.sum_range_succ']
      rw [add_comm]
      congr 1
      · apply Finset.sum_congr rfl; intro t _
        have hidx : j + 1 + t = j + (t + 1) := by omega
        rw [hidx]
      · rw [add_zero]
        have hstep1 : syracuseIter (j % k + 1) n₀ = syracuseIter (j + 1) n₀ := by
          rw [syracuseIter_succ', syracuseIter_succ', syracuseIter_mod_period_ce hcyc]
        rw [syracuseIter_mod_period_ce hcyc, hstep1]
  have hM_pos : ∀ j < k, 0 < markovWordWeight π P (syrValWord n₀ r j) := by
    intro j _
    rcases Nat.exists_eq_add_of_le' hr1 with ⟨m, rfl⟩
    unfold syrValWord
    rw [List.ofFn_succ, markovWordWeight]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    apply mul_pos (hπ_pos _ (ha_mem j))
    apply htail_pos _ (ha_mem j)
    intro b hb; rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩; exact ha_mem _
  have hM_log : ∀ j < k, Real.log (markovWordWeight π P (syrValWord n₀ r j)) =
      Real.log (π (syracuseVal (syracuseIter j n₀))) +
      ∑ t ∈ Finset.range (r - 1),
        Real.log (P (syracuseVal (syracuseIter ((j + t) % k) n₀))
          (syracuseVal (syracuseIter ((j + t) % k + 1) n₀))) := by
    intro j _
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr_eq]
    unfold syrValWord
    rw [List.ofFn_succ, markovWordWeight]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    have hp1 : 0 < π (syracuseVal (syracuseIter j n₀)) := hπ_pos _ (ha_mem j)
    have hp2 : 0 < markovTailWeight P (syracuseVal (syracuseIter j n₀))
        (List.ofFn fun i : Fin (r - 1) => syracuseVal (syracuseIter (j + (i.1 + 1)) n₀)) := by
      apply htail_pos _ (ha_mem j)
      intro b hb; rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩; exact ha_mem _
    rw [Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2)]
    congr 1
    have hfn : (fun i : Fin (r - 1) => syracuseVal (syracuseIter (j + (i.1 + 1)) n₀)) =
        (fun i : Fin (r - 1) => syracuseVal (syracuseIter (j + 1 + i.1) n₀)) := by
      funext i; congr 2; omega
    rw [hfn, htail_log j (r - 1)]
  -- 4. Apply finite Jensen + cyclic double-summation!
  have hjensen := avg_log_le_log_avg hk hM_pos
  have hlog_ub : Real.log (((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k, markovWordWeight π P (syrValWord n₀ r j)) ≤
      -Real.log (k : ℝ) := by
    have h1 : ((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k, markovWordWeight π P (syrValWord n₀ r j) ≤
        (1 : ℝ) / (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsum_M_le1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ))
      simpa using this
    have hsum_pos : 0 < ∑ j ∈ Finset.range k, markovWordWeight π P (syrValWord n₀ r j) :=
      Finset.sum_pos (fun j hj => hM_pos j (Finset.mem_range.mp hj)) ⟨0, Finset.mem_range.mpr hk⟩
    have h2 := Real.log_le_log (by positivity) h1
    have hlog_rhs : Real.log ((1 : ℝ) / (k : ℝ)) = -Real.log (k : ℝ) := by
      rw [one_div, Real.log_inv]
    rwa [hlog_rhs] at h2
  have hdouble : ∑ j ∈ Finset.range k, Real.log (markovWordWeight π P (syrValWord n₀ r j)) =
      (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
      ((r - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range k,
        Real.log (P (syracuseVal (syracuseIter i n₀)) (syracuseVal (syracuseIter (i + 1) n₀))) := by
    calc
      ∑ j ∈ Finset.range k, Real.log (markovWordWeight π P (syrValWord n₀ r j))
          = ∑ j ∈ Finset.range k, (Real.log (π (syracuseVal (syracuseIter j n₀))) +
              ∑ t ∈ Finset.range (r - 1),
                Real.log (P (syracuseVal (syracuseIter ((j + t) % k) n₀))
                  (syracuseVal (syracuseIter ((j + t) % k + 1) n₀)))) :=
            Finset.sum_congr rfl fun j hj => hM_log j (Finset.mem_range.mp hj)
      _ = (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
            ∑ j ∈ Finset.range k, ∑ t ∈ Finset.range (r - 1),
              Real.log (P (syracuseVal (syracuseIter ((j + t) % k) n₀))
                (syracuseVal (syracuseIter ((j + t) % k + 1) n₀))) := Finset.sum_add_distrib
      _ = (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
            ∑ t ∈ Finset.range (r - 1), ∑ j ∈ Finset.range k,
              Real.log (P (syracuseVal (syracuseIter ((j + t) % k) n₀))
                (syracuseVal (syracuseIter ((j + t) % k + 1) n₀))) := by rw [Finset.sum_comm]
      _ = (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
            ∑ _t ∈ Finset.range (r - 1), ∑ i ∈ Finset.range k,
              Real.log (P (syracuseVal (syracuseIter i n₀)) (syracuseVal (syracuseIter (i + 1) n₀))) := by
            congr 1
            exact Finset.sum_congr rfl fun t _ =>
              sum_range_add_mod_eq hk
                (fun i => Real.log (P (syracuseVal (syracuseIter i n₀)) (syracuseVal (syracuseIter (i + 1) n₀)))) t
      _ = _ := by simp [Finset.sum_const]
  have hcomb : ((1 : ℝ) / (k : ℝ)) *
      ((∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
        ((r - 1 : ℕ) : ℝ) * ∑ i ∈ Finset.range k,
          Real.log (P (syracuseVal (syracuseIter i n₀)) (syracuseVal (syracuseIter (i + 1) n₀)))) ≤
      -Real.log (k : ℝ) := by
    rw [← hdouble]; exact le_trans hjensen hlog_ub
  linarith

end Exact3AdicEntropyEngine

/-!
## 5. Unbounded-`m` Families A1 & A2 Beyond Amplitude `2.15`
-/

section UnboundedWaveFamilies

/-- Master entropy-to-finiteness bridge: if a primitive cycle satisfies `n_max ≤ C₀ * n_min` (`1 ≤ C₀`)
and `Real.log k ≤ H_0 + r_C * H_1` with `H_1 < (10 / 143) * Real.log 3`, then `k` is bounded by an
explicit constant depending ONLY on `(C₀, H_0, H_1)`! -/
private theorem k_le_of_log_k_le_linear_r {n₀ k r : ℕ} {C₀ H₀ H₁ : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hr1 : 1 ≤ r)
    (hge : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k - syrCycleMin n₀ k)
    (hC₀ : 1 ≤ C₀) (hamp : (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ))
    (hH₁_nn : 0 ≤ H₁) (hH₁_lt : H₁ < (10 : ℝ) * Real.log 3 / 143)
    (hent : Real.log (k : ℝ) ≤ H₀ + (r : ℝ) * H₁) :
    Real.log (syrCycleMin n₀ k : ℝ) <
      (13 * Real.log 10 - Real.log 3 + ((143 : ℝ) / 10) *
        (H₀ + (Real.log (C₀ / 2) / Real.log 3 + 1) * H₁)) /
      (1 - ((143 : ℝ) / 10) * H₁ / Real.log 3) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hden_pos : 0 < 1 - ((143 : ℝ) / 10) * H₁ / Real.log 3 := by
    have : ((143 : ℝ) / 10) * H₁ < Real.log 3 := by linarith
    have : ((143 : ℝ) / 10) * H₁ / Real.log 3 < 1 := (div_lt_one hlog3_pos).mpr this
    linarith
  have h3nmin := syracuse_cycle_min_lt_rhin_sharp hn hodd hk hcyc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hlog_rhin : Real.log 3 + Real.log (syrCycleMin n₀ k : ℝ) <
      13 * Real.log 10 + ((143 : ℝ) / 10) * Real.log (k : ℝ) := by
    have hlog := Real.log_lt_log (by positivity) h3nmin
    rw [Real.log_mul (by norm_num) (ne_of_gt hnmin_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_rpow hk_pos] at hlog
    push_cast at hlog; exact hlog
  have hr_ub : (r : ℝ) ≤ Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1 := by
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h2 : (3 : ℝ) ^ (r - 1) ≤ (C₀ / 2) * (syrCycleMin n₀ k : ℝ) := by
      have h1R : 2 * (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hnmin_pos)] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog3_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hlog3_pos), add_div] at hdiv
    linarith
  have hcomb : (1 - ((143 : ℝ) / 10) * H₁ / Real.log 3) * Real.log (syrCycleMin n₀ k : ℝ) <
      13 * Real.log 10 - Real.log 3 +
        ((143 : ℝ) / 10) * (H₀ + (Real.log (C₀ / 2) / Real.log 3 + 1) * H₁) := by
    have h1 := mul_le_mul_of_nonneg_right hr_ub hH₁_nn
    have h2 : Real.log (k : ℝ) ≤ H₀ + (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3) * H₁ +
        (Real.log (C₀ / 2) / Real.log 3 + 1) * H₁ := by linarith
    have h3 : ((143 : ℝ) / 10) * ((Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3) * H₁) =
        (((143 : ℝ) / 10) * H₁ / Real.log 3) * Real.log (syrCycleMin n₀ k : ℝ) := by ring
    linarith
  exact (lt_div_iff₀' hden_pos).mpr hcomb

/-- Cross-entropy helper for two-valued `{1, B}` cycles (`a_j ∈ {1, B}`, `B ≥ 2`) with fixed test probability `p₀ ∈ (0, 1/2)`:
`Real.log k ≤ r * (p_B * log(1 / p₀) + (1 - p_B) * log(1 / (1 - p₀)))`! -/
private theorem twoVal_cross_entropy_bound {n₀ k r B : ℕ} {p₀ : ℝ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hspan : syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r)
    (hB2 : 2 ≤ B) (hval : ∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = B)
    (hp₀_pos : 0 < p₀) (hp₀_half : p₀ < 1 / 2)
    (hpB_le : (syracuseExpSum k n₀ - k : ℝ) / (((B - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ p₀) :
    Real.log (k : ℝ) ≤ (r : ℝ) * (p₀ * Real.log (1 / p₀) + (1 - p₀) * Real.log (1 / (1 - p₀))) := by
  let q : ℕ → ℝ := fun a => if a = 1 then 1 - p₀ else if a = B then p₀ else 0
  have h1neB : (1 : ℕ) ≠ B := by omega
  have hq_pos : ∀ j < k, 0 < q (syracuseVal (syracuseIter j n₀)) := by
    intro j hj
    rcases hval j hj with h1 | hB
    · simp [q, h1]; linarith
    · simp [q, hB, h1neB.symm]; exact hp₀_pos
  have hq_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, q a ≤ 1 := by
    have hsub : syrCycleValAlphabet n₀ k ⊆ {1, B} := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      rcases hval j (Finset.mem_range.mp hj) with h1 | hB <;> simp [*]
    have hnn : ∀ a ∈ ({1, B} : Finset ℕ), 0 ≤ q a := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · simp [q]; linarith
      · simp [q, h1neB.symm]; exact le_of_lt hp₀_pos
    calc
      ∑ a ∈ syrCycleValAlphabet n₀ k, q a ≤ ∑ a ∈ ({1, B} : Finset ℕ), q a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hnn a ha
      _ = (1 - p₀) + p₀ := by rw [Finset.sum_pair h1neB]; simp [q, h1neB.symm]
      _ = 1 := by ring
  have hcross := syracuse_cycle_log_k_le_r_mul_cross_entropy hodd hk hcyc hprim hspan hq_pos hq_sum
  -- Count `m = #{j < k | a_j = B}`: `S = k + (B - 1) * m`, so `m / k = (S - k) / ((B - 1) * k) ≤ p₀`!
  set m_cnt := ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B)).card
  have hS_eq : syracuseExpSum k n₀ = k + (B - 1) * m_cnt := by
    rw [syracuseExpSum_eq_sum]
    set P := fun j => syracuseVal (syracuseIter j n₀) = B
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k) P
      (fun j => syracuseVal (syracuseIter j n₀))
    have h1 : ∑ j ∈ (Finset.range k).filter P, syracuseVal (syracuseIter j n₀) = B * m_cnt := by
      have hc : ∑ j ∈ (Finset.range k).filter P, syracuseVal (syracuseIter j n₀) =
          ∑ _ ∈ (Finset.range k).filter P, B :=
        Finset.sum_congr rfl fun j hj => (Finset.mem_filter.mp hj).2
      rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ j ∈ (Finset.range k).filter (fun j => ¬ P j), syracuseVal (syracuseIter j n₀) =
        ((Finset.range k).filter (fun j => ¬ P j)).card := by
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => ¬ P j), syracuseVal (syracuseIter j n₀) =
          ∑ _ ∈ (Finset.range k).filter (fun j => ¬ P j), 1 := by
        apply Finset.sum_congr rfl; intro j hj
        rcases hval j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) with h1 | hB
        · exact h1
        · exact absurd hB (Finset.mem_filter.mp hj).2
      rw [hc]; simp
    have hcard : m_cnt + ((Finset.range k).filter (fun j => ¬ P j)).card = k := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range k) P (fun _ => (1 : ℕ))
      simpa [m_cnt, P] using this
    have hB1 : B * m_cnt = m_cnt + (B - 1) * m_cnt := by
      cases B with
      | zero => omega
      | succ B => simp [Nat.succ_mul]; ring
    rw [← hsplit, h1, h2, hB1]; omega
  have hm_frac : (m_cnt : ℝ) / (k : ℝ) ≤ p₀ := by
    have hS_sub : ((syracuseExpSum k n₀ : ℝ) - (k : ℝ)) = ((B - 1 : ℕ) : ℝ) * (m_cnt : ℝ) := by
      have hR : (syracuseExpSum k n₀ : ℝ) = (k : ℝ) + ((B - 1 : ℕ) : ℝ) * (m_cnt : ℝ) := by
        exact_mod_cast hS_eq
      linarith
    have hB1_pos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hrew : (syracuseExpSum k n₀ - k : ℝ) / (((B - 1 : ℕ) : ℝ) * (k : ℝ)) = (m_cnt : ℝ) / (k : ℝ) := by
      rw [hS_sub]; field_simp [ne_of_gt hB1_pos, ne_of_gt hk_pos]
    rwa [hrew] at hpB_le
  -- Compute `-(1/k) ∑_{j < k} log q(a_j) = (m/k) * log(1/p₀) + (1 - m/k) * log(1/(1-p₀))`!
  have hsum_log : -((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
      ((m_cnt : ℝ) / (k : ℝ)) * Real.log (1 / p₀) +
        (1 - (m_cnt : ℝ) / (k : ℝ)) * Real.log (1 / (1 - p₀)) := by
    set P := fun j => syracuseVal (syracuseIter j n₀) = B
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k) P
      (fun j => Real.log (q (syracuseVal (syracuseIter j n₀))))
    have h1 : ∑ j ∈ (Finset.range k).filter P, Real.log (q (syracuseVal (syracuseIter j n₀))) =
        (m_cnt : ℝ) * Real.log p₀ := by
      have hc : ∑ j ∈ (Finset.range k).filter P, Real.log (q (syracuseVal (syracuseIter j n₀))) =
          ∑ _ ∈ (Finset.range k).filter P, Real.log p₀ := by
        apply Finset.sum_congr rfl; intro j hj
        rw [(Finset.mem_filter.mp hj).2]; simp [q, h1neB.symm]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hcard : m_cnt + ((Finset.range k).filter (fun j => ¬ P j)).card = k := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range k) P (fun _ => (1 : ℕ))
      simpa [m_cnt, P] using this
    have h2 : ∑ j ∈ (Finset.range k).filter (fun j => ¬ P j),
        Real.log (q (syracuseVal (syracuseIter j n₀))) =
        ((k : ℝ) - (m_cnt : ℝ)) * Real.log (1 - p₀) := by
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => ¬ P j),
          Real.log (q (syracuseVal (syracuseIter j n₀))) =
          ∑ _ ∈ (Finset.range k).filter (fun j => ¬ P j), Real.log (1 - p₀) := by
        apply Finset.sum_congr rfl; intro j hj
        rcases hval j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) with h1 | hB
        · rw [h1]; simp [q]
        · exact absurd hB (Finset.mem_filter.mp hj).2
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hcR : (((Finset.range k).filter (fun j => ¬ P j)).card : ℝ) = (k : ℝ) - (m_cnt : ℝ) := by
        have : ((m_cnt + ((Finset.range k).filter (fun j => ¬ P j)).card : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast hcard
        push_cast at this; linarith
      rw [hcR]
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hk)
    have hl1 : Real.log (1 / p₀) = -Real.log p₀ := by rw [one_div, Real.log_inv]
    have hl2 : Real.log (1 / (1 - p₀)) = -Real.log (1 - p₀) := by rw [one_div, Real.log_inv]
    rw [← hsplit, h1, h2, hl1, hl2]
    field_simp [hk_ne]; ring
  -- Since `p₀ < 1/2`, `log(1 / (1 - p₀)) < log(1 / p₀)`, so cross-entropy is increasing in `m/k`!
  have hlog_lt : Real.log (1 / (1 - p₀)) ≤ Real.log (1 / p₀) := by
    have h1m : 0 < 1 - p₀ := by linarith
    apply Real.log_le_log (div_pos one_pos h1m)
    exact one_div_le_one_div_of_le hp₀_pos (by linarith)
  have hmono : ((m_cnt : ℝ) / (k : ℝ)) * Real.log (1 / p₀) +
      (1 - (m_cnt : ℝ) / (k : ℝ)) * Real.log (1 / (1 - p₀)) ≤
      p₀ * Real.log (1 / p₀) + (1 - p₀) * Real.log (1 / (1 - p₀)) := by
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg r)
  rw [hsum_log] at hcross
  exact le_trans hcross hmul

/-- **Family A1(a) — Sparse-Descent `{1, B}` Cycles (`B ≥ 41`, Arbitrary Constant Amplitude `n_max ≤ C₀ * n_min`)**:
for EVERY `B ≥ 41` and EVERY arbitrarily large constant `C₀ ≥ 1` (way beyond `2.15`!),
there are only **finitely many** primitive nontrivial `{1, B}`-cycles (of arbitrary unbounded wave count `m`)
with `n_max ≤ C₀ * n_min`! -/
theorem syracuse_cycle_twoVal_ge41_finite {B : ℕ} (hB : 41 ≤ B) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = B) →
      k ≤ K_max := by
  set p₀ : ℝ := 1463 / 100000
  set H₁ : ℝ := p₀ * Real.log (1 / p₀) + (1 - p₀) * Real.log (1 / (1 - p₀))
  have hH₁_ub : H₁ < (7648 / 100000 : ℝ) := by
    dsimp only [H₁, p₀]
    have hlog_p : Real.log (1 / (1463 / 100000 : ℝ)) ≤ 6 * Real.log 2 + (100000 / 93632 - 1 : ℝ) := by
      have hsplit : (1 : ℝ) / (1463 / 100000 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (100000 / 93632 : ℝ) := by norm_num
      rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100000 / 93632)
      linarith
    have hlog_1mp : Real.log (1 / (1 - (1463 / 100000 : ℝ))) ≤ 1463 / 98537 := by
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 - (1463 / 100000 : ℝ)))
      linarith
    have h2 := log2_lt_693148_ce
    linarith
  have hH₁_lt : H₁ < (10 : ℝ) * Real.log 3 / 143 := by
    have h3 := log3_gt_1098612_ce
    linarith
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁, p₀]
    have h1 : 0 ≤ Real.log (1 / (1463 / 100000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (1 - (1463 / 100000 : ℝ))) := Real.log_nonneg (by norm_num)
    positivity
  set M_log : ℝ := (13 * Real.log 10 - Real.log 3 + ((143 : ℝ) / 10) *
      ((Real.log (C₀ / 2) / Real.log 3 + 1) * H₁)) / (1 - ((143 : ℝ) / 10) * H₁ / Real.log 3)
  set K_cap : ℕ := ⌈Real.exp ((M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁)⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hamp hval => ?_⟩
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  -- Verify `(S - k) / ((B - 1) * k) ≤ 1463 / 100000`:
  have hpB_le : (syracuseExpSum k n₀ - k : ℝ) / (((B - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ p₀ := by
    have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
    have hnmin917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
      exact_mod_cast syrCycleMin_ge_917505_ce hn hodd hk hcyc
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hB1 : (40 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (show 40 ≤ B - 1 by omega)
    rw [div_le_iff₀ (by positivity)]
    have h1 : (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ (k : ℝ) / (3 * 917505) :=
      div_le_div_of_nonneg_left (le_of_lt hk_pos) (by norm_num) (by linarith)
    have h2 := log2_gt_693147_ce
    have h3 := log3_lt_1098613_ce
    have hS_sub : (syracuseExpSum k n₀ : ℝ) - (k : ℝ) < (585 / 1000 : ℝ) * (k : ℝ) := by
      have hS_nn : (0 : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) := Nat.cast_nonneg _
      nlinarith
    dsimp only [p₀]
    nlinarith
  have hent := twoVal_cross_entropy_bound hodd hk hcyc hprim hlt (by omega) hval
    (by norm_num) (by norm_num) hpB_le
  have hlogn_lt := k_le_of_log_k_le_linear_r hn hodd hk hcyc hr1 hge hC₀ hamp hH₁_nn hH₁_lt
    (show Real.log (k : ℝ) ≤ 0 + (r : ℝ) * H₁ by rw [zero_add]; exact hent)
  rw [zero_add] at hlogn_lt
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hr_ub : (r : ℝ) ≤ M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1 := by
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h2 : (3 : ℝ) ^ (r - 1) ≤ (C₀ / 2) * (syrCycleMin n₀ k : ℝ) := by
      have h1R : 2 * (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hnmin_pos)] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog3_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hlog3_pos), add_div] at hdiv
    have hmon := div_le_div_of_nonneg_right (le_of_lt hlogn_lt) (le_of_lt hlog3_pos)
    dsimp only [M_log]; linarith
  have hk_le : (k : ℝ) ≤ Real.exp ((M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁) := by
    have h1 : Real.log (k : ℝ) ≤ (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁ :=
      le_trans hent (mul_le_mul_of_nonneg_right hr_ub hH₁_nn)
    have hexp := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (Nat.cast_pos.mpr hk)] at hexp
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp ((M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁))
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

/-- **Family A1(a) Concrete 1-Step CF `False` (`{1, B}` Cycles for ALL `B ≥ 45`, Amplitude `n_max ≤ 1000 * n_min`)**:
NO primitive nontrivial `{1, B}`-cycle (arbitrary unbounded wave count `m`, `B ≥ 45`) satisfies
`syrCycleMax n₀ k ≤ 1000 * syrCycleMin n₀ k`! -/
theorem no_nontrivial_cycle_twoVal_ge45_amp1000 {n₀ k B : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hB : 45 ≤ B)
    (hamp : syrCycleMax n₀ k ≤ 1000 * syrCycleMin n₀ k)
    (hval : ∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = B) :
    False := by
  have hk2966 : 2966 ≤ k := syracuse_cycle_k_ge_2966_ce hn hodd hk hcyc
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  set p₀ : ℝ := 133 / 10000
  set H₁ : ℝ := p₀ * Real.log (1 / p₀) + (1 - p₀) * Real.log (1 / (1 - p₀))
  have hH₁_ub : H₁ < (710 / 10000 : ℝ) := by
    dsimp only [H₁, p₀]
    have hlog_p : Real.log (1 / (133 / 10000 : ℝ)) ≤ 6 * Real.log 2 + (10000 / 8512 - 1 : ℝ) := by
      have hsplit : (1 : ℝ) / (133 / 10000 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (10000 / 8512 : ℝ) := by norm_num
      rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000 / 8512)
      linarith
    have hlog_1mp : Real.log (1 / (1 - (133 / 10000 : ℝ))) ≤ 133 / 9867 := by
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 - (133 / 10000 : ℝ)))
      linarith
    have h2 := log2_lt_693148_ce
    linarith
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁, p₀]
    have h1 : 0 ≤ Real.log (1 / (133 / 10000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (1 - (133 / 10000 : ℝ))) := Real.log_nonneg (by norm_num)
    positivity
  have hpB_le : (syracuseExpSum k n₀ - k : ℝ) / (((B - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ p₀ := by
    have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
    have hnmin917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
      exact_mod_cast syrCycleMin_ge_917505_ce hn hodd hk hcyc
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hB1 : (44 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (show 44 ≤ B - 1 by omega)
    rw [div_le_iff₀ (by positivity)]
    have h1 : (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ (k : ℝ) / (3 * 917505) :=
      div_le_div_of_nonneg_left (le_of_lt hk_pos) (by norm_num) (by linarith)
    have h2 := log2_gt_693147_ce
    have h3 := log3_lt_1098613_ce
    have hS_nn : (0 : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) := Nat.cast_nonneg _
    have hS_sub : (syracuseExpSum k n₀ : ℝ) - (k : ℝ) < (585 / 1000 : ℝ) * (k : ℝ) := by nlinarith
    dsimp only [p₀]; nlinarith
  have hent := twoVal_cross_entropy_bound hodd hk hcyc hprim hlt (by omega) hval
    (by norm_num) (by norm_num) hpB_le
  -- Step 1: `k ≥ 2966 ⇒ log k > 7.97 ⇒ r > 7.97 / 0.0710 = 112.2 ⇒ r ≥ 113 ⇒ n_min ≥ 3^112 / 500 > 10^26 ⇒ k ≥ 11,571,718,688,839`!
  have hlog2966 : (797 / 100 : ℝ) < Real.log (k : ℝ) := by
    have h1 : (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (6 : ℕ) < (k : ℝ) := by
      have : 2916 < k := by omega
      exact_mod_cast this
    have hlog := Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [log2_gt_693147_ce, log3_gt_1098612_ce]
  have hr113 : 113 ≤ r := by
    have h1 : (112 : ℝ) < (r : ℝ) := by
      have hH₁_ub' : p₀ * Real.log (1 / p₀) + (1 - p₀) * Real.log (1 / (1 - p₀)) < (710 / 10000 : ℝ) := hH₁_ub
      nlinarith only [hlog2966, hent, hH₁_ub']
    have : 112 < r := by exact_mod_cast h1
    omega
  have hnmin_1e26 : (10 : ℝ) ^ (26 : ℕ) ≤ (syrCycleMin n₀ k : ℝ) := by
    have h3_112 : 3 ^ 112 ≤ 500 * syrCycleMin n₀ k := by
      have h1 : 3 ^ 112 ≤ 3 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := Nat.sub_le (syrCycleMax n₀ k) (syrCycleMin n₀ k)
      omega
    have hnum : 500 * 10 ^ 26 ≤ 3 ^ 112 := by norm_num
    have hnat : 10 ^ 26 ≤ syrCycleMin n₀ k := by omega
    exact_mod_cast hnat
  have hk_big : 11571718688839 ≤ k :=
    syracuse_cycle_k_ge_11571718688839_of_min_ge hn hodd hk hcyc hnmin_1e26
  -- Step 2: Contradict `k ≥ 11.57e12` with `k_le_of_log_k_le_linear_r` (`log k < 29.72` vs `log(11.57e12) > 30.04`!)
  have hH₁_lt : H₁ < (10 : ℝ) * Real.log 3 / 143 := by linarith [log3_gt_1098612_ce]
  have hampR : (syrCycleMax n₀ k : ℝ) ≤ 1000 * (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hamp
  have hlogn_lt := k_le_of_log_k_le_linear_r hn hodd hk hcyc hr1 hge (by norm_num) hampR hH₁_nn hH₁_lt
    (show Real.log (k : ℝ) ≤ 0 + (r : ℝ) * H₁ by rw [zero_add]; exact hent)
  have hlog500 : Real.log (500 : ℝ) < 9 * Real.log 2 := by
    have hp : (500 : ℝ) < (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by norm_num) hp
    rw [Real.log_pow] at hl; push_cast at hl; exact hl
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hH₁_tight : H₁ < (7076 / 100000 : ℝ) := by
    dsimp only [H₁, p₀]
    have hlog_p : Real.log (1 / (133 / 10000 : ℝ)) < 6 * Real.log 2 + (1612 / 10000 : ℝ) := by
      have hsplit : (1 : ℝ) / (133 / 10000 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (625 / 532 : ℝ) := by norm_num
      rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      have hat := log_div_lt_atanhPoly_add_tail 1 (x := (1488 / 18512 : ℝ)) (by norm_num) (by norm_num)
      unfold atanhPoly at hat
      norm_num [Finset.sum_range_succ] at hat
      linarith
    have hlog_1mp : Real.log (1 / (1 - (133 / 10000 : ℝ))) ≤ 133 / 9867 := by
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 - (133 / 10000 : ℝ)))
      linarith
    have h2 := log2_lt_693148_ce
    linarith
  have hden_tight : (789 / 10000 : ℝ) < 1 - ((143 : ℝ) / 10) * H₁ / Real.log 3 := by
    have h1 : ((143 : ℝ) / 10) * H₁ / Real.log 3 < 9211 / 10000 := by
      rw [div_lt_iff₀ hlog3_pos]
      have h3 := log3_gt_1098612_ce
      nlinarith only [hH₁_tight, h3]
    linarith
  have hlogn_tight : Real.log (syrCycleMin n₀ k : ℝ) < 454 := by
    have hnum_lt : 13 * Real.log 10 - Real.log 3 +
        ((143 : ℝ) / 10) * (0 + (Real.log ((1000 : ℝ) / 2) / Real.log 3 + 1) * H₁) < 3580 / 100 := by
      have h500 : Real.log ((1000 : ℝ) / 2) / Real.log 3 < 569 / 100 := by
        rw [show (1000 : ℝ) / 2 = 500 by norm_num, div_lt_iff₀ hlog3_pos]
        linarith [hlog500, log2_lt_693148_ce, log3_gt_1098612_ce]
      have h1 : (Real.log ((1000 : ℝ) / 2) / Real.log 3 + 1) * H₁ < (669 / 100 : ℝ) * (7076 / 100000) := by
        have hpos1 : 0 ≤ Real.log ((1000 : ℝ) / 2) / Real.log 3 + 1 := by
          have : 0 ≤ Real.log ((1000 : ℝ) / 2) := Real.log_nonneg (by norm_num)
          positivity
        nlinarith only [h500, hH₁_tight, hH₁_nn, hpos1]
      linarith [log_ten_lt_ce, log3_gt_1098612_ce]
    have hdiv_lt : (13 * Real.log 10 - Real.log 3 +
        ((143 : ℝ) / 10) * (0 + (Real.log ((1000 : ℝ) / 2) / Real.log 3 + 1) * H₁)) /
        (1 - ((143 : ℝ) / 10) * H₁ / Real.log 3) < (3580 / 100) / (789 / 10000) := by
      have h1 := div_lt_div_of_pos_right hnum_lt (by linarith : 0 < 1 - ((143 : ℝ) / 10) * H₁ / Real.log 3)
      have h2 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 3580 / 100) (by norm_num : (0 : ℝ) < 789 / 10000) hden_tight
      linarith
    linarith
  -- Now `r ≤ (454 + log 500) / log 3 + 1 < 420`, so `log k ≤ 420 * 0.07076 = 29.72 < 30.04 < log(11571718688839)`!
  have hr_ub : (r : ℝ) < 420 := by
    have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
      Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h2 : (3 : ℝ) ^ (r - 1) ≤ 500 * (syrCycleMin n₀ k : ℝ) := by
      have : 3 ^ (r - 1) ≤ 500 * syrCycleMin n₀ k := by omega
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hnmin_pos)] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have h3 := log3_gt_1098612_ce
    have h2l := log2_lt_693148_ce
    nlinarith only [hlog, hlogn_tight, hlog500, h3, h2l]
  have hlogk_lb : (30 : ℝ) < Real.log (k : ℝ) := by
    have h1 : (2 : ℝ) ^ (37 : ℕ) * (3 : ℝ) ^ (4 : ℕ) < (k : ℝ) := by
      have hnum : 2 ^ 37 * 3 ^ 4 < 11571718688839 := by norm_num
      have : 2 ^ 37 * 3 ^ 4 < k := by omega
      exact_mod_cast this
    have hlog := Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [log2_gt_693147_ce, log3_gt_1098612_ce]
  change Real.log (k : ℝ) ≤ (r : ℝ) * H₁ at hent
  nlinarith only [hent, hr_ub, hH₁_tight, hH₁_nn, hlogk_lb]

/-- **Family A1(b) — Infinite-Alphabet `{1, ≥ B}` Cycles (`B ≥ 61`, Arbitrary Constant Amplitude `n_max ≤ C₀ * n_min`)**:
for EVERY `B ≥ 61` and EVERY arbitrarily large constant `C₀ ≥ 1`, there are only **finitely many**
primitive nontrivial odd Syracuse cycles (unbounded wave count `m`, NO upper bound on `a_j`!)
with `n_max ≤ C₀ * n_min` and `∀ j < k, a_j = 1 ∨ B ≤ a_j`, proved via the explicit 1-parameter
geometric tilt `q_{89/100}` (zero Lagrange multipliers!)! -/
theorem syracuse_cycle_ge61_tail_finite {B : ℕ} (hB : 61 ≤ B) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ B ≤ syracuseVal (syracuseIter j n₀)) →
      k ≤ K_max := by
  set lam : ℝ := 89 / 100
  have hlam_pos : 0 < lam := by norm_num
  have hlam_lt1 : lam < 1 := by norm_num
  -- Normalization constant `Z := 1 + lam^60 / (1 - lam)`.
  set Z : ℝ := 1 + lam ^ (60 : ℕ) / (1 - lam)
  have hZ_pos : 0 < Z := by positivity
  -- Explicit geometric-tilt bound `H₁ := log Z + (584965 / 1000000) * log (1 / lam) < (10 / 143) * log 3`!
  set H₁ : ℝ := Real.log Z + (584965 / 1000000 : ℝ) * Real.log (1 / lam)
  have hlog_inv_lam : Real.log (1 / lam) < (116535 / 1000000 : ℝ) := by
    have hsplit : (1 : ℝ) / lam = (1 + (11 / 189 : ℝ)) / (1 - (11 / 189 : ℝ)) := by
      dsimp only [lam]; norm_num
    rw [hsplit]
    have hat := log_div_lt_atanhPoly_add_tail 2 (x := (11 / 189 : ℝ)) (by norm_num) (by norm_num)
    unfold atanhPoly at hat
    norm_num [Finset.sum_range_succ] at hat
    linarith
  have hlog_Z_lt : Real.log Z < (836 / 100000 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hZ_pos
    have h2 : lam ^ (60 : ℕ) / (1 - lam) < 836 / 100000 := by
      dsimp only [lam]; norm_num
    dsimp only [Z] at h1 ⊢; linarith
  have hH₁_lt : H₁ < (10 : ℝ) * Real.log 3 / 143 := by
    have h3 := log3_gt_1098612_ce
    dsimp only [H₁]; linarith
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁]
    have h1 : 0 ≤ Real.log Z := Real.log_nonneg (by
      have : 0 ≤ lam ^ (60 : ℕ) / (1 - lam) := by positivity
      dsimp only [Z]; linarith)
    have h2 : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (by dsimp only [lam]; norm_num)
    positivity
  set M_log : ℝ := (13 * Real.log 10 - Real.log 3 + ((143 : ℝ) / 10) *
      ((Real.log (C₀ / 2) / Real.log 3 + 1) * H₁)) / (1 - ((143 : ℝ) / 10) * H₁ / Real.log 3)
  set K_cap : ℕ := ⌈Real.exp ((M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁)⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hamp hval => ?_⟩
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  -- Define `q(1) = 1 / Z`, `q(a) = lam^(a - 1) / Z` for `a ≥ 61`, `0` otherwise.
  let q : ℕ → ℝ := fun a => if a = 1 then (1 : ℝ) / Z else if 61 ≤ a then lam ^ (a - 1) / Z else 0
  have hq_pos : ∀ j < k, 0 < q (syracuseVal (syracuseIter j n₀)) := by
    intro j hj
    rcases hval j hj with h1 | hB'
    · simp [q, h1]; exact hZ_pos
    · have hne1 : syracuseVal (syracuseIter j n₀) ≠ 1 := by omega
      have h61 : 61 ≤ syracuseVal (syracuseIter j n₀) := by omega
      simp [q, hne1, h61]; positivity
  -- Verify `∑_{a ∈ A} q a ≤ 1` using finite geometric sum `∑_{t < M} lam^(60 + t) ≤ lam^60 / (1 - lam)`!
  have hq_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, q a ≤ 1 := by
    let A := syrCycleValAlphabet n₀ k
    have hA_valid : ∀ a ∈ A, a = 1 ∨ 61 ≤ a := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      rcases hval j (Finset.mem_range.mp hj) with h1 | hB'
      · exact Or.inl h1
      · exact Or.inr (by omega)
    let M : ℕ := A.sup id + 1
    have hsub : A ⊆ insert 1 ((Finset.range M).filter (fun a => 61 ≤ a)) := by
      intro a ha
      rcases hA_valid a ha with rfl | h61
      · exact Finset.mem_insert_self 1 _
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h61⟩
        have hle : a ≤ A.sup id := Finset.le_sup (f := id) ha
        omega
    have hnn_sup : ∀ a ∈ insert 1 ((Finset.range M).filter (fun a => 61 ≤ a)), 0 ≤ q a := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · simp [q]; positivity
      · have h61 := (Finset.mem_filter.mp ha').2
        have hne1 : a ≠ 1 := by omega
        simp [q, hne1, h61]; positivity
    have h1notmem : (1 : ℕ) ∉ (Finset.range M).filter (fun a => 61 ≤ a) := by
      simp
    have hge_sum : ∑ a ∈ (Finset.range M).filter (fun a => 61 ≤ a), q a ≤ lam ^ (60 : ℕ) / (1 - lam) / Z := by
      have hcongr : ∑ a ∈ (Finset.range M).filter (fun a => 61 ≤ a), q a =
          ∑ a ∈ (Finset.range M).filter (fun a => 61 ≤ a), lam ^ (a - 1) / Z := by
        apply Finset.sum_congr rfl; intro a ha
        have h61 := (Finset.mem_filter.mp ha).2
        have hne1 : a ≠ 1 := by omega
        simp [q, hne1, h61]
      rw [hcongr, ← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (le_of_lt hZ_pos)
      -- Map `a ↦ a - 61` into `Finset.range M`:
      have hinj : Set.InjOn (fun a : ℕ => a - 61) (((Finset.range M).filter (fun a => 61 ≤ a)) : Set ℕ) := by
        intro a ha b hb hab
        have ha61 := (Finset.mem_filter.mp ha).2
        have hb61 := (Finset.mem_filter.mp hb).2
        dsimp only at hab
        omega
      have hsub_rng : ((Finset.range M).filter (fun a => 61 ≤ a)).image (fun a => a - 61) ⊆ Finset.range M := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
        have haM := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
        exact Finset.mem_range.mpr (by omega)
      have hrew : ∑ a ∈ (Finset.range M).filter (fun a => 61 ≤ a), lam ^ (a - 1) =
          ∑ t ∈ ((Finset.range M).filter (fun a => 61 ≤ a)).image (fun a => a - 61), lam ^ (60 + t) := by
        rw [Finset.sum_image hinj]
        apply Finset.sum_congr rfl; intro a ha
        have h61 := (Finset.mem_filter.mp ha).2
        congr 1; omega
      rw [hrew]
      have hle_full : ∑ t ∈ ((Finset.range M).filter (fun a => 61 ≤ a)).image (fun a => a - 61), lam ^ (60 + t) ≤
          ∑ t ∈ Finset.range M, lam ^ (60 + t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by positivity
      have hgeom : ∑ t ∈ Finset.range M, lam ^ (60 + t) ≤ lam ^ (60 : ℕ) / (1 - lam) := by
        have hfac : ∑ t ∈ Finset.range M, lam ^ (60 + t) = lam ^ (60 : ℕ) * ∑ t ∈ Finset.range M, lam ^ t := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro t _; rw [pow_add]
        rw [hfac, div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hgs := geom_sum_mul lam M
        have hmul : (∑ t ∈ Finset.range M, lam ^ t) * (1 - lam) = 1 - lam ^ M := by linarith
        rw [le_div_iff₀ (by linarith : 0 < 1 - lam)]
        have : 0 ≤ lam ^ M := by positivity
        linarith
      exact le_trans hle_full hgeom
    calc
      ∑ a ∈ A, q a ≤ ∑ a ∈ insert 1 ((Finset.range M).filter (fun a => 61 ≤ a)), q a :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hnn_sup a ha
      _ = (1 : ℝ) / Z + ∑ a ∈ (Finset.range M).filter (fun a => 61 ≤ a), q a := by
          rw [Finset.sum_insert h1notmem]; simp [q]
      _ ≤ (1 : ℝ) / Z + lam ^ (60 : ℕ) / (1 - lam) / Z := by linarith
      _ = 1 := by dsimp only [Z]; field_simp [ne_of_gt hZ_pos]
  -- Evaluate `-(1/k) ∑_{j < k} log q(a_j) = log Z + ((S / k) - 1) * log (1 / lam) ≤ H₁`!
  have hcross := syracuse_cycle_log_k_le_r_mul_cross_entropy hodd hk hcyc hprim hlt hq_pos hq_sum
  have hpt_log : ∀ j < k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
      -Real.log Z - ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) * Real.log (1 / lam) := by
    intro j hj
    rcases hval j hj with h1 | hB'
    · rw [h1]; simp [q, one_div, Real.log_inv]
    · have hne1 : syracuseVal (syracuseIter j n₀) ≠ 1 := by omega
      have h61 : 61 ≤ syracuseVal (syracuseIter j n₀) := by omega
      simp only [q, hne1, ↓reduceIte, h61]
      rw [Real.log_div (by positivity) (ne_of_gt hZ_pos), Real.log_pow,
          one_div, Real.log_inv]
      have hsub : ((syracuseVal (syracuseIter j n₀) - 1 : ℕ) : ℝ) =
          (syracuseVal (syracuseIter j n₀) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hsub]; ring
  have hsum_log : -((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
      Real.log Z + ((syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1) * Real.log (1 / lam) := by
    have hcongr : ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
        ∑ j ∈ Finset.range k, (-Real.log Z - ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) * Real.log (1 / lam)) :=
      Finset.sum_congr rfl fun j hj => hpt_log j (Finset.mem_range.mp hj)
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hSsum : (∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) : ℝ)) = (syracuseExpSum k n₀ : ℝ) := by
      rw [syracuseExpSum_eq_sum]; push_cast; rfl
    rw [hSsum]
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hk)
    field_simp [hk_ne]; ring
  have hSk_ub : (syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1 ≤ 584965 / 1000000 := by
    have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
    have hnmin917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
      exact_mod_cast syrCycleMin_ge_917505_ce hn hodd hk hcyc
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h1 : (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ (k : ℝ) / (3 * 917505) :=
      div_le_div_of_nonneg_left (le_of_lt hk_pos) (by norm_num) (by linarith)
    have h2 := log2_gt_693147_ce
    have h3 := log3_lt_1098613_ce
    have hS_nn : (0 : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) := Nat.cast_nonneg _
    have hS_ub : (syracuseExpSum k n₀ : ℝ) ≤ (1584965 / 1000000 : ℝ) * (k : ℝ) := by nlinarith
    have hdiv := (div_le_iff₀ hk_pos).mpr hS_ub
    linarith
  have hent : Real.log (k : ℝ) ≤ (r : ℝ) * H₁ := by
    rw [hsum_log] at hcross
    have hlam_nn : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (by dsimp only [lam]; norm_num)
    have hle : Real.log Z + ((syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1) * Real.log (1 / lam) ≤ H₁ := by
      dsimp only [H₁]; nlinarith
    exact le_trans hcross (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r))
  have hlogn_lt := k_le_of_log_k_le_linear_r hn hodd hk hcyc hr1 hge hC₀ hamp hH₁_nn hH₁_lt
    (show Real.log (k : ℝ) ≤ 0 + (r : ℝ) * H₁ by rw [zero_add]; exact hent)
  rw [zero_add] at hlogn_lt
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hr_ub : (r : ℝ) ≤ M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1 := by
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h2 : (3 : ℝ) ^ (r - 1) ≤ (C₀ / 2) * (syrCycleMin n₀ k : ℝ) := by
      have h1R : 2 * (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hnmin_pos)] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog3_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hlog3_pos), add_div] at hdiv
    have hmon := div_le_div_of_nonneg_right (le_of_lt hlogn_lt) (le_of_lt hlog3_pos)
    dsimp only [M_log]; linarith
  have hk_le : (k : ℝ) ≤ Real.exp ((M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁) := by
    have h1 : Real.log (k : ℝ) ≤ (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁ :=
      le_trans hent (mul_le_mul_of_nonneg_right hr_ub hH₁_nn)
    have hexp := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (Nat.cast_pos.mpr hk)] at hexp
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp ((M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁))
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

/-- Number of valuation transitions `#{j < k | a_j ≠ a_{j+1}}` along a `k`-step Syracuse cycle
(for a `{1, 2}`-cycle, this equals `2 * R` where `R` is the number of maximal rising runs!). -/
def syrCycleTransitionCount (n₀ k : ℕ) : ℕ :=
  ((Finset.range k).filter
    (fun j => syracuseVal (syracuseIter j n₀) ≠ syracuseVal (syracuseIter (j + 1) n₀))).card

/-- Elementary symmetric 2-state Markov kernel bound for sticky `{1, 2}` cycles:
plugging `π ≡ 1 / 2`, `P(switch) = q₀`, `P(stay) = 1 - q₀` into Theorem 4.4 gives
`Real.log k ≤ Real.log 2 + (r - 1) * (q₀ * log (1 / q₀) + (1 - q₀) * log (1 / (1 - q₀)))`! -/
private theorem sticky_binary_markov_bound {n₀ k r : ℕ} {q₀ : ℝ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hr1 : 1 ≤ r)
    (hspan : syrCycleMax n₀ k - syrCycleMin n₀ k < 2 * 3 ^ r)
    (h12 : ∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2)
    (hq₀_pos : 0 < q₀) (hq₀_half : q₀ < 1 / 2)
    (htrans : (syrCycleTransitionCount n₀ k : ℝ) ≤ q₀ * (k : ℝ)) :
    Real.log (k : ℝ) ≤ Real.log 2 +
      ((r - 1 : ℕ) : ℝ) * (q₀ * Real.log (1 / q₀) + (1 - q₀) * Real.log (1 / (1 - q₀))) := by
  let π : ℕ → ℝ := fun _ => (1 : ℝ) / 2
  let P : ℕ → ℕ → ℝ := fun a b => if a = b then 1 - q₀ else q₀
  have hA_sub : syrCycleValAlphabet n₀ k ⊆ {1, 2} := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rcases h12 j (Finset.mem_range.mp hj) with h1 | h2 <;> simp [*]
  have hπ_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, 0 < π a := fun _ _ => by norm_num [π]
  have hπ_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, π a ≤ 1 := by
    calc
      ∑ a ∈ syrCycleValAlphabet n₀ k, π a ≤ ∑ a ∈ ({1, 2} : Finset ℕ), π a :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by norm_num [π]
      _ = 1 := by rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num [π]
  have hP_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, ∀ b ∈ syrCycleValAlphabet n₀ k, 0 < P a b := by
    intro a _ b _; dsimp only [P]; split_ifs <;> linarith
  have hP_sum : ∀ a ∈ syrCycleValAlphabet n₀ k, ∑ b ∈ syrCycleValAlphabet n₀ k, P a b ≤ 1 := by
    intro a ha
    have ha12 : a = 1 ∨ a = 2 := by
      have := hA_sub ha; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
    calc
      ∑ b ∈ syrCycleValAlphabet n₀ k, P a b ≤ ∑ b ∈ ({1, 2} : Finset ℕ), P a b :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by
          dsimp only [P]; split_ifs <;> linarith
      _ = 1 := by
          rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
          rcases ha12 with rfl | rfl <;> simp [P]
  have hmk := syracuse_cycle_log_k_le_markov_cross_entropy hodd hk hcyc hprim hr1 hspan
    hπ_pos hπ_sum hP_pos hP_sum
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hπ_term : -((1 : ℝ) / (k : ℝ)) * (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) =
      Real.log 2 := by
    simp only [π, Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, Real.log_inv]
    field_simp [ne_of_gt hk_pos]
  -- Evaluate transition term: `-(1/k) ∑ log P(a_j, a_{j+1}) = (T / k) * log (1 / q₀) + (1 - T / k) * log (1 / (1 - q₀))`!
  set T := syrCycleTransitionCount n₀ k
  have hP_term : -((1 : ℝ) / (k : ℝ)) *
      (∑ j ∈ Finset.range k,
        Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀)))) =
      ((T : ℝ) / (k : ℝ)) * Real.log (1 / q₀) + (1 - (T : ℝ) / (k : ℝ)) * Real.log (1 / (1 - q₀)) := by
    set Q := fun j => syracuseVal (syracuseIter j n₀) ≠ syracuseVal (syracuseIter (j + 1) n₀)
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k) Q
      (fun j => Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))))
    have h1 : ∑ j ∈ (Finset.range k).filter Q,
        Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) =
        (T : ℝ) * Real.log q₀ := by
      have hc : ∑ j ∈ (Finset.range k).filter Q,
          Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) =
          ∑ _ ∈ (Finset.range k).filter Q, Real.log q₀ := by
        apply Finset.sum_congr rfl; intro j hj
        have hne : syracuseVal (syracuseIter j n₀) ≠ syracuseVal (syracuseIter (j + 1) n₀) :=
          (Finset.mem_filter.mp hj).2
        simp [P, hne]
      rw [hc, Finset.sum_const, nsmul_eq_mul]; rfl
    have hcard : T + ((Finset.range k).filter (fun j => ¬ Q j)).card = k := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range k) Q (fun _ => (1 : ℕ))
      simpa [T, syrCycleTransitionCount, Q] using this
    have h2 : ∑ j ∈ (Finset.range k).filter (fun j => ¬ Q j),
        Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) =
        ((k : ℝ) - (T : ℝ)) * Real.log (1 - q₀) := by
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => ¬ Q j),
          Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) =
          ∑ _ ∈ (Finset.range k).filter (fun j => ¬ Q j), Real.log (1 - q₀) := by
        apply Finset.sum_congr rfl; intro j hj
        have heq : syracuseVal (syracuseIter j n₀) = syracuseVal (syracuseIter (j + 1) n₀) := by
          have := (Finset.mem_filter.mp hj).2; exact not_not.mp this
        simp [P, heq]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hcR : (((Finset.range k).filter (fun j => ¬ Q j)).card : ℝ) = (k : ℝ) - (T : ℝ) := by
        have : ((T + ((Finset.range k).filter (fun j => ¬ Q j)).card : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast hcard
        push_cast at this; linarith
      rw [hcR]
    have hl1 : Real.log (1 / q₀) = -Real.log q₀ := by rw [one_div, Real.log_inv]
    have hl2 : Real.log (1 / (1 - q₀)) = -Real.log (1 - q₀) := by rw [one_div, Real.log_inv]
    rw [← hsplit, h1, h2, hl1, hl2]
    field_simp [ne_of_gt hk_pos]; ring
  rw [hπ_term, hP_term] at hmk
  have hT_le : (T : ℝ) / (k : ℝ) ≤ q₀ := (div_le_iff₀ hk_pos).mpr htrans
  have hlog_lt : Real.log (1 / (1 - q₀)) ≤ Real.log (1 / q₀) := by
    have h1m : 0 < 1 - q₀ := by linarith
    exact Real.log_le_log (div_pos one_pos h1m) (one_div_le_one_div_of_le hq₀_pos (by linarith))
  have hmono : ((T : ℝ) / (k : ℝ)) * Real.log (1 / q₀) + (1 - (T : ℝ) / (k : ℝ)) * Real.log (1 / (1 - q₀)) ≤
      q₀ * Real.log (1 / q₀) + (1 - q₀) * Real.log (1 / (1 - q₀)) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (r - 1))
  linarith

/-- **Family A2(a) — Sticky `{1, 2}` Cycles with POSITIVE-DENSITY LINEAR-IN-`k` Run Count (`2 * R / k ≤ 146 / 10000`)**:
breaking cleanly beyond Brox / Simons–de Weger / Hercher's `m = O(log k)` regime, for EVERY arbitrarily large
constant amplitude `C₀ ≥ 1`, there are only **finitely many** primitive nontrivial `{1, 2}`-cycles with
`n_max ≤ C₀ * n_min` and transition density `syrCycleTransitionCount n₀ k / k ≤ 146 / 10000` (`R / k ≤ 0.0073`)! -/
theorem syracuse_cycle_sticky_binary_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (syrCycleMax n₀ k : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2) →
      (syrCycleTransitionCount n₀ k : ℝ) ≤ (146 / 10000 : ℝ) * (k : ℝ) →
      k ≤ K_max := by
  set q₀ : ℝ := 146 / 10000
  set H₁ : ℝ := q₀ * Real.log (1 / q₀) + (1 - q₀) * Real.log (1 / (1 - q₀))
  have hH₁_ub : H₁ < (7636 / 100000 : ℝ) := by
    dsimp only [H₁, q₀]
    have hlog_q : Real.log (1 / (146 / 10000 : ℝ)) ≤ 6 * Real.log 2 + (10000 / 9344 - 1 : ℝ) := by
      have hsplit : (1 : ℝ) / (146 / 10000 : ℝ) = (2 : ℝ) ^ (6 : ℕ) * (10000 / 9344 : ℝ) := by norm_num
      rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10000 / 9344)
      linarith
    have hlog_1mq : Real.log (1 / (1 - (146 / 10000 : ℝ))) ≤ 146 / 9854 := by
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 - (146 / 10000 : ℝ)))
      linarith
    have h2 := log2_lt_693148_ce
    linarith
  have hH₁_lt : H₁ < (10 : ℝ) * Real.log 3 / 143 := by linarith [log3_gt_1098612_ce]
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁, q₀]
    have h1 : 0 ≤ Real.log (1 / (146 / 10000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (1 - (146 / 10000 : ℝ))) := Real.log_nonneg (by norm_num)
    positivity
  set M_log : ℝ := (13 * Real.log 10 - Real.log 3 + ((143 : ℝ) / 10) *
      (Real.log 2 + (Real.log (C₀ / 2) / Real.log 3 + 1) * H₁)) / (1 - ((143 : ℝ) / 10) * H₁ / Real.log 3)
  set K_cap : ℕ := ⌈Real.exp (Real.log 2 + (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁)⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hamp h12 htrans => ?_⟩
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  have hmk := sticky_binary_markov_bound hodd hk hcyc hprim hr1 hlt h12 (by norm_num) (by norm_num) htrans
  have hent : Real.log (k : ℝ) ≤ Real.log 2 + (r : ℝ) * H₁ := by
    change Real.log (k : ℝ) ≤ Real.log 2 + ((r - 1 : ℕ) : ℝ) * H₁ at hmk
    have hr_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
    have hmul := mul_le_mul_of_nonneg_right hr_le hH₁_nn
    linarith
  have hlogn_lt := k_le_of_log_k_le_linear_r hn hodd hk hcyc hr1 hge hC₀ hamp hH₁_nn hH₁_lt hent
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
    Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
  have hr_ub : (r : ℝ) ≤ M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1 := by
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h2 : (3 : ℝ) ^ (r - 1) ≤ (C₀ / 2) * (syrCycleMin n₀ k : ℝ) := by
      have h1R : 2 * (3 : ℝ) ^ (r - 1) ≤ (syrCycleMax n₀ k : ℝ) := by exact_mod_cast h1
      linarith
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt hnmin_pos)] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hlog3_pos)
    rw [mul_div_cancel_right₀ _ (ne_of_gt hlog3_pos), add_div] at hdiv
    have hmon := div_le_div_of_nonneg_right (le_of_lt hlogn_lt) (le_of_lt hlog3_pos)
    dsimp only [M_log]; linarith
  have hk_le : (k : ℝ) ≤ Real.exp (Real.log 2 + (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁) := by
    have h1 : Real.log (k : ℝ) ≤ Real.log 2 + (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁ := by
      have hmul := mul_le_mul_of_nonneg_right hr_ub hH₁_nn
      linarith
    have hexp := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (Nat.cast_pos.mpr hk)] at hexp
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp (Real.log 2 + (M_log / Real.log 3 + Real.log (C₀ / 2) / Real.log 3 + 1) * H₁))
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

/-- **Family A2(b) — Zero-CF Unconditional `False` for Sticky `{1, 2}` Cycles (`R / k ≤ 4 / 1000`, `n_max ≤ 1000 * n_min`)**:
NO primitive nontrivial `{1, 2}`-cycle (arbitrary linear-in-`k` run count `R = α k`, `2 * R ≤ (8 / 1000) * k`)
satisfies `syrCycleMax n₀ k ≤ 1000 * syrCycleMin n₀ k` (Zero-CF proof: `K_max < 270 < 2966`!)! -/
theorem no_nontrivial_cycle_sticky_binary_amp1000 {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hamp : syrCycleMax n₀ k ≤ 1000 * syrCycleMin n₀ k)
    (h12 : ∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2)
    (htrans : (syrCycleTransitionCount n₀ k : ℝ) ≤ (8 / 1000 : ℝ) * (k : ℝ)) : False := by
  have hk2966 : 2966 ≤ k := syracuse_cycle_k_ge_2966_ce hn hodd hk hcyc
  rcases exists_critical_three_adic_scale hn hodd hk hcyc with ⟨r, hr1, hlt, hge⟩
  set q₀ : ℝ := 8 / 1000
  set H₁ : ℝ := q₀ * Real.log (1 / q₀) + (1 - q₀) * Real.log (1 / (1 - q₀))
  have hH₁_ub : H₁ < (470 / 10000 : ℝ) := by
    dsimp only [H₁, q₀]
    have hlog_q : Real.log (1 / (8 / 1000 : ℝ)) < 7 * Real.log 2 := by
      have hp : (1 : ℝ) / (8 / 1000 : ℝ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have hl := Real.log_lt_log (by norm_num) hp
      rw [Real.log_pow] at hl; push_cast at hl; exact hl
    have hlog_1mq : Real.log (1 / (1 - (8 / 1000 : ℝ))) ≤ 8 / 992 := by
      have hrem := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / (1 - (8 / 1000 : ℝ)))
      linarith
    have h2 := log2_lt_693148_ce
    linarith
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁, q₀]
    have h1 : 0 ≤ Real.log (1 / (8 / 1000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (1 - (8 / 1000 : ℝ))) := Real.log_nonneg (by norm_num)
    positivity
  have hH₁_lt : H₁ < (10 : ℝ) * Real.log 3 / 143 := by linarith [log3_gt_1098612_ce]
  have hmk := sticky_binary_markov_bound hodd hk hcyc hprim hr1 hlt h12 (by norm_num) (by norm_num) htrans
  have hent : Real.log (k : ℝ) ≤ Real.log 2 + (r : ℝ) * H₁ := by
    change Real.log (k : ℝ) ≤ Real.log 2 + ((r - 1 : ℕ) : ℝ) * H₁ at hmk
    have hr_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
    linarith [mul_le_mul_of_nonneg_right hr_le hH₁_nn]
  have hampR : (syrCycleMax n₀ k : ℝ) ≤ 1000 * (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hamp
  have hlogn_lt := k_le_of_log_k_le_linear_r hn hodd hk hcyc hr1 hge (by norm_num) hampR hH₁_nn hH₁_lt hent
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog500 : Real.log (500 : ℝ) < 9 * Real.log 2 := by
    have hp : (500 : ℝ) < (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by norm_num) hp
    rw [Real.log_pow] at hl; push_cast at hl; exact hl
  have hden_gt : (38 / 100 : ℝ) < 1 - ((143 : ℝ) / 10) * H₁ / Real.log 3 := by
    have h1 : ((143 : ℝ) / 10) * H₁ / Real.log 3 < 62 / 100 := by
      rw [div_lt_iff₀ hlog3_pos]
      have h3 := log3_gt_1098612_ce
      nlinarith only [hH₁_ub, h3]
    linarith
  have hlogn_ub : Real.log (syrCycleMin n₀ k : ℝ) < 118 := by
    have hnum_lt : 13 * Real.log 10 - Real.log 3 +
        ((143 : ℝ) / 10) * (Real.log 2 + (Real.log ((1000 : ℝ) / 2) / Real.log 3 + 1) * H₁) < 448 / 10 := by
      have h500 : Real.log ((1000 : ℝ) / 2) / Real.log 3 < 569 / 100 := by
        rw [show (1000 : ℝ) / 2 = 500 by norm_num, div_lt_iff₀ hlog3_pos]
        linarith [hlog500, log2_lt_693148_ce, log3_gt_1098612_ce]
      have h1 : (Real.log ((1000 : ℝ) / 2) / Real.log 3 + 1) * H₁ < (669 / 100 : ℝ) * (470 / 10000) := by
        have hpos1 : 0 ≤ Real.log ((1000 : ℝ) / 2) / Real.log 3 + 1 := by
          have : 0 ≤ Real.log ((1000 : ℝ) / 2) := Real.log_nonneg (by norm_num)
          positivity
        nlinarith only [h500, hH₁_ub, hH₁_nn, hpos1]
      linarith [log_ten_lt_ce, log3_gt_1098612_ce, log2_lt_693148_ce]
    have hdiv_lt : (13 * Real.log 10 - Real.log 3 +
        ((143 : ℝ) / 10) * (Real.log 2 + (Real.log ((1000 : ℝ) / 2) / Real.log 3 + 1) * H₁)) /
        (1 - ((143 : ℝ) / 10) * H₁ / Real.log 3) < (448 / 10) / (38 / 100) := by
      have h1 := div_lt_div_of_pos_right hnum_lt (by linarith : 0 < 1 - ((143 : ℝ) / 10) * H₁ / Real.log 3)
      have h2 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 448 / 10) (by norm_num : (0 : ℝ) < 38 / 100) hden_gt
      linarith
    linarith
  have hr_ub : (r : ℝ) < 115 := by
    have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) :=
      Nat.cast_pos.mpr (by have := syrCycleMin_ge_917505_ce hn hodd hk hcyc; omega)
    have h1 : 2 * 3 ^ (r - 1) ≤ syrCycleMax n₀ k := le_trans hge (Nat.sub_le _ _)
    have h2 : (3 : ℝ) ^ (r - 1) ≤ 500 * (syrCycleMin n₀ k : ℝ) := by
      have : 3 ^ (r - 1) ≤ 500 * syrCycleMin n₀ k := by omega
      exact_mod_cast this
    have hlog := Real.log_le_log (by positivity) h2
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hnmin_pos)] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have h3 := log3_gt_1098612_ce
    have h2l := log2_lt_693148_ce
    nlinarith only [hlog, hlogn_ub, hlog500, h3, h2l]
  -- `log k ≤ log 2 + 115 * 0.0470 = 6.10 < 7.97 < log 2966 ≤ log k`!
  have hlog2966 : (797 / 100 : ℝ) < Real.log (k : ℝ) := by
    have h1 : (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (6 : ℕ) < (k : ℝ) := by
      have : 2916 < k := by omega
      exact_mod_cast this
    have hlog := Real.log_lt_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    linarith [log2_gt_693147_ce, log3_gt_1098612_ce]
  have h2l := log2_lt_693148_ce
  nlinarith only [hent, hr_ub, hH₁_ub, hH₁_nn, hlog2966, h2l]

end UnboundedWaveFamilies

end
