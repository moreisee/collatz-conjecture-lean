module

public import Collatz.Core
public import Collatz.Basic
public import Collatz.Terras
public import Collatz.TwoAdic
public import Collatz.CollatzSymbolicEntropyAndParryMME
public import Collatz.FussCatalanStoppingTimeAndWald
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Pairing
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# `2`-Adic Ultrametric Hausdorff Dimension of Collatz & Syracuse Exceptional Sets,
# Exact Lagarias–Weiss (1992) Triple Constants & Mod-3 Markov BRW Collapse,
# Witt-Necklace Periodic-Orbit Sign Law, 6-Regime Periodic-Point Mean Phase Diagram,
# and Exact `2`-Adic Ruelle `2^{-α}` Spectral Gap

This module proves unconditionally (using purely elementary finite sums, ultrametric dyadic
coverings, compactness of `ℤ_[2]`, and single-variable calculus — no measure-theoretic or
infinite-series API):
1. **Part 1**: Elementary ultrametric `2`-adic Hausdorff dimension on `(ℤ_[2], ‖·‖)` for
   Collatz (`E_α`) and Syracuse (`S_β`) exceptional sets:
   - Exact set-theoretic identity `syracuseExceptionalSet β = collatzExceptionalSet (1 / β) ∩ ℤ_2^×`
     for all `β > 1`, exact Syracuse cylinder diameter `2^{-(S+1)}` (`C(S-1, k-1)` cylinders),
   - Exact Hausdorff dimensions `hausdorffDim (collatzExceptionalSet α) = binEnt2 α` (`0 < α < 1`)
     and `hausdorffDim (syracuseExceptionalSet β) = binEnt2 (1 / β)` (`β > 1`),
   - Exact zero-drift coincidence `dim_H(E_{log 2 / log 3}) = dim_H(S_{log_2 3}) = H_2(log 2 / log 3) ∈ (9499/10000, 9500/10000) < 1`.
2. **Part 2**: Exact Lagarias–Weiss (1992) triple stopping-time constants
   (`γ_T ∈ (52097/1250, 416777/10000)`, `γ_S ∈ (126927/5000, 50771/2000)`,
   `γ_C ∈ (67063/1000, 670631/10000)`) from the unique root `a_* ∈ (609089/1000000, 60909/100000)`
   of `H_nat(a_*) = a_* log 3`, and exact `RW == BRW == mod-3 Markov BRW` algebraic collapse.
3. **Part 3**: Exact Witt-necklace primitive `p`-cycle formula `p * W(p) = ∑_{d ∣ p} μ(p/d) 2^d`,
   exact rational periodic-point sign trichotomy, and Cramér–Stirling decay
   `c_1 p^{-1/2} ρ_*^p ≤ Neg(p) / W(p) ≤ c_2 p^{-1/2} ρ_*^p` (`Pos(p) / W(p) → 1`).
4. **Part 4**: Exact cycle-numerator generating function `((a-2)z - 1) f_p(z) = b z ((1+az)^p - (2+2z)^p)`,
   exact total sum `p * 4^{p-1}` and complementary duality, complete 6-regime asymptotic phase
   diagram of `𝔼_{o(w)=k}[x(w)]` (bridging at `(log 2 / log 3)^-` to Part 1's Hausdorff
   codimension `1 - H_2(log 2 / log 3)`), and exact `2`-adic Ruelle transfer operator `L_T`
   `2^{-α}` spectral gap, sharp eigenfunction, and finite-cylinder exponential mixing.
5. **Part 5**: Master Capstone (`two_adic_hausdorff_lagarias_weiss_and_cycle_means_master`).
-/

@[expose] public section

namespace TwoAdicHausdorffDimensionLagariasWeissAndCycleMeans

open scoped BigOperators

/-! ## Part 0: Binary Entropy & High-Precision Elementary `atanh` Log Certifier -/

section EntropyAndLogCertifier

/-- Natural-logarithm binary entropy `H_nat(p) = -(p log p + (1 - p) log(1 - p))` on `(0, 1)`,
extended continuously by `0` outside `(0, 1)`. -/
noncomputable def binEntNat (p : ℝ) : ℝ :=
  if p ≤ 0 ∨ 1 ≤ p then 0 else -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-- Base-2 binary entropy `H_2(p) = H_nat(p) / log 2`. -/
noncomputable def binEnt2 (p : ℝ) : ℝ :=
  binEntNat p / Real.log 2

theorem binEntNat_symm (p : ℝ) : binEntNat (1 - p) = binEntNat p := by
  unfold binEntNat
  by_cases h : p ≤ 0 ∨ 1 ≤ p
  · have h' : 1 - p ≤ 0 ∨ 1 ≤ 1 - p := by rcases h with h1 | h2 <;> [right; left] <;> linarith
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ (1 - p ≤ 0 ∨ 1 ≤ 1 - p) := by push Not at h ⊢; constructor <;> linarith
    simp only [h, h', ↓reduceIte]
    have hsub : 1 - (1 - p) = p := by ring
    rw [hsub]; ring

theorem binEnt2_symm (p : ℝ) : binEnt2 (1 - p) = binEnt2 p := by
  unfold binEnt2; rw [binEntNat_symm]

theorem binEntNat_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binEntNat p := by
  unfold binEntNat
  have hnot : ¬ (p ≤ 0 ∨ 1 ≤ p) := by push Not; exact ⟨hp0, hp1⟩
  simp only [hnot, ↓reduceIte]
  have h1 : Real.log p < 0 := Real.log_neg hp0 hp1
  have h2 : Real.log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith only [hp0, hp1, h1, h2]

theorem binEntNat_nonneg (p : ℝ) : 0 ≤ binEntNat p := by
  by_cases h : p ≤ 0 ∨ 1 ≤ p
  · unfold binEntNat; simp only [h, ↓reduceIte]; exact le_rfl
  · push Not at h; exact (binEntNat_pos h.1 h.2).le

theorem binEnt2_nonneg (p : ℝ) : 0 ≤ binEnt2 p :=
  div_nonneg (binEntNat_nonneg p) (Real.log_pos (by norm_num)).le

theorem binEnt2_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binEnt2 p :=
  div_pos (binEntNat_pos hp0 hp1) (Real.log_pos (by norm_num))

theorem binEntNat_le_log_two (p : ℝ) : binEntNat p ≤ Real.log 2 := by
  by_cases h : p ≤ 0 ∨ 1 ≤ p
  · unfold binEntNat; simp only [h, ↓reduceIte]; exact (Real.log_pos (by norm_num)).le
  · push Not at h
    obtain ⟨hp0, hp1⟩ := h
    have h1mp : 0 < 1 - p := by linarith
    unfold binEntNat
    have hnot : ¬ (p ≤ 0 ∨ 1 ≤ p) := by push Not; exact ⟨hp0, hp1⟩
    simp only [hnot, ↓reduceIte]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) hp0.ne'] at h1
    rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub,
      Real.log_mul (by norm_num) h1mp.ne'] at h2
    have hmul1 : p * (-(Real.log 2 + Real.log p)) ≤ p * (1 / (2 * p) - 1) :=
      mul_le_mul_of_nonneg_left h1 hp0.le
    have hmul2 : (1 - p) * (-(Real.log 2 + Real.log (1 - p))) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) :=
      mul_le_mul_of_nonneg_left h2 h1mp.le
    have hs1 : p * (1 / (2 * p) - 1) = 1 / 2 - p := by field_simp [hp0.ne']
    have hs2 : (1 - p) * (1 / (2 * (1 - p)) - 1) = 1 / 2 - (1 - p) := by
      field_simp [h1mp.ne']
    linarith only [hmul1, hmul2, hs1, hs2]

theorem binEnt2_le_one (p : ℝ) : binEnt2 p ≤ 1 := by
  unfold binEnt2
  rw [div_le_one (Real.log_pos (by norm_num))]
  exact binEntNat_le_log_two p

theorem binEntNat_half : binEntNat (1 / 2) = Real.log 2 := by
  unfold binEntNat
  have hnot : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 2 : ℝ)) := by norm_num
  simp only [hnot, ↓reduceIte]
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div one_ne_zero (by norm_num), Real.log_one]
  ring

theorem binEnt2_half : binEnt2 (1 / 2) = 1 := by
  unfold binEnt2; rw [binEntNat_half, div_self (Real.log_pos (by norm_num)).ne']

/-- Exact derivative of `binEntNat` on `(0, 1)`: `binEntNat'(p) = log((1 - p) / p)`. -/
theorem hasDerivAt_binEntNat {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt binEntNat (Real.log ((1 - p) / p)) p := by
  have heq : binEntNat =ᶠ[nhds p] fun x => -(x * Real.log x + (1 - x) * Real.log (1 - x)) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with x hx
    unfold binEntNat
    have hnot : ¬ (x ≤ 0 ∨ 1 ≤ x) := by push Not; exact hx
    simp only [hnot, ↓reduceIte]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
  have hd1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log p + p * p⁻¹) p :=
    (hasDerivAt_id p).fun_mul (Real.hasDerivAt_log hp0.ne')
  have hd1m : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hdlog1m : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((1 - p)⁻¹ * (-1)) p := by
    have h := hd1m.log (show 1 - p ≠ 0 by linarith)
    rwa [div_eq_mul_inv, mul_comm] at h
  have hd2 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log (1 - x))
      ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1))) p :=
    hd1m.fun_mul hdlog1m
  have hsum := (hd1.fun_add hd2).fun_neg
  have hval : -(1 * Real.log p + p * p⁻¹ + ((-1) * Real.log (1 - p) + (1 - p) * ((1 - p)⁻¹ * (-1)))) =
      Real.log ((1 - p) / p) := by
    rw [mul_inv_cancel₀ hp0.ne', ← mul_assoc, mul_inv_cancel₀ (show 1 - p ≠ 0 by linarith),
      Real.log_div (show 1 - p ≠ 0 by linarith) hp0.ne']
    ring
  rwa [hval] at hsum

/-- `binEntNat` is strictly increasing on `(0, 1/2]` and strictly decreasing on `[1/2, 1)`. -/
theorem binEntNat_strictMonoOn : StrictMonoOn binEntNat (Set.Ioc 0 (1 / 2 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 (1 / 2))
  · intro x hx
    exact (hasDerivAt_binEntNat hx.1 (by linarith [hx.2])).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_binEntNat hx.1 (by linarith [hx.2])).deriv]
    exact Real.log_pos (by rw [lt_div_iff₀ hx.1]; linarith [hx.2])

theorem binEntNat_strictAntiOn : StrictAntiOn binEntNat (Set.Ico (1 / 2 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico (1 / 2) 1)
  · intro x hx
    exact (hasDerivAt_binEntNat (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_binEntNat (by linarith [hx.1]) hx.2).deriv]
    exact Real.log_neg (div_pos (by linarith [hx.2]) (by linarith [hx.1]))
      (by rw [div_lt_one (by linarith [hx.1])]; linarith [hx.1])

theorem binEnt2_strictMonoOn : StrictMonoOn binEnt2 (Set.Ioc 0 (1 / 2 : ℝ)) := by
  intro x hx y hy hxy
  unfold binEnt2
  exact div_lt_div_of_pos_right (binEntNat_strictMonoOn hx hy hxy) (Real.log_pos (by norm_num))

theorem binEnt2_strictAntiOn : StrictAntiOn binEnt2 (Set.Ico (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold binEnt2
  exact div_lt_div_of_pos_right (binEntNat_strictAntiOn hx hy hxy) (Real.log_pos (by norm_num))

/-- Elementary 3-line binomial entropy upper bound: `C(n, k) ≤ 2^(n * H_2(k/n))` for all `k ≤ n`. -/
theorem choose_le_two_pow_binEnt2 {n k : ℕ} (hk : k ≤ n) :
    (Nat.choose n k : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * binEnt2 ((k : ℝ) / (n : ℝ))) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [binEnt2, binEntNat]
  · by_cases hkn : k = n
    · subst hkn
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      rw [div_self hkpos.ne']
      simp [binEnt2, binEntNat]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hlt : k < n := lt_of_le_of_ne hk hkn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      set p : ℝ := (k : ℝ) / (n : ℝ)
      have hp0 : 0 < p := by dsimp only [p]; positivity
      have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one hnpos]; exact_mod_cast hlt
      have hterm_le : (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
        have hbin := add_pow p (1 - p) n
        rw [add_sub_cancel, one_pow] at hbin
        have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun j => p ^ j * (1 - p) ^ (n - j) * (Nat.choose n j : ℝ))
          (fun j _ => by positivity) hmem
        rw [← hbin] at hle
        linarith only [hle]
      have hpow_eq : p ^ k * (1 - p) ^ (n - k) = (2 : ℝ) ^ (-((n : ℝ) * binEnt2 p)) := by
        have hpos_lhs : 0 < p ^ k * (1 - p) ^ (n - k) := by positivity
        have hlog_lhs : Real.log (p ^ k * (1 - p) ^ (n - k)) = -((n : ℝ) * binEntNat p) := by
          rw [Real.log_mul (pow_pos hp0 k).ne' (pow_pos (by linarith) (n - k)).ne',
            Real.log_pow, Real.log_pow]
          unfold binEntNat
          have hnot : ¬ (p ≤ 0 ∨ 1 ≤ p) := by push Not; exact ⟨hp0, hp1⟩
          simp only [hnot, ↓reduceIte]
          have hk_eq : (k : ℝ) = (n : ℝ) * p := by dsimp only [p]; field_simp [hnpos.ne']
          have hnk_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - p) := by
            rw [Nat.cast_sub hk, hk_eq]; ring
          rw [hk_eq, hnk_eq]; ring
        have hlog_rhs : Real.log ((2 : ℝ) ^ (-((n : ℝ) * binEnt2 p))) = -((n : ℝ) * binEntNat p) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp]
          unfold binEnt2
          have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          field_simp [hl2]
        exact Real.log_injOn_pos hpos_lhs (Real.rpow_pos_of_pos (by norm_num) _) (hlog_lhs.trans hlog_rhs.symm)
      rw [mul_assoc, hpow_eq] at hterm_le
      have hmul := mul_le_mul_of_nonneg_right hterm_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) * binEnt2 p)).le
      rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
      exact hmul

/-- **Exact Elementary `atanh` Taylor Certifier**:
for EVERY `0 ≤ x < 1` and `m : ℕ`:
`2 * ∑_{j < m} x^(2j+1)/(2j+1) ≤ log((1+x)/(1-x)) ≤ 2 * ∑_{j < m} x^(2j+1)/(2j+1) + 2 * x^(2m+1)/((2m+1)*(1 - x^2))`! -/
theorem log_one_add_div_one_sub_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    2 * (∑ j ∈ Finset.range m, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) ≤
      Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (∑ j ∈ Finset.range m, x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) +
        2 * x ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by
  let S : ℝ → ℝ := fun t => 2 * ∑ j ∈ Finset.range m, t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - S t
  have hdf : ∀ t ∈ Set.Icc 0 x, HasDerivAt f (2 * t ^ (2 * m) / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have h1p : 0 < 1 + t := by linarith
    have h1m : 0 < 1 - t := by linarith
    have hd_log : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
      have heq : (fun u : ℝ => Real.log ((1 + u) / (1 - u))) =ᶠ[nhds t]
          fun u => Real.log (1 + u) - Real.log (1 - u) := by
        filter_upwards [Ioo_mem_nhds (show -1 < t by linarith) ht1] with u hu
        exact Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
      refine HasDerivAt.congr_of_eventuallyEq ?_ heq
      have h1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) ((1 + t)⁻¹ * 1) t := by
        have hadd : HasDerivAt (fun u : ℝ => 1 + u) (1 : ℝ) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
        have h := hadd.log h1p.ne'
        rwa [div_eq_mul_inv, mul_comm] at h
      have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((1 - t)⁻¹ * (-1)) t := by
        have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1 : ℝ) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        have h := hsub.log h1m.ne'
        rwa [div_eq_mul_inv, mul_comm] at h
      have hsub := h1.fun_sub h2
      have hval : (1 + t)⁻¹ * 1 - (1 - t)⁻¹ * (-1) = 2 / (1 - t ^ 2) := by
        have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
        field_simp [h1p.ne', h1m.ne', hne]; ring
      rwa [hval] at hsub
    have hd_S : HasDerivAt S (2 * ∑ j ∈ Finset.range m, t ^ (2 * j)) t := by
      have hterm : ∀ j ∈ Finset.range m,
          HasDerivAt (fun u : ℝ => u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)) (t ^ (2 * j)) t := by
        intro j _
        have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        have hp := (hasDerivAt_pow (2 * j + 1) t).div_const ((2 * j + 1 : ℕ) : ℝ)
        have hval : ((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j + 1 - 1) / ((2 * j + 1 : ℕ) : ℝ) = t ^ (2 * j) := by
          rw [Nat.add_sub_cancel]; field_simp [hne]
        rwa [hval] at hp
      have hsum : HasDerivAt (fun u : ℝ => ∑ j ∈ Finset.range m, u ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))
          (∑ j ∈ Finset.range m, t ^ (2 * j)) t := HasDerivAt.fun_sum hterm
      exact hsum.const_mul 2
    have hgeom : 2 / (1 - t ^ 2) - 2 * ∑ j ∈ Finset.range m, t ^ (2 * j) = 2 * t ^ (2 * m) / (1 - t ^ 2) := by
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
      have hg : (∑ j ∈ Finset.range m, (t ^ 2) ^ j) * (1 - t ^ 2) = 1 - (t ^ 2) ^ m := by
        have := geom_sum_mul (t ^ 2) m
        linarith only [this]
      have hpow : ∀ j : ℕ, t ^ (2 * j) = (t ^ 2) ^ j := fun j => pow_mul t 2 j
      simp_rw [hpow]
      field_simp [hne]
      linarith only [hg]
    simpa [f, hgeom] using hd_log.fun_sub hd_S
  have hf0 : f 0 = 0 := by
    simp [f, S]
  -- Lower bound: `f' ≥ 0` on `[0, x]` ⇒ `f x ≥ f 0 = 0`:
  have hlo : 0 ≤ f x := by
    have hmono : MonotoneOn f (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · intro t ht; exact (hdf t ht).continuousAt.continuousWithinAt
      · intro t ht; exact (hdf t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htIcc : t ∈ Set.Icc 0 x := interior_subset ht
        rw [(hdf t htIcc).deriv]
        have hden : 0 < 1 - t ^ 2 := by nlinarith [htIcc.1, htIcc.2, hx1]
        have hnum : 0 ≤ 2 * t ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg htIcc.1 _)
        exact div_nonneg hnum hden.le
    have hge := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    rwa [hf0] at hge
  -- Upper bound: `g(t) = 2 * t^(2m+1) / ((2m+1)(1 - x^2)) - f(t)` has `g'(t) ≥ 0` on `[0, x]`:
  have hhi : f x ≤ 2 * x ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * (1 - x ^ 2)) := by
    let C : ℝ := 1 - x ^ 2
    have hCpos : 0 < C := by dsimp only [C]; nlinarith
    let g : ℝ → ℝ := fun t => 2 * t ^ (2 * m + 1) / (((2 * m + 1 : ℕ) : ℝ) * C) - f t
    have hdg : ∀ t ∈ Set.Icc 0 x,
        HasDerivAt g (2 * t ^ (2 * m) / C - 2 * t ^ (2 * m) / (1 - t ^ 2)) t := by
      intro t ht
      have hne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hp := ((hasDerivAt_pow (2 * m + 1) t).const_mul 2).div_const (((2 * m + 1 : ℕ) : ℝ) * C)
      have hval : 2 * (((2 * m + 1 : ℕ) : ℝ) * t ^ (2 * m + 1 - 1)) / (((2 * m + 1 : ℕ) : ℝ) * C) =
          2 * t ^ (2 * m) / C := by
        rw [Nat.add_sub_cancel]; field_simp [hne, hCpos.ne']
      rw [hval] at hp
      exact hp.fun_sub (hdf t ht)
    have hmono : MonotoneOn g (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · intro t ht; exact (hdg t ht).continuousAt.continuousWithinAt
      · intro t ht; exact (hdg t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htIcc : t ∈ Set.Icc 0 x := interior_subset ht
        rw [(hdg t htIcc).deriv]
        have hden : C ≤ 1 - t ^ 2 := by dsimp only [C]; nlinarith [htIcc.1, htIcc.2]
        have hnum : 0 ≤ 2 * t ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg htIcc.1 _)
        have hle := div_le_div_of_nonneg_left hnum hCpos hden
        linarith only [hle]
    have hge := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have hg0 : g 0 = 0 := by simp [g, hf0]
    dsimp only [g, C] at hge hg0; linarith only [hge, hg0]
  dsimp only [f, S] at hlo hhi
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- 11-digit certified rational bounds on `Real.log 2` and `Real.log 3`. -/
theorem log_two_and_three_d11_bounds :
    (69314718055 / 100000000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (69314718056 / 100000000000 : ℝ) ∧
    (109861228866 / 100000000000 : ℝ) < Real.log 3 ∧ Real.log 3 < (109861228867 / 100000000000 : ℝ) := by
  have h43 := log_one_add_div_one_sub_bounds (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num) 7
  have h32 := log_one_add_div_one_sub_bounds (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 9
  rw [show ((1 : ℝ) + 1 / 7) / (1 - 1 / 7) = 4 / 3 by norm_num] at h43
  rw [show ((1 : ℝ) + 1 / 5) / (1 - 1 / 5) = 3 / 2 by norm_num] at h32
  have hl2 : Real.log 2 = Real.log (4 / 3 : ℝ) + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl3 : Real.log 3 = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num [Finset.sum_range_succ] at h43 h32
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h43.1, h43.2, h32.1, h32.2, hl2, hl3]

/-- Certified rational bracket for `H_2(log 2 / log 3) ∈ (9499/10000, 9500/10000)`. -/
theorem binEnt2_log2_div_log3_bounds :
    (9499 / 10000 : ℝ) < binEnt2 (Real.log 2 / Real.log 3) ∧
    binEnt2 (Real.log 2 / Real.log 3) < (9500 / 10000 : ℝ) := by
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi⟩ := log_two_and_three_d11_bounds
  have hl2_pos : 0 < Real.log 2 := by linarith only [hl2_lo]
  have hl3_pos : 0 < Real.log 3 := by linarith only [hl3_lo]
  set θ : ℝ := Real.log 2 / Real.log 3
  have hθ_lo : (630929 / 1000000 : ℝ) < θ := by
    dsimp only [θ]; rw [lt_div_iff₀ hl3_pos]; nlinarith only [hl2_lo, hl3_hi]
  have hθ_hi : θ < (630930 / 1000000 : ℝ) := by
    dsimp only [θ]; rw [div_lt_iff₀ hl3_pos]; nlinarith only [hl2_hi, hl3_lo]
  have hmono_lo : binEnt2 (630930 / 1000000 : ℝ) < binEnt2 θ :=
    binEnt2_strictAntiOn ⟨by linarith only [hθ_lo], by linarith only [hθ_hi]⟩ ⟨by norm_num, by norm_num⟩ hθ_hi
  have hmono_hi : binEnt2 θ < binEnt2 (630929 / 1000000 : ℝ) :=
    binEnt2_strictAntiOn ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hθ_lo], by linarith only [hθ_hi]⟩ hθ_lo
  -- Evaluate `binEntNat (630930/10^6)` from below and `binEntNat (630929/10^6)` from above via `atanh`:
  have hlo_eval : (9499 / 10000 : ℝ) < binEnt2 (630930 / 1000000 : ℝ) := by
    set p : ℝ := 630930 / 1000000
    have hx := log_one_add_div_one_sub_bounds (x := (2 * p - 1) / (2 * p + 1)) (by dsimp only [p]; norm_num) (by dsimp only [p]; norm_num) 4
    have hy := log_one_add_div_one_sub_bounds (x := (2 * p - 1) / (3 - 2 * p)) (by dsimp only [p]; norm_num) (by dsimp only [p]; norm_num) 4
    have hrx : (1 + (2 * p - 1) / (2 * p + 1)) / (1 - (2 * p - 1) / (2 * p + 1)) = 2 * p := by dsimp only [p]; norm_num
    have hry : (1 + (2 * p - 1) / (3 - 2 * p)) / (1 - (2 * p - 1) / (3 - 2 * p)) = 1 / (2 * (1 - p)) := by dsimp only [p]; norm_num
    rw [hrx] at hx; rw [hry] at hy
    have hnat_eq : binEntNat p = Real.log 2 - p * Real.log (2 * p) + (1 - p) * Real.log (1 / (2 * (1 - p))) := by
      unfold binEntNat
      have hnot : ¬ (p ≤ 0 ∨ 1 ≤ p) := by dsimp only [p]; norm_num
      simp only [hnot, ↓reduceIte]
      rw [Real.log_mul (by norm_num) (by dsimp only [p]; norm_num),
        Real.log_div one_ne_zero (by dsimp only [p]; norm_num), Real.log_one, zero_sub,
        Real.log_mul (by norm_num) (by dsimp only [p]; norm_num)]
      ring
    norm_num [p, Finset.sum_range_succ] at hx hy
    unfold binEnt2; rw [lt_div_iff₀ hl2_pos, hnat_eq]
    dsimp only [p] at hx hy ⊢
    nlinarith only [hx.2, hy.1, hl2_lo, hl2_hi]
  have hhi_eval : binEnt2 (630929 / 1000000 : ℝ) < (9500 / 10000 : ℝ) := by
    set p : ℝ := 630929 / 1000000
    have hx := log_one_add_div_one_sub_bounds (x := (2 * p - 1) / (2 * p + 1)) (by dsimp only [p]; norm_num) (by dsimp only [p]; norm_num) 4
    have hy := log_one_add_div_one_sub_bounds (x := (2 * p - 1) / (3 - 2 * p)) (by dsimp only [p]; norm_num) (by dsimp only [p]; norm_num) 4
    have hrx : (1 + (2 * p - 1) / (2 * p + 1)) / (1 - (2 * p - 1) / (2 * p + 1)) = 2 * p := by dsimp only [p]; norm_num
    have hry : (1 + (2 * p - 1) / (3 - 2 * p)) / (1 - (2 * p - 1) / (3 - 2 * p)) = 1 / (2 * (1 - p)) := by dsimp only [p]; norm_num
    rw [hrx] at hx; rw [hry] at hy
    have hnat_eq : binEntNat p = Real.log 2 - p * Real.log (2 * p) + (1 - p) * Real.log (1 / (2 * (1 - p))) := by
      unfold binEntNat
      have hnot : ¬ (p ≤ 0 ∨ 1 ≤ p) := by dsimp only [p]; norm_num
      simp only [hnot, ↓reduceIte]
      rw [Real.log_mul (by norm_num) (by dsimp only [p]; norm_num),
        Real.log_div one_ne_zero (by dsimp only [p]; norm_num), Real.log_one, zero_sub,
        Real.log_mul (by norm_num) (by dsimp only [p]; norm_num)]
      ring
    norm_num [p, Finset.sum_range_succ] at hx hy
    unfold binEnt2; rw [div_lt_iff₀ hl2_pos, hnat_eq]
    dsimp only [p] at hx hy ⊢
    nlinarith only [hx.1, hy.2, hl2_lo, hl2_hi]
  exact ⟨lt_trans hlo_eval hmono_lo, lt_trans hmono_hi hhi_eval⟩

end EntropyAndLogCertifier

/-! ## Part 1: Ultrametric `2`-Adic Hausdorff Dimension of Collatz & Syracuse Exceptional Sets -/

section TwoAdicHausdorffDimension

/-- Dyadic `2`-adic cylinder of depth `n` and residue `r`: `{z : ℤ_[2] | 2^n ∣ (z - r)}`. -/
def dyadicCyl (n r : ℕ) : Set ℤ_[2] :=
  {z : ℤ_[2] | (2 : ℤ_[2]) ^ n ∣ (z - (r : ℤ_[2]))}

/-- Exact equivalence between dyadic cylinders and metric closed balls of radius `2^{-n}` in `ℤ_[2]`. -/
theorem dyadicCyl_eq_closedBall (n r : ℕ) :
    dyadicCyl n r = Metric.closedBall (r : ℤ_[2]) ((1 / 2 : ℝ) ^ n) := by
  ext z
  simp only [dyadicCyl, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm]
  have hpow : ((1 / 2 : ℝ) ^ n) = ((2 : ℕ) : ℝ) ^ (-(n : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]; norm_num
  rw [hpow, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  simp

theorem isOpen_dyadicCyl (n r : ℕ) : IsOpen (dyadicCyl n r) := by
  rw [dyadicCyl_eq_closedBall]
  exact IsUltrametricDist.isOpen_closedBall (r : ℤ_[2]) (by positivity)

theorem isClosed_dyadicCyl (n r : ℕ) : IsClosed (dyadicCyl n r) := by
  rw [dyadicCyl_eq_closedBall]
  exact Metric.isClosed_closedBall

theorem norm_sub_le_of_mem_dyadicCyl {n r : ℕ} {x y : ℤ_[2]}
    (hx : x ∈ dyadicCyl n r) (hy : y ∈ dyadicCyl n r) :
    ‖x - y‖ ≤ (1 / 2 : ℝ) ^ n := by
  rw [dyadicCyl_eq_closedBall] at hx hy
  have hdist : dist x y ≤ max (dist x (r : ℤ_[2])) (dist (r : ℤ_[2]) y) :=
    IsUltrametricDist.dist_triangle_max x (r : ℤ_[2]) y
  rw [dist_comm (r : ℤ_[2]) y] at hdist
  rw [← dist_eq_norm]
  exact le_trans hdist (max_le (Metric.mem_closedBall.mp hx) (Metric.mem_closedBall.mp hy))

/-- Elementary `s`-dimensional dyadic Hausdorff null-cover predicate on `(ℤ_[2], ‖·‖)`:
for every `ε > 0` and minimum depth `N`, there is a countable dyadic cover of `E` of depth `≥ N`
whose finite prefix sums of `(diam B_i)^s = (2^{-n_i})^s` are all `≤ ε`. -/
def HasHausdorffNullCover (E : Set ℤ_[2]) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ c : ℕ → ℕ × ℕ,
      (∀ i : ℕ, N ≤ (c i).1) ∧
      (∀ z ∈ E, ∃ i : ℕ, z ∈ dyadicCyl (c i).1 (c i).2) ∧
      (∀ M : ℕ, ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c i).1) ^ s ≤ ε)

/-- Elementary ultrametric `2`-adic Hausdorff dimension on `(ℤ_[2], ‖·‖)`. -/
noncomputable def hausdorffDim (E : Set ℤ_[2]) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ HasHausdorffNullCover E s}

theorem hasHausdorffNullCover_mono_set {E F : Set ℤ_[2]} (hEF : E ⊆ F) {s : ℝ}
    (hF : HasHausdorffNullCover F s) : HasHausdorffNullCover E s := by
  intro ε hε N
  obtain ⟨c, hcN, hcov, hsum⟩ := hF ε hε N
  exact ⟨c, hcN, fun z hz => hcov z (hEF hz), hsum⟩

theorem hasHausdorffNullCover_univ_of_gt_one {s : ℝ} (hs : 1 < s) :
    HasHausdorffNullCover (Set.univ : Set ℤ_[2]) s := by
  intro ε hε N
  have hδ : 0 < s - 1 := by linarith
  have hs0 : 0 < s := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℕ := max N (⌈Real.log (4 / ε + 1) / ((s - 1) * Real.log 2)⌉₊ + 1)
  have hKN : N ≤ K := le_max_left _ _
  let c : ℕ → ℕ × ℕ := fun i =>
    if i < 2 ^ K then (K, i) else (K + (i - 2 ^ K) + 1, 0)
  have h2K_bound : (2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ K) ^ s ≤ ε / 4 := by
    have h1 : Real.log (4 / ε + 1) / ((s - 1) * Real.log 2) < (K : ℝ) := by
      have ha := Nat.le_ceil (Real.log (4 / ε + 1) / ((s - 1) * Real.log 2))
      have hKge : ⌈Real.log (4 / ε + 1) / ((s - 1) * Real.log 2)⌉₊ + 1 ≤ K := le_max_right _ _
      have hb : (⌈Real.log (4 / ε + 1) / ((s - 1) * Real.log 2)⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hKge
      linarith only [ha, hb]
    have hmul : Real.log (4 / ε + 1) < (K : ℝ) * ((s - 1) * Real.log 2) := (div_lt_iff₀ (by positivity)).mp h1
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by positivity)] at hexp
    have hpow_eq : (2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ K) ^ s = (Real.exp ((K : ℝ) * ((s - 1) * Real.log 2)))⁻¹ := by
      rw [← Real.exp_neg, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ K),
        Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
      have h2K_exp : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h2K_exp, ← Real.exp_add]; congr 1; ring
    rw [hpow_eq, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h4 : 4 / ε < Real.exp ((K : ℝ) * ((s - 1) * Real.log 2)) := by linarith only [hexp]
    have h4' := (div_lt_iff₀ hε).mp h4
    linarith only [h4']
  refine ⟨c, fun i => ?_, fun z _ => ?_, fun M => ?_⟩
  · dsimp only [c]; split_ifs <;> omega
  · refine ⟨z.appr K, ?_⟩
    have hlt : z.appr K < 2 ^ K := PadicInt.appr_lt z K
    dsimp only [c]; simp only [hlt, ↓reduceIte, dyadicCyl, Set.mem_ofPred_eq]
    exact two_dvd_sub_appr z K
  · have hsplit : ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c i).1) ^ s ≤
        (∑ i ∈ Finset.range (2 ^ K), ((1 / 2 : ℝ) ^ K) ^ s) +
        (∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ (K + j + 1)) ^ s) := by
      have hpart : ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c i).1) ^ s =
          (∑ i ∈ (Finset.range M).filter (fun i => i < 2 ^ K), ((1 / 2 : ℝ) ^ K) ^ s) +
          (∑ i ∈ (Finset.range M).filter (fun i => ¬ (i < 2 ^ K)), ((1 / 2 : ℝ) ^ (K + (i - 2 ^ K) + 1)) ^ s) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun i => i < 2 ^ K)]
        congr 1
        · refine Finset.sum_congr rfl fun i hi => by
            have hlt : i < 2 ^ K := (Finset.mem_filter.mp hi).2
            dsimp only [c]; simp only [hlt, ↓reduceIte]
        · refine Finset.sum_congr rfl fun i hi => by
            have hge : ¬ (i < 2 ^ K) := (Finset.mem_filter.mp hi).2
            dsimp only [c]; simp only [hge, ↓reduceIte]
      rw [hpart]
      apply add_le_add
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ => by positivity)
      · have hinj : ∑ i ∈ (Finset.range M).filter (fun i => ¬ (i < 2 ^ K)),
              ((1 / 2 : ℝ) ^ (K + (i - 2 ^ K) + 1)) ^ s ≤
            ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ (K + j + 1)) ^ s := by
          have hsub : ((Finset.range M).filter (fun i => ¬ (i < 2 ^ K))).image (fun i => i - 2 ^ K) ⊆
              Finset.range M := by
            intro j hj
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
            have hiM := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
            exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le i (2 ^ K)) hiM)
          have heq : ∑ i ∈ (Finset.range M).filter (fun i => ¬ (i < 2 ^ K)),
                ((1 / 2 : ℝ) ^ (K + (i - 2 ^ K) + 1)) ^ s =
              ∑ j ∈ ((Finset.range M).filter (fun i => ¬ (i < 2 ^ K))).image (fun i => i - 2 ^ K),
                ((1 / 2 : ℝ) ^ (K + j + 1)) ^ s := by
            refine (Finset.sum_image (f := fun j => ((1 / 2 : ℝ) ^ (K + j + 1)) ^ s) fun i₁ h1 i₂ h2 hEq => ?_).symm
            have g1 : ¬ (i₁ < 2 ^ K) := (Finset.mem_filter.mp h1).2
            have g2 : ¬ (i₂ < 2 ^ K) := (Finset.mem_filter.mp h2).2
            omega
          rw [heq]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        exact hinj
    have hhead : ∑ _i ∈ Finset.range (2 ^ K), ((1 / 2 : ℝ) ^ K) ^ s ≤ ε / 4 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact h2K_bound
    have htail : ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ (K + j + 1)) ^ s ≤ ε / 4 := by
      have hterm : ∀ j : ℕ, ((1 / 2 : ℝ) ^ (K + j + 1)) ^ s ≤ ((1 / 2 : ℝ) ^ K) ^ s * (1 / 2 : ℝ) ^ (j + 1) := fun j => by
        rw [show K + j + 1 = K + (j + 1) by omega, pow_add, Real.mul_rpow (by positivity) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 := Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 1))
          (pow_le_one₀ (by norm_num) (by norm_num)) hs.le
        rwa [Real.rpow_one] at h1
      have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      have h1 : ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ (K + j + 1)) ^ s ≤ ((1 / 2 : ℝ) ^ K) ^ s := by
        calc ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ (K + j + 1)) ^ s
            ≤ ∑ j ∈ Finset.range M, ((1 / 2 : ℝ) ^ K) ^ s * (1 / 2 : ℝ) ^ (j + 1) :=
              Finset.sum_le_sum fun j _ => hterm j
          _ = ((1 / 2 : ℝ) ^ K) ^ s * (1 - (1 / 2 : ℝ) ^ M) := by rw [← Finset.mul_sum, hgeom M]
          _ ≤ ((1 / 2 : ℝ) ^ K) ^ s := by
              have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ K) ^ s := by positivity
              have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
              nlinarith only [hnn, hp]
      have h2 : ((1 / 2 : ℝ) ^ K) ^ s ≤ (2 : ℝ) ^ K * ((1 / 2 : ℝ) ^ K) ^ s := by
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have hnn : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ K) ^ s := by positivity
        nlinarith only [h2ge1, hnn]
      linarith only [h1, h2, h2K_bound]
    linarith only [hsplit, hhead, htail, hε]

theorem hausdorffDim_nonneg (E : Set ℤ_[2]) : 0 ≤ hausdorffDim E := by
  unfold hausdorffDim
  exact Real.sInf_nonneg fun s hs => hs.1

theorem hausdorffDim_le_one (E : Set ℤ_[2]) : hausdorffDim E ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  unfold hausdorffDim
  refine csInf_le ⟨0, fun s hs => hs.1⟩ ?_
  exact ⟨by linarith, hasHausdorffNullCover_mono_set (Set.subset_univ E) (hasHausdorffNullCover_univ_of_gt_one (by linarith))⟩

theorem hausdorffDim_mono {E F : Set ℤ_[2]} (hEF : E ⊆ F) :
    hausdorffDim E ≤ hausdorffDim F := by
  unfold hausdorffDim
  refine csInf_le_csInf ⟨0, fun s hs => hs.1⟩ ?_ ?_
  · exact ⟨2, by norm_num, hasHausdorffNullCover_mono_set (Set.subset_univ F)
      (hasHausdorffNullCover_univ_of_gt_one (by norm_num))⟩
  · intro s hs; exact ⟨hs.1, hasHausdorffNullCover_mono_set hEF hs.2⟩

theorem hausdorffDim_singleton_eq_zero (z₀ : ℤ_[2]) :
    hausdorffDim ({z₀} : Set ℤ_[2]) = 0 := by
  apply le_antisymm _ (hausdorffDim_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  unfold hausdorffDim
  refine csInf_le ⟨0, fun s hs => hs.1⟩ ⟨hε.le, ?_⟩
  intro δ hδ N
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = max N (⌈Real.log (2 / δ + 1) / (ε * Real.log 2)⌉₊ + 1) := ⟨_, rfl⟩
  have hK_bd : ((1 / 2 : ℝ) ^ K) ^ ε ≤ δ / 2 := by
    have h1 : Real.log (2 / δ + 1) / (ε * Real.log 2) < (K : ℝ) := by
      have ha := Nat.le_ceil (Real.log (2 / δ + 1) / (ε * Real.log 2))
      have hKge : ⌈Real.log (2 / δ + 1) / (ε * Real.log 2)⌉₊ + 1 ≤ K := by rw [hK_def]; exact le_max_right _ _
      have hb : (⌈Real.log (2 / δ + 1) / (ε * Real.log 2)⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hKge
      linarith only [ha, hb]
    have hmul : Real.log (2 / δ + 1) < (K : ℝ) * (ε * Real.log 2) := (div_lt_iff₀ (by positivity)).mp h1
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by positivity)] at hexp
    have hpow : ((1 / 2 : ℝ) ^ K) ^ ε = (Real.exp ((K : ℝ) * (ε * Real.log 2)))⁻¹ := by
      rw [← Real.exp_neg, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ K),
        Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
      congr 1; ring
    rw [hpow, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h2 : 2 / δ < Real.exp ((K : ℝ) * (ε * Real.log 2)) := by linarith only [hexp]
    have h2' := (div_lt_iff₀ hδ).mp h2
    linarith only [h2']
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = (1 / 2 : ℝ) ^ ε := ⟨_, rfl⟩
  have hq_lt1 : q < 1 := by rw [hq_def]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hε
  have hq_pos : 0 < q := by rw [hq_def]; positivity
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = ⌈Real.log 2 / (-Real.log q)⌉₊ + 1 := ⟨_, rfl⟩
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt1
  have hqd_le : q ^ d ≤ 1 / 2 := by
    have h1 : Real.log 2 / (-Real.log q) < (d : ℝ) := by
      have ha := Nat.le_ceil (Real.log 2 / (-Real.log q))
      have hb : (d : ℝ) = (⌈Real.log 2 / (-Real.log q)⌉₊ : ℝ) + 1 := by rw [hd_def]; push_cast; rfl
      linarith only [ha, hb]
    have hmul : Real.log 2 < (d : ℝ) * (-Real.log q) := (div_lt_iff₀ (by linarith only [hlogq_neg])).mp h1
    have hneg : (d : ℝ) * Real.log q < -Real.log 2 := by linarith only [hmul]
    have hexp := Real.exp_lt_exp.mpr hneg
    rw [Real.exp_neg, Real.exp_log (by norm_num), ← Real.log_pow, Real.exp_log (pow_pos hq_pos d)] at hexp
    linarith only [hexp]
  let c : ℕ → ℕ × ℕ := fun i => (K + d * i, z₀.appr (K + d * i))
  refine ⟨c, fun i => ?_, fun z hz => ?_, fun M => ?_⟩
  · dsimp only [c]
    have hNK : N ≤ K := by rw [hK_def]; exact le_max_left _ _
    omega
  · rw [Set.mem_singleton_iff] at hz; rw [hz]
    refine ⟨0, ?_⟩
    dsimp only [c, dyadicCyl, Set.mem_ofPred_eq]
    exact two_dvd_sub_appr z₀ _
  · have hterm : ∀ i : ℕ, ((1 / 2 : ℝ) ^ (K + d * i)) ^ ε ≤ ((1 / 2 : ℝ) ^ K) ^ ε * (1 / 2 : ℝ) ^ i := fun i => by
      rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hrew : ((1 / 2 : ℝ) ^ (d * i)) ^ ε = (q ^ d) ^ i := by
        rw [hq_def,
          ← Real.rpow_natCast (1 / 2 : ℝ) (d * i), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 / 2 : ℝ) ^ ε) d, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (ε * (d : ℝ))) i, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      rw [hrew]
      exact pow_le_pow_left₀ (by positivity) hqd_le i
    have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range n, (1 / 2 : ℝ) ^ i = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    have hsum_le : ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i ≤ 2 := by
      rw [hgeom M]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
      linarith only [hnn]
    calc ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c i).1) ^ ε
        ≤ ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ K) ^ ε * (1 / 2 : ℝ) ^ i :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((1 / 2 : ℝ) ^ K) ^ ε * ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ i := (Finset.mul_sum _ _ _).symm
      _ ≤ (δ / 2) * 2 := mul_le_mul hK_bd hsum_le (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = δ := by ring

/-- Countable stability of `HasHausdorffNullCover` and `hausdorffDim` under `ℕ`-indexed unions. -/
theorem hasHausdorffNullCover_iUnion {E : ℕ → Set ℤ_[2]} {s : ℝ}
    (hE : ∀ m : ℕ, HasHausdorffNullCover (E m) s) :
    HasHausdorffNullCover (⋃ m : ℕ, E m) s := by
  intro ε hε N
  have hchoose : ∀ m : ℕ, ∃ c : ℕ → ℕ × ℕ,
      (∀ i : ℕ, N ≤ (c i).1) ∧
      (∀ z ∈ E m, ∃ i : ℕ, z ∈ dyadicCyl (c i).1 (c i).2) ∧
      (∀ M : ℕ, ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c i).1) ^ s ≤ ε / (2 : ℝ) ^ (m + 1)) :=
    fun m => hE m (ε / (2 : ℝ) ^ (m + 1)) (by positivity) N
  choose c hcN hcov hsum using hchoose
  refine ⟨fun k => c (Nat.unpair k).1 (Nat.unpair k).2, fun k => hcN _ _, ?_, fun M => ?_⟩
  · intro z hz
    obtain ⟨m, hzm⟩ := Set.mem_iUnion.mp hz
    obtain ⟨i, hzi⟩ := hcov m z hzm
    refine ⟨Nat.pair m i, ?_⟩
    simpa [Nat.unpair_pair] using hzi
  · -- Partition `Finset.range M` by `m = (Nat.unpair k).1 < M` and `i = (Nat.unpair k).2 < M`:
    have hle_M : ∀ k ∈ Finset.range M, (Nat.unpair k).1 < M ∧ (Nat.unpair k).2 < M := by
      intro k hk
      have hkM : k < M := Finset.mem_range.mp hk
      exact ⟨lt_of_le_of_lt (Nat.unpair_left_le k) hkM, lt_of_le_of_lt (Nat.unpair_right_le k) hkM⟩
    have hsub : (Finset.range M).image Nat.unpair ⊆ Finset.range M ×ˢ Finset.range M := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hle_M k hk).1, Finset.mem_range.mpr (hle_M k hk).2⟩
    have himg : ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c (Nat.unpair k).1 (Nat.unpair k).2).1) ^ s =
        ∑ p ∈ (Finset.range M).image Nat.unpair, ((1 / 2 : ℝ) ^ (c p.1 p.2).1) ^ s :=
      (Finset.sum_image (f := fun p : ℕ × ℕ => ((1 / 2 : ℝ) ^ (c p.1 p.2).1) ^ s) fun k₁ _ k₂ _ hEq => by
        have := congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) hEq
        simpa [Nat.pair_unpair] using this).symm
    have hgeom : ∀ n : ℕ, ∑ m ∈ Finset.range n, ε / (2 : ℝ) ^ (m + 1) = ε * (1 - (1 / 2 : ℝ) ^ n) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ (1 / 2 : ℝ) n, pow_succ (2 : ℝ) n, one_div_pow]
        field_simp; ring
    calc ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c (Nat.unpair k).1 (Nat.unpair k).2).1) ^ s
        = ∑ p ∈ (Finset.range M).image Nat.unpair, ((1 / 2 : ℝ) ^ (c p.1 p.2).1) ^ s := himg
      _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, ((1 / 2 : ℝ) ^ (c p.1 p.2).1) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ m ∈ Finset.range M, ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c m i).1) ^ s :=
          Finset.sum_product _ _ _
      _ ≤ ∑ m ∈ Finset.range M, ε / (2 : ℝ) ^ (m + 1) :=
          Finset.sum_le_sum fun m _ => hsum m M
      _ = ε * (1 - (1 / 2 : ℝ) ^ M) := hgeom M
      _ ≤ ε := by
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
          nlinarith only [hε, hnn]

theorem hausdorffDim_iUnion_le {E : ℕ → Set ℤ_[2]} {d : ℝ} (hd : 0 ≤ d)
    (hE : ∀ m : ℕ, hausdorffDim (E m) ≤ d) :
    hausdorffDim (⋃ m : ℕ, E m) ≤ d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  unfold hausdorffDim
  refine csInf_le ⟨0, fun s hs => hs.1⟩ ⟨by linarith, hasHausdorffNullCover_iUnion fun m => ?_⟩
  have hlt : hausdorffDim (E m) < d + ε := by linarith [hE m]
  have hne : {s : ℝ | 0 ≤ s ∧ HasHausdorffNullCover (E m) s}.Nonempty :=
    ⟨2, by norm_num, hasHausdorffNullCover_mono_set (Set.subset_univ _) (hasHausdorffNullCover_univ_of_gt_one (by norm_num))⟩
  obtain ⟨s, ⟨hs0, hcov⟩, hslt⟩ := exists_lt_of_csInf_lt hne hlt
  -- Monotonicity of `HasHausdorffNullCover` in `s`:
  intro δ hδ N
  obtain ⟨c, hcN, hEcov, hsum⟩ := hcov δ hδ N
  refine ⟨c, hcN, hEcov, fun M => le_trans ?_ (hsum M)⟩
  refine Finset.sum_le_sum fun i _ => ?_
  exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hslt.le

/-- Similitude invariance of `2`-adic Hausdorff dimension under multiplication by `2^r`. -/
theorem hausdorffDim_mul_two_pow (r : ℕ) (E : Set ℤ_[2]) :
    hausdorffDim ((fun u : ℤ_[2] => (2 : ℤ_[2]) ^ r * u) '' E) = hausdorffDim E := by
  have hiff : ∀ {s : ℝ}, 0 ≤ s →
      (HasHausdorffNullCover ((fun u : ℤ_[2] => (2 : ℤ_[2]) ^ r * u) '' E) s ↔
        HasHausdorffNullCover E s) := by
    intro s hs
    constructor
    · intro hF ε hε N
      obtain ⟨c, hcN, hcov, hsum⟩ := hF (ε / (2 : ℝ) ^ ((r : ℝ) * s)) (by positivity) (N + r)
      have hpick : ∀ i : ℕ, ∃ a : ℕ,
          ∀ u ∈ E, (2 : ℤ_[2]) ^ r * u ∈ dyadicCyl (c i).1 (c i).2 → u ∈ dyadicCyl ((c i).1 - r) a := by
        intro i
        by_cases hex : ∃ u₀ ∈ E, (2 : ℤ_[2]) ^ r * u₀ ∈ dyadicCyl (c i).1 (c i).2
        · obtain ⟨u₀, _, hu₀⟩ := hex
          refine ⟨u₀.appr ((c i).1 - r), fun u _ hu => ?_⟩
          have hdvd_diff : (2 : ℤ_[2]) ^ (c i).1 ∣ ((2 : ℤ_[2]) ^ r * u - (2 : ℤ_[2]) ^ r * u₀) := by
            have h1 : (2 : ℤ_[2]) ^ (c i).1 ∣ ((2 : ℤ_[2]) ^ r * u - ((c i).2 : ℤ_[2])) := hu
            have h2 : (2 : ℤ_[2]) ^ (c i).1 ∣ ((2 : ℤ_[2]) ^ r * u₀ - ((c i).2 : ℤ_[2])) := hu₀
            have hsub := dvd_sub h1 h2
            rwa [show ((2 : ℤ_[2]) ^ r * u - ((c i).2 : ℤ_[2])) - ((2 : ℤ_[2]) ^ r * u₀ - ((c i).2 : ℤ_[2])) =
              (2 : ℤ_[2]) ^ r * u - (2 : ℤ_[2]) ^ r * u₀ by ring] at hsub
          rw [← mul_sub] at hdvd_diff
          have hge : r ≤ (c i).1 := le_trans (Nat.le_add_left r N) (hcN i)
          have hpow : (2 : ℤ_[2]) ^ (c i).1 = (2 : ℤ_[2]) ^ r * (2 : ℤ_[2]) ^ ((c i).1 - r) := by
            rw [← pow_add, Nat.add_sub_of_le hge]
          rw [hpow] at hdvd_diff
          have h2r_ne : (2 : ℤ_[2]) ^ r ≠ 0 := pow_ne_zero r two_ne_zero_padic
          have huu0 : (2 : ℤ_[2]) ^ ((c i).1 - r) ∣ (u - u₀) := (mul_dvd_mul_iff_left h2r_ne).mp hdvd_diff
          have happr : (2 : ℤ_[2]) ^ ((c i).1 - r) ∣ (u₀ - (u₀.appr ((c i).1 - r) : ℤ_[2])) :=
            two_dvd_sub_appr u₀ _
          have hadd := dvd_add huu0 happr
          rwa [show (u - u₀) + (u₀ - (u₀.appr ((c i).1 - r) : ℤ_[2])) = u - (u₀.appr ((c i).1 - r) : ℤ_[2]) by ring] at hadd
        · push Not at hex
          exact ⟨0, fun u hu hmem => absurd hmem (hex u hu)⟩
      choose a ha using hpick
      refine ⟨fun i => ((c i).1 - r, a i), fun i => by have h1 := hcN i; exact Nat.le_sub_of_add_le h1, ?_, fun M => ?_⟩
      · intro u hu
        obtain ⟨i, hi⟩ := hcov ((2 : ℤ_[2]) ^ r * u) ⟨u, hu, rfl⟩
        exact ⟨i, ha i u hu hi⟩
      · have hscale : ∀ i : ℕ,
            ((1 / 2 : ℝ) ^ ((c i).1 - r)) ^ s = (2 : ℝ) ^ ((r : ℝ) * s) * ((1 / 2 : ℝ) ^ (c i).1) ^ s := fun i => by
          have hge : r ≤ (c i).1 := le_trans (Nat.le_add_left r N) (hcN i)
          have h1 : (1 / 2 : ℝ) ^ (c i).1 = (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ ((c i).1 - r) := by
            rw [← pow_add, Nat.add_sub_of_le hge]
          rw [h1, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
          have hinv : (2 : ℝ) ^ ((r : ℝ) * s) * ((1 / 2 : ℝ) ^ r) ^ s = 1 := by
            rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            exact mul_inv_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne'
          rw [hinv, one_mul]
        simp_rw [hscale]
        rw [← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left (hsum M) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((r : ℝ) * s)).le
        rwa [mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((r : ℝ) * s)).ne'] at h1
    · intro hE ε hε N
      obtain ⟨c, hcN, hcov, hsum⟩ := hE ε hε N
      refine ⟨fun i => ((c i).1 + r, 2 ^ r * (c i).2), fun i => le_trans (hcN i) (Nat.le_add_right _ _), ?_, fun M => ?_⟩
      · intro z hz
        obtain ⟨u, hu, rfl⟩ := hz
        obtain ⟨i, hi⟩ := hcov u hu
        refine ⟨i, ?_⟩
        show (2 : ℤ_[2]) ^ ((c i).1 + r) ∣ ((2 : ℤ_[2]) ^ r * u - ((2 ^ r * (c i).2 : ℕ) : ℤ_[2]))
        push_cast
        rw [pow_add, mul_comm ((2 : ℤ_[2]) ^ (c i).1), ← mul_sub]
        exact mul_dvd_mul_left _ hi
      · refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hsum M)
        refine Real.rpow_le_rpow (by positivity) ?_ hs
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right _ _)
  unfold hausdorffDim
  congr 1; ext s
  exact ⟨fun ⟨hs, hc⟩ => ⟨hs, (hiff hs).mp hc⟩, fun ⟨hs, hc⟩ => ⟨hs, (hiff hs).mpr hc⟩⟩

/-- Exact `n`-step `2`-adic Collatz odd count `O_n(z) = ∑_{j < n} collatzBit2 z j`. -/
noncomputable def collatzOddCount2 (n : ℕ) (z : ℤ_[2]) : ℕ :=
  ∑ j ∈ Finset.range n, collatzBit2 z j

/-- `2`-adic Collatz exceptional set of asymptotic odd density `α`:
`E_α = {z : ℤ_[2] | O_n(z) / n → α}`. -/
def collatzExceptionalSet (α : ℝ) : Set ℤ_[2] :=
  {z : ℤ_[2] | Filter.Tendsto (fun n : ℕ => (collatzOddCount2 n z : ℝ) / (n : ℝ)) Filter.atTop (nhds α)}

/-- `n`-step parity word cylinder in `ℤ_[2]` matching `w : Fin n → Bool`. -/
def collatzWordCyl (n : ℕ) (w : Fin n → Bool) : Set ℤ_[2] :=
  {z : ℤ_[2] | ∀ j : Fin n, collatzBit2 z j.val = if w j then 1 else 0}

/-- Exact equivalence: every `n`-step Collatz parity cylinder `collatzWordCyl n w` is a SINGLE
`2`-adic dyadic cylinder `dyadicCyl n r_w` (via `TwoAdic.Phi_dvd_iff` & `TwoAdic.Phi_bijective`)! -/
theorem collatzWordCyl_eq_dyadicCyl (n : ℕ) (w : Fin n → Bool) :
    collatzWordCyl n w = dyadicCyl n ((Psi (packBits n w : ℤ_[2])).appr n) := by
  set z₀ : ℤ_[2] := Psi (packBits n w : ℤ_[2])
  have hPhi_z₀ : Phi z₀ = (packBits n w : ℤ_[2]) := Phi_Psi _
  ext z
  simp only [collatzWordCyl, dyadicCyl, Set.mem_ofPred_eq]
  have hiff1 : (2 : ℤ_[2]) ^ n ∣ (z - (z₀.appr n : ℤ_[2])) ↔ (2 : ℤ_[2]) ^ n ∣ (z - z₀) := by
    have happr : (2 : ℤ_[2]) ^ n ∣ (z₀ - (z₀.appr n : ℤ_[2])) := two_dvd_sub_appr z₀ n
    constructor
    · intro h
      have hsub := dvd_sub h happr
      rwa [show (z - (z₀.appr n : ℤ_[2])) - (z₀ - (z₀.appr n : ℤ_[2])) = z - z₀ by ring] at hsub
    · intro h
      have hadd := dvd_add h happr
      rwa [show (z - z₀) + (z₀ - (z₀.appr n : ℤ_[2])) = z - (z₀.appr n : ℤ_[2]) by ring] at hadd
  rw [hiff1, ← Phi_dvd_iff n z z₀, two_pow_dvd_iff_toZModPow, hPhi_z₀, toZModPow_Phi z n]
  have hmod_iff : ((phiNat z n : ℕ) : ZMod (2 ^ n)) = ((packBits n w : ℕ) : ZMod (2 ^ n)) ↔
      phiNat z n = packBits n w := by
    rw [ZMod.natCast_eq_natCast_iff']
    rw [Nat.mod_eq_of_lt (phiNat_lt z n), Nat.mod_eq_of_lt (packBits_lt n w)]
  have hcast : (PadicInt.toZModPow n (packBits n w : ℤ_[2])) = ((packBits n w : ℕ) : ZMod (2 ^ n)) := by
    simp
  rw [hcast, hmod_iff, phiNat_eq_packBits z n]
  constructor
  · intro hw
    congr 1; funext j
    have hj := hw j
    rw [collatzBit2_eq_appr j.isLt] at hj
    cases h1 : compParityVec n (z.appr n) j <;> cases h2 : w j <;> simp [h1, h2] at hj ⊢
  · intro hEq j
    have hfun := congrFun (packBits_injective n hEq) j
    rw [collatzBit2_eq_appr j.isLt, hfun]

/-- Every `z : ℤ_[2]` lies in `collatzWordCyl n (fun j => decide (collatzBit2 z j.val = 1))`,
and on `collatzWordCyl n w`, `collatzOddCount2 n z = (Finset.univ.filter (fun j => w j = true)).card`. -/
private theorem collatzOddCount2_eq_card_on_cyl {n : ℕ} {w : Fin n → Bool} {z : ℤ_[2]}
    (hz : z ∈ collatzWordCyl n w) :
    collatzOddCount2 n z = ((Finset.univ : Finset (Fin n)).filter (fun j => w j = true)).card := by
  unfold collatzOddCount2
  rw [← Fin.sum_univ_eq_sum_range (fun j => collatzBit2 z j) n]
  have h1 : ∀ j : Fin n, collatzBit2 z j.val = if w j = true then 1 else 0 := fun j => by
    have := hz j; cases hw : w j <;> simp [hw] at this ⊢ <;> exact this
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_boole, Nat.cast_id]

/-- **Upper Bound (`hausdorffDim_collatzExceptionalSet_le`)**:
for EVERY `0 < α < 1`, `hausdorffDim (collatzExceptionalSet α) ≤ binEnt2 α`! -/
theorem hausdorffDim_collatzExceptionalSet_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    hausdorffDim (collatzExceptionalSet α) ≤ binEnt2 α := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set s : ℝ := binEnt2 α + ε
  have hs0 : 0 ≤ s := by dsimp only [s]; linarith [binEnt2_nonneg α]
  unfold hausdorffDim
  refine csInf_le ⟨0, fun t ht => ht.1⟩ ⟨hs0, ?_⟩
  -- Pick `η > 0` so `binEnt2 p ≤ binEnt2 α + ε / 2` for all `|p - α| ≤ η`:
  have hcont : ContinuousAt binEnt2 α := by
    unfold binEnt2
    exact (hasDerivAt_binEntNat hα0 hα1).continuousAt.div_const (Real.log 2)
  have hnhds := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  obtain ⟨δ, hδpos, hδball⟩ := hnhds
  set η : ℝ := min (δ / 2) (min α (1 - α) / 2)
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hent_le : ∀ p : ℝ, |p - α| ≤ η → binEnt2 p ≤ binEnt2 α + ε / 2 := by
    intro p hp
    have hlt : dist p α < δ := by
      rw [Real.dist_eq]; exact lt_of_le_of_lt hp (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h1 := hδball hlt
    rw [Real.dist_eq] at h1
    linarith only [(abs_lt.mp h1).2]
  intro γ hγ N
  set q : ℝ := (2 : ℝ) ^ (-(ε / 2))
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  -- Elementary bound `(n + 1) * q^n ≤ (q^(1/2))^n` for large `n`, so `∑_{n ≥ N₁} (n + 1) * q^n ≤ γ`:
  set r : ℝ := (2 : ℝ) ^ (-(ε / 4))
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt1 : r < 1 := by dsimp only [r]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq_eq_r2 : q = r ^ 2 := by
    dsimp only [q, r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
  have hlogr_neg : Real.log r < 0 := Real.log_neg hr_pos hr_lt1
  have hr_dom : ∃ N_dom : ℕ, ∀ n : ℕ, N_dom ≤ n → ((n : ℝ) + 1) * r ^ n ≤ 1 := by
    -- Use `exp(x) ≥ 1 + x + x^2 / 2` for `x = n * (-log r) ≥ 0`:
    set c_r : ℝ := -Real.log r
    have hcr : 0 < c_r := by dsimp only [c_r]; linarith only [hlogr_neg]
    refine ⟨⌈2 / c_r ^ 2 + 2 / c_r⌉₊ + 2, fun n hn => ?_⟩
    have hn_ge : 2 / c_r ^ 2 + 2 / c_r < (n : ℝ) := by
      have ha := Nat.le_ceil (2 / c_r ^ 2 + 2 / c_r)
      have hb : (⌈2 / c_r ^ 2 + 2 / c_r⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith only [ha, hb]
    have hinv : r ^ n = (Real.exp ((n : ℝ) * c_r))⁻¹ := by
      rw [← Real.exp_neg, show -((n : ℝ) * c_r) = (n : ℝ) * Real.log r by dsimp only [c_r]; ring,
        ← Real.log_pow, Real.exp_log (pow_pos hr_pos n)]
    rw [hinv, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    have hexp2 : 1 + (n : ℝ) * c_r + ((n : ℝ) * c_r) ^ 2 / 2 ≤ Real.exp ((n : ℝ) * c_r) := by
      have h := Real.sum_le_exp_of_nonneg (show 0 ≤ (n : ℝ) * c_r by positivity) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith only [h]
    have h1 : (n : ℝ) ≤ ((n : ℝ) * c_r) ^ 2 / 2 := by
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2 : 2 / c_r ^ 2 ≤ (n : ℝ) := by
        have : 0 < 2 / c_r := by positivity
        linarith only [hn_ge, this]
      have h3 : 2 ≤ (n : ℝ) * c_r ^ 2 := by have := (div_le_iff₀ (sq_pos_of_pos hcr)).mp h2; linarith only [this]
      nlinarith only [h3, hpos]
    linarith only [hexp2, h1, show 0 ≤ (n : ℝ) * c_r by positivity]
  obtain ⟨N_dom, hN_dom⟩ := hr_dom
  let N₁ : ℕ := max (max N (max 1 N_dom)) (⌈Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r)⌉₊ + 1)
  have hN₁_N : N ≤ N₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN₁_1 : 1 ≤ N₁ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hN₁_dom : N_dom ≤ N₁ := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hrN₁_le : r ^ N₁ / (1 - r) ≤ γ := by
    have h1 : Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r) < (N₁ : ℝ) := by
      have ha := Nat.le_ceil (Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r))
      have hge : ⌈Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r)⌉₊ + 1 ≤ N₁ := le_max_right _ _
      have hb : (⌈Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r)⌉₊ : ℝ) + 1 ≤ (N₁ : ℝ) := by exact_mod_cast hge
      linarith only [ha, hb]
    have hmul : Real.log (2 / (γ * (1 - r)) + 1) < (N₁ : ℝ) * (-Real.log r) :=
      (div_lt_iff₀ (by linarith only [hlogr_neg])).mp h1
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by positivity)] at hexp
    have hinv : r ^ N₁ = (Real.exp ((N₁ : ℝ) * (-Real.log r)))⁻¹ := by
      rw [← Real.exp_neg, show -((N₁ : ℝ) * (-Real.log r)) = (N₁ : ℝ) * Real.log r by ring,
        ← Real.log_pow, Real.exp_log (pow_pos hr_pos N₁)]
    rw [hinv, div_le_iff₀ (by linarith only [hr_lt1]), inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h2 : 2 / (γ * (1 - r)) < Real.exp ((N₁ : ℝ) * (-Real.log r)) := by linarith only [hexp]
    have h2' := (div_lt_iff₀ (by positivity : 0 < γ * (1 - r))).mp h2
    linarith only [h2']
  -- For each level `n = N₁ + m`, list all "good" words `|o(w)/n - α| ≤ η`:
  let goodWords (n : ℕ) : Finset (Fin n → Bool) :=
    (Finset.univ : Finset (Fin n → Bool)).filter
      (fun w => |(((Finset.univ : Finset (Fin n)).filter (fun j => w j = true)).card : ℝ) / (n : ℝ) - α| ≤ η)
  have hgood_card : ∀ n : ℕ, N₁ ≤ n →
      (goodWords n).card * ((1 / 2 : ℝ) ^ n) ^ s ≤ r ^ n := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans hN₁_1 hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    -- Partition `goodWords n` by odd count `k ∈ Finset.range (n + 1)`:
    have hcard_le : ((goodWords n).card : ℝ) ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (binEnt2 α + ε / 2)) := by
      let goodK : Finset ℕ := (Finset.range (n + 1)).filter (fun k : ℕ => |(k : ℝ) / (n : ℝ) - α| ≤ η)
      have hbi : goodWords n = goodK.biUnion
          (fun k => (Finset.univ : Finset (Fin n → Bool)).filter
            (fun w => ((Finset.univ : Finset (Fin n)).filter (fun j => w j = true)).card = k)) := by
        ext w; simp only [goodWords, goodK, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro h
          refine ⟨((Finset.univ : Finset (Fin n)).filter (fun j => w j = true)).card,
            ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))), h⟩, rfl⟩
        · rintro ⟨k, ⟨_, hk⟩, hEq⟩; rwa [hEq]
      have hcard_eq : (goodWords n).card = ∑ k ∈ goodK, Nat.choose n k := by
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun k _ => ?_
          -- Standard bijection: `Fin n → Bool` with `k` trues ↔ `Finset.powersetCard k (Finset.univ : Finset (Fin n))`:
          have hbij : ((Finset.univ : Finset (Fin n → Bool)).filter
              (fun w => ((Finset.univ : Finset (Fin n)).filter (fun j => w j = true)).card = k)).card =
              (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
            refine Finset.card_bij (fun w _ => (Finset.univ : Finset (Fin n)).filter (fun j => w j = true)) ?_ ?_ ?_
            · intro w hw
              exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
            · intro w₁ _ w₂ _ hEq
              funext j
              have hmem := Finset.ext_iff.mp hEq j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
              cases h1 : w₁ j <;> cases h2 : w₂ j <;> simp [h1, h2] at hmem ⊢
            · intro A hA
              refine ⟨fun j => decide (j ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have hfilt : (Finset.univ : Finset (Fin n)).filter (fun j => decide (j ∈ A) = true) = A := by
                  ext j; simp
                rw [hfilt]; exact (Finset.mem_powersetCard.mp hA).2
              · ext j; simp
          rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        · intro k₁ _ k₂ _ hne
          exact Finset.disjoint_left.mpr fun w h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hcard_eq, Nat.cast_sum]
      calc ∑ k ∈ goodK, (Nat.choose n k : ℝ)
          ≤ ∑ _k ∈ goodK, (2 : ℝ) ^ ((n : ℝ) * (binEnt2 α + ε / 2)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)
            have hk_eta : |(k : ℝ) / (n : ℝ) - α| ≤ η := (Finset.mem_filter.mp hk).2
            exact le_trans (choose_le_two_pow_binEnt2 hk_le)
              (Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_left (hent_le _ hk_eta) (Nat.cast_nonneg n)))
        _ = (goodK.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (binEnt2 α + ε / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (binEnt2 α + ε / 2)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hle : goodK.card ≤ n + 1 := le_trans (Finset.card_filter_le _ _) (by simp)
            have hleR : (goodK.card : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hle
            simpa only [Nat.cast_add, Nat.cast_one] using hleR
    have hpow_comb : (2 : ℝ) ^ ((n : ℝ) * (binEnt2 α + ε / 2)) * ((1 / 2 : ℝ) ^ n) ^ s = q ^ n := by
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      dsimp only [q, s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    calc ((goodWords n).card : ℝ) * ((1 / 2 : ℝ) ^ n) ^ s
        ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (binEnt2 α + ε / 2)) * ((1 / 2 : ℝ) ^ n) ^ s :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ((n : ℝ) + 1) * q ^ n := by rw [mul_assoc, hpow_comb]
      _ = (((n : ℝ) + 1) * r ^ n) * r ^ n := by rw [hq_eq_r2, ← pow_mul, mul_comm 2 n, pow_mul]; ring
      _ ≤ 1 * r ^ n := mul_le_mul_of_nonneg_right (hN_dom n (le_trans hN₁_dom hn)) (by positivity)
      _ = r ^ n := one_mul _
  -- Build a `ℕ`-indexed cover via `Nat.unpair`: index `(m, j)` picks the `j`-th element of `goodWords (N₁ + m)` if `j < card`, else dummy cylinder `(N₁ + m + j + 1, 0)`:
  -- Wait: for dummy cylinders to contribute `0`, simply cover each level `n = N₁ + m` with a finite-index cover (using `c_m` with `0` tail for `goodWords`? Better: put dummy cylinders at depth `L_m + j` with negligible sum `≤ γ / 2^(m+2)`!):
  have hlevel : ∀ m : ℕ, ∃ c_m : ℕ → ℕ × ℕ,
      (∀ i : ℕ, N ≤ (c_m i).1) ∧
      (∀ w ∈ goodWords (N₁ + m), ∃ i : ℕ, collatzWordCyl (N₁ + m) w = dyadicCyl (c_m i).1 (c_m i).2) ∧
      (∀ M : ℕ, ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c_m i).1) ^ s ≤
        r ^ (N₁ + m) + (γ / 2) / (2 : ℝ) ^ (m + 1)) := by
    intro m
    set n := N₁ + m
    let L := (goodWords n).toList
    have hL_len : L.length = (goodWords n).card := Finset.length_toList _
    -- Use singleton cover for dummy tail `i ≥ L.length` with budget `(γ / 2) / 2^(m + 1)`:
    have htail_cov : ∃ t : ℕ → ℕ × ℕ, (∀ i : ℕ, N ≤ (t i).1) ∧
        (∀ M : ℕ, ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (t i).1) ^ s ≤ (γ / 2) / (2 : ℝ) ^ (m + 1)) := by
      have hs_pos : 0 < s := by dsimp only [s]; linarith [binEnt2_nonneg α]
      have h0 := hausdorffDim_singleton_eq_zero (0 : ℤ_[2])
      have hcov0 : HasHausdorffNullCover ({0} : Set ℤ_[2]) s := by
        have hlt : hausdorffDim ({0} : Set ℤ_[2]) < s := by rw [h0]; exact hs_pos
        have hne : {u : ℝ | 0 ≤ u ∧ HasHausdorffNullCover ({0} : Set ℤ_[2]) u}.Nonempty :=
          ⟨2, by norm_num, hasHausdorffNullCover_mono_set (Set.subset_univ _) (hasHausdorffNullCover_univ_of_gt_one (by norm_num))⟩
        obtain ⟨u, ⟨_, hu⟩, hult⟩ := exists_lt_of_csInf_lt hne hlt
        intro δ' hδ' N'
        obtain ⟨c0, hc0N, hc0cov, hc0sum⟩ := hu δ' hδ' N'
        refine ⟨c0, hc0N, hc0cov, fun M => le_trans (Finset.sum_le_sum fun i _ =>
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hult.le) (hc0sum M)⟩
      obtain ⟨t, htN, _, hcov_sum⟩ := hcov0 ((γ / 2) / (2 : ℝ) ^ (m + 1)) (by positivity) N
      exact ⟨t, htN, hcov_sum⟩
    obtain ⟨t, htN, hcov_sum⟩ := htail_cov
    let c_m : ℕ → ℕ × ℕ := fun i =>
      if h : i < L.length then (n, (Psi (packBits n (L[i]'h) : ℤ_[2])).appr n) else t (i - L.length)
    refine ⟨c_m, fun i => ?_, fun w hw => ?_, fun M => ?_⟩
    · dsimp only [c_m]; split_ifs with h
      · exact le_trans hN₁_N (Nat.le_add_right N₁ m)
      · exact htN _
    · have hwL : w ∈ L := Finset.mem_toList.mpr hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwL
      refine ⟨i, ?_⟩
      dsimp only [c_m]; simp only [hi, ↓reduceDIte]
      exact collatzWordCyl_eq_dyadicCyl n _
    · rw [← Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun i => i < L.length)]
      apply add_le_add
      · have h1 : ∑ i ∈ (Finset.range M).filter (fun i => i < L.length), ((1 / 2 : ℝ) ^ (c_m i).1) ^ s ≤
            ∑ _i ∈ Finset.range L.length, ((1 / 2 : ℝ) ^ n) ^ s := by
          have hcongr : ∑ i ∈ (Finset.range M).filter (fun i => i < L.length), ((1 / 2 : ℝ) ^ (c_m i).1) ^ s =
              ∑ _i ∈ (Finset.range M).filter (fun i => i < L.length), ((1 / 2 : ℝ) ^ n) ^ s :=
            Finset.sum_congr rfl fun i hi => by
              have hlt : i < L.length := (Finset.mem_filter.mp hi).2
              dsimp only [c_m]; simp only [hlt, ↓reduceDIte]
          rw [hcongr]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ => by positivity)
        conv_rhs at h1 => rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hL_len]
        exact le_trans h1 (hgood_card n (Nat.le_add_right N₁ m))
      · have hcongr : ∑ i ∈ (Finset.range M).filter (fun i => ¬ (i < L.length)), ((1 / 2 : ℝ) ^ (c_m i).1) ^ s =
            ∑ i ∈ (Finset.range M).filter (fun i => ¬ (i < L.length)), ((1 / 2 : ℝ) ^ (t (i - L.length)).1) ^ s :=
          Finset.sum_congr rfl fun i hi => by
            have hge : ¬ (i < L.length) := (Finset.mem_filter.mp hi).2
            dsimp only [c_m]; simp only [hge, ↓reduceDIte]
        rw [hcongr]
        have hsub : ((Finset.range M).filter (fun i => ¬ (i < L.length))).image (fun i => i - L.length) ⊆ Finset.range M := by
          intro j hj; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le i L.length) (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
        have himg : ∑ i ∈ (Finset.range M).filter (fun i => ¬ (i < L.length)), ((1 / 2 : ℝ) ^ (t (i - L.length)).1) ^ s =
            ∑ j ∈ ((Finset.range M).filter (fun i => ¬ (i < L.length))).image (fun i => i - L.length), ((1 / 2 : ℝ) ^ (t j).1) ^ s :=
          (Finset.sum_image (f := fun j => ((1 / 2 : ℝ) ^ (t j).1) ^ s) fun i₁ h1 i₂ h2 hEq => by
            have g1 := (Finset.mem_filter.mp h1).2; have g2 := (Finset.mem_filter.mp h2).2; omega).symm
        rw [himg]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (hcov_sum M)
  -- Re-budget `γ / 2` for `hrN₁_le`? Actually let's simply sum `r^(N₁ + m) + (γ / 2) / 2^(m + 1)` — wait: `hrN₁_le` was `≤ γ`! Let's strengthen `N₁` slightly using `4 / (γ * (1 - r))`?
  -- Even cleaner: `r ^ N₁ / (1 - r) ≤ γ / 2` holds if we had `2` inside `log`, wait: `2 / (γ * (1 - r))` ALREADY gave `r ^ N₁ / (1 - r) ≤ γ / 2`! Let's check!
  have hrN₁_half : r ^ N₁ / (1 - r) ≤ γ / 2 := by
    have h1 : Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r) < (N₁ : ℝ) := by
      have ha := Nat.le_ceil (Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r))
      have hge : ⌈Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r)⌉₊ + 1 ≤ N₁ := le_max_right _ _
      have hb : (⌈Real.log (2 / (γ * (1 - r)) + 1) / (-Real.log r)⌉₊ : ℝ) + 1 ≤ (N₁ : ℝ) := by exact_mod_cast hge
      linarith only [ha, hb]
    have hmul : Real.log (2 / (γ * (1 - r)) + 1) < (N₁ : ℝ) * (-Real.log r) :=
      (div_lt_iff₀ (by linarith only [hlogr_neg])).mp h1
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (by positivity)] at hexp
    have hinv : r ^ N₁ = (Real.exp ((N₁ : ℝ) * (-Real.log r)))⁻¹ := by
      rw [← Real.exp_neg, show -((N₁ : ℝ) * (-Real.log r)) = (N₁ : ℝ) * Real.log r by ring,
        ← Real.log_pow, Real.exp_log (pow_pos hr_pos N₁)]
    rw [hinv, div_le_iff₀ (by linarith only [hr_lt1]), inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have h2 : 2 / (γ * (1 - r)) < Real.exp ((N₁ : ℝ) * (-Real.log r)) := by linarith only [hexp]
    have h2' := (div_lt_iff₀ (by positivity : 0 < γ * (1 - r))).mp h2
    linarith only [h2']
  choose c_m hcN hcov hsum using hlevel
  refine ⟨fun k => c_m (Nat.unpair k).1 (Nat.unpair k).2, fun k => hcN _ _, ?_, fun M => ?_⟩
  · intro z hz
    have hev := (Metric.tendsto_atTop.mp hz) η hηpos
    obtain ⟨N_z, hNz⟩ := hev
    set m := max N₁ N_z - N₁
    have hm_ge_Nz : N_z ≤ N₁ + m := by dsimp only [m]; omega
    let w : Fin (N₁ + m) → Bool := fun j => decide (collatzBit2 z j.val = 1)
    have hzw : z ∈ collatzWordCyl (N₁ + m) w := fun j => by
      dsimp only [w]
      have hle := collatzBit2_le_one z j.val
      by_cases h1 : collatzBit2 z j.val = 1
      · simp [h1]
      · simp [h1]; omega
    have hw_good : w ∈ goodWords (N₁ + m) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← collatzOddCount2_eq_card_on_cyl hzw]
      have hdist := hNz (N₁ + m) hm_ge_Nz
      rw [Real.dist_eq] at hdist
      exact hdist.le
    obtain ⟨i, hi⟩ := hcov m w hw_good
    refine ⟨Nat.pair m i, ?_⟩
    simpa only [Nat.unpair_pair, ← hi] using hzw
  · have hle_M : ∀ k ∈ Finset.range M, (Nat.unpair k).1 < M ∧ (Nat.unpair k).2 < M := by
      intro k hk; have hkM := Finset.mem_range.mp hk
      exact ⟨lt_of_le_of_lt (Nat.unpair_left_le k) hkM, lt_of_le_of_lt (Nat.unpair_right_le k) hkM⟩
    have hsub : (Finset.range M).image Nat.unpair ⊆ Finset.range M ×ˢ Finset.range M := by
      intro p hp; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hle_M k hk).1, Finset.mem_range.mpr (hle_M k hk).2⟩
    have himg : ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c_m (Nat.unpair k).1 (Nat.unpair k).2).1) ^ s =
        ∑ p ∈ (Finset.range M).image Nat.unpair, ((1 / 2 : ℝ) ^ (c_m p.1 p.2).1) ^ s :=
      (Finset.sum_image (f := fun p : ℕ × ℕ => ((1 / 2 : ℝ) ^ (c_m p.1 p.2).1) ^ s) fun k₁ _ k₂ _ hEq => by
        have := congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) hEq; simpa [Nat.pair_unpair] using this).symm
    have hgeom_r : ∑ m ∈ Finset.range M, r ^ (N₁ + m) ≤ r ^ N₁ / (1 - r) := by
      simp_rw [pow_add]
      rw [← Finset.mul_sum]
      have h1 : ∑ m ∈ Finset.range M, r ^ m = (1 - r ^ M) / (1 - r) := by
        have := geom_sum_mul r M
        have hne : 1 - r ≠ 0 := by linarith only [hr_lt1]
        field_simp [hne]; linarith only [this]
      rw [h1, ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by linarith only [hr_lt1])
      have hnn : 0 ≤ r ^ N₁ := by positivity
      have hrm : 0 ≤ r ^ M := by positivity
      nlinarith only [hnn, hrm]
    have hgeom_2 : ∑ m ∈ Finset.range M, (γ / 2) / (2 : ℝ) ^ (m + 1) ≤ γ / 2 := by
      have hgen : ∀ n : ℕ, ∑ m ∈ Finset.range n, (γ / 2) / (2 : ℝ) ^ (m + 1) = (γ / 2) * (1 - (1 / 2 : ℝ) ^ n) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih, pow_succ (1 / 2 : ℝ) n, pow_succ (2 : ℝ) n, one_div_pow]
          field_simp; ring
      rw [hgen M]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
      nlinarith only [hγ, hnn]
    calc ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c_m (Nat.unpair k).1 (Nat.unpair k).2).1) ^ s
        = ∑ p ∈ (Finset.range M).image Nat.unpair, ((1 / 2 : ℝ) ^ (c_m p.1 p.2).1) ^ s := himg
      _ ≤ ∑ p ∈ Finset.range M ×ˢ Finset.range M, ((1 / 2 : ℝ) ^ (c_m p.1 p.2).1) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ m ∈ Finset.range M, ∑ i ∈ Finset.range M, ((1 / 2 : ℝ) ^ (c_m m i).1) ^ s :=
          Finset.sum_product _ _ _
      _ ≤ ∑ m ∈ Finset.range M, (r ^ (N₁ + m) + (γ / 2) / (2 : ℝ) ^ (m + 1)) :=
          Finset.sum_le_sum fun m _ => hsum m M
      _ = (∑ m ∈ Finset.range M, r ^ (N₁ + m)) + ∑ m ∈ Finset.range M, (γ / 2) / (2 : ℝ) ^ (m + 1) :=
          Finset.sum_add_distrib
      _ ≤ r ^ N₁ / (1 - r) + γ / 2 := add_le_add hgeom_r hgeom_2
      _ ≤ γ / 2 + γ / 2 := add_le_add hrN₁_half le_rfl
      _ = γ := by ring

/-- Bernoulli(`α`) product weight on `Fin n → Bool` (elementary finite-cylinder Frostman mass). -/
noncomputable def bernCylMass (α : ℝ) {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if w i then α else 1 - α

private theorem bernCylMass_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) {n : ℕ} (w : Fin n → Bool) :
    0 ≤ bernCylMass α w :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

private theorem sum_bernCylMass_eq_one (α : ℝ) (n : ℕ) :
    ∑ w : Fin n → Bool, bernCylMass α w = 1 := by
  unfold bernCylMass
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then α else 1 - α)]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, add_sub_cancel, Finset.prod_const_one]

/-- Exact prefix marginal consistency of `bernCylMass`: summing over all extensions `Fin L → Bool`
of a prefix `w : Fin n → Bool` (`n ≤ L`) recovers `bernCylMass α w` identically! -/
private theorem sum_bernCylMass_prefix {α : ℝ} {n L : ℕ} (hnl : n ≤ L) (w : Fin n → Bool) :
    ∑ u ∈ (Finset.univ : Finset (Fin L → Bool)).filter (fun u => ∀ j : Fin n, u ⟨j.val, by omega⟩ = w j),
      bernCylMass α u = bernCylMass α w := by
  obtain ⟨d, rfl⟩ : ∃ d, L = n + d := ⟨L - n, by omega⟩
  let eqv : (Fin (n + d) → Bool) ≃ (Fin n → Bool) × (Fin d → Bool) :=
    { toFun := fun u => (fun i => u ⟨i.val, by omega⟩, fun j => u ⟨n + j.val, by omega⟩)
      invFun := fun p i => if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - n, by omega⟩
      left_inv := fun u => by
        funext i; dsimp only
        split_ifs with h
        · congr 1
        · congr 1; ext; simp; omega
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (n + i.val < n) := by omega
          simp [hnot] }
  have hwt : ∀ u : Fin (n + d) → Bool,
      bernCylMass α u = bernCylMass α (eqv u).1 * bernCylMass α (eqv u).2 := fun u => by
    unfold bernCylMass
    rw [Fin.prod_univ_add]
    rfl
  have hbij : ∑ u ∈ (Finset.univ : Finset (Fin (n + d) → Bool)).filter (fun u => ∀ j : Fin n, u ⟨j.val, by omega⟩ = w j),
        bernCylMass α u =
      ∑ v : Fin d → Bool, bernCylMass α w * bernCylMass α v := by
    refine Finset.sum_bij (fun u _ => (eqv u).2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ h1 u₂ h2 hEq
      apply eqv.injective
      ext i
      · have g1 := (Finset.mem_filter.mp h1).2 i
        have g2 := (Finset.mem_filter.mp h2).2 i
        exact g1.trans g2.symm
      · exact congrFun hEq i
    · intro v _
      refine ⟨eqv.symm (w, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩, ?_⟩
      · dsimp only [eqv]; simp [j.isLt]
      · simp
    · intro u hu
      rw [hwt u]
      have h1 : (eqv u).1 = w := funext fun j => (Finset.mem_filter.mp hu).2 j
      rw [h1]
  rw [hbij, ← Finset.mul_sum, sum_bernCylMass_eq_one, mul_one]

/-- Elementary 4th-moment Chebyshev bound for `Bern(α)` odd count:
`∑_{w : |o(w) - α n| > r} bernCylMass α w ≤ 4 * n^2 / r^4` for ALL `0 ≤ α ≤ 1`, `n : ℕ`, `r > 0`! -/
private theorem bernCylMass_fourth_moment_tail {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∑ w ∈ (Finset.univ : Finset (Fin n → Bool)).filter
        (fun w => r < |(((Finset.univ : Finset (Fin n)).filter (fun j => w j = true)).card : ℝ) - α * (n : ℝ)|),
      bernCylMass α w ≤ 4 * (n : ℝ) ^ 2 / r ^ 4 := by
  let X : Bool → ℝ := fun b => (if b = true then (1 : ℝ) else 0) - α
  have hX_abs : ∀ b : Bool, |X b| ≤ 1 := fun b => by
    cases b <;> simp only [X, ↓reduceIte, Bool.false_eq_true, zero_sub] <;> rw [abs_le] <;> constructor <;> linarith
  have hX_mean : ∑ b : Bool, (if b then α else 1 - α) * X b = 0 := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, X]; ring
  have hX_m2 : ∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 2 ≤ 1 := by
    have h1 : ∀ b : Bool, (if b then α else 1 - α) * (X b) ^ 2 ≤ (if b then α else 1 - α) := fun b => by
      have hsq : (X b) ^ 2 ≤ 1 := by
        calc (X b) ^ 2 = |X b| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hX_abs b) 2
          _ = 1 := one_pow 2
      have hnn : 0 ≤ (if b then α else 1 - α) := by cases b <;> simp <;> linarith
      nlinarith only [hsq, hnn]
    calc ∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 2
        ≤ ∑ b : Bool, (if b then α else 1 - α) := Finset.sum_le_sum fun b _ => h1 b
      _ = 1 := by simp
  have hX_m4 : ∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 4 ≤ 1 := by
    have h1 : ∀ b : Bool, (if b then α else 1 - α) * (X b) ^ 4 ≤ (if b then α else 1 - α) := fun b => by
      have hq : (X b) ^ 4 ≤ 1 := by
        calc (X b) ^ 4 = |X b| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          _ ≤ 1 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (hX_abs b) 4
          _ = 1 := one_pow 4
      have hnn : 0 ≤ (if b then α else 1 - α) := by cases b <;> simp <;> linarith
      nlinarith only [hq, hnn]
    calc ∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 4
        ≤ ∑ b : Bool, (if b then α else 1 - α) := Finset.sum_le_sum fun b _ => h1 b
      _ = 1 := by simp
  -- Exact induction on `n` for `𝔼[(∑ X_i)^4] ≤ 4 * n^2`:
  have hmom24 : ∀ k : ℕ,
      (∑ w : Fin k → Bool, bernCylMass α w * (∑ i : Fin k, X (w i)) ^ 2 ≤ (k : ℝ)) ∧
      (∑ w : Fin k → Bool, bernCylMass α w * (∑ i : Fin k, X (w i)) ^ 4 ≤ 4 * (k : ℝ) ^ 2) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ih2, ih4⟩ := ih
      let eqv : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
        { toFun := fun w => (fun i => w i.castSucc, w (Fin.last k))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun w => by funext i; refine Fin.lastCases ?_ ?_ i <;> [simp; (intro j; simp)]
          right_inv := fun ⟨w, b⟩ => by ext i <;> simp }
      have hwt : ∀ w : Fin (k + 1) → Bool,
          bernCylMass α w = bernCylMass α (eqv w).1 * (if (eqv w).2 then α else 1 - α) := fun w => by
        unfold bernCylMass; exact Fin.prod_univ_castSucc (fun i => if w i then α else 1 - α)
      have hsum_w : ∀ w : Fin (k + 1) → Bool,
          ∑ i : Fin (k + 1), X (w i) = (∑ i : Fin k, X (w i.castSucc)) + X (w (Fin.last k)) := fun w =>
        Fin.sum_univ_castSucc (fun i => X (w i))
      have hstep_sum : ∀ F : ℝ → ℝ → ℝ,
          ∑ w : Fin (k + 1) → Bool, bernCylMass α w * F (∑ i : Fin k, X (w i.castSucc)) (X (w (Fin.last k))) =
          ∑ u : Fin k → Bool, bernCylMass α u *
            ∑ b : Bool, (if b then α else 1 - α) * F (∑ i : Fin k, X (u i)) (X b) := fun F => by
        have hbij : ∑ w : Fin (k + 1) → Bool, bernCylMass α w * F (∑ i : Fin k, X (w i.castSucc)) (X (w (Fin.last k))) =
            ∑ p : (Fin k → Bool) × Bool,
              bernCylMass α p.1 * (if p.2 then α else 1 - α) * F (∑ i : Fin k, X (p.1 i)) (X p.2) :=
          Finset.sum_bij (fun w _ => eqv w) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ hEq => eqv.injective hEq)
            (fun p _ => ⟨eqv.symm p, Finset.mem_univ _, eqv.apply_symm_apply p⟩)
            (fun w _ => by rw [hwt w]; rfl)
        rw [hbij, Fintype.sum_prod_type (γ := ℝ)]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      have h2_new : ∑ w : Fin (k + 1) → Bool, bernCylMass α w * (∑ i : Fin (k + 1), X (w i)) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) := by
        simp_rw [hsum_w]
        rw [hstep_sum (fun S x => (S + x) ^ 2)]
        have hinner : ∀ u : Fin k → Bool,
            ∑ b : Bool, (if b then α else 1 - α) * ((∑ i : Fin k, X (u i)) + X b) ^ 2 ≤
              (∑ i : Fin k, X (u i)) ^ 2 + 1 := fun u => by
          set S := ∑ i : Fin k, X (u i)
          have hexp : ∀ b : Bool, (if b then α else 1 - α) * (S + X b) ^ 2 =
              S ^ 2 * (if b then α else 1 - α) + 2 * S * ((if b then α else 1 - α) * X b) +
              (if b then α else 1 - α) * (X b) ^ 2 := fun b => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hX_mean, mul_zero, add_zero]
          have h1 : ∑ b : Bool, (if b then α else 1 - α) = 1 := by simp
          rw [h1, mul_one]; linarith only [hX_m2]
        calc ∑ u : Fin k → Bool, bernCylMass α u * ∑ b : Bool, (if b then α else 1 - α) * ((∑ i : Fin k, X (u i)) + X b) ^ 2
            ≤ ∑ u : Fin k → Bool, bernCylMass α u * ((∑ i : Fin k, X (u i)) ^ 2 + 1) :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinner u) (bernCylMass_nonneg hα0 hα1 u)
          _ = (∑ u : Fin k → Bool, bernCylMass α u * (∑ i : Fin k, X (u i)) ^ 2) + ∑ u : Fin k → Bool, bernCylMass α u := by
              simp_rw [_root_.mul_add, mul_one, Finset.sum_add_distrib]
          _ ≤ (k : ℝ) + 1 := by rw [sum_bernCylMass_eq_one]; linarith only [ih2]
          _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have h4_new : ∑ w : Fin (k + 1) → Bool, bernCylMass α w * (∑ i : Fin (k + 1), X (w i)) ^ 4 ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
        simp_rw [hsum_w]
        rw [hstep_sum (fun S x => (S + x) ^ 4)]
        have hX_m3_abs : |∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 3| ≤ 1 := by
          calc |∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 3|
              ≤ ∑ b : Bool, |(if b then α else 1 - α) * (X b) ^ 3| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ b : Bool, (if b then α else 1 - α) := by
                refine Finset.sum_le_sum fun b _ => ?_
                have hnn : 0 ≤ (if b then α else 1 - α) := by cases b <;> simp <;> linarith
                rw [abs_mul, abs_of_nonneg hnn, abs_pow]
                have h3 : |X b| ^ 3 ≤ 1 := by
                  calc |X b| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (hX_abs b) 3
                    _ = 1 := one_pow 3
                nlinarith only [hnn, h3]
            _ = 1 := by simp
        -- Note `4 * S * E[X^3]`: `|4 * S * E[X^3]| ≤ 4 * |S| ≤ 2 * S^2 + 2` (by AM-GM)!
        have hinner : ∀ u : Fin k → Bool,
            ∑ b : Bool, (if b then α else 1 - α) * ((∑ i : Fin k, X (u i)) + X b) ^ 4 ≤
              (∑ i : Fin k, X (u i)) ^ 4 + 8 * (∑ i : Fin k, X (u i)) ^ 2 + 3 := fun u => by
          set S := ∑ i : Fin k, X (u i)
          have hexp : ∀ b : Bool, (if b then α else 1 - α) * (S + X b) ^ 4 =
              S ^ 4 * (if b then α else 1 - α) + 4 * S ^ 3 * ((if b then α else 1 - α) * X b) +
              6 * S ^ 2 * ((if b then α else 1 - α) * (X b) ^ 2) +
              4 * S * ((if b then α else 1 - α) * (X b) ^ 3) +
              (if b then α else 1 - α) * (X b) ^ 4 := fun b => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hX_mean, mul_zero, add_zero]
          have h1 : ∑ b : Bool, (if b then α else 1 - α) = 1 := by simp
          rw [h1, mul_one]
          have h6 : 6 * S ^ 2 * (∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 2) ≤ 6 * S ^ 2 := by
            have hnn : 0 ≤ 6 * S ^ 2 := by positivity
            nlinarith only [hnn, hX_m2]
          have h4term : 4 * S * (∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 3) ≤ 2 * S ^ 2 + 2 := by
            have ha : |4 * S * (∑ b : Bool, (if b then α else 1 - α) * (X b) ^ 3)| ≤ 4 * |S| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
              have hnn : 0 ≤ 4 * |S| := by positivity
              nlinarith only [hnn, hX_m3_abs]
            have hle1 := (abs_le.mp ha).2
            have hamgm : 0 ≤ (|S| - 1) ^ 2 := sq_nonneg _
            have hsq : |S| ^ 2 = S ^ 2 := sq_abs S
            nlinarith only [hle1, hamgm, hsq]
          linarith only [h6, h4term, hX_m4]
        calc ∑ u : Fin k → Bool, bernCylMass α u * ∑ b : Bool, (if b then α else 1 - α) * ((∑ i : Fin k, X (u i)) + X b) ^ 4
            ≤ ∑ u : Fin k → Bool, bernCylMass α u * ((∑ i : Fin k, X (u i)) ^ 4 + 8 * (∑ i : Fin k, X (u i)) ^ 2 + 3) :=
              Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hinner u) (bernCylMass_nonneg hα0 hα1 u)
          _ = (∑ u : Fin k → Bool, bernCylMass α u * (∑ i : Fin k, X (u i)) ^ 4) +
              8 * (∑ u : Fin k → Bool, bernCylMass α u * (∑ i : Fin k, X (u i)) ^ 2) +
              3 * (∑ u : Fin k → Bool, bernCylMass α u) := by
              have hrew : ∀ u : Fin k → Bool,
                  bernCylMass α u * ((∑ i : Fin k, X (u i)) ^ 4 + 8 * (∑ i : Fin k, X (u i)) ^ 2 + 3) =
                  bernCylMass α u * (∑ i : Fin k, X (u i)) ^ 4 +
                  8 * (bernCylMass α u * (∑ i : Fin k, X (u i)) ^ 2) +
                  3 * bernCylMass α u := fun u => by ring
              simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ 4 * (k : ℝ) ^ 2 + 8 * (k : ℝ) + 3 := by
              rw [sum_bernCylMass_eq_one]; linarith only [ih4, ih2]
          _ ≤ 4 * ((k + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) k]
      exact ⟨h2_new, h4_new⟩
  -- Markov on `r^4 * 1_{|∑ X_i| > r} ≤ (∑ X_i)^4`:
  have hsum_eq : ∀ w : Fin n → Bool,
      (((Finset.univ : Finset (Fin n)).filter (fun j => w j = true)).card : ℝ) - α * (n : ℝ) =
        ∑ i : Fin n, X (w i) := fun w => by
    dsimp only [X]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_comm (n : ℝ) α]
    congr 1
    rw [Finset.sum_boole]
  rw [le_div_iff₀ (pow_pos hr 4), mul_comm]
  refine le_trans ?_ (hmom24 n).2
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun w hw => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ =>
      mul_nonneg (bernCylMass_nonneg hα0 hα1 w) (by positivity))
  have hgt : r < |∑ i : Fin n, X (w i)| := by
    have h := (Finset.mem_filter.mp hw).2; rwa [hsum_eq w] at h
  have hpow4 : r ^ 4 ≤ (∑ i : Fin n, X (w i)) ^ 4 := by
    calc r ^ 4 ≤ |∑ i : Fin n, X (w i)| ^ 4 := pow_le_pow_left₀ hr.le hgt.le 4
      _ = (∑ i : Fin n, X (w i)) ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  have hnn := bernCylMass_nonneg hα0 hα1 w
  nlinarith only [hpow4, hnn]

/-- Nonnegative finite-union subadditivity for real sums. -/
private theorem sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
      linarith only [h, hnn]
    linarith only [hunion, ih]

/-- **Lower Bound (`hausdorffDim_collatzExceptionalSet_ge`) — Elementary Compact Frostman Proof**:
for EVERY `0 < α < 1`, `binEnt2 α ≤ hausdorffDim (collatzExceptionalSet α)`! -/
theorem hausdorffDim_collatzExceptionalSet_ge {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    binEnt2 α ≤ hausdorffDim (collatzExceptionalSet α) := by
  classical
  unfold hausdorffDim
  refine le_csInf ⟨2, by norm_num, hasHausdorffNullCover_mono_set (Set.subset_univ _)
      (hasHausdorffNullCover_univ_of_gt_one (by norm_num))⟩ ?_
  intro s ⟨hs0, hcov⟩
  by_contra hlt; push Not at hlt
  set δ : ℝ := (binEnt2 α - s) * Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδpos : 0 < δ := mul_pos (by linarith only [hlt]) hlog2
  -- Choose `m₀ ≥ 42` so BOTH `|log(α / (1 - α))| / (m₀ + 1) ≤ δ / 2` AND `∑_{m ≥ m₀} 4 (m+1)^4 / 2^m ≤ 1/2`:
  set L_slope : ℝ := |Real.log (α / (1 - α))|
  let m₀ : ℕ := max 42 (⌈2 * L_slope / δ⌉₊ + 1)
  have hm₀_42 : 42 ≤ m₀ := le_max_left _ _
  have hslope_bd : L_slope / ((m₀ : ℝ) + 1) ≤ δ / 2 := by
    have ha := Nat.le_ceil (2 * L_slope / δ)
    have hge : ⌈2 * L_slope / δ⌉₊ + 1 ≤ m₀ := le_max_right _ _
    have hb : (⌈2 * L_slope / δ⌉₊ : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast hge
    have h1 : 2 * L_slope / δ ≤ (m₀ : ℝ) + 1 := by linarith only [ha, hb]
    have h2 : 2 * L_slope ≤ ((m₀ : ℝ) + 1) * δ := (div_le_iff₀ hδpos).mp h1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m₀ : ℝ) + 1)]
    linarith only [h2]
  -- Elementary bound `4 * (m + 1)^4 ≤ (3/2)^m` for all `m ≥ 42`:
  have h42_pow : ∀ m : ℕ, 42 ≤ m → 4 * ((m : ℝ) + 1) ^ 4 ≤ (3 / 2 : ℝ) ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm42 : 42 ≤ m
      · have h1 := ih hm42
        have hstep : 4 * (((m + 1 : ℕ) : ℝ) + 1) ^ 4 ≤ (3 / 2 : ℝ) * (4 * ((m : ℝ) + 1) ^ 4) := by
          have hmR : (42 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm42
          have hrat : (((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1) ≤ 44 / 43 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; push_cast; linarith only [hmR]
          have hpow4 : ((((m + 1 : ℕ) : ℝ) + 1) / ((m : ℝ) + 1)) ^ 4 ≤ (44 / 43 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hrat 4
          rw [div_pow, div_le_iff₀ (by positivity)] at hpow4
          have h44 : (44 / 43 : ℝ) ^ 4 ≤ 3 / 2 := by norm_num
          nlinarith only [hpow4, h44, show (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 4 by positivity]
        rw [pow_succ (3 / 2 : ℝ) m]; nlinarith only [h1, hstep]
      · have hEq : m + 1 = 42 := by omega
        rw [hEq]; norm_num
  -- Define nested clopen sets `K_M` (`M ≥ m₀`) and compact `K := ⋂ M ≥ m₀, K_M`:
  let goodLevel (M : ℕ) (z : ℤ_[2]) : Prop :=
    ∀ m ∈ Finset.Ico m₀ M, ∀ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
      |(collatzOddCount2 n z : ℝ) / (n : ℝ) - α| ≤ 1 / ((m : ℝ) + 1)
  let K_set (M : ℕ) : Set ℤ_[2] := {z : ℤ_[2] | goodLevel M z}
  let K : Set ℤ_[2] := ⋂ M : ℕ, K_set M
  -- 1. `K ⊆ collatzExceptionalSet α`:
  have hK_sub : K ⊆ collatzExceptionalSet α := by
    intro z hz
    change Filter.Tendsto (fun n : ℕ => (collatzOddCount2 n z : ℝ) / (n : ℝ)) Filter.atTop (nhds α)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let m₁ : ℕ := max m₀ (⌈1 / ε⌉₊ + 1)
    refine ⟨2 ^ m₁, fun n hn => ?_⟩
    set m := Nat.log 2 n
    have hm_ge : m₁ ≤ m := by
      calc m₁ = Nat.log 2 (2 ^ m₁) := (Nat.log_pow (by norm_num) m₁).symm
        _ ≤ Nat.log 2 n := Nat.log_mono_right hn
    have hm_m0 : m₀ ≤ m := le_trans (le_max_left _ _) hm_ge
    have hn_lo : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by
      have : 1 ≤ 2 ^ m₁ := Nat.one_le_two_pow; omega)
    have hn_hi : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hzM := (Set.mem_iInter.mp hz (m + 1)) m (Finset.mem_Ico.mpr ⟨hm_m0, Nat.lt_succ_self m⟩)
      n (Finset.mem_Ico.mpr ⟨hn_lo, hn_hi⟩)
    rw [Real.dist_eq]
    have hlt_eps : 1 / ((m : ℝ) + 1) < ε := by
      have ha := Nat.le_ceil (1 / ε)
      have hge : ⌈1 / ε⌉₊ + 1 ≤ m := le_trans (le_max_right _ _) hm_ge
      have hb : (⌈1 / ε⌉₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hge
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / ε < (m : ℝ) + 1 := by linarith only [ha, hb]
      have := (div_lt_iff₀ hε).mp h1; linarith only [this]
    linarith only [hzM, hlt_eps]
  -- 2. Every `K_set M` is closed (finite union of clopen `collatzWordCyl (2^M) w` cylinders!):
  let wordGood (M : ℕ) (w : Fin (2 ^ M) → Bool) : Prop :=
    ∀ m ∈ Finset.Ico m₀ M, ∀ n ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ),
      |(((Finset.univ : Finset (Fin (2 ^ M))).filter (fun j => j.val < n ∧ w j = true)).card : ℝ) / (n : ℝ) - α| ≤
        1 / ((m : ℝ) + 1)
  have hK_set_eq : ∀ M : ℕ, K_set M =
      ⋃ w ∈ (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter (wordGood M), collatzWordCyl (2 ^ M) w := by
    intro M; ext z
    simp only [K_set, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    let wz : Fin (2 ^ M) → Bool := fun j => decide (collatzBit2 z j.val = 1)
    have hzwz : z ∈ collatzWordCyl (2 ^ M) wz := fun j => by
      dsimp only [wz]; have hle := collatzBit2_le_one z j.val
      by_cases h1 : collatzBit2 z j.val = 1
      · simp [h1]
      · simp [h1]; omega
    have hcnt : ∀ {w : Fin (2 ^ M) → Bool}, z ∈ collatzWordCyl (2 ^ M) w →
        ∀ {n : ℕ}, n ≤ 2 ^ M →
        collatzOddCount2 n z = ((Finset.univ : Finset (Fin (2 ^ M))).filter (fun j => j.val < n ∧ w j = true)).card := by
      intro w hzw n hn
      unfold collatzOddCount2
      have hbij : ((Finset.univ : Finset (Fin (2 ^ M))).filter (fun j => j.val < n ∧ w j = true)).card =
          ((Finset.range n).filter (fun j => collatzBit2 z j = 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          have h := (Finset.mem_filter.mp hj).2
          have hbit := hzw j; simp only [h.2, ↓reduceIte] at hbit
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, hbit⟩
        · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
        · intro j hj
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have h2 : collatzBit2 z j = 1 := (Finset.mem_filter.mp hj).2
          refine ⟨⟨j, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_⟩, rfl⟩
          have hbit := hzw ⟨j, by omega⟩
          cases hw : w ⟨j, by omega⟩
          · simp [hw] at hbit; omega
          · rfl
      rw [hbij, ← Nat.cast_id ((Finset.range n).filter _).card, ← Finset.sum_boole]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hle := collatzBit2_le_one z j
      by_cases h1 : collatzBit2 z j = 1
      · simp [h1]
      · simp [h1]; omega
    constructor
    · intro hz
      refine ⟨wz, fun m hm n hn => ?_, hzwz⟩
      have hn_le : n ≤ 2 ^ M := by
        have hm1 : m + 1 ≤ M := (Finset.mem_Ico.mp hm).2
        have hnlt := (Finset.mem_Ico.mp hn).2
        exact le_trans hnlt.le (Nat.pow_le_pow_right (by norm_num) hm1)
      rw [← hcnt hzwz hn_le]
      exact hz m hm n hn
    · rintro ⟨w, hwg, hzw⟩ m hm n hn
      have hn_le : n ≤ 2 ^ M := by
        have hm1 : m + 1 ≤ M := (Finset.mem_Ico.mp hm).2
        have hnlt := (Finset.mem_Ico.mp hn).2
        exact le_trans hnlt.le (Nat.pow_le_pow_right (by norm_num) hm1)
      rw [hcnt hzw hn_le]
      exact hwg m hm n hn
  have hK_set_closed : ∀ M : ℕ, IsClosed (K_set M) := fun M => by
    rw [hK_set_eq M]
    refine Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun w _ => ?_
    rw [collatzWordCyl_eq_dyadicCyl]; exact isClosed_dyadicCyl _ _
  have hK_compact : IsCompact K := (isClosed_iInter hK_set_closed).isCompact
  -- 3. `Bern(α)` mass of `goodWords M` is `≥ 1 / 2` for EVERY `M`:
  have hmass_ge_half : ∀ M : ℕ,
      (1 / 2 : ℝ) ≤ ∑ w ∈ (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter (wordGood M),
        bernCylMass α w := by
    intro M
    classical
    have hbad_le : ∑ w ∈ (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter (fun w => ¬ wordGood M w),
        bernCylMass α w ≤ 1 / 2 := by
      -- Union bound over `m ∈ Ico m₀ M`, `n ∈ Ico (2^m) (2^(m+1))`:
      let badMN (m n : ℕ) : Finset (Fin (2 ^ M) → Bool) :=
        (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter
          (fun w => 1 / ((m : ℝ) + 1) <
            |(((Finset.univ : Finset (Fin (2 ^ M))).filter (fun j => j.val < n ∧ w j = true)).card : ℝ) / (n : ℝ) - α|)
      have hsub : (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter (fun w => ¬ wordGood M w) ⊆
          (Finset.Ico m₀ M).biUnion (fun m => (Finset.Ico (2 ^ m) (2 ^ (m + 1))).biUnion (fun n => badMN m n)) := by
        intro w hw
        have hnot := (Finset.mem_filter.mp hw).2
        dsimp only [wordGood] at hnot; push Not at hnot
        obtain ⟨m, hm, n, hn, hgt⟩ := hnot
        exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩⟩
      have hmn_bound : ∀ m ∈ Finset.Ico m₀ M, ∀ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
          ∑ w ∈ badMN m n, bernCylMass α w ≤ 4 * ((m : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
        intro m hm n hn
        have hm1 : m + 1 ≤ M := (Finset.mem_Ico.mp hm).2
        have hn_lo : 2 ^ m ≤ n := (Finset.mem_Ico.mp hn).1
        have hn_hi : n < 2 ^ (m + 1) := (Finset.mem_Ico.mp hn).2
        have hn_le : n ≤ 2 ^ M := le_trans hn_hi.le (Nat.pow_le_pow_right (by norm_num) hm1)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn_lo)
        -- Project `badMN m n` to prefixes `u : Fin n → Bool` via `sum_bernCylMass_prefix`:
        let badU : Finset (Fin n → Bool) :=
          (Finset.univ : Finset (Fin n → Bool)).filter
            (fun u => (n : ℝ) / ((m : ℝ) + 1) <
              |(((Finset.univ : Finset (Fin n)).filter (fun j => u j = true)).card : ℝ) - α * (n : ℝ)|)
        have hpart : badMN m n = badU.biUnion
            (fun u => (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter
              (fun w => ∀ j : Fin n, w ⟨j.val, by omega⟩ = u j)) := by
          ext w
          simp only [badMN, badU, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          have hcard_eq : ∀ u : Fin n → Bool, (∀ j : Fin n, w ⟨j.val, by omega⟩ = u j) →
              ((Finset.univ : Finset (Fin (2 ^ M))).filter (fun j => j.val < n ∧ w j = true)).card =
              ((Finset.univ : Finset (Fin n)).filter (fun j => u j = true)).card := by
            intro u hu
            refine Finset.card_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
            · intro j hj
              have h := (Finset.mem_filter.mp hj).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [← hu ⟨j.val, h.1⟩]; exact h.2
            · intro j₁ _ j₂ _ hEq; exact Fin.ext (congrArg (Fin.val (n := n)) hEq)
            · intro j hj
              refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, ?_⟩, rfl⟩
              rw [hu j]; exact (Finset.mem_filter.mp hj).2
          have hdiv_iff : ∀ c : ℝ,
              1 / ((m : ℝ) + 1) < |c / (n : ℝ) - α| ↔ (n : ℝ) / ((m : ℝ) + 1) < |c - α * (n : ℝ)| := fun c => by
            have heq : |c / (n : ℝ) - α| = |c - α * (n : ℝ)| / (n : ℝ) := by
              rw [show c / (n : ℝ) - α = (c - α * (n : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne'],
                abs_div, abs_of_pos hn_pos]
            rw [heq, lt_div_iff₀ hn_pos]; ring_nf
          constructor
          · intro hgt
            let uw : Fin n → Bool := fun j => w ⟨j.val, by omega⟩
            refine ⟨uw, ?_, fun _ => rfl⟩
            rw [← hcard_eq uw (fun _ => rfl), ← hdiv_iff]; exact hgt
          · rintro ⟨u, hu, hwu⟩
            rw [hcard_eq u hwu, hdiv_iff]; exact hu
        rw [hpart, Finset.sum_biUnion]
        · have hpref : ∀ u ∈ badU,
              ∑ w ∈ (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter (fun w => ∀ j : Fin n, w ⟨j.val, by omega⟩ = u j),
                bernCylMass α w = bernCylMass α u := fun u _ => sum_bernCylMass_prefix hn_le u
          rw [Finset.sum_congr rfl hpref]
          have htail := bernCylMass_fourth_moment_tail hα0.le hα1.le n (r := (n : ℝ) / ((m : ℝ) + 1)) (by positivity)
          have hsimp : 4 * (n : ℝ) ^ 2 / ((n : ℝ) / ((m : ℝ) + 1)) ^ 4 =
              4 * ((m : ℝ) + 1) ^ 4 / (n : ℝ) ^ 2 := by
            field_simp [hn_pos.ne', (show (0 : ℝ) < (m : ℝ) + 1 by positivity).ne']
          linarith only [htail, hsimp]
        · intro u₁ _ u₂ _ hne
          exact Finset.disjoint_left.mpr fun w h1 h2 => hne (funext fun j =>
            ((Finset.mem_filter.mp h1).2 j).symm.trans ((Finset.mem_filter.mp h2).2 j))
      calc ∑ w ∈ (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter (fun w => ¬ wordGood M w), bernCylMass α w
          ≤ ∑ w ∈ (Finset.Ico m₀ M).biUnion (fun m => (Finset.Ico (2 ^ m) (2 ^ (m + 1))).biUnion (fun n => badMN m n)),
              bernCylMass α w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => bernCylMass_nonneg hα0.le hα1.le w)
        _ ≤ ∑ m ∈ Finset.Ico m₀ M, ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ∑ w ∈ badMN m n, bernCylMass α w :=
            le_trans (sum_biUnion_le_nonneg _ _ (bernCylMass α) (fun w => bernCylMass_nonneg hα0.le hα1.le w))
              (Finset.sum_le_sum fun m _ =>
                sum_biUnion_le_nonneg _ _ (bernCylMass α) (fun w => bernCylMass_nonneg hα0.le hα1.le w))
        _ ≤ ∑ m ∈ Finset.Ico m₀ M, (3 / 4 : ℝ) ^ m := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm42 : 42 ≤ m := le_trans hm₀_42 (Finset.mem_Ico.mp hm).1
            calc ∑ n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), ∑ w ∈ badMN m n, bernCylMass α w
                ≤ ∑ _n ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (4 * ((m : ℝ) + 1) ^ 4 / ((2 : ℝ) ^ m) ^ 2) := by
                  refine Finset.sum_le_sum fun n hn => le_trans (hmn_bound m hm n hn) ?_
                  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
                  have hle : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
                  exact pow_le_pow_left₀ (by positivity) hle 2
              _ = ((Finset.Ico (2 ^ m) (2 ^ (m + 1))).card : ℝ) * (4 * ((m : ℝ) + 1) ^ 4 / ((2 : ℝ) ^ m) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = 4 * ((m : ℝ) + 1) ^ 4 / (2 : ℝ) ^ m := by
                  rw [Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega,
                    Nat.cast_pow, Nat.cast_ofNat]
                  field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ m).ne']
              _ ≤ (3 / 2 : ℝ) ^ m / (2 : ℝ) ^ m :=
                  div_le_div_of_nonneg_right (h42_pow m hm42) (by positivity)
              _ = (3 / 4 : ℝ) ^ m := by rw [← div_pow]; norm_num
        _ ≤ 1 / 2 := by
            have hsub42 : Finset.Ico m₀ M ⊆ Finset.Ico 42 (max 42 M) :=
              Finset.Ico_subset_Ico hm₀_42 (le_max_right _ _)
            have hsum_34 : ∀ a b : ℕ, a ≤ b → ∑ m ∈ Finset.Ico a b, (3 / 4 : ℝ) ^ m ≤ 4 * (3 / 4 : ℝ) ^ a := by
              intro a b hab
              obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
              have hbij : ∑ m ∈ Finset.Ico a (a + k), (3 / 4 : ℝ) ^ m = (3 / 4 : ℝ) ^ a * ∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun m _ => m - a)
                  (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
                  (fun m₁ h1 m₂ h2 hEq => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
                  (fun j hj => ⟨a + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                  (fun m hm => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Ico.mp hm).1])
              rw [hbij]
              have hgeom : ∑ j ∈ Finset.range k, (3 / 4 : ℝ) ^ j ≤ 4 := by
                have := geom_sum_mul (3 / 4 : ℝ) k
                have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k := by positivity
                linarith only [this, hnn]
              have hnn : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ a := by positivity
              nlinarith only [hgeom, hnn]
            have hle1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun m : ℕ => (3 / 4 : ℝ) ^ m) hsub42 (fun _ _ _ => by positivity)
            have hle2 := hsum_34 42 (max 42 M) (le_max_left _ _)
            have h42_num : 4 * (3 / 4 : ℝ) ^ 42 ≤ 1 / 2 := by norm_num
            linarith only [hle1, hle2, h42_num]
    have htot := sum_bernCylMass_eq_one α (2 ^ M)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (wordGood M)] at htot
    linarith only [htot, hbad_le]
  -- 4. Apply `hcov` with `ε = 1 / 4` and minimum depth `N = 2 ^ m₀`, then extract a finite subcover of compact `K`:
  obtain ⟨c, hcN, hEcov, hsum⟩ := hcov (1 / 4) (by norm_num) (2 ^ m₀)
  have hopen_cov : K ⊆ ⋃ i : ℕ, dyadicCyl (c i).1 (c i).2 := by
    intro z hz
    obtain ⟨i, hi⟩ := hEcov z (hK_sub hz)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨S_fin, hS_cov⟩ := hK_compact.elim_finite_subcover (fun i => dyadicCyl (c i).1 (c i).2)
    (fun i => isOpen_dyadicCyl _ _) hopen_cov
  -- By compactness of `K_set M \ U`, there exists `M` large enough that `K_set M ⊆ U` AND `∀ i ∈ S_fin, (c i).1 ≤ 2 ^ M`:
  let U : Set ℤ_[2] := ⋃ i ∈ S_fin, dyadicCyl (c i).1 (c i).2
  have hU_open : IsOpen U := isOpen_biUnion fun i _ => isOpen_dyadicCyl _ _
  have hex_M : ∃ M : ℕ, K_set M ⊆ U := by
    by_contra hnone; push Not at hnone
    -- `F M := K_set M \ U` is a decreasing family of nonempty closed sets in compact `ℤ_[2]`:
    have hK_anti : ∀ M₁ M₂ : ℕ, M₁ ≤ M₂ → K_set M₂ ⊆ K_set M₁ := by
      intro M₁ M₂ h12 z hz m hm n hn
      exact hz m (Finset.Ico_subset_Ico_right h12 hm) n hn
    have hne_inter : ∀ t : Finset ℕ, (⋂ M ∈ t, (K_set M \ U)).Nonempty := by
      intro t
      let M_max := t.sup id
      obtain ⟨z, hzK, hzU⟩ := Set.not_subset.mp (hnone M_max)
      refine ⟨z, Set.mem_iInter₂.mpr fun M hM => ⟨hK_anti M M_max (Finset.le_sup (f := id) hM) hzK, hzU⟩⟩
    have hclosed : ∀ M : ℕ, IsClosed (K_set M \ U) := fun M => (hK_set_closed M).sdiff hU_open
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun M => K_set M \ U)
      (fun M₁ M₂ => ⟨max M₁ M₂, fun x hx => ⟨hK_anti M₁ _ (le_max_left _ _) hx.1, hx.2⟩,
        fun x hx => ⟨hK_anti M₂ _ (le_max_right _ _) hx.1, hx.2⟩⟩)
      (fun M => Set.not_subset.mp (hnone M))
      (fun M => (hclosed M).isCompact) hclosed
    have hzK : z ∈ K := Set.mem_iInter.mpr fun M => (Set.mem_iInter.mp hz M).1
    have hzU : z ∈ U := hS_cov hzK
    exact (Set.mem_iInter.mp hz 0).2 hzU
  obtain ⟨M₀, hM₀_sub⟩ := hex_M
  let M : ℕ := max M₀ (S_fin.sup (fun i => (c i).1) + 1)
  have hKM_sub : K_set M ⊆ U := fun z hz => hM₀_sub fun m hm n hn =>
    hz m (Finset.Ico_subset_Ico_right (le_max_left _ _) hm) n hn
  have hc_le_2M : ∀ i ∈ S_fin, (c i).1 ≤ 2 ^ M := fun i hi => by
    have h1 : (c i).1 ≤ S_fin.sup (fun j => (c j).1) := Finset.le_sup (f := fun j => (c j).1) hi
    have h2 : S_fin.sup (fun j => (c j).1) + 1 ≤ M := le_max_right _ _
    have h3 : M < 2 ^ M := Nat.lt_two_pow_self
    omega
  -- 5. Frostman finite-level inequality on `Fin (2 ^ M) → Bool`:
  -- Every `i ∈ S_fin` that intersects `K_set M` has `bernCylMass α (word i) ≤ ((1/2)^(c i).1)^s`!
  let S_hit := S_fin.filter (fun i => (dyadicCyl (c i).1 (c i).2 ∩ K_set M).Nonempty)
  have hhit_mass : ∀ i ∈ S_hit, ∃ w_i : Fin (c i).1 → Bool,
      dyadicCyl (c i).1 (c i).2 = collatzWordCyl (c i).1 w_i ∧
      bernCylMass α w_i ≤ ((1 / 2 : ℝ) ^ (c i).1) ^ s := by
    intro i hi
    have hiS : i ∈ S_fin := (Finset.mem_filter.mp hi).1
    obtain ⟨z, hz_cyl, hz_K⟩ := (Finset.mem_filter.mp hi).2
    let n_i := (c i).1
    let w_i : Fin n_i → Bool := fun j => decide (collatzBit2 z j.val = 1)
    have hzw : z ∈ collatzWordCyl n_i w_i := fun j => by
      dsimp only [w_i]; have hle := collatzBit2_le_one z j.val
      by_cases h1 : collatzBit2 z j.val = 1 <;> [simp [h1]; (simp [h1]; omega)]
    have hcyl_eq : dyadicCyl n_i (c i).2 = collatzWordCyl n_i w_i := by
      rw [collatzWordCyl_eq_dyadicCyl]
      ext x; simp only [dyadicCyl, Set.mem_ofPred_eq]
      have hz1 : (2 : ℤ_[2]) ^ n_i ∣ (z - ((c i).2 : ℤ_[2])) := hz_cyl
      have hz2 : (2 : ℤ_[2]) ^ n_i ∣ (z - ((Psi (packBits n_i w_i : ℤ_[2])).appr n_i : ℤ_[2])) := by
        rwa [collatzWordCyl_eq_dyadicCyl] at hzw
      have hdiff := dvd_sub hz2 hz1
      constructor
      · intro hx
        have h := dvd_add hx hdiff
        rwa [show (x - ((c i).2 : ℤ_[2])) + ((z - ((Psi (packBits n_i w_i : ℤ_[2])).appr n_i : ℤ_[2])) - (z - ((c i).2 : ℤ_[2]))) =
          x - ((Psi (packBits n_i w_i : ℤ_[2])).appr n_i : ℤ_[2]) by ring] at h
      · intro hx
        have h := dvd_sub hx hdiff
        rwa [show (x - ((Psi (packBits n_i w_i : ℤ_[2])).appr n_i : ℤ_[2])) -
          ((z - ((Psi (packBits n_i w_i : ℤ_[2])).appr n_i : ℤ_[2])) - (z - ((c i).2 : ℤ_[2]))) =
          x - ((c i).2 : ℤ_[2]) by ring] at h
    refine ⟨w_i, hcyl_eq, ?_⟩
    -- Since `z ∈ K_set M` and `2 ^ m₀ ≤ n_i < 2 ^ M`, `|O_{n_i}(z) / n_i - α| ≤ 1 / (m₀ + 1)`:
    have hni_ge : 2 ^ m₀ ≤ n_i := hcN i
    have hni_lt : n_i < 2 ^ M := by
      have h1 : n_i ≤ S_fin.sup (fun j => (c j).1) := Finset.le_sup (f := fun j => (c j).1) hiS
      have h2 : S_fin.sup (fun j => (c j).1) + 1 ≤ M := le_max_right _ _
      have h3 : M < 2 ^ M := Nat.lt_two_pow_self
      omega
    set m_i := Nat.log 2 n_i
    have hmi_ge : m₀ ≤ m_i := by
      calc m₀ = Nat.log 2 (2 ^ m₀) := (Nat.log_pow (by norm_num) m₀).symm
        _ ≤ Nat.log 2 n_i := Nat.log_mono_right hni_ge
    have hmi_lt : m_i < M := by
      by_contra hge; push Not at hge
      have hpow : 2 ^ M ≤ 2 ^ m_i := Nat.pow_le_pow_right (by norm_num) hge
      have hle : 2 ^ m_i ≤ n_i := Nat.pow_log_le_self 2 (by have : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow; omega)
      omega
    have hdev := hz_K m_i (Finset.mem_Ico.mpr ⟨hmi_ge, hmi_lt⟩) n_i
      (Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self 2 (by have : 1 ≤ 2 ^ m₀ := Nat.one_le_two_pow; omega),
        Nat.lt_pow_succ_log_self (by norm_num) n_i⟩)
    rw [collatzOddCount2_eq_card_on_cyl hzw] at hdev
    set k_i : ℕ := ((Finset.univ : Finset (Fin n_i)).filter (fun j => w_i j = true)).card
    have hni_pos : (0 : ℝ) < (n_i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hni_ge)
    have hki_le : k_i ≤ n_i := le_trans (Finset.card_filter_le _ _) (by simp)
    have hbern_eq : bernCylMass α w_i = α ^ k_i * (1 - α) ^ (n_i - k_i) := by
      unfold bernCylMass
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => w_i j = true)]
      have hT : ∏ j ∈ Finset.univ.filter (fun j => w_i j = true), (if w_i j then α else 1 - α) = α ^ k_i := by
        have h1 : ∀ j ∈ Finset.univ.filter (fun j => w_i j = true), (if w_i j then α else 1 - α) = α :=
          fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
      have hF : ∏ j ∈ Finset.univ.filter (fun j => ¬ (w_i j = true)), (if w_i j then α else 1 - α) = (1 - α) ^ (n_i - k_i) := by
        have h1 : ∀ j ∈ Finset.univ.filter (fun j => ¬ (w_i j = true)), (if w_i j then α else 1 - α) = 1 - α :=
          fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        have hcardF : (Finset.univ.filter (fun j : Fin n_i => ¬ (w_i j = true))).card = n_i - k_i := by
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n_i))) (p := fun j => w_i j = true)
          rw [Finset.card_univ, Fintype.card_fin] at htot; omega
        rw [Finset.prod_congr rfl h1, Finset.prod_const, hcardF]
      rw [hT, hF]
    rw [hbern_eq]
    have hlog_lhs : Real.log (α ^ k_i * (1 - α) ^ (n_i - k_i)) ≤ Real.log (((1 / 2 : ℝ) ^ n_i) ^ s) := by
      rw [Real.log_mul (pow_pos hα0 _).ne' (pow_pos (by linarith) _).ne',
        Real.log_pow, Real.log_pow, Real.log_rpow (by positivity), Real.log_pow,
        Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub, Nat.cast_sub hki_le]
      set p_i : ℝ := (k_i : ℝ) / (n_i : ℝ)
      have hki_eq : (k_i : ℝ) = (n_i : ℝ) * p_i := by dsimp only [p_i]; field_simp [hni_pos.ne']
      have hdev_m0 : |p_i - α| ≤ 1 / ((m₀ : ℝ) + 1) := by
        refine le_trans hdev ?_
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        have hle : (m₀ : ℝ) ≤ (m_i : ℝ) := by exact_mod_cast hmi_ge
        linarith only [hle]
      have hrew : (k_i : ℝ) * Real.log α + ((n_i : ℝ) - (k_i : ℝ)) * Real.log (1 - α) =
          (n_i : ℝ) * (-binEntNat α + (p_i - α) * Real.log (α / (1 - α))) := by
        unfold binEntNat
        have hnot : ¬ (α ≤ 0 ∨ 1 ≤ α) := by push Not; exact ⟨hα0, hα1⟩
        simp only [hnot, ↓reduceIte]
        rw [hki_eq, Real.log_div hα0.ne' (show 1 - α ≠ 0 by linarith)]; ring
      rw [hrew]
      have hterm_le : (p_i - α) * Real.log (α / (1 - α)) ≤ δ / 2 := by
        calc (p_i - α) * Real.log (α / (1 - α))
            ≤ |(p_i - α) * Real.log (α / (1 - α))| := le_abs_self _
          _ = |p_i - α| * L_slope := abs_mul _ _
          _ ≤ (1 / ((m₀ : ℝ) + 1)) * L_slope := mul_le_mul_of_nonneg_right hdev_m0 (abs_nonneg _)
          _ = L_slope / ((m₀ : ℝ) + 1) := by ring
          _ ≤ δ / 2 := hslope_bd
      have hbin_eq : -binEntNat α + δ = -(s * Real.log 2) := by
        dsimp only [δ]; unfold binEnt2; field_simp [hlog2.ne']; ring
      have hineq : -binEntNat α + (p_i - α) * Real.log (α / (1 - α)) ≤ -(s * Real.log 2) := by
        linarith only [hterm_le, hbin_eq, hδpos]
      have hmul := mul_le_mul_of_nonneg_left hineq hni_pos.le
      linarith only [hmul]
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_lhs
  -- Sum `bernCylMass α` over `wordGood M` using `K_set M ⊆ ⋃_{i ∈ S_hit} collatzWordCyl (c i).1 w_i`:
  choose w_hit hw_eq hw_mass using fun i : S_hit => hhit_mass i.1 i.2
  have hsub_words : (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter (wordGood M) ⊆
      S_hit.attach.biUnion (fun i => (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter
        (fun u => ∀ j : Fin (c i.1).1, u ⟨j.val, lt_of_lt_of_le j.isLt (hc_le_2M i.1 (Finset.mem_filter.mp i.2).1)⟩ = w_hit i j)) := by
    intro u hu
    have hu_good : wordGood M u := (Finset.mem_filter.mp hu).2
    let z_u : ℤ_[2] := Psi (packBits (2 ^ M) u : ℤ_[2])
    have hz_u_cyl : z_u ∈ collatzWordCyl (2 ^ M) u := by
      rw [collatzWordCyl_eq_dyadicCyl]; exact two_dvd_sub_appr z_u _
    have hz_u_K : z_u ∈ K_set M := by
      rw [hK_set_eq M]
      exact Set.mem_iUnion₂.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_good⟩, hz_u_cyl⟩
    have hz_u_U : z_u ∈ U := hKM_sub hz_u_K
    obtain ⟨i, hiS, hi_cyl⟩ := Set.mem_iUnion₂.mp hz_u_U
    have hi_hit : i ∈ S_hit := Finset.mem_filter.mpr ⟨hiS, ⟨z_u, hi_cyl, hz_u_K⟩⟩
    refine Finset.mem_biUnion.mpr ⟨⟨i, hi_hit⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩⟩
    have h1 : z_u ∈ collatzWordCyl (c i).1 (w_hit ⟨i, hi_hit⟩) := by
      rw [← hw_eq ⟨i, hi_hit⟩]; exact hi_cyl
    have hb1 := hz_u_cyl ⟨j.val, lt_of_lt_of_le j.isLt (hc_le_2M i hiS)⟩
    have hb2 := h1 j
    cases ha : u ⟨j.val, lt_of_lt_of_le j.isLt (hc_le_2M i hiS)⟩ <;> cases hb : w_hit ⟨i, hi_hit⟩ j <;>
      simp [ha, hb] at hb1 hb2 ⊢ <;> omega
  let R_cap : ℕ := S_fin.sup id + 1
  have hS_sub_range : S_fin ⊆ Finset.range R_cap := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hhalf_le : (1 / 2 : ℝ) ≤ ∑ i ∈ Finset.range R_cap, ((1 / 2 : ℝ) ^ (c i).1) ^ s := by
    calc (1 / 2 : ℝ)
        ≤ ∑ u ∈ (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter (wordGood M), bernCylMass α u := hmass_ge_half M
      _ ≤ ∑ u ∈ S_hit.attach.biUnion (fun i => (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter
            (fun u => ∀ j : Fin (c i.1).1, u ⟨j.val, lt_of_lt_of_le j.isLt (hc_le_2M i.1 (Finset.mem_filter.mp i.2).1)⟩ = w_hit i j)),
            bernCylMass α u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_words (fun u _ _ => bernCylMass_nonneg hα0.le hα1.le u)
      _ ≤ ∑ i ∈ S_hit.attach, ∑ u ∈ (Finset.univ : Finset (Fin (2 ^ M) → Bool)).filter
            (fun u => ∀ j : Fin (c i.1).1, u ⟨j.val, lt_of_lt_of_le j.isLt (hc_le_2M i.1 (Finset.mem_filter.mp i.2).1)⟩ = w_hit i j),
            bernCylMass α u :=
          sum_biUnion_le_nonneg _ _ (bernCylMass α) (fun u => bernCylMass_nonneg hα0.le hα1.le u)
      _ = ∑ i ∈ S_hit.attach, bernCylMass α (w_hit i) :=
          Finset.sum_congr rfl fun i _ => sum_bernCylMass_prefix (hc_le_2M i.1 (Finset.mem_filter.mp i.2).1) (w_hit i)
      _ ≤ ∑ i ∈ S_hit.attach, ((1 / 2 : ℝ) ^ (c i.1).1) ^ s :=
          Finset.sum_le_sum fun i _ => hw_mass i
      _ = ∑ i ∈ S_hit, ((1 / 2 : ℝ) ^ (c i).1) ^ s := Finset.sum_attach S_hit (fun i => ((1 / 2 : ℝ) ^ (c i).1) ^ s)
      _ ≤ ∑ i ∈ Finset.range R_cap, ((1 / 2 : ℝ) ^ (c i).1) ^ s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Subset.trans (Finset.filter_subset _ _) hS_sub_range)
            (fun _ _ _ => by positivity)
  have hquarter := hsum R_cap
  linarith only [hhalf_le, hquarter]

/-- **Theorem 1.1 (`hausdorffDim_collatzExceptionalSet`) — Exact `2`-Adic Hausdorff Dimension of `E_α`**:
for EVERY `0 < α < 1`, `hausdorffDim (collatzExceptionalSet α) = binEnt2 α`! -/
theorem hausdorffDim_collatzExceptionalSet {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    hausdorffDim (collatzExceptionalSet α) = binEnt2 α :=
  le_antisymm (hausdorffDim_collatzExceptionalSet_le hα0 hα1) (hausdorffDim_collatzExceptionalSet_ge hα0 hα1)

/-- `2`-adic Syracuse valuation `v_2(3 z + 1)` on `ℤ_[2]`. -/
noncomputable def syrVal2 (z : ℤ_[2]) : ℕ :=
  (3 * z + 1).valuation

/-- `2`-adic Syracuse step `Syr(z) = compStep2^[syrVal2 z] z`. -/
noncomputable def syrStep2 (z : ℤ_[2]) : ℤ_[2] :=
  compStep2^[syrVal2 z] z

/-- `k`-fold `2`-adic Syracuse iterate. -/
noncomputable def syrIter2 (k : ℕ) (z : ℤ_[2]) : ℤ_[2] :=
  syrStep2^[k] z

/-- Cumulative `k`-step `2`-adic Syracuse valuation sum `S_k(z) = ∑_{j < k} syrVal2 (syrIter2 j z)`. -/
noncomputable def syrSum2 : ℕ → ℤ_[2] → ℕ
  | 0, _ => 0
  | k + 1, z => syrVal2 z + syrSum2 k (syrStep2 z)

/-- Predicate that an odd `2`-adic integer `z ∈ ℤ_2^×` has well-defined infinite Syracuse orbit
(never hits `-1/3`, i.e., `3 * syrIter2 k z + 1 ≠ 0` for all `k`). -/
def HasInfSyr (z : ℤ_[2]) : Prop :=
  ¬ (2 : ℤ_[2]) ∣ z ∧ ∀ k : ℕ, 3 * syrIter2 k z + 1 ≠ 0

/-- `2`-adic Syracuse exceptional set of asymptotic valuation average `β > 1`:
`S_β = {z ∈ ℤ_2^× : HasInfSyr z ∧ S_k(z) / k → β}`. -/
def syracuseExceptionalSet (β : ℝ) : Set ℤ_[2] :=
  {z : ℤ_[2] | HasInfSyr z ∧ Filter.Tendsto (fun k : ℕ => (syrSum2 k z : ℝ) / (k : ℝ)) Filter.atTop (nhds β)}

private theorem not_two_dvd_unit_padic (u : ℤ_[2]ˣ) : ¬ (2 : ℤ_[2]) ∣ (u : ℤ_[2]) := by
  intro h2u
  have h2_unit : IsUnit (2 : ℤ_[2]) := isUnit_of_dvd_unit h2u u.isUnit
  obtain ⟨v, hv⟩ := h2_unit.exists_right_inv
  have h1 : ‖(2 : ℤ_[2]) * v‖ = 1 := by rw [hv, norm_one]
  have hp2 : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
  rw [norm_mul, hp2] at h1
  have hvle : ‖v‖ ≤ 1 := PadicInt.norm_le_one v
  nlinarith only [h1, hvle]

private theorem compStep2_iter_two_pow_mul (m : ℕ) (u : ℤ_[2]) :
    compStep2^[m] ((2 : ℤ_[2]) ^ m * u) = u ∧ collatzOddCount2 m ((2 : ℤ_[2]) ^ m * u) = 0 := by
  induction m with
  | zero => simp [collatzOddCount2]
  | succ m ih =>
    have hdiv2 : (2 : ℤ_[2]) ∣ ((2 : ℤ_[2]) ^ (m + 1) * u) :=
      ⟨(2 : ℤ_[2]) ^ m * u, by rw [pow_succ]; ring⟩
    have hstep : compStep2 ((2 : ℤ_[2]) ^ (m + 1) * u) = (2 : ℤ_[2]) ^ m * u := by
      have hmul := two_mul_compStep2_even hdiv2
      have hrhs : (2 : ℤ_[2]) ^ (m + 1) * u = 2 * ((2 : ℤ_[2]) ^ m * u) := by rw [pow_succ]; ring
      conv_rhs at hmul => rw [hrhs]
      exact mul_left_cancel₀ two_ne_zero_padic hmul
    constructor
    · rw [Function.iterate_succ_apply, hstep]; exact ih.1
    · unfold collatzOddCount2
      rw [Finset.sum_range_succ']
      have hbit0 : collatzBit2 ((2 : ℤ_[2]) ^ (m + 1) * u) 0 = 0 := by
        unfold collatzBit2; simp only [Function.iterate_zero, id_eq, hdiv2, ↓reduceIte]
      have hshift : ∀ j : ℕ, collatzBit2 ((2 : ℤ_[2]) ^ (m + 1) * u) (j + 1) =
          collatzBit2 ((2 : ℤ_[2]) ^ m * u) j := fun j => by
        unfold collatzBit2; rw [Function.iterate_succ_apply, hstep]
      simp_rw [hshift]; rw [hbit0, add_zero]; exact ih.2

private theorem syrSum2_succ_right (k : ℕ) (z : ℤ_[2]) :
    syrSum2 (k + 1) z = syrSum2 k z + syrVal2 (syrIter2 k z) := by
  induction k generalizing z with
  | zero => simp [syrSum2, syrIter2]
  | succ k ih =>
    change syrVal2 z + syrSum2 (k + 1) (syrStep2 z) =
      syrVal2 z + syrSum2 k (syrStep2 z) + syrVal2 (syrIter2 (k + 1) z)
    have hiter : syrIter2 (k + 1) z = syrIter2 k (syrStep2 z) := by
      unfold syrIter2; rw [Function.iterate_succ_apply]
    rw [hiter, ih (syrStep2 z)]; omega

private theorem syrStep2_spec {z : ℤ_[2]} (hodd : ¬ (2 : ℤ_[2]) ∣ z) (hne : 3 * z + 1 ≠ 0) :
    1 ≤ syrVal2 z ∧
    ¬ (2 : ℤ_[2]) ∣ syrStep2 z ∧
    (2 : ℤ_[2]) ^ syrVal2 z * syrStep2 z = 3 * z + 1 ∧
    collatzOddCount2 (syrVal2 z) z = 1 := by
  have hdvd2 : (2 : ℤ_[2]) ∣ (3 * z + 1) := two_dvd_three_mul_add_one_of_not_dvd hodd
  have hunit := PadicInt.unitCoeff_spec hne
  set u : ℤ_[2]ˣ := PadicInt.unitCoeff hne
  set v : ℕ := syrVal2 z
  have hu_odd : ¬ (2 : ℤ_[2]) ∣ (u : ℤ_[2]) := not_two_dvd_unit_padic u
  have hv1 : 1 ≤ v := by
    by_contra h0; push Not at h0
    have hv0 : v = 0 := Nat.lt_one_iff.mp h0
    have hEq : 3 * z + 1 = (u : ℤ_[2]) := by
      have := hunit; dsimp only [v, syrVal2] at hv0; rw [hv0, pow_zero, mul_one] at this; exact this
    rw [hEq] at hdvd2; exact hu_odd hdvd2
  have hstep1 : compStep2 z = (2 : ℤ_[2]) ^ (v - 1) * (u : ℤ_[2]) := by
    have hmul := two_mul_compStep2_odd hodd
    have h3z : 3 * z + 1 = 2 * ((2 : ℤ_[2]) ^ (v - 1) * (u : ℤ_[2])) := by
      calc 3 * z + 1 = (u : ℤ_[2]) * (2 : ℤ_[2]) ^ v := hunit
        _ = (u : ℤ_[2]) * ((2 : ℤ_[2]) * (2 : ℤ_[2]) ^ (v - 1)) := by
            congr 1; rw [← pow_succ', Nat.sub_add_cancel hv1]
        _ = 2 * ((2 : ℤ_[2]) ^ (v - 1) * (u : ℤ_[2])) := by ring
    conv_rhs at hmul => rw [h3z]
    exact mul_left_cancel₀ two_ne_zero_padic hmul
  have hsyr_eq : syrStep2 z = (u : ℤ_[2]) := by
    unfold syrStep2
    rw [show syrVal2 z = (v - 1) + 1 by omega, Function.iterate_succ_apply, hstep1]
    exact (compStep2_iter_two_pow_mul (v - 1) (u : ℤ_[2])).1
  have hodd_cnt : collatzOddCount2 v z = 1 := by
    unfold collatzOddCount2
    rw [show v = (v - 1) + 1 by omega, Finset.sum_range_succ']
    have hbit0 : collatzBit2 z 0 = 1 := by
      unfold collatzBit2; simp only [Function.iterate_zero, id_eq, hodd, ↓reduceIte]
    have hshift : ∀ j : ℕ, collatzBit2 z (j + 1) = collatzBit2 ((2 : ℤ_[2]) ^ (v - 1) * (u : ℤ_[2])) j := fun j => by
      unfold collatzBit2; rw [Function.iterate_succ_apply, hstep1]
    simp_rw [hshift]
    have h0 := (compStep2_iter_two_pow_mul (v - 1) (u : ℤ_[2])).2
    unfold collatzOddCount2 at h0
    rw [h0, hbit0, zero_add]
  refine ⟨hv1, ?_, ?_, hodd_cnt⟩
  · rwa [hsyr_eq]
  · rw [hsyr_eq, mul_comm]; exact hunit.symm

/-- Exact multi-step Collatz–Syracuse bridge on `ℤ_2^×`:
for every `z` with `HasInfSyr z` and every `k : ℕ`:
`compStep2^[syrSum2 k z] z = syrIter2 k z` AND `collatzOddCount2 (syrSum2 k z) z = k`! -/
theorem compStep2_iter_and_oddCount_syrSum2 {z : ℤ_[2]} (hz : HasInfSyr z) :
    ∀ k : ℕ, ¬ (2 : ℤ_[2]) ∣ syrIter2 k z ∧
      compStep2^[syrSum2 k z] z = syrIter2 k z ∧
      collatzOddCount2 (syrSum2 k z) z = k ∧
      k ≤ syrSum2 k z := by
  intro k
  induction k generalizing z with
  | zero => exact ⟨hz.1, rfl, by simp [syrSum2, collatzOddCount2], le_rfl⟩
  | succ k ih =>
    have h0 := syrStep2_spec hz.1 (hz.2 0)
    have hz' : HasInfSyr (syrStep2 z) := by
      refine ⟨h0.2.1, fun j => ?_⟩
      have hiter : syrIter2 j (syrStep2 z) = syrIter2 (j + 1) z := by
        unfold syrIter2; rw [Function.iterate_succ_apply]
      rw [hiter]; exact hz.2 (j + 1)
    obtain ⟨hodd_k, hiter_k, hcnt_k, hle_k⟩ := ih hz'
    have hiter_eq : syrIter2 k (syrStep2 z) = syrIter2 (k + 1) z := by
      unfold syrIter2; rw [Function.iterate_succ_apply]
    refine ⟨by rwa [← hiter_eq], ?_, ?_, ?_⟩
    · simp only [syrSum2]
      rw [add_comm, Function.iterate_add_apply]
      change compStep2^[syrSum2 k (syrStep2 z)] (syrStep2 z) = syrIter2 (k + 1) z
      rw [hiter_k, hiter_eq]
    · simp only [syrSum2]
      unfold collatzOddCount2 at hcnt_k ⊢
      rw [Finset.sum_range_add]
      have hshift : ∑ j ∈ Finset.range (syrSum2 k (syrStep2 z)), collatzBit2 z (syrVal2 z + j) =
          ∑ j ∈ Finset.range (syrSum2 k (syrStep2 z)), collatzBit2 (syrStep2 z) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold collatzBit2 syrStep2
        rw [add_comm, Function.iterate_add_apply]
      have h0cnt := h0.2.2.2
      unfold collatzOddCount2 at h0cnt
      rw [hshift, hcnt_k, h0cnt]; omega
    · simp only [syrSum2]; omega

/-- **Theorem 1.2 (`syracuseExceptionalSet_eq_collatzExceptionalSet_inter_units`) —
Exact Set-Theoretic Identity `S_β == E_{1/β} ∩ ℤ_2^×` for ALL `β > 1`**: -/
theorem syracuseExceptionalSet_eq_collatzExceptionalSet_inter_units {β : ℝ} (hβ : 1 < β) :
    syracuseExceptionalSet β = collatzExceptionalSet (1 / β) ∩ {z : ℤ_[2] | ¬ (2 : ℤ_[2]) ∣ z} := by
  have hβpos : 0 < β := by linarith
  ext z
  simp only [syracuseExceptionalSet, collatzExceptionalSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz_inf, htend⟩
    refine ⟨?_, hz_inf.1⟩
    -- Sandwich `O_n(z) / n` between `k / S_{k+1}` and `(k + 1) / S_k` where `S_k ≤ n < S_{k+1}`!
    have hS_mono : ∀ k : ℕ, syrSum2 k z < syrSum2 (k + 1) z := by
      intro k
      have hk := compStep2_iter_and_oddCount_syrSum2 hz_inf k
      have hstep := syrStep2_spec hk.1 (hz_inf.2 k)
      have hadd := syrSum2_succ_right k z
      omega
    have hS_ge_k : ∀ k : ℕ, k ≤ syrSum2 k z := fun k => (compStep2_iter_and_oddCount_syrSum2 hz_inf k).2.2.2
    have hcnt_S : ∀ k : ℕ, collatzOddCount2 (syrSum2 k z) z = k :=
      fun k => (compStep2_iter_and_oddCount_syrSum2 hz_inf k).2.2.1
    have hO_mono : Monotone (fun n => collatzOddCount2 n z) := fun a b hab =>
      Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    -- `k / S_k → 1 / β` and `(k + 1) / S_k → 1 / β` and `k / S_{k+1} → 1 / β`:
    have hinv_tend : Filter.Tendsto (fun k : ℕ => (k : ℝ) / (syrSum2 k z : ℝ)) Filter.atTop (nhds (1 / β)) := by
      have h1 := htend.inv₀ hβpos.ne'
      rw [← one_div] at h1
      refine Filter.Tendsto.congr' ?_ h1
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      simp [inv_div]
    have hup_tend : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1) / (syrSum2 k z : ℝ)) Filter.atTop (nhds (1 / β)) := by
      have h1k : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (syrSum2 k z : ℝ)) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun k => by positivity) (fun k => ?_) tendsto_one_div_atTop_nhds_zero_nat
        by_cases hk0 : k = 0
        · subst hk0; simp [syrSum2]
        · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by exact_mod_cast hS_ge_k k)
      have hadd := hinv_tend.add h1k
      rw [add_zero] at hadd
      refine Filter.Tendsto.congr (fun k => by ring) hadd
    have hlo_tend : Filter.Tendsto (fun k : ℕ => (k : ℝ) / (syrSum2 (k + 1) z : ℝ)) Filter.atTop (nhds (1 / β)) := by
      have hshift : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / (syrSum2 (k + 1) z : ℝ)) Filter.atTop (nhds (1 / β)) :=
        hinv_tend.comp (Filter.tendsto_add_atTop_nat 1)
      have h1k : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (syrSum2 (k + 1) z : ℝ)) Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun k => by positivity) (fun k => ?_)
          (tendsto_one_div_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1))
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos k)) (by exact_mod_cast hS_ge_k (k + 1))
      have hsub := hshift.sub h1k
      rw [sub_zero] at hsub
      refine Filter.Tendsto.congr (fun k => by push_cast; ring) hsub
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlo_tend ε hε
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hup_tend ε hε
    let K₀ : ℕ := max (max K₁ K₂) 1
    refine ⟨syrSum2 K₀ z, fun n hn => ?_⟩
    -- Pick the largest `k` with `syrSum2 k z ≤ n`:
    have hex : ∃ k : ℕ, n < syrSum2 k z := ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) (hS_ge_k (n + 1))⟩
    classical
    let k_next := Nat.find hex
    have hk_next_gt : n < syrSum2 k_next z := Nat.find_spec hex
    have hk_next_pos : 1 ≤ k_next := by
      by_contra h0; push Not at h0
      have hk0 : k_next = 0 := Nat.lt_one_iff.mp h0
      rw [hk0, syrSum2] at hk_next_gt; omega
    let k := k_next - 1
    have hk_succ : k + 1 = k_next := Nat.sub_add_cancel hk_next_pos
    have hSk_le : syrSum2 k z ≤ n := not_lt.mp (Nat.find_min hex (by omega))
    have hSk1_gt : n < syrSum2 (k + 1) z := by rwa [hk_succ]
    have hk_ge_K0 : K₀ ≤ k := by
      by_contra hlt; push Not at hlt
      have hk1_le : k + 1 ≤ K₀ := hlt
      have hmono_le : ∀ a b : ℕ, a ≤ b → syrSum2 a z ≤ syrSum2 b z := by
        intro a b hab; induction hab with
        | refl => exact le_rfl
        | step _ ih => exact le_trans ih (hS_mono _).le
      have := hmono_le (k + 1) K₀ hk1_le
      omega
    have hO_lo : k ≤ collatzOddCount2 n z := by rw [← hcnt_S k]; exact hO_mono hSk_le
    have hO_hi : collatzOddCount2 n z ≤ k + 1 := by rw [← hcnt_S (k + 1)]; exact hO_mono hSk1_gt.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by have := hS_ge_k K₀; have : 1 ≤ K₀ := le_max_right _ _; omega)
    have hSk_pos : (0 : ℝ) < (syrSum2 k z : ℝ) := Nat.cast_pos.mpr (by have := hS_ge_k k; have : 1 ≤ K₀ := le_max_right _ _; omega)
    have hSk1_pos : (0 : ℝ) < (syrSum2 (k + 1) z : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac_lo : (k : ℝ) / (syrSum2 (k + 1) z : ℝ) ≤ (collatzOddCount2 n z : ℝ) / (n : ℝ) := by
      calc (k : ℝ) / (syrSum2 (k + 1) z : ℝ)
          ≤ (k : ℝ) / (n : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg k) hn_pos (by exact_mod_cast hSk1_gt.le)
        _ ≤ (collatzOddCount2 n z : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hO_lo) hn_pos.le
    have hfrac_hi : (collatzOddCount2 n z : ℝ) / (n : ℝ) ≤ ((k : ℝ) + 1) / (syrSum2 k z : ℝ) := by
      calc (collatzOddCount2 n z : ℝ) / (n : ℝ)
          ≤ ((k : ℝ) + 1) / (n : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hO_hi) hn_pos.le
        _ ≤ ((k : ℝ) + 1) / (syrSum2 k z : ℝ) := div_le_div_of_nonneg_left (by positivity) hSk_pos (by exact_mod_cast hSk_le)
    have hd1 := hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_ge_K0)
    have hd2 := hK₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_ge_K0)
    rw [Real.dist_eq, abs_lt] at hd1 hd2 ⊢
    constructor <;> linarith only [hfrac_lo, hfrac_hi, hd1.1, hd2.2]
  · rintro ⟨htend, hodd⟩
    -- First show `HasInfSyr z`: if `3 * syrIter2 k z + 1 = 0`, then from `syrSum2 k z` onwards all bits are `1` ⇒ `O_n/n → 1 ≠ 1/β`!
    have hz_inf : HasInfSyr z := by
      refine ⟨hodd, fun k => ?_⟩
      -- By strong induction on `k`, prove `∀ j ≤ k, 3 * syrIter2 j z + 1 ≠ 0` by contradiction:
      suffices hstrong : ∀ m : ℕ, ¬ (2 : ℤ_[2]) ∣ syrIter2 m z ∧
          compStep2^[syrSum2 m z] z = syrIter2 m z ∧
          3 * syrIter2 m z + 1 ≠ 0 from (hstrong k).2.2
      intro m
      induction m with
      | zero =>
        refine ⟨hodd, rfl, ?_⟩
        intro hzero
        simp only [syrIter2, Function.iterate_zero, id_eq] at hzero
        have hcz : compStep2 z = 0 := by
          have hmul := two_mul_compStep2_odd hodd
          rw [hzero] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero_padic
        have hcomp0 : compStep2 0 = 0 := by
          have hmul := two_mul_compStep2_even (dvd_zero (2 : ℤ_[2]))
          exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero_padic
        have hiter0_zero : ∀ t : ℕ, compStep2^[t] 0 = 0 := fun t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, hcomp0]
        have hbit_zero : ∀ j : ℕ, 1 ≤ j → collatzBit2 z j = 0 := by
          intro j hj
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have hiter0 : compStep2^[j' + 1] z = 0 := by
            rw [Function.iterate_succ_apply, hcz]; exact hiter0_zero j'
          unfold collatzBit2; rw [hiter0]; simp
        have hO_le1 : ∀ n : ℕ, collatzOddCount2 n z ≤ 1 := fun n => by
          unfold collatzOddCount2
          cases n with
          | zero => simp
          | succ n =>
            rw [Finset.sum_range_succ']
            have h0 : ∑ j ∈ Finset.range n, collatzBit2 z (j + 1) = 0 :=
              Finset.sum_eq_zero fun j _ => hbit_zero (j + 1) (Nat.succ_pos j)
            rw [h0, zero_add]; exact collatzBit2_le_one z 0
        have htend0 : Filter.Tendsto (fun n : ℕ => (collatzOddCount2 n z : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
          squeeze_zero (fun n => by positivity)
            (fun n => by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · exact div_le_div_of_nonneg_right (by exact_mod_cast hO_le1 n) (Nat.cast_nonneg n))
            tendsto_one_div_atTop_nhds_zero_nat
        have heq := tendsto_nhds_unique htend htend0
        have hpos : (0 : ℝ) < 1 / β := by positivity
        linarith only [heq, hpos]
      | succ m ih =>
        obtain ⟨hodd_m, hiter_m, hne_m⟩ := ih
        have hspec := syrStep2_spec hodd_m hne_m
        have hiter_succ : syrIter2 (m + 1) z = syrStep2 (syrIter2 m z) := by
          unfold syrIter2; rw [Function.iterate_succ_apply']
        have hsum_add := syrSum2_succ_right m z
        have hcomp_succ : compStep2^[syrSum2 (m + 1) z] z = syrIter2 (m + 1) z := by
          rw [hsum_add, add_comm, Function.iterate_add_apply, hiter_m, hiter_succ]; rfl
        have hodd_succ : ¬ (2 : ℤ_[2]) ∣ syrIter2 (m + 1) z := by rw [hiter_succ]; exact hspec.2.1
        refine ⟨hodd_succ, hcomp_succ, ?_⟩
        intro hzero
        set S_m := syrSum2 (m + 1) z
        have hcz : compStep2 (syrIter2 (m + 1) z) = 0 := by
          have hmul := two_mul_compStep2_odd hodd_succ
          rw [hzero] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero_padic
        have hcomp0 : compStep2 0 = 0 := by
          have hmul := two_mul_compStep2_even (dvd_zero (2 : ℤ_[2]))
          exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero_padic
        have hiter0_zero : ∀ t : ℕ, compStep2^[t] 0 = 0 := fun t => by
          induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, hcomp0]
        have hbit_zero : ∀ j : ℕ, S_m + 1 ≤ j → collatzBit2 z j = 0 := by
          intro j hj
          obtain ⟨j', rfl⟩ : ∃ j', j = S_m + 1 + j' := ⟨j - (S_m + 1), by omega⟩
          have hiter0 : compStep2^[S_m + 1 + j'] z = 0 := by
            rw [show S_m + 1 + j' = j' + (1 + S_m) by omega, Function.iterate_add_apply,
              Function.iterate_add_apply, Function.iterate_one, hcomp_succ, hcz]
            exact hiter0_zero j'
          unfold collatzBit2; rw [hiter0]; simp
        have hO_le : ∀ n : ℕ, collatzOddCount2 n z ≤ S_m + 1 := fun n => by
          unfold collatzOddCount2
          have hle1 : ∑ j ∈ Finset.range n, collatzBit2 z j ≤ ∑ j ∈ Finset.range (S_m + 1), collatzBit2 z j := by
            by_cases hn : n ≤ S_m + 1
            · exact Finset.sum_le_sum_of_subset (Finset.range_mono hn)
            · rw [show n = (S_m + 1) + (n - (S_m + 1)) by omega, Finset.sum_range_add]
              have h0 : ∑ j ∈ Finset.range (n - (S_m + 1)), collatzBit2 z (S_m + 1 + j) = 0 :=
                Finset.sum_eq_zero fun j _ => hbit_zero _ (by omega)
              rw [h0, add_zero]
          refine le_trans hle1 ?_
          have h2 : ∑ j ∈ Finset.range (S_m + 1), collatzBit2 z j ≤ ∑ _j ∈ Finset.range (S_m + 1), 1 :=
            Finset.sum_le_sum fun j _ => collatzBit2_le_one z j
          simpa using h2
        have hlim : Filter.Tendsto (fun n : ℕ => ((S_m + 1 : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
          have h := (tendsto_const_nhds (x := ((S_m + 1 : ℕ) : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
          rw [mul_zero] at h
          exact h.congr (fun n => by ring)
        have htend0 : Filter.Tendsto (fun n : ℕ => (collatzOddCount2 n z : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
          squeeze_zero (fun n => by positivity)
            (fun n => by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · exact div_le_div_of_nonneg_right (by exact_mod_cast hO_le n) (Nat.cast_nonneg n))
            hlim
        have heq := tendsto_nhds_unique htend htend0
        have hpos : (0 : ℝ) < 1 / β := by positivity
        linarith only [heq, hpos]
    refine ⟨hz_inf, ?_⟩
    -- Since `syrSum2 k z ≥ k → ∞`, compose `htend` with `syrSum2 · z` to get `k / S_k → 1 / β`, then invert!
    have hS_atTop : Filter.Tendsto (fun k : ℕ => syrSum2 k z) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k => (compStep2_iter_and_oddCount_syrSum2 hz_inf k).2.2.2) Filter.tendsto_id
    have hcomp := htend.comp hS_atTop
    have hrew : (fun k : ℕ => (collatzOddCount2 (syrSum2 k z) z : ℝ) / (syrSum2 k z : ℝ)) =
        fun k : ℕ => (k : ℝ) / (syrSum2 k z : ℝ) :=
      funext fun k => by rw [(compStep2_iter_and_oddCount_syrSum2 hz_inf k).2.2.1]
    rw [Function.comp_def] at hcomp
    rw [hrew] at hcomp
    have hinv := hcomp.inv₀ (by positivity : (1 / β) ≠ 0)
    rw [one_div, inv_inv] at hinv
    refine Filter.Tendsto.congr' ?_ hinv
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    simp [inv_div]

/-- **Theorem 1.3 (`hausdorffDim_syracuseExceptionalSet` & `hausdorffDim_zero_drift_coincidence`)**:
1. For EVERY `β > 1`, `hausdorffDim (syracuseExceptionalSet β) = binEnt2 (1 / β)`;
2. Exact zero-drift coincidence:
   `hausdorffDim (collatzExceptionalSet (Real.log 2 / Real.log 3)) = binEnt2 (Real.log 2 / Real.log 3)`,
   `hausdorffDim (syracuseExceptionalSet (Real.log 3 / Real.log 2)) = binEnt2 (Real.log 2 / Real.log 3)`,
   and `9499 / 10000 < binEnt2 (Real.log 2 / Real.log 3) < 9500 / 10000 < 1`! -/
theorem hausdorffDim_syracuseExceptionalSet {β : ℝ} (hβ : 1 < β) :
    hausdorffDim (syracuseExceptionalSet β) = binEnt2 (1 / β) := by
  have hα0 : 0 < 1 / β := by positivity
  have hα1 : 1 / β < 1 := (div_lt_one (by linarith)).mpr hβ
  rw [syracuseExceptionalSet_eq_collatzExceptionalSet_inter_units hβ]
  set E := collatzExceptionalSet (1 / β)
  set U := E ∩ {z : ℤ_[2] | ¬ (2 : ℤ_[2]) ∣ z}
  apply le_antisymm
  · exact le_trans (hausdorffDim_mono Set.inter_subset_left) (hausdorffDim_collatzExceptionalSet_le hα0 hα1)
  · -- Decompose `E ⊆ {0} ∪ ⋃_{r : ℕ} (2^r * ·) '' U`!
    have hshift_mem : ∀ (r : ℕ) (u : ℤ_[2]), (2 : ℤ_[2]) ^ r * u ∈ E → u ∈ E := by
      intro r u hu
      have hiter := compStep2_iter_two_pow_mul r u
      have hcnt : ∀ n : ℕ, collatzOddCount2 (r + n) ((2 : ℤ_[2]) ^ r * u) = collatzOddCount2 n u := fun n => by
        unfold collatzOddCount2
        rw [Finset.sum_range_add]
        have h0 := hiter.2; unfold collatzOddCount2 at h0
        have hsh : ∀ j : ℕ, collatzBit2 ((2 : ℤ_[2]) ^ r * u) (r + j) = collatzBit2 u j := fun j => by
          unfold collatzBit2; rw [add_comm, Function.iterate_add_apply, hiter.1]
        simp_rw [hsh]; rw [h0, zero_add]
      have hcomp := hu.comp (Filter.tendsto_add_atTop_nat r)
      rw [Function.comp_def] at hcomp
      have hratio : Filter.Tendsto (fun n : ℕ => ((n + r : ℕ) : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
        have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + (r : ℝ) * ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds (1 + (r : ℝ) * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
        rw [mul_zero, add_zero] at h1
        refine Filter.Tendsto.congr' ?_ h1
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        push_cast; field_simp [hnpos.ne']
      have hmul := hcomp.mul hratio
      rw [mul_one] at hmul
      refine Filter.Tendsto.congr' ?_ hmul
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hnr : ((n + r : ℕ) : ℝ) ≠ 0 := by positivity
      rw [add_comm n r, hcnt n]; field_simp [hnpos.ne', hnr]
    have hdecomp : E ⊆ ⋃ m : ℕ, (if m = 0 then ({0} : Set ℤ_[2]) else (fun u : ℤ_[2] => (2 : ℤ_[2]) ^ (m - 1) * u) '' U) := by
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0; exact Set.mem_iUnion.mpr ⟨0, by simp⟩
      · have hunit := PadicInt.unitCoeff_spec hz0
        set u : ℤ_[2]ˣ := PadicInt.unitCoeff hz0
        set r := z.valuation
        have hu_odd : ¬ (2 : ℤ_[2]) ∣ (u : ℤ_[2]) := not_two_dvd_unit_padic u
        have hz_eq : z = (2 : ℤ_[2]) ^ r * (u : ℤ_[2]) := by rw [mul_comm]; exact hunit
        have hu_E : (u : ℤ_[2]) ∈ E := hshift_mem r u (by rwa [← hz_eq])
        refine Set.mem_iUnion.mpr ⟨r + 1, ?_⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨u, ⟨hu_E, hu_odd⟩, hz_eq.symm⟩
    have hle_U : hausdorffDim E ≤ hausdorffDim U := by
      refine le_trans (hausdorffDim_mono hdecomp) (hausdorffDim_iUnion_le (hausdorffDim_nonneg U) fun m => ?_)
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte, hausdorffDim_singleton_eq_zero]; exact hausdorffDim_nonneg U
      · simp only [hm, ↓reduceIte, hausdorffDim_mul_two_pow]; exact le_rfl
    rw [hausdorffDim_collatzExceptionalSet hα0 hα1] at hle_U
    exact hle_U

theorem hausdorffDim_zero_drift_coincidence :
    hausdorffDim (collatzExceptionalSet (Real.log 2 / Real.log 3)) = binEnt2 (Real.log 2 / Real.log 3) ∧
    hausdorffDim (syracuseExceptionalSet (Real.log 3 / Real.log 2)) = binEnt2 (Real.log 2 / Real.log 3) ∧
    (9499 / 10000 : ℝ) < binEnt2 (Real.log 2 / Real.log 3) ∧
    binEnt2 (Real.log 2 / Real.log 3) < (9500 / 10000 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hα0 : 0 < Real.log 2 / Real.log 3 := div_pos hl2 hl3
  have hα1 : Real.log 2 / Real.log 3 < 1 := (div_lt_one hl3).mpr hlt
  have hβ1 : 1 < Real.log 3 / Real.log 2 := (one_lt_div hl2).mpr hlt
  have hinv : 1 / (Real.log 3 / Real.log 2) = Real.log 2 / Real.log 3 := by field_simp [hl2.ne', hl3.ne']
  obtain ⟨hlo, hhi⟩ := binEnt2_log2_div_log3_bounds
  refine ⟨hausdorffDim_collatzExceptionalSet hα0 hα1, ?_, hlo, hhi⟩
  rw [hausdorffDim_syracuseExceptionalSet hβ1, hinv]

/-- **Theorem 1.4 (`card_syrTuples_sum_eq` & `syrTupleCyl_eq_dyadicCyl`) —
Exact `2`-Adic Syracuse Cylinder Diameter `2^{-(S + 1)}` & Exact Count `C(S - 1, k - 1)`**:
1. For EVERY `1 ≤ k ≤ S`, the number of positive valuation tuples `v : Fin k → ℕ` (`∀ i, 1 ≤ v i`)
   with sum `∑ i, v i = S` is EXACTLY `Nat.choose (S - 1) (k - 1)`;
2. Each such tuple `v` with sum `S` cuts out a SINGLE `2`-adic dyadic cylinder `dyadicCyl (S + 1) r_v`
   of exact `2`-adic diameter `2^{-(S + 1)}` (every `x, y` in the cylinder satisfy `‖x - y‖ ≤ (1/2)^(S+1)`)! -/
theorem card_syrTuples_sum_eq {k S : ℕ} (hk : 1 ≤ k) (hS : k ≤ S) :
    ((Finset.univ : Finset (Fin k → Fin S)).filter
      (fun v => ∑ i : Fin k, ((v i).val + 1) = S)).card = Nat.choose (S - 1) (k - 1) := by
  -- Stars-and-bars bijection onto `Finset.powersetCard (k - 1) (Finset.range (S - 1))` via strict prefix sums:
  have hbij : ((Finset.univ : Finset (Fin k → Fin S)).filter
        (fun v => ∑ i : Fin k, ((v i).val + 1) = S)).card =
      (Finset.powersetCard (k - 1) (Finset.range (S - 1))).card := by
    let toSet : (Fin k → Fin S) → Finset ℕ := fun v =>
      (Finset.range (k - 1)).image (fun m => (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v i).val + 1)) - 1)
    have hstrict : ∀ (v : Fin k → Fin S) {a b : ℕ}, a < b → b < k →
        ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ a), ((v i).val + 1) <
        ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ b), ((v i).val + 1) := by
      intro v a b hab hbk
      let Sa := (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ a)
      let Sb := (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ b)
      have hsub : Sa ⊆ Sb := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
      have hb_mem : (⟨b, hbk⟩ : Fin k) ∈ Sb \ Sa := by
        simp only [Sa, Sb, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hadd := Finset.sum_sdiff hsub (f := fun i : Fin k => (v i).val + 1)
      have hpos : 0 < ∑ i ∈ Sb \ Sa, ((v i).val + 1) :=
        lt_of_lt_of_le (Nat.succ_pos _) (Finset.single_le_sum (f := fun i : Fin k => (v i).val + 1) (fun _ _ => Nat.zero_le _) hb_mem)
      dsimp only [Sa, Sb] at hadd hpos
      omega
    have hpos_pref : ∀ (v : Fin k → Fin S) (m : ℕ), m < k →
        1 ≤ ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v i).val + 1) := by
      intro v m hm
      have hmem : (⟨m, hm⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      exact le_trans (Nat.succ_le_succ (Nat.zero_le _))
        (Finset.single_le_sum (f := fun i : Fin k => (v i).val + 1) (fun _ _ => Nat.zero_le _) hmem)
    refine Finset.card_bij (fun v _ => toSet v) ?_ ?_ ?_
    · intro v hv
      have hsum : ∑ i : Fin k, ((v i).val + 1) = S := (Finset.mem_filter.mp hv).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        have hmk : m < k - 1 := Finset.mem_range.mp hm
        have hlt_last := hstrict v (a := m) (b := k - 1) hmk (by omega)
        have hlast_eq : (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ k - 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := i.isLt; omega
        rw [hlast_eq, hsum] at hlt_last
        have hp := hpos_pref v m (by omega)
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_image_of_injOn]
        · exact Finset.card_range (k - 1)
        · intro a ha b hb hEq
          dsimp only at hEq
          have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
          have hpa := hpos_pref v a (by omega); have hpb := hpos_pref v b (by omega)
          rcases lt_trichotomy a b with hlt | rfl | hgt
          · have := hstrict v hlt (by omega); omega
          · rfl
          · have := hstrict v hgt (by omega); omega
    · intro v₁ h1 v₂ h2 hEq
      have hs1 : ∑ i : Fin k, ((v₁ i).val + 1) = S := (Finset.mem_filter.mp h1).2
      have hs2 : ∑ i : Fin k, ((v₂ i).val + 1) = S := (Finset.mem_filter.mp h2).2
      -- Two strictly increasing sequences on `range (k - 1)` with the same image must be equal pointwise!
      have hpref_eq : ∀ m : ℕ, m < k →
          ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v₁ i).val + 1) =
          ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v₂ i).val + 1) := by
        -- Prove by order-isomorphism of `Finset.orderEmbOfFin`:
        have hlt_eq : ∀ m : ℕ, m < k - 1 →
            (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v₁ i).val + 1)) - 1 =
            (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v₂ i).val + 1)) - 1 := by
          intro m hm
          -- Both equal the `m`-th smallest element of `toSet v₁ = toSet v₂` (count elements strictly below = `m`)!
          have hcnt : ∀ (v : Fin k → Fin S) (j : ℕ), j < k - 1 →
              ((toSet v).filter (fun x => x < (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ j), ((v i).val + 1)) - 1)).card = j := by
            intro v j hj
            have hf : (toSet v).filter (fun x => x < (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ j), ((v i).val + 1)) - 1) =
                (Finset.range j).image (fun m => (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v i).val + 1)) - 1) := by
              ext x; simp only [toSet, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
              constructor
              · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
                refine ⟨a, ?_, rfl⟩
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with rfl | hgt
                · omega
                · have h1 := hstrict v hgt (by omega)
                  have hpa := hpos_pref v a (by omega); have hpj := hpos_pref v j (by omega)
                  omega
              · rintro ⟨a, ha, rfl⟩
                refine ⟨⟨a, by omega, rfl⟩, ?_⟩
                have h1 := hstrict v ha (by omega)
                have hpa := hpos_pref v a (by omega); have hpj := hpos_pref v j (by omega)
                omega
            rw [hf, Finset.card_image_of_injOn, Finset.card_range]
            intro a ha b hb hEq'
            dsimp only at hEq'
            have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
            have hpa := hpos_pref v a (by omega); have hpb := hpos_pref v b (by omega)
            rcases lt_trichotomy a b with hlt | rfl | hgt
            · have := hstrict v hlt (by omega); omega
            · rfl
            · have := hstrict v hgt (by omega); omega
          set x₁ := (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v₁ i).val + 1)) - 1
          set x₂ := (∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v₂ i).val + 1)) - 1
          have hx1_mem : x₁ ∈ toSet v₁ := Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
          have hx2_mem : x₂ ∈ toSet v₁ := by rw [hEq]; exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
          have hc1 : ((toSet v₁).filter (fun x => x < x₁)).card = m := hcnt v₁ m hm
          have hc2 : ((toSet v₁).filter (fun x => x < x₂)).card = m := by rw [hEq]; exact hcnt v₂ m hm
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : (toSet v₁).filter (fun x => x < x₁) ⊂ (toSet v₁).filter (fun x => x < x₂) := by
              rw [Finset.ssubset_iff_of_subset (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hlt⟩)]
              exact ⟨x₁, Finset.mem_filter.mpr ⟨hx1_mem, hlt⟩, by simp⟩
            have := Finset.card_lt_card hsub; omega
          · have hsub : (toSet v₁).filter (fun x => x < x₂) ⊂ (toSet v₁).filter (fun x => x < x₁) := by
              rw [Finset.ssubset_iff_of_subset (fun x hx => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 hgt⟩)]
              exact ⟨x₂, Finset.mem_filter.mpr ⟨hx2_mem, hgt⟩, by simp⟩
            have := Finset.card_lt_card hsub; omega
        intro m hm
        by_cases hlast : m = k - 1
        · subst hlast
          have hall : (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ k - 1) = Finset.univ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := i.isLt; omega
          rw [hall, hs1, hs2]
        · have h1 := hlt_eq m (by omega)
          have hp1 := hpos_pref v₁ m hm; have hp2 := hpos_pref v₂ m hm
          omega
      funext i
      apply Fin.ext
      cases hi0 : i.val with
      | zero =>
        have h0 := hpref_eq 0 (by omega)
        have hsing : (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ 0) = {i} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj => Fin.ext (by omega), fun hj => by subst hj; omega⟩
        rw [hsing, Finset.sum_singleton, Finset.sum_singleton] at h0; omega
      | succ m =>
        have hm1 := hpref_eq (m + 1) (by omega)
        have hm0 := hpref_eq m (by omega)
        have hsplit : ∀ v : Fin k → Fin S,
            ∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1), ((v j).val + 1) =
            (∑ j ∈ (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m), ((v j).val + 1)) + ((v i).val + 1) := by
          intro v
          have hsub : (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m) ⊆
              (Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1) :=
            fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩
          have hsdiff : ((Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m + 1)) \
              ((Finset.univ : Finset (Fin k)).filter (fun j => j.val ≤ m)) = {i} := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => Fin.ext (by omega), fun hj => by subst hj; omega⟩
          rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, add_comm]
        rw [hsplit v₁, hsplit v₂, hm0] at hm1; omega
    · intro A hA
      obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
      let emb := A.orderEmbOfFin hA_card
      -- Construct positive steps `v : Fin k → Fin S` from consecutive gaps of `{0} ∪ (A + 1) ∪ {S}`:
      let bdry : ℕ → ℕ := fun j =>
        if h0 : j = 0 then 0
        else if hlt : j - 1 < k - 1 then emb ⟨j - 1, hlt⟩ + 1
        else S
      have hbdry_strict : ∀ j : ℕ, j < k → bdry j < bdry (j + 1) := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0
          dsimp only [bdry]; simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
          by_cases hk1 : 0 < k - 1
          · simp only [hk1, ↓reduceDIte]; omega
          · simp only [hk1, ↓reduceDIte]; omega
        · have hj1 : j - 1 < k - 1 := by omega
          have hjb : bdry j = emb ⟨j - 1, hj1⟩ + 1 := by dsimp only [bdry]; simp [hj0, hj1]
          rw [hjb]
          by_cases hj_last : j < k - 1
          · have hjb1 : bdry (j + 1) = emb ⟨j, hj_last⟩ + 1 := by dsimp only [bdry]; simp [hj_last]
            rw [hjb1]
            have hlt_emb : emb ⟨j - 1, hj1⟩ < emb ⟨j, hj_last⟩ := emb.strictMono (by show j - 1 < j; omega)
            omega
          · have hjb1 : bdry (j + 1) = S := by dsimp only [bdry]; simp [hj_last]
            rw [hjb1]
            have hmem : emb ⟨j - 1, hj1⟩ ∈ Finset.range (S - 1) := hA_sub (A.orderEmbOfFin_mem hA_card ⟨j - 1, hj1⟩)
            have := Finset.mem_range.mp hmem; omega
      have hbdry_le_S : ∀ j : ℕ, j ≤ k → bdry j ≤ S := by
        intro j hj
        by_cases hj0 : j = 0
        · subst hj0; simp [bdry]
        · by_cases hlt : j - 1 < k - 1
          · dsimp only [bdry]; simp only [hj0, ↓reduceDIte, hlt]
            have hmem : emb ⟨j - 1, hlt⟩ < S - 1 :=
              Finset.mem_range.mp (hA_sub (A.orderEmbOfFin_mem hA_card ⟨j - 1, hlt⟩))
            omega
          · dsimp only [bdry]; simp [hj0, hlt]
      let v : Fin k → Fin S := fun i =>
        ⟨bdry (i.val + 1) - bdry i.val - 1, by
          have h1 := hbdry_strict i.val i.isLt
          have h2 := hbdry_le_S (i.val + 1) i.isLt
          omega⟩
      have hpref_v : ∀ m : ℕ, m < k →
          ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m), ((v i).val + 1) = bdry (m + 1) := by
        intro m
        induction m with
        | zero =>
          intro h0
          have hsing : (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ 0) = {⟨0, h0⟩} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hi => Fin.ext (by dsimp; omega), fun hi => by subst hi; simp⟩
          rw [hsing, Finset.sum_singleton]
          dsimp only [v]
          have hst := hbdry_strict 0 h0
          have hb0 : bdry 0 = 0 := by simp [bdry]
          omega
        | succ m ihm =>
          intro hm1
          have hsub : (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m) ⊆
              (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m + 1) :=
            fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
          have hsdiff : ((Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m + 1)) \
              ((Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ m)) = {⟨m + 1, hm1⟩} := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => Fin.ext (by dsimp; omega), fun hi => by subst hi; simp⟩
          rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, ihm (by omega)]
          dsimp only [v]; have hst := hbdry_strict (m + 1) hm1; omega
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hall : (Finset.univ : Finset (Fin k)).filter (fun i => i.val ≤ k - 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; have := i.isLt; omega
        rw [← hall, hpref_v (k - 1) (by omega), Nat.sub_add_cancel hk]
        dsimp only [bdry]; simp [show k ≠ 0 by omega]
      · ext x; simp only [toSet, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨m, hm, rfl⟩
          rw [hpref_v m (by omega)]
          have hbm : bdry (m + 1) = emb ⟨m, hm⟩ + 1 := by dsimp only [bdry]; simp [hm]
          rw [hbm, Nat.add_sub_cancel]
          exact A.orderEmbOfFin_mem hA_card ⟨m, hm⟩
        · intro hxA
          have hmem : x ∈ Set.range emb := by
            dsimp only [emb]; rw [Finset.range_orderEmbOfFin]; exact hxA
          obtain ⟨⟨m, hm⟩, hEq⟩ := hmem
          refine ⟨m, hm, ?_⟩
          rw [hpref_v m (by omega)]
          have hbm : bdry (m + 1) = emb ⟨m, hm⟩ + 1 := by dsimp only [bdry]; simp [hm]
          rw [hbm, Nat.add_sub_cancel]; exact hEq
  rw [hbij, Finset.card_powersetCard, Finset.card_range]

/-- Every positive length-`k` Syracuse valuation tuple `v : Fin k → ℕ` with sum `S` cuts out
a SINGLE `2`-adic dyadic cylinder `dyadicCyl (S + 1) r_v` of exact `2`-adic diameter `2^{-(S + 1)}`! -/
theorem syrTupleCyl_eq_dyadicCyl {k : ℕ} (v : Fin k → ℕ) (hv : ∀ i : Fin k, 1 ≤ v i) :
    ∃ r : ℕ,
      {z : ℤ_[2] | HasInfSyr z ∧ ∀ i : Fin k, syrVal2 (syrIter2 i.val z) = v i} =
      dyadicCyl (∑ i : Fin k, v i + 1) r ∩ {z : ℤ_[2] | HasInfSyr z} := by
  -- A Syracuse tuple `(v_0, ..., v_{k-1})` of sum `S` fixes EXACTLY the first `S + 1` Collatz bits:
  -- `1, 0^{v_0 - 1}, 1, 0^{v_1 - 1}, ..., 1, 0^{v_{k-1} - 1}, 1` (length `S + 1`!)!
  set S : ℕ := ∑ i : Fin k, v i
  let pref (j : ℕ) : ℕ := ∑ i ∈ (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j), v i
  let w : Fin (S + 1) → Bool := fun t => decide (∃ j : Fin (k + 1), pref j.val = t.val)
  refine ⟨(Psi (packBits (S + 1) w : ℤ_[2])).appr (S + 1), ?_⟩
  rw [← collatzWordCyl_eq_dyadicCyl (S + 1) w]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  constructor
  · rintro ⟨hz_inf, hvals⟩
    refine ⟨?_, hz_inf⟩
    -- Prove `syrSum2 j z = pref j` for all `j ≤ k`:
    have hpref_eq : ∀ j : ℕ, j ≤ k → syrSum2 j z = pref j := by
      intro j hj; induction j with
      | zero => simp [syrSum2, pref]
      | succ j ih =>
        have hadd := syrSum2_succ_right j z
        have hpref_succ : pref (j + 1) = pref j + v ⟨j, hj⟩ := by
          dsimp only [pref]
          have hsub : (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j) ⊆
              (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j + 1) :=
            fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
          have hsdiff : ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j + 1)) \
              ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j)) = {⟨j, hj⟩} := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => Fin.ext (by dsimp; omega), fun hi => by subst hi; simp⟩
          rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, add_comm]
        rw [hadd, ih (by omega), hvals ⟨j, hj⟩, hpref_succ]
    -- Show `collatzBit2 z t = 1 ↔ ∃ j ≤ k, pref j = t` for every `t ≤ S`:
    intro t
    have hbit_iff : collatzBit2 z t.val = 1 ↔ ∃ j : Fin (k + 1), pref j.val = t.val := by
      constructor
      · intro hbit1
        -- `t.val ≤ S = pref k`: find the unique `j` with `pref j ≤ t.val < pref (j + 1)` (or `t.val = pref k`)!
        by_cases hlast : t.val = S
        · refine ⟨⟨k, Nat.lt_succ_self k⟩, ?_⟩
          have hall : (Finset.univ : Finset (Fin k)).filter (fun i => i.val < k) = Finset.univ := by
            ext i; simp
          dsimp only [pref]; rw [hall, hlast]
        · have ht_lt : t.val < pref k := by
            have hall : (Finset.univ : Finset (Fin k)).filter (fun i => i.val < k) = Finset.univ := by
              ext i; simp
            dsimp only [pref]; rw [hall]; have := t.isLt; omega
          have hex : ∃ j : ℕ, t.val < pref j := ⟨k, ht_lt⟩
          classical
          let j1 := Nat.find hex
          have hj1_gt : t.val < pref j1 := Nat.find_spec hex
          have hj1_pos : 1 ≤ j1 := by
            by_contra h0; push Not at h0
            have : j1 = 0 := Nat.lt_one_iff.mp h0
            rw [this] at hj1_gt; simp [pref] at hj1_gt
          let j := j1 - 1
          have hj_le_t : pref j ≤ t.val := not_lt.mp (Nat.find_min hex (by omega))
          have hj_lt_k : j < k := by
            have hle : j1 ≤ k := Nat.find_min' hex ht_lt; omega
          have hpref_j1 : pref j1 = pref j + v ⟨j, hj_lt_k⟩ := by
            rw [show j1 = j + 1 by omega]
            dsimp only [pref]
            have hsub : (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j) ⊆
                (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j + 1) :=
              fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
            have hsdiff : ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j + 1)) \
                ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j)) = {⟨j, hj_lt_k⟩} := by
              ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun ⟨h1, h2⟩ => Fin.ext (by dsimp; omega), fun hi => by subst hi; simp⟩
            rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, add_comm]
          -- On `pref j < r < pref (j + 1)`, `collatzBit2 z r = 0` (because `collatzOddCount2` jumps by only 1 across `[syrSum2 j, syrSum2 (j+1))`!)
          by_cases heq : pref j = t.val
          · exact ⟨⟨j, by omega⟩, heq⟩
          · exfalso
            have hj_info := compStep2_iter_and_oddCount_syrSum2 hz_inf j
            have hj1_info := compStep2_iter_and_oddCount_syrSum2 hz_inf (j + 1)
            have hcnt_diff : ∑ r ∈ Finset.range (v ⟨j, hj_lt_k⟩), collatzBit2 z (pref j + r) = 1 := by
              have h1 := hj_info.2.2.1; have h2 := hj1_info.2.2.1
              rw [hpref_eq j (by omega)] at h1
              rw [hpref_eq (j + 1) (by omega), show pref (j + 1) = pref j + v ⟨j, hj_lt_k⟩ by rw [← show j1 = j + 1 by omega]; exact hpref_j1] at h2
              unfold collatzOddCount2 at h1 h2
              rw [Finset.sum_range_add, h1] at h2; omega
            have hb0 : collatzBit2 z (pref j) = 1 := by
              unfold collatzBit2; rw [← hpref_eq j (by omega), hj_info.2.1]
              simp only [hj_info.1, ↓reduceIte]
            have hr_in : t.val - pref j ∈ Finset.range (v ⟨j, hj_lt_k⟩) := Finset.mem_range.mpr (by omega)
            have h0_in : 0 ∈ Finset.range (v ⟨j, hj_lt_k⟩) := Finset.mem_range.mpr (hv ⟨j, hj_lt_k⟩)
            have hne0 : t.val - pref j ≠ 0 := by omega
            have hge2 : collatzBit2 z (pref j + 0) + collatzBit2 z (pref j + (t.val - pref j)) ≤
                ∑ r ∈ Finset.range (v ⟨j, hj_lt_k⟩), collatzBit2 z (pref j + r) := by
              have hpair : ({0, t.val - pref j} : Finset ℕ) ⊆ Finset.range (v ⟨j, hj_lt_k⟩) := by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              have := Finset.sum_le_sum_of_subset hpair (f := fun r => collatzBit2 z (pref j + r))
              rwa [Finset.sum_pair hne0.symm] at this
            rw [add_zero, Nat.add_sub_of_le hj_le_t, hb0, hbit1, hcnt_diff] at hge2
            omega
      · rintro ⟨j, hj⟩
        rw [← hj, ← hpref_eq j.val (Nat.lt_succ_iff.mp j.isLt)]
        have hj_info := compStep2_iter_and_oddCount_syrSum2 hz_inf j.val
        unfold collatzBit2; rw [hj_info.2.1]; simp only [hj_info.1, ↓reduceIte]
    dsimp only [w]
    have hle := collatzBit2_le_one z t.val
    by_cases h1 : ∃ j : Fin (k + 1), pref j.val = t.val
    · simp only [h1, decide_true, ↓reduceIte]; exact hbit_iff.mpr h1
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hne1 : collatzBit2 z t.val ≠ 1 := fun hc => h1 (hbit_iff.mp hc)
      omega
  · rintro ⟨hzw, hz_inf⟩
    refine ⟨hz_inf, ?_⟩
    -- Prove jointly by induction on `j ≤ k` that `syrSum2 j z = pref j` and (for `j < k`) `syrVal2 (syrIter2 j z) = v ⟨j, _⟩`!
    have hind : ∀ j : ℕ, j ≤ k → syrSum2 j z = pref j := by
      intro j hj; induction j with
      | zero => simp [syrSum2, pref]
      | succ j ih =>
        have hpref_j : syrSum2 j z = pref j := ih (by omega)
        have hj_info := compStep2_iter_and_oddCount_syrSum2 hz_inf j
        have hj1_info := compStep2_iter_and_oddCount_syrSum2 hz_inf (j + 1)
        have hadd := syrSum2_succ_right j z
        have hpref_succ : pref (j + 1) = pref j + v ⟨j, hj⟩ := by
          dsimp only [pref]
          have hsub : (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j) ⊆
              (Finset.univ : Finset (Fin k)).filter (fun i => i.val < j + 1) :=
            fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
          have hsdiff : ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j + 1)) \
              ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < j)) = {⟨j, hj⟩} := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => Fin.ext (by dsimp; omega), fun hi => by subst hi; simp⟩
          rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, add_comm]
        have hpref_le_S : pref (j + 1) ≤ S := by
          dsimp only [pref, S]
          exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        -- Because `pref` is strictly increasing (`v i ≥ 1`), the ONLY `1`-bits in `[pref j, pref (j + 1)]` are at `pref j` and `pref (j + 1)`!
        have hpref_strict : ∀ a b : ℕ, a < b → b ≤ k → pref a < pref b := by
          intro a b hab hbk
          dsimp only [pref]
          have hsub : (Finset.univ : Finset (Fin k)).filter (fun i => i.val < a) ⊆
              (Finset.univ : Finset (Fin k)).filter (fun i => i.val < b) :=
            fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
          have ha_mem : (⟨a, by omega⟩ : Fin k) ∈ ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < b)) \
              ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < a)) := by
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [← Finset.sum_sdiff hsub]
          have hpos : 0 < ∑ i ∈ ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < b)) \
              ((Finset.univ : Finset (Fin k)).filter (fun i => i.val < a)), v i :=
            lt_of_lt_of_le (hv ⟨a, by omega⟩) (Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) ha_mem)
          omega
        have hbit_zero_mid : ∀ r : ℕ, 1 ≤ r → r < v ⟨j, hj⟩ → collatzBit2 z (pref j + r) = 0 := by
          intro r hr1 hrv
          have hltS : pref j + r < S + 1 := by omega
          have hb := hzw ⟨pref j + r, hltS⟩
          have hno : ¬ ∃ l : Fin (k + 1), pref l.val = pref j + r := by
            rintro ⟨l, hl⟩
            rcases lt_trichotomy l.val j with hlt | heq | hgt
            · have := hpref_strict l.val j hlt (by omega); omega
            · rw [heq] at hl; omega
            · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq1 | hgt1
              · rw [← heq1, hpref_succ] at hl; omega
              · have := hpref_strict (j + 1) l.val hgt1 (Nat.lt_succ_iff.mp l.isLt); omega
          dsimp only [w] at hb; simp only [hno, decide_false, Bool.false_eq_true, ↓reduceIte] at hb
          exact hb
        have hbit_end : collatzBit2 z (pref (j + 1)) = 1 := by
          have hb := hzw ⟨pref (j + 1), by omega⟩
          have hyes : ∃ l : Fin (k + 1), pref l.val = pref (j + 1) := ⟨⟨j + 1, by omega⟩, rfl⟩
          dsimp only [w] at hb; simp only [hyes, decide_true, ↓reduceIte] at hb; exact hb
        -- Meanwhile `syrSum2 (j + 1) z` is the FIRST index `> pref j` where `collatzBit2 z` equals `1`!
        have hbit_syr : collatzBit2 z (syrSum2 (j + 1) z) = 1 := by
          unfold collatzBit2; rw [hj1_info.2.1]; simp only [hj1_info.1, ↓reduceIte]
        have hval_pos : 1 ≤ syrVal2 (syrIter2 j z) := (syrStep2_spec hj_info.1 (hz_inf.2 j)).1
        have hbit_syr_mid : ∀ r : ℕ, 1 ≤ r → r < syrVal2 (syrIter2 j z) → collatzBit2 z (pref j + r) = 0 := by
          intro r hr1 hrv
          have hcnt_diff : ∑ t ∈ Finset.range (syrVal2 (syrIter2 j z)), collatzBit2 z (pref j + t) = 1 := by
            have h1 := hj_info.2.2.1; have h2 := hj1_info.2.2.1
            rw [hpref_j] at h1; rw [hadd, hpref_j] at h2
            unfold collatzOddCount2 at h1 h2
            rw [Finset.sum_range_add, h1] at h2; omega
          have hb0 : collatzBit2 z (pref j) = 1 := by
            unfold collatzBit2; rw [← hpref_j, hj_info.2.1]; simp only [hj_info.1, ↓reduceIte]
          by_contra hne0
          have hle1 := collatzBit2_le_one z (pref j + r)
          have hb1 : collatzBit2 z (pref j + r) = 1 := by omega
          have hpair : ({0, r} : Finset ℕ) ⊆ Finset.range (syrVal2 (syrIter2 j z)) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
          have hsum2 := Finset.sum_le_sum_of_subset hpair (f := fun t => collatzBit2 z (pref j + t))
          rw [Finset.sum_pair (by omega : 0 ≠ r), add_zero, hb0, hb1, hcnt_diff] at hsum2
          omega
        have hval_eq : syrVal2 (syrIter2 j z) = v ⟨j, hj⟩ := by
          rcases lt_trichotomy (syrVal2 (syrIter2 j z)) (v ⟨j, hj⟩) with hlt | heq | hgt
          · have h0 := hbit_zero_mid (syrVal2 (syrIter2 j z)) hval_pos hlt
            rw [← hpref_j, ← hadd] at h0; omega
          · exact heq
          · have h0 := hbit_syr_mid (v ⟨j, hj⟩) (hv ⟨j, hj⟩) hgt
            rw [← hpref_succ] at h0; omega
        rw [hadd, hpref_j, hval_eq, hpref_succ]
    intro i
    have h1 := hind i.val i.isLt.le
    have h2 := hind (i.val + 1) i.isLt
    have hadd := syrSum2_succ_right i.val z
    have hpref_succ : pref (i.val + 1) = pref i.val + v i := by
      dsimp only [pref]
      have hsub : (Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val) ⊆
          (Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val + 1) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩
      have hsdiff : ((Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val + 1)) \
          ((Finset.univ : Finset (Fin k)).filter (fun j => j.val < i.val)) = {i} := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Fin.ext (by omega), fun hj => by subst hj; omega⟩
      rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_singleton, add_comm]
    omega

end TwoAdicHausdorffDimension

/-!
================================================================================
PART 2 — EXACT LAGARIAS–WEISS (1992) TRIPLE CONSTANTS & MOD-3 MARKOV BRW COLLAPSE (`[BX3]`)
================================================================================
-/

section LagariasWeissTripleConstants

/-- The Lagarias–Weiss transcendental balance function `F(a) = H_nat(a) - a * log 3` on `ℝ`. -/
noncomputable def lwBalance (a : ℝ) : ℝ :=
  binEntNat a - a * Real.log 3

/-- Derivative of `lwBalance` on `(0, 1)`: `F'(a) = log((1 - a) / (3 * a))`. -/
theorem hasDerivAt_lwBalance {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    HasDerivAt lwBalance (Real.log ((1 - a) / (3 * a))) a := by
  have h1 := hasDerivAt_binEntNat ha0 ha1
  have h2 : HasDerivAt (fun x : ℝ => x * Real.log 3) (1 * Real.log 3) a :=
    (hasDerivAt_id a).mul_const (Real.log 3)
  have hsub := h1.fun_sub h2
  have hval : Real.log ((1 - a) / a) - 1 * Real.log 3 = Real.log ((1 - a) / (3 * a)) := by
    rw [one_mul, ← Real.log_div (div_pos (by linarith) ha0).ne' (by norm_num : (3 : ℝ) ≠ 0),
      div_div, mul_comm a 3]
  rwa [hval] at hsub

/-- `lwBalance` is strictly positive on `(0, 1/4]` (direct 3-line sign proof). -/
theorem lwBalance_pos_on_Ioc_quarter {a : ℝ} (ha0 : 0 < a) (ha4 : a ≤ 1 / 4) :
    0 < lwBalance a := by
  unfold lwBalance binEntNat
  have hnot : ¬ (a ≤ 0 ∨ 1 ≤ a) := by push Not; exact ⟨ha0, by linarith⟩
  simp only [hnot, ↓reduceIte]
  have hrew : -(a * Real.log a + (1 - a) * Real.log (1 - a)) - a * Real.log 3 =
      -a * Real.log (3 * a) - (1 - a) * Real.log (1 - a) := by
    rw [Real.log_mul (by norm_num) ha0.ne']; ring
  rw [hrew]
  have h1 : Real.log (3 * a) < 0 := Real.log_neg (by linarith) (by linarith)
  have h2 : Real.log (1 - a) < 0 := Real.log_neg (by linarith) (by linarith)
  nlinarith

/-- `lwBalance` is strictly decreasing on `[1/4, 1)`. -/
theorem lwBalance_strictAntiOn : StrictAntiOn lwBalance (Set.Ico (1 / 4 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico (1 / 4) 1)
  · intro x hx
    exact (hasDerivAt_lwBalance (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_lwBalance (by linarith [hx.1]) hx.2).deriv]
    exact Real.log_neg (div_pos (by linarith [hx.2]) (by linarith [hx.1]))
      (by rw [div_lt_one (by linarith [hx.1])]; linarith [hx.1])

private theorem binEntNat_atanh_formula {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEntNat p = Real.log 2
      - p * Real.log ((1 + (2 * p - 1) / (2 * p + 1)) / (1 - (2 * p - 1) / (2 * p + 1)))
      + (1 - p) * Real.log ((1 + (2 * p - 1) / (3 - 2 * p)) / (1 - (2 * p - 1) / (3 - 2 * p))) := by
  have h2p1 : 0 < 2 * p + 1 := by linarith
  have h3m2p : 0 < 3 - 2 * p := by linarith
  have hx : (1 + (2 * p - 1) / (2 * p + 1)) / (1 - (2 * p - 1) / (2 * p + 1)) = 2 * p := by
    field_simp [h2p1.ne']; ring
  have hy : (1 + (2 * p - 1) / (3 - 2 * p)) / (1 - (2 * p - 1) / (3 - 2 * p)) = 1 / (2 * (1 - p)) := by
    have h1mp : 1 - p ≠ 0 := by linarith
    have h4 : 4 - 4 * p ≠ 0 := by linarith
    have hnum : 1 + (2 * p - 1) / (3 - 2 * p) = 2 / (3 - 2 * p) := by field_simp [h3m2p.ne']; ring
    have hden : 1 - (2 * p - 1) / (3 - 2 * p) = (4 - 4 * p) / (3 - 2 * p) := by field_simp [h3m2p.ne']; ring
    rw [hnum, hden]; field_simp [h3m2p.ne', h1mp, h4]; ring
  rw [hx, hy, Real.log_mul (by norm_num) hp0.ne', Real.log_div one_ne_zero (by linarith),
    Real.log_one, zero_sub, Real.log_mul (by norm_num) (by linarith)]
  unfold binEntNat
  have hnot : ¬ (p ≤ 0 ∨ 1 ≤ p) := by push Not; exact ⟨hp0, hp1⟩
  simp only [hnot, ↓reduceIte]
  ring

/-- Certified 8-digit sign change for `lwBalance`:
`lwBalance (60908976 / 10^8) > 0` and `lwBalance (60908977 / 10^8) < 0`! -/
theorem lwBalance_sign_change_8d :
    0 < lwBalance (60908976 / 100000000 : ℝ) ∧
    lwBalance (60908977 / 100000000 : ℝ) < 0 := by
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi⟩ := log_two_and_three_d11_bounds
  constructor
  · set p : ℝ := 60908976 / 100000000
    have hp0 : 0 < p := by dsimp only [p]; norm_num
    have hp1 : p < 1 := by dsimp only [p]; norm_num
    unfold lwBalance
    rw [binEntNat_atanh_formula hp0 hp1]
    set x : ℝ := (2 * p - 1) / (2 * p + 1)
    set y : ℝ := (2 * p - 1) / (3 - 2 * p)
    have hx_hi := (log_one_add_div_one_sub_bounds (x := x) (by dsimp only [x, p]; norm_num)
      (by dsimp only [x, p]; norm_num) 4).2
    have hy_lo := (log_one_add_div_one_sub_bounds (x := y) (by dsimp only [y, p]; norm_num)
      (by dsimp only [y, p]; norm_num) 4).1
    norm_num [Finset.sum_range_succ, x, y, p] at hx_hi hy_lo
    dsimp only [p] at *
    linarith only [hl2_lo, hl3_hi, hx_hi, hy_lo]
  · set p : ℝ := 60908977 / 100000000
    have hp0 : 0 < p := by dsimp only [p]; norm_num
    have hp1 : p < 1 := by dsimp only [p]; norm_num
    unfold lwBalance
    rw [binEntNat_atanh_formula hp0 hp1]
    set x : ℝ := (2 * p - 1) / (2 * p + 1)
    set y : ℝ := (2 * p - 1) / (3 - 2 * p)
    have hx_lo := (log_one_add_div_one_sub_bounds (x := x) (by dsimp only [x, p]; norm_num)
      (by dsimp only [x, p]; norm_num) 4).1
    have hy_hi := (log_one_add_div_one_sub_bounds (x := y) (by dsimp only [y, p]; norm_num)
      (by dsimp only [y, p]; norm_num) 4).2
    norm_num [Finset.sum_range_succ, x, y, p] at hx_lo hy_hi
    dsimp only [p] at *
    linarith only [hl2_hi, hl3_lo, hx_lo, hy_hi]

/-- Existence and uniqueness of the Lagarias–Weiss transcendental root `a_* ∈ (0, 1)` of
`binEntNat a_* = a_* * Real.log 3`, localized to 8 decimal places! -/
theorem exists_unique_lwAlphaStar :
    ∃! a : ℝ, 0 < a ∧ a < 1 ∧ binEntNat a = a * Real.log 3 := by
  obtain ⟨hpos, hneg⟩ := lwBalance_sign_change_8d
  have hcont : ContinuousOn lwBalance (Set.Icc (60908976 / 100000000 : ℝ) (60908977 / 100000000 : ℝ)) :=
    fun x hx => (hasDerivAt_lwBalance (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt
  have hmem0 : (0 : ℝ) ∈ Set.Icc (lwBalance (60908977 / 100000000 : ℝ)) (lwBalance (60908976 / 100000000 : ℝ)) :=
    ⟨hneg.le, hpos.le⟩
  obtain ⟨a, ha_Icc, ha_zero⟩ := intermediate_value_Icc' (by norm_num) hcont hmem0
  refine ⟨a, ⟨by linarith [ha_Icc.1], by linarith [ha_Icc.2], sub_eq_zero.mp ha_zero⟩, ?_⟩
  rintro b ⟨hb0, hb1, hbeq⟩
  have hb_zero : lwBalance b = 0 := sub_eq_zero.mpr hbeq
  have ha_gt4 : (1 / 4 : ℝ) ≤ a := by linarith [ha_Icc.1]
  have hb_gt4 : (1 / 4 : ℝ) ≤ b := by
    by_contra hlt; push Not at hlt
    have := lwBalance_pos_on_Ioc_quarter hb0 hlt.le
    linarith only [this, hb_zero]
  exact lwBalance_strictAntiOn.injOn ⟨hb_gt4, hb1⟩ ⟨ha_gt4, by linarith [ha_Icc.2]⟩ (hb_zero.trans ha_zero.symm)

/-- The exact Lagarias–Weiss transcendental root `a_* ∈ (0, 1)` solving `H_nat(a_*) = a_* log 3`. -/
noncomputable def lwAlphaStar : ℝ :=
  Classical.choose exists_unique_lwAlphaStar

theorem lwAlphaStar_mem_Ioo : 0 < lwAlphaStar ∧ lwAlphaStar < 1 :=
  ⟨(Classical.choose_spec exists_unique_lwAlphaStar).1.1,
   (Classical.choose_spec exists_unique_lwAlphaStar).1.2.1⟩

theorem lwAlphaStar_eq : binEntNat lwAlphaStar = lwAlphaStar * Real.log 3 :=
  (Classical.choose_spec exists_unique_lwAlphaStar).1.2.2

theorem lwAlphaStar_unique {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (heq : binEntNat a = a * Real.log 3) : a = lwAlphaStar :=
  (Classical.choose_spec exists_unique_lwAlphaStar).2 a ⟨ha0, ha1, heq⟩

/-- Certified 8-digit localization `60908976 / 10^8 < lwAlphaStar < 60908977 / 10^8`. -/
theorem lwAlphaStar_bounds_8d :
    (60908976 / 100000000 : ℝ) < lwAlphaStar ∧ lwAlphaStar < (60908977 / 100000000 : ℝ) := by
  obtain ⟨hpos, hneg⟩ := lwBalance_sign_change_8d
  have hzero : lwBalance lwAlphaStar = 0 := sub_eq_zero.mpr lwAlphaStar_eq
  have ha_ge4 : (1 / 4 : ℝ) ≤ lwAlphaStar := by
    by_contra hlt; push Not at hlt
    have := lwBalance_pos_on_Ioc_quarter lwAlphaStar_mem_Ioo.1 hlt.le
    linarith only [this, hzero]
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq] at hpos; linarith only [hpos, hzero]
    · have := lwBalance_strictAntiOn ⟨ha_ge4, lwAlphaStar_mem_Ioo.2⟩ ⟨by norm_num, by norm_num⟩ hlt
      linarith only [this, hpos, hzero]
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hneg; linarith only [hneg, hzero]
    · have := lwBalance_strictAntiOn ⟨by norm_num, by norm_num⟩ ⟨ha_ge4, lwAlphaStar_mem_Ioo.2⟩ hgt
      linarith only [this, hneg, hzero]

/-- Certified rational bracket `609089 / 1000000 < lwAlphaStar < 60909 / 100000`. -/
theorem lwAlphaStar_bounds :
    (609089 / 1000000 : ℝ) < lwAlphaStar ∧ lwAlphaStar < (60909 / 100000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := lwAlphaStar_bounds_8d
  constructor <;> linarith only [hlo, hhi]

/-- Exact Lagarias–Weiss (1992) stopping-time constant for **compressed `T`**:
`γ_LW^{(T)} = 1 / (log 2 - a_* * log 3) ≈ 41.677647655654...`. -/
noncomputable def gammaLW_T : ℝ :=
  1 / (Real.log 2 - lwAlphaStar * Real.log 3)

/-- Exact Lagarias–Weiss stopping-time constant for **Syracuse `S`**:
`γ_LW^{(S)} = a_* * γ_LW^{(T)} ≈ 25.385428738193...`. -/
noncomputable def gammaLW_S : ℝ :=
  lwAlphaStar * gammaLW_T

/-- Exact Lagarias–Weiss stopping-time constant for **standard uncompressed `C`**:
`γ_LW^{(C)} = (1 + a_*) * γ_LW^{(T)} = γ_LW^{(T)} + γ_LW^{(S)} ≈ 67.063076393848...`. -/
noncomputable def gammaLW_C : ℝ :=
  (1 + lwAlphaStar) * gammaLW_T

/-- **Theorem 2.1 (`gammaLW_T_eq_entropy_codim` & `gammaLW_C_eq_add`) —
Exact Triple Constant Identities & `[BX2]`–`[BX3]` Entropy-Codimension Bridge**:
1. `γ_LW^{(T)} = 1 / ((1 - H_2(a_*)) * log 2)`;
2. `γ_LW^{(C)} = γ_LW^{(T)} + γ_LW^{(S)}`;
3. `γ_LW^{(S)} / γ_LW^{(T)} = a_*`. -/
theorem gammaLW_T_eq_entropy_codim :
    gammaLW_T = 1 / ((1 - binEnt2 lwAlphaStar) * Real.log 2) := by
  unfold gammaLW_T binEnt2
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [lwAlphaStar_eq]
  congr 1; field_simp [hl2]

theorem gammaLW_C_eq_add : gammaLW_C = gammaLW_T + gammaLW_S := by
  unfold gammaLW_C gammaLW_S; ring

/-- **Theorem 2.2 (`gammaLW_triple_bounds`) — Certified Sharp Rational Brackets for ALL FOUR
Lagarias–Weiss Constants (`a_*`, `γ_LW^{(T)}`, `γ_LW^{(S)}`, `γ_LW^{(C)}`)**:
- `609089 / 1000000 < a_* < 60909 / 100000`
- `52097 / 1250 < γ_LW^{(T)} < 416777 / 10000` (`41.6776 < γ_T < 41.6777`)
- `126927 / 5000 < γ_LW^{(S)} < 50771 / 2000` (`25.3854 < γ_S < 25.3855`)
- `67063 / 1000 < γ_LW^{(C)} < 670631 / 10000` (`67.0630 < γ_C < 67.0631`). -/
theorem gammaLW_triple_bounds :
    ((609089 / 1000000 : ℝ) < lwAlphaStar ∧ lwAlphaStar < (60909 / 100000 : ℝ)) ∧
    ((52097 / 1250 : ℝ) < gammaLW_T ∧ gammaLW_T < (416777 / 10000 : ℝ)) ∧
    ((126927 / 5000 : ℝ) < gammaLW_S ∧ gammaLW_S < (50771 / 2000 : ℝ)) ∧
    ((67063 / 1000 : ℝ) < gammaLW_C ∧ gammaLW_C < (670631 / 10000 : ℝ)) := by
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi⟩ := log_two_and_three_d11_bounds
  obtain ⟨ha_lo, ha_hi⟩ := lwAlphaStar_bounds_8d
  set den : ℝ := Real.log 2 - lwAlphaStar * Real.log 3
  have hden_lo : (69314718055 / 100000000000 : ℝ) - (60908977 / 100000000 : ℝ) * (109861228867 / 100000000000 : ℝ) < den := by
    dsimp only [den]; nlinarith only [hl2_lo, hl3_hi, ha_hi, hl3_lo]
  have hden_hi : den < (69314718056 / 100000000000 : ℝ) - (60908976 / 100000000 : ℝ) * (109861228866 / 100000000000 : ℝ) := by
    dsimp only [den]; nlinarith only [hl2_hi, hl3_lo, ha_lo, hl3_hi]
  have hden_pos : 0 < den := by linarith only [hden_lo]
  have hgT_eq : gammaLW_T = 1 / den := rfl
  have hgT_lo : (52097 / 1250 : ℝ) < gammaLW_T := by
    rw [hgT_eq, lt_div_iff₀ hden_pos]; linarith only [hden_hi]
  have hgT_hi : gammaLW_T < (416777 / 10000 : ℝ) := by
    rw [hgT_eq, div_lt_iff₀ hden_pos]; linarith only [hden_lo]
  have hgT_lo_tight : (4167763 / 100000 : ℝ) < gammaLW_T := by
    rw [hgT_eq, lt_div_iff₀ hden_pos]; linarith only [hden_hi]
  have hgT_hi_tight : gammaLW_T < (4167766 / 100000 : ℝ) := by
    rw [hgT_eq, div_lt_iff₀ hden_pos]; linarith only [hden_lo]
  have hgS_lo : (126927 / 5000 : ℝ) < gammaLW_S := by
    unfold gammaLW_S; nlinarith only [ha_lo, hgT_lo_tight]
  have hgS_hi : gammaLW_S < (50771 / 2000 : ℝ) := by
    unfold gammaLW_S; nlinarith only [ha_lo, ha_hi, hgT_lo_tight, hgT_hi_tight]
  have hgC_lo : (67063 / 1000 : ℝ) < gammaLW_C := by
    unfold gammaLW_C; nlinarith only [ha_lo, hgT_lo_tight]
  have hgC_hi : gammaLW_C < (670631 / 10000 : ℝ) := by
    unfold gammaLW_C; nlinarith only [ha_lo, ha_hi, hgT_lo_tight, hgT_hi_tight]
  exact ⟨lwAlphaStar_bounds, ⟨hgT_lo, hgT_hi⟩, ⟨hgS_lo, hgS_hi⟩, ⟨hgC_lo, hgC_hi⟩⟩

/-- Entries of the exact `2 × 2` mod-`3` inverse-`T` Markov Branching Random Walk matrix
`M(θ) = [[0, 2^θ], [2^θ + (1/3)(2/3)^θ, (1/3)(2/3)^θ]]`. -/
noncomputable def brwMod3Entry (θ : ℝ) : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 0
  | 0, 1 => (2 : ℝ) ^ θ
  | 1, 0 => (2 : ℝ) ^ θ + (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ θ
  | 1, 1 => (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ θ

/-- Common Perron–Frobenius eigenvalue / i.i.d. BRW Laplace transform `λ_PF(θ) = 2^θ + (1/3)(2/3)^θ`. -/
noncomputable def brwPF (θ : ℝ) : ℝ :=
  (2 : ℝ) ^ θ + (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ θ

/-- Exact Biggins saddle point `θ_* = -1 - log(a_* / (1 - a_*)) / log 3 ≈ -1.4036799...`. -/
noncomputable def brwThetaStar : ℝ :=
  -1 - Real.log (lwAlphaStar / (1 - lwAlphaStar)) / Real.log 3

/-- **Theorem 2.3 (`brwMod3_charpoly_and_pf_eigenvector`) —
Exact `RW == BRW == Mod-3 Markov BRW` Spectral Collapse**:
1. The characteristic polynomial of the exact mod-`3` Markov BRW matrix `M(θ)` factors identically as
   `(λ - M₀₀(θ))(λ - M₁₁(θ)) - M₀₁(θ) M₁₀(θ) = (λ - brwPF θ)(λ + 2^θ)`;
2. The strictly positive vector `v(θ) = (2^θ, brwPF θ)` is an exact right eigenvector of `M(θ)`
   with Perron–Frobenius eigenvalue `brwPF θ = 2^θ + (1/3)(2/3)^θ > 0` (identical to the i.i.d. BRW
   Laplace transform for ALL `θ ∈ ℝ`!). -/
theorem brwMod3_charpoly_and_pf_eigenvector (θ lam : ℝ) :
    (lam - brwMod3Entry θ 0 0) * (lam - brwMod3Entry θ 1 1) -
      brwMod3Entry θ 0 1 * brwMod3Entry θ 1 0 =
      (lam - brwPF θ) * (lam + (2 : ℝ) ^ θ) ∧
    (0 < (2 : ℝ) ^ θ ∧ 0 < brwPF θ) ∧
    (brwMod3Entry θ 0 0 * (2 : ℝ) ^ θ + brwMod3Entry θ 0 1 * brwPF θ = brwPF θ * (2 : ℝ) ^ θ ∧
     brwMod3Entry θ 1 0 * (2 : ℝ) ^ θ + brwMod3Entry θ 1 1 * brwPF θ = brwPF θ * brwPF θ) := by
  unfold brwMod3Entry brwPF
  refine ⟨by ring, ⟨by positivity, by positivity⟩, ⟨by ring, by ring⟩⟩

/-- **Theorem 2.4 (`biggins_saddle_collapse_to_lw`) —
Exact Algebraic Collapse of Biggins' BRW Saddle to `H_nat(a_*) = a_* log 3`**:
For EVERY `θ ∈ ℝ`:
1. `0 ≤ Real.log (brwPF θ) - θ / gammaLW_T`;
2. `Real.log (brwPF brwThetaStar) - brwThetaStar / gammaLW_T = 0`;
3. For `θ ≠ brwThetaStar`, `0 < Real.log (brwPF θ) - θ / gammaLW_T` (unique global minimizer!). -/
theorem biggins_saddle_collapse_to_lw :
    (Real.log (brwPF brwThetaStar) - brwThetaStar / gammaLW_T = 0) ∧
    (∀ θ : ℝ, 0 ≤ Real.log (brwPF θ) - θ / gammaLW_T) ∧
    (∀ θ : ℝ, θ ≠ brwThetaStar → 0 < Real.log (brwPF θ) - θ / gammaLW_T) := by
  have ha0 : 0 < lwAlphaStar := lwAlphaStar_mem_Ioo.1
  have ha1 : lwAlphaStar < 1 := lwAlphaStar_mem_Ioo.2
  have h1ma : 0 < 1 - lwAlphaStar := by linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hinv_gT : (1 : ℝ) / gammaLW_T = Real.log 2 - lwAlphaStar * Real.log 3 := by
    unfold gammaLW_T; rw [one_div_one_div]
  -- Factor `brwPF θ = 2^θ * (1 + (1/3) * 3^(-θ))` for all `θ`:
  have hpf_factor : ∀ θ : ℝ, brwPF θ = (2 : ℝ) ^ θ * (1 + (1 / 3 : ℝ) * (3 : ℝ) ^ (-θ)) := fun θ => by
    unfold brwPF
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num)]
    ring
  have hlog_pf : ∀ θ : ℝ, Real.log (brwPF θ) - θ / gammaLW_T =
      Real.log (1 + (1 / 3 : ℝ) * (3 : ℝ) ^ (-θ)) + lwAlphaStar * θ * Real.log 3 := fun θ => by
    rw [hpf_factor θ, Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (by positivity),
      Real.log_rpow (by norm_num : (0 : ℝ) < 2), div_eq_mul_one_div θ gammaLW_T, hinv_gT]
    ring
  -- At `θ = brwThetaStar`, `t_* := (1/3) * 3^(-θ_*) = a_* / (1 - a_*)`:
  set tStar : ℝ := lwAlphaStar / (1 - lwAlphaStar)
  have htStar_pos : 0 < tStar := div_pos ha0 h1ma
  have h3_thetaStar : (1 / 3 : ℝ) * (3 : ℝ) ^ (-brwThetaStar) = tStar := by
    have hlog_eq : Real.log ((1 / 3 : ℝ) * (3 : ℝ) ^ (-brwThetaStar)) = Real.log tStar := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub,
        Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
      unfold brwThetaStar; field_simp [hl3.ne']; ring
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr htStar_pos) hlog_eq
  have hval_star : Real.log (brwPF brwThetaStar) - brwThetaStar / gammaLW_T = 0 := by
    rw [hlog_pf brwThetaStar, h3_thetaStar]
    have h1pt : 1 + tStar = 1 / (1 - lwAlphaStar) := by dsimp only [tStar]; field_simp [h1ma.ne']; ring
    rw [h1pt, Real.log_div one_ne_zero h1ma.ne', Real.log_one, zero_sub]
    unfold brwThetaStar
    have hmul : lwAlphaStar * (-1 - Real.log (lwAlphaStar / (1 - lwAlphaStar)) / Real.log 3) * Real.log 3 =
        -lwAlphaStar * Real.log 3 - lwAlphaStar * (Real.log lwAlphaStar - Real.log (1 - lwAlphaStar)) := by
      rw [Real.log_div ha0.ne' h1ma.ne']; field_simp [hl3.ne']
    rw [hmul]
    have heq := lwAlphaStar_eq
    unfold binEntNat at heq
    have hnot : ¬ (lwAlphaStar ≤ 0 ∨ 1 ≤ lwAlphaStar) := by push Not; exact ⟨ha0, ha1⟩
    simp only [hnot, ↓reduceIte] at heq
    linarith only [heq]
  -- For EVERY `θ`, express `g(θ) - g(θ_*) = log R - a_* log(t / t_*)` where `R = (1 - a_*) + a_* * (t / t_*)`:
  have hgap : ∀ θ : ℝ,
      Real.log (brwPF θ) - θ / gammaLW_T =
        Real.log ((1 - lwAlphaStar) + lwAlphaStar * (((1 / 3 : ℝ) * (3 : ℝ) ^ (-θ)) / tStar)) -
          lwAlphaStar * Real.log (((1 / 3 : ℝ) * (3 : ℝ) ^ (-θ)) / tStar) := fun θ => by
    set t : ℝ := (1 / 3 : ℝ) * (3 : ℝ) ^ (-θ)
    have ht_pos : 0 < t := by positivity
    have hR : (1 - lwAlphaStar) + lwAlphaStar * (t / tStar) = (1 + t) / (1 + tStar) := by
      dsimp only [tStar]; field_simp [ha0.ne', h1ma.ne']; ring
    have hlog_ratio : Real.log (t / tStar) = -(θ - brwThetaStar) * Real.log 3 := by
      rw [Real.log_div ht_pos.ne' htStar_pos.ne', ← h3_thetaStar,
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
        Real.log_rpow (by norm_num : (0 : ℝ) < 3), Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
      ring
    rw [hR, Real.log_div (by positivity) (by positivity), hlog_ratio]
    have h1 := hlog_pf θ
    have h2 := hlog_pf brwThetaStar
    rw [h3_thetaStar] at h2
    linarith only [h1, h2, hval_star]
  refine ⟨hval_star, fun θ => ?_, fun θ hne => ?_⟩
  · rw [hgap θ]
    set q : ℝ := ((1 / 3 : ℝ) * (3 : ℝ) ^ (-θ)) / tStar
    set R : ℝ := (1 - lwAlphaStar) + lwAlphaStar * q
    have hq_pos : 0 < q := by positivity
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos hR_pos)
    have h2 := Real.log_le_sub_one_of_pos (div_pos hq_pos hR_pos)
    rw [Real.log_div one_ne_zero hR_pos.ne', Real.log_one, zero_sub] at h1
    rw [Real.log_div hq_pos.ne' hR_pos.ne'] at h2
    have hcomb : (1 - lwAlphaStar) * (-Real.log R) + lwAlphaStar * (Real.log q - Real.log R) ≤
        (1 - lwAlphaStar) * (1 / R - 1) + lwAlphaStar * (q / R - 1) := by nlinarith only [h1, h2, ha0, h1ma]
    have hrhs : (1 - lwAlphaStar) * (1 / R - 1) + lwAlphaStar * (q / R - 1) = 0 := by
      dsimp only [R]; field_simp [hR_pos.ne']; ring
    linarith only [hcomb, hrhs]
  · rw [hgap θ]
    set q : ℝ := ((1 / 3 : ℝ) * (3 : ℝ) ^ (-θ)) / tStar
    set R : ℝ := (1 - lwAlphaStar) + lwAlphaStar * q
    have hq_pos : 0 < q := by positivity
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hq_ne1 : q ≠ 1 := by
      intro hq1
      have hlogq : Real.log q = 0 := by rw [hq1, Real.log_one]
      have hlog_ratio : Real.log q = -(θ - brwThetaStar) * Real.log 3 := by
        dsimp only [q]
        rw [Real.log_div (by positivity) htStar_pos.ne', ← h3_thetaStar,
          Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.log_mul (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).ne',
          Real.log_rpow (by norm_num : (0 : ℝ) < 3), Real.log_rpow (by norm_num : (0 : ℝ) < 3)]
        ring
      rw [hlog_ratio] at hlogq
      have hdiff : θ - brwThetaStar = 0 := by
        rcases mul_eq_zero.mp hlogq with h | h
        · linarith
        · exact absurd h hl3.ne'
      exact hne (sub_eq_zero.mp hdiff)
    have hR_ne1 : R ≠ 1 := by
      intro hR1; apply hq_ne1
      dsimp only [R] at hR1; nlinarith only [hR1, ha0]
    have hu_ne1 : 1 / R ≠ 1 := by
      intro hu1; apply hR_ne1
      have := (div_eq_one_iff_eq hR_pos.ne').mp hu1; exact this.symm
    have h1 := Real.log_lt_sub_one_of_pos (div_pos one_pos hR_pos) hu_ne1
    have h2 := Real.log_le_sub_one_of_pos (div_pos hq_pos hR_pos)
    rw [Real.log_div one_ne_zero hR_pos.ne', Real.log_one, zero_sub] at h1
    rw [Real.log_div hq_pos.ne' hR_pos.ne'] at h2
    have hcomb : (1 - lwAlphaStar) * (-Real.log R) + lwAlphaStar * (Real.log q - Real.log R) <
        (1 - lwAlphaStar) * (1 / R - 1) + lwAlphaStar * (q / R - 1) := by nlinarith only [h1, h2, ha0, h1ma]
    have hrhs : (1 - lwAlphaStar) * (1 / R - 1) + lwAlphaStar * (q / R - 1) = 0 := by
      dsimp only [R]; field_simp [hR_pos.ne']; ring
    linarith only [hcomb, hrhs]

end LagariasWeissTripleConstants

/-!
================================================================================
PART 3 — EXACT WITT-NECKLACE POSITIVE-VS-NEGATIVE RATIONAL PERIODIC-ORBIT LAW (`[BX4]`)
================================================================================
-/

section WittNecklaceRationalPeriodicOrbits

/-- **Universal Stirling Binomial Identity** (powers both Part 3 Cramér–Stirling decay AND
Part 4 Regimes 2, 3, 4, 5): for EVERY `1 ≤ k < p`,
`C(p, k) = (stirlingSeq p / (stirlingSeq k * stirlingSeq (p - k))) * (1 / √(2 * k * (p - k) / p)) * 2^(p * H_2(k/p))`! -/
theorem choose_eq_stirling_ratio {p k : ℕ} (hk0 : 1 ≤ k) (hkp : k < p) :
    (Nat.choose p k : ℝ) =
      (Stirling.stirlingSeq p / (Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k))) *
      (1 / Real.sqrt (2 * (k : ℝ) * ((p - k : ℕ) : ℝ) / (p : ℝ))) *
      (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hpk_pos : (0 : ℝ) < ((p - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac : ∀ n : ℕ, 1 ≤ n →
      (n.factorial : ℝ) = Stirling.stirlingSeq n * Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
    intro n hn
    unfold Stirling.stirlingSeq
    have hden : Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := by
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      positivity
    field_simp [hden]
  have hcho_fac : (Nat.choose p k : ℝ) =
      (p.factorial : ℝ) / ((k.factorial : ℝ) * ((p - k).factorial : ℝ)) := by
    have hmul := Nat.choose_mul_factorial_mul_factorial hkp.le
    have hmulR : (Nat.choose p k : ℝ) * (k.factorial : ℝ) * ((p - k).factorial : ℝ) = (p.factorial : ℝ) := by
      exact_mod_cast hmul
    have hd : (k.factorial : ℝ) * ((p - k).factorial : ℝ) ≠ 0 := by
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p - k)))
    rw [eq_div_iff hd]; linarith only [hmulR]
  have hent_pow : ((p : ℝ) / Real.exp 1) ^ p /
      (((k : ℝ) / Real.exp 1) ^ k * (((p - k : ℕ) : ℝ) / Real.exp 1) ^ (p - k)) =
      (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k : ℝ) / (p : ℝ))) := by
    have hlhs_pos : 0 < ((p : ℝ) / Real.exp 1) ^ p /
        (((k : ℝ) / Real.exp 1) ^ k * (((p - k : ℕ) : ℝ) / Real.exp 1) ^ (p - k)) := by positivity
    have hlog_lhs : Real.log (((p : ℝ) / Real.exp 1) ^ p /
        (((k : ℝ) / Real.exp 1) ^ k * (((p - k : ℕ) : ℝ) / Real.exp 1) ^ (p - k))) =
        (p : ℝ) * binEntNat ((k : ℝ) / (p : ℝ)) := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_div hp_pos.ne' (Real.exp_pos 1).ne',
        Real.log_div hk_pos.ne' (Real.exp_pos 1).ne',
        Real.log_div hpk_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      set q : ℝ := (k : ℝ) / (p : ℝ)
      have hq0 : 0 < q := div_pos hk_pos hp_pos
      have hq1 : q < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast hkp)
      have h1mq : 1 - q = ((p - k : ℕ) : ℝ) / (p : ℝ) := by
        dsimp only [q]; rw [Nat.cast_sub hkp.le]; field_simp [hp_pos.ne']
      unfold binEntNat
      have hnot : ¬ (q ≤ 0 ∨ 1 ≤ q) := by push Not; exact ⟨hq0, hq1⟩
      simp only [hnot, ↓reduceIte]
      rw [h1mq, Real.log_div hk_pos.ne' hp_pos.ne', Real.log_div hpk_pos.ne' hp_pos.ne']
      have hk_eq : (k : ℝ) = (p : ℝ) * q := by dsimp only [q]; field_simp [hp_pos.ne']
      have hpk_eq : ((p - k : ℕ) : ℝ) = (p : ℝ) * (1 - q) := by
        rw [h1mq]; field_simp [hp_pos.ne']
      have hcast : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub hkp.le
      have h1 : (p : ℝ) * (-(q * (Real.log k - Real.log p) + (((p - k : ℕ) : ℝ) / (p : ℝ)) * (Real.log ((p - k : ℕ) : ℝ) - Real.log p))) =
          -(k : ℝ) * (Real.log k - Real.log p) - ((p - k : ℕ) : ℝ) * (Real.log ((p - k : ℕ) : ℝ) - Real.log p) := by
        dsimp only [q]; field_simp [hp_pos.ne']; ring
      rw [h1, hcast]; ring
    have hlog_rhs : Real.log ((2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k : ℝ) / (p : ℝ)))) =
        (p : ℝ) * binEntNat ((k : ℝ) / (p : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.log_exp]
      unfold binEnt2
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hl2]
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr hlhs_pos) (Set.mem_Ioi.mpr (by positivity))
      (hlog_lhs.trans hlog_rhs.symm)
  have hsqrt : Real.sqrt (2 * (p : ℝ)) / (Real.sqrt (2 * (k : ℝ)) * Real.sqrt (2 * ((p - k : ℕ) : ℝ))) =
      1 / Real.sqrt (2 * (k : ℝ) * ((p - k : ℕ) : ℝ) / (p : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ)),
      ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * (p : ℝ)),
      one_div, ← Real.sqrt_inv]
    congr 1; field_simp [hp_pos.ne', hk_pos.ne', hpk_pos.ne']
  rw [hcho_fac, hfac p (by omega), hfac k hk0, hfac (p - k) (by omega), ← hent_pow, ← hsqrt]
  have hs_ne : Stirling.stirlingSeq k ≠ 0 :=
    (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
  have hs_pk_ne : Stirling.stirlingSeq (p - k) ≠ 0 :=
    (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
  have hsq1 : Real.sqrt (2 * (k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : Real.sqrt (2 * ((p - k : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hp1 : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
  have hp2 : (((p - k : ℕ) : ℝ) / Real.exp 1) ^ (p - k) ≠ 0 := by positivity
  field_simp [hs_ne, hs_pk_ne, hsq1, hsq2, hp1, hp2]

/-- Universal explicit Stirling two-sided bracket on `C(p, k)` for EVERY `1 ≤ k < p`! -/
theorem choose_stirling_bounds {p k : ℕ} (hk0 : 1 ≤ k) (hkp : k < p) :
    (2 * Real.sqrt Real.pi / Real.exp 2) *
      (1 / Real.sqrt (2 * (k : ℝ) * ((p - k : ℕ) : ℝ) / (p : ℝ))) *
      (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k : ℝ) / (p : ℝ))) ≤ (Nat.choose p k : ℝ) ∧
    (Nat.choose p k : ℝ) ≤
      (Real.exp 1 / (Real.sqrt 2 * Real.pi)) *
      (1 / Real.sqrt (2 * (k : ℝ) * ((p - k : ℕ) : ℝ) / (p : ℝ))) *
      (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k : ℝ) / (p : ℝ))) := by
  have hst_bounds : ∀ n : ℕ, 1 ≤ n →
      Real.sqrt Real.pi ≤ Stirling.stirlingSeq n ∧ Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
    intro n hn
    refine ⟨Stirling.sqrt_pi_le_stirlingSeq (by omega), ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hle := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
    change Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 at hle
    rwa [Stirling.stirlingSeq_one] at hle
  obtain ⟨hp_lo, hp_hi⟩ := hst_bounds p (by omega)
  obtain ⟨hk_lo, hk_hi⟩ := hst_bounds k hk0
  obtain ⟨hpk_lo, hpk_hi⟩ := hst_bounds (p - k) (by omega)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hfac_lo : 2 * Real.sqrt Real.pi / Real.exp 2 ≤
      Stirling.stirlingSeq p / (Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k)) := by
    have hden_le : Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k) ≤ (Real.exp 1 / Real.sqrt 2) ^ 2 := by
      rw [sq]; exact mul_le_mul hk_hi hpk_hi (by linarith) (by positivity)
    have hsq_eq : (Real.exp 1 / Real.sqrt 2) ^ 2 = Real.exp 2 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]; norm_num
    have hnum_ge := hp_lo
    have hden_pos : 0 < Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k) :=
      mul_pos (lt_of_lt_of_le hsqpi hk_lo) (lt_of_lt_of_le hsqpi hpk_lo)
    rw [hsq_eq] at hden_le
    calc 2 * Real.sqrt Real.pi / Real.exp 2
        = Real.sqrt Real.pi / (Real.exp 2 / 2) := by ring
      _ ≤ Stirling.stirlingSeq p / (Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k)) :=
          div_le_div₀ (by linarith) hnum_ge hden_pos hden_le
  have hfac_hi : Stirling.stirlingSeq p / (Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k)) ≤
      Real.exp 1 / (Real.sqrt 2 * Real.pi) := by
    have hden_ge : Real.pi ≤ Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k) := by
      calc Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi := (Real.mul_self_sqrt hpi.le).symm
        _ ≤ Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k) :=
            mul_le_mul hk_lo hpk_lo hsqpi.le (by linarith)
    calc Stirling.stirlingSeq p / (Stirling.stirlingSeq k * Stirling.stirlingSeq (p - k))
        ≤ (Real.exp 1 / Real.sqrt 2) / Real.pi :=
          div_le_div₀ (by positivity) hp_hi hpi hden_ge
      _ = Real.exp 1 / (Real.sqrt 2 * Real.pi) := by rw [div_div]
  rw [choose_eq_stirling_ratio hk0 hkp]
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac_lo (by positivity)) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac_hi (by positivity)) (by positivity)

/-- Number of `true` (odd) bits in a binary parity word `w : Fin p → Bool`. -/
def wordOddCount {p : ℕ} (w : Fin p → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun j => w j = true)).card

/-- Number of `true` bits strictly after index `i` in `w : Fin p → Bool`. -/
def suffixOddCount {p : ℕ} (w : Fin p → Bool) (i : Fin p) : ℕ :=
  ((Finset.univ : Finset (Fin p)).filter (fun j => i.val < j.val ∧ w j = true)).card

/-- General `(a, b)` Collatz cycle numerator `C_{a, b}(w) = ∑_{i : w_i = 1} b * 2^i * a^{#{j > i : w_j = 1}}`. -/
def cycleNumAB (a b : ℤ) {p : ℕ} (w : Fin p → Bool) : ℤ :=
  ∑ i : Fin p, if w i then b * (2 : ℤ) ^ i.val * a ^ (suffixOddCount w i) else 0

/-- Compressed Collatz step on `ℚ` (for `2`-adic rationals with odd denominator):
`T_ℚ(q) = q / 2` if `2 ∣ q.num`, else `(3 q + 1) / 2`. -/
def compStepQ (q : ℚ) : ℚ :=
  if q.num % 2 = 0 then q / 2 else (3 * q + 1) / 2

/-- Parity bit of a `2`-adic rational `q ∈ ℤ_{(2)}`: `true` iff `2 ∤ q.num`. -/
def parityBitQ (q : ℚ) : Bool :=
  decide (q.num % 2 ≠ 0)

/-- Cyclic left shift `(rotWord w)_i = w_{(i + 1) mod p}` on `Fin p → Bool`. -/
def rotWord {p : ℕ} (w : Fin p → Bool) : Fin p → Bool :=
  fun i => w ⟨(i.val + 1) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

theorem rotWord_iter_apply {p : ℕ} (w : Fin p → Bool) (t : ℕ) (i : Fin p) :
    rotWord^[t] w i = w ⟨(i.val + t) % p, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩ := by
  induction t generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    dsimp only [rotWord]
    rw [ih]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, add_assoc, add_comm 1 t]

theorem rotWord_iter_self {p : ℕ} (w : Fin p → Bool) : rotWord^[p] w = w := by
  funext i; rw [rotWord_iter_apply]; congr 1
  apply Fin.ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem wordOddCount_rotWord {p : ℕ} (w : Fin p → Bool) :
    wordOddCount (rotWord w) = wordOddCount w := by
  by_cases hp0 : p = 0
  · subst hp0; simp [wordOddCount]
  · have hp : 0 < p := Nat.pos_of_ne_zero hp0
    unfold wordOddCount
    refine Finset.card_bij (fun i _ => ⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ hEq
      have h1 : (i₁.val + 1) % p = (i₂.val + 1) % p := congrArg Fin.val hEq
      have hlt1 := i₁.isLt; have hlt2 := i₂.isLt
      apply Fin.ext
      by_cases c1 : i₁.val + 1 < p <;> by_cases c2 : i₂.val + 1 < p
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
      · have h2 : i₂.val + 1 = p := by omega
        rw [Nat.mod_eq_of_lt c1, h2, Nat.mod_self] at h1; omega
      · have h2 : i₁.val + 1 = p := by omega
        rw [h2, Nat.mod_self, Nat.mod_eq_of_lt c2] at h1; omega
      · omega
    · intro j hj
      let i : Fin p := ⟨if j.val = 0 then p - 1 else j.val - 1, by split_ifs <;> omega⟩
      have hmod : (i.val + 1) % p = j.val := by
        dsimp only [i]; split_ifs with h0
        · rw [Nat.sub_add_cancel hp, Nat.mod_self, h0]
        · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.isLt]
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext hmod⟩
      dsimp only [rotWord]
      have hfin : (⟨(i.val + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = j := Fin.ext hmod
      rw [hfin]; exact (Finset.mem_filter.mp hj).2

/-- `2^p ≠ 3^k` for ALL `p ≥ 1` and ALL `k : ℕ` (parity obstruction). -/
theorem two_pow_ne_three_pow {p k : ℕ} (hp : 1 ≤ p) : (2 : ℤ) ^ p ≠ (3 : ℤ) ^ k := by
  intro hEq
  have h2 : (2 : ℤ) ^ p % 2 = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    rw [pow_succ]; omega
  have h3 : (3 : ℤ) ^ k % 2 = 1 := by
    clear hEq
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  rw [hEq] at h2; omega

/-- Exact rational periodic point `x(w) = C_{3,1}(w) / (2^p - 3^{o(w)}) ∈ ℚ ∩ ℤ_{(2)}`
attached to any binary parity word `w : Fin p → Bool`. -/
def periodicRat {p : ℕ} (w : Fin p → Bool) : ℚ :=
  (cycleNumAB 3 1 w : ℚ) / (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℤ) : ℚ)

private theorem rat_div_parity {C D : ℤ} (hD : D % 2 ≠ 0) :
    ((C : ℚ) / (D : ℚ)).den % 2 = 1 ∧ ((C : ℚ) / (D : ℚ)).num % 2 = C % 2 := by
  set q : ℚ := (C : ℚ) / (D : ℚ)
  have hDne : D ≠ 0 := by intro h; rw [h] at hD; norm_num at hD
  have hEqQ : (q.num : ℚ) / (q.den : ℚ) = (C : ℚ) / (D : ℚ) := by rw [Rat.num_div_den]
  have hcrossQ : (q.num : ℚ) * (D : ℚ) = (C : ℚ) * (q.den : ℚ) := by
    have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hDQ : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hDne
    field_simp [hqden, hDQ] at hEqQ
    linarith only [hEqQ]
  have hcross : q.num * D = C * (q.den : ℤ) := by exact_mod_cast hcrossQ
  have hD_mod : D % 2 = 1 := by omega
  have hden_odd : q.den % 2 = 1 := by
    by_contra hne
    have h2den : 2 ∣ q.den := Nat.dvd_of_mod_eq_zero (by omega)
    have h2numD : (2 : ℤ) ∣ q.num * D := by
      rw [hcross]; obtain ⟨t, ht⟩ := h2den; exact ⟨C * (t : ℤ), by push_cast [ht]; ring⟩
    have h2num : (2 : ℤ) ∣ q.num := by
      have hmod : (q.num * D) % 2 = 0 := Int.emod_eq_zero_of_dvd h2numD
      rw [Int.mul_emod, hD_mod] at hmod
      have hqmod : q.num % 2 = 0 := by omega
      exact Int.dvd_of_emod_eq_zero hqmod
    have h2nat : 2 ∣ q.num.natAbs := by
      obtain ⟨t, ht⟩ := h2num; exact ⟨t.natAbs, by rw [ht, Int.natAbs_mul]; norm_num⟩
    have hcop := Nat.dvd_gcd h2nat h2den
    rw [q.reduced] at hcop; omega
  refine ⟨hden_odd, ?_⟩
  have hmod : (q.num * D) % 2 = (C * (q.den : ℤ)) % 2 := congrArg (fun x : ℤ => x % 2) hcross
  have hd_mod : (q.den : ℤ) % 2 = 1 := by omega
  rw [Int.mul_emod q.num D, Int.mul_emod C (q.den : ℤ), hD_mod, hd_mod] at hmod
  omega

private theorem cycleNumAB_mod_two {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool) :
    cycleNumAB 3 1 w % 2 = if w ⟨0, hp⟩ then 1 else 0 := by
  unfold cycleNumAB
  have hsplit : ∑ i : Fin p, (if w i then (1 : ℤ) * 2 ^ i.val * 3 ^ suffixOddCount w i else 0) =
      (if w ⟨0, hp⟩ then (1 : ℤ) * 2 ^ 0 * 3 ^ suffixOddCount w ⟨0, hp⟩ else 0) +
      ∑ i ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hp⟩,
        (if w i then (1 : ℤ) * 2 ^ i.val * 3 ^ suffixOddCount w i else 0) :=
    (Finset.add_sum_erase (Finset.univ : Finset (Fin p))
      (fun i : Fin p => if w i then (1 : ℤ) * 2 ^ i.val * 3 ^ suffixOddCount w i else 0)
      (Finset.mem_univ (⟨0, hp⟩ : Fin p))).symm
  rw [hsplit]
  have heven : (2 : ℤ) ∣ ∑ i ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hp⟩,
      (if w i then (1 : ℤ) * 2 ^ i.val * 3 ^ suffixOddCount w i else 0) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hne0 : i ≠ ⟨0, hp⟩ := Finset.ne_of_mem_erase hi
    have hpos : 1 ≤ i.val := by
      by_contra h0; push Not at h0
      exact hne0 (Fin.ext (by dsimp; omega))
    split_ifs
    · obtain ⟨m, hm⟩ : ∃ m, i.val = m + 1 := ⟨i.val - 1, by omega⟩
      rw [hm, pow_succ]; exact ⟨(2 : ℤ) ^ m * 3 ^ suffixOddCount w i, by ring⟩
    · exact dvd_zero 2
  have hmod_even : (∑ i ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hp⟩,
      (if w i then (1 : ℤ) * 2 ^ i.val * 3 ^ suffixOddCount w i else 0)) % 2 = 0 :=
    Int.emod_eq_zero_of_dvd heven
  have h3odd : ∀ m : ℕ, (3 : ℤ) ^ m % 2 = 1 := fun m => by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
  rw [Int.add_emod, hmod_even, add_zero, Int.emod_emod]
  cases w ⟨0, hp⟩
  · simp
  · simp [h3odd]

private theorem cycleNumAB_rotWord_step {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool) :
    (w ⟨0, hp⟩ = false → cycleNumAB 3 1 w = 2 * cycleNumAB 3 1 (rotWord w)) ∧
    (w ⟨0, hp⟩ = true → 3 * cycleNumAB 3 1 w + ((2 : ℤ) ^ p - 3 ^ wordOddCount w) =
      2 * cycleNumAB 3 1 (rotWord w)) := by
  have hrot_last : rotWord w ⟨p - 1, by omega⟩ = w ⟨0, hp⟩ := by
    dsimp only [rotWord]; congr 1; apply Fin.ext; dsimp only
    rw [Nat.sub_add_cancel hp, Nat.mod_self]
  have hrot_lt : ∀ j : Fin p, (hj : j.val < p - 1) →
      rotWord w j = w ⟨j.val + 1, by omega⟩ := fun j hj => by
    dsimp only [rotWord]; congr 1; apply Fin.ext; dsimp only
    exact Nat.mod_eq_of_lt (by omega)
  -- Relate `suffixOddCount (rotWord w) j` for `j < p - 1` to `suffixOddCount w (j + 1)`:
  have hsuf_lt : ∀ j : Fin p, (hj : j.val < p - 1) →
      suffixOddCount (rotWord w) j = suffixOddCount w ⟨j.val + 1, by omega⟩ + (if w ⟨0, hp⟩ then 1 else 0) := by
    intro j hj
    unfold suffixOddCount
    set S_rot := (Finset.univ : Finset (Fin p)).filter (fun l => j.val < l.val ∧ rotWord w l = true)
    set S_last := S_rot.filter (fun l => l.val = p - 1)
    set S_mid := S_rot.filter (fun l => l.val < p - 1)
    have hdisj : Disjoint S_mid S_last := Finset.disjoint_left.mpr fun l h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : S_rot = S_mid ∪ S_last := by
      ext l; simp only [S_mid, S_last, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hl; have := l.isLt
        by_cases h : l.val < p - 1
        · exact Or.inl ⟨hl, h⟩
        · exact Or.inr ⟨hl, by omega⟩
      · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hmid_eq : S_mid.card = ((Finset.univ : Finset (Fin p)).filter (fun l => j.val + 1 < l.val ∧ w l = true)).card := by
      refine Finset.card_bij (fun l hl => ⟨l.val + 1, by have := (Finset.mem_filter.mp hl).2; omega⟩) ?_ ?_ ?_
      · intro l hl
        have hl1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2
        have hl2 := (Finset.mem_filter.mp hl).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩
        rw [← hrot_lt l hl2]; exact hl1.2
      · intro l₁ _ l₂ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
      · intro l hl
        have hlt := (Finset.mem_filter.mp hl).2
        have hl_pos : 1 ≤ l.val := by omega
        refine ⟨⟨l.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, ?_⟩, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩
        rw [hrot_lt ⟨l.val - 1, by omega⟩ (by dsimp; omega)]
        convert hlt.2 using 2; exact Fin.ext (by dsimp; omega)
    have hlast_eq : S_last.card = if w ⟨0, hp⟩ then 1 else 0 := by
      cases hw0 : w ⟨0, hp⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro l hl
        have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2.2
        have h2 : l = ⟨p - 1, by omega⟩ := Fin.ext (Finset.mem_filter.mp hl).2
        rw [h2, hrot_last, hw0] at h1; exact Bool.false_ne_true h1
      · simp only [↓reduceIte]
        have hsing : S_last = {⟨p - 1, by omega⟩} := by
          ext l; simp only [S_last, S_rot, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨_, hl⟩; exact Fin.ext hl
          · rintro rfl; exact ⟨⟨by dsimp; omega, by rw [hrot_last, hw0]⟩, rfl⟩
        rw [hsing, Finset.card_singleton]
    rw [hmid_eq, hlast_eq]
  have hsuf_last : suffixOddCount (rotWord w) ⟨p - 1, by omega⟩ = 0 := by
    unfold suffixOddCount; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl; have h1 : p - 1 < l.val := (Finset.mem_filter.mp hl).2.1; have h2 := l.isLt; omega
  have hsuf_zero : w ⟨0, hp⟩ = true → suffixOddCount w ⟨0, hp⟩ + 1 = wordOddCount w := fun hw0 => by
    unfold suffixOddCount wordOddCount
    have hsub : (Finset.univ : Finset (Fin p)).filter (fun j => 0 < j.val ∧ w j = true) ⊆
        (Finset.univ : Finset (Fin p)).filter (fun j => w j = true) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
    have hsdiff : ((Finset.univ : Finset (Fin p)).filter (fun j => w j = true)) \
        ((Finset.univ : Finset (Fin p)).filter (fun j => 0 < j.val ∧ w j = true)) = {⟨0, hp⟩} := by
      ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hwj, hnot⟩; apply Fin.ext; dsimp
        by_contra hne0; exact hnot ⟨Nat.pos_of_ne_zero hne0, hwj⟩
      · rintro rfl; exact ⟨hw0, fun ⟨h, _⟩ => by dsimp at h; omega⟩
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    rw [hsdiff, Finset.card_singleton, add_comm] at hcard
    exact hcard
  -- Split `cycleNumAB 3 1 w` into `i = 0` + `i > 0`, and `cycleNumAB 3 1 (rotWord w)` into `j < p - 1` + `j = p - 1`:
  have hsplit_w : cycleNumAB 3 1 w =
      (if w ⟨0, hp⟩ then (3 : ℤ) ^ suffixOddCount w ⟨0, hp⟩ else 0) +
      ∑ i ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hp⟩,
        (if w i then (2 : ℤ) ^ i.val * 3 ^ suffixOddCount w i else 0) := by
    unfold cycleNumAB
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hp⟩)]
    simp only [one_mul, pow_zero]
  have hsplit_rot : cycleNumAB 3 1 (rotWord w) =
      (if w ⟨0, hp⟩ then (2 : ℤ) ^ (p - 1) else 0) +
      ∑ j ∈ (Finset.univ : Finset (Fin p)).erase ⟨p - 1, by omega⟩,
        (if rotWord w j then (2 : ℤ) ^ j.val * 3 ^ suffixOddCount (rotWord w) j else 0) := by
    unfold cycleNumAB
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨p - 1, by omega⟩)]
    simp only [hrot_last, hsuf_last, pow_zero, mul_one, one_mul]
  -- Reindex `j ∈ univ.erase ⟨p - 1, _⟩` to `i = j + 1 ∈ univ.erase ⟨0, _⟩`:
  have hbij_sum : ∀ c : ℤ,
      (∀ j : Fin p, (hj : j.val < p - 1) →
        (if rotWord w j then (2 : ℤ) ^ j.val * 3 ^ suffixOddCount (rotWord w) j else 0) =
        c * (if w ⟨j.val + 1, by omega⟩ then (2 : ℤ) ^ j.val * 3 ^ suffixOddCount w ⟨j.val + 1, by omega⟩ else 0)) →
      2 * ∑ j ∈ (Finset.univ : Finset (Fin p)).erase ⟨p - 1, by omega⟩,
          (if rotWord w j then (2 : ℤ) ^ j.val * 3 ^ suffixOddCount (rotWord w) j else 0) =
      c * ∑ i ∈ (Finset.univ : Finset (Fin p)).erase ⟨0, hp⟩,
          (if w i then (2 : ℤ) ^ i.val * 3 ^ suffixOddCount w i else 0) := by
    intro c hc
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by have hne := Finset.ne_of_mem_erase hj; have := j.isLt; have : j.val ≠ p - 1 := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ hEq; exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
    · intro i hi
      have hne := Finset.ne_of_mem_erase hi
      have hi1 : 1 ≤ i.val := by by_contra h0; push Not at h0; exact hne (Fin.ext (by dsimp; omega))
      refine ⟨⟨i.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega, Finset.mem_univ _⟩,
        Fin.ext (by dsimp; omega)⟩
    · intro j hj
      have hjlt : j.val < p - 1 := by
        have hne := Finset.ne_of_mem_erase hj; have := j.isLt
        have : j.val ≠ p - 1 := fun h => hne (Fin.ext h); omega
      rw [hc j hjlt]; dsimp only; split_ifs <;> [rw [pow_succ]; skip] <;> ring
  constructor
  · intro hw0
    rw [hsplit_w, hsplit_rot, hw0]
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    have hsum := hbij_sum 1 fun j hj => by
      rw [hrot_lt j hj, hsuf_lt j hj, hw0]; simp
    rw [one_mul] at hsum; exact hsum.symm
  · intro hw0
    rw [hsplit_w, hsplit_rot, hw0]
    simp only [↓reduceIte]
    have hsum := hbij_sum 3 fun j hj => by
      rw [hrot_lt j hj, hsuf_lt j hj, hw0]; simp only [↓reduceIte, pow_succ]
      split_ifs <;> ring
    have hpow2 : 2 * (2 : ℤ) ^ (p - 1) = (2 : ℤ) ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp]
    have hpow3 : 3 * (3 : ℤ) ^ suffixOddCount w ⟨0, hp⟩ = (3 : ℤ) ^ wordOddCount w := by
      rw [← pow_succ', hsuf_zero hw0]
    linarith only [hsum, hpow2, hpow3]

/-- **Theorem 3.1 (`periodicRat_orbit_and_sign_law`) —
Exact Rational Periodic Orbit, Parity Match, and Sign Trichotomy on `ℚ ∩ ℤ_{(2)}`**:
For EVERY `p ≥ 1` and EVERY binary parity word `w : Fin p → Bool`:
1. `compStepQ (periodicRat w) = periodicRat (rotWord w)` and `compStepQ^[p] (periodicRat w) = periodicRat w`;
2. Exact parity match at every step `t`: `parityBitQ (compStepQ^[t] (periodicRat w)) = w ⟨t % p, _⟩`;
3. Exact sign trichotomy:
   - `periodicRat w = 0 ↔ wordOddCount w = 0`,
   - `0 < periodicRat w ↔ 1 ≤ wordOddCount w ∧ 3 ^ wordOddCount w < 2 ^ p`,
   - `periodicRat w < 0 ↔ 2 ^ p < 3 ^ wordOddCount w`! -/
theorem compStepQ_periodicRat {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool) :
    compStepQ (periodicRat w) = periodicRat (rotWord w) := by
  have hD_odd : ((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w) % 2 ≠ 0 := by
    have h2 : (2 : ℤ) ^ p % 2 = 0 := by obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩; rw [pow_succ]; omega
    have h3 : (3 : ℤ) ^ wordOddCount w % 2 = 1 := by
      induction wordOddCount w with
      | zero => norm_num
      | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
    omega
  have hD_ne : (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (sub_ne_zero.mpr (two_pow_ne_three_pow hp))
  have hpar := (rat_div_parity (C := cycleNumAB 3 1 w) hD_odd).2
  have hmod := cycleNumAB_mod_two hp w
  obtain ⟨hstep0, hstep1⟩ := cycleNumAB_rotWord_step hp w
  unfold compStepQ periodicRat
  rw [wordOddCount_rotWord]
  cases hw0 : w ⟨0, hp⟩
  · have hnum0 : (periodicRat w).num % 2 = 0 := by
      unfold periodicRat; rw [hpar, hmod, hw0]; simp
    unfold periodicRat at hnum0
    simp only [hnum0, ↓reduceIte]
    have hC : (cycleNumAB 3 1 w : ℚ) = 2 * (cycleNumAB 3 1 (rotWord w) : ℚ) := by
      exact_mod_cast hstep0 hw0
    rw [hC]; field_simp [hD_ne]
  · have hnum1 : (periodicRat w).num % 2 ≠ 0 := by
      unfold periodicRat; rw [hpar, hmod, hw0]; simp
    unfold periodicRat at hnum1
    simp only [hnum1, ↓reduceIte]
    have hC : 3 * (cycleNumAB 3 1 w : ℚ) + (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℤ) : ℚ) =
        2 * (cycleNumAB 3 1 (rotWord w) : ℚ) := by
      exact_mod_cast hstep1 hw0
    field_simp [hD_ne]; linarith only [hC]

theorem periodicRat_orbit_and_sign_law {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool) :
    (∀ t : ℕ, compStepQ^[t] (periodicRat w) = periodicRat (rotWord^[t] w)) ∧
    compStepQ^[p] (periodicRat w) = periodicRat w ∧
    (∀ t : ℕ, parityBitQ (compStepQ^[t] (periodicRat w)) = w ⟨t % p, Nat.mod_lt t hp⟩) ∧
    (periodicRat w = 0 ↔ wordOddCount w = 0) ∧
    (0 < periodicRat w ↔ 1 ≤ wordOddCount w ∧ 3 ^ wordOddCount w < 2 ^ p) ∧
    (periodicRat w < 0 ↔ 2 ^ p < 3 ^ wordOddCount w) := by
  have hiter : ∀ t : ℕ, compStepQ^[t] (periodicRat w) = periodicRat (rotWord^[t] w) := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, compStepQ_periodicRat hp]
  have hpar : ∀ u : Fin p → Bool, parityBitQ (periodicRat u) = u ⟨0, hp⟩ := by
    intro u
    have hD_odd : ((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount u) % 2 ≠ 0 := by
      have h2 : (2 : ℤ) ^ p % 2 = 0 := by obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩; rw [pow_succ]; omega
      have h3 : (3 : ℤ) ^ wordOddCount u % 2 = 1 := by
        induction wordOddCount u with
        | zero => norm_num
        | succ k ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
      omega
    unfold parityBitQ periodicRat
    rw [(rat_div_parity (C := cycleNumAB 3 1 u) hD_odd).2, cycleNumAB_mod_two hp u]
    cases u ⟨0, hp⟩ <;> simp
  have hC_nn : 0 ≤ cycleNumAB 3 1 w := Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hC_pos_iff : 0 < cycleNumAB 3 1 w ↔ 1 ≤ wordOddCount w := by
    constructor
    · intro hpos
      by_contra h0; push Not at h0
      have ho0 : wordOddCount w = 0 := Nat.lt_one_iff.mp h0
      have hallF : ∀ i : Fin p, w i = false := by
        intro i; by_contra hne
        have ht : w i = true := by cases h : w i <;> simp_all
        have hmem : i ∈ (Finset.univ : Finset (Fin p)).filter (fun j => w j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        have := Finset.card_pos.mpr ⟨i, hmem⟩
        unfold wordOddCount at ho0; omega
      have hC0 : cycleNumAB 3 1 w = 0 := Finset.sum_eq_zero fun i _ => by simp [hallF i]
      omega
    · intro h1
      have hne : ((Finset.univ : Finset (Fin p)).filter (fun j => w j = true)).Nonempty :=
        Finset.card_pos.mp h1
      obtain ⟨i₀, hi₀⟩ := hne
      have hwi0 : w i₀ = true := (Finset.mem_filter.mp hi₀).2
      have hterm_pos : (0 : ℤ) < (if w i₀ then (1 : ℤ) * 2 ^ i₀.val * 3 ^ suffixOddCount w i₀ else 0) := by
        rw [hwi0]; simp only [↓reduceIte]; positivity
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun i : Fin p => if w i then (1 : ℤ) * 2 ^ i.val * 3 ^ suffixOddCount w i else 0)
          (fun i _ => by split_ifs <;> positivity) (Finset.mem_univ i₀))
  have hD_ne : ((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℚ) ≠ 0 := by
    have := two_pow_ne_three_pow (k := wordOddCount w) hp
    exact_mod_cast sub_ne_zero.mpr this
  refine ⟨hiter, by rw [hiter p, rotWord_iter_self], fun t => ?_, ?_, ?_, ?_⟩
  · rw [hiter t, hpar, rotWord_iter_apply]; congr 1; apply Fin.ext; dsimp; simp
  · unfold periodicRat
    rw [div_eq_zero_iff]
    have hD_ne' : (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℤ) : ℚ) ≠ 0 := by
      exact Int.cast_ne_zero.mpr (sub_ne_zero.mpr (two_pow_ne_three_pow hp))
    simp only [hD_ne', or_false, Int.cast_eq_zero]
    constructor
    · intro hC0; by_contra ho; have := hC_pos_iff.mpr (Nat.pos_of_ne_zero ho); omega
    · intro ho0; by_contra hne; have := hC_pos_iff.mp (lt_of_le_of_ne hC_nn (Ne.symm hne)); omega
  · unfold periodicRat
    have hD_pos_iff : (0 : ℚ) < (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℤ) : ℚ) ↔
        3 ^ wordOddCount w < 2 ^ p := by
      rw [Int.cast_pos, sub_pos]; exact_mod_cast Iff.rfl
    constructor
    · intro hpos
      have hCne : cycleNumAB 3 1 w ≠ 0 := by
        intro h0; rw [h0, Int.cast_zero, zero_div] at hpos; exact lt_irrefl _ hpos
      have hCpos : (0 : ℚ) < (cycleNumAB 3 1 w : ℚ) := by
        exact_mod_cast lt_of_le_of_ne hC_nn (Ne.symm hCne)
      have hDpos : (0 : ℚ) < (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℤ) : ℚ) :=
        (div_pos_iff_of_pos_left hCpos).mp hpos
      exact ⟨hC_pos_iff.mp (by exact_mod_cast hCpos), hD_pos_iff.mp hDpos⟩
    · rintro ⟨ho1, hlt⟩
      exact div_pos (by exact_mod_cast hC_pos_iff.mpr ho1) (hD_pos_iff.mpr hlt)
  · unfold periodicRat
    have hD_neg_iff : (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℤ) : ℚ) < 0 ↔
        2 ^ p < 3 ^ wordOddCount w := by
      rw [Int.cast_lt_zero, sub_lt_zero]; exact_mod_cast Iff.rfl
    constructor
    · intro hneg
      have hCne : cycleNumAB 3 1 w ≠ 0 := by
        intro h0; rw [h0, Int.cast_zero, zero_div] at hneg; exact lt_irrefl _ hneg
      have hCpos : (0 : ℚ) < (cycleNumAB 3 1 w : ℚ) := by
        exact_mod_cast lt_of_le_of_ne hC_nn (Ne.symm hCne)
      have hDneg : (((2 : ℤ) ^ p - (3 : ℤ) ^ wordOddCount w : ℤ) : ℚ) < 0 :=
        (div_neg_iff.mp hneg).resolve_right (fun h => not_lt.mpr hCpos.le h.1) |>.2
      exact hD_neg_iff.mp hDneg
    · intro hlt
      have ho1 : 1 ≤ wordOddCount w := by
        by_contra h0; push Not at h0
        have ho0 : wordOddCount w = 0 := Nat.lt_one_iff.mp h0
        rw [ho0, pow_zero] at hlt
        have : 2 ^ 1 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
        omega
      exact div_neg_of_pos_of_neg (by exact_mod_cast hC_pos_iff.mpr ho1) (hD_neg_iff.mpr hlt)

/-- A binary word `w : Fin p → Bool` is primitive iff `p ≥ 1` and no proper cyclic shift fixes `w`. -/
def IsPrimWord {p : ℕ} (w : Fin p → Bool) : Prop :=
  1 ≤ p ∧ ∀ t : ℕ, 0 < t → t < p → rotWord^[t] w ≠ w

instance instDecidableIsPrimWord {p : ℕ} (w : Fin p → Bool) : Decidable (IsPrimWord w) := by
  unfold IsPrimWord
  have hiff : (∀ t : ℕ, 0 < t → t < p → rotWord^[t] w ≠ w) ↔
      ∀ t ∈ Finset.Ioo 0 p, rotWord^[t] w ≠ w := by
    constructor <;> intro h t ht
    · exact h t (Finset.mem_Ioo.mp ht).1 (Finset.mem_Ioo.mp ht).2
    · intro hlt; exact h t (Finset.mem_Ioo.mpr ⟨ht, hlt⟩)
  exact decidable_of_iff (1 ≤ p ∧ ∀ t ∈ Finset.Ioo 0 p, rotWord^[t] w ≠ w) (and_congr_right fun _ => hiff.symm)

/-- Number of primitive binary words of length `p`. -/
def primWordCount (p : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin p → Bool)).filter IsPrimWord).card

/-- Number of primitive binary words of length `p` with odd count `k`. -/
def primWordCountOdd (p k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin p → Bool)).filter (fun w => IsPrimWord w ∧ wordOddCount w = k)).card

/-- Exact Witt necklace count `W(p)` of primitive binary `p`-cycles. -/
def wittNecklace (p : ℕ) : ℕ :=
  primWordCount p / p

/-- Primitive `p`-cycle counts split by sign (`Zero`, `Pos`, `Neg`) of the periodic rational `x(w)`: -/
def zeroPrimCycles (p : ℕ) : ℕ :=
  primWordCountOdd p 0 / p

def posPrimCycles (p : ℕ) : ℕ :=
  (∑ k ∈ (Finset.Icc 1 p).filter (fun k => 3 ^ k < 2 ^ p), primWordCountOdd p k) / p

def negPrimCycles (p : ℕ) : ℕ :=
  (∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k), primWordCountOdd p k) / p

private theorem rotWord_isPrimWord {p : ℕ} {w : Fin p → Bool} (hw : IsPrimWord w) :
    IsPrimWord (rotWord w) := by
  refine ⟨hw.1, fun t ht htp hEq => hw.2 t ht htp ?_⟩
  have hcomm : rotWord^[t] (rotWord w) = rotWord (rotWord^[t] w) := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  rw [hcomm] at hEq
  funext i
  have hrot_inj : Function.Injective (rotWord (p := p)) := by
    intro u v huv
    funext j
    have hlt := j.isLt
    let idx : Fin p := ⟨if j.val = 0 then p - 1 else j.val - 1, by split_ifs <;> omega⟩
    have hmod : (idx.val + 1) % p = j.val := by
      dsimp only [idx]; split_ifs with h0
      · rw [Nat.sub_add_cancel hw.1, Nat.mod_self, h0]
      · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hlt]
    have h := congrFun huv idx
    dsimp only [rotWord] at h
    have hfin : (⟨(idx.val + 1) % p, Nat.mod_lt _ hw.1⟩ : Fin p) = j := Fin.ext hmod
    rwa [hfin] at h
  exact congrFun (hrot_inj hEq) i

private theorem dvd_card_of_rot_invariant_prim {p : ℕ} (hp : 1 ≤ p)
    (S : Finset (Fin p → Bool))
    (hprim : ∀ w ∈ S, IsPrimWord w)
    (hinv : ∀ w ∈ S, rotWord w ∈ S) : p ∣ S.card := by
  let orb (w : Fin p → Bool) : Finset (Fin p → Bool) := (Finset.range p).image (fun t => rotWord^[t] w)
  have hiter_in : ∀ w ∈ S, ∀ t : ℕ, rotWord^[t] w ∈ S := by
    intro w hw t; induction t with
    | zero => exact hw
    | succ t ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  have horb_card : ∀ w ∈ S, (orb w).card = p := by
    intro w hw
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hEq
    have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hfix : rotWord^[b - a] w = w := by
        have h1 : rotWord^[p - a] (rotWord^[a] w) = rotWord^[p - a] (rotWord^[b] w) := congrArg (rotWord^[p - a]) hEq
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel ha'.le, rotWord_iter_self] at h1
        have h2 : p - a + b = p + (b - a) := by omega
        rw [h2, add_comm p (b - a), Function.iterate_add_apply, rotWord_iter_self] at h1
        exact h1.symm
      exact (hprim w hw).2 (b - a) (by omega) (by omega) hfix
    · have hfix : rotWord^[a - b] w = w := by
        have h1 : rotWord^[p - b] (rotWord^[b] w) = rotWord^[p - b] (rotWord^[a] w) := congrArg (rotWord^[p - b]) hEq.symm
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hb'.le, rotWord_iter_self] at h1
        have h2 : p - b + a = p + (a - b) := by omega
        rw [h2, add_comm p (a - b), Function.iterate_add_apply, rotWord_iter_self] at h1
        exact h1.symm
      exact (hprim w hw).2 (a - b) (by omega) (by omega) hfix
  have horb_eq_of_mem : ∀ w u : Fin p → Bool, u ∈ orb w → orb u = orb w := by
    intro w u hu
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hu
    ext v; simp only [orb, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨t, _, rfl⟩
      rw [← Function.iterate_add_apply]
      refine ⟨(t + t₀) % p, Nat.mod_lt _ hp, ?_⟩
      funext i; rw [rotWord_iter_apply, rotWord_iter_apply]
      congr 1; apply Fin.ext; dsimp; rw [Nat.add_mod_mod]
    · rintro ⟨t, _, rfl⟩
      refine ⟨(t + p - t₀ % p) % p, Nat.mod_lt _ hp, ?_⟩
      rw [← Function.iterate_add_apply]
      funext i; rw [rotWord_iter_apply, rotWord_iter_apply]
      congr 1; apply Fin.ext; dsimp
      have hmod : ((t + p - t₀ % p) % p + t₀) % p = t % p := by
        rw [Nat.mod_add_mod]
        have hle : t₀ % p ≤ t + p := le_trans (Nat.mod_lt t₀ hp).le (Nat.le_add_left p t)
        have hdiv := Nat.div_add_mod t₀ p
        have hEq : t + p - t₀ % p + t₀ = t + p * (t₀ / p + 1) := by rw [mul_add, mul_one]; omega
        rw [hEq, Nat.add_mul_mod_self_left]
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
  have hpart : S = (S.image orb).biUnion id := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · intro hw; exact ⟨orb w, ⟨w, hw, rfl⟩, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
    · rintro ⟨O, ⟨u, hu, rfl⟩, hwO⟩
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hwO
      exact hiter_in u hu t
  have hdisj : Set.PairwiseDisjoint (↑(S.image orb) : Set (Finset (Fin p → Bool))) id := by
    intro O₁ h1 O₂ h2 hne
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp h2
    exact Finset.disjoint_left.mpr fun v hv1 hv2 => hne ((horb_eq_of_mem u₁ v hv1).symm.trans (horb_eq_of_mem u₂ v hv2))
  rw [hpart, Finset.card_biUnion hdisj]
  have hconst : ∑ O ∈ S.image orb, (id O).card = ∑ _O ∈ S.image orb, p :=
    Finset.sum_congr rfl fun O hO => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hO; exact horb_card u hu
  rw [hconst, Finset.sum_const, smul_eq_mul]
  exact dvd_mul_left p _

theorem dvd_primWordCount (p : ℕ) (hp : 1 ≤ p) : p ∣ primWordCount p :=
  dvd_card_of_rot_invariant_prim hp _ (fun _ hw => (Finset.mem_filter.mp hw).2)
    (fun _ hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rotWord_isPrimWord (Finset.mem_filter.mp hw).2⟩)

theorem dvd_primWordCountOdd (p k : ℕ) (hp : 1 ≤ p) : p ∣ primWordCountOdd p k :=
  dvd_card_of_rot_invariant_prim hp _ (fun _ hw => (Finset.mem_filter.mp hw).2.1)
    (fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      rotWord_isPrimWord (Finset.mem_filter.mp hw).2.1,
      by rw [wordOddCount_rotWord]; exact (Finset.mem_filter.mp hw).2.2⟩)

/-- Minimal-period divisor decomposition of ALL `2^p` binary words and of each fixed odd-count slice `C(p, k)`! -/
theorem sum_divisors_primWordCount_eq_two_pow {p : ℕ} (hp : 1 ≤ p) :
    ∑ d ∈ p.divisors, primWordCount d = 2 ^ p := by
  -- Biject `Fin p → Bool` with `Σ d ∈ p.divisors, {u : Fin d → Bool | IsPrimWord u}` via minimal period:
  let rep {d : ℕ} (hd : 1 ≤ d) (u : Fin d → Bool) : Fin p → Bool :=
    fun i => u ⟨i.val % d, Nat.mod_lt _ hd⟩
  have hrep_period : ∀ {d : ℕ} (hd : d ∣ p) (u : Fin d → Bool),
      ∀ t : ℕ, rotWord^[t] (rep (Nat.pos_of_dvd_of_pos hd hp) u) = rep (Nat.pos_of_dvd_of_pos hd hp) u ↔
        rotWord^[t] u = u := by
    intro d hd u t
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd hp
    obtain ⟨q, hq⟩ := hd
    constructor
    · intro hEq; funext j
      have hj_lt_p : j.val < p := lt_of_lt_of_le j.isLt (Nat.le_of_dvd hp ⟨q, hq⟩)
      have h := congrFun hEq ⟨j.val, hj_lt_p⟩
      rw [rotWord_iter_apply] at h; dsimp only [rep] at h
      rw [rotWord_iter_apply]
      have hmod1 : (j.val + t) % p % d = (j.val + t) % d := Nat.mod_mod_of_dvd (j.val + t) ⟨q, hq⟩
      have hmod2 : j.val % d = j.val := Nat.mod_eq_of_lt j.isLt
      have h1 : (⟨(j.val + t) % p % d, Nat.mod_lt _ hdpos⟩ : Fin d) = ⟨(j.val + t) % d, Nat.mod_lt _ hdpos⟩ :=
        Fin.ext hmod1
      have h2 : (⟨j.val % d, Nat.mod_lt _ hdpos⟩ : Fin d) = j := Fin.ext hmod2
      rw [h1, h2] at h; exact h
    · intro hEq; funext i
      rw [rotWord_iter_apply]; dsimp only [rep]
      have h := congrFun hEq ⟨i.val % d, Nat.mod_lt _ hdpos⟩
      rw [rotWord_iter_apply] at h
      have hmod : (i.val + t) % p % d = (i.val % d + t) % d := by
        rw [Nat.mod_mod_of_dvd _ ⟨q, hq⟩, Nat.mod_add_mod]
      have h1 : (⟨(i.val + t) % p % d, Nat.mod_lt _ hdpos⟩ : Fin d) = ⟨(i.val % d + t) % d, Nat.mod_lt _ hdpos⟩ :=
        Fin.ext hmod
      rw [h1]; exact h
  -- Partition `univ : Finset (Fin p → Bool)` by minimal period `d ∈ p.divisors`:
  let slice (d : ℕ) : Finset (Fin p → Bool) :=
    if hd : d ∣ p then
      ((Finset.univ : Finset (Fin d → Bool)).filter IsPrimWord).image (rep (Nat.pos_of_dvd_of_pos hd hp))
    else ∅
  have hcard_slice : ∀ d ∈ p.divisors, (slice d).card = primWordCount d := by
    intro d hd
    have hdvd : d ∣ p := Nat.dvd_of_mem_divisors hd
    have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd hp
    dsimp only [slice]; simp only [hdvd, ↓reduceDIte]
    rw [Finset.card_image_of_injOn]
    · rfl
    · intro u₁ _ u₂ _ hEq; funext j
      have hj_lt_p : j.val < p := lt_of_lt_of_le j.isLt (Nat.le_of_dvd hp hdvd)
      have h := congrFun hEq ⟨j.val, hj_lt_p⟩
      dsimp only [rep] at h
      have hfin : (⟨j.val % d, Nat.mod_lt _ hdpos⟩ : Fin d) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rwa [hfin] at h
  have hdisj : Set.PairwiseDisjoint (↑p.divisors : Set ℕ) slice := by
    intro d₁ h1 d₂ h2 hne
    have hd1 : d₁ ∣ p := Nat.dvd_of_mem_divisors h1
    have hd2 : d₂ ∣ p := Nat.dvd_of_mem_divisors h2
    change Disjoint (slice d₁) (slice d₂)
    simp only [slice, hd1, hd2, ↓reduceDIte]
    refine Finset.disjoint_left.mpr fun w hw1 hw2 => ?_
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨u₂, hu₂, hEq⟩ := Finset.mem_image.mp hw2
    have hp1 : IsPrimWord u₁ := (Finset.mem_filter.mp hu₁).2
    have hp2 : IsPrimWord u₂ := (Finset.mem_filter.mp hu₂).2
    have hfix1 : rotWord^[d₁] (rep (Nat.pos_of_dvd_of_pos hd1 hp) u₁) = rep (Nat.pos_of_dvd_of_pos hd1 hp) u₁ :=
      (hrep_period hd1 u₁ d₁).mpr (rotWord_iter_self u₁)
    have hfix2 : rotWord^[d₂] (rep (Nat.pos_of_dvd_of_pos hd2 hp) u₂) = rep (Nat.pos_of_dvd_of_pos hd2 hp) u₂ :=
      (hrep_period hd2 u₂ d₂).mpr (rotWord_iter_self u₂)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [← hEq] at hfix1
      exact hp2.2 d₁ hp1.1 hlt ((hrep_period hd2 u₂ d₁).mp hfix1)
    · rw [hEq] at hfix2
      exact hp1.2 d₂ hp2.1 hgt ((hrep_period hd1 u₁ d₂).mp hfix2)
  have hcover : p.divisors.biUnion slice = Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    have hex : ∃ t : ℕ, 0 < t ∧ rotWord^[t] w = w := ⟨p, hp, rotWord_iter_self w⟩
    classical
    let d := Nat.find hex
    have hd_spec : 0 < d ∧ rotWord^[d] w = w := Nat.find_spec hex
    have hd_dvd_all : ∀ t : ℕ, rotWord^[t] w = w → d ∣ t := by
      intro t ht
      have hr : rotWord^[t % d] w = w := by
        have hq : ∀ q : ℕ, rotWord^[q * d] w = w := fun q => by
          induction q with
          | zero => simp
          | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hd_spec.2, ih]
        have hdiv := Nat.div_add_mod t d
        rw [← hdiv, add_comm, mul_comm, Function.iterate_add_apply, hq (t / d)] at ht
        exact ht
      by_contra hndvd
      have hpos : 0 < t % d := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      exact Nat.find_min hex (Nat.mod_lt t hd_spec.1) ⟨hpos, hr⟩
    have hd_dvd_p : d ∣ p := hd_dvd_all p (rotWord_iter_self w)
    refine ⟨d, Nat.mem_divisors.mpr ⟨hd_dvd_p, by omega⟩, ?_⟩
    dsimp only [slice]; simp only [hd_dvd_p, ↓reduceDIte]
    let u : Fin d → Bool := fun j => w ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_dvd hp hd_dvd_p)⟩
    have hrep_u : rep (Nat.pos_of_dvd_of_pos hd_dvd_p hp) u = w := by
      funext i; dsimp only [rep, u]
      have hq : ∀ q : ℕ, rotWord^[q * d] w = w := fun q => by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hd_spec.2, ih]
      have h := congrFun (hq (i.val / d)) ⟨i.val % d, lt_of_lt_of_le (Nat.mod_lt _ hd_spec.1) (Nat.le_of_dvd hp hd_dvd_p)⟩
      rw [rotWord_iter_apply] at h
      have hdiv : i.val % d + i.val / d * d = i.val := by rw [add_comm, mul_comm]; exact Nat.div_add_mod i.val d
      have hmod : (i.val % d + i.val / d * d) % p = i.val := by rw [hdiv, Nat.mod_eq_of_lt i.isLt]
      have hfin : (⟨(i.val % d + i.val / d * d) % p, Nat.mod_lt _ hp⟩ : Fin p) = i := Fin.ext hmod
      rw [hfin] at h; exact h.symm
    have hu_prim : IsPrimWord u := by
      refine ⟨hd_spec.1, fun t ht htd hEq => ?_⟩
      have hfix := (hrep_period hd_dvd_p u t).mpr hEq
      rw [hrep_u] at hfix
      exact Nat.find_min hex htd ⟨ht, hfix⟩
    exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_prim⟩, hrep_u⟩
  calc ∑ d ∈ p.divisors, primWordCount d
      = ∑ d ∈ p.divisors, (slice d).card := Finset.sum_congr rfl fun d hd => (hcard_slice d hd).symm
    _ = (p.divisors.biUnion slice).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (Fin p → Bool)).card := by rw [hcover]
    _ = 2 ^ p := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Theorem 3.2 (`wittNecklace_moebius_formula` & `wittNecklace_sign_partition`) —
Exact Witt-Necklace Möbius Formula & Exact Sign Decomposition `Pos(p) + Zero(p) + Neg(p) = W(p)`**:
1. For EVERY `p ≥ 1`:
   `((p * wittNecklace p : ℕ) : ℤ) = ∑ d ∈ p.divisors, (ArithmeticFunction.moebius (p / d) : ℤ) * (2 : ℤ) ^ d`;
2. `zeroPrimCycles p = if p = 1 then 1 else 0`;
3. `posPrimCycles p + zeroPrimCycles p + negPrimCycles p = wittNecklace p`! -/
theorem wittNecklace_moebius_formula {p : ℕ} (hp : 1 ≤ p) :
    ((p * wittNecklace p : ℕ) : ℤ) =
      ∑ d ∈ p.divisors, (ArithmeticFunction.moebius (p / d) : ℤ) * (2 : ℤ) ^ d := by
  have hmul : p * wittNecklace p = primWordCount p := Nat.mul_div_cancel' (dvd_primWordCount p hp)
  rw [hmul]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun n => (primWordCount n : ℤ)) (g := fun n => (2 : ℤ) ^ n)).mp
    (fun n hn => by exact_mod_cast sum_divisors_primWordCount_eq_two_pow hn) p hp
  rw [← hinv]
  refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hmul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    exact Nat.mem_divisors.mpr ⟨⟨x.1, by linarith⟩, by omega⟩
  · intro x₁ h1 x₂ h2 hEq
    obtain ⟨hm1, hp0⟩ := Nat.mem_divisorsAntidiagonal.mp h1
    obtain ⟨hm2, _⟩ := Nat.mem_divisorsAntidiagonal.mp h2
    have h2pos : x₁.2 ≠ 0 := by intro h0; rw [h0, mul_zero] at hm1; exact hp0 hm1.symm
    have h1eq : x₁.1 = x₂.1 := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h2pos) (by rw [hm1, ← hm2, hEq])
    exact Prod.ext h1eq hEq
  · intro d hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact ⟨(p / d, d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.div_mul_cancel hdvd, by omega⟩, rfl⟩
  · intro x hx
    obtain ⟨hmul', hp0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have h2pos : 0 < x.2 := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul'; exact hp0 hmul'.symm)
    have hdiv : p / x.2 = x.1 := by rw [← hmul', Nat.mul_div_cancel _ h2pos]
    rw [hdiv, Int.cast_id]

theorem wittNecklace_sign_partition {p : ℕ} (hp : 1 ≤ p) :
    zeroPrimCycles p = (if p = 1 then 1 else 0) ∧
    posPrimCycles p + zeroPrimCycles p + negPrimCycles p = wittNecklace p := by
  -- First compute `primWordCountOdd p 0`:
  have hzero_count : primWordCountOdd p 0 = if p = 1 then 1 else 0 := by
    unfold primWordCountOdd
    by_cases hp1 : p = 1
    · subst hp1
      have hsing : (Finset.univ : Finset (Fin 1 → Bool)).filter (fun w => IsPrimWord w ∧ wordOddCount w = 0) = {fun _ => false} := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, ho0⟩
          funext i; by_contra hne
          have ht : w i = true := by cases h : w i <;> simp_all
          have hmem : i ∈ (Finset.univ : Finset (Fin 1)).filter (fun j => w j = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
          have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
          unfold wordOddCount at ho0; omega
        · rintro rfl
          exact ⟨⟨le_rfl, fun t ht hlt => by omega⟩, by simp [wordOddCount]⟩
      rw [hsing, Finset.card_singleton]; rfl
    · simp only [hp1, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hprim, ho0⟩ := (Finset.mem_filter.mp hw).2
      have hallF : ∀ i : Fin p, w i = false := by
        intro i; by_contra hne
        have ht : w i = true := by cases h : w i <;> simp_all
        have hmem : i ∈ (Finset.univ : Finset (Fin p)).filter (fun j => w j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
        unfold wordOddCount at ho0; omega
      exact hprim.2 1 (by norm_num) (by omega) (by funext i; rw [rotWord_iter_apply, hallF, hallF])
  have hzero_cyc : zeroPrimCycles p = if p = 1 then 1 else 0 := by
    unfold zeroPrimCycles; rw [hzero_count]; split_ifs with h <;> simp [h]
  -- Partition `primWordCount p = ∑ k ∈ range (p + 1), primWordCountOdd p k`:
  have hpart_k : primWordCount p = ∑ k ∈ Finset.range (p + 1), primWordCountOdd p k := by
    unfold primWordCount primWordCountOdd
    have hbi : (Finset.univ : Finset (Fin p → Bool)).filter IsPrimWord =
        (Finset.range (p + 1)).biUnion (fun k => (Finset.univ : Finset (Fin p → Bool)).filter (fun w => IsPrimWord w ∧ wordOddCount w = k)) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
      constructor
      · intro h; refine ⟨wordOddCount w, ?_, h, rfl⟩
        unfold wordOddCount; exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))
      · rintro ⟨_, _, h, _⟩; exact h
    rw [hbi, Finset.card_biUnion]
    intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun w h1 h2 => hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  -- Partition `Finset.range (p + 1)` into `{0} ∪ PosK ∪ NegK` (since `2^p ≠ 3^k`!):
  set PosK := (Finset.Icc 1 p).filter (fun k => 3 ^ k < 2 ^ p)
  set NegK := (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k)
  have h0_not_Pos : 0 ∉ PosK := by simp [PosK]
  have h0_not_Neg : 0 ∉ NegK := by
    simp only [NegK, Finset.mem_filter, Finset.mem_range, pow_zero, not_and, not_lt]
    intro _; exact Nat.one_le_two_pow
  have hPos_Neg_disj : Disjoint PosK NegK := Finset.disjoint_left.mpr fun k h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hK_union : Finset.range (p + 1) = PosK ∪ ({0} ∪ NegK) := by
    ext k; simp only [PosK, NegK, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · intro hk
      by_cases hk0 : k = 0
      · exact Or.inr (Or.inl hk0)
      · have hne : 2 ^ p ≠ 3 ^ k := by
          have h := two_pow_ne_three_pow (k := k) hp; exact_mod_cast h
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr (Or.inr ⟨hk, hlt⟩)
        · exact Or.inl ⟨⟨by omega, by omega⟩, hgt⟩
    · rintro (⟨⟨_, hle⟩, _⟩ | rfl | ⟨hk, _⟩) <;> omega
  have hsum_split : primWordCount p =
      (∑ k ∈ PosK, primWordCountOdd p k) + primWordCountOdd p 0 + ∑ k ∈ NegK, primWordCountOdd p k := by
    rw [hpart_k, hK_union, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · ring
    · exact Finset.disjoint_singleton_left.mpr h0_not_Neg
    · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_right.mpr h0_not_Pos, hPos_Neg_disj⟩
  have hdvd_pos : p ∣ ∑ k ∈ PosK, primWordCountOdd p k := Finset.dvd_sum fun k _ => dvd_primWordCountOdd p k hp
  have hdvd_zero : p ∣ primWordCountOdd p 0 := dvd_primWordCountOdd p 0 hp
  have hdvd_neg : p ∣ ∑ k ∈ NegK, primWordCountOdd p k := Finset.dvd_sum fun k _ => dvd_primWordCountOdd p k hp
  refine ⟨hzero_cyc, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  unfold posPrimCycles zeroPrimCycles negPrimCycles wittNecklace
  rw [mul_add, mul_add, Nat.mul_div_cancel' hdvd_pos, Nat.mul_div_cancel' hdvd_zero,
    Nat.mul_div_cancel' hdvd_neg, Nat.mul_div_cancel' (dvd_primWordCount p hp)]
  exact hsum_split.symm

/-- Cramér–Stirling decay base `ρ_* = 2^(H_2(log 2 / log 3) - 1) ≈ 0.96590655... < 1`. -/
noncomputable def cramerDecayBase : ℝ :=
  (2 : ℝ) ^ (binEnt2 (Real.log 2 / Real.log 3) - 1)

theorem cramerDecayBase_mem_Ioo : 0 < cramerDecayBase ∧ cramerDecayBase < 1 := by
  unfold cramerDecayBase
  have hhi := binEnt2_log2_div_log3_bounds.2
  refine ⟨by positivity, ?_⟩
  rw [← Real.rpow_zero (2 : ℝ)]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- **Theorem 3.3 (`negPrimCycles_cramer_stirling_law`) —
Exact Cramér–Stirling Decay Law for Negative Primitive Cycles & `Pos(p) / W(p) → 1`**:
1. There exist explicit constants `0 < c₁ ≤ c₂` such that for EVERY `p ≥ 3`:
   `c₁ * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p ≤ (negPrimCycles p : ℝ) / (wittNecklace p : ℝ)`
   AND
   `(negPrimCycles p : ℝ) / (wittNecklace p : ℝ) ≤ c₂ * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p`;
2. Exact exponential rate:
   `Filter.Tendsto (fun p : ℕ => Real.log ((negPrimCycles p : ℝ) / (wittNecklace p : ℝ)) / (p : ℝ)) Filter.atTop (nhds (Real.log cramerDecayBase))` (`< 0`);
3. Exact asymptotic full density of positive cycles:
   `Filter.Tendsto (fun p : ℕ => (posPrimCycles p : ℝ) / (wittNecklace p : ℝ)) Filter.atTop (nhds 1)`! -/
theorem negPrimCycles_cramer_stirling_law :
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : ℕ, 3 ≤ p →
      c₁ * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p ≤ (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) ∧
      (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) ≤ c₂ * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p) ∧
    Filter.Tendsto (fun p : ℕ => Real.log ((negPrimCycles p : ℝ) / (wittNecklace p : ℝ)) / (p : ℝ))
      Filter.atTop (nhds (Real.log cramerDecayBase)) ∧
    Filter.Tendsto (fun p : ℕ => (posPrimCycles p : ℝ) / (wittNecklace p : ℝ))
      Filter.atTop (nhds 1) := by
  set θ₀ : ℝ := Real.log 2 / Real.log 3
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨hl2_lo, hl2_hi, hl3_lo, hl3_hi⟩ := log_two_and_three_d11_bounds
  have hθ_lo : (63 / 100 : ℝ) < θ₀ := by
    dsimp only [θ₀]; rw [lt_div_iff₀ hl3]; linarith only [hl2_lo, hl3_hi]
  have hθ_hi : θ₀ < (64 / 100 : ℝ) := by
    dsimp only [θ₀]; rw [div_lt_iff₀ hl3]; linarith only [hl2_hi, hl3_lo]
  have hρ_pow : ∀ p : ℕ, cramerDecayBase ^ p = (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) / (2 : ℝ) ^ p := fun p => by
    unfold cramerDecayBase
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), sub_mul, one_mul,
      mul_comm (binEnt2 (Real.log 2 / Real.log 3)) (p : ℝ),
      Real.rpow_sub (by norm_num), Real.rpow_natCast]
  -- Helper: total non-primitive binary words of length `p` is `≤ 2^(p/2 + 1)`:
  have hnonprim_le : ∀ p : ℕ, 1 ≤ p → 2 ^ p - primWordCount p ≤ 2 ^ (p / 2 + 1) := by
    intro p hp
    have hsum := sum_divisors_primWordCount_eq_two_pow hp
    have hsplit : ∑ d ∈ p.divisors, primWordCount d = primWordCount p + ∑ d ∈ p.divisors.erase p, primWordCount d :=
      (Finset.add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)).symm
    have hsub_le : ∑ d ∈ p.divisors.erase p, primWordCount d ≤ ∑ d ∈ Finset.range (p / 2 + 1), 2 ^ d := by
      have hsub : p.divisors.erase p ⊆ Finset.range (p / 2 + 1) := by
        intro d hd
        have hne : d ≠ p := Finset.ne_of_mem_erase hd
        have hdvd : d ∣ p := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_contra hlt; push Not at hlt
          have hq01 : q = 0 ∨ q = 1 := by omega
          rcases hq01 with rfl | rfl
          · omega
          · rw [mul_one] at hq; exact hne hq.symm
        have hle : d ≤ p / 2 := by rw [hq]; exact Nat.le_div_iff_mul_le (by norm_num) |>.mpr (by nlinarith)
        exact Finset.mem_range.mpr (by omega)
      calc ∑ d ∈ p.divisors.erase p, primWordCount d
          ≤ ∑ d ∈ p.divisors.erase p, 2 ^ d := Finset.sum_le_sum fun d _ => by
              unfold primWordCount
              calc ((Finset.univ : Finset (Fin d → Bool)).filter IsPrimWord).card
                  ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_filter_le _ _
                _ = 2 ^ d := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        _ ≤ ∑ d ∈ Finset.range (p / 2 + 1), 2 ^ d := Finset.sum_le_sum_of_subset hsub
    have hgeom : ∀ m : ℕ, ∑ d ∈ Finset.range m, 2 ^ d < 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have h1 := hgeom (p / 2 + 1)
    omega
  -- Helper: `negPrimWords p := ∑_{2^p < 3^k} primWordCountOdd p k` satisfies `negPrimWords p ≤ negAllWords p` and `negAllWords p - negPrimWords p ≤ 2^(p/2 + 1)`:
  let negAllWords (p : ℕ) : ℕ := ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k), Nat.choose p k
  let negPrimWords (p : ℕ) : ℕ := ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k), primWordCountOdd p k
  have hchoose_card : ∀ p k : ℕ, ((Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = k)).card = Nat.choose p k := by
    intro p k
    have hbij : ((Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = k)).card =
        (Finset.powersetCard k (Finset.univ : Finset (Fin p))).card := by
      refine Finset.card_bij (fun w _ => (Finset.univ : Finset (Fin p)).filter (fun j => w j = true)) ?_ ?_ ?_
      · intro w hw; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2⟩
      · intro w₁ _ w₂ _ hEq; funext j
        have h := Finset.ext_iff.mp hEq j; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
        cases h1 : w₁ j <;> cases h2 : w₂ j <;> simp [h1, h2] at h ⊢
      · intro A hA
        refine ⟨fun j => decide (j ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · unfold wordOddCount
          have hf : (Finset.univ : Finset (Fin p)).filter (fun j => decide (j ∈ A) = true) = A := by ext j; simp
          rw [hf]; exact (Finset.mem_powersetCard.mp hA).2
        · ext j; simp
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hneg_diff : ∀ p : ℕ, 1 ≤ p → negPrimWords p ≤ negAllWords p ∧ negAllWords p - negPrimWords p ≤ 2 ^ (p / 2 + 1) := by
    intro p hp
    have hle_k : ∀ k : ℕ, primWordCountOdd p k ≤ Nat.choose p k := fun k => by
      rw [← hchoose_card p k]; unfold primWordCountOdd
      exact Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.2⟩
    have hle : negPrimWords p ≤ negAllWords p := Finset.sum_le_sum fun k _ => hle_k k
    -- Sum of `C(p, k) - primWordCountOdd p k` over `range (p + 1)` equals `2^p - primWordCount p`:
    have htot_all : ∑ k ∈ Finset.range (p + 1), Nat.choose p k = 2 ^ p := by
      have := add_pow (1 : ℕ) 1 p; norm_num at this; exact this.symm
    have htot_prim : ∑ k ∈ Finset.range (p + 1), primWordCountOdd p k = primWordCount p := by
      unfold primWordCount primWordCountOdd
      have hbi : (Finset.univ : Finset (Fin p → Bool)).filter IsPrimWord =
          (Finset.range (p + 1)).biUnion (fun k => (Finset.univ : Finset (Fin p → Bool)).filter (fun w => IsPrimWord w ∧ wordOddCount w = k)) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
        constructor
        · intro h; refine ⟨wordOddCount w, ?_, h, rfl⟩
          unfold wordOddCount; exact Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp))
        · rintro ⟨_, _, h, _⟩; exact h
      rw [hbi, Finset.card_biUnion]
      intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun w h1 h2 => hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
    have hdiff_le : negAllWords p - negPrimWords p ≤ 2 ^ p - primWordCount p := by
      have h1 : negAllWords p - negPrimWords p =
          ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k), (Nat.choose p k - primWordCountOdd p k) := by
        dsimp only [negAllWords, negPrimWords]
        have hadd : ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k), (Nat.choose p k - primWordCountOdd p k) +
            ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k), primWordCountOdd p k =
            ∑ k ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k), Nat.choose p k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hle_k k)
        omega
      have h2 : ∑ k ∈ Finset.range (p + 1), (Nat.choose p k - primWordCountOdd p k) = 2 ^ p - primWordCount p := by
        have hadd : ∑ k ∈ Finset.range (p + 1), (Nat.choose p k - primWordCountOdd p k) +
            ∑ k ∈ Finset.range (p + 1), primWordCountOdd p k = ∑ k ∈ Finset.range (p + 1), Nat.choose p k := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (hle_k k)
        rw [htot_prim, htot_all] at hadd; omega
      rw [h1, ← h2]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    exact ⟨hle, le_trans hdiff_le (hnonprim_le p hp)⟩
  -- Ratio equivalence: `negPrimCycles p / wittNecklace p = negPrimWords p / primWordCount p`:
  have hratio_eq : ∀ p : ℕ, 1 ≤ p →
      (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) = (negPrimWords p : ℝ) / (primWordCount p : ℝ) := by
    intro p hp
    have hd1 : p ∣ negPrimWords p := Finset.dvd_sum fun k _ => dvd_primWordCountOdd p k hp
    have hd2 : p ∣ primWordCount p := dvd_primWordCount p hp
    have h1 : (p : ℝ) * (negPrimCycles p : ℝ) = (negPrimWords p : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd1
    have h2 : (p : ℝ) * (wittNecklace p : ℝ) = (primWordCount p : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd2
    have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← h1, ← h2, mul_div_mul_left _ _ hp_ne]
  -- Exact characterization `2^p < 3^k ↔ ⌊p * θ₀⌋ + 1 ≤ k` for `p ≥ 1`:
  have hthresh_iff : ∀ p k : ℕ, 1 ≤ p → (2 ^ p < 3 ^ k ↔ ⌊(p : ℝ) * θ₀⌋₊ + 1 ≤ k) := by
    intro p k hp
    have hlog_iff : 2 ^ p < 3 ^ k ↔ (p : ℝ) * θ₀ < (k : ℝ) := by
      have h1 : (2 ^ p < 3 ^ k) ↔ ((2 : ℝ) ^ p < (3 : ℝ) ^ k) := by exact_mod_cast Iff.rfl
      rw [h1, ← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      dsimp only [θ₀]; rw [mul_div_assoc', div_lt_iff₀ hl3]
    rw [hlog_iff]
    constructor
    · intro hlt
      have hle : ⌊(p : ℝ) * θ₀⌋₊ < k := (Nat.floor_lt (by positivity)).mpr hlt
      omega
    · intro hge
      have hlt : ⌊(p : ℝ) * θ₀⌋₊ < k := by omega
      exact (Nat.floor_lt (by positivity)).mp hlt
  -- Universal upper bound on `negAllWords p`: for ALL `p ≥ 3`, `negAllWords p ≤ C_up * p^{-1/2} * 2^(p * H_2(θ₀))`!
  have hnegAll_upper : ∀ p : ℕ, 3 ≤ p →
      (negAllWords p : ℝ) ≤ (5 * Real.exp 1 / (Real.sqrt 2 * Real.pi)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
        (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) := by
    intro p hp
    set k₀ : ℕ := ⌊(p : ℝ) * θ₀⌋₊ + 1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk0_gt : (p : ℝ) * θ₀ < (k₀ : ℝ) := by
      dsimp only [k₀]; push_cast; exact Nat.lt_floor_add_one _
    have hk0_le_p : k₀ ≤ p := by
      have hlt : (p : ℝ) * θ₀ < (p : ℝ) := by nlinarith only [hp_pos, hθ_hi]
      have : ⌊(p : ℝ) * θ₀⌋₊ < p := (Nat.floor_lt (by positivity)).mpr hlt
      dsimp only [k₀]; omega
    -- Geometric ratio bound: for every `k ≥ k₀`, `C(p, k + 1) ≤ (3 / 5) * C(p, k)`:
    have hstep_ratio : ∀ k : ℕ, k₀ ≤ k → (Nat.choose p (k + 1) : ℝ) ≤ (3 / 5 : ℝ) * (Nat.choose p k : ℝ) := by
      intro k hk
      have hrec : (Nat.choose p (k + 1) : ℝ) * ((k : ℝ) + 1) = (Nat.choose p k : ℝ) * ((p - k : ℕ) : ℝ) := by
        have h := Nat.choose_succ_right_eq p k
        have hR : (Nat.choose p (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (Nat.choose p k : ℝ) * ((p - k : ℕ) : ℝ) := by
          exact_mod_cast h
        simpa [Nat.cast_add, Nat.cast_one] using hR
      by_cases hkp : k < p
      · have hpk : ((p - k : ℕ) : ℝ) = (p : ℝ) - (k : ℝ) := Nat.cast_sub hkp.le
        have hk_ge : (63 / 100 : ℝ) * (p : ℝ) < (k : ℝ) := by
          have hk0_le : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith only [hk0_gt, hk0_le, hθ_lo, hp_pos]
        have hratio_le : ((p : ℝ) - (k : ℝ)) ≤ (3 / 5 : ℝ) * ((k : ℝ) + 1) := by linarith only [hk_ge, hp_pos]
        have hnn : (0 : ℝ) ≤ (Nat.choose p k : ℝ) := Nat.cast_nonneg _
        have hmul : (Nat.choose p (k + 1) : ℝ) * ((k : ℝ) + 1) ≤ (3 / 5 : ℝ) * (Nat.choose p k : ℝ) * ((k : ℝ) + 1) := by
          rw [hrec, hpk]; nlinarith only [hratio_le, hnn]
        exact le_of_mul_le_mul_right hmul (by positivity)
      · have hzero : Nat.choose p (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hzero, Nat.cast_zero]; positivity
    have hgeom_tail : (negAllWords p : ℝ) ≤ (5 / 2 : ℝ) * (Nat.choose p k₀ : ℝ) := by
      have hfilt : (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k) = Finset.Ico k₀ (p + 1) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hthresh_iff p k (by omega)]
        exact and_comm
      dsimp only [negAllWords]; rw [hfilt, Nat.cast_sum]
      have hpow_le : ∀ j : ℕ, (Nat.choose p (k₀ + j) : ℝ) ≤ (3 / 5 : ℝ) ^ j * (Nat.choose p k₀ : ℝ) := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          calc (Nat.choose p (k₀ + (j + 1)) : ℝ)
              = (Nat.choose p ((k₀ + j) + 1) : ℝ) := by rw [← Nat.add_assoc]
            _ ≤ (3 / 5 : ℝ) * (Nat.choose p (k₀ + j) : ℝ) := hstep_ratio (k₀ + j) (Nat.le_add_right k₀ j)
            _ ≤ (3 / 5 : ℝ) * ((3 / 5 : ℝ) ^ j * (Nat.choose p k₀ : ℝ)) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = (3 / 5 : ℝ) ^ (j + 1) * (Nat.choose p k₀ : ℝ) := by rw [pow_succ']; ring
      have hbij : ∑ k ∈ Finset.Ico k₀ (p + 1), (Nat.choose p k : ℝ) =
          ∑ j ∈ Finset.range (p + 1 - k₀), (Nat.choose p (k₀ + j) : ℝ) := by
        refine Finset.sum_bij (fun k _ => k - k₀)
          (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega))
          (fun k₁ h1 k₂ h2 hEq => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
          (fun j hj => ⟨k₀ + j, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
          (fun k hk => by rw [Nat.add_sub_of_le (Finset.mem_Ico.mp hk).1])
      rw [hbij]
      calc ∑ j ∈ Finset.range (p + 1 - k₀), (Nat.choose p (k₀ + j) : ℝ)
          ≤ ∑ j ∈ Finset.range (p + 1 - k₀), (3 / 5 : ℝ) ^ j * (Nat.choose p k₀ : ℝ) :=
            Finset.sum_le_sum fun j _ => hpow_le j
        _ = (∑ j ∈ Finset.range (p + 1 - k₀), (3 / 5 : ℝ) ^ j) * (Nat.choose p k₀ : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ (5 / 2 : ℝ) * (Nat.choose p k₀ : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            have hg := geom_sum_mul (3 / 5 : ℝ) (p + 1 - k₀)
            have hnn : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ (p + 1 - k₀) := by positivity
            linarith only [hg, hnn]
    -- Now bound `C(p, k₀)` via Stirling (`k₀ < p` for ALL `p ≥ 3` because `3 * 0.64 = 1.92 < 2` ⇒ `⌊p θ₀⌋ + 1 ≤ p - 1`? Check `p = 3`: `3 * 0.6309 = 1.89`, `⌊1.89⌋ = 1`, `k₀ = 2 < 3`!):
    have hk0_lt_p : k₀ < p := by
      have h1 : (p : ℝ) * θ₀ < (p : ℝ) - 1 := by
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
        nlinarith only [hθ_hi, hp3]
      have hfl : ⌊(p : ℝ) * θ₀⌋₊ < p - 1 := by
        have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
        rw [← hp1] at h1
        exact (Nat.floor_lt (by positivity)).mpr h1
      dsimp only [k₀]; omega
    have hk0_ge1 : 1 ≤ k₀ := Nat.succ_pos _
    have hst := (choose_stirling_bounds hk0_ge1 hk0_lt_p).2
    -- `H_2(k₀ / p) ≤ H_2(θ₀)` because `1/2 ≤ θ₀ < k₀ / p < 1` and `H_2` is strictly decreasing on `[1/2, 1)`!
    have hent_le : binEnt2 ((k₀ : ℝ) / (p : ℝ)) ≤ binEnt2 θ₀ := by
      have hlt : θ₀ < (k₀ : ℝ) / (p : ℝ) := (lt_div_iff₀ hp_pos).mpr (by linarith only [hk0_gt])
      have hlt1 : (k₀ : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast hk0_lt_p)
      exact (binEnt2_strictAntiOn ⟨by linarith only [hθ_lo], by linarith only [hθ_hi]⟩ ⟨by linarith only [hθ_lo, hlt], hlt1⟩ hlt).le
    have hpk0_ge : (1 / 5 : ℝ) * (p : ℝ) ≤ ((p - k₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk0_lt_p.le]
      by_cases hp5 : p ≤ 5
      · have hle : k₀ ≤ p - 1 := by omega
        have h1 : (1 : ℝ) ≤ (p : ℝ) - (k₀ : ℝ) := by
          have hleR : (k₀ : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hle
          rw [Nat.cast_sub (by omega), Nat.cast_one] at hleR
          linarith only [hleR]
        have hp5R : (p : ℝ) ≤ 5 := by exact_mod_cast hp5
        linarith only [h1, hp5R]
      · by_cases hp6 : p = 6
        · subst hp6
          have hfl_lt4 : ⌊((6 : ℕ) : ℝ) * θ₀⌋₊ < 4 := by
            have h6 : ((6 : ℕ) : ℝ) * θ₀ < ((4 : ℕ) : ℝ) := by norm_num; linarith only [hθ_hi]
            exact (Nat.floor_lt (by positivity)).mpr h6
          have hk0_le4 : (k₀ : ℝ) ≤ 4 := by
            have hk0_nat : k₀ ≤ 4 := by
              have : k₀ = ⌊((6 : ℕ) : ℝ) * θ₀⌋₊ + 1 := rfl
              omega
            exact_mod_cast hk0_nat
          norm_num; linarith only [hk0_le4]
        · have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 7 ≤ p by omega)
          have hfl_le : (⌊(p : ℝ) * θ₀⌋₊ : ℝ) ≤ (p : ℝ) * θ₀ := Nat.floor_le (by positivity)
          have hk0_eq : (k₀ : ℝ) = (⌊(p : ℝ) * θ₀⌋₊ : ℝ) + 1 := by dsimp only [k₀]; push_cast; rfl
          nlinarith only [hp7, hfl_le, hk0_eq, hθ_hi]
    have hrad_ge : (1 / 4 : ℝ) * (p : ℝ) ≤ 2 * (k₀ : ℝ) * ((p - k₀ : ℕ) : ℝ) / (p : ℝ) := by
      have hk0_ge : (63 / 100 : ℝ) * (p : ℝ) ≤ (k₀ : ℝ) := by nlinarith only [hk0_gt, hθ_lo, hp_pos]
      rw [le_div_iff₀ hp_pos]
      have hmul := mul_le_mul hk0_ge hpk0_ge (by positivity) (by positivity)
      nlinarith only [hmul, hp_pos]
    have hsqrt_le : 1 / Real.sqrt (2 * (k₀ : ℝ) * ((p - k₀ : ℕ) : ℝ) / (p : ℝ)) ≤ 2 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h1 : Real.sqrt ((1 / 4 : ℝ) * (p : ℝ)) ≤ Real.sqrt (2 * (k₀ : ℝ) * ((p - k₀ : ℕ) : ℝ) / (p : ℝ)) :=
        Real.sqrt_le_sqrt hrad_ge
      have h2 : Real.sqrt ((1 / 4 : ℝ) * (p : ℝ)) = (1 / 2 : ℝ) * Real.sqrt (p : ℝ) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
      rw [h2] at h1
      have hrpow : (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (p : ℝ) := by
        rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
      rw [hrpow]
      have hsq_pos : 0 < (1 / 2 : ℝ) * Real.sqrt (p : ℝ) := by positivity
      calc 1 / Real.sqrt (2 * (k₀ : ℝ) * ((p - k₀ : ℕ) : ℝ) / (p : ℝ))
          ≤ 1 / ((1 / 2 : ℝ) * Real.sqrt (p : ℝ)) := one_div_le_one_div_of_le hsq_pos h1
        _ = 2 * (1 / Real.sqrt (p : ℝ)) := by ring
    have hpow_le : (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k₀ : ℝ) / (p : ℝ))) ≤ (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hent_le hp_pos.le)
    calc (negAllWords p : ℝ)
        ≤ (5 / 2 : ℝ) * (Nat.choose p k₀ : ℝ) := hgeom_tail
      _ ≤ (5 / 2 : ℝ) * ((Real.exp 1 / (Real.sqrt 2 * Real.pi)) *
            (1 / Real.sqrt (2 * (k₀ : ℝ) * ((p - k₀ : ℕ) : ℝ) / (p : ℝ))) *
            (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k₀ : ℝ) / (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left hst (by norm_num)
      _ ≤ (5 / 2 : ℝ) * ((Real.exp 1 / (Real.sqrt 2 * Real.pi)) *
            (2 * (p : ℝ) ^ (-(1 / 2 : ℝ))) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)) hpow_le (by positivity) (by positivity)
      _ = (5 * Real.exp 1 / (Real.sqrt 2 * Real.pi)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
            (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) := by ring
  -- Lower bound on `negAllWords p` for `p ≥ 8`: `negAllWords p ≥ C(p, k₀) ≥ (1/3) * C(p, k₁) ≥ c_lo * p^{-1/2} * 2^(p * H_2(θ₀))`!
  have hnegAll_lower : ∀ p : ℕ, 8 ≤ p →
      (2 * Real.sqrt Real.pi / (3 * Real.exp 2)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
        (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) ≤ (negAllWords p : ℝ) := by
    intro p hp
    set k₁ : ℕ := ⌊(p : ℝ) * θ₀⌋₊
    set k₀ : ℕ := k₁ + 1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp8 : (8 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hk1_le : (k₁ : ℝ) ≤ (p : ℝ) * θ₀ := Nat.floor_le (by positivity)
    have hk1_gt : (p : ℝ) * θ₀ - 1 < (k₁ : ℝ) := by
      have := Nat.lt_floor_add_one ((p : ℝ) * θ₀); linarith only [this]
    have hk1_ge_half : (1 / 2 : ℝ) ≤ (k₁ : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]; nlinarith only [hk1_gt, hθ_lo, hp8]
    have hk1_ge1 : 1 ≤ k₁ := by
      have : (1 : ℝ) ≤ (k₁ : ℝ) := by nlinarith only [hk1_gt, hθ_lo, hp8]
      exact_mod_cast this
    have hk1_lt_p : k₁ < p := by
      have : (k₁ : ℝ) < (p : ℝ) := by nlinarith only [hk1_le, hθ_hi, hp_pos]
      exact_mod_cast this
    have hk0_le_p : k₀ ≤ p := hk1_lt_p
    have hk0_mem : k₀ ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), (hthresh_iff p k₀ (by omega)).mpr le_rfl⟩
    have hge_cho : (Nat.choose p k₀ : ℝ) ≤ (negAllWords p : ℝ) := by
      exact_mod_cast Finset.single_le_sum (f := fun k => Nat.choose p k) (fun _ _ => Nat.zero_le _) hk0_mem
    -- `C(p, k₀) = ((p - k₁) / (k₁ + 1)) * C(p, k₁) ≥ (1 / 3) * C(p, k₁)`:
    have hstep_ge : (1 / 3 : ℝ) * (Nat.choose p k₁ : ℝ) ≤ (Nat.choose p k₀ : ℝ) := by
      have hrec : (Nat.choose p k₀ : ℝ) * ((k₁ : ℝ) + 1) = (Nat.choose p k₁ : ℝ) * ((p : ℝ) - (k₁ : ℝ)) := by
        have h := Nat.choose_succ_right_eq p k₁
        have hR : (Nat.choose p k₀ : ℝ) * ((k₁ + 1 : ℕ) : ℝ) = (Nat.choose p k₁ : ℝ) * ((p - k₁ : ℕ) : ℝ) := by
          exact_mod_cast h
        rw [Nat.cast_sub hk1_lt_p.le, Nat.cast_add, Nat.cast_one] at hR; exact hR
      have hratio : (1 / 3 : ℝ) * ((k₁ : ℝ) + 1) ≤ (p : ℝ) - (k₁ : ℝ) := by
        nlinarith only [hk1_le, hθ_hi, hp8]
      have hnn : (0 : ℝ) ≤ (Nat.choose p k₁ : ℝ) := Nat.cast_nonneg _
      have hmul : (1 / 3 : ℝ) * (Nat.choose p k₁ : ℝ) * ((k₁ : ℝ) + 1) ≤ (Nat.choose p k₀ : ℝ) * ((k₁ : ℝ) + 1) := by
        rw [hrec]; nlinarith only [hratio, hnn]
      exact le_of_mul_le_mul_right hmul (by positivity)
    -- Stirling lower bound on `C(p, k₁)`: `2 * k₁ * (p - k₁) / p ≤ p / 2 ≤ p`, so `1 / √(...) ≥ p^{-1/2}`!
    have hst := (choose_stirling_bounds hk1_ge1 hk1_lt_p).1
    have hrad_le : 2 * (k₁ : ℝ) * ((p - k₁ : ℕ) : ℝ) / (p : ℝ) ≤ (p : ℝ) := by
      rw [Nat.cast_sub hk1_lt_p.le, div_le_iff₀ hp_pos]
      have hsq : 0 ≤ ((p : ℝ) - 2 * (k₁ : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hsq, hp_pos]
    have hsqrt_ge : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / Real.sqrt (2 * (k₁ : ℝ) * ((p - k₁ : ℕ) : ℝ) / (p : ℝ)) := by
      have hrpow : (p : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (p : ℝ) := by
        rw [Real.rpow_neg hp_pos.le, ← Real.sqrt_eq_rpow, one_div]
      rw [hrpow]
      have hrad_pos : 0 < 2 * (k₁ : ℝ) * ((p - k₁ : ℕ) : ℝ) / (p : ℝ) := by
        have : (0 : ℝ) < ((p - k₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk1_ge1
        positivity
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrad_pos) (Real.sqrt_le_sqrt hrad_le)
    -- `H_2(θ₀) ≤ H_2(k₁ / p)` because `1/2 ≤ k₁ / p ≤ θ₀ < 1` and `H_2` is antitone on `[1/2, 1)`!
    have hent_ge : binEnt2 θ₀ ≤ binEnt2 ((k₁ : ℝ) / (p : ℝ)) := by
      have hle : (k₁ : ℝ) / (p : ℝ) ≤ θ₀ := (div_le_iff₀ hp_pos).mpr (by linarith only [hk1_le])
      rcases eq_or_lt_of_le hle with hEq | hlt
      · rw [hEq]
      · exact (binEnt2_strictAntiOn ⟨hk1_ge_half, by linarith only [hθ_hi, hlt]⟩
          ⟨by linarith only [hθ_lo], by linarith only [hθ_hi]⟩ hlt).le
    have hpow_ge : (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) ≤ (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k₁ : ℝ) / (p : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hent_ge hp_pos.le)
    calc (2 * Real.sqrt Real.pi / (3 * Real.exp 2)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀)
        = (1 / 3 : ℝ) * ((2 * Real.sqrt Real.pi / Real.exp 2) * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀)) := by ring
      _ ≤ (1 / 3 : ℝ) * ((2 * Real.sqrt Real.pi / Real.exp 2) *
            (1 / Real.sqrt (2 * (k₁ : ℝ) * ((p - k₁ : ℕ) : ℝ) / (p : ℝ))) *
            (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k₁ : ℝ) / (p : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)) hpow_ge (by positivity) (by positivity)
      _ ≤ (1 / 3 : ℝ) * (Nat.choose p k₁ : ℝ) := mul_le_mul_of_nonneg_left hst (by norm_num)
      _ ≤ (Nat.choose p k₀ : ℝ) := hstep_ge
      _ ≤ (negAllWords p : ℝ) := hge_cho
  -- For EVERY `p ≥ 3`, `1 ≤ negPrimCycles p` (witness: `1^{p-1} 0`) and `2^(p - 1) ≤ primWordCount p` (for `p ≥ 4`, and `primWordCount 3 = 6 ≥ 2^2`):
  have hneg_pos_all : ∀ p : ℕ, 3 ≤ p → 1 ≤ negPrimCycles p := by
    intro p hp
    -- Witness word `w_0`: `w_0 i = decide (i.val < p - 1)` has `o = p - 1`, `3^(p-1) > 2^p`, and is primitive!
    let w₀ : Fin p → Bool := fun i => decide (i.val < p - 1)
    have hw0_prim : IsPrimWord w₀ := by
      refine ⟨by omega, fun t ht htp hEq => ?_⟩
      have h := congrFun hEq ⟨p - 1 - t, by omega⟩
      rw [rotWord_iter_apply] at h
      dsimp only [w₀] at h
      have hmod : (p - 1 - t + t) % p = p - 1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hmod, lt_irrefl, decide_false] at h
      have hlt : p - 1 - t < p - 1 := by omega
      simp only [hlt, decide_true] at h
      exact Bool.false_ne_true h
    have hw0_odd : wordOddCount w₀ = p - 1 := by
      unfold wordOddCount
      have hf : (Finset.univ : Finset (Fin p)).filter (fun j => w₀ j = true) =
          (Finset.univ : Finset (Fin p)).erase ⟨p - 1, by omega⟩ := by
        ext j; simp only [w₀, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, decide_eq_true_eq]
        exact ⟨fun h hEq => by subst hEq; dsimp at h; omega,
          fun hne => by have := j.isLt; by_contra hge; exact hne (Fin.ext (by dsimp; omega))⟩
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h3_gt_2 : 2 ^ p < 3 ^ (p - 1) := by
      have hgen : ∀ m : ℕ, 2 ^ (m + 3) < 3 ^ (m + 2) := by
        intro m; induction m with
        | zero => norm_num
        | succ m ih =>
          rw [show m + 1 + 3 = (m + 3) + 1 by omega, show m + 1 + 2 = (m + 2) + 1 by omega,
            pow_succ 2 (m + 3), pow_succ 3 (m + 2)]
          omega
      have hp_eq : p = (p - 3) + 3 := by omega
      have hp1_eq : p - 1 = (p - 3) + 2 := by omega
      rw [hp1_eq, hp_eq]; exact hgen (p - 3)
    have hprim_pos : 1 ≤ primWordCountOdd p (p - 1) :=
      Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0_prim, hw0_odd⟩⟩
    have hdiv_pos : p ≤ primWordCountOdd p (p - 1) :=
      Nat.le_of_dvd hprim_pos (dvd_primWordCountOdd p (p - 1) (by omega))
    have hmem : p - 1 ∈ (Finset.range (p + 1)).filter (fun k => 2 ^ p < 3 ^ k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3_gt_2⟩
    have hsum_ge : p ≤ negPrimWords p :=
      le_trans hdiv_pos (Finset.single_le_sum (f := fun k => primWordCountOdd p k) (fun _ _ => Nat.zero_le _) hmem)
    exact Nat.le_div_iff_mul_le (by omega) |>.mpr (by simpa using hsum_ge)
  have hprim_ge_half : ∀ p : ℕ, 3 ≤ p → (2 : ℝ) ^ p / 2 ≤ (primWordCount p : ℝ) := by
    intro p hp
    have hdiff := hnonprim_le p (by omega)
    have hpow_le : 2 ^ (p / 2 + 1) ≤ 2 ^ (p - 1) := by
      by_cases hp3 : p = 3
      · subst hp3; norm_num
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hge : 2 ^ (p - 1) ≤ primWordCount p := by
      have h2p : 2 ^ p = 2 ^ (p - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      omega
    have hgeR : ((2 ^ (p - 1) : ℕ) : ℝ) ≤ (primWordCount p : ℝ) := by exact_mod_cast hge
    have hhalf : (2 : ℝ) ^ p / 2 = ((2 ^ (p - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      have hp1 : (2 : ℝ) ^ p = (2 : ℝ) ^ (p - 1) * 2 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [hp1]; ring
    rwa [hhalf]
  have hprim_le_2p : ∀ p : ℕ, (primWordCount p : ℝ) ≤ (2 : ℝ) ^ p := fun p => by
    have hle : primWordCount p ≤ 2 ^ p := by
      unfold primWordCount
      calc ((Finset.univ : Finset (Fin p → Bool)).filter IsPrimWord).card
          ≤ (Finset.univ : Finset (Fin p → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ p := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact_mod_cast hle
  -- Asymptotic dominance: `2^(p/2 + 1) ≤ (1/2) * (2√π / (3 e^2)) * p^{-1/2} * 2^(p * H_2(θ₀))` for all `p ≥ P₀`!
  set c_lo_raw : ℝ := 2 * Real.sqrt Real.pi / (3 * Real.exp 2)
  have hc_lo_raw_pos : 0 < c_lo_raw := by dsimp only [c_lo_raw]; positivity
  have hex_P0 : ∃ P₀ : ℕ, 8 ≤ P₀ ∧ ∀ p : ℕ, P₀ ≤ p →
      (2 : ℝ) ^ (p / 2 + 1) ≤ (c_lo_raw / 2) * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) := by
    -- Since `binEnt2 θ₀ > 9499 / 10000 > 3 / 4`, `(2^(p/2 + 1)) / (2^(p * H_2(θ₀)) * p^{-1/2}) ≤ 2 * p * (2^(-1/4))^p → 0`!
    have hH_gt : (3 / 4 : ℝ) < binEnt2 θ₀ := lt_trans (by norm_num) binEnt2_log2_div_log3_bounds.1
    set q : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    have hq_pos : 0 < q := by dsimp only [q]; positivity
    have hq_lt1 : q < 1 := by
      dsimp only [q]; rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    have hlim : Filter.Tendsto (fun p : ℕ => 2 * (p : ℝ) * q ^ p) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) hq_pos.le hq_lt1
      have h2 := (tendsto_const_nhds (x := (2 : ℝ))).mul h1
      rw [mul_zero] at h2
      refine h2.congr fun p => by simp [pow_one, mul_assoc]
    obtain ⟨P₁, hP₁⟩ := (Metric.tendsto_atTop.mp hlim) (c_lo_raw / 2) (by positivity)
    refine ⟨max P₁ 8, le_max_right _ _, fun p hp => ?_⟩
    have hp1 : P₁ ≤ p := le_trans (le_max_left _ _) hp
    have hp8 : 8 ≤ p := le_trans (le_max_right _ _) hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd := hP₁ p hp1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hq_pow : q ^ p = (2 : ℝ) ^ (-(1 / 4 : ℝ) * (p : ℝ)) := by
      dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have h2half : (2 : ℝ) ^ (p / 2 + 1) ≤ 2 * (2 : ℝ) ^ ((p : ℝ) / 2) := by
      rw [pow_succ, mul_comm]; apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiv : (p / 2 : ℕ) * 2 ≤ p := Nat.div_mul_le_self p 2
      have hdivR : ((p / 2 : ℕ) : ℝ) * 2 ≤ (p : ℝ) := by exact_mod_cast hdiv
      linarith only [hdivR]
    have hsq_le : (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) := by
      have h1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
      calc (p : ℝ) ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = (p : ℝ) := Real.rpow_one _
    have hexp_ge : (p : ℝ) / 2 + (1 / 4 : ℝ) * (p : ℝ) ≤ (p : ℝ) * binEnt2 θ₀ := by nlinarith only [hH_gt, hp_pos]
    calc (2 : ℝ) ^ (p / 2 + 1)
        ≤ 2 * (2 : ℝ) ^ ((p : ℝ) / 2) := h2half
      _ = 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ) * (p : ℝ)) * (2 : ℝ) ^ ((p : ℝ) / 2 + (1 / 4 : ℝ) * (p : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
      _ ≤ 2 * q ^ p * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) := by
          rw [← hq_pow]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge) (by positivity)
      _ = (2 * (p : ℝ) * q ^ p) * ((p : ℝ) ^ (-(1 : ℝ)) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀)) := by
          rw [Real.rpow_neg hp_pos.le, Real.rpow_one]; field_simp [hp_pos.ne']
      _ ≤ (c_lo_raw / 2) * ((p : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀)) := by
          refine mul_le_mul hd.le ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p by omega)) (by norm_num)
      _ = (c_lo_raw / 2) * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) := by ring
  obtain ⟨P₀, hP0_8, hP0_bd⟩ := hex_P0
  -- Combine upper bound (all `p ≥ 3`) and lower bound (split `3 ≤ p < P₀` finitely, `p ≥ P₀` asymptotically)!
  set C_up : ℝ := 10 * Real.exp 1 / (Real.sqrt 2 * Real.pi)
  have hC_up_pos : 0 < C_up := by dsimp only [C_up]; positivity
  have hupper_all : ∀ p : ℕ, 3 ≤ p →
      (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) ≤ C_up * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p := by
    intro p hp
    rw [hratio_eq p (by omega), hρ_pow p]
    have hnum_le : (negPrimWords p : ℝ) ≤ (negAllWords p : ℝ) := by exact_mod_cast (hneg_diff p (by omega)).1
    have hden_ge := hprim_ge_half p hp
    calc (negPrimWords p : ℝ) / (primWordCount p : ℝ)
        ≤ (negAllWords p : ℝ) / ((2 : ℝ) ^ p / 2) :=
          div_le_div₀ (Nat.cast_nonneg _) hnum_le (by positivity) hden_ge
      _ = 2 * (negAllWords p : ℝ) / (2 : ℝ) ^ p := by ring
      _ ≤ 2 * ((5 * Real.exp 1 / (Real.sqrt 2 * Real.pi)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) *
            (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀)) / (2 : ℝ) ^ p := by
          apply div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hnegAll_upper p hp) (by norm_num)) (by positivity)
      _ = C_up * (p : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) / (2 : ℝ) ^ p) := by
          dsimp only [C_up]; ring
  have hlower_large : ∀ p : ℕ, P₀ ≤ p →
      (c_lo_raw / 2) * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p ≤ (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) := by
    intro p hp
    have hp8 : 8 ≤ p := le_trans hP0_8 hp
    rw [hratio_eq p (by omega), hρ_pow p]
    have hdiff := (hneg_diff p (by omega)).2
    have hdiffR : (negAllWords p : ℝ) - (negPrimWords p : ℝ) ≤ (2 : ℝ) ^ (p / 2 + 1) := by
      have h1 : ((negAllWords p - negPrimWords p : ℕ) : ℝ) ≤ ((2 ^ (p / 2 + 1) : ℕ) : ℝ) := by exact_mod_cast hdiff
      rw [Nat.cast_sub (hneg_diff p (by omega)).1, Nat.cast_pow, Nat.cast_ofNat] at h1; exact h1
    have hnum_ge : (c_lo_raw / 2) * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) ≤ (negPrimWords p : ℝ) := by
      have h1 := hnegAll_lower p hp8
      have h2 := hP0_bd p hp
      dsimp only [c_lo_raw] at h2 ⊢
      linarith only [h1, h2, hdiffR]
    have hprim_pos : (0 : ℝ) < (primWordCount p : ℝ) := lt_of_lt_of_le (by positivity) (hprim_ge_half p (by omega))
    calc (c_lo_raw / 2) * (p : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀) / (2 : ℝ) ^ p)
        = ((c_lo_raw / 2) * (p : ℝ) ^ (-(1 / 2 : ℝ)) * (2 : ℝ) ^ ((p : ℝ) * binEnt2 θ₀)) / (2 : ℝ) ^ p := by ring
      _ ≤ (negPrimWords p : ℝ) / (primWordCount p : ℝ) :=
          div_le_div₀ (Nat.cast_nonneg _) hnum_ge hprim_pos (hprim_le_2p p)
  -- Finite minimum over `3 ≤ p < P₀`:
  have hlower_all : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ p : ℕ, 3 ≤ p →
      c₁ * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p ≤ (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) := by
    let ratio (p : ℕ) : ℝ :=
      ((negPrimCycles p : ℝ) / (wittNecklace p : ℝ)) / ((p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p)
    have hratio_pos : ∀ p : ℕ, 3 ≤ p → 0 < ratio p := fun p hp => by
      dsimp only [ratio]
      have hneg_p : (0 : ℝ) < (negPrimCycles p : ℝ) := Nat.cast_pos.mpr (hneg_pos_all p hp)
      have hw_p : (0 : ℝ) < (wittNecklace p : ℝ) := by
        have hpos : (0 : ℝ) < (primWordCount p : ℝ) := lt_of_lt_of_le (by positivity) (hprim_ge_half p hp)
        have hm : (p : ℝ) * (wittNecklace p : ℝ) = (primWordCount p : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (dvd_primWordCount p (by omega))
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        nlinarith only [hpos, hm, hp_pos]
      have hρ_p : 0 < cramerDecayBase := cramerDecayBase_mem_Ioo.1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    -- Take `c₁ = min (c_lo_raw / 2) (∏ p ∈ Ico 3 P₀, min 1 (ratio p))` (elementary strictly positive lower bound, zero `Finset.inf'` hassle!):
    let c₁ : ℝ := min (c_lo_raw / 2) (∏ p ∈ Finset.Ico 3 P₀, min 1 (ratio p))
    have hprod_pos : 0 < ∏ p ∈ Finset.Ico 3 P₀, min 1 (ratio p) :=
      Finset.prod_pos fun p hp => lt_min zero_lt_one (hratio_pos p (Finset.mem_Ico.mp hp).1)
    have hc1_pos : 0 < c₁ := lt_min (by positivity) hprod_pos
    refine ⟨c₁, hc1_pos, fun p hp => ?_⟩
    by_cases hge : P₀ ≤ p
    · exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        (pow_nonneg cramerDecayBase_mem_Ioo.1.le p)) (hlower_large p hge)
    · have hp_mem : p ∈ Finset.Ico 3 P₀ := Finset.mem_Ico.mpr ⟨hp, by omega⟩
      have hprod_le1 : ∀ t : Finset ℕ, (∀ q ∈ t, 0 ≤ min 1 (ratio q)) → ∏ q ∈ t, min 1 (ratio q) ≤ 1 := by
        intro t ht
        induction t using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          have ha_nn : 0 ≤ min 1 (ratio a) := ht a (Finset.mem_cons_self a s)
          have ha_le1 : min 1 (ratio a) ≤ 1 := min_le_left _ _
          have hs_le1 : ∏ q ∈ s, min 1 (ratio q) ≤ 1 := ih fun q hq => ht q (Finset.mem_cons_of_mem hq)
          have hs_nn : 0 ≤ ∏ q ∈ s, min 1 (ratio q) := Finset.prod_nonneg fun q hq => ht q (Finset.mem_cons_of_mem hq)
          nlinarith only [ha_nn, ha_le1, hs_le1, hs_nn]
      have hle_ratio : c₁ ≤ ratio p := by
        calc c₁ ≤ ∏ q ∈ Finset.Ico 3 P₀, min 1 (ratio q) := min_le_right _ _
          _ = min 1 (ratio p) * ∏ q ∈ (Finset.Ico 3 P₀).erase p, min 1 (ratio q) :=
              (Finset.mul_prod_erase _ _ hp_mem).symm
          _ ≤ min 1 (ratio p) * 1 :=
              mul_le_mul_of_nonneg_left
                (hprod_le1 _ fun q hq => le_min zero_le_one (hratio_pos q (Finset.mem_Ico.mp (Finset.mem_of_mem_erase hq)).1).le)
                (le_min zero_le_one (hratio_pos p hp).le)
          _ = min 1 (ratio p) := mul_one _
          _ ≤ ratio p := min_le_right _ _
      have hden_pos : 0 < (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        have hρ_p : 0 < cramerDecayBase := cramerDecayBase_mem_Ioo.1
        positivity
      rw [mul_assoc]; exact (le_div_iff₀ hden_pos).mp hle_ratio
  obtain ⟨c₁, hc1_pos, hc1_bd⟩ := hlower_all
  refine ⟨⟨c₁, C_up, hc1_pos, hC_up_pos, fun p hp => ⟨hc1_bd p hp, hupper_all p hp⟩⟩, ?_, ?_⟩
  · -- Part 2: `(1/p) * log(Neg(p) / W(p)) → log cramerDecayBase` by sandwich!
    have hlog_div : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) := by
      have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simp only [pow_one, one_mul, add_zero] at h1
      exact h1.comp tendsto_natCast_atTop_atTop
    have hlim_c : ∀ c : ℝ, 0 < c →
        Filter.Tendsto (fun p : ℕ => Real.log (c * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p) / (p : ℝ))
          Filter.atTop (nhds (Real.log cramerDecayBase)) := by
      intro c hc
      have h1 : Filter.Tendsto (fun p : ℕ => Real.log c / (p : ℝ) - (1 / 2 : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) + Real.log cramerDecayBase)
          Filter.atTop (nhds (0 - (1 / 2 : ℝ) * 0 + Real.log cramerDecayBase)) := by
        have hc0 : Filter.Tendsto (fun p : ℕ => Real.log c / (p : ℝ)) Filter.atTop (nhds 0) := by
          have h := (tendsto_const_nhds (x := Real.log c)).mul tendsto_one_div_atTop_nhds_zero_nat
          rw [mul_zero] at h; exact h.congr fun p => by ring
        exact (hc0.sub ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlog_div)).add tendsto_const_nhds
      simp only [mul_zero, sub_zero, zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
      have hρ_pos : 0 < cramerDecayBase := cramerDecayBase_mem_Ioo.1
      rw [Real.log_mul (by positivity) (pow_pos hρ_pos p).ne',
        Real.log_mul hc.ne' (Real.rpow_pos_of_pos hp_pos _).ne',
        Real.log_rpow hp_pos, Real.log_pow]
      field_simp [hp_pos.ne']; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_c c₁ hc1_pos) (hlim_c C_up hC_up_pos) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 3] with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hρ_pos : 0 < cramerDecayBase := cramerDecayBase_mem_Ioo.1
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) (hc1_bd p hp)) hp_pos.le
    · filter_upwards [Filter.eventually_ge_atTop 3] with p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hρ_pos : 0 < cramerDecayBase := cramerDecayBase_mem_Ioo.1
      have hneg_pos : 0 < (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) :=
        lt_of_lt_of_le (by positivity) (hc1_bd p hp)
      exact div_le_div_of_nonneg_right
        (Real.log_le_log hneg_pos (hupper_all p hp)) hp_pos.le
  · -- Part 3: `Pos(p) / W(p) = 1 - Neg(p) / W(p) → 1` for `p ≥ 2` (since `Zero(p) = 0`)!
    have hneg_zero : Filter.Tendsto (fun p : ℕ => (negPrimCycles p : ℝ) / (wittNecklace p : ℝ)) Filter.atTop (nhds 0) := by
      have hup_zero : Filter.Tendsto (fun p : ℕ => C_up * cramerDecayBase ^ p) Filter.atTop (nhds 0) := by
        have h := (tendsto_const_nhds (x := C_up)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one cramerDecayBase_mem_Ioo.1.le cramerDecayBase_mem_Ioo.2)
        rwa [mul_zero] at h
      refine squeeze_zero' ?_ ?_ hup_zero
      · filter_upwards [Filter.eventually_ge_atTop 3] with p _; positivity
      · filter_upwards [Filter.eventually_ge_atTop 3] with p hp
        refine le_trans (hupper_all p hp) ?_
        have hle1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
          calc (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (p : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
            _ = 1 := Real.rpow_zero _
        have hmul := mul_le_mul_of_nonneg_left hle1 hC_up_pos.le
        rw [mul_one] at hmul
        exact mul_le_mul_of_nonneg_right hmul (pow_nonneg cramerDecayBase_mem_Ioo.1.le p)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hneg_zero
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with p hp
    obtain ⟨hz, hpart⟩ := wittNecklace_sign_partition (show 1 ≤ p by omega)
    have hp_ne1 : p ≠ 1 := by omega
    simp only [hp_ne1, ↓reduceIte] at hz
    rw [hz, add_zero] at hpart
    have hw_pos : (0 : ℝ) < (wittNecklace p : ℝ) := by
      have hpos : (0 : ℝ) < (primWordCount p : ℝ) := lt_of_lt_of_le (by positivity) (hprim_ge_half p hp)
      have hm : (p : ℝ) * (wittNecklace p : ℝ) = (primWordCount p : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (dvd_primWordCount p (by omega))
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith only [hpos, hm, hp_pos]
    have hpartR : (posPrimCycles p : ℝ) + (negPrimCycles p : ℝ) = (wittNecklace p : ℝ) := by
      exact_mod_cast hpart
    field_simp [hw_pos.ne']; linarith only [hpartR]

end WittNecklaceRationalPeriodicOrbits

/-!
================================================================================
PART 4 — EXACT CYCLE-NUMERATOR GENERATING FUNCTION, 6-REGIME PERIODIC-POINT MEAN
PHASE DIAGRAM (`[CC4]`), & EXACT `2`-ADIC RUELLE `2^{-α}` SPECTRAL GAP (`[CA4]`)
================================================================================
-/

section CycleMeanSixRegimeDiagramAndRuelleGap

/-! ### Part 4A: Exact Generating Function & Complementary Slice Duality (`[CC4]`) -/

private theorem sum_word_factor_at_bit (a : ℤ) (p : ℕ) (z : ℝ) (i : Fin p) :
    ∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => w i = true),
      z ^ wordOddCount w * (a : ℝ) ^ suffixOddCount w i =
    z * (1 + z) ^ i.val * (1 + (a : ℝ) * z) ^ (p - 1 - i.val) := by
  -- Express each term as `z * ∏_{j ≠ i} (if w j then (if i < j then a*z else z) else 1)`!
  let wt (j : Fin p) (b : Bool) : ℝ :=
    if b then (if i.val < j.val then (a : ℝ) * z else z) else 1
  have hterm : ∀ w : Fin p → Bool, w i = true →
      z ^ wordOddCount w * (a : ℝ) ^ suffixOddCount w i =
      z * ∏ j ∈ (Finset.univ : Finset (Fin p)).erase i, wt j (w j) := by
    intro w hwi
    have hprod_split : ∏ j ∈ (Finset.univ : Finset (Fin p)).erase i, wt j (w j) =
        (∏ j ∈ ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => w j = true),
          if i.val < j.val then (a : ℝ) * z else z) *
        (∏ j ∈ ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => ¬ (w j = true)), (1 : ℝ)) := by
      rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ : Finset (Fin p)).erase i) (fun j => w j = true)]
      congr 1
      · refine Finset.prod_congr rfl fun j hj => by
          have hwj := (Finset.mem_filter.mp hj).2; simp [wt, hwj]
      · refine Finset.prod_congr rfl fun j hj => by
          have hwj := (Finset.mem_filter.mp hj).2; simp [wt, hwj]
    rw [hprod_split, Finset.prod_const_one, mul_one]
    set S := ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => w j = true)
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => i.val < j.val)]
    have hgt : ∏ j ∈ S.filter (fun j => i.val < j.val), (if i.val < j.val then (a : ℝ) * z else z) =
        ((a : ℝ) * z) ^ suffixOddCount w i := by
      have hcongr : ∏ j ∈ S.filter (fun j => i.val < j.val), (if i.val < j.val then (a : ℝ) * z else z) =
          ∏ _j ∈ S.filter (fun j => i.val < j.val), ((a : ℝ) * z) :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const]
      congr 1; unfold suffixOddCount; congr 1
      ext j; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨⟨_, hwj⟩, hlt⟩ => ⟨hlt, hwj⟩, fun ⟨hlt, hwj⟩ => ⟨⟨fun hEq => by subst hEq; omega, hwj⟩, hlt⟩⟩
    have hle : ∏ j ∈ S.filter (fun j => ¬ (i.val < j.val)), (if i.val < j.val then (a : ℝ) * z else z) =
        z ^ (S.filter (fun j => ¬ (i.val < j.val))).card := by
      have hcongr : ∏ j ∈ S.filter (fun j => ¬ (i.val < j.val)), (if i.val < j.val then (a : ℝ) * z else z) =
          ∏ _j ∈ S.filter (fun j => ¬ (i.val < j.val)), z :=
        Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const]
    rw [hgt, hle, mul_pow]
    have hcard_S : S.card + 1 = wordOddCount w := by
      unfold wordOddCount
      have hsub : S ⊆ (Finset.univ : Finset (Fin p)).filter (fun j => w j = true) :=
        fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      have hsdiff : ((Finset.univ : Finset (Fin p)).filter (fun j => w j = true)) \ S = {i} := by
        ext j; simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true, Finset.mem_singleton]
        constructor
        · rintro ⟨hwj, hnot⟩; by_contra hne; exact hnot ⟨hne, hwj⟩
        · rintro rfl; exact ⟨hwi, fun ⟨h, _⟩ => h rfl⟩
      have h := Finset.card_sdiff_add_card_eq_card hsub
      rw [hsdiff, Finset.card_singleton, add_comm] at h; exact h
    have hcard_split : suffixOddCount w i + (S.filter (fun j => ¬ (i.val < j.val))).card = S.card := by
      have h1 := Finset.card_filter_add_card_filter_not (s := S) (p := fun j => i.val < j.val)
      have hsf : S.filter (fun j => i.val < j.val) = (Finset.univ : Finset (Fin p)).filter (fun j => i.val < j.val ∧ w j = true) := by
        ext j; simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun ⟨⟨_, hwj⟩, hlt⟩ => ⟨hlt, hwj⟩, fun ⟨hlt, hwj⟩ => ⟨⟨fun hEq => by subst hEq; omega, hwj⟩, hlt⟩⟩
      rw [hsf] at h1; exact h1
    have hexp : 1 + suffixOddCount w i + (S.filter (fun j => ¬ (i.val < j.val))).card = wordOddCount w := by omega
    rw [← hexp, pow_add, pow_add, pow_one]; ring
  rw [Finset.sum_congr rfl fun w hw => hterm w (Finset.mem_filter.mp hw).2, ← Finset.mul_sum]
  -- Biject `{w | w i = true}` with `Finset.univ : Finset (∀ j : {j : Fin p // j ≠ i}, Bool)` via `Fintype.prod_sum`!
  have hprod_sum : ∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => w i = true),
        ∏ j ∈ (Finset.univ : Finset (Fin p)).erase i, wt j (w j) =
      ∏ j ∈ (Finset.univ : Finset (Fin p)).erase i, (wt j false + wt j true) := by
    have hbij : ∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => w i = true),
          ∏ j ∈ (Finset.univ : Finset (Fin p)).erase i, wt j (w j) =
        ∑ u : {j : Fin p // j ≠ i} → Bool, ∏ j : {j : Fin p // j ≠ i}, wt j.1 (u j) := by
      refine Finset.sum_bij (fun w _ j => w j.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro w₁ h1 w₂ h2 hEq
        funext j
        by_cases hji : j = i
        · subst hji; exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
        · exact congrFun hEq ⟨j, hji⟩
      · intro u _
        refine ⟨fun j => if h : j = i then true else u ⟨j, h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
        funext ⟨j, hj⟩; simp [hj]
      · intro w _
        refine Finset.prod_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => congrArg Subtype.val hEq)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun _ _ => rfl)
    rw [hbij, ← Fintype.prod_sum]
    have hbool : ∀ j : {j : Fin p // j ≠ i}, ∑ b : Bool, wt j.1 b = wt j.1 false + wt j.1 true := fun j => by
      simp [add_comm]
    simp_rw [hbool]
    refine Finset.prod_bij (fun j _ => j.1)
      (fun j _ => Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ hEq => Subtype.ext hEq)
      (fun j hj => ⟨⟨j, Finset.ne_of_mem_erase hj⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hprod_sum]
  -- Split `univ.erase i` into `{j < i}` (card `i.val`, factor `1 + z`) and `{j > i}` (card `p - 1 - i.val`, factor `1 + a*z`)!
  rw [← Finset.prod_filter_mul_prod_filter_not ((Finset.univ : Finset (Fin p)).erase i) (fun j => i.val < j.val)]
  have hgt_prod : ∏ j ∈ ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => i.val < j.val),
        (wt j false + wt j true) = (1 + (a : ℝ) * z) ^ (p - 1 - i.val) := by
    have hcongr : ∏ j ∈ ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => i.val < j.val),
          (wt j false + wt j true) =
        ∏ _j ∈ ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => i.val < j.val), (1 + (a : ℝ) * z) :=
      Finset.prod_congr rfl fun j hj => by
        have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
        dsimp only [wt]; simp only [Bool.false_eq_true, ↓reduceIte, hlt]
    rw [hcongr, Finset.prod_const]
    congr 1
    have hcard : (((Finset.univ : Finset (Fin p)).erase i).filter (fun j => i.val < j.val)).card =
        (Finset.Ioo i.val p).card := by
      refine Finset.card_bij (fun j _ => j.val)
        (fun j hj => Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
        (fun _ _ _ _ hEq => Fin.ext hEq)
        (fun m hm => ⟨⟨m, (Finset.mem_Ioo.mp hm).2⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => by have h1 := congrArg Fin.val h; dsimp at h1; have h2 := (Finset.mem_Ioo.mp hm).1; omega, Finset.mem_univ _⟩,
           (Finset.mem_Ioo.mp hm).1⟩, rfl⟩)
    rw [hcard, Nat.card_Ioo]; omega
  have hlt_prod : ∏ j ∈ ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => ¬ (i.val < j.val)),
        (wt j false + wt j true) = (1 + z) ^ i.val := by
    have hcongr : ∏ j ∈ ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => ¬ (i.val < j.val)),
          (wt j false + wt j true) =
        ∏ _j ∈ ((Finset.univ : Finset (Fin p)).erase i).filter (fun j => ¬ (i.val < j.val)), (1 + z) :=
      Finset.prod_congr rfl fun j hj => by
        have hnot : ¬ (i.val < j.val) := (Finset.mem_filter.mp hj).2
        dsimp only [wt]; simp only [Bool.false_eq_true, ↓reduceIte, hnot]
    rw [hcongr, Finset.prod_const]
    congr 1
    have hcard : (((Finset.univ : Finset (Fin p)).erase i).filter (fun j => ¬ (i.val < j.val))).card =
        (Finset.range i.val).card := by
      refine Finset.card_bij (fun j _ => j.val)
        (fun j hj => by
          have hne := Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1
          have hnot := (Finset.mem_filter.mp hj).2
          have hne_val : j.val ≠ i.val := fun h => hne (Fin.ext h)
          exact Finset.mem_range.mpr (by omega))
        (fun _ _ _ _ hEq => Fin.ext hEq)
        (fun m hm => ⟨⟨m, lt_trans (Finset.mem_range.mp hm) i.isLt⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨fun h => by have h1 := congrArg Fin.val h; dsimp at h1; have h2 := Finset.mem_range.mp hm; omega, Finset.mem_univ _⟩,
           by dsimp; have := Finset.mem_range.mp hm; omega⟩, rfl⟩)
    rw [hcard, Finset.card_range]
  rw [hgt_prod, hlt_prod]; ring

/-- **Theorem 4.1 (`cycleNumAB_genfn`, `sum_cycleNum_total`, `sum_cycleNum_slice_eq`) —
Exact Generating Function & Complementary Slice Duality (`[CC4]`)**:
1. For ALL `a b : ℤ`, `p : ℕ`, `z : ℝ`:
   `((a - 2) * z - 1) * ∑_{w : Fin p → Bool} z^{o(w)} C_{a,b}(w) = b * z * ((1 + a * z)^p - (2 + 2 * z)^p)`;
2. Total `3x + 1` cycle numerator sum (`p ≥ 1`): `∑_w C(w) = p * 4^(p - 1)`;
3. Exact slice duality (`k ≤ p`):
   `∑_{o(w) = k} C(w) = ∑_{j < k} C(p, j) (2^p - 3^j) = ∑_{j ∈ Icc k p} C(p, j) (3^j - 2^p)`! -/
theorem cycleNumAB_genfn (a b : ℤ) (p : ℕ) (z : ℝ) :
    (((a : ℝ) - 2) * z - 1) *
      ∑ w : Fin p → Bool, z ^ wordOddCount w * (cycleNumAB a b w : ℝ) =
    (b : ℝ) * z * ((1 + (a : ℝ) * z) ^ p - (2 + 2 * z) ^ p) := by
  -- Swap sums over `w` and `i : Fin p`:
  have hswap : ∑ w : Fin p → Bool, z ^ wordOddCount w * (cycleNumAB a b w : ℝ) =
      (b : ℝ) * z * ∑ i ∈ Finset.range p, (2 + 2 * z) ^ i * (1 + (a : ℝ) * z) ^ (p - 1 - i) := by
    have h1 : ∑ w : Fin p → Bool, z ^ wordOddCount w * (cycleNumAB a b w : ℝ) =
        ∑ i : Fin p, (b : ℝ) * (2 : ℝ) ^ i.val *
          ∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => w i = true),
            z ^ wordOddCount w * (a : ℝ) ^ suffixOddCount w i := by
      have hexp : ∀ w : Fin p → Bool, z ^ wordOddCount w * (cycleNumAB a b w : ℝ) =
          ∑ i : Fin p, if w i then (b : ℝ) * (2 : ℝ) ^ i.val * (z ^ wordOddCount w * (a : ℝ) ^ suffixOddCount w i) else 0 := by
        intro w; unfold cycleNumAB; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      simp_rw [hexp]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [h1]
    simp_rw [sum_word_factor_at_bit]
    have h2 : ∑ i : Fin p, (b : ℝ) * (2 : ℝ) ^ i.val * (z * (1 + z) ^ i.val * (1 + (a : ℝ) * z) ^ (p - 1 - i.val)) =
        (b : ℝ) * z * ∑ i : Fin p, (2 + 2 * z) ^ i.val * (1 + (a : ℝ) * z) ^ (p - 1 - i.val) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (2 + 2 * z : ℝ) = 2 * (1 + z) by ring, mul_pow]; ring
    rw [h2]; congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (2 + 2 * z) ^ i * (1 + (a : ℝ) * z) ^ (p - 1 - i)) p
  rw [hswap]
  have hrev : ∑ i ∈ Finset.range p, (2 + 2 * z) ^ i * (1 + (a : ℝ) * z) ^ (p - 1 - i) =
      ∑ j ∈ Finset.range p, (1 + (a : ℝ) * z) ^ j * (2 + 2 * z) ^ (p - 1 - j) := by
    refine Finset.sum_bij (fun i _ => p - 1 - i)
      (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ h1 i₂ h2 hEq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
      (fun j hj => ⟨p - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega), by have := Finset.mem_range.mp hj; omega⟩)
      (fun i hi => by have := Finset.mem_range.mp hi; rw [show p - 1 - (p - 1 - i) = i by omega, mul_comm])
  rw [hrev]
  have hgeom := geom_sum₂_mul (1 + (a : ℝ) * z) (2 + 2 * z) p
  have hdiff : (1 + (a : ℝ) * z) - (2 + 2 * z) = ((a : ℝ) - 2) * z - 1 := by ring
  rw [hdiff] at hgeom
  calc (((a : ℝ) - 2) * z - 1) * ((b : ℝ) * z * ∑ j ∈ Finset.range p, (1 + (a : ℝ) * z) ^ j * (2 + 2 * z) ^ (p - 1 - j))
      = (b : ℝ) * z * ((∑ j ∈ Finset.range p, (1 + (a : ℝ) * z) ^ j * (2 + 2 * z) ^ (p - 1 - j)) * (((a : ℝ) - 2) * z - 1)) := by ring
    _ = (b : ℝ) * z * ((1 + (a : ℝ) * z) ^ p - (2 + 2 * z) ^ p) := by rw [hgeom]

theorem sum_cycleNum_total {p : ℕ} (hp : 1 ≤ p) :
    ∑ w : Fin p → Bool, (cycleNumAB 3 1 w : ℝ) = (p : ℝ) * (4 : ℝ) ^ (p - 1) := by
  have hexp : ∀ w : Fin p → Bool, (cycleNumAB 3 1 w : ℝ) =
      ∑ i : Fin p, if w i then (1 : ℝ) * (2 : ℝ) ^ i.val * ((1 : ℝ) ^ wordOddCount w * (3 : ℝ) ^ suffixOddCount w i) else 0 := by
    intro w; unfold cycleNumAB; push_cast
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  simp_rw [hexp]; rw [Finset.sum_comm]
  have h1 : ∀ i : Fin p,
      ∑ w : Fin p → Bool, (if w i then (1 : ℝ) * (2 : ℝ) ^ i.val * ((1 : ℝ) ^ wordOddCount w * (3 : ℝ) ^ suffixOddCount w i) else 0) =
      (4 : ℝ) ^ (p - 1) := fun i => by
    have hfilt : ∑ w : Fin p → Bool, (if w i then (1 : ℝ) * (2 : ℝ) ^ i.val * ((1 : ℝ) ^ wordOddCount w * (3 : ℝ) ^ suffixOddCount w i) else 0) =
        (2 : ℝ) ^ i.val * ∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => w i = true),
          (1 : ℝ) ^ wordOddCount w * ((3 : ℤ) : ℝ) ^ suffixOddCount w i := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => by split_ifs <;> norm_num
    rw [hfilt, sum_word_factor_at_bit 3 p 1 i]
    norm_num
    rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num, ← pow_add,
      show i.val + (p - 1 - i.val) = p - 1 by have := i.isLt; omega]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem poly_coeffs_eq_zero_of_eval_zero {n : ℕ} {c : ℕ → ℝ}
    (h : ∀ z : ℝ, ∑ k ∈ Finset.range (n + 1), c k * z ^ k = 0) :
    ∀ m : ℕ, m ≤ n → c m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmn
    -- For `z ≠ 0`, divide `∑_{k = m}^n c k * z^k = 0` by `z^m` to get `c m + z * R(z) = 0`:
    have hfn : ∀ z : ℝ, z ≠ 0 →
        c m + z * ∑ j ∈ Finset.range (n - m), c (m + 1 + j) * z ^ j = 0 := by
      intro z hz
      have hz0 := h z
      have hsplit : ∑ k ∈ Finset.range (n + 1), c k * z ^ k =
          (∑ k ∈ Finset.range m, c k * z ^ k) +
          (c m * z ^ m + ∑ j ∈ Finset.range (n - m), c (m + 1 + j) * z ^ (m + 1 + j)) := by
        rw [show n + 1 = m + (n + 1 - m) by omega, Finset.sum_range_add]
        congr 1
        rw [show n + 1 - m = (n - m) + 1 by omega, Finset.sum_range_succ']
        rw [add_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hidx : m + (j + 1) = m + 1 + j := by omega
        rw [hidx]
      have hpre : ∑ k ∈ Finset.range m, c k * z ^ k = 0 :=
        Finset.sum_eq_zero fun k hk => by rw [ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega), zero_mul]
      rw [hsplit, hpre, zero_add] at hz0
      have hfac : c m * z ^ m + ∑ j ∈ Finset.range (n - m), c (m + 1 + j) * z ^ (m + 1 + j) =
          z ^ m * (c m + z * ∑ j ∈ Finset.range (n - m), c (m + 1 + j) * z ^ j) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ => by rw [pow_add, pow_add, pow_one]; ring
      rw [hfac] at hz0
      exact (mul_eq_zero.mp hz0).resolve_left (pow_ne_zero m hz)
    -- Let `z = 1 / (N + 1) → 0`:
    have htend : Filter.Tendsto (fun N : ℕ => c m + (1 / ((N : ℝ) + 1)) * ∑ j ∈ Finset.range (n - m), c (m + 1 + j) * (1 / ((N : ℝ) + 1)) ^ j)
        Filter.atTop (nhds (c m)) := by
      have h1N : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hcont : Continuous (fun z : ℝ => c m + z * ∑ j ∈ Finset.range (n - m), c (m + 1 + j) * z ^ j) := by
        fun_prop
      have hcomp := (hcont.tendsto 0).comp h1N
      simpa [Function.comp_def] using hcomp
    have hzero : Filter.Tendsto (fun N : ℕ => c m + (1 / ((N : ℝ) + 1)) * ∑ j ∈ Finset.range (n - m), c (m + 1 + j) * (1 / ((N : ℝ) + 1)) ^ j)
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr fun N => (hfn (1 / ((N : ℝ) + 1)) (by positivity)).symm
    exact tendsto_nhds_unique htend hzero

theorem sum_cycleNum_slice_eq {p k : ℕ} (hk : k ≤ p) :
    (∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = k), (cycleNumAB 3 1 w : ℝ)) =
      ∑ j ∈ Finset.range k, (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) ∧
    (∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = k), (cycleNumAB 3 1 w : ℝ)) =
      ∑ j ∈ Finset.Icc k p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p) := by
  let S (j : ℕ) : ℝ :=
    ∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = j), (cycleNumAB 3 1 w : ℝ)
  -- Express `cycleNumAB_genfn 3 1 p z` in powers of `z`:
  have hpoly : ∀ z : ℝ,
      (z - 1) * ∑ j ∈ Finset.range (p + 1), S j * z ^ j =
      ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p) * z ^ (j + 1) := by
    intro z
    have hgen := cycleNumAB_genfn 3 1 p z
    norm_num at hgen
    have hlhs : ∑ w : Fin p → Bool, z ^ wordOddCount w * (cycleNumAB 3 1 w : ℝ) =
        ∑ j ∈ Finset.range (p + 1), S j * z ^ j := by
      have hbi : (Finset.univ : Finset (Fin p → Bool)) =
          (Finset.range (p + 1)).biUnion (fun j => (Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = j)) := by
        ext w; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, true_and, true_iff]
        exact ⟨wordOddCount w, Nat.lt_succ_of_le (le_trans (Finset.card_filter_le _ _) (by simp)), rfl⟩
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [S]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]; ring
      · intro j₁ _ j₂ _ hne
        exact Finset.disjoint_left.mpr fun w h1 h2 => hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hrhs : z * ((1 + 3 * z) ^ p - (2 + 2 * z) ^ p) =
        ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p) * z ^ (j + 1) := by
      have h1 : (1 + 3 * z) ^ p = ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j * z ^ j := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_pow]; ring
      have h2 : (2 + 2 * z) ^ p = ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * (2 : ℝ) ^ p * z ^ j := by
        rw [show (2 + 2 * z : ℝ) = 2 * (z + 1) by ring, mul_pow, add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
      rw [h1, h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [← hlhs, ← hrhs]
    linarith only [hgen]
  -- Extract coefficients `c m = 0` for `m ≤ p + 1`!
  let c (m : ℕ) : ℝ :=
    (if m = 0 then 0 else S (m - 1)) - (if m ≤ p then S m else 0) -
    (if m = 0 then 0 else (Nat.choose p (m - 1) : ℝ) * ((3 : ℝ) ^ (m - 1) - (2 : ℝ) ^ p))
  have hc_eval : ∀ z : ℝ, ∑ m ∈ Finset.range (p + 2), c m * z ^ m = 0 := by
    intro z
    have h1 : ∑ m ∈ Finset.range (p + 2), (if m = 0 then (0 : ℝ) else S (m - 1)) * z ^ m =
        z * ∑ j ∈ Finset.range (p + 1), S j * z ^ j := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    have h2 : ∑ m ∈ Finset.range (p + 2), (if m ≤ p then S m else (0 : ℝ)) * z ^ m =
        ∑ j ∈ Finset.range (p + 1), S j * z ^ j := by
      rw [Finset.sum_range_succ]
      have hnot : ¬ (p + 1 ≤ p) := by omega
      simp only [hnot, ↓reduceIte, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => by
        have hle : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [hle, ↓reduceIte]
    have h3 : ∑ m ∈ Finset.range (p + 2),
          (if m = 0 then (0 : ℝ) else (Nat.choose p (m - 1) : ℝ) * ((3 : ℝ) ^ (m - 1) - (2 : ℝ) ^ p)) * z ^ m =
        ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p) * z ^ (j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have hsum : ∑ m ∈ Finset.range (p + 2), c m * z ^ m =
        (∑ m ∈ Finset.range (p + 2), (if m = 0 then (0 : ℝ) else S (m - 1)) * z ^ m) -
        (∑ m ∈ Finset.range (p + 2), (if m ≤ p then S m else (0 : ℝ)) * z ^ m) -
        (∑ m ∈ Finset.range (p + 2), (if m = 0 then (0 : ℝ) else (Nat.choose p (m - 1) : ℝ) * ((3 : ℝ) ^ (m - 1) - (2 : ℝ) ^ p)) * z ^ m) := by
      simp_rw [c, sub_mul, Finset.sum_sub_distrib]
    rw [hsum, h1, h2, h3]
    have hpz := hpoly z
    linarith only [hpz]
  have hc0 := poly_coeffs_eq_zero_of_eval_zero hc_eval
  have hS0 : S 0 = 0 := by
    have h0 := hc0 0 (by omega)
    dsimp only [c] at h0; simp only [↓reduceIte, Nat.zero_le] at h0; linarith only [h0]
  have hS_rec : ∀ j : ℕ, j < p → S (j + 1) = S j + (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) := by
    intro j hj
    have hj1 := hc0 (j + 1) (by omega)
    dsimp only [c] at hj1
    have hle : j + 1 ≤ p := hj
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hle] at hj1
    linarith only [hj1]
  have hformA : S k = ∑ j ∈ Finset.range k, (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) := by
    induction k with
    | zero => simpa using hS0
    | succ k ih =>
      rw [hS_rec k (by omega), ih (by omega), Finset.sum_range_succ]
  -- Complementary duality from `∑_{j=0}^p C(p, j) (2^p - 3^j) = 4^p - 4^p = 0`:
  have htot0 : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) = 0 := by
    have h1 : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * (2 : ℝ) ^ p = (4 : ℝ) ^ p := by
      rw [← Finset.sum_mul]
      have h2p : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) = (2 : ℝ) ^ p := by
        have := add_pow (1 : ℝ) 1 p; norm_num at this; exact this.symm
      rw [h2p, ← mul_pow]; norm_num
    have h2 : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j = (4 : ℝ) ^ p := by
      have := add_pow (3 : ℝ) 1 p
      have hrew : (3 + 1 : ℝ) ^ p = (4 : ℝ) ^ p := by norm_num
      rw [hrew] at this; rw [this]
      refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]; rw [h1, h2, sub_self]
  have hsplit : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) =
      (∑ j ∈ Finset.range k, (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j)) +
      ∑ j ∈ Finset.Icc k p, (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) := by
    have hu : Finset.range (p + 1) = Finset.range k ∪ Finset.Icc k p := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hu, Finset.sum_union]
    exact Finset.disjoint_left.mpr fun j h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
  have hformB : S k = ∑ j ∈ Finset.Icc k p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p) := by
    rw [hsplit] at htot0
    have hneg : ∑ j ∈ Finset.Icc k p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p) =
        -(∑ j ∈ Finset.Icc k p, (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hformA, hneg]; linarith only [htot0]
  exact ⟨hformA, hformB⟩

/-! ### Part 4B: Complete 6-Regime Asymptotic Phase Diagram of `𝔼_{o(w)=k}[x(w)]` (`[CC4]`) -/

/-- Exact slice mean `𝔼_{o(w)=k}[x(w)] = (∑_{o(w)=k} C(w)) / (C(p, k) * (2^p - 3^k))` of rational
periodic points of length `p` and odd count `k`. -/
noncomputable def periodicPointSliceMean (p k : ℕ) : ℝ :=
  (∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = k), (cycleNumAB 3 1 w : ℝ)) /
    ((Nat.choose p k : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ k))

private theorem choose_sub_ratio_prod {p k t : ℕ} (hk : k ≤ p) (ht : t ≤ k) :
    (Nat.choose p (k - t) : ℝ) / (Nat.choose p k : ℝ) =
      ∏ m ∈ Finset.range t, ((k - m : ℕ) : ℝ) / ((p - k + m + 1 : ℕ) : ℝ) := by
  induction t with
  | zero =>
    have hpos : (Nat.choose p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    simp [div_self hpos]
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep := Nat.choose_succ_right_eq p (k - (t + 1))
    have h1 : k - (t + 1) + 1 = k - t := by omega
    have h2 : p - (k - (t + 1)) = p - k + t + 1 := by omega
    rw [h1, h2] at hstep
    have hR : (Nat.choose p (k - t) : ℝ) * ((k - t : ℕ) : ℝ) =
        (Nat.choose p (k - (t + 1)) : ℝ) * ((p - k + t + 1 : ℕ) : ℝ) := by exact_mod_cast hstep
    have hpos1 : (Nat.choose p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have hpos2 : ((p - k + t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos1, hpos2]
    linarith only [hR]

private theorem choose_add_ratio_prod {p k t : ℕ} (hkt : k + t ≤ p) :
    (Nat.choose p (k + t) : ℝ) / (Nat.choose p k : ℝ) =
      ∏ m ∈ Finset.range t, ((p - k - m : ℕ) : ℝ) / ((k + m + 1 : ℕ) : ℝ) := by
  induction t with
  | zero =>
    have hpos : (Nat.choose p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    simp [div_self hpos]
  | succ t ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep := Nat.choose_succ_right_eq p (k + t)
    have hR : (Nat.choose p (k + (t + 1)) : ℝ) * ((k + t + 1 : ℕ) : ℝ) =
        (Nat.choose p (k + t) : ℝ) * ((p - k - t : ℕ) : ℝ) := by
      have h1 : k + t + 1 = k + (t + 1) := by omega
      have h2 : p - (k + t) = p - k - t := by omega
      rw [h1, h2] at hstep; exact_mod_cast hstep
    have hpos1 : (Nat.choose p k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hpos2 : ((k + t + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hpos1, hpos2]
    linarith only [hR]

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hx ih =>
    simp_rw [Finset.sum_cons]
    exact (h x (Finset.mem_cons_self x t)).add (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private theorem tendsto_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∏ i ∈ s, f i n) Filter.atTop (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hx ih =>
    simp_rw [Finset.prod_cons]
    exact (h x (Finset.mem_cons_self x t)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t hx ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hx_le : f x ≤ g x := hfg x (Finset.mem_cons_self x t)
    have ht_le : ∏ i ∈ t, f i ≤ ∏ i ∈ t, g i :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
    have ht_nn : 0 ≤ ∏ i ∈ t, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hgx_nn : 0 ≤ g x := le_trans (hf x (Finset.mem_cons_self x t)) hx_le
    exact mul_le_mul hx_le ht_le ht_nn hgx_nn

private theorem tendsto_mul_nat_atTop (c : ℕ) (hc : 1 ≤ c) :
    Filter.Tendsto (fun m : ℕ => c * m) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun m => by show m ≤ c * m; nlinarith) Filter.tendsto_id

private theorem tendsto_one_div_sqrt_nat :
    Filter.Tendsto (fun m : ℕ => (1 : ℝ) / Real.sqrt (m : ℝ)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨⌈(1 / ε) ^ 2⌉₊ + 1, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt : (1 / ε) ^ 2 < (m : ℝ) := by
    have ha := Nat.le_ceil ((1 / ε) ^ 2)
    have hb : ((⌈(1 / ε) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    push_cast at hb; linarith only [ha, hb]
  have hsq_gt : 1 / ε < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ε)]
    exact Real.sqrt_lt_sqrt (by positivity) hm_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity), div_lt_iff₀ (Real.sqrt_pos.mpr hm_pos)]
  have := (div_lt_iff₀ hε).mp hsq_gt; linarith

private theorem three_pow_div_two_pow_tendsto_zero {α : ℝ} (hα : α < Real.log 2 / Real.log 3)
    {k : ℕ → ℕ} (hk : Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun p : ℕ => (3 : ℝ) ^ k p / (2 : ℝ) ^ p) Filter.atTop (nhds 0) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hgap : α * Real.log 3 < Real.log 2 := (lt_div_iff₀ hl3).mp hα
  set δ : ℝ := (Real.log 2 - α * Real.log 3) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hgap]
  have hev : ∀ᶠ p : ℕ in Filter.atTop, (k p : ℝ) / (p : ℝ) * Real.log 3 - Real.log 2 ≤ -δ := by
    have h1 := (hk.mul_const (Real.log 3)).sub_const (Real.log 2)
    have hlt : α * Real.log 3 - Real.log 2 < -δ := by dsimp only [δ]; linarith only [hgap]
    exact (h1.eventually (gt_mem_nhds hlt)).mono fun p hp => hp.le
  refine squeeze_zero' (Filter.Eventually.of_forall fun p => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-δ)).le (Real.exp_lt_one_iff.mpr (by linarith)))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with p hp h1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr h1
  have hlog_eq : Real.log ((3 : ℝ) ^ k p / (2 : ℝ) ^ p) = (p : ℝ) * ((k p : ℝ) / (p : ℝ) * Real.log 3 - Real.log 2) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    field_simp [hp_pos.ne']
  have hlog_le : Real.log ((3 : ℝ) ^ k p / (2 : ℝ) ^ p) ≤ (p : ℝ) * (-δ) := by
    rw [hlog_eq]; exact mul_le_mul_of_nonneg_left hp hp_pos.le
  calc (3 : ℝ) ^ k p / (2 : ℝ) ^ p = Real.exp (Real.log ((3 : ℝ) ^ k p / (2 : ℝ) ^ p)) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp ((p : ℝ) * (-δ)) := Real.exp_le_exp.mpr hlog_le
    _ = Real.exp (-δ) ^ p := by rw [Real.exp_nat_mul]

private theorem two_pow_div_three_pow_tendsto_zero {α : ℝ} (hα : Real.log 2 / Real.log 3 < α)
    {k : ℕ → ℕ} (hk : Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun p : ℕ => (2 : ℝ) ^ p / (3 : ℝ) ^ k p) Filter.atTop (nhds 0) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hgap : Real.log 2 < α * Real.log 3 := (div_lt_iff₀ hl3).mp hα
  set δ : ℝ := (α * Real.log 3 - Real.log 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [hgap]
  have hev : ∀ᶠ p : ℕ in Filter.atTop, Real.log 2 - (k p : ℝ) / (p : ℝ) * Real.log 3 ≤ -δ := by
    have h1 := (tendsto_const_nhds (x := Real.log 2)).sub (hk.mul_const (Real.log 3))
    have hlt : Real.log 2 - α * Real.log 3 < -δ := by dsimp only [δ]; linarith only [hgap]
    exact (h1.eventually (gt_mem_nhds hlt)).mono fun p hp => hp.le
  refine squeeze_zero' (Filter.Eventually.of_forall fun p => by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-δ)).le (Real.exp_lt_one_iff.mpr (by linarith)))
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with p hp h1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr h1
  have hlog_eq : Real.log ((2 : ℝ) ^ p / (3 : ℝ) ^ k p) = (p : ℝ) * (Real.log 2 - (k p : ℝ) / (p : ℝ) * Real.log 3) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    field_simp [hp_pos.ne']
  have hlog_le : Real.log ((2 : ℝ) ^ p / (3 : ℝ) ^ k p) ≤ (p : ℝ) * (-δ) := by
    rw [hlog_eq]; exact mul_le_mul_of_nonneg_left hp hp_pos.le
  calc (2 : ℝ) ^ p / (3 : ℝ) ^ k p = Real.exp (Real.log ((2 : ℝ) ^ p / (3 : ℝ) ^ k p)) :=
        (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp ((p : ℝ) * (-δ)) := Real.exp_le_exp.mpr hlog_le
    _ = Real.exp (-δ) ^ p := by rw [Real.exp_nat_mul]

private theorem log_choose_div_p_log2_tendsto {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {k : ℕ → ℕ} (hk_le : ∀ p, k p ≤ p)
    (hk_tend : Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun p : ℕ => Real.log (Nat.choose p (k p) : ℝ) / ((p : ℝ) * Real.log 2))
      Filter.atTop (nhds (binEnt2 α)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousAt binEnt2 α := by
    unfold binEnt2
    exact (hasDerivAt_binEntNat hα0 hα1).continuousAt.div_const (Real.log 2)
  have hent_tend : Filter.Tendsto (fun p : ℕ => binEnt2 ((k p : ℝ) / (p : ℝ))) Filter.atTop (nhds (binEnt2 α)) :=
    hcont.tendsto.comp hk_tend
  have hlogp_zero : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ) / ((p : ℝ) * Real.log 2)) Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    simp only [pow_one, one_mul, add_zero] at h1
    have h2 := h1.div_const (Real.log 2)
    rw [zero_div] at h2
    exact h2.congr fun p => by simp only [Function.comp_def]; rw [div_div]
  have hconst_zero : ∀ c : ℝ, Filter.Tendsto (fun p : ℕ => c / ((p : ℝ) * Real.log 2)) Filter.atTop (nhds 0) := fun c => by
    have h := (tendsto_const_nhds (x := c / Real.log 2)).mul tendsto_one_div_atTop_nhds_zero_nat
    rw [mul_zero] at h
    exact h.congr fun p => by ring
  have hlo_tend : Filter.Tendsto
      (fun p : ℕ => Real.log (2 * Real.sqrt Real.pi / Real.exp 2) / ((p : ℝ) * Real.log 2) -
        (1 / 2 : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log 2)) + binEnt2 ((k p : ℝ) / (p : ℝ)))
      Filter.atTop (nhds (binEnt2 α)) := by
    have h := ((hconst_zero (Real.log (2 * Real.sqrt Real.pi / Real.exp 2))).sub
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlogp_zero)).add hent_tend
    simpa only [mul_zero, sub_zero, zero_add] using h
  have hev_in : ∀ᶠ p : ℕ in Filter.atTop, 1 ≤ k p ∧ k p < p := by
    have h1 := hk_tend.eventually (Ioo_mem_nhds hα0 hα1)
    filter_upwards [h1, Filter.eventually_ge_atTop 2] with p hp hbig
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : 0 < (k p : ℝ) := (div_pos_iff_of_pos_right hp_pos).mp hp.1
    have hk_lt : (k p : ℝ) < (p : ℝ) := (div_lt_one hp_pos).mp hp.2
    exact ⟨Nat.pos_of_ne_zero (fun h0 => by rw [h0, Nat.cast_zero] at hk_pos; exact lt_irrefl _ hk_pos),
      by exact_mod_cast hk_lt⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hent_tend ?_ ?_
  · filter_upwards [hev_in] with p ⟨hk1, hkp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have hst := (choose_stirling_bounds hk1 hkp).1
    have hrad_le : 2 * (k p : ℝ) * ((p - k p : ℕ) : ℝ) / (p : ℝ) ≤ (p : ℝ) := by
      rw [Nat.cast_sub hkp.le, div_le_iff₀ hp_pos]
      have hsq : 0 ≤ ((p : ℝ) - 2 * (k p : ℝ)) ^ 2 := sq_nonneg _
      nlinarith only [hsq, hp_pos]
    have hrad_pos : 0 < 2 * (k p : ℝ) * ((p - k p : ℕ) : ℝ) / (p : ℝ) := by
      have : (0 : ℝ) < (k p : ℝ) := Nat.cast_pos.mpr hk1
      have : (0 : ℝ) < ((p - k p : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hsqrt_ge : 1 / Real.sqrt (p : ℝ) ≤ 1 / Real.sqrt (2 * (k p : ℝ) * ((p - k p : ℕ) : ℝ) / (p : ℝ)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr hrad_pos) (Real.sqrt_le_sqrt hrad_le)
    have hcho_ge : (2 * Real.sqrt Real.pi / Real.exp 2) * (1 / Real.sqrt (p : ℝ)) *
        (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k p : ℝ) / (p : ℝ))) ≤ (Nat.choose p (k p) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)) (by positivity)) hst
    have hlog := Real.log_le_log (by positivity) hcho_ge
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div one_ne_zero (Real.sqrt_pos.mpr hp_pos).ne', Real.log_one, zero_sub,
      Real.log_sqrt hp_pos.le, Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (show 0 ≤ (p : ℝ) * Real.log 2 by positivity)
    have hrew : (Real.log (2 * Real.sqrt Real.pi / Real.exp 2) + -(Real.log (p : ℝ) / 2) +
        (p : ℝ) * binEnt2 ((k p : ℝ) / (p : ℝ)) * Real.log 2) / ((p : ℝ) * Real.log 2) =
        Real.log (2 * Real.sqrt Real.pi / Real.exp 2) / ((p : ℝ) * Real.log 2) -
          (1 / 2 : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * Real.log 2)) + binEnt2 ((k p : ℝ) / (p : ℝ)) := by
      field_simp [hp_pos.ne', hl2.ne']; ring
    rwa [hrew] at hdiv
  · filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    have hle := choose_le_two_pow_binEnt2 (hk_le p)
    have hlog := Real.log_le_log hcho_pos hle
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (show 0 ≤ (p : ℝ) * Real.log 2 by positivity)
    have hrew : (p : ℝ) * binEnt2 ((k p : ℝ) / (p : ℝ)) * Real.log 2 / ((p : ℝ) * Real.log 2) =
        binEnt2 ((k p : ℝ) / (p : ℝ)) := by field_simp [hp_pos.ne', hl2.ne']
    rwa [hrew] at hdiv

/-- **Theorem 4.5 (`periodicPointSliceMean_regime1`) — Regime 1 (`0 < α < 1/2`)**:
If `k(p) / p → α ∈ (0, 1/2)`, then `periodicPointSliceMean p (k p) → +α / (1 - 2 α)`! -/
theorem periodicPointSliceMean_regime1 {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2)
    {k : ℕ → ℕ} (hk_le : ∀ p, k p ≤ p)
    (hk_tend : Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun p : ℕ => periodicPointSliceMean p (k p)) Filter.atTop (nhds (α / (1 - 2 * α))) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα_crit : α < Real.log 2 / Real.log 3 := by
    obtain ⟨hl2_lo, _, _, hl3_hi⟩ := log_two_and_three_d11_bounds
    have hhalf_lt : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 := by rw [lt_div_iff₀ hl3]; linarith only [hl2_lo, hl3_hi]
    linarith only [hαhalf, hhalf_lt]
  have h32_zero := three_pow_div_two_pow_tendsto_zero hα_crit hk_tend
  -- Step 1: Prove `R₁(p) := (∑_{j < k p} C(p, j)) / C(p, k p) → α / (1 - 2 * α)`!
  let R₁ (p : ℕ) : ℝ := (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ)) / (Nat.choose p (k p) : ℝ)
  have hR₁_tend : Filter.Tendsto R₁ Filter.atTop (nhds (α / (1 - 2 * α))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set r : ℝ := α / (1 - α)
    have hr0 : 0 < r := div_pos hα0 (by linarith)
    have hr1 : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hsum_r : ∀ T : ℕ, ∑ t ∈ Finset.Icc 1 T, r ^ t = (α / (1 - 2 * α)) * (1 - r ^ T) := by
      have hr_id : α / (1 - 2 * α) * (1 - r) = r := by
        have h1 : 1 - α ≠ 0 := by linarith
        have h2 : 1 - 2 * α ≠ 0 := by linarith
        have h1mr : 1 - r = (1 - 2 * α) / (1 - α) := by dsimp only [r]; field_simp [h1]; ring
        rw [h1mr]; dsimp only [r]; rw [div_mul_div_comm, mul_comm α, ← div_mul_div_comm, div_self h2, one_mul]
      intro T; induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
        calc (α / (1 - 2 * α)) * (1 - r ^ T) + r ^ T * r
            = (α / (1 - 2 * α)) * (1 - r ^ T) + r ^ T * (α / (1 - 2 * α) * (1 - r)) := by rw [hr_id]
          _ = (α / (1 - 2 * α)) * (1 - r ^ T * r) := by ring
    have hrT_zero := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp ((tendsto_const_nhds (x := α / (1 - 2 * α))).mul hrT_zero |>
      fun h => by rwa [mul_zero] at h)) (ε / 2) (by positivity)
    have hT_bd : (α / (1 - 2 * α)) * r ^ T < ε / 2 := by
      have h := hT T le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have : 0 < α / (1 - 2 * α) := div_pos hα0 (by linarith); positivity)] at h
      exact h
    -- Upper bound: `R₁(p) ≤ (k p : ℝ) / ((p : ℝ) - 2 * (k p : ℝ)) → α / (1 - 2 * α)`:
    have hup_tend : Filter.Tendsto (fun p : ℕ => ((k p : ℝ) / (p : ℝ)) / (1 - 2 * ((k p : ℝ) / (p : ℝ))))
        Filter.atTop (nhds (α / (1 - 2 * α))) :=
      hk_tend.div ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hk_tend)) (by linarith)
    -- Lower bound: for fixed `T`, `∑_{t=1}^T C(p, k p - t) / C(p, k p) → ∑_{t=1}^T r^t`:
    have hterm_tend : ∀ t : ℕ, Filter.Tendsto (fun p : ℕ => (Nat.choose p (k p - t) : ℝ) / (Nat.choose p (k p) : ℝ))
        Filter.atTop (nhds (r ^ t)) := by
      intro t
      have hfac_tend : ∀ m : ℕ,
          Filter.Tendsto (fun p : ℕ => ((k p : ℝ) / (p : ℝ) - (m : ℝ) / (p : ℝ)) /
            (1 - (k p : ℝ) / (p : ℝ) + ((m + 1 : ℕ) : ℝ) / (p : ℝ))) Filter.atTop (nhds r) := by
        intro m
        have hm0 : Filter.Tendsto (fun p : ℕ => (m : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) := by
          have h := (tendsto_const_nhds (x := (m : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
          rw [mul_zero] at h; exact h.congr fun p => by ring
        have hm1 : Filter.Tendsto (fun p : ℕ => ((m + 1 : ℕ) : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) := by
          have h := (tendsto_const_nhds (x := ((m + 1 : ℕ) : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
          rw [mul_zero] at h; exact h.congr fun p => by ring
        have h := (hk_tend.sub hm0).div (((tendsto_const_nhds (x := (1 : ℝ))).sub hk_tend).add hm1) (by linarith)
        rw [sub_zero, add_zero] at h
        exact h.congr fun _ => Pi.div_apply _ _ _
      have hprod_tend : Filter.Tendsto
          (fun p : ℕ => ∏ m ∈ Finset.range t, ((k p : ℝ) / (p : ℝ) - (m : ℝ) / (p : ℝ)) /
            (1 - (k p : ℝ) / (p : ℝ) + ((m + 1 : ℕ) : ℝ) / (p : ℝ)))
          Filter.atTop (nhds (∏ _m ∈ Finset.range t, r)) :=
        tendsto_finset_prod_real (Finset.range t) fun m _ => hfac_tend m
      rw [Finset.prod_const, Finset.card_range] at hprod_tend
      refine hprod_tend.congr' ?_
      have hk_atTop : ∀ᶠ p : ℕ in Filter.atTop, t ≤ k p ∧ 1 ≤ p := by
        have h1 := hk_tend.eventually (Ioi_mem_nhds (show α / 2 < α by linarith))
        filter_upwards [h1, Filter.eventually_ge_atTop (⌈(t : ℝ) / (α / 2)⌉₊ + 2)] with p hp hbig
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkp_gt : (p : ℝ) * (α / 2) < (k p : ℝ) := by have := (lt_div_iff₀ hp_pos).mp hp; linarith
        have ht_le : (t : ℝ) ≤ (k p : ℝ) := by
          have ha := Nat.le_ceil ((t : ℝ) / (α / 2))
          have hb : ((⌈(t : ℝ) / (α / 2)⌉₊ + 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hbig
          push_cast at hb
          have hdiv := (div_le_iff₀ (show 0 < α / 2 by positivity)).mp (le_trans ha (show (⌈(t : ℝ) / (α / 2)⌉₊ : ℝ) ≤ (p : ℝ) by linarith only [hb]))
          linarith only [hdiv, hkp_gt]
        exact ⟨by exact_mod_cast ht_le, by omega⟩
      filter_upwards [hk_atTop] with p ⟨htk, hp1⟩
      rw [choose_sub_ratio_prod (hk_le p) htk]
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm_lt : m < t := Finset.mem_range.mp hm
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
      rw [Nat.cast_sub (by omega), Nat.cast_add (p - k p + m) 1, Nat.cast_add (p - k p) m,
        Nat.cast_sub (hk_le p), Nat.cast_add m 1]
      field_simp [hp_pos.ne']; ring
    have hlo_tend : Filter.Tendsto (fun p : ℕ => ∑ t ∈ Finset.Icc 1 T, (Nat.choose p (k p - t) : ℝ) / (Nat.choose p (k p) : ℝ))
        Filter.atTop (nhds ((α / (1 - 2 * α)) * (1 - r ^ T))) := by
      rw [← hsum_r T]; exact tendsto_finset_sum_real _ fun t _ => hterm_tend t
    have hev_up := hup_tend.eventually (Metric.ball_mem_nhds _ hε)
    have hev_lo := hlo_tend.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 2 by positivity))
    have hev_k := hk_tend.eventually (Ioo_mem_nhds (show α / 2 < α by linarith) (show α < (α + 1 / 2) / 2 by linarith))
    have hev_all : ∀ᶠ p : ℕ in Filter.atTop, dist (R₁ p) (α / (1 - 2 * α)) < ε := by
      filter_upwards [hev_up, hev_lo, hev_k, Filter.eventually_ge_atTop (⌈(T : ℝ) / (α / 2)⌉₊ + 2)] with p hup hlo hkIoo hbig
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkp_pos : (p : ℝ) * (α / 2) < (k p : ℝ) := by have := (lt_div_iff₀ hp_pos).mp hkIoo.1; linarith
      have hT_le : T ≤ k p := by
        have ha := Nat.le_ceil ((T : ℝ) / (α / 2))
        have hb : ((⌈(T : ℝ) / (α / 2)⌉₊ + 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hbig
        push_cast at hb
        have hdiv := (div_le_iff₀ (show 0 < α / 2 by positivity)).mp (le_trans ha (show (⌈(T : ℝ) / (α / 2)⌉₊ : ℝ) ≤ (p : ℝ) by linarith only [hb]))
        exact_mod_cast (show (T : ℝ) ≤ (k p : ℝ) by linarith only [hdiv, hkp_pos])
      have h2k_lt : 2 * (k p : ℝ) < (p : ℝ) := by have := (div_lt_iff₀ hp_pos).mp hkIoo.2; nlinarith
      -- Rewrite `R₁ p = ∑_{t=1}^{k p} C(p, k p - t) / C(p, k p)`:
      have hR₁_rew : R₁ p = ∑ t ∈ Finset.Icc 1 (k p), (Nat.choose p (k p - t) : ℝ) / (Nat.choose p (k p) : ℝ) := by
        dsimp only [R₁]; rw [Finset.sum_div]
        refine Finset.sum_bij (fun j _ => k p - j)
          (fun j hj => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, Nat.sub_le _ _⟩)
          (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
          (fun t ht => ⟨k p - t, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega), by have := Finset.mem_Icc.mp ht; omega⟩)
          (fun j hj => by rw [Nat.sub_sub_self (Finset.mem_range.mp hj).le])
      have hR₁_ge : ∑ t ∈ Finset.Icc 1 T, (Nat.choose p (k p - t) : ℝ) / (Nat.choose p (k p) : ℝ) ≤ R₁ p := by
        rw [hR₁_rew]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hT_le) (fun _ _ _ => by positivity)
      have hR₁_le : R₁ p ≤ ((k p : ℝ) / (p : ℝ)) / (1 - 2 * ((k p : ℝ) / (p : ℝ))) := by
        rw [hR₁_rew]
        set rp : ℝ := (k p : ℝ) / ((p : ℝ) - (k p : ℝ))
        have hrp0 : 0 ≤ rp := div_nonneg (Nat.cast_nonneg _) (by linarith)
        have hrp1 : rp < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have hterm_le : ∀ t ∈ Finset.Icc 1 (k p), (Nat.choose p (k p - t) : ℝ) / (Nat.choose p (k p) : ℝ) ≤ rp ^ t := by
          intro t ht
          rw [choose_sub_ratio_prod (hk_le p) (Finset.mem_Icc.mp ht).2]
          calc ∏ m ∈ Finset.range t, ((k p - m : ℕ) : ℝ) / ((p - k p + m + 1 : ℕ) : ℝ)
              ≤ ∏ _m ∈ Finset.range t, rp := by
                refine finset_prod_le_prod_real _ (fun _ _ => by positivity) fun m hm => ?_
                have hmk : m ≤ k p := le_trans (Finset.mem_range.mp hm).le (Finset.mem_Icc.mp ht).2
                rw [Nat.cast_sub hmk, Nat.cast_add (p - k p + m) 1, Nat.cast_add (p - k p) m,
                  Nat.cast_sub (hk_le p), Nat.cast_one]
                dsimp only [rp]
                exact div_le_div₀ (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) m])
                  (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) m])
            _ = rp ^ t := by rw [Finset.prod_const, Finset.card_range]
        calc ∑ t ∈ Finset.Icc 1 (k p), (Nat.choose p (k p - t) : ℝ) / (Nat.choose p (k p) : ℝ)
            ≤ ∑ t ∈ Finset.Icc 1 (k p), rp ^ t := Finset.sum_le_sum hterm_le
          _ = rp * ∑ j ∈ Finset.range (k p), rp ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_bij (fun t _ => t - 1)
                (fun t ht => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
                (fun t₁ h1 t₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
                (fun j hj => ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
                (fun t ht => by rw [← pow_succ', Nat.sub_add_cancel (Finset.mem_Icc.mp ht).1])
          _ ≤ rp / (1 - rp) := by
              have hg := geom_sum_mul rp (k p)
              have hsum_le : ∑ j ∈ Finset.range (k p), rp ^ j ≤ 1 / (1 - rp) := by
                rw [le_div_iff₀ (by linarith)]
                have hnn : 0 ≤ rp ^ k p := by positivity
                linarith only [hg, hnn]
              calc rp * ∑ j ∈ Finset.range (k p), rp ^ j ≤ rp * (1 / (1 - rp)) := mul_le_mul_of_nonneg_left hsum_le hrp0
                _ = rp / (1 - rp) := by ring
          _ = ((k p : ℝ) / (p : ℝ)) / (1 - 2 * ((k p : ℝ) / (p : ℝ))) := by
              dsimp only [rp]
              have h1 : (p : ℝ) - (k p : ℝ) ≠ 0 := by linarith
              have h2 : (p : ℝ) - 2 * (k p : ℝ) ≠ 0 := by linarith
              field_simp [hp_pos.ne', h1, h2]; ring
      rw [Real.dist_eq, abs_lt] at hup hlo ⊢
      constructor
      · linarith only [hR₁_ge, hlo.1, hT_bd]
      · linarith only [hR₁_le, hup.2]
    exact Filter.eventually_atTop.mp hev_all
  -- Step 2: Compare `periodicPointSliceMean p (k p)` with `R₁ p` via Form A!
  have hden_tend : Filter.Tendsto (fun p : ℕ => (1 : ℝ) - (3 : ℝ) ^ k p / (2 : ℝ) ^ p) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h32_zero
  have herr_tend : Filter.Tendsto
      (fun p : ℕ => (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j) /
        ((Nat.choose p (k p) : ℝ) * (2 : ℝ) ^ p)) Filter.atTop (nhds 0) := by
    have hbd_tend : Filter.Tendsto (fun p : ℕ => ((3 : ℝ) ^ k p / (2 : ℝ) ^ p) * R₁ p) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using h32_zero.mul hR₁_tend
    refine squeeze_zero (fun p => by positivity) (fun p => ?_) hbd_tend
    dsimp only [R₁]
    calc (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j) / ((Nat.choose p (k p) : ℝ) * (2 : ℝ) ^ p)
        ≤ (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * (3 : ℝ) ^ k p) / ((Nat.choose p (k p) : ℝ) * (2 : ℝ) ^ p) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le) (Nat.cast_nonneg _)
      _ = ((3 : ℝ) ^ k p / (2 : ℝ) ^ p) * ((∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ)) / (Nat.choose p (k p) : ℝ)) := by
          rw [← Finset.sum_mul]; ring
  have hcomb := (hR₁_tend.sub herr_tend).div hden_tend one_ne_zero
  rw [sub_zero, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [h32_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    Filter.eventually_ge_atTop 1] with p h32 _
  unfold periodicPointSliceMean
  rw [(sum_cycleNum_slice_eq (hk_le p)).1]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hcho_ne : (Nat.choose p (k p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hk_le p)).ne'
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hden_ne : (2 : ℝ) ^ p - (3 : ℝ) ^ k p ≠ 0 := by
    have hlt : (3 : ℝ) ^ k p < (1 / 2 : ℝ) * (2 : ℝ) ^ p := (div_lt_iff₀ h2_pos).mp h32
    linarith only [hlt, h2_pos]
  have h1m_ne : 1 - (3 : ℝ) ^ k p / (2 : ℝ) ^ p ≠ 0 := by linarith
  dsimp only [Pi.div_apply, R₁]; field_simp [hcho_ne, h2_pos.ne', hden_ne, h1m_ne]

/-- **Theorem 4.6 (`periodicPointSliceMean_regime2`) — Regime 2 (`α = 1/2`, `p = 2m, k = m`)**:
`periodicPointSliceMean (2 * m) m / √(π * (2 * m) / 8) → 1`! -/
theorem periodicPointSliceMean_regime2 :
    Filter.Tendsto (fun m : ℕ => periodicPointSliceMean (2 * m) m / Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8))
      Filter.atTop (nhds 1) := by
  -- 1. Exact symmetry `∑_{j < m} C(2m, j) = (2^(2m) - C(2m, m)) / 2`:
  have hsym : ∀ m : ℕ, ∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ) =
      ((2 : ℝ) ^ (2 * m) - (Nat.choose (2 * m) m : ℝ)) / 2 := by
    intro m
    have htot : ∑ j ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) j : ℝ) = (2 : ℝ) ^ (2 * m) := by
      have := add_pow (1 : ℝ) 1 (2 * m); norm_num at this; exact this.symm
    have htop : ∑ j ∈ Finset.Icc (m + 1) (2 * m), (Nat.choose (2 * m) j : ℝ) =
        ∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ) := by
      refine Finset.sum_bij (fun j _ => 2 * m - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
        (fun j hj => ⟨2 * m - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, Nat.sub_le _ _⟩,
          by have := Finset.mem_range.mp hj; omega⟩)
        (fun j hj => by exact_mod_cast (Nat.choose_symm (Finset.mem_Icc.mp hj).2).symm)
    have hsplit : Finset.range (2 * m + 1) = Finset.range m ∪ ({m} ∪ Finset.Icc (m + 1) (2 * m)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton, htop] at htot
    · linarith only [htot]
    · exact Finset.disjoint_singleton_left.mpr (by simp)
    · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_right.mpr (by simp),
        Finset.disjoint_left.mpr fun j h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega⟩
  -- 2. Exact Stirling formula at `p = 2m, k = m`:
  have hcentral : ∀ m : ℕ, 1 ≤ m →
      (2 : ℝ) ^ (2 * m) / ((Nat.choose (2 * m) m : ℝ) * (2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8))) =
      Stirling.stirlingSeq m ^ 2 / (Real.sqrt Real.pi * Stirling.stirlingSeq (2 * m)) := by
    intro m hm
    have hst := choose_eq_stirling_ratio (p := 2 * m) (k := m) hm (by omega)
    have h2m_sub : 2 * m - m = m := by omega
    have hhalf : (m : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      push_cast; field_simp [hm_pos.ne']
    have hent_half : binEnt2 (1 / 2 : ℝ) = 1 := by
      unfold binEnt2 binEntNat
      have hnot : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 2 : ℝ)) := by norm_num
      simp only [hnot, ↓reduceIte]
      have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]; field_simp [hl2]; ring
    have hrad : 2 * (m : ℝ) * ((m : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      push_cast; field_simp [hm_pos.ne']
    rw [h2m_sub, hhalf, hent_half, mul_one, hrad, Real.rpow_natCast] at hst
    have hsq_eq : 2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8) = Real.sqrt Real.pi * Real.sqrt (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      rw [← Real.sqrt_mul Real.pi_pos.le, show Real.pi * ((2 * m : ℕ) : ℝ) / 8 = (1 / 4 : ℝ) * (Real.pi * (m : ℝ)) by push_cast; ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
      ring
    rw [hst, hsq_eq]
    have hs1 : Stirling.stirlingSeq m ≠ 0 :=
      (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
    have hs2 : Stirling.stirlingSeq (2 * m) ≠ 0 :=
      (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
    have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hsqm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
    have h2pow : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
    field_simp [hs1, hs2, hsqpi, hsqm, h2pow]
  have hmain_tend : Filter.Tendsto
      (fun m : ℕ => (2 : ℝ) ^ (2 * m) / ((Nat.choose (2 * m) m : ℝ) * (2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8))))
      Filter.atTop (nhds 1) := by
    have hst1 := Stirling.tendsto_stirlingSeq_sqrt_pi
    have hst2 : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * m)) Filter.atTop (nhds (Real.sqrt Real.pi)) :=
      hst1.comp (tendsto_mul_nat_atTop 2 (by norm_num))
    have hrat := (hst1.pow 2).div ((tendsto_const_nhds (x := Real.sqrt Real.pi)).mul hst2)
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos)).ne'
    have hval : Real.sqrt Real.pi ^ 2 / (Real.sqrt Real.pi * Real.sqrt Real.pi) = 1 := by
      rw [sq, div_self (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos)).ne']
    rw [hval] at hrat
    refine hrat.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (hcentral m hm).symm
  have h34_zero : Filter.Tendsto (fun m : ℕ => (3 / 4 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hden_tend : Filter.Tendsto (fun m : ℕ => (1 : ℝ) - (3 / 4 : ℝ) ^ m) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h34_zero
  have hsub_zero : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8)))
      Filter.atTop (nhds 0) := by
    have h2 := (tendsto_const_nhds (x := (1 : ℝ) / Real.sqrt Real.pi)).mul tendsto_one_div_sqrt_nat
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hsq_eq : 2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8) = Real.sqrt Real.pi * Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_mul Real.pi_pos.le, show Real.pi * ((2 * m : ℕ) : ℝ) / 8 = (1 / 4 : ℝ) * (Real.pi * (m : ℝ)) by push_cast; ring,
        Real.sqrt_mul (by norm_num), show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
      ring
    rw [hsq_eq]; ring
  have herr_zero : Filter.Tendsto
      (fun m : ℕ => (∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ) * (3 : ℝ) ^ j) /
        ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (2 * m) * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8)))
      Filter.atTop (nhds 0) := by
    have hbd_tend : Filter.Tendsto (fun m : ℕ => (3 / 4 : ℝ) ^ m *
        ((2 : ℝ) ^ (2 * m) / ((Nat.choose (2 * m) m : ℝ) * (2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8)))))
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using h34_zero.mul hmain_tend
    refine squeeze_zero (fun m => by positivity) (fun m => ?_) hbd_tend
    have hsum_le : ∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ) * (3 : ℝ) ^ j ≤
        (3 : ℝ) ^ m * ((2 : ℝ) ^ (2 * m) / 2) := by
      calc ∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ) * (3 : ℝ) ^ j
          ≤ ∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ) * (3 : ℝ) ^ m :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le) (Nat.cast_nonneg _)
        _ = (3 : ℝ) ^ m * ∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ) := by rw [← Finset.sum_mul, mul_comm]
        _ ≤ (3 : ℝ) ^ m * ((2 : ℝ) ^ (2 * m) / 2) := by
            rw [hsym m]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hnn : (0 : ℝ) ≤ (Nat.choose (2 * m) m : ℝ) := Nat.cast_nonneg _
            linarith only [hnn]
    have h34_eq : (3 / 4 : ℝ) ^ m = (3 : ℝ) ^ m / (2 : ℝ) ^ (2 * m) := by
      rw [div_pow, show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [pow_mul]; norm_num]
    calc (∑ j ∈ Finset.range m, (Nat.choose (2 * m) j : ℝ) * (3 : ℝ) ^ j) /
            ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (2 * m) * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8))
        ≤ ((3 : ℝ) ^ m * ((2 : ℝ) ^ (2 * m) / 2)) /
            ((Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (2 * m) * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8)) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (3 / 4 : ℝ) ^ m * ((2 : ℝ) ^ (2 * m) / ((Nat.choose (2 * m) m : ℝ) * (2 * Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8)))) := by
          rw [h34_eq]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m)).ne']
  have hcomb := ((hmain_tend.sub hsub_zero).sub herr_zero).div hden_tend one_ne_zero
  simp only [sub_zero, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  dsimp only [Pi.div_apply, Pi.sub_apply]
  unfold periodicPointSliceMean
  rw [(sum_cycleNum_slice_eq (show m ≤ 2 * m by omega)).1]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsym m]
  have h34_eq : (3 / 4 : ℝ) ^ m = (3 : ℝ) ^ m / (2 : ℝ) ^ (2 * m) := by
    rw [div_pow, show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [pow_mul]; norm_num]
  have hcho_ne : (Nat.choose (2 * m) m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h2_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hsq_ne : Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8) ≠ 0 := by
    have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have h34_lt1 : (3 / 4 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h1m_ne : 1 - (3 / 4 : ℝ) ^ m ≠ 0 := by linarith
  have hden_ne : (2 : ℝ) ^ (2 * m) - (3 : ℝ) ^ m ≠ 0 := by
    have : (3 : ℝ) ^ m < (2 : ℝ) ^ (2 * m) := by
      have := (div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m))).mp (by rwa [← h34_eq])
      exact this
    linarith
  rw [h34_eq]; field_simp [hcho_ne, h2_ne, hsq_ne, h1m_ne, hden_ne]

/-- **Theorem 4.7 (`periodicPointSliceMean_regime3` & `periodicPointSliceMean_critical_hausdorff_bridge`) —
Regime 3 (`1/2 < α < log 2 / log 3`) & Explicit Bridge to Part 1's `2`-Adic Hausdorff Codimension**:
1. If `k(p) / p → α ∈ (1/2, log 2 / log 3)`, then
   `(1 / p) * log_2(periodicPointSliceMean p (k p)) → 1 - binEnt2 α > 0`;
2. At the critical zero-drift boundary `α = log 2 / log 3`,
   `1 - binEnt2 (log 2 / log 3) = 1 - hausdorffDim (collatzExceptionalSet (log 2 / log 3)) > 0`! -/
theorem periodicPointSliceMean_regime3 {α : ℝ} (hαhalf : 1 / 2 < α) (hαcrit : α < Real.log 2 / Real.log 3)
    {k : ℕ → ℕ} (hk_le : ∀ p, k p ≤ p)
    (hk_tend : Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun p : ℕ => Real.log (periodicPointSliceMean p (k p)) / ((p : ℝ) * Real.log 2))
      Filter.atTop (nhds (1 - binEnt2 α)) ∧
    0 < 1 - binEnt2 α := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα0 : 0 < α := by linarith
  have hα1 : α < 1 := lt_trans hαcrit ((div_lt_one hl3).mpr (Real.log_lt_log (by norm_num) (by norm_num)))
  have hH_lt1 : binEnt2 α < 1 := by
    have hhalf1 : binEnt2 (1 / 2 : ℝ) = 1 := by
      unfold binEnt2 binEntNat
      have hnot : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 2 : ℝ)) := by norm_num
      simp only [hnot, ↓reduceIte]
      have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]; field_simp [hl2.ne']; ring
    rw [← hhalf1]
    exact binEnt2_strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨hαhalf.le, hα1⟩ hαhalf
  refine ⟨?_, by linarith⟩
  have h32_zero := three_pow_div_two_pow_tendsto_zero hαcrit hk_tend
  have hcho_tend := log_choose_div_p_log2_tendsto hα0 hα1 hk_le hk_tend
  -- Eventually `(1/4) * 2^p / C(p, k p) ≤ periodicPointSliceMean p (k p) ≤ 2 * 2^p / C(p, k p)`:
  have hsqueeze : ∀ᶠ p : ℕ in Filter.atTop,
      (1 / 4 : ℝ) * (2 : ℝ) ^ p / (Nat.choose p (k p) : ℝ) ≤ periodicPointSliceMean p (k p) ∧
      periodicPointSliceMean p (k p) ≤ 2 * (2 : ℝ) ^ p / (Nat.choose p (k p) : ℝ) := by
    have hev_k := hk_tend.eventually (Ioi_mem_nhds hαhalf)
    have hev_32 := h32_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
    filter_upwards [hev_k, hev_32, Filter.eventually_ge_atTop 2] with p hkhalf h32 hp2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2k_gt : p < 2 * k p := by
      have h1 : (p : ℝ) < 2 * (k p : ℝ) := by have := (lt_div_iff₀ hp_pos).mp hkhalf; linarith
      exact_mod_cast h1
    -- Since `p < 2 * k p`, `∑_{j < k p} C(p, j) ≥ 2^p / 2` (by symmetry `j ↦ p - j` maps `Icc (k p) p` into `range (k p)`!):
    have hsum_ge_half : (2 : ℝ) ^ p / 2 ≤ ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) := by
      have htot : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) = (2 : ℝ) ^ p := by
        have := add_pow (1 : ℝ) 1 p; norm_num at this; exact this.symm
      have hsplit : Finset.range (p + 1) = Finset.range (k p) ∪ Finset.Icc (k p) p := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; have := hk_le p; omega
      have htop_le : ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) ≤ ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) := by
        have hbij : ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) =
            ∑ j ∈ Finset.range (p + 1 - k p), (Nat.choose p j : ℝ) := by
          refine Finset.sum_bij (fun j _ => p - j)
            (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
            (fun j hj => ⟨p - j, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, Nat.sub_le _ _⟩,
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun j hj => by exact_mod_cast (Nat.choose_symm (Finset.mem_Icc.mp hj).2).symm)
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => Nat.cast_nonneg _)
      rw [hsplit, Finset.sum_union] at htot
      · linarith only [htot, htop_le]
      · exact Finset.disjoint_left.mpr fun j h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
    have hsum_le_2p : ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) ≤ (2 : ℝ) ^ p := by
      have htot : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) = (2 : ℝ) ^ p := by
        have := add_pow (1 : ℝ) 1 p; norm_num at this; exact this.symm
      rw [← htot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by have := hk_le p; omega)) (fun _ _ _ => Nat.cast_nonneg _)
    have h3k_le : (3 : ℝ) ^ k p ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ p := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ p)).mp h32; linarith
    have hden_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ p ≤ (2 : ℝ) ^ p - (3 : ℝ) ^ k p := by linarith
    have hden_hi : (2 : ℝ) ^ p - (3 : ℝ) ^ k p ≤ (2 : ℝ) ^ p := by
      have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ k p := by positivity
      linarith only [h3nn]
    have hnum_lo : (1 / 4 : ℝ) * (2 : ℝ) ^ p * (2 : ℝ) ^ p ≤
        ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) := by
      calc (1 / 4 : ℝ) * (2 : ℝ) ^ p * (2 : ℝ) ^ p
          ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ p * ((2 : ℝ) ^ p / 2) := by
            have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p := by positivity
            linarith only [hnn]
        _ ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ p * ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_ge_half (by positivity)
        _ = ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * ((3 / 4 : ℝ) * (2 : ℝ) ^ p) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            have h3j : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ k p := pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le
            linarith
    have hnum_hi : ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) ≤
        (2 : ℝ) ^ p * (2 : ℝ) ^ p := by
      calc ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j)
          ≤ ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * (2 : ℝ) ^ p :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
              have h3nn : (0 : ℝ) ≤ (3 : ℝ) ^ j := by positivity
              linarith only [h3nn]) (Nat.cast_nonneg _)
        _ = (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ)) * (2 : ℝ) ^ p := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ p := mul_le_mul_of_nonneg_right hsum_le_2p (by positivity)
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ p - (3 : ℝ) ^ k p := by linarith only [hden_lo, h2p_pos]
    unfold periodicPointSliceMean
    rw [(sum_cycleNum_slice_eq (hk_le p)).1]
    constructor
    · calc (1 / 4 : ℝ) * (2 : ℝ) ^ p / (Nat.choose p (k p) : ℝ)
          = ((1 / 4 : ℝ) * (2 : ℝ) ^ p * (2 : ℝ) ^ p) / ((Nat.choose p (k p) : ℝ) * (2 : ℝ) ^ p) := by
            field_simp [hcho_pos.ne', h2p_pos.ne']
        _ ≤ (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j)) /
              ((Nat.choose p (k p) : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ k p)) :=
            div_le_div₀ (le_trans (by positivity) hnum_lo) hnum_lo (mul_pos hcho_pos hden_pos)
              (mul_le_mul_of_nonneg_left hden_hi hcho_pos.le)
    · calc (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j)) /
              ((Nat.choose p (k p) : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ k p))
          ≤ ((2 : ℝ) ^ p * (2 : ℝ) ^ p) / ((Nat.choose p (k p) : ℝ) * ((3 / 4 : ℝ) * (2 : ℝ) ^ p)) :=
            div_le_div₀ (by positivity) hnum_hi (by positivity) (mul_le_mul_of_nonneg_left hden_lo hcho_pos.le)
        _ ≤ 2 * (2 : ℝ) ^ p / (Nat.choose p (k p) : ℝ) := by
            have heq : ((2 : ℝ) ^ p * (2 : ℝ) ^ p) / ((Nat.choose p (k p) : ℝ) * ((3 / 4 : ℝ) * (2 : ℝ) ^ p)) =
                (4 / 3 : ℝ) * ((2 : ℝ) ^ p / (Nat.choose p (k p) : ℝ)) := by
              field_simp [hcho_pos.ne', h2p_pos.ne']
            rw [heq, mul_div_assoc]; nlinarith [show 0 ≤ (2 : ℝ) ^ p / (Nat.choose p (k p) : ℝ) by positivity]
  have hlim_c : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun p : ℕ => Real.log (c * (2 : ℝ) ^ p / (Nat.choose p (k p) : ℝ)) / ((p : ℝ) * Real.log 2))
        Filter.atTop (nhds (1 - binEnt2 α)) := by
    intro c hc
    have hc0 : Filter.Tendsto (fun p : ℕ => Real.log c / ((p : ℝ) * Real.log 2)) Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := Real.log c / Real.log 2)).mul tendsto_one_div_atTop_nhds_zero_nat
      rw [mul_zero] at h; exact h.congr fun p => by ring
    have h1 := (hc0.add (tendsto_const_nhds (x := (1 : ℝ)))).sub hcho_tend
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    rw [Real.log_div (by positivity) hcho_pos.ne', Real.log_mul hc.ne' (by positivity), Real.log_pow]
    field_simp [hp_pos.ne', hl2.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_c (1 / 4) (by norm_num)) (hlim_c 2 (by norm_num)) ?_ ?_
  · filter_upwards [hsqueeze, Filter.eventually_ge_atTop 1] with p ⟨hlo, _⟩ hp
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hlo) (by positivity)
  · filter_upwards [hsqueeze, Filter.eventually_ge_atTop 1] with p ⟨hlo, hhi⟩ hp
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    have hpos : 0 < periodicPointSliceMean p (k p) := lt_of_lt_of_le (by positivity) hlo
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos hhi) (by positivity)

theorem periodicPointSliceMean_critical_hausdorff_bridge :
    1 - binEnt2 (Real.log 2 / Real.log 3) =
      1 - hausdorffDim (collatzExceptionalSet (Real.log 2 / Real.log 3)) ∧
    0 < 1 - binEnt2 (Real.log 2 / Real.log 3) := by
  obtain ⟨h1, _, _, hhi⟩ := hausdorffDim_zero_drift_coincidence
  exact ⟨by rw [h1], by linarith⟩

/-- KL-divergence inequality for `Bin(p, 3/4)`:
`binEnt2 α + α * (log 3 / log 2) ≤ 2` for all `α ∈ (0, 1)`, with equality iff `α = 3 / 4`! -/
private theorem binEnt2_add_mul_log3_le_two {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    binEnt2 α + α * (Real.log 3 / Real.log 2) ≤ 2 ∧
    (α ≠ 3 / 4 → binEnt2 α + α * (Real.log 3 / Real.log 2) < 2) ∧
    binEnt2 (3 / 4 : ℝ) + (3 / 4 : ℝ) * (Real.log 3 / Real.log 2) = 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew : ∀ x : ℝ, 0 < x → x < 1 →
      (binEnt2 x + x * (Real.log 3 / Real.log 2) - 2) * Real.log 2 =
      x * Real.log ((3 / 4 : ℝ) / x) + (1 - x) * Real.log ((1 / 4 : ℝ) / (1 - x)) := by
    intro x hx0 hx1
    unfold binEnt2 binEntNat
    have hnot : ¬ (x ≤ 0 ∨ 1 ≤ x) := by push Not; exact ⟨hx0, hx1⟩
    simp only [hnot, ↓reduceIte]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by norm_num) hx0.ne', Real.log_div (by norm_num) (show 1 - x ≠ 0 by linarith),
      Real.log_div (by norm_num) (by norm_num), Real.log_div one_ne_zero (by norm_num),
      Real.log_one, zero_sub, hlog4]
    field_simp [hl2.ne']; ring
  refine ⟨?_, fun hne => ?_, ?_⟩
  · have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3 / 4) hα0)
    have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 4) (show 0 < 1 - α by linarith))
    have hsum : α * Real.log ((3 / 4 : ℝ) / α) + (1 - α) * Real.log ((1 / 4 : ℝ) / (1 - α)) ≤
        α * ((3 / 4 : ℝ) / α - 1) + (1 - α) * ((1 / 4 : ℝ) / (1 - α) - 1) := by nlinarith only [h1, h2, hα0, hα1]
    have hrhs : α * ((3 / 4 : ℝ) / α - 1) + (1 - α) * ((1 / 4 : ℝ) / (1 - α) - 1) = 0 := by
      field_simp [hα0.ne', (show 1 - α ≠ 0 by linarith)]; ring
    rw [← hrew α hα0 hα1] at hsum
    nlinarith only [hsum, hrhs, hl2]
  · have hu_ne1 : (3 / 4 : ℝ) / α ≠ 1 := fun h => hne ((div_eq_one_iff_eq hα0.ne').mp h).symm
    have h1 := Real.log_lt_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3 / 4) hα0) hu_ne1
    have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 4) (show 0 < 1 - α by linarith))
    have hsum : α * Real.log ((3 / 4 : ℝ) / α) + (1 - α) * Real.log ((1 / 4 : ℝ) / (1 - α)) <
        α * ((3 / 4 : ℝ) / α - 1) + (1 - α) * ((1 / 4 : ℝ) / (1 - α) - 1) := by nlinarith only [h1, h2, hα0, hα1]
    have hrhs : α * ((3 / 4 : ℝ) / α - 1) + (1 - α) * ((1 / 4 : ℝ) / (1 - α) - 1) = 0 := by
      field_simp [hα0.ne', (show 1 - α ≠ 0 by linarith)]; ring
    rw [← hrew α hα0 hα1] at hsum
    nlinarith only [hsum, hrhs, hl2]
  · have h := hrew (3 / 4 : ℝ) (by norm_num) (by norm_num)
    norm_num [Real.log_one] at h
    nlinarith only [h, hl2]

/-- **Theorem 4.8 (`periodicPointSliceMean_regime4`) — Regime 4 (`log 2 / log 3 < α < 3/4`)**:
If `k(p) / p → α ∈ (log 2 / log 3, 3/4)`, then
`(1 / p) * log_2(-periodicPointSliceMean p (k p)) → 2 - binEnt2 α - α * (log 3 / log 2) > 0`! -/
theorem periodicPointSliceMean_regime4 {α : ℝ} (hαcrit : Real.log 2 / Real.log 3 < α) (hα34 : α < 3 / 4)
    {k : ℕ → ℕ} (hk_le : ∀ p, k p ≤ p)
    (hk_tend : Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun p : ℕ => Real.log (-periodicPointSliceMean p (k p)) / ((p : ℝ) * Real.log 2))
      Filter.atTop (nhds (2 - binEnt2 α - α * (Real.log 3 / Real.log 2))) ∧
    0 < 2 - binEnt2 α - α * (Real.log 3 / Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα0 : 0 < α := lt_trans (div_pos hl2 hl3) hαcrit
  have hα1 : α < 1 := by linarith
  have hpos_exp : 0 < 2 - binEnt2 α - α * (Real.log 3 / Real.log 2) := by
    have hlt := (binEnt2_add_mul_log3_le_two hα0 hα1).2.1 hα34.ne
    linarith
  refine ⟨?_, hpos_exp⟩
  have h23_zero := two_pow_div_three_pow_tendsto_zero hαcrit hk_tend
  have hcho_tend := log_choose_div_p_log2_tendsto hα0 hα1 hk_le hk_tend
  -- Show `(∑_{j < k p} C(p, j) 3^j) / 4^p → 0` and `(2^p * ∑_{j ∈ Icc (k p) p} C(p, j)) / 4^p → 0`!
  have htail_3_zero : Filter.Tendsto
      (fun p : ℕ => (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j) / (4 : ℝ) ^ p)
      Filter.atTop (nhds 0) := by
    set δ : ℝ := (2 - binEnt2 α - α * (Real.log 3 / Real.log 2)) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hcont : ContinuousAt (fun x : ℝ => binEnt2 x + x * (Real.log 3 / Real.log 2)) α :=
      ((hasDerivAt_binEntNat hα0 hα1).continuousAt.div_const (Real.log 2)).add (continuousAt_id.mul continuousAt_const)
    have hev_ent := (hcont.tendsto.comp hk_tend).eventually (gt_mem_nhds (show binEnt2 α + α * (Real.log 3 / Real.log 2) < 2 - δ by dsimp only [δ]; linarith))
    have hev_34 := hk_tend.eventually (gt_mem_nhds hα34)
    have hbd_zero : Filter.Tendsto (fun p : ℕ => (p : ℝ) * ((2 : ℝ) ^ (-δ)) ^ p) Filter.atTop (nhds 0) := by
      have hq0 : 0 < (2 : ℝ) ^ (-δ) := by positivity
      have hq1 : (2 : ℝ) ^ (-δ) < 1 := by rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) hq0.le hq1
    refine squeeze_zero' (Filter.Eventually.of_forall fun p => by positivity) ?_ hbd_zero
    filter_upwards [hev_ent, hev_34, Filter.eventually_ge_atTop 1] with p hent h34 hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    -- For `j < k p ≤ (3/4) p`, `C(p, j) 3^j` is increasing in `j` so `C(p, j) 3^j ≤ C(p, k p) 3^(k p)`!
    have hmono : ∀ j : ℕ, j < k p → (Nat.choose p j : ℝ) * (3 : ℝ) ^ j ≤ (Nat.choose p (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1) := by
      intro j hj
      have hrec : (Nat.choose p (j + 1) : ℝ) * ((j : ℝ) + 1) = (Nat.choose p j : ℝ) * ((p : ℝ) - (j : ℝ)) := by
        have h := Nat.choose_succ_right_eq p j
        have hjp : j ≤ p := le_trans hj.le (hk_le p)
        have hR : (Nat.choose p (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = (Nat.choose p j : ℝ) * ((p - j : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_sub hjp, Nat.cast_add, Nat.cast_one] at hR; exact hR
      have hj_le : (j : ℝ) + 1 ≤ (k p : ℝ) := by exact_mod_cast hj
      have hkp_lt : (k p : ℝ) < (3 / 4 : ℝ) * (p : ℝ) := by have := (div_lt_iff₀ hp_pos).mp h34; linarith
      have hineq : ((j : ℝ) + 1) ≤ 3 * ((p : ℝ) - (j : ℝ)) := by linarith
      have hmul : (Nat.choose p j : ℝ) * (3 : ℝ) ^ j * ((j : ℝ) + 1) ≤
          (Nat.choose p (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) := by
        have h1 : (Nat.choose p (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1) * ((j : ℝ) + 1) =
            (Nat.choose p j : ℝ) * (3 : ℝ) ^ j * (3 * ((p : ℝ) - (j : ℝ))) := by
          rw [pow_succ]; calc (Nat.choose p (j + 1) : ℝ) * ((3 : ℝ) ^ j * 3) * ((j : ℝ) + 1)
              = ((Nat.choose p (j + 1) : ℝ) * ((j : ℝ) + 1)) * (3 : ℝ) ^ j * 3 := by ring
            _ = (Nat.choose p j : ℝ) * ((p : ℝ) - (j : ℝ)) * (3 : ℝ) ^ j * 3 := by rw [hrec]
            _ = _ := by ring
        rw [h1]; exact mul_le_mul_of_nonneg_left hineq (by positivity)
      exact le_of_mul_le_mul_right hmul (by positivity)
    have hle_k : ∀ j : ℕ, j ≤ k p → (Nat.choose p j : ℝ) * (3 : ℝ) ^ j ≤ (Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p) := by
      have hstep_d : ∀ (j d : ℕ), j + d ≤ k p →
          (Nat.choose p j : ℝ) * (3 : ℝ) ^ j ≤ (Nat.choose p (j + d) : ℝ) * (3 : ℝ) ^ (j + d) := by
        intro j d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hle
          exact le_trans (ih (by omega)) (by rw [← Nat.add_assoc]; exact hmono (j + d) (by omega))
      intro j hj
      have h := hstep_d j (k p - j) (by omega)
      rwa [Nat.add_sub_of_le hj] at h
    have hsum_le : ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j ≤
        (p : ℝ) * ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) := by
      calc ∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j
          ≤ ∑ _j ∈ Finset.range (k p), ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) :=
            Finset.sum_le_sum fun j hj => hle_k j (Finset.mem_range.mp hj).le
        _ = (k p : ℝ) * ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (p : ℝ) * ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le p) (by positivity)
    have hterm_rpow : (Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p) / (4 : ℝ) ^ p ≤ ((2 : ℝ) ^ (-δ)) ^ p := by
      dsimp only [Function.comp_def] at hent
      have hcho := choose_le_two_pow_binEnt2 (hk_le p)
      have h3_eq : (3 : ℝ) ^ (k p) = (2 : ℝ) ^ ((p : ℝ) * ((k p : ℝ) / (p : ℝ) * (Real.log 3 / Real.log 2))) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hexp : Real.log 2 * ((p : ℝ) * ((k p : ℝ) / (p : ℝ) * (Real.log 3 / Real.log 2))) = (k p : ℝ) * Real.log 3 := by
          field_simp [hp_pos.ne', hl2.ne']
        rw [hexp, ← Real.log_pow, Real.exp_log (by positivity)]
      have h4_eq : (4 : ℝ) ^ p = (2 : ℝ) ^ ((p : ℝ) * 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]; push_cast; rw [mul_comm]
      calc (Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p) / (4 : ℝ) ^ p
          ≤ (2 : ℝ) ^ ((p : ℝ) * binEnt2 ((k p : ℝ) / (p : ℝ))) * (3 : ℝ) ^ (k p) / (4 : ℝ) ^ p :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcho (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ ((p : ℝ) * (binEnt2 ((k p : ℝ) / (p : ℝ)) + (k p : ℝ) / (p : ℝ) * (Real.log 3 / Real.log 2) - 2)) := by
            rw [h3_eq, h4_eq, ← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ((p : ℝ) * (-δ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left (by linarith only [hent]) hp_pos.le)
        _ = ((2 : ℝ) ^ (-δ)) ^ p := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
    calc (∑ j ∈ Finset.range (k p), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j) / (4 : ℝ) ^ p
        ≤ ((p : ℝ) * ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p))) / (4 : ℝ) ^ p :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (p : ℝ) * ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p) / (4 : ℝ) ^ p) := by ring
      _ ≤ (p : ℝ) * ((2 : ℝ) ^ (-δ)) ^ p := mul_le_mul_of_nonneg_left hterm_rpow hp_pos.le
  have h2_tail_zero : Filter.Tendsto
      (fun p : ℕ => ((2 : ℝ) ^ p * ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ)) / (4 : ℝ) ^ p)
      Filter.atTop (nhds 0) := by
    have hα_half : 1 / 2 < α := by
      obtain ⟨hl2_lo, _, _, hl3_hi⟩ := log_two_and_three_d11_bounds
      have : (1 / 2 : ℝ) < Real.log 2 / Real.log 3 := by rw [lt_div_iff₀ hl3]; linarith only [hl2_lo, hl3_hi]
      linarith
    have hH_lt1 : binEnt2 α < 1 := by
      have hhalf1 : binEnt2 (1 / 2 : ℝ) = 1 := by
        unfold binEnt2 binEntNat
        have hnot : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 2 : ℝ)) := by norm_num
        simp only [hnot, ↓reduceIte]
        have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]; field_simp [hl2.ne']; ring
      rw [← hhalf1]; exact binEnt2_strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨hα_half.le, hα1⟩ hα_half
    set δ : ℝ := (1 - binEnt2 α) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have hcont : ContinuousAt binEnt2 α := (hasDerivAt_binEntNat hα0 hα1).continuousAt.div_const (Real.log 2)
    have hev_ent := (hcont.tendsto.comp hk_tend).eventually (gt_mem_nhds (show binEnt2 α < 1 - δ by dsimp only [δ]; linarith))
    have hev_half := hk_tend.eventually (Ioi_mem_nhds hα_half)
    have hbd_zero : Filter.Tendsto (fun p : ℕ => ((p : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ p) Filter.atTop (nhds 0) := by
      have hq0 : 0 < (2 : ℝ) ^ (-δ) := by positivity
      have hq1 : (2 : ℝ) ^ (-δ) < 1 := by rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) hq0.le hq1
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
      have h := h1.add h2; rw [add_zero] at h
      exact h.congr fun p => by simp [pow_one]; ring
    refine squeeze_zero' (Filter.Eventually.of_forall fun p => by positivity) ?_ hbd_zero
    filter_upwards [hev_ent, hev_half, Filter.eventually_ge_atTop 1] with p hent hhalf hp1
    dsimp only [Function.comp_def] at hent
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
    have hanti : ∀ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) ≤ (2 : ℝ) ^ ((p : ℝ) * (1 - δ)) := by
      intro j hj
      have hjp : j ≤ p := (Finset.mem_Icc.mp hj).2
      have hjk : k p ≤ j := (Finset.mem_Icc.mp hj).1
      refine le_trans (choose_le_two_pow_binEnt2 hjp) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      apply mul_le_mul_of_nonneg_left _ hp_pos.le
      by_cases hjp_eq : j = p
      · rw [hjp_eq, div_self hp_pos.ne']
        have h1 : binEnt2 1 = 0 := by unfold binEnt2 binEntNat; simp
        have hbn : 0 ≤ binEnt2 ((k p : ℝ) / (p : ℝ)) := binEnt2_nonneg _
        rw [h1]; linarith only [hent, hbn]
      · have hjlt : (j : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr (by exact_mod_cast lt_of_le_of_ne hjp hjp_eq)
        have hle_ent : binEnt2 ((j : ℝ) / (p : ℝ)) ≤ binEnt2 ((k p : ℝ) / (p : ℝ)) := by
          rcases eq_or_lt_of_le hjk with rfl | hlt
          · exact le_rfl
          · have hltR : (k p : ℝ) / (p : ℝ) < (j : ℝ) / (p : ℝ) := div_lt_div_of_pos_right (by exact_mod_cast hlt) hp_pos
            exact (binEnt2_strictAntiOn ⟨hhalf.le, lt_trans hltR hjlt⟩ ⟨le_trans hhalf.le hltR.le, hjlt⟩ hltR).le
        linarith only [hle_ent, hent]
    have hsum_le : ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) ≤ ((p : ℝ) + 1) * (2 : ℝ) ^ ((p : ℝ) * (1 - δ)) := by
      calc ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ)
          ≤ ∑ _j ∈ Finset.Icc (k p) p, (2 : ℝ) ^ ((p : ℝ) * (1 - δ)) := Finset.sum_le_sum hanti
        _ = ((Finset.Icc (k p) p).card : ℝ) * (2 : ℝ) ^ ((p : ℝ) * (1 - δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((p : ℝ) + 1) * (2 : ℝ) ^ ((p : ℝ) * (1 - δ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hc : (Finset.Icc (k p) p).card ≤ p + 1 := by rw [Nat.card_Icc]; omega
            have hcR : ((Finset.Icc (k p) p).card : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast hc
            simpa [Nat.cast_add, Nat.cast_one] using hcR
    have h4eq : (4 : ℝ) ^ p = (2 : ℝ) ^ p * (2 : ℝ) ^ p := by rw [← mul_pow]; norm_num
    rw [h4eq, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ p ≠ 0)]
    calc (∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ)) / (2 : ℝ) ^ p
        ≤ (((p : ℝ) + 1) * (2 : ℝ) ^ ((p : ℝ) * (1 - δ))) / (2 : ℝ) ^ p := div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = ((p : ℝ) + 1) * ((2 : ℝ) ^ (-δ)) ^ p := by
          rw [mul_div_assoc]; congr 1
          rw [← Real.rpow_natCast (2 : ℝ) p, ← Real.rpow_sub (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) p, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
  -- Eventually `(1/4) * 4^p / (C(p, k p) * 3^(k p)) ≤ -periodicPointSliceMean p (k p) ≤ 2 * 4^p / (C(p, k p) * 3^(k p))`!
  have hsqueeze : ∀ᶠ p : ℕ in Filter.atTop,
      (1 / 4 : ℝ) * (4 : ℝ) ^ p / ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) ≤ -periodicPointSliceMean p (k p) ∧
      -periodicPointSliceMean p (k p) ≤ 2 * (4 : ℝ) ^ p / ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) := by
    filter_upwards [htail_3_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      h2_tail_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      h23_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      Filter.eventually_ge_atTop 1] with p ht3 ht2 h23 _
    have h4_tot : ∑ j ∈ Finset.range (p + 1), (Nat.choose p j : ℝ) * (3 : ℝ) ^ j = (4 : ℝ) ^ p := by
      have := add_pow (3 : ℝ) 1 p
      rw [show (3 + 1 : ℝ) = 4 by norm_num] at this; rw [this]
      refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
    have hsplit : Finset.range (p + 1) = Finset.range (k p) ∪ Finset.Icc (k p) p := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; have := hk_le p; omega
    have h3_top : (3 / 4 : ℝ) * (4 : ℝ) ^ p ≤ ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * (3 : ℝ) ^ j := by
      rw [hsplit, Finset.sum_union] at h4_tot
      · have hlt := (div_lt_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ p)).mp ht3
        linarith only [h4_tot, hlt]
      · exact Finset.disjoint_left.mpr fun j h1 h2 => by have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
    have h3_top_le : ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * (3 : ℝ) ^ j ≤ (4 : ℝ) ^ p := by
      rw [← h4_tot]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))
        (fun _ _ _ => by positivity)
    have h2_top_le : (2 : ℝ) ^ p * ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) ≤ (1 / 4 : ℝ) * (4 : ℝ) ^ p := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (4 : ℝ) ^ p)).mp ht2; linarith
    have hnum_lo : (1 / 2 : ℝ) * (4 : ℝ) ^ p ≤ ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      linarith only [h3_top, h2_top_le, show (∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ)) * (2 : ℝ) ^ p =
        (2 : ℝ) ^ p * ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) by ring]
    have hnum_hi : ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p) ≤ (4 : ℝ) ^ p := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hnn : 0 ≤ (∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ)) * (2 : ℝ) ^ p := by positivity
      linarith only [h3_top_le, hnn]
    have h2p_lt : (2 : ℝ) ^ p ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (k p) := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k p))).mp h23; linarith
    have hden_lo : (1 / 2 : ℝ) * (3 : ℝ) ^ (k p) ≤ (3 : ℝ) ^ (k p) - (2 : ℝ) ^ p := by linarith
    have hden_hi : (3 : ℝ) ^ (k p) - (2 : ℝ) ^ p ≤ (3 : ℝ) ^ (k p) := by
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
      linarith only [h2nn]
    have h3k_pos : (0 : ℝ) < (3 : ℝ) ^ (k p) := by positivity
    have hden_pos : (0 : ℝ) < (3 : ℝ) ^ (k p) - (2 : ℝ) ^ p := by linarith only [hden_lo, h3k_pos]
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    have hneg_eq : -periodicPointSliceMean p (k p) =
        (∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p)) /
        ((Nat.choose p (k p) : ℝ) * ((3 : ℝ) ^ (k p) - (2 : ℝ) ^ p)) := by
      unfold periodicPointSliceMean
      rw [(sum_cycleNum_slice_eq (hk_le p)).2, ← div_neg]
      congr 1; ring
    rw [hneg_eq]
    constructor
    · calc (1 / 4 : ℝ) * (4 : ℝ) ^ p / ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p))
          ≤ ((1 / 2 : ℝ) * (4 : ℝ) ^ p) / ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) :=
            div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ p by positivity]) (by positivity)
        _ ≤ (∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p)) /
              ((Nat.choose p (k p) : ℝ) * ((3 : ℝ) ^ (k p) - (2 : ℝ) ^ p)) :=
            div_le_div₀ (le_trans (by positivity) hnum_lo) hnum_lo (mul_pos hcho_pos hden_pos)
              (mul_le_mul_of_nonneg_left hden_hi hcho_pos.le)
    · calc (∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p)) /
              ((Nat.choose p (k p) : ℝ) * ((3 : ℝ) ^ (k p) - (2 : ℝ) ^ p))
          ≤ (4 : ℝ) ^ p / ((Nat.choose p (k p) : ℝ) * ((1 / 2 : ℝ) * (3 : ℝ) ^ (k p))) :=
            div_le_div₀ (by positivity) hnum_hi (by positivity) (mul_le_mul_of_nonneg_left hden_lo hcho_pos.le)
        _ = 2 * (4 : ℝ) ^ p / ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) := by ring
  have hlim_c : ∀ c : ℝ, 0 < c →
      Filter.Tendsto (fun p : ℕ => Real.log (c * (4 : ℝ) ^ p / ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p))) / ((p : ℝ) * Real.log 2))
        Filter.atTop (nhds (2 - binEnt2 α - α * (Real.log 3 / Real.log 2))) := by
    intro c hc
    have hc0 : Filter.Tendsto (fun p : ℕ => Real.log c / ((p : ℝ) * Real.log 2)) Filter.atTop (nhds 0) := by
      have h := (tendsto_const_nhds (x := Real.log c / Real.log 2)).mul tendsto_one_div_atTop_nhds_zero_nat
      rw [mul_zero] at h; exact h.congr fun p => by ring
    have h1 := ((hc0.add (tendsto_const_nhds (x := (2 : ℝ)))).sub hcho_tend).sub (hk_tend.mul_const (Real.log 3 / Real.log 2))
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_mul hcho_pos.ne' (by positivity), Real.log_pow, Real.log_pow, hlog4]
    field_simp [hp_pos.ne', hl2.ne']; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim_c (1 / 4) (by norm_num)) (hlim_c 2 (by norm_num)) ?_ ?_
  · filter_upwards [hsqueeze, Filter.eventually_ge_atTop 1] with p ⟨hlo, _⟩ _
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hlo) (by positivity)
  · filter_upwards [hsqueeze, Filter.eventually_ge_atTop 1] with p ⟨hlo, hhi⟩ _
    have hcho_pos : (0 : ℝ) < (Nat.choose p (k p) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (hk_le p))
    have hpos : 0 < -periodicPointSliceMean p (k p) := lt_of_lt_of_le (by positivity) hlo
    exact div_le_div_of_nonneg_right (Real.log_le_log hpos hhi) (by positivity)

private noncomputable def bin34Prob (m j : ℕ) : ℝ :=
  (Nat.choose (4 * m) j : ℝ) * (3 : ℝ) ^ j / (4 : ℝ) ^ (4 * m)

private theorem bin34Prob_sum_eq_one (m : ℕ) :
    ∑ j ∈ Finset.range (4 * m + 1), bin34Prob m j = 1 := by
  unfold bin34Prob; rw [← Finset.sum_div]
  have h4 : ∑ j ∈ Finset.range (4 * m + 1), (Nat.choose (4 * m) j : ℝ) * (3 : ℝ) ^ j = (4 : ℝ) ^ (4 * m) := by
    have := add_pow (3 : ℝ) 1 (4 * m); rw [show (3 + 1 : ℝ) = 4 by norm_num] at this; rw [this]
    refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
  rw [h4, div_self (by positivity)]

private theorem bin34Prob_var_eq {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.range (4 * m + 1), ((j : ℝ) - 3 * (m : ℝ)) ^ 2 * bin34Prob m j = (3 / 4 : ℝ) * (m : ℝ) := by
  have hS0 : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * (3 : ℝ) ^ j = (4 : ℝ) ^ n := fun n => by
    have := add_pow (3 : ℝ) 1 n; rw [show (3 + 1 : ℝ) = 4 by norm_num] at this; rw [this]
    refine Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one]; ring
  have hS1 : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.range (n + 1), (j : ℝ) * (Nat.choose n j : ℝ) * (3 : ℝ) ^ j =
      3 * (n : ℝ) * (4 : ℝ) ^ (n - 1) := by
    intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero, Nat.add_sub_cancel]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        ((j + 1 : ℕ) : ℝ) * (Nat.choose (r + 1) (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1) =
        3 * ((r + 1 : ℕ) : ℝ) * ((Nat.choose r j : ℝ) * (3 : ℝ) ^ j) := fun j _ => by
      have h := Nat.add_one_mul_choose_eq r j
      have hR : ((r + 1 : ℕ) : ℝ) * (Nat.choose r j : ℝ) = (Nat.choose (r + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast h
      calc ((j + 1 : ℕ) : ℝ) * (Nat.choose (r + 1) (j + 1) : ℝ) * (3 : ℝ) ^ (j + 1)
          = ((Nat.choose (r + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ j * 3) := by rw [pow_succ]; ring
        _ = (((r + 1 : ℕ) : ℝ) * (Nat.choose r j : ℝ)) * ((3 : ℝ) ^ j * 3) := by rw [← hR]
        _ = 3 * ((r + 1 : ℕ) : ℝ) * ((Nat.choose r j : ℝ) * (3 : ℝ) ^ j) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hS0 r]
  have hS2 : ∀ n : ℕ, 2 ≤ n → ∑ j ∈ Finset.range (n + 1), (j : ℝ) * ((j : ℝ) - 1) * (Nat.choose n j : ℝ) * (3 : ℝ) ^ j =
      9 * (n : ℝ) * ((n : ℝ) - 1) * (4 : ℝ) ^ (n - 2) := by
    intro n hn
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 := ⟨n - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, zero_mul, add_zero]
    simp only [zero_add, Nat.cast_one, sub_self, mul_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    have hterm : ∀ j ∈ Finset.range (r + 1),
        ((j + 1 + 1 : ℕ) : ℝ) * (((j + 1 + 1 : ℕ) : ℝ) - 1) * (Nat.choose (r + 2) (j + 1 + 1) : ℝ) * (3 : ℝ) ^ (j + 1 + 1) =
        9 * ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) * ((Nat.choose r j : ℝ) * (3 : ℝ) ^ j) := fun j _ => by
      have h1 := Nat.add_one_mul_choose_eq (r + 1) (j + 1)
      have h2 := Nat.add_one_mul_choose_eq r j
      have h1R : ((r + 2 : ℕ) : ℝ) * (Nat.choose (r + 1) (j + 1) : ℝ) =
          (Nat.choose (r + 2) (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) := by exact_mod_cast h1
      have h2R : ((r + 1 : ℕ) : ℝ) * (Nat.choose r j : ℝ) =
          (Nat.choose (r + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by exact_mod_cast h2
      have hmul : ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.choose r j : ℝ) =
          (Nat.choose (r + 2) (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
        calc ((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.choose r j : ℝ)
            = ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (Nat.choose r j : ℝ)) := by ring
          _ = ((r + 2 : ℕ) : ℝ) * ((Nat.choose (r + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) := by rw [h2R]
          _ = (((r + 2 : ℕ) : ℝ) * (Nat.choose (r + 1) (j + 1) : ℝ)) * ((j + 1 : ℕ) : ℝ) := by ring
          _ = (Nat.choose (r + 2) (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by rw [h1R]
      have hc1 : ((j + 1 + 1 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
      have hc2 : ((r + 2 : ℕ) : ℝ) - 1 = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hc1, hc2, show j + 1 + 1 = j + 2 by omega, pow_add]
      have h32 : (3 : ℝ) ^ 2 = 9 := by norm_num
      rw [h32]
      calc ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (Nat.choose (r + 2) (j + 2) : ℝ) * ((3 : ℝ) ^ j * 9)
          = ((Nat.choose (r + 2) (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ j * 9) := by ring
        _ = (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * (Nat.choose r j : ℝ)) * ((3 : ℝ) ^ j * 9) := by rw [← hmul]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hS0 r]
  unfold bin34Prob; simp_rw [mul_div_assoc', ← Finset.sum_div]
  have hexp : ∀ j : ℕ, ((j : ℝ) - 3 * (m : ℝ)) ^ 2 * ((Nat.choose (4 * m) j : ℝ) * (3 : ℝ) ^ j) =
      (j : ℝ) * ((j : ℝ) - 1) * (Nat.choose (4 * m) j : ℝ) * (3 : ℝ) ^ j +
      (1 - 6 * (m : ℝ)) * ((j : ℝ) * (Nat.choose (4 * m) j : ℝ) * (3 : ℝ) ^ j) +
      9 * (m : ℝ) ^ 2 * ((Nat.choose (4 * m) j : ℝ) * (3 : ℝ) ^ j) := fun j => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hS2 (4 * m) (by omega), hS1 (4 * m) (by omega), hS0 (4 * m)]
  have hp1 : (4 : ℝ) ^ (4 * m - 1) = (4 : ℝ) ^ (4 * m - 2) * 4 := by
    rw [← pow_succ, show 4 * m - 2 + 1 = 4 * m - 1 by omega]
  have hp2 : (4 : ℝ) ^ (4 * m) = (4 : ℝ) ^ (4 * m - 2) * 16 := by
    rw [show 4 * m = (4 * m - 2) + 2 by omega, pow_add]; norm_num
  rw [hp1, hp2]; push_cast
  have h4ne : (4 : ℝ) ^ (4 * m - 2) ≠ 0 := by positivity
  field_simp [h4ne]; ring

private theorem bin34Prob_central_ratio {m : ℕ} (hm : 1 ≤ m) :
    1 / (2 * bin34Prob m (3 * m) * Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32)) =
    (Stirling.stirlingSeq (3 * m) * Stirling.stirlingSeq m) / (Real.sqrt Real.pi * Stirling.stirlingSeq (4 * m)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hst := choose_eq_stirling_ratio (p := 4 * m) (k := 3 * m) (by omega) (by omega)
  have hsub : 4 * m - 3 * m = m := by omega
  have hfrac : ((3 * m : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) = 3 / 4 := by push_cast; field_simp [hm_pos.ne']
  have hrad : 2 * ((3 * m : ℕ) : ℝ) * ((m : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) = (3 / 2 : ℝ) * (m : ℝ) := by
    push_cast; field_simp [hm_pos.ne']; ring
  have hpow_cancel : (2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ)) * (3 : ℝ) ^ (3 * m) / (4 : ℝ) ^ (4 * m) = 1 := by
    have hlog : Real.log ((2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ)) * (3 : ℝ) ^ (3 * m) / (4 : ℝ) ^ (4 * m)) = 0 := by
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hent34 := (binEnt2_add_mul_log3_le_two (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).2.2
      rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2), Real.log_pow, Real.log_pow, hlog4]
      push_cast
      have hmul : (binEnt2 (3 / 4 : ℝ) + (3 / 4 : ℝ) * (Real.log 3 / Real.log 2)) * Real.log 2 = 2 * Real.log 2 := by
        rw [hent34]
      have hmul' : binEnt2 (3 / 4 : ℝ) * Real.log 2 + (3 / 4 : ℝ) * Real.log 3 = 2 * Real.log 2 := by
        field_simp [hl2] at hmul; linarith
      nlinarith only [hmul', hm_pos]
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr zero_lt_one) (hlog.trans Real.log_one.symm)
  have hPm : bin34Prob m (3 * m) =
      (Stirling.stirlingSeq (4 * m) / (Stirling.stirlingSeq (3 * m) * Stirling.stirlingSeq m)) *
      (1 / Real.sqrt ((3 / 2 : ℝ) * (m : ℝ))) := by
    unfold bin34Prob; rw [hst, hsub, hfrac, hrad]
    calc (Stirling.stirlingSeq (4 * m) / (Stirling.stirlingSeq (3 * m) * Stirling.stirlingSeq m)) *
            (1 / Real.sqrt ((3 / 2 : ℝ) * (m : ℝ))) * (2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ)) * (3 : ℝ) ^ (3 * m) / (4 : ℝ) ^ (4 * m)
        = (Stirling.stirlingSeq (4 * m) / (Stirling.stirlingSeq (3 * m) * Stirling.stirlingSeq m)) *
            (1 / Real.sqrt ((3 / 2 : ℝ) * (m : ℝ))) *
            ((2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ)) * (3 : ℝ) ^ (3 * m) / (4 : ℝ) ^ (4 * m)) := by ring
      _ = _ := by rw [hpow_cancel, mul_one]
  have hsq_eq : 2 * Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32) =
      Real.sqrt Real.pi * Real.sqrt ((3 / 2 : ℝ) * (m : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le,
      show 3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32 = (1 / 4 : ℝ) * (Real.pi * ((3 / 2 : ℝ) * (m : ℝ))) by push_cast; ring,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
    ring
  rw [hPm]
  have hmul_assoc : 2 * ((Stirling.stirlingSeq (4 * m) / (Stirling.stirlingSeq (3 * m) * Stirling.stirlingSeq m)) *
      (1 / Real.sqrt ((3 / 2 : ℝ) * (m : ℝ)))) * Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32) =
      (Stirling.stirlingSeq (4 * m) / (Stirling.stirlingSeq (3 * m) * Stirling.stirlingSeq m)) *
      (1 / Real.sqrt ((3 / 2 : ℝ) * (m : ℝ))) * (2 * Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32)) := by ring
  rw [hmul_assoc, hsq_eq]
  have hs1 : Stirling.stirlingSeq m ≠ 0 := (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
  have hs3 : Stirling.stirlingSeq (3 * m) ≠ 0 := (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
  have hs4 : Stirling.stirlingSeq (4 * m) ≠ 0 := (lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq (by omega))).ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqm : Real.sqrt ((3 / 2 : ℝ) * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hs1, hs3, hs4, hsqpi, hsqm]

private theorem bin34Prob_sym_window {m T t : ℕ} (hm4 : 4 ≤ m) (h2T : 2 * T ≤ m) (ht : t ≤ T) :
    (1 - ((T : ℝ) ^ 3 / (m : ℝ) ^ 2)) * bin34Prob m (3 * m - t) ≤ bin34Prob m (3 * m + t) ∧
    bin34Prob m (3 * m + t) ≤ Real.exp ((T : ℝ) / (m : ℝ)) * bin34Prob m (3 * m - t) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_le_m2 : (T : ℝ) ≤ (m : ℝ) / 2 := by
    have : (2 : ℝ) * (T : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2T
    linarith
  have hP_nn : ∀ j : ℕ, 0 ≤ bin34Prob m j := fun _ => by unfold bin34Prob; positivity
  have hratio_step : ∀ s : ℕ, 1 ≤ s → s ≤ m →
      bin34Prob m (3 * m + s) * ((3 * (m : ℝ) + (s : ℝ)) * (3 * (m : ℝ) - (s : ℝ) + 1)) * bin34Prob m (3 * m - s + 1) =
      bin34Prob m (3 * m - s) * (9 * ((m : ℝ) - (s : ℝ) + 1) * ((m : ℝ) + (s : ℝ))) * bin34Prob m (3 * m + s - 1) := by
    intro s hs1 hsm
    have h1 := Nat.choose_succ_right_eq (4 * m) (3 * m + s - 1)
    have h1a : 3 * m + s - 1 + 1 = 3 * m + s := by omega
    have h1b : 4 * m - (3 * m + s - 1) = m - s + 1 := by omega
    rw [h1a, h1b] at h1
    have h1R : (Nat.choose (4 * m) (3 * m + s) : ℝ) * (3 * (m : ℝ) + (s : ℝ)) =
        (Nat.choose (4 * m) (3 * m + s - 1) : ℝ) * ((m : ℝ) - (s : ℝ) + 1) := by
      have hR : (Nat.choose (4 * m) (3 * m + s) : ℝ) * ((3 * m + s : ℕ) : ℝ) =
          (Nat.choose (4 * m) (3 * m + s - 1) : ℝ) * ((m - s + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add (3 * m) s, Nat.cast_mul 3 m, Nat.cast_add (m - s) 1, Nat.cast_sub hsm] at hR
      simpa [Nat.cast_ofNat, Nat.cast_one] using hR
    have h2 := Nat.choose_succ_right_eq (4 * m) (3 * m - s)
    have h2a : 4 * m - (3 * m - s) = m + s := by omega
    rw [h2a] at h2
    have h2R : (Nat.choose (4 * m) (3 * m - s + 1) : ℝ) * (3 * (m : ℝ) - (s : ℝ) + 1) =
        (Nat.choose (4 * m) (3 * m - s) : ℝ) * ((m : ℝ) + (s : ℝ)) := by
      have hR : (Nat.choose (4 * m) (3 * m - s + 1) : ℝ) * ((3 * m - s + 1 : ℕ) : ℝ) =
          (Nat.choose (4 * m) (3 * m - s) : ℝ) * ((m + s : ℕ) : ℝ) := by exact_mod_cast h2
      rw [Nat.cast_add (3 * m - s) 1, Nat.cast_sub (by omega), Nat.cast_mul 3 m, Nat.cast_add m s] at hR
      simpa [Nat.cast_ofNat, Nat.cast_one] using hR
    have hp1 : (3 : ℝ) ^ (3 * m + s) = 3 * (3 : ℝ) ^ (3 * m + s - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hp2 : (3 : ℝ) ^ (3 * m - s + 1) = 3 * (3 : ℝ) ^ (3 * m - s) := by rw [pow_succ']
    unfold bin34Prob
    have h4ne : (4 : ℝ) ^ (4 * m) ≠ 0 := by positivity
    rw [hp1, hp2]; field_simp [h4ne]
    calc (Nat.choose (4 * m) (3 * m + s) : ℝ) * 3 ^ 2 * (3 * (m : ℝ) + (s : ℝ)) * (3 * (m : ℝ) - (s : ℝ) + 1) *
            (Nat.choose (4 * m) (3 * m - s + 1) : ℝ)
        = 9 * ((Nat.choose (4 * m) (3 * m + s) : ℝ) * (3 * (m : ℝ) + (s : ℝ))) *
            ((Nat.choose (4 * m) (3 * m - s + 1) : ℝ) * (3 * (m : ℝ) - (s : ℝ) + 1)) := by ring
      _ = 9 * ((Nat.choose (4 * m) (3 * m + s - 1) : ℝ) * ((m : ℝ) - (s : ℝ) + 1)) *
            ((Nat.choose (4 * m) (3 * m - s) : ℝ) * ((m : ℝ) + (s : ℝ))) := by rw [h1R, h2R]
      _ = (Nat.choose (4 * m) (3 * m - s) : ℝ) * 9 * ((m : ℝ) - (s : ℝ) + 1) * ((m : ℝ) + (s : ℝ)) *
            (Nat.choose (4 * m) (3 * m + s - 1) : ℝ) := by ring
  have hind : ∀ s : ℕ, s ≤ T →
      (1 - (T : ℝ) ^ 2 / (m : ℝ) ^ 2) ^ s * bin34Prob m (3 * m - s) ≤ bin34Prob m (3 * m + s) ∧
      bin34Prob m (3 * m + s) ≤ Real.exp ((s : ℝ) / (m : ℝ)) * bin34Prob m (3 * m - s) := by
    intro s hs; induction s with
    | zero => simp
    | succ s ih =>
      obtain ⟨ih_lo, ih_hi⟩ := ih (by omega)
      have hstep := hratio_step (s + 1) (Nat.succ_pos s) (by omega)
      have hsub_eq : 3 * m - (s + 1) + 1 = 3 * m - s := by omega
      have hadd_eq : 3 * m + (s + 1) - 1 = 3 * m + s := by omega
      rw [hsub_eq, hadd_eq] at hstep
      set D : ℝ := (3 * (m : ℝ) + ((s + 1 : ℕ) : ℝ)) * (3 * (m : ℝ) - ((s + 1 : ℕ) : ℝ) + 1)
      set N : ℝ := 9 * ((m : ℝ) - ((s + 1 : ℕ) : ℝ) + 1) * ((m : ℝ) + ((s + 1 : ℕ) : ℝ))
      have hsT : ((s + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast hs
      have hD_ge : 8 * (m : ℝ) ^ 2 ≤ D := by dsimp only [D]; nlinarith only [hsT, hT_le_m2, hm_pos]
      have hD_pos : 0 < D := by nlinarith only [hD_ge, hm_pos]
      have hN_minus_D : N - D = 6 * (m : ℝ) - 8 * ((s + 1 : ℕ) : ℝ) ^ 2 + 8 * ((s + 1 : ℕ) : ℝ) := by
        dsimp only [N, D]; ring
      have hs_ge1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos s
      have hN_le : N ≤ (1 + 1 / (m : ℝ)) * D := by
        have h1 : N - D ≤ 6 * (m : ℝ) := by rw [hN_minus_D]; nlinarith only [hs_ge1]
        have h2 : 6 * (m : ℝ) ≤ D / (m : ℝ) := by rw [le_div_iff₀ hm_pos]; nlinarith only [hD_ge, hm_pos]
        have h3 : (1 + 1 / (m : ℝ)) * D = D + D / (m : ℝ) := by ring
        linarith only [h1, h2, h3]
      have hN_ge : (1 - (T : ℝ) ^ 2 / (m : ℝ) ^ 2) * D ≤ N := by
        have h1 : -8 * (T : ℝ) ^ 2 ≤ N - D := by rw [hN_minus_D]; nlinarith only [hsT, hs_ge1, hm_pos]
        have h2 : 8 * (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 / (m : ℝ) ^ 2 * D := by
          calc 8 * (T : ℝ) ^ 2 = (T : ℝ) ^ 2 * 8 := by ring
            _ ≤ (T : ℝ) ^ 2 * (D / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos hm_pos)).mpr (by linarith only [hD_ge])) (sq_nonneg _)
            _ = (T : ℝ) ^ 2 / (m : ℝ) ^ 2 * D := by ring
        linarith only [h1, h2]
      have hP_pos_m : 0 < bin34Prob m (3 * m - s) := by
        unfold bin34Prob; have : 0 < Nat.choose (4 * m) (3 * m - s) := Nat.choose_pos (by omega); positivity
      have h1m_nn : 0 ≤ 1 - (T : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
        have : (T : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith only [hT_le_m2, hm_pos, Nat.cast_nonneg (α := ℝ) T]
        rw [sub_nonneg, div_le_one (sq_pos_of_pos hm_pos)]; exact this
      have hN_nn : 0 ≤ N := le_trans (mul_nonneg h1m_nn hD_pos.le) hN_ge
      have hexp_step : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by linarith only [Real.add_one_le_exp (1 / (m : ℝ))]
      constructor
      · have hmul : (1 - (T : ℝ) ^ 2 / (m : ℝ) ^ 2) ^ (s + 1) * bin34Prob m (3 * m - (s + 1)) * (D * bin34Prob m (3 * m - s)) ≤
            bin34Prob m (3 * m + (s + 1)) * (D * bin34Prob m (3 * m - s)) := by
          have hlhs : (1 - (T : ℝ) ^ 2 / (m : ℝ) ^ 2) ^ (s + 1) * bin34Prob m (3 * m - (s + 1)) * (D * bin34Prob m (3 * m - s)) =
              ((1 - (T : ℝ) ^ 2 / (m : ℝ) ^ 2) * D) * bin34Prob m (3 * m - (s + 1)) *
                ((1 - (T : ℝ) ^ 2 / (m : ℝ) ^ 2) ^ s * bin34Prob m (3 * m - s)) := by rw [pow_succ]; ring
          have hrhs : bin34Prob m (3 * m + (s + 1)) * (D * bin34Prob m (3 * m - s)) =
              N * bin34Prob m (3 * m - (s + 1)) * bin34Prob m (3 * m + s) := by dsimp only [N, D]; linarith only [hstep]
          rw [hlhs, hrhs]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hN_ge (hP_nn _)) ih_lo (by positivity) (mul_nonneg hN_nn (hP_nn _))
        exact le_of_mul_le_mul_right hmul (mul_pos hD_pos hP_pos_m)
      · have hmul : bin34Prob m (3 * m + (s + 1)) * (D * bin34Prob m (3 * m - s)) ≤
            Real.exp (((s + 1 : ℕ) : ℝ) / (m : ℝ)) * bin34Prob m (3 * m - (s + 1)) * (D * bin34Prob m (3 * m - s)) := by
          have hlhs : bin34Prob m (3 * m + (s + 1)) * (D * bin34Prob m (3 * m - s)) =
              N * bin34Prob m (3 * m - (s + 1)) * bin34Prob m (3 * m + s) := by dsimp only [N, D]; linarith only [hstep]
          have hexp_add : Real.exp (((s + 1 : ℕ) : ℝ) / (m : ℝ)) = Real.exp (1 / (m : ℝ)) * Real.exp ((s : ℝ) / (m : ℝ)) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring
          have hrhs : Real.exp (((s + 1 : ℕ) : ℝ) / (m : ℝ)) * bin34Prob m (3 * m - (s + 1)) * (D * bin34Prob m (3 * m - s)) =
              (Real.exp (1 / (m : ℝ)) * D) * bin34Prob m (3 * m - (s + 1)) * (Real.exp ((s : ℝ) / (m : ℝ)) * bin34Prob m (3 * m - s)) := by
            rw [hexp_add]; ring
          rw [hlhs, hrhs]
          have hN_exp : N ≤ Real.exp (1 / (m : ℝ)) * D := le_trans hN_le (mul_le_mul_of_nonneg_right hexp_step hD_pos.le)
          exact mul_le_mul (mul_le_mul_of_nonneg_right hN_exp (hP_nn _)) ih_hi (hP_nn _)
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le hD_pos.le) (hP_nn _))
        exact le_of_mul_le_mul_right hmul (mul_pos hD_pos hP_pos_m)
  have hbernoulli : ∀ (x : ℝ) (r : ℕ), 0 ≤ x → x ≤ 1 → 1 - (r : ℝ) * x ≤ (1 - x) ^ r := by
    intro x r hx0 hx1; induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      have h1 : (1 - (r : ℝ) * x) * (1 - x) ≤ (1 - x) ^ r * (1 - x) := mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (r : ℝ) * x ^ 2 := by positivity
      nlinarith only [h1, h2]
  obtain ⟨hlo, hhi⟩ := hind t ht
  have ht_le_T : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hbern : 1 - (T : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ (1 - (T : ℝ) ^ 2 / (m : ℝ) ^ 2) ^ t := by
    have h1 := hbernoulli ((T : ℝ) ^ 2 / (m : ℝ) ^ 2) t (by positivity)
      ((div_le_one (sq_pos_of_pos hm_pos)).mpr (by nlinarith only [hT_le_m2, hm_pos, Nat.cast_nonneg (α := ℝ) T]))
    have h2 : (t : ℝ) * ((T : ℝ) ^ 2 / (m : ℝ) ^ 2) ≤ (T : ℝ) ^ 3 / (m : ℝ) ^ 2 := by
      calc (t : ℝ) * ((T : ℝ) ^ 2 / (m : ℝ) ^ 2) ≤ (T : ℝ) * ((T : ℝ) ^ 2 / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right ht_le_T (by positivity)
        _ = (T : ℝ) ^ 3 / (m : ℝ) ^ 2 := by ring
    linarith only [h1, h2]
  have hexp_le : Real.exp ((t : ℝ) / (m : ℝ)) ≤ Real.exp ((T : ℝ) / (m : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht_le_T hm_pos.le)
  exact ⟨le_trans (mul_le_mul_of_nonneg_right hbern (hP_nn _)) hlo,
    le_trans hhi (mul_le_mul_of_nonneg_right hexp_le (hP_nn _))⟩

private theorem bin34Prob_upper_half_tendsto
    (hmain_tend : Filter.Tendsto
      (fun m : ℕ => 1 / (2 * bin34Prob m (3 * m) * Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32)))
      Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m : ℕ => ∑ j ∈ Finset.Icc (3 * m) (4 * m), bin34Prob m j) Filter.atTop (nhds (1 / 2)) := by
  let T (m : ℕ) : ℕ := ⌊(m : ℝ) ^ (3 / 5 : ℝ)⌋₊
  have hP_nn : ∀ m j : ℕ, 0 ≤ bin34Prob m j := fun _ _ => by unfold bin34Prob; positivity
  have hrpow_neg_zero : ∀ c : ℝ, 0 < c → Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ (-c)) Filter.atTop (nhds 0) := by
    intro c hc
    rw [Metric.tendsto_atTop]; intro ε hε
    refine ⟨⌈(1 / ε + 1) ^ (1 / c)⌉₊ + 1, fun m hm => ?_⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_gt : (1 / ε + 1) ^ (1 / c) < (m : ℝ) := by
      have ha := Nat.le_ceil ((1 / ε + 1) ^ (1 / c))
      have hb : ((⌈(1 / ε + 1) ^ (1 / c)⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      push_cast at hb; linarith only [ha, hb]
    have hpow_gt : 1 / ε + 1 < (m : ℝ) ^ c := by
      have h := Real.rpow_lt_rpow (by positivity) hm_gt hc
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hc.ne', Real.rpow_one] at h; exact h
    rw [Real.dist_eq, sub_zero, abs_of_pos (Real.rpow_pos_of_pos hm_pos _), Real.rpow_neg hm_pos.le,
      inv_lt_iff_one_lt_mul₀' (Real.rpow_pos_of_pos hm_pos _)]
    have h1 : 1 / ε < (m : ℝ) ^ c := by linarith only [hpow_gt]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith only [h2]
  have hT_div_m : Filter.Tendsto (fun m : ℕ => (T m : ℝ) / (m : ℝ)) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hrpow_neg_zero (2 / 5) (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hfl : (T m : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := Nat.floor_le (by positivity)
    calc (T m : ℝ) / (m : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hfl hm_pos.le
      _ = (m : ℝ) ^ (3 / 5 : ℝ) / (m : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (m : ℝ) ^ (-(2 / 5 : ℝ)) := by rw [← Real.rpow_sub hm_pos]; norm_num
  have hT3_div_m2 : Filter.Tendsto (fun m : ℕ => (T m : ℝ) ^ 3 / (m : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ (hrpow_neg_zero (1 / 5) (by norm_num))
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hfl : (T m : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := Nat.floor_le (by positivity)
    calc (T m : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤ ((m : ℝ) ^ (3 / 5 : ℝ)) ^ 3 / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 3) (by positivity)
      _ = (m : ℝ) ^ (-(1 / 5 : ℝ)) := by
          rw [← Real.rpow_natCast ((m : ℝ) ^ (3 / 5 : ℝ)) 3, ← Real.rpow_mul hm_pos.le,
            ← Real.rpow_natCast (m : ℝ) 2, ← Real.rpow_sub hm_pos]; norm_num
  have hm_div_T2 : Filter.Tendsto (fun m : ℕ => (3 / 4 : ℝ) * (m : ℝ) / (T m : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    have hlim := (tendsto_const_nhds (x := (3 : ℝ))).mul (hrpow_neg_zero (1 / 5) (by norm_num))
    rw [mul_zero] at hlim
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 32] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm32 : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm35_ge2 : (2 : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := by
      calc (2 : ℝ) = (32 : ℝ) ^ (1 / 5 : ℝ) := by
            rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (32 : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ (m : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_le_rpow (by norm_num) hm32 (by norm_num)
    have hT_ge : (1 / 2 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ) ≤ (T m : ℝ) := by
      have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ (3 / 5 : ℝ))
      change (m : ℝ) ^ (3 / 5 : ℝ) < (T m : ℝ) + 1 at hlt; linarith
    calc (3 / 4 : ℝ) * (m : ℝ) / (T m : ℝ) ^ 2
        ≤ (3 / 4 : ℝ) * (m : ℝ) / ((1 / 2 : ℝ) * (m : ℝ) ^ (3 / 5 : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hT_ge 2)
      _ = 3 * ((m : ℝ) ^ (1 : ℝ) / (m : ℝ) ^ ((3 / 5 : ℝ) * (2 : ℝ))) := by
          rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (3 / 5 : ℝ)) 2, ← Real.rpow_mul hm_pos.le,
            Real.rpow_one, Nat.cast_ofNat]; ring
      _ = 3 * (m : ℝ) ^ (-(1 / 5 : ℝ)) := by rw [← Real.rpow_sub hm_pos]; norm_num
  have hP3m_zero : Filter.Tendsto (fun m : ℕ => bin34Prob m (3 * m)) Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun m : ℕ => 1 / (2 * Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32))) Filter.atTop (nhds 0) := by
      have h2 := (tendsto_const_nhds (x := 1 / Real.sqrt (3 * Real.pi / 2))).mul tendsto_one_div_sqrt_nat
      rw [mul_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hsq_eq : 2 * Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32) =
          Real.sqrt (3 * Real.pi / 2) * Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_mul (by positivity),
          show 3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32 = (1 / 4 : ℝ) * (3 * Real.pi / 2 * (m : ℝ)) by push_cast; ring,
          Real.sqrt_mul (by norm_num),
          show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
        ring
      rw [hsq_eq]; ring
    have hdiv := hsq.div hmain_tend one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    dsimp only [Pi.div_apply]
    have hP_pos : 0 < bin34Prob m (3 * m) := by unfold bin34Prob; have := Nat.choose_pos (show 3 * m ≤ 4 * m by omega); positivity
    have hsq_pos : 0 < Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32) := by
      have : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); exact Real.sqrt_pos.mpr (by positivity)
    field_simp [hP_pos.ne', hsq_pos.ne']
  -- Helper for splitting `InWin = [3m - T m, 3m + T m]`:
  have hwin_split : ∀ m : ℕ, 1 ≤ T m → 2 * T m ≤ m →
      ∑ j ∈ Finset.Icc (3 * m - T m) (3 * m + T m), bin34Prob m j =
      bin34Prob m (3 * m) + (∑ t ∈ Finset.Icc 1 (T m), bin34Prob m (3 * m + t)) +
        (∑ t ∈ Finset.Icc 1 (T m), bin34Prob m (3 * m - t)) := by
    intro m hT1 h2T
    have hpart : Finset.Icc (3 * m - T m) (3 * m + T m) =
        ({3 * m} ∪ Finset.Icc (3 * m + 1) (3 * m + T m)) ∪ Finset.Icc (3 * m - T m) (3 * m - 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hpart, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
    · congr 1
      · congr 1
        refine Finset.sum_bij (fun j _ => j - 3 * m)
          (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun t ht => ⟨3 * m + t, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ht; omega), by omega⟩)
          (fun j hj => by rw [Nat.add_sub_of_le (by have := (Finset.mem_Icc.mp hj).1; omega)])
      · refine Finset.sum_bij (fun j _ => 3 * m - j)
          (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun t ht => ⟨3 * m - t, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ht; omega), by have := Finset.mem_Icc.mp ht; omega⟩)
          (fun j hj => by rw [Nat.sub_sub_self (by have := (Finset.mem_Icc.mp hj).2; omega)])
    · exact Finset.disjoint_singleton_left.mpr (by simp)
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr (by simp; omega),
        Finset.disjoint_left.mpr fun j h1 h2 => by have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega⟩
  have hlo_lim : Filter.Tendsto
      (fun m : ℕ => ((1 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2) / (2 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2)) *
        (1 - bin34Prob m (3 * m) - (3 / 4 : ℝ) * (m : ℝ) / (T m : ℝ) ^ 2))
      Filter.atTop (nhds (1 / 2)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hT3_div_m2).div
      ((tendsto_const_nhds (x := (2 : ℝ))).sub hT3_div_m2) (by norm_num)
    have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hP3m_zero).sub hm_div_T2
    have h := h1.mul h2
    simp only [sub_zero, mul_one] at h
    exact h.congr fun _ => rfl
  have hhi_lim : Filter.Tendsto
      (fun m : ℕ => Real.exp ((T m : ℝ) / (m : ℝ)) / (1 + Real.exp ((T m : ℝ) / (m : ℝ))) +
        bin34Prob m (3 * m) + (3 / 4 : ℝ) * (m : ℝ) / (T m : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 2)) := by
    have hu : Filter.Tendsto (fun m : ℕ => Real.exp ((T m : ℝ) / (m : ℝ))) Filter.atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp hT_div_m
      rw [Real.exp_zero] at h
      exact h.congr fun _ => rfl
    have h1 := hu.div ((tendsto_const_nhds (x := (1 : ℝ))).add hu) (by norm_num)
    have h := (h1.add hP3m_zero).add hm_div_T2
    simp only [add_zero, show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h
    exact h.congr fun _ => rfl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hT_div_m.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      hT3_div_m2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
      Filter.eventually_ge_atTop 32] with m hTm he_lt hm32
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2T : 2 * T m ≤ m := by
      have h1 : (T m : ℝ) < (1 / 4 : ℝ) * (m : ℝ) := by have := (div_lt_iff₀ hm_pos).mp hTm; linarith
      exact_mod_cast (show (2 : ℝ) * (T m : ℝ) ≤ (m : ℝ) by linarith)
    have hT_pos : 1 ≤ T m := by
      have hm32R : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm32
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by
        have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ (3 / 5 : ℝ))
        change (m : ℝ) ^ (3 / 5 : ℝ) < (T m : ℝ) + 1 at hlt; rw [h0] at hlt; norm_num at hlt; linarith)
    set W_pos := ∑ t ∈ Finset.Icc 1 (T m), bin34Prob m (3 * m + t)
    set W_neg := ∑ t ∈ Finset.Icc 1 (T m), bin34Prob m (3 * m - t)
    have hW_pos_ge : (1 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2) * W_neg ≤ W_pos := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht => (bin34Prob_sym_window (by omega) h2T (Finset.mem_Icc.mp ht).2).1
    have hcheb : 1 - bin34Prob m (3 * m) - W_pos - W_neg ≤ (3 / 4 : ℝ) * (m : ℝ) / (T m : ℝ) ^ 2 := by
      let InWin := Finset.Icc (3 * m - T m) (3 * m + T m)
      have hsub_win : InWin ⊆ Finset.range (4 * m + 1) := fun j hj =>
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
      have hcomp : 1 - bin34Prob m (3 * m) - W_pos - W_neg = ∑ j ∈ (Finset.range (4 * m + 1)) \ InWin, bin34Prob m j := by
        have hs := Finset.sum_sdiff hsub_win (f := bin34Prob m)
        rw [bin34Prob_sum_eq_one m, hwin_split m hT_pos h2T] at hs; linarith only [hs]
      rw [hcomp]
      have hT2_pos : (0 : ℝ) < (T m : ℝ) ^ 2 := by have : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr hT_pos; positivity
      rw [le_div_iff₀ hT2_pos]
      calc (∑ j ∈ (Finset.range (4 * m + 1)) \ InWin, bin34Prob m j) * (T m : ℝ) ^ 2
          = ∑ j ∈ (Finset.range (4 * m + 1)) \ InWin, (T m : ℝ) ^ 2 * bin34Prob m j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ j ∈ (Finset.range (4 * m + 1)) \ InWin, ((j : ℝ) - 3 * (m : ℝ)) ^ 2 * bin34Prob m j := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hP_nn m j)
            have hnot : ¬ (3 * m - T m ≤ j ∧ j ≤ 3 * m + T m) := by
              have := (Finset.mem_sdiff.mp hj).2; simpa [InWin] using this
            have habs : (T m : ℝ) ≤ |(j : ℝ) - 3 * (m : ℝ)| := by
              by_cases hlt : j < 3 * m - T m
              · have hle : ((j + T m : ℕ) : ℝ) ≤ ((3 * m : ℕ) : ℝ) := by exact_mod_cast (show j + T m ≤ 3 * m by omega)
                push_cast at hle
                rw [abs_of_neg (by linarith only [hle, show (0 : ℝ) < (T m : ℝ) from Nat.cast_pos.mpr hT_pos])]; linarith only [hle]
              · have hgt : 3 * m + T m < j := by omega
                have hle : ((3 * m + T m : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hgt.le
                push_cast at hle
                rw [abs_of_nonneg (by linarith only [hle, Nat.cast_nonneg (α := ℝ) (T m)])]; linarith only [hle]
            calc (T m : ℝ) ^ 2 ≤ |(j : ℝ) - 3 * (m : ℝ)| ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) habs 2
              _ = ((j : ℝ) - 3 * (m : ℝ)) ^ 2 := sq_abs _
        _ ≤ ∑ j ∈ Finset.range (4 * m + 1), ((j : ℝ) - 3 * (m : ℝ)) ^ 2 * bin34Prob m j :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun j _ _ => mul_nonneg (sq_nonneg _) (hP_nn m j))
        _ = (3 / 4 : ℝ) * (m : ℝ) := bin34Prob_var_eq (by omega)
    have hW_pos_le : W_pos ≤ ∑ j ∈ Finset.Icc (3 * m) (4 * m), bin34Prob m j := by
      have hbij : W_pos = ∑ j ∈ Finset.Icc (3 * m + 1) (3 * m + T m), bin34Prob m j := by
        dsimp only [W_pos]
        refine Finset.sum_bij (fun t _ => 3 * m + t)
          (fun t ht => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ht; omega))
          (fun _ _ _ _ hEq => by omega)
          (fun j hj => ⟨j - 3 * m, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
          (fun _ _ => rfl)
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun _ _ _ => hP_nn _ _)
    have h1me_pos : 0 < 1 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2 := by linarith
    have h2me_pos : 0 < 2 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2 := by linarith
    have hW_tot : 1 - bin34Prob m (3 * m) - (3 / 4 : ℝ) * (m : ℝ) / (T m : ℝ) ^ 2 ≤ W_pos + W_neg := by linarith only [hcheb]
    have hcomb : (1 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2) * (W_pos + W_neg) ≤ (2 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2) * W_pos := by
      nlinarith only [hW_pos_ge]
    have hle_Wpos : ((1 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2) / (2 - (T m : ℝ) ^ 3 / (m : ℝ) ^ 2)) *
        (1 - bin34Prob m (3 * m) - (3 / 4 : ℝ) * (m : ℝ) / (T m : ℝ) ^ 2) ≤ W_pos := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2me_pos]
      nlinarith only [hW_tot, hcomb, h1me_pos]
    exact le_trans hle_Wpos hW_pos_le
  · filter_upwards [hT_div_m.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)),
      Filter.eventually_ge_atTop 32] with m hTm hm32
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2T : 2 * T m ≤ m := by
      have h1 : (T m : ℝ) < (1 / 4 : ℝ) * (m : ℝ) := by have := (div_lt_iff₀ hm_pos).mp hTm; linarith
      exact_mod_cast (show (2 : ℝ) * (T m : ℝ) ≤ (m : ℝ) by linarith)
    have hT_pos : 1 ≤ T m := by
      have hm32R : (32 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm32
      have h1 : (1 : ℝ) ≤ (m : ℝ) ^ (3 / 5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by
        have hlt := Nat.lt_floor_add_one ((m : ℝ) ^ (3 / 5 : ℝ))
        change (m : ℝ) ^ (3 / 5 : ℝ) < (T m : ℝ) + 1 at hlt; rw [h0] at hlt; norm_num at hlt; linarith)
    set W_pos := ∑ t ∈ Finset.Icc 1 (T m), bin34Prob m (3 * m + t)
    set W_neg := ∑ t ∈ Finset.Icc 1 (T m), bin34Prob m (3 * m - t)
    have hW_pos_le : W_pos ≤ Real.exp ((T m : ℝ) / (m : ℝ)) * W_neg := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t ht => (bin34Prob_sym_window (by omega) h2T (Finset.mem_Icc.mp ht).2).2
    have hW_sum_le1 : W_pos + W_neg ≤ 1 := by
      have hsub_win : Finset.Icc (3 * m - T m) (3 * m + T m) ⊆ Finset.range (4 * m + 1) := fun j hj =>
        Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => bin34Prob m j) hsub_win (fun j _ _ => hP_nn m j)
      rw [hwin_split m hT_pos h2T, bin34Prob_sum_eq_one m] at hle
      linarith only [hle, hP_nn m (3 * m)]
    have hW_pos_bd : W_pos ≤ Real.exp ((T m : ℝ) / (m : ℝ)) / (1 + Real.exp ((T m : ℝ) / (m : ℝ))) := by
      have hu_pos : 0 < Real.exp ((T m : ℝ) / (m : ℝ)) := Real.exp_pos _
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [hW_pos_le, hW_sum_le1, hu_pos]
    have hup_tail : ∑ j ∈ Finset.Icc (3 * m + T m + 1) (4 * m), bin34Prob m j ≤ (3 / 4 : ℝ) * (m : ℝ) / (T m : ℝ) ^ 2 := by
      have hT2_pos : (0 : ℝ) < (T m : ℝ) ^ 2 := by have : (0 : ℝ) < (T m : ℝ) := Nat.cast_pos.mpr hT_pos; positivity
      rw [le_div_iff₀ hT2_pos]
      calc (∑ j ∈ Finset.Icc (3 * m + T m + 1) (4 * m), bin34Prob m j) * (T m : ℝ) ^ 2
          = ∑ j ∈ Finset.Icc (3 * m + T m + 1) (4 * m), (T m : ℝ) ^ 2 * bin34Prob m j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ ∑ j ∈ Finset.Icc (3 * m + T m + 1) (4 * m), ((j : ℝ) - 3 * (m : ℝ)) ^ 2 * bin34Prob m j := by
            refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (hP_nn m j)
            have hge : (T m : ℝ) ≤ (j : ℝ) - 3 * (m : ℝ) := by
              have hle : ((3 * m + T m : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 3 * m + T m ≤ j by have := (Finset.mem_Icc.mp hj).1; omega)
              push_cast at hle; linarith only [hle]
            exact pow_le_pow_left₀ (Nat.cast_nonneg _) hge 2
        _ ≤ ∑ j ∈ Finset.range (4 * m + 1), ((j : ℝ) - 3 * (m : ℝ)) ^ 2 * bin34Prob m j :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hj).2; omega))
              (fun j _ _ => mul_nonneg (sq_nonneg _) (hP_nn m j))
        _ = (3 / 4 : ℝ) * (m : ℝ) := bin34Prob_var_eq (by omega)
    have hShi_eq : ∑ j ∈ Finset.Icc (3 * m) (4 * m), bin34Prob m j =
        bin34Prob m (3 * m) + W_pos + ∑ j ∈ Finset.Icc (3 * m + T m + 1) (4 * m), bin34Prob m j := by
      have hpart : Finset.Icc (3 * m) (4 * m) =
          ({3 * m} ∪ Finset.Icc (3 * m + 1) (3 * m + T m)) ∪ Finset.Icc (3 * m + T m + 1) (4 * m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      rw [hpart, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
      · congr 1; congr 1
        refine Finset.sum_bij (fun j _ => j - 3 * m)
          (fun j hj => Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun t ht => ⟨3 * m + t, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp ht; omega), by omega⟩)
          (fun j hj => by rw [Nat.add_sub_of_le (by have := (Finset.mem_Icc.mp hj).1; omega)])
      · exact Finset.disjoint_singleton_left.mpr (by simp only [Finset.mem_Icc, not_and_or]; left; omega)
      · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_singleton_left.mpr (by simp only [Finset.mem_Icc, not_and_or]; left; omega),
          Finset.disjoint_left.mpr fun j h1 h2 => by have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega⟩
    rw [hShi_eq]; linarith only [hW_pos_bd, hup_tail]

/-- **Theorem 4.9 (`periodicPointSliceMean_regime5`) — Regime 5 (`α = 3/4`, `p = 4m, k = 3m`)**:
`(-periodicPointSliceMean (4 * m) (3 * m)) / √(3 * π * (4 * m) / 32) → 1` (purely elementary Stirling +
`Bin(4m, 3/4)` central symmetry, ZERO CLT and no measure-theoretic API!)! -/
theorem periodicPointSliceMean_regime5 :
    Filter.Tendsto (fun m : ℕ => (-periodicPointSliceMean (4 * m) (3 * m)) / Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32))
      Filter.atTop (nhds 1) := by
  have hmain_tend : Filter.Tendsto
      (fun m : ℕ => 1 / (2 * bin34Prob m (3 * m) * Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32)))
      Filter.atTop (nhds 1) := by
    have hst1 := Stirling.tendsto_stirlingSeq_sqrt_pi
    have hst3 : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (3 * m)) Filter.atTop (nhds (Real.sqrt Real.pi)) :=
      hst1.comp (tendsto_mul_nat_atTop 3 (by norm_num))
    have hst4 : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (4 * m)) Filter.atTop (nhds (Real.sqrt Real.pi)) :=
      hst1.comp (tendsto_mul_nat_atTop 4 (by norm_num))
    have hrat := (hst3.mul hst1).div ((tendsto_const_nhds (x := Real.sqrt Real.pi)).mul hst4)
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos)).ne'
    rw [div_self (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.sqrt_pos.mpr Real.pi_pos)).ne'] at hrat
    refine hrat.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact (bin34Prob_central_ratio hm).symm
  have hhalf_tend := bin34Prob_upper_half_tendsto hmain_tend
  have h1627_zero : Filter.Tendsto (fun m : ℕ => (16 / 27 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hden_tend : Filter.Tendsto (fun m : ℕ => (1 : ℝ) - (16 / 27 : ℝ) ^ m) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1627_zero
  have h2err_zero : Filter.Tendsto
      (fun m : ℕ => ((2 : ℝ) ^ (4 * m) * ∑ j ∈ Finset.Icc (3 * m) (4 * m), (Nat.choose (4 * m) j : ℝ)) / (4 : ℝ) ^ (4 * m))
      Filter.atTop (nhds 0) := by
    have hH34_lt1 : binEnt2 (3 / 4 : ℝ) < 1 := by
      have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      have hhalf1 : binEnt2 (1 / 2 : ℝ) = 1 := by
        unfold binEnt2 binEntNat
        have hnot : ¬ ((1 / 2 : ℝ) ≤ 0 ∨ 1 ≤ (1 / 2 : ℝ)) := by norm_num
        simp only [hnot, ↓reduceIte]
        have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hlog]; field_simp [hl2]; ring
      rw [← hhalf1]; exact binEnt2_strictAntiOn ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
    set q : ℝ := (2 : ℝ) ^ (4 * (binEnt2 (3 / 4 : ℝ) - 1))
    have hq0 : 0 < q := by dsimp only [q]; positivity
    have hq1 : q < 1 := by
      dsimp only [q]; rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hbd_lim : Filter.Tendsto (fun m : ℕ => ((m : ℝ) + 1) * q ^ m) Filter.atTop (nhds 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) hq0.le hq1
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
      have h := h1.add h2; rw [add_zero] at h
      exact h.congr fun m => by simp [pow_one]; ring
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) ?_ hbd_lim
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4eq : (4 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (4 * m) * (2 : ℝ) ^ (4 * m) := by rw [← mul_pow]; norm_num
    rw [h4eq, mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ (4 * m) ≠ 0)]
    have hsum_le : ∑ j ∈ Finset.Icc (3 * m) (4 * m), (Nat.choose (4 * m) j : ℝ) ≤
        ((m : ℝ) + 1) * (2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ)) := by
      calc ∑ j ∈ Finset.Icc (3 * m) (4 * m), (Nat.choose (4 * m) j : ℝ)
          ≤ ∑ _j ∈ Finset.Icc (3 * m) (4 * m), (2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ)) := by
            refine Finset.sum_le_sum fun j hj => le_trans (choose_le_two_pow_binEnt2 (Finset.mem_Icc.mp hj).2)
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ hm_pos.le))
            by_cases hjeq : j = 4 * m
            · rw [hjeq, div_self hm_pos.ne']
              have h1 : binEnt2 1 = 0 := by unfold binEnt2 binEntNat; simp
              rw [h1]; exact binEnt2_nonneg _
            · have hge : (3 / 4 : ℝ) ≤ (j : ℝ) / ((4 * m : ℕ) : ℝ) := by
                rw [le_div_iff₀ hm_pos]
                have hle : ((3 * m : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
                push_cast at hle ⊢; linarith only [hle]
              have hlt1 : (j : ℝ) / ((4 * m : ℕ) : ℝ) < 1 := (div_lt_one hm_pos).mpr (by exact_mod_cast lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hjeq)
              rcases eq_or_lt_of_le hge with hEq | hlt
              · rw [← hEq]
              · exact (binEnt2_strictAntiOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, hlt1⟩ hlt).le
        _ = ((Finset.Icc (3 * m) (4 * m)).card : ℝ) * (2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((m : ℝ) + 1) * (2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ)) := by
            rw [Nat.card_Icc, show 4 * m + 1 - 3 * m = m + 1 by omega]; push_cast; rfl
    calc (∑ j ∈ Finset.Icc (3 * m) (4 * m), (Nat.choose (4 * m) j : ℝ)) / (2 : ℝ) ^ (4 * m)
        ≤ (((m : ℝ) + 1) * (2 : ℝ) ^ (((4 * m : ℕ) : ℝ) * binEnt2 (3 / 4 : ℝ))) / (2 : ℝ) ^ (4 * m) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = ((m : ℝ) + 1) * q ^ m := by
          rw [mul_div_assoc]; congr 1
          dsimp only [q]; rw [← Real.rpow_natCast (2 : ℝ) (4 * m), ← Real.rpow_sub (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (4 * (binEnt2 (3 / 4 : ℝ) - 1))) m, ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
  have hcomb := (((tendsto_const_nhds (x := (2 : ℝ))).mul (hhalf_tend.sub h2err_zero)).mul hmain_tend).div hden_tend one_ne_zero
  simp only [sub_zero, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  dsimp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
  have h1627 : (16 / 27 : ℝ) ^ m = (2 : ℝ) ^ (4 * m) / (3 : ℝ) ^ (3 * m) := by
    rw [div_pow, show (16 : ℝ) ^ m = (2 : ℝ) ^ (4 * m) by rw [pow_mul]; norm_num,
      show (27 : ℝ) ^ m = (3 : ℝ) ^ (3 * m) by rw [pow_mul]; norm_num]
  have hneg_eq : -periodicPointSliceMean (4 * m) (3 * m) =
      (∑ j ∈ Finset.Icc (3 * m) (4 * m), (Nat.choose (4 * m) j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ (4 * m))) /
      ((Nat.choose (4 * m) (3 * m) : ℝ) * ((3 : ℝ) ^ (3 * m) - (2 : ℝ) ^ (4 * m))) := by
    unfold periodicPointSliceMean
    rw [(sum_cycleNum_slice_eq (show 3 * m ≤ 4 * m by omega)).2, ← div_neg]
    congr 1; ring
  rw [hneg_eq, h1627]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  unfold bin34Prob; simp_rw [← Finset.sum_div]
  have hcho_ne : (Nat.choose (4 * m) (3 * m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have h3_ne : (3 : ℝ) ^ (3 * m) ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ (4 * m) ≠ 0 := by positivity
  have hsq_ne : Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32) ≠ 0 := by
    have : (0 : ℝ) < ((4 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlt1 : (16 / 27 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have h1m_ne : 1 - (2 : ℝ) ^ (4 * m) / (3 : ℝ) ^ (3 * m) ≠ 0 := by rw [← h1627]; linarith
  have hden_ne : (3 : ℝ) ^ (3 * m) - (2 : ℝ) ^ (4 * m) ≠ 0 := by
    have : (2 : ℝ) ^ (4 * m) < (3 : ℝ) ^ (3 * m) := (div_lt_one (by positivity)).mp (by rwa [← h1627])
    linarith
  field_simp [hcho_ne, h3_ne, h4_ne, hsq_ne, h1m_ne, hden_ne]

/-- **Theorem 4.10 (`periodicPointSliceMean_all_odd` & `periodicPointSliceMean_regime6`) —
Regime 6 (`3/4 < α ≤ 1`) & Exact Boundary `x(1^p) = -1`**:
1. For EVERY `p ≥ 1`, `periodicPointSliceMean p p = -1`;
2. If `k(p) / p → α ∈ (3/4, 1]`, then `periodicPointSliceMean p (k p) → -α / (4 α - 3)`! -/
theorem periodicPointSliceMean_all_odd {p : ℕ} (hp : 1 ≤ p) :
    periodicPointSliceMean p p = -1 := by
  unfold periodicPointSliceMean
  rw [(sum_cycleNum_slice_eq (le_rfl : p ≤ p)).2, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, one_mul, one_mul]
  have hne : (2 : ℝ) ^ p - (3 : ℝ) ^ p ≠ 0 := by
    have hlt : (2 : ℝ) ^ p < (3 : ℝ) ^ p := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith
  rw [show (3 : ℝ) ^ p - (2 : ℝ) ^ p = -((2 : ℝ) ^ p - (3 : ℝ) ^ p) by ring, neg_div, div_self hne]

theorem periodicPointSliceMean_regime6 {α : ℝ} (hα34 : 3 / 4 < α) (hα1 : α ≤ 1)
    {k : ℕ → ℕ} (hk_le : ∀ p, k p ≤ p)
    (hk_tend : Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α)) :
    Filter.Tendsto (fun p : ℕ => periodicPointSliceMean p (k p)) Filter.atTop (nhds (-α / (4 * α - 3))) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hα_crit : Real.log 2 / Real.log 3 < α := by
    obtain ⟨_, hl2_hi, hl3_lo, _⟩ := log_two_and_three_d11_bounds
    have : Real.log 2 / Real.log 3 < 3 / 4 := by rw [div_lt_iff₀ hl3]; linarith only [hl2_hi, hl3_lo]
    linarith
  have h23_zero := two_pow_div_three_pow_tendsto_zero hα_crit hk_tend
  -- Step 1: Prove `R₆(p) := (∑_{j=k p}^p C(p, j) 3^j) / (C(p, k p) 3^(k p)) → α / (4 α - 3)`!
  let R₆ (p : ℕ) : ℝ := (∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * (3 : ℝ) ^ j) /
    ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p))
  have hR₆_tend : Filter.Tendsto R₆ Filter.atTop (nhds (α / (4 * α - 3))) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set s : ℝ := 3 * (1 - α) / α
    have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1ms : 1 / (1 - s) = α / (4 * α - 3) := by
      dsimp only [s]; field_simp [(show α ≠ 0 by linarith), (show 4 * α - 3 ≠ 0 by linarith)]; ring
    have hup_tend : Filter.Tendsto (fun p : ℕ => ((k p : ℝ) / (p : ℝ)) / (4 * ((k p : ℝ) / (p : ℝ)) - 3))
        Filter.atTop (nhds (α / (4 * α - 3))) :=
      hk_tend.div (((tendsto_const_nhds (x := (4 : ℝ))).mul hk_tend).sub_const 3) (by linarith)
    -- Split `α = 1` (trivial: `1 ≤ R₆ p ≤ k / (4k - 3p) → 1`) vs `α < 1` (geometric lower truncation):
    have hR_le_all : ∀ p : ℕ, 1 ≤ p → 3 * (p : ℝ) < 4 * (k p : ℝ) →
        R₆ p ≤ ((k p : ℝ) / (p : ℝ)) / (4 * ((k p : ℝ) / (p : ℝ)) - 3) := by
      intro p hp1 h4k_gt
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
      have hk_pos : (0 : ℝ) < (k p : ℝ) := by linarith
      have hrew : R₆ p = ∑ t ∈ Finset.range (p - k p + 1),
          ((Nat.choose p (k p + t) : ℝ) / (Nat.choose p (k p) : ℝ)) * (3 : ℝ) ^ t := by
        dsimp only [R₆]; rw [Finset.sum_div]
        refine Finset.sum_bij (fun j _ => j - k p)
          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
          (fun t ht => ⟨k p + t, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; have := hk_le p; omega⟩, by omega⟩)
          (fun j hj => by
            have hjk : k p ≤ j := (Finset.mem_Icc.mp hj).1
            rw [Nat.add_sub_of_le hjk, show (3 : ℝ) ^ j = (3 : ℝ) ^ (k p) * (3 : ℝ) ^ (j - k p) by rw [← pow_add, Nat.add_sub_of_le hjk]]
            field_simp [(by positivity : (3 : ℝ) ^ (k p) ≠ 0)])
      rw [hrew]
      set sp : ℝ := 3 * ((p : ℝ) - (k p : ℝ)) / (k p : ℝ)
      have hsp0 : 0 ≤ sp := div_nonneg (by have : (k p : ℝ) ≤ (p : ℝ) := (by exact_mod_cast hk_le p); linarith) hk_pos.le
      have hsp1 : sp < 1 := (div_lt_one hk_pos).mpr (by linarith)
      have hterm_le : ∀ t ∈ Finset.range (p - k p + 1),
          ((Nat.choose p (k p + t) : ℝ) / (Nat.choose p (k p) : ℝ)) * (3 : ℝ) ^ t ≤ sp ^ t := by
        intro t ht
        have hkt : k p + t ≤ p := by have := Finset.mem_range.mp ht; have := hk_le p; omega
        rw [choose_add_ratio_prod hkt, show (3 : ℝ) ^ t = ∏ _m ∈ Finset.range t, (3 : ℝ) by rw [Finset.prod_const, Finset.card_range],
          ← Finset.prod_mul_distrib]
        calc ∏ m ∈ Finset.range t, ((p - k p - m : ℕ) : ℝ) / ((k p + m + 1 : ℕ) : ℝ) * 3
            ≤ ∏ _m ∈ Finset.range t, sp := by
              refine finset_prod_le_prod_real _ (fun _ _ => by positivity) fun m hm => ?_
              have hmlt : m < t := Finset.mem_range.mp hm
              have hkm : k p + m ≤ p := by omega
              rw [Nat.cast_sub (by omega), Nat.cast_sub (hk_le p),
                Nat.cast_add (k p + m) 1, Nat.cast_add (k p) m, Nat.cast_one]
              dsimp only [sp]; rw [div_mul_eq_mul_div, mul_comm _ 3]
              have hkmR : (k p : ℝ) + (m : ℝ) ≤ (p : ℝ) := by exact_mod_cast hkm
              exact div_le_div₀ (by linarith [Nat.cast_nonneg (α := ℝ) m, hkmR])
                (by linarith [Nat.cast_nonneg (α := ℝ) m]) hk_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])
          _ = sp ^ t := by rw [Finset.prod_const, Finset.card_range]
      calc ∑ t ∈ Finset.range (p - k p + 1), ((Nat.choose p (k p + t) : ℝ) / (Nat.choose p (k p) : ℝ)) * (3 : ℝ) ^ t
          ≤ ∑ t ∈ Finset.range (p - k p + 1), sp ^ t := Finset.sum_le_sum hterm_le
        _ ≤ 1 / (1 - sp) := by
            have hg := geom_sum_mul sp (p - k p + 1)
            rw [le_div_iff₀ (by linarith)]
            have hnn : 0 ≤ sp ^ (p - k p + 1) := by positivity
            linarith only [hg, hnn]
        _ = ((k p : ℝ) / (p : ℝ)) / (4 * ((k p : ℝ) / (p : ℝ)) - 3) := by
            dsimp only [sp]; field_simp [hp_pos.ne', hk_pos.ne', (show 4 * (k p : ℝ) - 3 * (p : ℝ) ≠ 0 by linarith)]; ring
    by_cases hα_eq1 : α = 1
    · subst hα_eq1
      norm_num at hup_tend ⊢
      have hev_up := hup_tend.eventually (Metric.ball_mem_nhds _ hε)
      have hev_34 := hk_tend.eventually (Ioi_mem_nhds hα34)
      have hev : ∀ᶠ p : ℕ in Filter.atTop, dist (R₆ p) 1 < ε := by
        filter_upwards [hev_up, hev_34, Filter.eventually_ge_atTop 1] with p hup h34 hp1
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
        have h4k_gt : 3 * (p : ℝ) < 4 * (k p : ℝ) := by have := (lt_div_iff₀ hp_pos).mp h34; linarith
        have hR_ge1 : 1 ≤ R₆ p := by
          dsimp only [R₆]
          rw [one_le_div (by have := Nat.choose_pos (hk_le p); positivity)]
          exact Finset.single_le_sum (f := fun j => (Nat.choose p j : ℝ) * (3 : ℝ) ^ j)
            (fun _ _ => by positivity) (Finset.mem_Icc.mpr ⟨le_rfl, hk_le p⟩)
        have hR_le := hR_le_all p hp1 h4k_gt
        rw [Real.dist_eq, abs_lt] at hup ⊢
        exact ⟨by linarith, by linarith⟩
      exact Filter.eventually_atTop.mp hev
    · have hα_lt1 : α < 1 := lt_of_le_of_ne hα1 hα_eq1
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hsT_zero := tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1
      obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp ((tendsto_const_nhds (x := α / (4 * α - 3))).mul hsT_zero |>
        fun h => by rwa [mul_zero] at h)) (ε / 2) (by positivity)
      have hT_bd : (α / (4 * α - 3)) * s ^ T < ε / 2 := by
        have h := hT T le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have : 0 < α / (4 * α - 3) := div_pos (by linarith) (by linarith); positivity)] at h
        exact h
      have hsum_s : ∑ t ∈ Finset.range T, s ^ t = (α / (4 * α - 3)) * (1 - s ^ T) := by
        have hg := geom_sum_mul s T
        have h1 : 1 - s ≠ 0 := by linarith
        rw [← h1ms]; field_simp [h1]; linarith only [hg]
      have hterm_tend : ∀ t : ℕ, Filter.Tendsto (fun p : ℕ => ((Nat.choose p (k p + t) : ℝ) / (Nat.choose p (k p) : ℝ)) * (3 : ℝ) ^ t)
          Filter.atTop (nhds (s ^ t)) := by
        intro t
        have hfac_tend : ∀ m : ℕ,
            Filter.Tendsto (fun p : ℕ => (3 * (1 - (k p : ℝ) / (p : ℝ) - (m : ℝ) / (p : ℝ))) /
              ((k p : ℝ) / (p : ℝ) + ((m + 1 : ℕ) : ℝ) / (p : ℝ))) Filter.atTop (nhds s) := by
          intro m
          have hm0 : Filter.Tendsto (fun p : ℕ => (m : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) := by
            have h := (tendsto_const_nhds (x := (m : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
            rw [mul_zero] at h; exact h.congr fun p => by ring
          have hm1 : Filter.Tendsto (fun p : ℕ => ((m + 1 : ℕ) : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) := by
            have h := (tendsto_const_nhds (x := ((m + 1 : ℕ) : ℝ))).mul tendsto_one_div_atTop_nhds_zero_nat
            rw [mul_zero] at h; exact h.congr fun p => by ring
          have h := ((tendsto_const_nhds (x := (3 : ℝ))).mul (((tendsto_const_nhds (x := (1 : ℝ))).sub hk_tend).sub hm0)).div
            (hk_tend.add hm1) (by linarith)
          rw [sub_zero, add_zero] at h
          exact h.congr fun _ => Pi.div_apply _ _ _
        have hprod_tend : Filter.Tendsto
            (fun p : ℕ => ∏ m ∈ Finset.range t, (3 * (1 - (k p : ℝ) / (p : ℝ) - (m : ℝ) / (p : ℝ))) /
              ((k p : ℝ) / (p : ℝ) + ((m + 1 : ℕ) : ℝ) / (p : ℝ)))
            Filter.atTop (nhds (s ^ t)) := by
          simpa only [Finset.prod_const, Finset.card_range] using tendsto_finset_prod_real (Finset.range t) fun m _ => hfac_tend m
        refine hprod_tend.congr' ?_
        have hgap : ∀ᶠ p : ℕ in Filter.atTop, k p + t ≤ p ∧ 1 ≤ p := by
          have h1 := hk_tend.eventually (Iio_mem_nhds (show α < (α + 1) / 2 by linarith))
          filter_upwards [h1, Filter.eventually_ge_atTop (⌈(t : ℝ) / ((1 - α) / 2)⌉₊ + 2)] with p hp hbig
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
          have hkp_lt : (k p : ℝ) < (p : ℝ) * ((α + 1) / 2) := by have := (div_lt_iff₀ hp_pos).mp hp; linarith
          have ht_le : (t : ℝ) ≤ (p : ℝ) - (k p : ℝ) := by
            have ha := Nat.le_ceil ((t : ℝ) / ((1 - α) / 2))
            have hb : ((⌈(t : ℝ) / ((1 - α) / 2)⌉₊ + 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hbig
            push_cast at hb
            have hdiv := (div_le_iff₀ (show 0 < (1 - α) / 2 by linarith)).mp (le_trans ha (show (⌈(t : ℝ) / ((1 - α) / 2)⌉₊ : ℝ) ≤ (p : ℝ) by linarith only [hb]))
            linarith only [hdiv, hkp_lt]
          exact ⟨by exact_mod_cast (show (k p : ℝ) + (t : ℝ) ≤ (p : ℝ) by linarith), by omega⟩
        filter_upwards [hgap] with p ⟨hkt, hp1⟩
        rw [choose_add_ratio_prod hkt, show (3 : ℝ) ^ t = ∏ _m ∈ Finset.range t, (3 : ℝ) by rw [Finset.prod_const, Finset.card_range],
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun m hm => ?_
        have hm_lt : m < t := Finset.mem_range.mp hm
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp1
        rw [Nat.cast_sub (by omega), Nat.cast_sub (hk_le p),
          Nat.cast_add (k p + m) 1, Nat.cast_add (k p) m, Nat.cast_add m 1, Nat.cast_one]
        field_simp [hp_pos.ne']; ring
      have hlo_tend : Filter.Tendsto
          (fun p : ℕ => ∑ t ∈ Finset.range T, ((Nat.choose p (k p + t) : ℝ) / (Nat.choose p (k p) : ℝ)) * (3 : ℝ) ^ t)
          Filter.atTop (nhds ((α / (4 * α - 3)) * (1 - s ^ T))) := by
        rw [← hsum_s]; exact tendsto_finset_sum_real _ fun t _ => hterm_tend t
      have hev : ∀ᶠ p : ℕ in Filter.atTop, dist (R₆ p) (α / (4 * α - 3)) < ε := by
        filter_upwards [hup_tend.eventually (Metric.ball_mem_nhds _ hε),
          hlo_tend.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 2 by positivity)),
          hk_tend.eventually (Ioo_mem_nhds hα34 (show α < (α + 1) / 2 by linarith)),
          Filter.eventually_ge_atTop (⌈(T : ℝ) / ((1 - α) / 2)⌉₊ + 2)] with p hup hlo hkIoo hbig
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
        have h4k_gt : 3 * (p : ℝ) < 4 * (k p : ℝ) := by have := (lt_div_iff₀ hp_pos).mp hkIoo.1; linarith
        have hT_le : k p + T ≤ p := by
          have ha := Nat.le_ceil ((T : ℝ) / ((1 - α) / 2))
          have hb : ((⌈(T : ℝ) / ((1 - α) / 2)⌉₊ + 2 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hbig
          push_cast at hb
          have hdiv := (div_le_iff₀ (show 0 < (1 - α) / 2 by linarith)).mp (le_trans ha (show (⌈(T : ℝ) / ((1 - α) / 2)⌉₊ : ℝ) ≤ (p : ℝ) by linarith only [hb]))
          have hkp_lt : (k p : ℝ) < (p : ℝ) * ((α + 1) / 2) := by have := (div_lt_iff₀ hp_pos).mp hkIoo.2; linarith
          exact_mod_cast (show (k p : ℝ) + (T : ℝ) ≤ (p : ℝ) by linarith only [hdiv, hkp_lt])
        have hrew : R₆ p = ∑ t ∈ Finset.range (p - k p + 1),
            ((Nat.choose p (k p + t) : ℝ) / (Nat.choose p (k p) : ℝ)) * (3 : ℝ) ^ t := by
          dsimp only [R₆]; rw [Finset.sum_div]
          refine Finset.sum_bij (fun j _ => j - k p)
            (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
            (fun j₁ h1 j₂ h2 hEq => by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
            (fun t ht => ⟨k p + t, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; have := hk_le p; omega⟩, by omega⟩)
            (fun j hj => by
              have hjk : k p ≤ j := (Finset.mem_Icc.mp hj).1
              rw [Nat.add_sub_of_le hjk, show (3 : ℝ) ^ j = (3 : ℝ) ^ (k p) * (3 : ℝ) ^ (j - k p) by rw [← pow_add, Nat.add_sub_of_le hjk]]
              field_simp [(by positivity : (3 : ℝ) ^ (k p) ≠ 0)])
        have hR_ge : ∑ t ∈ Finset.range T, ((Nat.choose p (k p + t) : ℝ) / (Nat.choose p (k p) : ℝ)) * (3 : ℝ) ^ t ≤ R₆ p := by
          rw [hrew]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
        have hR_le := hR_le_all p (by omega) h4k_gt
        rw [Real.dist_eq, abs_lt] at hup hlo ⊢
        exact ⟨by linarith only [hR_ge, hlo.1, hT_bd], by linarith only [hR_le, hup.2]⟩
      exact Filter.eventually_atTop.mp hev
  -- Step 2: Combine with `2^p / 3^(k p) → 0` via Form B!
  have hden_tend : Filter.Tendsto (fun p : ℕ => (1 : ℝ) - (2 : ℝ) ^ p / (3 : ℝ) ^ (k p)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h23_zero
  have herr_tend : Filter.Tendsto
      (fun p : ℕ => ((2 : ℝ) ^ p * ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ)) /
        ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p))) Filter.atTop (nhds 0) := by
    have hbd_tend : Filter.Tendsto (fun p : ℕ => ((2 : ℝ) ^ p / (3 : ℝ) ^ (k p)) * R₆ p) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using h23_zero.mul hR₆_tend
    refine squeeze_zero (fun _ => by positivity) (fun p => ?_) hbd_tend
    dsimp only [R₆]
    have hsum_le : ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) ≤
        (∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * (3 : ℝ) ^ j) / (3 : ℝ) ^ (k p) := by
      rw [le_div_iff₀ (by positivity), Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Finset.mem_Icc.mp hj).1) (Nat.cast_nonneg _)
    calc ((2 : ℝ) ^ p * ∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ)) / ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p))
        ≤ ((2 : ℝ) ^ p * ((∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * (3 : ℝ) ^ j) / (3 : ℝ) ^ (k p))) /
            ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
      _ = ((2 : ℝ) ^ p / (3 : ℝ) ^ (k p)) * ((∑ j ∈ Finset.Icc (k p) p, (Nat.choose p j : ℝ) * (3 : ℝ) ^ j) /
            ((Nat.choose p (k p) : ℝ) * (3 : ℝ) ^ (k p))) := by ring
  have hcomb := ((hR₆_tend.sub herr_tend).div hden_tend one_ne_zero).neg
  rw [sub_zero, div_one, show -(α / (4 * α - 3)) = -α / (4 * α - 3) by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [h23_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    Filter.eventually_ge_atTop 1] with p h23 _
  dsimp only [Pi.neg_apply, Pi.div_apply, Pi.sub_apply]
  unfold periodicPointSliceMean
  rw [(sum_cycleNum_slice_eq (hk_le p)).2]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hcho_ne : (Nat.choose p (k p) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hk_le p)).ne'
  have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (k p) := by positivity
  have h1m_ne : 1 - (2 : ℝ) ^ p / (3 : ℝ) ^ (k p) ≠ 0 := by linarith
  have hden_ne : (2 : ℝ) ^ p - (3 : ℝ) ^ (k p) ≠ 0 := by
    have hlt : (2 : ℝ) ^ p < (1 / 2 : ℝ) * (3 : ℝ) ^ (k p) := (div_lt_iff₀ h3_pos).mp h23
    linarith only [hlt, h3_pos]
  have hden_ne' : (3 : ℝ) ^ (k p) - (2 : ℝ) ^ p ≠ 0 := by
    have hlt : (2 : ℝ) ^ p < (1 / 2 : ℝ) * (3 : ℝ) ^ (k p) := (div_lt_iff₀ h3_pos).mp h23
    linarith only [hlt, h3_pos]
  dsimp only [R₆]; field_simp [hcho_ne, h3_pos.ne', h1m_ne, hden_ne, hden_ne']; ring

/-! ### Part 4C: Exact `2`-Adic Ruelle Transfer Operator `L_T` Spectral Gap `2^{-α}` (`[CA4]`) -/

/-- `3` is a `2`-adic unit (`‖(3 : ℤ_[2])‖ = 1`). -/
theorem isUnit_three_padic : IsUnit (3 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  have h2 : ‖(2 : ℤ_[2])‖ < ‖(1 : ℤ_[2])‖ := by
    have hp : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
    rw [hp, norm_one]; norm_num
  have h3 : (3 : ℤ_[2]) = 1 + 2 := by norm_num
  rw [h3, PadicInt.norm_add_eq_max_of_ne (ne_of_gt h2), norm_one]
  rw [norm_one] at h2
  exact max_eq_left h2.le

/-- Even inverse branch `ψ_0(z) = 2 * z` of compressed Collatz `T` on `ℤ_[2]`. -/
noncomputable def psi0 (z : ℤ_[2]) : ℤ_[2] := 2 * z

/-- Odd inverse branch `ψ_1(z) = (2 * z - 1) * 3⁻¹` of compressed Collatz `T` on `ℤ_[2]`. -/
noncomputable def psi1 (z : ℤ_[2]) : ℤ_[2] := (2 * z - 1) * (↑(isUnit_three_padic.unit⁻¹) : ℤ_[2])

/-- Exact inverse-branch and `1/2`-similitude properties of `ψ_0` and `ψ_1` on `ℤ_[2]`! -/
theorem psi0_psi1_similitude_and_sections :
    (∀ x y : ℤ_[2], ‖psi0 x - psi0 y‖ = (1 / 2 : ℝ) * ‖x - y‖) ∧
    (∀ x y : ℤ_[2], ‖psi1 x - psi1 y‖ = (1 / 2 : ℝ) * ‖x - y‖) ∧
    (∀ z : ℤ_[2], compStep2 (psi0 z) = z ∧ (2 : ℤ_[2]) ∣ psi0 z) ∧
    (∀ z : ℤ_[2], compStep2 (psi1 z) = z ∧ ¬ (2 : ℤ_[2]) ∣ psi1 z) := by
  have hp2 : ‖(2 : ℤ_[2])‖ = (1 / 2 : ℝ) := by
    have h : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
    simpa [one_div] using h
  have h3inv_norm : ‖(↑(isUnit_three_padic.unit⁻¹) : ℤ_[2])‖ = 1 :=
    PadicInt.isUnit_iff.mp (isUnit_three_padic.unit⁻¹).isUnit
  have h3mul : (3 : ℤ_[2]) * (↑(isUnit_three_padic.unit⁻¹) : ℤ_[2]) = 1 :=
    isUnit_three_padic.unit.mul_inv
  refine ⟨fun x y => ?_, fun x y => ?_, fun z => ?_, fun z => ?_⟩
  · unfold psi0; rw [← mul_sub, norm_mul, hp2]
  · unfold psi1
    rw [← sub_mul, show (2 * x - 1) - (2 * y - 1) = 2 * (x - y) by ring, norm_mul, norm_mul, hp2, h3inv_norm, mul_one]
  · have hdvd : (2 : ℤ_[2]) ∣ psi0 z := ⟨z, rfl⟩
    refine ⟨?_, hdvd⟩
    have hmul := two_mul_compStep2_even hdvd
    exact mul_left_cancel₀ two_ne_zero_padic hmul
  · have h3eq : 3 * psi1 z + 1 = 2 * z := by
      unfold psi1
      calc 3 * ((2 * z - 1) * (↑(isUnit_three_padic.unit⁻¹) : ℤ_[2])) + 1
          = (2 * z - 1) * ((3 : ℤ_[2]) * (↑(isUnit_three_padic.unit⁻¹) : ℤ_[2])) + 1 := by ring
        _ = (2 * z - 1) * 1 + 1 := by rw [h3mul]
        _ = 2 * z := by ring
    have hodd : ¬ (2 : ℤ_[2]) ∣ psi1 z := by
      intro h2
      obtain ⟨w, hw⟩ := h2
      have h2dvd1 : (2 : ℤ_[2]) ∣ 1 := ⟨z - 3 * w, by rw [hw] at h3eq; linear_combination h3eq⟩
      exact not_two_dvd_unit_padic 1 h2dvd1
    refine ⟨?_, hodd⟩
    have hmul := two_mul_compStep2_odd hodd
    rw [h3eq] at hmul
    exact mul_left_cancel₀ two_ne_zero_padic hmul

/-- `2`-adic Ruelle transfer operator `(L_T f)(z) = (f(ψ_0 z) + f(ψ_1 z)) / 2` on `ℤ_[2] → ℝ`. -/
noncomputable def ruelleL (f : ℤ_[2] → ℝ) (z : ℤ_[2]) : ℝ :=
  (f (psi0 z) + f (psi1 z)) / 2

/-- Elementary `α`-Hölder regularity predicate and seminorm on `(ℤ_[2], ‖·‖)` (purely elementary, no measure-theoretic API). -/
def IsHolder (α : ℝ) (f : ℤ_[2] → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℤ_[2], |f x - f y| ≤ C * ‖x - y‖ ^ α

noncomputable def holderSeminorm (α : ℝ) (f : ℤ_[2] → ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ x y : ℤ_[2], |f x - f y| ≤ C * ‖x - y‖ ^ α}

theorem holderSeminorm_nonneg (α : ℝ) (f : ℤ_[2] → ℝ) : 0 ≤ holderSeminorm α f :=
  Real.sInf_nonneg fun _ h => h.1

theorem holderSeminorm_spec {α : ℝ} {f : ℤ_[2] → ℝ} (hf : IsHolder α f) (x y : ℤ_[2]) :
    |f x - f y| ≤ holderSeminorm α f * ‖x - y‖ ^ α := by
  by_contra hlt; push Not at hlt
  have hnorm_pos : 0 < ‖x - y‖ ^ α := by
    by_cases hxy : x = y
    · subst hxy; simp at hlt
      have hnn := holderSeminorm_nonneg α f
      have h0 : (0 : ℝ) ≤ (0 : ℝ) ^ α := Real.rpow_nonneg le_rfl α
      nlinarith only [hlt, hnn, h0]
    · exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) α
  have hlt_sInf : holderSeminorm α f < |f x - f y| / ‖x - y‖ ^ α := (lt_div_iff₀ hnorm_pos).mpr hlt
  have hne : {C : ℝ | 0 ≤ C ∧ ∀ a b : ℤ_[2], |f a - f b| ≤ C * ‖a - b‖ ^ α}.Nonempty := hf
  obtain ⟨C, ⟨_, hC⟩, hClt⟩ := exists_lt_of_csInf_lt hne hlt_sInf
  have h1 := hC x y
  have h2 := (lt_div_iff₀ hnorm_pos).mp hClt
  linarith only [h1, h2]

theorem holderSeminorm_le {α : ℝ} {f : ℤ_[2] → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x y : ℤ_[2], |f x - f y| ≤ C * ‖x - y‖ ^ α) :
    holderSeminorm α f ≤ C :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hC0, hC⟩

/-- **Theorem 4.2 (`holderSeminorm_ruelleL_iter_le`) — Exact `2^{-α}` Contraction of `L_T` on `C^α(ℤ_[2])`**:
For EVERY `0 < α ≤ 1`, EVERY `IsHolder α f`, and EVERY `k : ℕ`:
`IsHolder α (ruelleL^[k] f)` AND `holderSeminorm α (ruelleL^[k] f) ≤ 2^(-α * k) * holderSeminorm α f`! -/
theorem holderSeminorm_ruelleL_le {α : ℝ} (_hα0 : 0 < α) {f : ℤ_[2] → ℝ} (hf : IsHolder α f) :
    IsHolder α (ruelleL f) ∧
    holderSeminorm α (ruelleL f) ≤ (2 : ℝ) ^ (-α) * holderSeminorm α f := by
  have hC0 : 0 ≤ (2 : ℝ) ^ (-α) * holderSeminorm α f :=
    mul_nonneg (by positivity) (holderSeminorm_nonneg α f)
  have hbd : ∀ x y : ℤ_[2], |ruelleL f x - ruelleL f y| ≤ ((2 : ℝ) ^ (-α) * holderSeminorm α f) * ‖x - y‖ ^ α := by
    intro x y
    have h0 := holderSeminorm_spec hf (psi0 x) (psi0 y)
    have h1 := holderSeminorm_spec hf (psi1 x) (psi1 y)
    rw [psi0_psi1_similitude_and_sections.1 x y] at h0
    rw [psi0_psi1_similitude_and_sections.2.1 x y] at h1
    have hpow : ((1 / 2 : ℝ) * ‖x - y‖) ^ α = (2 : ℝ) ^ (-α) * ‖x - y‖ ^ α := by
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hpow] at h0 h1
    unfold ruelleL
    calc |(f (psi0 x) + f (psi1 x)) / 2 - (f (psi0 y) + f (psi1 y)) / 2|
        = |((f (psi0 x) - f (psi0 y)) + (f (psi1 x) - f (psi1 y))) / 2| := by congr 1; ring
      _ = |(f (psi0 x) - f (psi0 y)) + (f (psi1 x) - f (psi1 y))| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ (|f (psi0 x) - f (psi0 y)| + |f (psi1 x) - f (psi1 y)|) / 2 :=
          div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
      _ ≤ (holderSeminorm α f * ((2 : ℝ) ^ (-α) * ‖x - y‖ ^ α) +
            holderSeminorm α f * ((2 : ℝ) ^ (-α) * ‖x - y‖ ^ α)) / 2 := by linarith only [h0, h1]
      _ = ((2 : ℝ) ^ (-α) * holderSeminorm α f) * ‖x - y‖ ^ α := by ring
  exact ⟨⟨_, hC0, hbd⟩, holderSeminorm_le hC0 hbd⟩

theorem holderSeminorm_ruelleL_iter_le {α : ℝ} (hα0 : 0 < α) {f : ℤ_[2] → ℝ} (hf : IsHolder α f) (k : ℕ) :
    IsHolder α (ruelleL^[k] f) ∧
    holderSeminorm α (ruelleL^[k] f) ≤ (2 : ℝ) ^ (-α * (k : ℝ)) * holderSeminorm α f := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hH, hle⟩ := holderSeminorm_ruelleL_le hα0 ih.1
    refine ⟨hH, le_trans hle ?_⟩
    calc (2 : ℝ) ^ (-α) * holderSeminorm α (ruelleL^[k] f)
        ≤ (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α * (k : ℝ)) * holderSeminorm α f) :=
          mul_le_mul_of_nonneg_left ih.2 (by positivity)
      _ = (2 : ℝ) ^ (-α * ((k + 1 : ℕ) : ℝ)) * holderSeminorm α f := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; push_cast; ring

/-- Finite-prefix sum for the sharp `2^{-α}` eigenfunction of `L_T` (no infinite-series API). -/
noncomputable def ruelleEigenPrefix (α : ℝ) (N : ℕ) (z : ℤ_[2]) : ℝ :=
  (∑ j ∈ Finset.range N, (collatzBit2 z j : ℝ) * (2 : ℝ) ^ (-α * (j : ℝ))) -
    1 / (2 * (1 - (2 : ℝ) ^ (-α)))

/-- Sharp `2^{-α}` eigenfunction `g_α(z) = lim_{N → ∞} ruelleEigenPrefix α N z` on `ℤ_[2]`. -/
noncomputable def ruelleEigenfn (α : ℝ) (z : ℤ_[2]) : ℝ :=
  Filter.atTop.limUnder (fun N => ruelleEigenPrefix α N z)

/-- **Theorem 4.3 (`ruelleEigenfn_exact_eigenvalue_and_holder`) —
Sharpness of the `2^{-α}` Spectral Gap (`L_T g_α = 2^{-α} g_α`, `|g_α|_{C^α} = 1 / (1 - 2^{-α}) > 1`)**:
For EVERY `α > 0`:
1. `IsHolder α (ruelleEigenfn α)` with exact seminorm `holderSeminorm α (ruelleEigenfn α) = 1 / (1 - 2^(-α)) > 1`;
2. Exact eigenfunction equation: `∀ z : ℤ_[2], ruelleL (ruelleEigenfn α) z = 2^(-α) * ruelleEigenfn α z`! -/
theorem ruelleEigenfn_exact_eigenvalue_and_holder {α : ℝ} (hα0 : 0 < α) :
    IsHolder α (ruelleEigenfn α) ∧
    holderSeminorm α (ruelleEigenfn α) = 1 / (1 - (2 : ℝ) ^ (-α)) ∧
    1 < holderSeminorm α (ruelleEigenfn α) ∧
    (∀ z : ℤ_[2], ruelleL (ruelleEigenfn α) z = (2 : ℝ) ^ (-α) * ruelleEigenfn α z) := by
  set q : ℝ := (2 : ℝ) ^ (-α)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]; rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h1mq_pos : 0 < 1 - q := by linarith
  have hq_pow : ∀ j : ℕ, (2 : ℝ) ^ (-α * (j : ℝ)) = q ^ j := fun j => by
    dsimp only [q]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  -- 1. Uniform geometric tail bound & convergence `ruelleEigenPrefix α N z → ruelleEigenfn α z`:
  have htail_le : ∀ (z : ℤ_[2]) (M N : ℕ), M ≤ N →
      |ruelleEigenPrefix α N z - ruelleEigenPrefix α M z| ≤ q ^ M / (1 - q) := by
    intro z M N hMN
    unfold ruelleEigenPrefix
    obtain ⟨k, rfl⟩ : ∃ k, N = M + k := ⟨N - M, by omega⟩
    rw [sub_sub_sub_cancel_right, Finset.sum_range_add, add_sub_cancel_left]
    have hnn : ∀ j ∈ Finset.range k, 0 ≤ (collatzBit2 z (M + j) : ℝ) * (2 : ℝ) ^ (-α * ((M + j : ℕ) : ℝ)) :=
      fun _ _ => by positivity
    rw [abs_of_nonneg (Finset.sum_nonneg hnn)]
    calc ∑ j ∈ Finset.range k, (collatzBit2 z (M + j) : ℝ) * (2 : ℝ) ^ (-α * ((M + j : ℕ) : ℝ))
        ≤ ∑ j ∈ Finset.range k, q ^ M * q ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hq_pow (M + j), pow_add]
          have hb : (collatzBit2 z (M + j) : ℝ) ≤ 1 := by exact_mod_cast collatzBit2_le_one z (M + j)
          nlinarith only [hb, show (0 : ℝ) ≤ q ^ M * q ^ j by positivity]
      _ = q ^ M * ∑ j ∈ Finset.range k, q ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ q ^ M / (1 - q) := by
          have hg := geom_sum_mul q k
          have hsum_le : ∑ j ∈ Finset.range k, q ^ j ≤ 1 / (1 - q) := by
            rw [le_div_iff₀ h1mq_pos]
            have hqn : 0 ≤ q ^ k := by positivity
            linarith only [hg, hqn]
          calc q ^ M * ∑ j ∈ Finset.range k, q ^ j ≤ q ^ M * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
            _ = q ^ M / (1 - q) := by ring
  have htend : ∀ z : ℤ_[2], Filter.Tendsto (fun N => ruelleEigenPrefix α N z) Filter.atTop (nhds (ruelleEigenfn α z)) := by
    intro z
    apply CauchySeq.tendsto_limUnder
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim0 : Filter.Tendsto (fun M : ℕ => q ^ M / (1 - q)) Filter.atTop (nhds 0) := by
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).div_const (1 - q)
      rwa [zero_div] at h
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim0) ε hε
    refine ⟨N₀, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hbd0 := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd0
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]
      exact lt_of_le_of_lt (le_trans (htail_le z m n hmn) (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq_pos.le hq_lt1.le hm) h1mq_pos.le)) hbd0
    · exact lt_of_le_of_lt (le_trans (htail_le z n m hnm) (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hq_pos.le hq_lt1.le hn) h1mq_pos.le)) hbd0
  -- 2. Exact finite-`N` eigenfunction recurrence `ruelleL (ruelleEigenPrefix α (N + 1)) z = q * ruelleEigenPrefix α N z`!
  have hstep_rec : ∀ (N : ℕ) (z : ℤ_[2]),
      ruelleL (ruelleEigenPrefix α (N + 1)) z = q * ruelleEigenPrefix α N z := by
    intro N z
    have hbit_psi0_0 : collatzBit2 (psi0 z) 0 = 0 := by
      unfold collatzBit2; simp only [Function.iterate_zero, id_eq, psi0_psi1_similitude_and_sections.2.2.1 z |>.2, ↓reduceIte]
    have hbit_psi1_0 : collatzBit2 (psi1 z) 0 = 1 := by
      unfold collatzBit2; simp only [Function.iterate_zero, id_eq, psi0_psi1_similitude_and_sections.2.2.2 z |>.2, ↓reduceIte]
    have hbit_psi0_s : ∀ j : ℕ, collatzBit2 (psi0 z) (j + 1) = collatzBit2 z j := fun j => by
      unfold collatzBit2; rw [Function.iterate_succ_apply, (psi0_psi1_similitude_and_sections.2.2.1 z).1]
    have hbit_psi1_s : ∀ j : ℕ, collatzBit2 (psi1 z) (j + 1) = collatzBit2 z j := fun j => by
      unfold collatzBit2; rw [Function.iterate_succ_apply, (psi0_psi1_similitude_and_sections.2.2.2 z).1]
    unfold ruelleL ruelleEigenPrefix
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hbit_psi0_0, hbit_psi1_0]
    simp_rw [hbit_psi0_s, hbit_psi1_s]
    have hpow_s : ∀ j : ℕ, (2 : ℝ) ^ (-α * ((j + 1 : ℕ) : ℝ)) = q * (2 : ℝ) ^ (-α * (j : ℝ)) := fun j => by
      rw [hq_pow (j + 1), hq_pow j, pow_succ']
    simp_rw [hpow_s, ← mul_assoc]
    have hsum_fac : ∑ j ∈ Finset.range N, (collatzBit2 z j : ℝ) * q * (2 : ℝ) ^ (-α * (j : ℝ)) =
        q * ∑ j ∈ Finset.range N, (collatzBit2 z j : ℝ) * (2 : ℝ) ^ (-α * (j : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_fac]
    have h0 : ((0 : ℕ) : ℝ) * (2 : ℝ) ^ (-α * ((0 : ℕ) : ℝ)) = 0 := by simp
    have h1 : ((1 : ℕ) : ℝ) * (2 : ℝ) ^ (-α * ((0 : ℕ) : ℝ)) = 1 := by simp
    rw [h0, h1]
    change (q * ∑ j ∈ Finset.range N, (collatzBit2 z j : ℝ) * (2 : ℝ) ^ (-α * (j : ℝ)) + 0 - 1 / (2 * (1 - q)) +
        (q * ∑ j ∈ Finset.range N, (collatzBit2 z j : ℝ) * (2 : ℝ) ^ (-α * (j : ℝ)) + 1 - 1 / (2 * (1 - q)))) / 2 =
      q * ((∑ j ∈ Finset.range N, (collatzBit2 z j : ℝ) * (2 : ℝ) ^ (-α * (j : ℝ))) - 1 / (2 * (1 - q)))
    field_simp [h1mq_pos.ne']; ring
  have heig : ∀ z : ℤ_[2], ruelleL (ruelleEigenfn α) z = q * ruelleEigenfn α z := by
    intro z
    have hL : Filter.Tendsto (fun N => ruelleL (ruelleEigenPrefix α (N + 1)) z) Filter.atTop
        (nhds (ruelleL (ruelleEigenfn α) z)) := by
      unfold ruelleL
      exact (((htend (psi0 z)).comp (Filter.tendsto_add_atTop_nat 1)).add
        ((htend (psi1 z)).comp (Filter.tendsto_add_atTop_nat 1))).div_const 2
    have hR : Filter.Tendsto (fun N => q * ruelleEigenPrefix α N z) Filter.atTop
        (nhds (q * ruelleEigenfn α z)) :=
      (tendsto_const_nhds (x := q)).mul (htend z)
    exact tendsto_nhds_unique hL (hR.congr fun N => (hstep_rec N z).symm)
  -- 3. Hölder upper bound `|g_α(x) - g_α(y)| ≤ (1 / (1 - q)) * ‖x - y‖^α`:
  have hholder_bd : ∀ x y : ℤ_[2], |ruelleEigenfn α x - ruelleEigenfn α y| ≤ (1 / (1 - q)) * ‖x - y‖ ^ α := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp; positivity
    · set m := (x - y).valuation
      have hspec := PadicInt.unitCoeff_spec (sub_ne_zero.mpr hxy)
      have hnorm : ‖x - y‖ = (1 / 2 : ℝ) ^ m := by
        have hu1 : ‖(PadicInt.unitCoeff (sub_ne_zero.mpr hxy) : ℤ_[2])‖ = 1 :=
          PadicInt.isUnit_iff.mp (PadicInt.unitCoeff (sub_ne_zero.mpr hxy)).isUnit
        rw [hspec, norm_mul, hu1, one_mul, norm_pow, PadicInt.norm_p, Nat.cast_ofNat, one_div]
      have hpow_norm : ‖x - y‖ ^ α = q ^ m := by
        rw [hnorm, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), ← hq_pow m]
        congr 1; ring
      have hdvd : (2 : ℤ_[2]) ^ m ∣ (x - y) :=
        ⟨PadicInt.unitCoeff (sub_ne_zero.mpr hxy), by rw [mul_comm]; exact hspec⟩
      have hbits_eq : ∀ j : ℕ, j < m → collatzBit2 x j = collatzBit2 y j := by
        intro j hj
        have hstep : ∀ t : ℕ, t ≤ m → (2 : ℤ_[2]) ^ (m - t) ∣ (compStep2^[t] x - compStep2^[t] y) := by
          intro t ht; induction t with
          | zero => simpa using hdvd
          | succ t ih =>
            have hprev := ih (by omega)
            have h2dvd_diff : (2 : ℤ_[2]) ∣ (compStep2^[t] x - compStep2^[t] y) :=
              dvd_trans ⟨(2 : ℤ_[2]) ^ (m - t - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩ hprev
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
            by_cases hx : (2 : ℤ_[2]) ∣ compStep2^[t] x
            · have hy : (2 : ℤ_[2]) ∣ compStep2^[t] y := by
                have := dvd_sub hx h2dvd_diff
                rwa [sub_sub_cancel] at this
              have hmul : 2 * (compStep2 (compStep2^[t] x) - compStep2 (compStep2^[t] y)) =
                  compStep2^[t] x - compStep2^[t] y := by
                rw [mul_sub, two_mul_compStep2_even hx, two_mul_compStep2_even hy]
              obtain ⟨u, hu⟩ := hprev
              have h2eq : 2 * (compStep2 (compStep2^[t] x) - compStep2 (compStep2^[t] y)) =
                  2 * ((2 : ℤ_[2]) ^ (m - (t + 1)) * u) := by
                rw [hmul, hu, ← mul_assoc, ← pow_succ', show m - (t + 1) + 1 = m - t by omega]
              exact ⟨u, mul_left_cancel₀ two_ne_zero_padic h2eq⟩
            · have hy : ¬ (2 : ℤ_[2]) ∣ compStep2^[t] y := fun hy => hx (by
                have := dvd_add h2dvd_diff hy; rwa [sub_add_cancel] at this)
              have hmul : 2 * (compStep2 (compStep2^[t] x) - compStep2 (compStep2^[t] y)) =
                  3 * (compStep2^[t] x - compStep2^[t] y) := by
                rw [mul_sub, two_mul_compStep2_odd hx, two_mul_compStep2_odd hy]; ring
              obtain ⟨u, hu⟩ := hprev
              have h2eq : 2 * (compStep2 (compStep2^[t] x) - compStep2 (compStep2^[t] y)) =
                  2 * ((2 : ℤ_[2]) ^ (m - (t + 1)) * (3 * u)) := by
                rw [hmul, hu]; have : (2 : ℤ_[2]) ^ (m - t) = 2 * (2 : ℤ_[2]) ^ (m - (t + 1)) := by
                  rw [← pow_succ', show m - (t + 1) + 1 = m - t by omega]
                rw [this]; ring
              exact ⟨3 * u, mul_left_cancel₀ two_ne_zero_padic h2eq⟩
        have h2diff : (2 : ℤ_[2]) ∣ (compStep2^[j] x - compStep2^[j] y) :=
          dvd_trans ⟨(2 : ℤ_[2]) ^ (m - j - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩ (hstep j hj.le)
        unfold collatzBit2
        by_cases hx : (2 : ℤ_[2]) ∣ compStep2^[j] x
        · have hy : (2 : ℤ_[2]) ∣ compStep2^[j] y := by have := dvd_sub hx h2diff; rwa [sub_sub_cancel] at this
          simp only [hx, hy, ↓reduceIte]
        · have hy : ¬ (2 : ℤ_[2]) ∣ compStep2^[j] y := fun hy => hx (by have := dvd_add h2diff hy; rwa [sub_add_cancel] at this)
          simp only [hx, hy, ↓reduceIte]
      have hfin_bd : ∀ N : ℕ, m ≤ N → |ruelleEigenPrefix α N x - ruelleEigenPrefix α N y| ≤ q ^ m / (1 - q) := by
        intro N hN
        obtain ⟨k, rfl⟩ : ∃ k, N = m + k := ⟨N - m, by omega⟩
        unfold ruelleEigenPrefix
        rw [sub_sub_sub_cancel_right, Finset.sum_range_add, Finset.sum_range_add]
        have hpre : ∑ j ∈ Finset.range m, (collatzBit2 x j : ℝ) * (2 : ℝ) ^ (-α * (j : ℝ)) =
            ∑ j ∈ Finset.range m, (collatzBit2 y j : ℝ) * (2 : ℝ) ^ (-α * (j : ℝ)) :=
          Finset.sum_congr rfl fun j hj => by rw [hbits_eq j (Finset.mem_range.mp hj)]
        rw [hpre, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc |∑ j ∈ Finset.range k, ((collatzBit2 x (m + j) : ℝ) * (2 : ℝ) ^ (-α * ((m + j : ℕ) : ℝ)) -
              (collatzBit2 y (m + j) : ℝ) * (2 : ℝ) ^ (-α * ((m + j : ℕ) : ℝ)))|
            ≤ ∑ j ∈ Finset.range k, |(collatzBit2 x (m + j) : ℝ) * (2 : ℝ) ^ (-α * ((m + j : ℕ) : ℝ)) -
              (collatzBit2 y (m + j) : ℝ) * (2 : ℝ) ^ (-α * ((m + j : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range k, q ^ m * q ^ j := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [← sub_mul, abs_mul, hq_pow (m + j), pow_add, abs_of_nonneg (show 0 ≤ q ^ m * q ^ j by positivity)]
              have hx1 : (collatzBit2 x (m + j) : ℝ) ≤ 1 := by exact_mod_cast collatzBit2_le_one x (m + j)
              have hy1 : (collatzBit2 y (m + j) : ℝ) ≤ 1 := by exact_mod_cast collatzBit2_le_one y (m + j)
              have hx0 : (0 : ℝ) ≤ (collatzBit2 x (m + j) : ℝ) := Nat.cast_nonneg _
              have hy0 : (0 : ℝ) ≤ (collatzBit2 y (m + j) : ℝ) := Nat.cast_nonneg _
              have habs : |(collatzBit2 x (m + j) : ℝ) - (collatzBit2 y (m + j) : ℝ)| ≤ 1 :=
                abs_le.mpr ⟨by linarith only [hy1, hx0], by linarith only [hx1, hy0]⟩
              nlinarith only [habs, show (0 : ℝ) ≤ q ^ m * q ^ j by positivity]
          _ = q ^ m * ∑ j ∈ Finset.range k, q ^ j := (Finset.mul_sum _ _ _).symm
          _ ≤ q ^ m / (1 - q) := by
              have hg := geom_sum_mul q k
              have hsum_le : ∑ j ∈ Finset.range k, q ^ j ≤ 1 / (1 - q) := by
                rw [le_div_iff₀ h1mq_pos]
                have hqn : 0 ≤ q ^ k := by positivity
                linarith only [hg, hqn]
              calc q ^ m * ∑ j ∈ Finset.range k, q ^ j ≤ q ^ m * (1 / (1 - q)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
                _ = q ^ m / (1 - q) := by ring
      have hlim_diff : Filter.Tendsto (fun N => |ruelleEigenPrefix α N x - ruelleEigenPrefix α N y|)
          Filter.atTop (nhds |ruelleEigenfn α x - ruelleEigenfn α y|) :=
        ((htend x).sub (htend y)).abs
      have hlim_le : |ruelleEigenfn α x - ruelleEigenfn α y| ≤ q ^ m / (1 - q) :=
        le_of_tendsto hlim_diff (Filter.eventually_atTop.mpr ⟨m, hfin_bd⟩)
      rw [hpow_norm]; linarith only [hlim_le, show (1 / (1 - q)) * q ^ m = q ^ m / (1 - q) by ring]
  have hH : IsHolder α (ruelleEigenfn α) := ⟨1 / (1 - q), by positivity, hholder_bd⟩
  -- 4. Exact lower bound on `holderSeminorm α (ruelleEigenfn α)` via `x = -1, y = 0` (`‖-1 - 0‖ = 1`)!
  have hbit0 : ∀ j : ℕ, collatzBit2 (0 : ℤ_[2]) j = 0 := by
    have hcomp0 : compStep2 (0 : ℤ_[2]) = 0 :=
      (mul_eq_zero.mp (two_mul_compStep2_even (dvd_zero (2 : ℤ_[2])))).resolve_left two_ne_zero_padic
    have hiter0 : ∀ j : ℕ, compStep2^[j] (0 : ℤ_[2]) = 0 := fun j => by
      induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply', ih, hcomp0]
    intro j; unfold collatzBit2; rw [hiter0 j]; simp
  have hbit_neg1 : ∀ j : ℕ, collatzBit2 (-1 : ℤ_[2]) j = 1 := by
    have hodd_neg1 : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := fun h => not_two_dvd_unit_padic (-1 : ℤ_[2]ˣ) h
    have hcomp_neg1 : compStep2 (-1 : ℤ_[2]) = -1 := by
      have hmul := two_mul_compStep2_odd hodd_neg1
      have hrhs : 3 * (-1 : ℤ_[2]) + 1 = 2 * (-1 : ℤ_[2]) := by ring
      rw [hrhs] at hmul; exact mul_left_cancel₀ two_ne_zero_padic hmul
    have hiter_neg1 : ∀ j : ℕ, compStep2^[j] (-1 : ℤ_[2]) = -1 := fun j => by
      induction j with | zero => rfl | succ j ih => rw [Function.iterate_succ_apply', ih, hcomp_neg1]
    intro j; unfold collatzBit2; rw [hiter_neg1 j]; simp only [hodd_neg1, ↓reduceIte]
  have hdiff_neg1_0 : ruelleEigenfn α (-1 : ℤ_[2]) - ruelleEigenfn α (0 : ℤ_[2]) = 1 / (1 - q) := by
    have hlim_sub : Filter.Tendsto (fun N => ruelleEigenPrefix α N (-1 : ℤ_[2]) - ruelleEigenPrefix α N (0 : ℤ_[2]))
        Filter.atTop (nhds (ruelleEigenfn α (-1 : ℤ_[2]) - ruelleEigenfn α (0 : ℤ_[2]))) :=
      (htend (-1)).sub (htend 0)
    have hlim_geom : Filter.Tendsto (fun N => (1 - q ^ N) / (1 - q)) Filter.atTop (nhds (1 / (1 - q))) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1)).div_const (1 - q)
      rwa [sub_zero] at h
    have hcongr : ∀ N : ℕ, ruelleEigenPrefix α N (-1 : ℤ_[2]) - ruelleEigenPrefix α N (0 : ℤ_[2]) =
        (1 - q ^ N) / (1 - q) := fun N => by
      unfold ruelleEigenPrefix
      simp_rw [hbit_neg1, hbit0, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, Finset.sum_const_zero, hq_pow]
      have hg := geom_sum_mul q N
      field_simp [h1mq_pos.ne']; linarith only [hg]
    exact tendsto_nhds_unique hlim_sub (hlim_geom.congr fun N => (hcongr N).symm)
  have hsemi_eq : holderSeminorm α (ruelleEigenfn α) = 1 / (1 - q) := by
    apply le_antisymm (holderSeminorm_le (by positivity) hholder_bd)
    have hspec := holderSeminorm_spec hH (-1 : ℤ_[2]) (0 : ℤ_[2])
    rw [hdiff_neg1_0, abs_of_pos (by positivity), sub_zero, norm_neg, norm_one, Real.one_rpow, mul_one] at hspec
    exact hspec
  have hgt1 : 1 < holderSeminorm α (ruelleEigenfn α) := by
    rw [hsemi_eq, one_lt_div h1mq_pos]; linarith
  exact ⟨hH, hsemi_eq, hgt1, heig⟩

/-- Exact `k`-step inverse-branch pullback `ψ_w(z)` along a binary word `w : Fin k → Bool`. -/
noncomputable def psiWord : {k : ℕ} → (Fin k → Bool) → ℤ_[2] → ℤ_[2]
  | 0, _, z => z
  | _ + 1, w, z => (if w 0 then psi1 else psi0) (psiWord (fun j => w j.succ) z)

/-- Pure-`Finset` depth-`N` Haar cylinder average on `ℤ_[2]`. -/
noncomputable def haarAvg (N : ℕ) (f : ℤ_[2] → ℝ) : ℝ :=
  (1 / (2 : ℝ) ^ N) * ∑ w : Fin N → Bool, f (psiWord w 0)

private theorem compStep2_iter_psiWord : ∀ (k : ℕ) (w : Fin k → Bool) (z : ℤ_[2]),
    compStep2^[k] (psiWord w z) = z
  | 0, _, _ => rfl
  | k + 1, w, z => by
    rw [Function.iterate_succ_apply]
    unfold psiWord
    cases w 0
    · simp only [Bool.false_eq_true, ↓reduceIte, (psi0_psi1_similitude_and_sections.2.2.1 _).1]
      exact compStep2_iter_psiWord k _ z
    · simp only [↓reduceIte, (psi0_psi1_similitude_and_sections.2.2.2 _).1]
      exact compStep2_iter_psiWord k _ z

private theorem ruelleL_iter_eq_sum_psiWord : ∀ (k : ℕ) (f : ℤ_[2] → ℝ) (z : ℤ_[2]),
    (ruelleL^[k] f) z = (1 / (2 : ℝ) ^ k) * ∑ w : Fin k → Bool, f (psiWord w z)
  | 0, f, z => by simp [psiWord]
  | k + 1, f, z => by
    rw [Function.iterate_succ_apply, ruelleL_iter_eq_sum_psiWord k (ruelleL f) z]
    simp only [ruelleL]
    have hsplit : ∑ u : Fin k → Bool, (f (psi0 (psiWord u z)) + f (psi1 (psiWord u z))) / 2 =
        (1 / 2 : ℝ) * ∑ p : Bool × (Fin k → Bool), f ((if p.1 then psi1 else psi0) (psiWord p.2 z)) := by
      rw [Fintype.sum_prod_type (γ := ℝ), Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hsplit]
    have hbij : ∑ p : Bool × (Fin k → Bool), f ((if p.1 then psi1 else psi0) (psiWord p.2 z)) =
        ∑ w : Fin (k + 1) → Bool, f (psiWord w z) := by
      refine Finset.sum_bij (fun p _ => Fin.cons (α := fun _ => Bool) p.1 p.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ _ p₂ _ hEq
        refine Prod.ext ?_ ?_
        · have h0 := congrFun hEq 0; simpa using h0
        · funext j; have hj := congrFun hEq j.succ; simpa using hj
      · intro w _
        refine ⟨(w 0, fun j => w j.succ), Finset.mem_univ _, ?_⟩
        funext i; refine Fin.cases ?_ ?_ i <;> simp
      · intro p _
        change f ((if p.1 then psi1 else psi0) (psiWord p.2 z)) =
          f ((if Fin.cons (α := fun _ => Bool) p.1 p.2 0 then psi1 else psi0)
            (psiWord (fun j => Fin.cons (α := fun _ => Bool) p.1 p.2 j.succ) z))
        simp
    rw [hbij, pow_succ]; ring

private theorem psiWord_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin n₁ → Bool) (z : ℤ_[2]) :
    psiWord u z = psiWord (fun j : Fin n₂ => u ⟨j.val, h ▸ j.isLt⟩) z := by
  subst h; rfl

/-- **Theorem 4.4 (`haarAvg_ruelleL_adjoint` & `haarAvg_decay_of_correlations`) —
Pure-`Finset` Adjoint Identity & Exact `2^{-α k}` Exponential Decay of Correlations (`[CA4]`)**:
For EVERY `m, k : ℕ`, EVERY `α > 0`, and EVERY `IsHolder α f`, `IsHolder α g`:
1. Exact Adjoint Identity:
   `haarAvg (k + m) (fun z => f (compStep2^[k] z) * g z) = haarAvg m (fun y => f y * (ruelleL^[k] g) y)`;
2. Exact Haar Invariance:
   `haarAvg (k + m) g = haarAvg m (ruelleL^[k] g)`;
3. Exact Exponential Decay of Correlations:
   `|haarAvg (k + m) (fun z => (f (compStep2^[k] z) - haarAvg m f) * (g z - haarAvg (k + m) g))| ≤ 2^(-α * k) * holderSeminorm α f * holderSeminorm α g`! -/
theorem haarAvg_ruelleL_adjoint (k m : ℕ) (f g : ℤ_[2] → ℝ) :
    haarAvg (k + m) (fun z => f (compStep2^[k] z) * g z) =
      haarAvg m (fun y => f y * (ruelleL^[k] g) y) := by
  let joinWord : ∀ {r : ℕ}, (Fin r → Bool) → (Fin m → Bool) → (Fin (r + m) → Bool) := fun {r} w₁ w₂ t =>
    if h : t.val < r then w₁ ⟨t.val, h⟩ else w₂ ⟨t.val - r, by have := t.isLt; omega⟩
  have hpsi_join : ∀ (r : ℕ) (w₁ : Fin r → Bool) (w₂ : Fin m → Bool) (z : ℤ_[2]),
      psiWord (joinWord w₁ w₂) z = psiWord w₁ (psiWord w₂ z) := by
    intro r
    induction r with
    | zero =>
      intro w₁ w₂ z
      rw [psiWord_cast (zero_add m)]
      exact congrArg (fun f : Fin m → Bool => psiWord f z) (by funext j; simp [joinWord])
    | succ r ih =>
      intro w₁ w₂ z
      rw [psiWord_cast (Nat.succ_add r m)]
      change (if joinWord w₁ w₂ ⟨0, by omega⟩ then psi1 else psi0)
          (psiWord (fun j : Fin (r + m) => joinWord w₁ w₂ ⟨j.val + 1, by have := j.isLt; omega⟩) z) =
        (if w₁ 0 then psi1 else psi0) (psiWord (fun j => w₁ j.succ) (psiWord w₂ z))
      have h0 : joinWord w₁ w₂ ⟨0, by omega⟩ = w₁ 0 := by simp [joinWord]
      have htail : (fun j : Fin (r + m) => joinWord w₁ w₂ ⟨j.val + 1, by have := j.isLt; omega⟩) =
          joinWord (fun j => w₁ j.succ) w₂ := by
        funext j; dsimp only [joinWord]
        by_cases hj : j.val < r
        · have hj1 : j.val + 1 < r + 1 := by omega
          simp only [hj, hj1, ↓reduceDIte]; rfl
        · have hj1 : ¬ (j.val + 1 < r + 1) := by omega
          simp only [hj, hj1, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
      rw [h0, htail]
      exact congrArg (if w₁ 0 then psi1 else psi0) (ih (fun j => w₁ j.succ) w₂ z)
  unfold haarAvg
  have hbij : ∑ u : Fin (k + m) → Bool, f (compStep2^[k] (psiWord u 0)) * g (psiWord u 0) =
      ∑ p : (Fin k → Bool) × (Fin m → Bool), f (psiWord p.2 0) * g (psiWord p.1 (psiWord p.2 0)) := by
    refine Finset.sum_bij (fun u _ => (fun i : Fin k => u ⟨i.val, by omega⟩, fun j : Fin m => u ⟨k + j.val, by omega⟩))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro u₁ _ u₂ _ hEq
      have h1 := congrArg Prod.fst hEq
      have h2 := congrArg Prod.snd hEq
      funext t
      by_cases ht : t.val < k
      · exact congrFun h1 ⟨t.val, ht⟩
      · have h := congrFun h2 ⟨t.val - k, by have := t.isLt; omega⟩
        dsimp only at h
        have hfin : (⟨k + (t.val - k), by have := t.isLt; omega⟩ : Fin (k + m)) = t :=
          Fin.ext (by dsimp; omega)
        rwa [hfin] at h
    · intro p _
      refine ⟨joinWord p.1 p.2, Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ ?_
      · funext i; simp [joinWord, i.isLt]
      · funext j; dsimp only [joinWord]
        have hnot : ¬ (k + j.val < k) := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (by dsimp; omega))
    · intro u _
      let w₁ : Fin k → Bool := fun i => u ⟨i.val, by omega⟩
      let w₂ : Fin m → Bool := fun j => u ⟨k + j.val, by omega⟩
      have hu_eq : u = joinWord w₁ w₂ := by
        funext t; dsimp only [joinWord, w₁, w₂]
        by_cases ht : t.val < k
        · simp [ht]
        · simp only [ht, ↓reduceDIte]; exact congrArg u (Fin.ext (by dsimp; omega))
      have hpsi_u : psiWord u 0 = psiWord w₁ (psiWord w₂ 0) := by
        rw [hu_eq]
        exact hpsi_join k w₁ w₂ 0
      change f (compStep2^[k] (psiWord u 0)) * g (psiWord u 0) = f (psiWord w₂ 0) * g (psiWord w₁ (psiWord w₂ 0))
      rw [hpsi_u, compStep2_iter_psiWord]
  rw [hbij, Fintype.sum_prod_type_right (γ := ℝ)]
  simp_rw [ruelleL_iter_eq_sum_psiWord k g, pow_add]
  have hrew : ∑ w₂ : Fin m → Bool, f (psiWord w₂ 0) * ((1 / (2 : ℝ) ^ k) * ∑ w₁ : Fin k → Bool, g (psiWord w₁ (psiWord w₂ 0))) =
      (1 / (2 : ℝ) ^ k) * ∑ w₂ : Fin m → Bool, ∑ w₁ : Fin k → Bool, f (psiWord w₂ 0) * g (psiWord w₁ (psiWord w₂ 0)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w₂ _ => by rw [← Finset.mul_sum]; ring
  rw [hrew]; ring

theorem haarAvg_invariant (k m : ℕ) (g : ℤ_[2] → ℝ) :
    haarAvg (k + m) g = haarAvg m (ruelleL^[k] g) := by
  have h := haarAvg_ruelleL_adjoint k m (fun _ => 1) g
  simpa only [one_mul] using h

theorem haarAvg_decay_of_correlations {α : ℝ} (hα0 : 0 < α)
    {f g : ℤ_[2] → ℝ} (hf : IsHolder α f) (hg : IsHolder α g) (k m : ℕ) :
    |haarAvg (k + m) (fun z => (f (compStep2^[k] z) - haarAvg m f) * (g z - haarAvg (k + m) g))| ≤
      (2 : ℝ) ^ (-α * (k : ℝ)) * holderSeminorm α f * holderSeminorm α g := by
  have hsub_const : ∀ (c : ℝ) (h : ℤ_[2] → ℝ) (y : ℤ_[2]),
      (ruelleL^[k] (fun z => h z - c)) y = (ruelleL^[k] h) y - c := by
    intro c h y
    rw [ruelleL_iter_eq_sum_psiWord, ruelleL_iter_eq_sum_psiWord, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h2]
  have hosc : ∀ {h : ℤ_[2] → ℝ}, IsHolder α h → ∀ y : ℤ_[2],
      |h y - haarAvg m h| ≤ holderSeminorm α h := by
    intro h hh y
    unfold haarAvg
    have hrew : h y - (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Bool, h (psiWord w 0) =
        (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Bool, (h y - h (psiWord w 0)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2]
    rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ m)]
    calc (1 / (2 : ℝ) ^ m) * |∑ w : Fin m → Bool, (h y - h (psiWord w 0))|
        ≤ (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Bool, |h y - h (psiWord w 0)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _w : Fin m → Bool, holderSeminorm α h := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine Finset.sum_le_sum fun w _ => ?_
          have h1 := holderSeminorm_spec hh y (psiWord w 0)
          have hnorm1 : ‖y - psiWord w 0‖ ≤ 1 := PadicInt.norm_le_one _
          have hrpow1 : ‖y - psiWord w 0‖ ^ α ≤ 1 := Real.rpow_le_one (norm_nonneg _) hnorm1 hα0.le
          have hnn := holderSeminorm_nonneg α h
          nlinarith only [h1, hrpow1, hnn]
      _ = holderSeminorm α h := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp [h2]
  have hadj := haarAvg_ruelleL_adjoint k m (fun y => f y - haarAvg m f) (fun z => g z - haarAvg (k + m) g)
  rw [hadj]
  simp_rw [hsub_const, haarAvg_invariant k m g]
  obtain ⟨hLg_H, hLg_le⟩ := holderSeminorm_ruelleL_iter_le hα0 hg k
  unfold haarAvg
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 : ℝ) ^ m)]
  calc (1 / (2 : ℝ) ^ m) * |∑ w : Fin m → Bool, (f (psiWord w 0) - haarAvg m f) *
          ((ruelleL^[k] g) (psiWord w 0) - haarAvg m (ruelleL^[k] g))|
      ≤ (1 / (2 : ℝ) ^ m) * ∑ w : Fin m → Bool, |(f (psiWord w 0) - haarAvg m f) *
          ((ruelleL^[k] g) (psiWord w 0) - haarAvg m (ruelleL^[k] g))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (2 : ℝ) ^ m) * ∑ _w : Fin m → Bool, (holderSeminorm α f * holderSeminorm α (ruelleL^[k] g)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hosc hf _) (hosc hLg_H _) (abs_nonneg _) (holderSeminorm_nonneg α f)
    _ = holderSeminorm α f * holderSeminorm α (ruelleL^[k] g) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [h2]
    _ ≤ holderSeminorm α f * ((2 : ℝ) ^ (-α * (k : ℝ)) * holderSeminorm α g) :=
        mul_le_mul_of_nonneg_left hLg_le (holderSeminorm_nonneg α f)
    _ = (2 : ℝ) ^ (-α * (k : ℝ)) * holderSeminorm α f * holderSeminorm α g := by ring

end CycleMeanSixRegimeDiagramAndRuelleGap

/-! ## Part 5: Master Unconditional Capstone Theorem

Assembles all four pillars into a single unconditional capstone theorem:
1. **`[BX2]`**: Elementary ultrametric `2`-adic Hausdorff dimension of `E_α` (`= binEnt2 α`) and
   `S_β` (`= binEnt2 (1 / β)`), exact zero-drift coincidence in `(9499/10000, 9500/10000) < 1`,
   stars-and-bars Syracuse tuple count `C(S - 1, k - 1)`, and exact `2^{-(S + 1)}` cylinder geometry;
2. **`[BX3]`**: Unique root `lwAlphaStar ∈ (0, 1)` of `H_nat(a) = a log 3`, Lagarias–Weiss triple
   constants `(γ_LW^{(T)}, γ_LW^{(S)}, γ_LW^{(C)})` with certified rational brackets and entropy
   codimension identity, exact mod-`3` Markov BRW Perron–Frobenius collapse, and Biggins saddle;
3. **`[BX4]`**: Exact `ℚ ∩ ℤ_{(2)}` rational periodic orbits with parity and sign trichotomy,
   Witt-necklace Möbius formula and sign partition, Cramér–Stirling decay law `Θ(p^{-1/2} ρ_*^p)`
   for negative primitive cycles, and `Pos(p) / W(p) → 1`;
4. **`[CC4]` + `[CA4]`**: Exact generating function, total sum `p * 4^{p-1}`, slice duality,
   complete 6-regime asymptotic phase diagram of `periodicPointSliceMean` with explicit Hausdorff
   codimension bridge at `log 2 / log 3`, and exact `2`-adic Ruelle transfer operator spectral gap
   `2^{-α}` with sharp eigenfunction `g_α` and exponential decay of correlations. -/

section MasterCapstone

theorem two_adic_hausdorff_lagarias_weiss_and_cycle_means_master :
    -- Part 1 (`[BX2]`): 2-adic Hausdorff dimension of Collatz & Syracuse exceptional sets
    (∀ {α : ℝ}, 0 < α → α < 1 → hausdorffDim (collatzExceptionalSet α) = binEnt2 α) ∧
    (∀ {β : ℝ}, 1 < β → hausdorffDim (syracuseExceptionalSet β) = binEnt2 (1 / β)) ∧
    (hausdorffDim (collatzExceptionalSet (Real.log 2 / Real.log 3)) = binEnt2 (Real.log 2 / Real.log 3) ∧
     hausdorffDim (syracuseExceptionalSet (Real.log 3 / Real.log 2)) = binEnt2 (Real.log 2 / Real.log 3) ∧
     (9499 / 10000 : ℝ) < binEnt2 (Real.log 2 / Real.log 3) ∧
     binEnt2 (Real.log 2 / Real.log 3) < (9500 / 10000 : ℝ)) ∧
    ((∀ {k S : ℕ}, 1 ≤ k → k ≤ S →
        ((Finset.univ : Finset (Fin k → Fin S)).filter
          (fun v => ∑ i : Fin k, ((v i).val + 1) = S)).card = Nat.choose (S - 1) (k - 1)) ∧
     (∀ {k : ℕ} (v : Fin k → ℕ), (∀ i : Fin k, 1 ≤ v i) →
        ∃ r : ℕ,
          {z : ℤ_[2] | HasInfSyr z ∧ ∀ i : Fin k, syrVal2 (syrIter2 i.val z) = v i} =
          dyadicCyl (∑ i : Fin k, v i + 1) r ∩ {z : ℤ_[2] | HasInfSyr z})) ∧
    -- Part 2 (`[BX3]`): Lagarias-Weiss triple constants & BRW Biggins saddle collapse
    ((0 < lwAlphaStar ∧ lwAlphaStar < 1 ∧ binEntNat lwAlphaStar = lwAlphaStar * Real.log 3) ∧
     (gammaLW_T = 1 / ((1 - binEnt2 lwAlphaStar) * Real.log 2) ∧ gammaLW_C = gammaLW_T + gammaLW_S) ∧
     (((609089 / 1000000 : ℝ) < lwAlphaStar ∧ lwAlphaStar < (60909 / 100000 : ℝ)) ∧
      ((52097 / 1250 : ℝ) < gammaLW_T ∧ gammaLW_T < (416777 / 10000 : ℝ)) ∧
      ((126927 / 5000 : ℝ) < gammaLW_S ∧ gammaLW_S < (50771 / 2000 : ℝ)) ∧
      ((67063 / 1000 : ℝ) < gammaLW_C ∧ gammaLW_C < (670631 / 10000 : ℝ))) ∧
     (∀ θ lam : ℝ,
        (lam - brwMod3Entry θ 0 0) * (lam - brwMod3Entry θ 1 1) -
          brwMod3Entry θ 0 1 * brwMod3Entry θ 1 0 =
          (lam - brwPF θ) * (lam + (2 : ℝ) ^ θ) ∧
        (0 < (2 : ℝ) ^ θ ∧ 0 < brwPF θ) ∧
        (brwMod3Entry θ 0 0 * (2 : ℝ) ^ θ + brwMod3Entry θ 0 1 * brwPF θ = brwPF θ * (2 : ℝ) ^ θ ∧
         brwMod3Entry θ 1 0 * (2 : ℝ) ^ θ + brwMod3Entry θ 1 1 * brwPF θ = brwPF θ * brwPF θ)) ∧
     ((Real.log (brwPF brwThetaStar) - brwThetaStar / gammaLW_T = 0) ∧
      (∀ θ : ℝ, 0 ≤ Real.log (brwPF θ) - θ / gammaLW_T) ∧
      (∀ θ : ℝ, θ ≠ brwThetaStar → 0 < Real.log (brwPF θ) - θ / gammaLW_T))) ∧
    -- Part 3 (`[BX4]`): Witt-necklace rational periodic orbits & Cramer-Stirling decay
    ((∀ {p : ℕ} (hp : 1 ≤ p) (w : Fin p → Bool),
        (∀ t : ℕ, compStepQ^[t] (periodicRat w) = periodicRat (rotWord^[t] w)) ∧
        compStepQ^[p] (periodicRat w) = periodicRat w ∧
        (∀ t : ℕ, parityBitQ (compStepQ^[t] (periodicRat w)) = w ⟨t % p, Nat.mod_lt t hp⟩) ∧
        (periodicRat w = 0 ↔ wordOddCount w = 0) ∧
        (0 < periodicRat w ↔ 1 ≤ wordOddCount w ∧ 3 ^ wordOddCount w < 2 ^ p) ∧
        (periodicRat w < 0 ↔ 2 ^ p < 3 ^ wordOddCount w)) ∧
     (∀ {p : ℕ}, 1 ≤ p →
        ((p * wittNecklace p : ℕ) : ℤ) =
          ∑ d ∈ p.divisors, (ArithmeticFunction.moebius (p / d) : ℤ) * (2 : ℤ) ^ d) ∧
     (∀ {p : ℕ}, 1 ≤ p →
        zeroPrimCycles p = (if p = 1 then 1 else 0) ∧
        posPrimCycles p + zeroPrimCycles p + negPrimCycles p = wittNecklace p) ∧
     ((∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ p : ℕ, 3 ≤ p →
        c₁ * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p ≤ (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) ∧
        (negPrimCycles p : ℝ) / (wittNecklace p : ℝ) ≤ c₂ * (p : ℝ) ^ (-(1 / 2 : ℝ)) * cramerDecayBase ^ p) ∧
      Filter.Tendsto (fun p : ℕ => Real.log ((negPrimCycles p : ℝ) / (wittNecklace p : ℝ)) / (p : ℝ))
        Filter.atTop (nhds (Real.log cramerDecayBase)) ∧
      Filter.Tendsto (fun p : ℕ => (posPrimCycles p : ℝ) / (wittNecklace p : ℝ))
        Filter.atTop (nhds 1))) ∧
    -- Part 4A & 4B (`[CC4]`): Generating function, slice duality, & 6-regime asymptotic phase diagram
    ((∀ (a b : ℤ) (p : ℕ) (z : ℝ),
        (((a : ℝ) - 2) * z - 1) *
          ∑ w : Fin p → Bool, z ^ wordOddCount w * (cycleNumAB a b w : ℝ) =
        (b : ℝ) * z * ((1 + (a : ℝ) * z) ^ p - (2 + 2 * z) ^ p)) ∧
     (∀ {p : ℕ}, 1 ≤ p → ∑ w : Fin p → Bool, (cycleNumAB 3 1 w : ℝ) = (p : ℝ) * (4 : ℝ) ^ (p - 1)) ∧
     (∀ {p k : ℕ}, k ≤ p →
        (∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = k), (cycleNumAB 3 1 w : ℝ)) =
          ∑ j ∈ Finset.range k, (Nat.choose p j : ℝ) * ((2 : ℝ) ^ p - (3 : ℝ) ^ j) ∧
        (∑ w ∈ (Finset.univ : Finset (Fin p → Bool)).filter (fun w => wordOddCount w = k), (cycleNumAB 3 1 w : ℝ)) =
          ∑ j ∈ Finset.Icc k p, (Nat.choose p j : ℝ) * ((3 : ℝ) ^ j - (2 : ℝ) ^ p)) ∧
     (∀ {α : ℝ}, 0 < α → α < 1 / 2 → ∀ {k : ℕ → ℕ}, (∀ p, k p ≤ p) →
        Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α) →
        Filter.Tendsto (fun p : ℕ => periodicPointSliceMean p (k p)) Filter.atTop (nhds (α / (1 - 2 * α)))) ∧
     Filter.Tendsto (fun m : ℕ => periodicPointSliceMean (2 * m) m / Real.sqrt (Real.pi * ((2 * m : ℕ) : ℝ) / 8))
        Filter.atTop (nhds 1) ∧
     (∀ {α : ℝ}, 1 / 2 < α → α < Real.log 2 / Real.log 3 → ∀ {k : ℕ → ℕ}, (∀ p, k p ≤ p) →
        Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α) →
        Filter.Tendsto (fun p : ℕ => Real.log (periodicPointSliceMean p (k p)) / ((p : ℝ) * Real.log 2))
          Filter.atTop (nhds (1 - binEnt2 α)) ∧ 0 < 1 - binEnt2 α) ∧
     (1 - binEnt2 (Real.log 2 / Real.log 3) =
        1 - hausdorffDim (collatzExceptionalSet (Real.log 2 / Real.log 3)) ∧
      0 < 1 - binEnt2 (Real.log 2 / Real.log 3)) ∧
     (∀ {α : ℝ}, Real.log 2 / Real.log 3 < α → α < 3 / 4 → ∀ {k : ℕ → ℕ}, (∀ p, k p ≤ p) →
        Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α) →
        Filter.Tendsto (fun p : ℕ => Real.log (-periodicPointSliceMean p (k p)) / ((p : ℝ) * Real.log 2))
          Filter.atTop (nhds (2 - binEnt2 α - α * (Real.log 3 / Real.log 2))) ∧
        0 < 2 - binEnt2 α - α * (Real.log 3 / Real.log 2)) ∧
     Filter.Tendsto (fun m : ℕ => (-periodicPointSliceMean (4 * m) (3 * m)) / Real.sqrt (3 * Real.pi * ((4 * m : ℕ) : ℝ) / 32))
        Filter.atTop (nhds 1) ∧
     (∀ {p : ℕ}, 1 ≤ p → periodicPointSliceMean p p = -1) ∧
     (∀ {α : ℝ}, 3 / 4 < α → α ≤ 1 → ∀ {k : ℕ → ℕ}, (∀ p, k p ≤ p) →
        Filter.Tendsto (fun p : ℕ => (k p : ℝ) / (p : ℝ)) Filter.atTop (nhds α) →
        Filter.Tendsto (fun p : ℕ => periodicPointSliceMean p (k p)) Filter.atTop (nhds (-α / (4 * α - 3))))) ∧
    -- Part 4C (`[CA4]`): Exact 2-adic Ruelle transfer operator spectral gap & decay of correlations
    ((∀ {α : ℝ}, 0 < α → ∀ {f : ℤ_[2] → ℝ}, IsHolder α f → ∀ k : ℕ,
        IsHolder α (ruelleL^[k] f) ∧
        holderSeminorm α (ruelleL^[k] f) ≤ (2 : ℝ) ^ (-α * (k : ℝ)) * holderSeminorm α f) ∧
     (∀ {α : ℝ}, 0 < α →
        IsHolder α (ruelleEigenfn α) ∧
        holderSeminorm α (ruelleEigenfn α) = 1 / (1 - (2 : ℝ) ^ (-α)) ∧
        1 < holderSeminorm α (ruelleEigenfn α) ∧
        (∀ z : ℤ_[2], ruelleL (ruelleEigenfn α) z = (2 : ℝ) ^ (-α) * ruelleEigenfn α z)) ∧
     (∀ (k m : ℕ) (f g : ℤ_[2] → ℝ),
        haarAvg (k + m) (fun z => f (compStep2^[k] z) * g z) = haarAvg m (fun y => f y * (ruelleL^[k] g) y)) ∧
     (∀ {α : ℝ}, 0 < α → ∀ {f g : ℤ_[2] → ℝ}, IsHolder α f → IsHolder α g → ∀ k m : ℕ,
        |haarAvg (k + m) (fun z => (f (compStep2^[k] z) - haarAvg m f) * (g z - haarAvg (k + m) g))| ≤
          (2 : ℝ) ^ (-α * (k : ℝ)) * holderSeminorm α f * holderSeminorm α g)) :=
  ⟨fun {_α} h0 h1 => hausdorffDim_collatzExceptionalSet h0 h1,
   fun {_β} hβ => hausdorffDim_syracuseExceptionalSet hβ,
   hausdorffDim_zero_drift_coincidence,
   ⟨fun {_k _S} hk hS => card_syrTuples_sum_eq hk hS, fun {_k} v hv => syrTupleCyl_eq_dyadicCyl v hv⟩,
   ⟨⟨lwAlphaStar_mem_Ioo.1, lwAlphaStar_mem_Ioo.2, lwAlphaStar_eq⟩,
    ⟨gammaLW_T_eq_entropy_codim, gammaLW_C_eq_add⟩,
    gammaLW_triple_bounds,
    fun θ lam => brwMod3_charpoly_and_pf_eigenvector θ lam,
    biggins_saddle_collapse_to_lw⟩,
   ⟨fun {_p} hp w => periodicRat_orbit_and_sign_law hp w,
    fun {_p} hp => wittNecklace_moebius_formula hp,
    fun {_p} hp => wittNecklace_sign_partition hp,
    negPrimCycles_cramer_stirling_law⟩,
   ⟨fun a b p z => cycleNumAB_genfn a b p z,
    fun {_p} hp => sum_cycleNum_total hp,
    fun {_p _k} hk => sum_cycleNum_slice_eq hk,
    fun {_α} h0 hhalf {_k} hk_le hk_tend => periodicPointSliceMean_regime1 h0 hhalf hk_le hk_tend,
    periodicPointSliceMean_regime2,
    fun {_α} hhalf hcrit {_k} hk_le hk_tend => periodicPointSliceMean_regime3 hhalf hcrit hk_le hk_tend,
    periodicPointSliceMean_critical_hausdorff_bridge,
    fun {_α} hcrit h34 {_k} hk_le hk_tend => periodicPointSliceMean_regime4 hcrit h34 hk_le hk_tend,
    periodicPointSliceMean_regime5,
    fun {_p} hp => periodicPointSliceMean_all_odd hp,
    fun {_α} h34 h1 {_k} hk_le hk_tend => periodicPointSliceMean_regime6 h34 h1 hk_le hk_tend⟩,
   ⟨fun {_α} hα {_f} hf k => holderSeminorm_ruelleL_iter_le hα hf k,
    fun {_α} hα => ruelleEigenfn_exact_eigenvalue_and_holder hα,
    fun k m f g => haarAvg_ruelleL_adjoint k m f g,
    fun {_α} hα {_f _g} hf hg k m => haarAvg_decay_of_correlations hα hf hg k m⟩⟩

end MasterCapstone

end TwoAdicHausdorffDimensionLagariasWeissAndCycleMeans

end