module

public import Collatz.Basic
public import Collatz.CollatzCLT
public import Collatz.CollatzMultiBlockTV
public import Collatz.ExtremalOrbitsAndTotalStoppingTime
public import Collatz.TaoQuantNaturalDensity
public import Collatz.TwoAdic
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Pointwise Local Central Limit Theorems & Lattice-Aware Stone `O(1)`-Window
# Local Limit Laws Across All Three Collatz Maps (`4.82×` Past Terras)

Self-contained Lean 4 formalization on strictly standard foundations
(`{propext, Classical.choice, Quot.sound}`), with ZERO Fourier analysis, ZERO Markov matrices,
and strictly elementary finite-sum analysis:

1. **§1 — Elementary Stirling Local CLTs (`Bin`, `NegBin`, & 2-Term Binomial Standard `C^k` PMF)**:
   - Robbins two-sided Stirling bound `0 ≤ log(n!) - (n log n - n + (1/2) log(2 π n)) ≤ 1/(12 n)`.
   - Uniform `O(k^{-1})` symmetric **Binomial Local CLT** (`binomial_local_clt`) uniformly over
     ALL `k ≥ 1, m : ℕ`.
   - Uniform `O(k^{-1})` **Negative Binomial Local CLT** (`negBinomial_local_clt`) uniformly over
     ALL `k ≥ 1, M ≥ k`.
   - **Silver-Bullet Standard `C^k` 2-Term Binomial PMF** (`std_parity_oddCount_pmf_exact`): exact
     formula `C(k - m, m) / 2^(k - m) + C(k - m, m - 1) / 2^(k - m + 1)` on uniform `n mod 2^k`
     with exact mean `k / 3 + (1/9)(1 - (-1/2)^k)` (`std_parity_oddCount_mean_exact`), and uniform
     `O(k^{-1})` **Standard `C^k` Local CLT** (`std_local_clt`).
2. **§2 — Unconditional Pointwise Syracuse Local CLT (`0 < c < 1 / log(4/3)`, `4.82×` Past Terras)**:
   - Combining `negBinomial_local_clt` with `tv_fixed_horizon_odd_Icc` at `A = 2` yields
     `syracuse_local_clt_odd_Icc` and `syracuse_local_clt_Icc` (uniform `O(1 / log X)` error across
     ALL `M : ℕ`), plus exact central return `√(4 π k_X) * ℙ(syrValSum = 2 k_X) → 1`.
3. **§3 — Unconditional Pointwise Compressed `T^k` & Standard `C^k` Local CLTs on ALL `[1, X]`**:
   - Exact renewal-binomial identities lifting `tv_fixed_horizon_odd_Icc` (`A = 2`) across all
     `2`-adic slices `n = 2^v * N` to ALL `[1, X]`, yielding `compressed_local_clt_Icc`
     (`0 < c < 2 / log(4/3)`) and `standard_local_clt_Icc` (`0 < c < 3 / log(4/3)`), plus exact
     central hit limits.
4. **§4 — Lattice-Aware Stone `O(1)`-Window Local Limit Laws (`4.82×` Past Terras) & Master Theorem**:
   - Microscopic `O(1)`-width lattice-aligned log-orbit local limit laws for Syracuse (spacing
     `log 2`), Compressed `T^k` (spacing `log 3`), and Standard `C^k` (spacing `log 6`), bundled
     in `collatz_local_clt_and_stone_master`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Exact Elementary Stirling Local CLTs (`Bin`, `NegBin`, & 2-Term Binomial Standard `C^k`)
-/

section ElementaryStirlingLocalCLTs

/-- **Robbins (1955) Two-Sided Stirling Bound** for every `n ≥ 1`:
`0 ≤ log(n!) - (n log n - n + (1/2) log(2 π n)) ≤ 1 / (12 n)`. -/
theorem log_factorial_stirling_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.log (n.factorial : ℝ) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))) ∧
    Real.log (n.factorial : ℝ) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))) ≤
      1 / (12 * (n : ℝ)) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hst_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos m
  have hst_eq : Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi) =
      Real.log (n.factorial : ℝ) -
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (n : ℝ))) := by
    unfold Stirling.stirlingSeq
    have hlog2pin : Real.log (2 * Real.pi * (n : ℝ)) =
        Real.log 2 + Real.log Real.pi + Real.log (n : ℝ) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hn_pos),
        Real.log_mul (by norm_num) (ne_of_gt hpi_pos)]
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (by positivity), Real.log_pow,
      Real.log_div (ne_of_gt hn_pos) (ne_of_gt (Real.exp_pos 1)), Real.log_exp,
      Real.log_sqrt (le_of_lt hpi_pos),
      Real.log_mul (by positivity) (ne_of_gt hn_pos), hlog2pin]
    ring
  rw [← hst_eq]
  constructor
  · have hle := Stirling.sqrt_pi_le_stirlingSeq hn0
    have hlog := Real.log_le_log (Real.sqrt_pos.mpr hpi_pos) hle
    linarith
  · -- Telescope `Stirling.log_stirlingSeq_sdiff_le` from `n` to `n + N` and let `N → ∞`
    have hfin : ∀ N : ℕ,
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)) ≤
          1 / (12 * (n : ℝ)) := by
      intro N
      let f : ℕ → ℝ := fun k => Real.log (Stirling.stirlingSeq (n + k))
      let g : ℕ → ℝ := fun k => 1 / (12 * ((n + k : ℕ) : ℝ))
      have hstep : ∀ k ∈ Finset.range N, f k - f (k + 1) ≤ g k - g (k + 1) := by
        intro k _
        have h1 := Stirling.log_stirlingSeq_sdiff_le (n + k)
        have hcast1 : ((n + k : ℕ) : ℝ) ≠ 0 := by positivity
        have hcast2 : ((n + k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        have hsub : g k - g (k + 1) = 1 / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) := by
          dsimp only [g]
          push_cast
          field_simp
          ring
        dsimp only [f]
        rw [show n + (k + 1) = (n + k) + 1 by omega, hsub]
        exact h1
      have hsum := Finset.sum_le_sum hstep
      rw [Finset.sum_range_sub', Finset.sum_range_sub'] at hsum
      dsimp only [f, g] at hsum
      simp only [add_zero] at hsum
      have hgN_nonneg : 0 ≤ 1 / (12 * ((n + N : ℕ) : ℝ)) := by positivity
      linarith
    have htend_seq : Filter.Tendsto (fun N : ℕ => Stirling.stirlingSeq (n + N))
        Filter.atTop (nhds (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp
        ((Filter.tendsto_add_atTop_nat n).congr (fun a => Nat.add_comm a n))
    have htend_log : Filter.Tendsto (fun N : ℕ => Real.log (Stirling.stirlingSeq (n + N)))
        Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
      (Real.continuousAt_log (ne_of_gt (Real.sqrt_pos.mpr hpi_pos))).tendsto.comp htend_seq
    have htend_diff : Filter.Tendsto
        (fun N : ℕ => Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + N)))
        Filter.atTop (nhds (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
      tendsto_const_nhds.sub htend_log
    exact le_of_tendsto htend_diff (Filter.Eventually.of_forall hfin)

/-- Elementary `log`-entropy quadratic approximation on `[-1/2, 1/2]`:
`0 ≤ (1 + u) log(1 + u) + (1 - u) log(1 - u) - u^2 ≤ u^4`. -/
private lemma entropy_log_quad_bounds {u : ℝ} (hu : |u| ≤ 1 / 2) :
    0 ≤ (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2 ∧
    (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2 ≤ u ^ 4 := by
  -- Reduce to `0 ≤ u ≤ 1/2` by even symmetry
  suffices hpos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 →
      0 ≤ (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) - x ^ 2 ∧
      (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) - x ^ 2 ≤ x ^ 4 by
    rcases le_or_gt 0 u with hu0 | hu0
    · exact hpos u hu0 (by rwa [abs_of_nonneg hu0] at hu)
    · have h := hpos (-u) (by linarith) (by rwa [abs_of_neg hu0] at hu)
      have heq1 : (1 + -u) * Real.log (1 + -u) + (1 - -u) * Real.log (1 - -u) - (-u) ^ 2 =
          (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2 := by ring_nf
      have heq2 : (-u) ^ 4 = u ^ 4 := by ring
      rwa [heq1, heq2] at h
  intro x hx0 hx1
  let g : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t) - t ^ 2
  let g' : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hderiv_g : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have ht1 : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have ht2 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun s => (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using (ha.log ht1)
      exact ha.mul hb
    have h2 : HasDerivAt (fun s => (1 - s) * Real.log (1 - s))
        ((-1) * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using (ha.log ht2)
      exact ha.mul hb
    have h3 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hcomb := (h1.add h2).sub h3
    convert hcomb using 1
    dsimp only [g']
    field_simp [ht1, ht2]
    ring
  have hderiv_g' : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g' (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have ht2 : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 1
      simpa using ha.log ht1
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      simpa using ha.log ht2
    have h3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hcomb := (h1.sub h2).sub h3
    convert hcomb using 1
    have hsq : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    field_simp [ht1, ht2, hsq]
    ring
  -- Bound `g' t`: `0 ≤ g' t ≤ (8/9) * t^3 ≤ 4 * t^3` on `[0, 1/2]`
  have hg'_bounds : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ g' t ∧ g' t ≤ 4 * t ^ 3 := by
    intro t ht
    have hlo : 0 ≤ g' t := by
      by_cases ht0 : t = 0
      · simp [g', ht0]
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hcont : ContinuousOn g' (Set.Icc 0 t) := fun s hs =>
          (hderiv_g' s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g' (fun s => 2 * s ^ 2 / (1 - s ^ 2))
          htpos hcont (fun s hs => hderiv_g' s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩)
        have hg'0 : g' 0 = 0 := by simp [g']
        rw [hg'0, sub_zero, sub_zero] at hslope
        have hder_nn : 0 ≤ 2 * c ^ 2 / (1 - c ^ 2) := by
          have hc1 : 1 - c ^ 2 > 0 := by nlinarith [hc.1, hc.2, ht.2]
          positivity
        rw [eq_div_iff (ne_of_gt htpos)] at hslope
        nlinarith
    have hhi : g' t ≤ 4 * t ^ 3 := by
      let h : ℝ → ℝ := fun s => 4 * s ^ 3 - g' s
      have hderiv_h : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2),
          HasDerivAt h (12 * s ^ 2 - 2 * s ^ 2 / (1 - s ^ 2)) s := by
        intro s hs
        have h1 : HasDerivAt (fun r : ℝ => 4 * r ^ 3) (4 * (3 * s ^ 2)) s :=
          (hasDerivAt_pow 3 s).const_mul 4
        convert h1.sub (hderiv_g' s hs) using 1
        ring
      by_cases ht0 : t = 0
      · simp [g', ht0]
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hcont : ContinuousOn h (Set.Icc 0 t) := fun s hs =>
          (hderiv_h s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
          (fun s => 12 * s ^ 2 - 2 * s ^ 2 / (1 - s ^ 2)) htpos hcont
          (fun s hs => hderiv_h s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩)
        have hh0 : h 0 = 0 := by simp [h, g']
        rw [hh0, sub_zero, sub_zero, eq_div_iff (ne_of_gt htpos)] at hslope
        have hder_nn : 0 ≤ 12 * c ^ 2 - 2 * c ^ 2 / (1 - c ^ 2) := by
          have hc_sq : 3 / 4 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2, ht.2]
          have hdiv_le : 2 * c ^ 2 / (1 - c ^ 2) ≤ (8 / 3) * c ^ 2 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [sq_nonneg c]
          nlinarith [sq_nonneg c]
        have hht : 0 ≤ h t := by nlinarith
        dsimp only [h] at hht
        linarith
    exact ⟨hlo, hhi⟩
  -- Integrate `0 ≤ g' t ≤ 4 * t^3` once more via MVT to get `0 ≤ g x ≤ x^4`
  constructor
  · by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have hcont : ContinuousOn g (Set.Icc 0 x) := fun s hs =>
        (hderiv_g s ⟨hs.1, le_trans hs.2 hx1⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hxpos hcont
        (fun s hs => hderiv_g s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) hx1⟩)
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hxpos)] at hslope
      have hc_nn := (hg'_bounds c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx1⟩).1
      nlinarith
  · let q : ℝ → ℝ := fun s => s ^ 4 - g s
    have hderiv_q : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt q (4 * s ^ 3 - g' s) s := by
      intro s hs
      have h1 : HasDerivAt (fun r : ℝ => r ^ 4) (4 * s ^ 3) s := by
        simpa using hasDerivAt_pow 4 s
      exact h1.sub (hderiv_g s hs)
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx)
      have hcont : ContinuousOn q (Set.Icc 0 x) := fun s hs =>
        (hderiv_q s ⟨hs.1, le_trans hs.2 hx1⟩).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q (fun s => 4 * s ^ 3 - g' s) hxpos hcont
        (fun s hs => hderiv_q s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) hx1⟩)
      have hq0 : q 0 = 0 := by simp [q, g]
      rw [hq0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hxpos)] at hslope
      have hc_le := (hg'_bounds c ⟨le_of_lt hc.1, le_trans (le_of_lt hc.2) hx1⟩).2
      have hqx : 0 ≤ q x := by nlinarith
      dsimp only [q] at hqx
      linarith

/-- Elementary exponential decay bounds: `x * exp(-x) ≤ 1` and `x^2 * exp(-x) ≤ 2` for `x ≥ 0`. -/
private lemma mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) :
    x * Real.exp (-x) ≤ 1 ∧ x ^ 2 * Real.exp (-x) ≤ 2 := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  rw [Real.exp_neg]
  constructor
  · rw [← div_eq_mul_inv, div_le_one hexp_pos]; exact h1
  · rw [← div_eq_mul_inv, div_le_iff₀ hexp_pos]; linarith

/-- Elementary `exp(y) - 1 ≤ 2 * y` for `0 ≤ y ≤ 1/2`. -/
private lemma exp_sub_one_le_two_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    Real.exp y - 1 ≤ 2 * y := by
  have h := Real.exp_bound (x := y) (n := 2) (by rw [abs_of_nonneg hy0]; linarith) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  have hle := (abs_le.mp h).2
  nlinarith

/-- Elementary `Bin(k, 1/2)` exponential tail bound for `|2 m - k| ≥ k / 2`:
`Nat.choose k m / 2^k ≤ 16 / k` (pure algebra via `(81 / 128) ≤ (15 / 16)^4`!). -/
private lemma binom_tail_le_inv_k {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k)
    (htail : (k : ℝ) / 2 ≤ |2 * (m : ℝ) - (k : ℝ)|) :
    ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 16 / (k : ℝ) := by
  -- By symmetry `choose k (k - m) = choose k m`, assume `3 * k ≤ 4 * m`
  suffices hup : ∀ m' : ℕ, m' ≤ k → 3 * k ≤ 4 * m' →
      ((Nat.choose k m' : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 16 / (k : ℝ) by
    rcases le_or_gt (k : ℝ) (2 * (m : ℝ)) with hge | hlt
    · rw [abs_of_nonneg (by linarith)] at htail
      have h34 : 3 * k ≤ 4 * m := by
        have : (3 * k : ℝ) ≤ (4 * m : ℝ) := by linarith
        exact_mod_cast this
      exact hup m hmk h34
    · rw [abs_of_neg (by linarith)] at htail
      have h34 : 3 * k ≤ 4 * (k - m) := by
        have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
        have : (3 * k : ℝ) ≤ 4 * ((k - m : ℕ) : ℝ) := by rw [hcast]; linarith
        exact_mod_cast this
      rw [← Nat.choose_symm hmk]
      exact hup (k - m) (Nat.sub_le k m) h34
  intro m' hm'k h34
  have hterm : (Nat.choose k m' : ℝ) * (2 : ℝ) ^ m' ≤ (3 : ℝ) ^ k := by
    have hsum : (Nat.choose k m' : ℝ) * (2 : ℝ) ^ m' * (1 : ℝ) ^ (k - m') ≤
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) := by
      refine Finset.single_le_sum (f := fun j => (Nat.choose k j : ℝ) * (2 : ℝ) ^ j * (1 : ℝ) ^ (k - j))
        (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
    have hbinom :
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * (2 : ℝ) ^ j * (1 : ℝ) ^ (k - j) =
          (3 : ℝ) ^ k := by
      have h := add_pow (2 : ℝ) (1 : ℝ) k
      norm_num at h
      rw [h]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hbinom, one_pow, mul_one] at hsum
    exact hsum
  have hpow4 : (((Nat.choose k m' : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ 4 ≤ ((15 / 16 : ℝ) ^ k) ^ 4 := by
    have h1 : (((Nat.choose k m' : ℕ) : ℝ) / (2 : ℝ) ^ k) ^ 4 ≤
        ((3 : ℝ) ^ k / ((2 : ℝ) ^ k * (2 : ℝ) ^ m')) ^ 4 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 4
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc ((Nat.choose k m' : ℕ) : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ m')
          = ((Nat.choose k m' : ℕ) : ℝ) * (2 : ℝ) ^ m' * (2 : ℝ) ^ k := by ring
        _ ≤ (3 : ℝ) ^ k * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hterm (by positivity)
    have h2 : ((3 : ℝ) ^ k / ((2 : ℝ) ^ k * (2 : ℝ) ^ m')) ^ 4 ≤ (81 / 128 : ℝ) ^ k := by
      rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
        div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3_4 : (3 : ℝ) ^ (k * 4) = (81 : ℝ) ^ k := by
        rw [mul_comm, pow_mul]; norm_num
      have h2_7 : (128 : ℝ) ^ k = (2 : ℝ) ^ (7 * k) := by
        rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, ← pow_mul, mul_comm]
      have hpow_le : (2 : ℝ) ^ (7 * k) ≤ (2 : ℝ) ^ (k * 4 + m' * 4) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      rw [h3_4, h2_7]
      exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have h3 : (81 / 128 : ℝ) ^ k ≤ ((15 / 16 : ℝ) ^ k) ^ 4 := by
      rw [← pow_mul, mul_comm k 4, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    exact le_trans h1 (le_trans h2 h3)
  have hle_exp : ((Nat.choose k m' : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (15 / 16 : ℝ) ^ k := by
    by_contra hgt
    push Not at hgt
    have hstrict := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 4 ≠ 0)
    linarith
  have hbern : (k : ℝ) / 16 ≤ (16 / 15 : ℝ) ^ k := by
    have h1 : (1 : ℝ) + (k : ℝ) * (1 / 15 : ℝ) ≤ (1 + (1 / 15 : ℝ)) ^ k :=
      one_add_mul_le_pow (by norm_num) k
    norm_num at h1
    linarith
  have h15_16 : (15 / 16 : ℝ) ^ k ≤ 16 / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hprod : (15 / 16 : ℝ) ^ k * (16 / 15 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    rw [le_div_iff₀ hk_pos]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 15 / 16) k]
  exact le_trans hle_exp h15_16

/-- Central-window `O(k^{-1})` Stirling comparison for `binomial_local_clt`. -/
private lemma binomial_local_clt_central {k m : ℕ} (hk16 : 16 ≤ k) (hmk : m ≤ k)
    (hd_lt : |2 * (m : ℝ) - (k : ℝ)| < (k : ℝ) / 2) :
    |((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k -
      (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
        Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))| ≤ 64 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hrt_ge_rtk : Real.sqrt (k : ℝ) ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hinv_rt_le1 : 1 / Real.sqrt (Real.pi * (k : ℝ) / 2) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt this
    exact le_trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk_pos) hrt_ge_rtk)
      (div_le_one_of_le₀ h1 (Real.sqrt_nonneg _))
  set d : ℝ := 2 * (m : ℝ) - (k : ℝ)
  set G : ℝ := (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) * Real.exp (-(d ^ 2 / (2 * (k : ℝ))))
  have hm_ge4 : 4 ≤ m := by
    have h1 : -((k : ℝ) / 2) < d := (abs_lt.mp hd_lt).1
    have h2 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
    have : (4 : ℝ) < (m : ℝ) := by dsimp only [d] at h1; linarith
    have : 4 < m := by exact_mod_cast this
    omega
  have hkm_ge4 : 4 ≤ k - m := by
    have h1 : d < (k : ℝ) / 2 := (abs_lt.mp hd_lt).2
    have h2 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
    have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmk
    have : (4 : ℝ) < ((k - m : ℕ) : ℝ) := by dsimp only [d] at h1; linarith
    have : 4 < k - m := by exact_mod_cast this
    omega
  set u : ℝ := d / (k : ℝ)
  have hu_lt : |u| ≤ 1 / 2 := by
    dsimp only [u]
    rw [abs_div, abs_of_pos hk_pos, div_le_iff₀ hk_pos]
    linarith
  have hm_eq : (m : ℝ) = (k : ℝ) / 2 * (1 + u) := by
    dsimp only [u, d]; field_simp; ring
  have hkm_eq : ((k - m : ℕ) : ℝ) = (k : ℝ) / 2 * (1 - u) := by
    rw [Nat.cast_sub hmk]; dsimp only [u, d]; field_simp; ring
  have h1pu_pos : 0 < 1 + u := by linarith [(abs_le.mp hu_lt).1]
  have h1mu_pos : 0 < 1 - u := by linarith [(abs_le.mp hu_lt).2]
  have h1mu2_pos : 0 < 1 - u ^ 2 := by nlinarith [h1pu_pos, h1mu_pos]
  have hst_k := log_factorial_stirling_bounds (show 1 ≤ k by omega)
  have hst_m := log_factorial_stirling_bounds (show 1 ≤ m by omega)
  have hst_km := log_factorial_stirling_bounds (show 1 ≤ k - m by omega)
  have hchoose_pos : (0 : ℝ) < ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k :=
    div_pos (by exact_mod_cast Nat.choose_pos hmk) (by positivity)
  have hG_pos : 0 < G := by positivity
  set L : ℝ := Real.log (((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k) - Real.log G
  have hbin_eq_exp : ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k = G * Real.exp L := by
    dsimp only [L]
    rw [Real.exp_sub, Real.exp_log hchoose_pos, Real.exp_log hG_pos]
    field_simp [ne_of_gt hG_pos]
  have hlog_choose : Real.log (((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k) =
      Real.log (k.factorial : ℝ) - Real.log (m.factorial : ℝ) -
      Real.log ((k - m).factorial : ℝ) - (k : ℝ) * Real.log 2 := by
    have hfac : ((Nat.choose k m : ℕ) : ℝ) =
        (k.factorial : ℝ) / ((m.factorial : ℝ) * ((k - m).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hmk
      have hR : ((Nat.choose k m : ℕ) : ℝ) * ((m.factorial : ℝ) * ((k - m).factorial : ℝ)) =
          (k.factorial : ℝ) := by
        have h' : ((Nat.choose k m * m.factorial * (k - m).factorial : ℕ) : ℝ) =
            (k.factorial : ℝ) := by exact_mod_cast hnat
        push_cast at h'; linarith
      rw [eq_div_iff (by positivity)]; exact hR
    rw [hfac, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    ring
  have hlog_G : Real.log G = -(1 / 2 : ℝ) * Real.log (Real.pi * (k : ℝ) / 2) - (k : ℝ) * u ^ 2 / 2 := by
    dsimp only [G]
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_div (by norm_num) (by positivity), Real.log_one, Real.log_sqrt (by positivity),
      Real.log_exp]
    have hsq : d ^ 2 / (2 * (k : ℝ)) = (k : ℝ) * u ^ 2 / 2 := by
      dsimp only [u]; field_simp
    rw [hsq]; ring
  set R_k : ℝ := Real.log (k.factorial : ℝ) -
      ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (k : ℝ)))
  set R_m : ℝ := Real.log (m.factorial : ℝ) -
      ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi * (m : ℝ)))
  set R_km : ℝ := Real.log ((k - m).factorial : ℝ) -
      (((k - m : ℕ) : ℝ) * Real.log ((k - m : ℕ) : ℝ) - ((k - m : ℕ) : ℝ) +
        (1 / 2 : ℝ) * Real.log (2 * Real.pi * ((k - m : ℕ) : ℝ)))
  set E_ent : ℝ := (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2
  have hL_exact : L = -((k : ℝ) / 2) * E_ent - (1 / 2 : ℝ) * Real.log (1 - u ^ 2) + (R_k - R_m - R_km) := by
    dsimp only [L, R_k, R_m, R_km, E_ent]
    rw [hlog_choose, hlog_G]
    have hlog_m : Real.log (m : ℝ) = Real.log (k : ℝ) - Real.log 2 + Real.log (1 + u) := by
      rw [hm_eq, Real.log_mul (by positivity) (ne_of_gt h1pu_pos),
        Real.log_div (ne_of_gt hk_pos) (by norm_num)]
    have hlog_km : Real.log ((k - m : ℕ) : ℝ) = Real.log (k : ℝ) - Real.log 2 + Real.log (1 - u) := by
      rw [hkm_eq, Real.log_mul (by positivity) (ne_of_gt h1mu_pos),
        Real.log_div (ne_of_gt hk_pos) (by norm_num)]
    have hlog_2pim : Real.log (2 * Real.pi * (m : ℝ)) =
        Real.log (Real.pi * (k : ℝ)) + Real.log (1 + u) := by
      rw [hm_eq, show 2 * Real.pi * ((k : ℝ) / 2 * (1 + u)) = (Real.pi * (k : ℝ)) * (1 + u) by ring,
        Real.log_mul (by positivity) (ne_of_gt h1pu_pos)]
    have hlog_2pikm : Real.log (2 * Real.pi * ((k - m : ℕ) : ℝ)) =
        Real.log (Real.pi * (k : ℝ)) + Real.log (1 - u) := by
      rw [hkm_eq, show 2 * Real.pi * ((k : ℝ) / 2 * (1 - u)) = (Real.pi * (k : ℝ)) * (1 - u) by ring,
        Real.log_mul (by positivity) (ne_of_gt h1mu_pos)]
    have hlog_2pik : Real.log (2 * Real.pi * (k : ℝ)) =
        Real.log 2 + Real.log (Real.pi * (k : ℝ)) := by
      rw [mul_assoc, Real.log_mul (by norm_num) (by positivity)]
    have hlog_pik2 : Real.log (Real.pi * (k : ℝ) / 2) =
        Real.log (Real.pi * (k : ℝ)) - Real.log 2 :=
      Real.log_div (by positivity) (by norm_num)
    have hlog_1mu2 : Real.log (1 - u ^ 2) = Real.log (1 + u) + Real.log (1 - u) := by
      rw [show 1 - u ^ 2 = (1 + u) * (1 - u) by ring,
        Real.log_mul (ne_of_gt h1pu_pos) (ne_of_gt h1mu_pos)]
    rw [hlog_2pim, hlog_2pikm, hlog_2pik, hlog_pik2, hlog_1mu2, hlog_m, hlog_km, hm_eq, hkm_eq]
    ring
  have hent := entropy_log_quad_bounds hu_lt
  have hlog1mu2_bounds : 0 ≤ -(1 / 2 : ℝ) * Real.log (1 - u ^ 2) ∧
      -(1 / 2 : ℝ) * Real.log (1 - u ^ 2) ≤ u ^ 2 := by
    have h1 : Real.log (1 - u ^ 2) ≤ 0 :=
      Real.log_nonpos (le_of_lt h1mu2_pos) (by linarith only [sq_nonneg u])
    have h2 : -(Real.log (1 - u ^ 2)) ≤ (4 / 3 : ℝ) * u ^ 2 := by
      rw [← Real.log_inv]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu2_pos)
      have hfrac : (1 - u ^ 2)⁻¹ - 1 ≤ (4 / 3 : ℝ) * u ^ 2 := by
        have ha := abs_le.mp hu_lt
        have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith only [ha.1, ha.2]
        have h34 : 3 / 4 ≤ 1 - u ^ 2 := by linarith only [hu2]
        have heq : (1 - u ^ 2)⁻¹ - 1 = u ^ 2 / (1 - u ^ 2) := by
          field_simp [ne_of_gt h1mu2_pos]; ring
        rw [heq, div_le_iff₀ h1mu2_pos]
        nlinarith only [sq_nonneg u, h34]
      linarith only [hinv, hfrac]
    constructor <;> linarith only [h1, h2]
  have hR_upper : R_k - R_m - R_km ≤ 1 / (12 * (k : ℝ)) := by
    linarith only [hst_k.2, hst_m.1, hst_km.1]
  have hR_lower : -(1 / (k : ℝ)) ≤ R_k - R_m - R_km := by
    have hm_ge : (k : ℝ) / 4 ≤ (m : ℝ) := by
      have ha := (abs_le.mp hu_lt).1
      rw [hm_eq]; nlinarith only [ha, hk_pos]
    have hkm_ge : (k : ℝ) / 4 ≤ ((k - m : ℕ) : ℝ) := by
      have ha := (abs_le.mp hu_lt).2
      rw [hkm_eq]; nlinarith only [ha, hk_pos]
    have h1 : 1 / (12 * (m : ℝ)) ≤ 1 / (3 * (k : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hm_ge])
    have h2 : 1 / (12 * ((k - m : ℕ) : ℝ)) ≤ 1 / (3 * (k : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith only [hkm_ge])
    have h3 : 1 / (3 * (k : ℝ)) + 1 / (3 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      rw [← add_div, div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
    linarith only [hst_k.1, hst_m.2, hst_km.2, h1, h2, h3]
  have hL_upper : L ≤ u ^ 2 + 1 / (12 * (k : ℝ)) := by
    rw [hL_exact]
    have hE0 : 0 ≤ ((k : ℝ) / 2) * E_ent := mul_nonneg (by positivity) hent.1
    linarith only [hlog1mu2_bounds.2, hR_upper, hE0]
  have hL_lower : -(((k : ℝ) / 2) * u ^ 4 + 1 / (k : ℝ)) ≤ L := by
    rw [hL_exact]
    have hEu : ((k : ℝ) / 2) * E_ent ≤ ((k : ℝ) / 2) * u ^ 4 :=
      mul_le_mul_of_nonneg_left hent.2 (by positivity)
    linarith only [hlog1mu2_bounds.1, hR_lower, hEu]
  rw [hbin_eq_exp, show G * Real.exp L - G = G * (Real.exp L - 1) by ring,
    abs_mul, abs_of_pos hG_pos]
  have hx_eq : d ^ 2 / (2 * (k : ℝ)) = (k : ℝ) * u ^ 2 / 2 := by
    dsimp only [u]; field_simp
  have hx_nn : 0 ≤ (k : ℝ) * u ^ 2 / 2 := by positivity
  have hdecay := mul_exp_neg_le hx_nn
  rcases le_or_gt 0 L with hL0 | hL0
  · have hL_le_half : L ≤ 1 / 2 := by
      have ha := abs_le.mp hu_lt
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith only [ha.1, ha.2]
      have hk16R : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      have h12k : 1 / (12 * (k : ℝ)) ≤ 1 / 12 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hk16R]
      linarith only [hL_upper, hu2, h12k]
    have hexp_sub : |Real.exp L - 1| ≤ 2 * (u ^ 2 + 1 / (12 * (k : ℝ))) := by
      rw [abs_of_nonneg (by linarith only [Real.one_le_exp hL0])]
      linarith only [exp_sub_one_le_two_mul hL0 hL_le_half, hL_upper]
    have hprod : G * (2 * (u ^ 2 + 1 / (12 * (k : ℝ)))) ≤ 64 / (k : ℝ) := by
      dsimp only [G]
      rw [hx_eq]
      have h1 : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (2 * u ^ 2) ≤ 4 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (2 * u ^ 2) * (k : ℝ) =
            4 * (((k : ℝ) * u ^ 2 / 2) * Real.exp (-((k : ℝ) * u ^ 2 / 2))) := by ring
        rw [this]
        linarith only [hdecay.1]
      have h2 : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (2 / (12 * (k : ℝ))) ≤ 1 / (k : ℝ) := by
        have hexp1 : Real.exp (-((k : ℝ) * u ^ 2 / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [hx_nn])
        have hmul := mul_le_mul_of_nonneg_right hexp1 (show (0 : ℝ) ≤ 2 / (12 * (k : ℝ)) by positivity)
        have hle : 2 / (12 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith only [hk_pos]
        linarith only [hmul, hle]
      have hsum : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (2 * (u ^ 2 + 1 / (12 * (k : ℝ)))) ≤
          5 / (k : ℝ) := by
        have hsplit : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (2 * (u ^ 2 + 1 / (12 * (k : ℝ)))) =
            Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (2 * u ^ 2) +
            Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (2 / (12 * (k : ℝ))) := by ring
        have h5 : 4 / (k : ℝ) + 1 / (k : ℝ) = 5 / (k : ℝ) := by ring
        linarith only [hsplit, h1, h2, h5]
      calc (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) * Real.exp (-((k : ℝ) * u ^ 2 / 2)) *
              (2 * (u ^ 2 + 1 / (12 * (k : ℝ))))
          = (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
              (Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (2 * (u ^ 2 + 1 / (12 * (k : ℝ))))) := by ring
        _ ≤ 1 * (5 / (k : ℝ)) := mul_le_mul hinv_rt_le1 hsum (by positivity) zero_le_one
        _ ≤ 64 / (k : ℝ) := by rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    exact le_trans (mul_le_mul_of_nonneg_left hexp_sub (le_of_lt hG_pos)) hprod
  · have hexp_sub : |Real.exp L - 1| ≤ (k : ℝ) / 2 * u ^ 4 + 1 / (k : ℝ) := by
      have h1 : Real.exp L ≤ 1 := Real.exp_le_one_iff.mpr (le_of_lt hL0)
      rw [abs_of_nonpos (by linarith only [h1])]
      have h2 := Real.add_one_le_exp L
      linarith only [h2, hL_lower]
    have hprod : G * ((k : ℝ) / 2 * u ^ 4 + 1 / (k : ℝ)) ≤ 64 / (k : ℝ) := by
      dsimp only [G]
      rw [hx_eq]
      have h1 : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * ((k : ℝ) / 2 * u ^ 4) ≤ 4 / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * ((k : ℝ) / 2 * u ^ 4) * (k : ℝ) =
            2 * (((k : ℝ) * u ^ 2 / 2) ^ 2 * Real.exp (-((k : ℝ) * u ^ 2 / 2))) := by ring
        rw [this]
        linarith only [hdecay.2]
      have h2 : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have hexp1 : Real.exp (-((k : ℝ) * u ^ 2 / 2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith only [hx_nn])
        have hmul := mul_le_mul_of_nonneg_right hexp1 (show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity)
        linarith only [hmul]
      have hsum : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * ((k : ℝ) / 2 * u ^ 4 + 1 / (k : ℝ)) ≤
          5 / (k : ℝ) := by
        have hsplit : Real.exp (-((k : ℝ) * u ^ 2 / 2)) * ((k : ℝ) / 2 * u ^ 4 + 1 / (k : ℝ)) =
            Real.exp (-((k : ℝ) * u ^ 2 / 2)) * ((k : ℝ) / 2 * u ^ 4) +
            Real.exp (-((k : ℝ) * u ^ 2 / 2)) * (1 / (k : ℝ)) := by ring
        have h5 : 4 / (k : ℝ) + 1 / (k : ℝ) = 5 / (k : ℝ) := by ring
        linarith only [hsplit, h1, h2, h5]
      calc (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) * Real.exp (-((k : ℝ) * u ^ 2 / 2)) *
              ((k : ℝ) / 2 * u ^ 4 + 1 / (k : ℝ))
          = (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
              (Real.exp (-((k : ℝ) * u ^ 2 / 2)) * ((k : ℝ) / 2 * u ^ 4 + 1 / (k : ℝ))) := by ring
        _ ≤ 1 * (5 / (k : ℝ)) := mul_le_mul hinv_rt_le1 hsum (by positivity) zero_le_one
        _ ≤ 64 / (k : ℝ) := by rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    exact le_trans (mul_le_mul_of_nonneg_left hexp_sub (le_of_lt hG_pos)) hprod

/-- **Sharp `O(k^{-3/2})` Elementary Binomial Local CLT** (with explicit constant `C_bin = 64`):
uniformly for ALL `k ≥ 1` and ALL `m : ℕ`,
`|choose k m / 2^k - (1 / √(π k / 2)) exp(-(2 m - k)^2 / (2 k))| ≤ 64 / k`. -/
theorem binomial_local_clt :
    ∃ C_bin : ℝ, 0 < C_bin ∧ ∀ k m : ℕ, 1 ≤ k →
      |((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k -
        (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
          Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))| ≤
        C_bin / (k : ℝ) := by
  refine ⟨64, by norm_num, fun k m hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt2 : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  have hrt_pos : 0 < Real.sqrt (Real.pi * (k : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hrt_ge_rtk : Real.sqrt (k : ℝ) ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have hinv_rt_le : 1 / Real.sqrt (Real.pi * (k : ℝ) / 2) ≤ 1 / Real.sqrt (k : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hk_pos) hrt_ge_rtk
  have hinv_rt_le1 : 1 / Real.sqrt (Real.pi * (k : ℝ) / 2) ≤ 1 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt this
    exact le_trans hinv_rt_le (div_le_one_of_le₀ h1 (Real.sqrt_nonneg _))
  set d : ℝ := 2 * (m : ℝ) - (k : ℝ)
  set G : ℝ := (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) * Real.exp (-(d ^ 2 / (2 * (k : ℝ))))
  have hG_nonneg : 0 ≤ G := by positivity
  have hG_le1 : G ≤ 1 := by
    have hexp_le1 : Real.exp (-(d ^ 2 / (2 * (k : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc G = (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) * Real.exp (-(d ^ 2 / (2 * (k : ℝ)))) := rfl
      _ ≤ 1 * 1 := mul_le_mul hinv_rt_le1 hexp_le1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  -- Case 1: small `k < 16`
  by_cases hk16 : k < 16
  · have hbin_le1 : ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hle : Nat.choose k m ≤ 2 ^ k := by
        calc Nat.choose k m ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose k j := by
              by_cases hmk : m ≤ k
              · exact Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
              · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
          _ = 2 ^ k := Nat.sum_range_choose k
      exact_mod_cast hle
    have hdiff_le1 : |((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k - G| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k by positivity]
    have h1_le : (1 : ℝ) ≤ 64 / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have : (k : ℝ) ≤ 16 := by exact_mod_cast (le_of_lt hk16)
      linarith
    linarith
  -- Case 2: `m > k` or tail `|2 m - k| ≥ k / 2`
  by_cases htail : k < m ∨ (k : ℝ) / 2 ≤ |d|
  · have hG_tail : G ≤ 8 / (k : ℝ) := by
      have hd_ge : (k : ℝ) / 2 ≤ |d| := by
        rcases htail with hgt | hge
        · have hm_ge : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
          have : (k : ℝ) ≤ d := by dsimp only [d]; linarith
          rw [abs_of_nonneg (by linarith)]
          linarith
        · exact hge
      have hsq_ge : (k : ℝ) / 8 ≤ d ^ 2 / (2 * (k : ℝ)) := by
        have h1 : ((k : ℝ) / 2) ^ 2 ≤ d ^ 2 := by
          rw [← sq_abs d]; exact pow_le_pow_left₀ (by positivity) hd_ge 2
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hexp_le : Real.exp (-(d ^ 2 / (2 * (k : ℝ)))) ≤ 8 / (k : ℝ) := by
        have h1 : Real.exp (-(d ^ 2 / (2 * (k : ℝ)))) ≤ Real.exp (-((k : ℝ) / 8)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 := (mul_exp_neg_le (show 0 ≤ (k : ℝ) / 8 by positivity)).1
        have h3 : Real.exp (-((k : ℝ) / 8)) ≤ 8 / (k : ℝ) := by
          rw [le_div_iff₀ hk_pos]; linarith
        linarith
      calc G ≤ 1 * (8 / (k : ℝ)) := mul_le_mul hinv_rt_le1 hexp_le (by positivity) zero_le_one
        _ = 8 / (k : ℝ) := one_mul _
    have hbin_tail : ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ 16 / (k : ℝ) := by
      by_cases hmk : m ≤ k
      · have hd_ge : (k : ℝ) / 2 ≤ |d| := htail.resolve_left (by omega)
        exact binom_tail_le_inv_k hk hmk hd_ge
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp; positivity
    have hbin_nn : 0 ≤ ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k := by positivity
    have h16_le : 16 / (k : ℝ) ≤ 64 / (k : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    have h8_le : 8 / (k : ℝ) ≤ 64 / (k : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    rw [abs_le]
    constructor <;> linarith
  -- Case 3 (Central window): `k ≥ 16`, `m ≤ k`, and `|2 m - k| < k / 2`
  push Not at hk16 htail
  exact binomial_local_clt_central hk16 htail.1 htail.2

/-- Helper for Term 2 of `gaussian_rescale_diff`. -/
private lemma gaussian_rescale_diff_term2 {A B Δ : ℝ}
    (hA : 1 ≤ A) (hB_lo : (3 / 4 : ℝ) * A ≤ B) (hB_hi : B ≤ (5 / 4 : ℝ) * A)
    (hΔ_bound : |B - A| ≤ 2 * |Δ| + 2) :
    (1 / Real.sqrt (Real.pi * A / 2)) *
      |Real.exp (-(Δ ^ 2 / (2 * B))) - Real.exp (-(Δ ^ 2 / (2 * A)))| ≤ 30 / A := by
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hinvA : 1 / Real.sqrt (Real.pi * A / 2) ≤ 1 / Real.sqrt A :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_le_sqrt (by nlinarith))
  set u1 : ℝ := Δ ^ 2 / (2 * B)
  set u2 : ℝ := Δ ^ 2 / (2 * A)
  have hu_min : (4 / 5 : ℝ) * u2 ≤ min u1 u2 := by
    rw [le_min_iff]
    refine ⟨?_, by linarith [show 0 ≤ u2 by positivity]⟩
    dsimp only [u1, u2]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg Δ]
  have hexp_lip : |Real.exp (-u1) - Real.exp (-u2)| ≤ |u1 - u2| * Real.exp (-(min u1 u2)) := by
    have haux : ∀ a b : ℝ, a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ (b - a) * Real.exp (-a) := by
      intro a b hab
      have h1 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have h2 : 1 - Real.exp (-(b - a)) ≤ b - a := by
        linarith [Real.add_one_le_exp (-(b - a))]
      rw [h1]
      nlinarith [Real.exp_pos (-a)]
    rcases le_total u1 u2 with h12 | h21
    · rw [min_eq_left h12, abs_of_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -u2 ≤ -u1)]),
        abs_of_nonpos (by linarith), neg_sub]
      exact haux u1 u2 h12
    · rw [min_eq_right h21, abs_of_nonpos (by linarith [Real.exp_le_exp.mpr (by linarith : -u1 ≤ -u2)]),
        neg_sub, abs_of_nonneg (by linarith)]
      exact haux u2 u1 h21
  have hdiff_u : |u1 - u2| = Δ ^ 2 * |B - A| / (2 * A * B) := by
    have heq : u1 - u2 = Δ ^ 2 * (A - B) / (2 * A * B) := by
      dsimp only [u1, u2]; field_simp [ne_of_gt hA_pos, ne_of_gt hB_pos]
    rw [heq, abs_div, abs_mul, abs_of_nonneg (sq_nonneg Δ), abs_sub_comm,
      abs_of_pos (mul_pos (mul_pos (by norm_num) hA_pos) hB_pos)]
  have hexp_bound : |u1 - u2| * Real.exp (-(min u1 u2)) ≤ 30 / Real.sqrt A := by
    have h1 : Real.exp (-(min u1 u2)) ≤ Real.exp (-((4 / 5 : ℝ) * u2)) :=
      Real.exp_le_exp.mpr (by linarith)
    set w : ℝ := (4 / 5 : ℝ) * u2
    have hw_nn : 0 ≤ w := by positivity
    have hdec := mul_exp_neg_le hw_nn
    have hΔ2_exp : Δ ^ 2 * Real.exp (-w) ≤ (5 / 2 : ℝ) * A := by
      have : Δ ^ 2 * Real.exp (-w) = ((5 / 2 : ℝ) * A) * (w * Real.exp (-w)) := by
        dsimp only [w, u2]; field_simp [ne_of_gt hA_pos]; ring
      rw [this]; nlinarith [hdec.1, hA_pos]
    have hΔ3_exp : Δ ^ 2 * |Δ| * Real.exp (-w) ≤ 10 * A * Real.sqrt A := by
      have hsq : (Δ ^ 2 * |Δ| * Real.exp (-w)) ^ 2 ≤ (10 * A * Real.sqrt A) ^ 2 := by
        have hΔ4_exp : Δ ^ 4 * Real.exp (-w) ≤ 2 * ((5 / 2 : ℝ) * A) ^ 2 := by
          have : Δ ^ 4 * Real.exp (-w) = ((5 / 2 : ℝ) * A) ^ 2 * (w ^ 2 * Real.exp (-w)) := by
            dsimp only [w, u2]; field_simp [ne_of_gt hA_pos]; ring
          rw [this]
          have := mul_le_mul_of_nonneg_left hdec.2 (sq_nonneg ((5 / 2 : ℝ) * A))
          linarith only [this]
        have hmul := mul_le_mul hΔ2_exp hΔ4_exp (by positivity) (by positivity)
        have hLHS : (Δ ^ 2 * |Δ| * Real.exp (-w)) ^ 2 = (Δ ^ 2 * Real.exp (-w)) * (Δ ^ 4 * Real.exp (-w)) := by
          rw [mul_pow, mul_pow, sq_abs]; ring
        have hRHS : (10 * A * Real.sqrt A) ^ 2 = 100 * A ^ 3 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hA_pos)]; ring
        have hmid_eq : (5 / 2 : ℝ) * A * (2 * ((5 / 2 : ℝ) * A) ^ 2) = (125 / 4 : ℝ) * A ^ 3 := by ring
        have hA3_pos : 0 < A ^ 3 := pow_pos hA_pos 3
        rw [hLHS, hRHS]
        linarith only [hmul, hmid_eq, hA3_pos]
      have hrt := Real.sqrt_le_sqrt hsq
      have h1' : Real.sqrt ((Δ ^ 2 * |Δ| * Real.exp (-w)) ^ 2) = Δ ^ 2 * |Δ| * Real.exp (-w) :=
        Real.sqrt_sq (mul_nonneg (mul_nonneg (sq_nonneg Δ) (abs_nonneg Δ)) (le_of_lt (Real.exp_pos _)))
      have h2' : Real.sqrt ((10 * A * Real.sqrt A) ^ 2) = 10 * A * Real.sqrt A :=
        Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hA_pos)) (Real.sqrt_nonneg A))
      linarith only [hrt, h1', h2']
    have hrt1 : 1 ≤ Real.sqrt A := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
    have hnum : Δ ^ 2 * |B - A| * Real.exp (-w) ≤ 25 * A * Real.sqrt A := by
      calc Δ ^ 2 * |B - A| * Real.exp (-w)
          ≤ Δ ^ 2 * (2 * |Δ| + 2) * Real.exp (-w) := by gcongr
        _ = 2 * (Δ ^ 2 * |Δ| * Real.exp (-w)) + 2 * (Δ ^ 2 * Real.exp (-w)) := by ring
        _ ≤ 2 * (10 * A * Real.sqrt A) + 2 * ((5 / 2 : ℝ) * A) := by linarith only [hΔ3_exp, hΔ2_exp]
        _ ≤ 25 * A * Real.sqrt A := by nlinarith only [hA_pos, hrt1]
    have hden : (3 / 2 : ℝ) * A ^ 2 ≤ 2 * A * B := by nlinarith only [hA_pos, hB_lo]
    calc |u1 - u2| * Real.exp (-(min u1 u2))
        ≤ |u1 - u2| * Real.exp (-w) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (Δ ^ 2 * |B - A| * Real.exp (-w)) / (2 * A * B) := by rw [hdiff_u]; ring
      _ ≤ (25 * A * Real.sqrt A) / ((3 / 2 : ℝ) * A ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ ≤ 30 / Real.sqrt A := by
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hA_pos)]
          have : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt (le_of_lt hA_pos)
          nlinarith only [this, hA_pos]
  calc (1 / Real.sqrt (Real.pi * A / 2)) *
          |Real.exp (-(Δ ^ 2 / (2 * B))) - Real.exp (-(Δ ^ 2 / (2 * A)))|
      ≤ (1 / Real.sqrt A) * (30 / Real.sqrt A) :=
        mul_le_mul hinvA (le_trans hexp_lip hexp_bound) (abs_nonneg _) (by positivity)
    _ = 30 / A := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hA_pos)]

/-- Elementary Gaussian rescaling lemma used to deduce both `negBinomial_local_clt` and
`std_local_clt` directly from `binomial_local_clt`!
For real `A > 0` (`A` = target center `2 k` or `2 k / 3`), `B > 0` (`B = M` or `k - m`),
with `|B - A| ≤ A / 4` and `r = B - A`:
`|(1 / √(π B / 2)) * exp(-Δ^2 / (2 B)) - (1 / √(π A / 2)) * exp(-Δ^2 / (2 A))| ≤ ...`. -/
private lemma gaussian_rescale_diff {A B Δ : ℝ} (hA : 1 ≤ A)
    (hB_lo : (3 / 4 : ℝ) * A ≤ B) (hB_hi : B ≤ (5 / 4 : ℝ) * A)
    (hΔ_bound : |B - A| ≤ 2 * |Δ| + 2) :
    |(1 / Real.sqrt (Real.pi * B / 2)) * Real.exp (-(Δ ^ 2 / (2 * B))) -
      (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-(Δ ^ 2 / (2 * A)))| ≤ 40 / A := by
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  set r : ℝ := (B - A) / A
  have hr_abs : |r| ≤ 1 / 4 := by
    dsimp only [r]
    rw [abs_div, abs_of_pos hA_pos, div_le_iff₀ hA_pos, abs_le]
    constructor <;> linarith
  have hinvA : 1 / Real.sqrt (Real.pi * A / 2) ≤ 1 / Real.sqrt A :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_le_sqrt (by nlinarith))
  -- Split into `|Δ| ≥ A / 4` (both Gaussians tiny) vs `|Δ| < A / 4`
  set GA : ℝ := (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-(Δ ^ 2 / (2 * A)))
  set GB : ℝ := (1 / Real.sqrt (Real.pi * B / 2)) * Real.exp (-(Δ ^ 2 / (2 * B)))
  have hinvA1 : 1 / Real.sqrt (Real.pi * A / 2) ≤ 1 := by
    have h1 : 1 ≤ Real.sqrt A := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
    exact le_trans hinvA (div_le_one_of_le₀ h1 (Real.sqrt_nonneg _))
  have hinvB_le : 1 / Real.sqrt (Real.pi * B / 2) ≤ 2 / Real.sqrt A := by
    have h1 : Real.sqrt A / 2 ≤ Real.sqrt (Real.pi * B / 2) := by
      have hsq : (Real.sqrt A / 2) ^ 2 ≤ Real.pi * B / 2 := by
        rw [div_pow, Real.sq_sqrt (le_of_lt hA_pos)]; nlinarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at hrt
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr hA_pos)]
    linarith
  have hinvB2 : 1 / Real.sqrt (Real.pi * B / 2) ≤ 2 := by
    have h1 : 1 ≤ Real.sqrt A := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
    exact le_trans hinvB_le (by rw [div_le_iff₀ (Real.sqrt_pos.mpr hA_pos)]; linarith)
  by_cases hΔ_big : A / 4 ≤ |Δ|
  · have hGA : GA ≤ 32 / A := by
      have hsq : A / 32 ≤ Δ ^ 2 / (2 * A) := by
        have h1 : (A / 4) ^ 2 ≤ Δ ^ 2 := by
          rw [← sq_abs Δ]; exact pow_le_pow_left₀ (by positivity) hΔ_big 2
        rw [le_div_iff₀ (by positivity)]; linarith
      have hexp : Real.exp (-(Δ ^ 2 / (2 * A))) ≤ 32 / A := by
        have h1 := Real.exp_le_exp.mpr (show -(Δ ^ 2 / (2 * A)) ≤ -(A / 32) by linarith)
        have h2 := (mul_exp_neg_le (show 0 ≤ A / 32 by positivity)).1
        have h3 : Real.exp (-(A / 32)) ≤ 32 / A := by rw [le_div_iff₀ hA_pos]; linarith
        linarith
      calc GA ≤ 1 * (32 / A) := mul_le_mul hinvA1 hexp (by positivity) zero_le_one
        _ = 32 / A := one_mul _
    have hGB : GB ≤ 40 / A := by
      have hsq : A / 40 ≤ Δ ^ 2 / (2 * B) := by
        have h1 : (A / 4) ^ 2 ≤ Δ ^ 2 := by
          rw [← sq_abs Δ]; exact pow_le_pow_left₀ (by positivity) hΔ_big 2
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      have hexp : Real.exp (-(Δ ^ 2 / (2 * B))) ≤ 40 / A := by
        have h1 := Real.exp_le_exp.mpr (show -(Δ ^ 2 / (2 * B)) ≤ -(A / 40) by linarith)
        have h2 := (mul_exp_neg_le (show 0 ≤ A / 40 by positivity)).1
        have h3 : Real.exp (-(A / 40)) ≤ 40 / A := by rw [le_div_iff₀ hA_pos]; linarith
        linarith
      -- Actually `GB ≤ 2 * (40 / A) = 80 / A`, wait: tighten with `B ≤ 5 A / 4` → `1/√(π B / 2) ≤ 1` when `B ≥ 2/π`!
      have hinvB1 : 1 / Real.sqrt (Real.pi * B / 2) ≤ 1 := by
        have hge1 : 1 ≤ Real.pi * B / 2 := by nlinarith [Real.pi_gt_three, hB_lo, hA]
        have hrt1 : 1 ≤ Real.sqrt (Real.pi * B / 2) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (Real.pi * B / 2) := Real.sqrt_le_sqrt hge1
        exact div_le_one_of_le₀ hrt1 (Real.sqrt_nonneg _)
      calc GB ≤ 1 * (40 / A) := mul_le_mul hinvB1 hexp (by positivity) zero_le_one
        _ = 40 / A := one_mul _
    have h32_le : 32 / A ≤ 40 / A := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hA_pos)
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ GA by positivity, show 0 ≤ GB by positivity]
  · -- Central region `|Δ| < A / 4`
    push Not at hΔ_big
    -- Split `GB - GA = (prefB - prefA) * expB + prefA * (expB - expA)`
    have hpref_diff : |1 / Real.sqrt (Real.pi * B / 2) - 1 / Real.sqrt (Real.pi * A / 2)| ≤
        |B - A| / (A * Real.sqrt A) := by
      have hrtA_pos : 0 < Real.sqrt (Real.pi * A / 2) := Real.sqrt_pos.mpr (by positivity)
      have hrtB_pos : 0 < Real.sqrt (Real.pi * B / 2) := Real.sqrt_pos.mpr (by positivity)
      have hdiff_eq : 1 / Real.sqrt (Real.pi * B / 2) - 1 / Real.sqrt (Real.pi * A / 2) =
          (Real.pi / 2) * (A - B) /
            (Real.sqrt (Real.pi * B / 2) * Real.sqrt (Real.pi * A / 2) *
              (Real.sqrt (Real.pi * A / 2) + Real.sqrt (Real.pi * B / 2))) := by
        have hnum : (Real.sqrt (Real.pi * A / 2) - Real.sqrt (Real.pi * B / 2)) *
            (Real.sqrt (Real.pi * A / 2) + Real.sqrt (Real.pi * B / 2)) =
            (Real.pi / 2) * (A - B) := by
          have := Real.sq_sqrt (show 0 ≤ Real.pi * A / 2 by positivity)
          have := Real.sq_sqrt (show 0 ≤ Real.pi * B / 2 by positivity)
          nlinarith
        have hsum_pos : 0 < Real.sqrt (Real.pi * A / 2) + Real.sqrt (Real.pi * B / 2) := by positivity
        field_simp [ne_of_gt hrtA_pos, ne_of_gt hrtB_pos, ne_of_gt hsum_pos]
        linarith
      have hsum_pos : 0 < Real.sqrt (Real.pi * A / 2) + Real.sqrt (Real.pi * B / 2) := by positivity
      rw [hdiff_eq, abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2), abs_sub_comm,
        abs_of_pos (mul_pos (mul_pos hrtB_pos hrtA_pos) hsum_pos)]
      have hrtB_ge : Real.sqrt (3 / 4 * (Real.pi * A / 2)) ≤ Real.sqrt (Real.pi * B / 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have hdenom_ge : (Real.pi / 2) * (A * Real.sqrt A) ≤
          Real.sqrt (Real.pi * B / 2) * Real.sqrt (Real.pi * A / 2) *
            (Real.sqrt (Real.pi * A / 2) + Real.sqrt (Real.pi * B / 2)) := by
        have hrtAB : Real.sqrt (3 / 4) * (Real.pi * A / 2) ≤
            Real.sqrt (Real.pi * B / 2) * Real.sqrt (Real.pi * A / 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          have hsq : (Real.sqrt (3 / 4) * (Real.pi * A / 2)) ^ 2 ≤ (Real.pi * B / 2) * (Real.pi * A / 2) := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity)] at hrt
        have hsum_ge : (1 + Real.sqrt (3 / 4)) * Real.sqrt A ≤
            Real.sqrt (Real.pi * A / 2) + Real.sqrt (Real.pi * B / 2) := by
          have h1 : Real.sqrt A ≤ Real.sqrt (Real.pi * A / 2) := Real.sqrt_le_sqrt (by nlinarith)
          have h2 : Real.sqrt (3 / 4) * Real.sqrt A ≤ Real.sqrt (Real.pi * B / 2) := by
            rw [← Real.sqrt_mul (by norm_num)]
            exact Real.sqrt_le_sqrt (by nlinarith)
          linarith
        have hprod_ge1 : (1 : ℝ) ≤ Real.sqrt (3 / 4) * (1 + Real.sqrt (3 / 4)) := by
          have h34_ge : (4 / 5 : ℝ) ≤ Real.sqrt (3 / 4) := by
            have hsq : (4 / 5 : ℝ) ^ 2 ≤ 3 / 4 := by norm_num
            have := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (by norm_num)] at this
          nlinarith
        calc (Real.pi / 2) * (A * Real.sqrt A)
            = 1 * ((Real.pi * A / 2) * Real.sqrt A) := by ring
          _ ≤ (Real.sqrt (3 / 4) * (1 + Real.sqrt (3 / 4))) * ((Real.pi * A / 2) * Real.sqrt A) :=
              mul_le_mul_of_nonneg_right hprod_ge1 (by positivity)
          _ = (Real.sqrt (3 / 4) * (Real.pi * A / 2)) * ((1 + Real.sqrt (3 / 4)) * Real.sqrt A) := by ring
          _ ≤ (Real.sqrt (Real.pi * B / 2) * Real.sqrt (Real.pi * A / 2)) *
                (Real.sqrt (Real.pi * A / 2) + Real.sqrt (Real.pi * B / 2)) :=
              mul_le_mul hrtAB hsum_ge (by positivity) (by positivity)
      rw [div_le_div_iff₀ (mul_pos (mul_pos hrtB_pos hrtA_pos) hsum_pos) (by positivity)]
      calc (Real.pi / 2) * |B - A| * (A * Real.sqrt A)
          = |B - A| * ((Real.pi / 2) * (A * Real.sqrt A)) := by ring
        _ ≤ |B - A| * (Real.sqrt (Real.pi * B / 2) * Real.sqrt (Real.pi * A / 2) *
              (Real.sqrt (Real.pi * A / 2) + Real.sqrt (Real.pi * B / 2))) :=
            mul_le_mul_of_nonneg_left hdenom_ge (abs_nonneg _)
    -- Term 1: `|prefB - prefA| * exp(-Δ^2 / (2 B)) ≤ 10 / A`
    have hterm1 : |1 / Real.sqrt (Real.pi * B / 2) - 1 / Real.sqrt (Real.pi * A / 2)| *
        Real.exp (-(Δ ^ 2 / (2 * B))) ≤ 10 / A := by
      have hdec := mul_exp_neg_le (show 0 ≤ Δ ^ 2 / (2 * B) by positivity)
      have hΔ_exp : |Δ| * Real.exp (-(Δ ^ 2 / (2 * B))) ≤ 2 * Real.sqrt A := by
        have hsq : (|Δ| * Real.exp (-(Δ ^ 2 / (2 * B)))) ^ 2 ≤ (2 * Real.sqrt A) ^ 2 := by
          rw [mul_pow, sq_abs, ← Real.exp_nat_mul, mul_pow, Real.sq_sqrt (le_of_lt hA_pos)]
          have h1 : Real.exp (2 * -(Δ ^ 2 / (2 * B))) ≤ Real.exp (-(Δ ^ 2 / (2 * B))) :=
            Real.exp_le_exp.mpr (by linarith [show 0 ≤ Δ ^ 2 / (2 * B) by positivity])
          have h2 : Δ ^ 2 * Real.exp (-(Δ ^ 2 / (2 * B))) ≤ 2 * B := by
            have h2a := hdec.1
            have : Δ ^ 2 * Real.exp (-(Δ ^ 2 / (2 * B))) =
                (2 * B) * ((Δ ^ 2 / (2 * B)) * Real.exp (-(Δ ^ 2 / (2 * B)))) := by
              field_simp [ne_of_gt hB_pos]
            rw [this]
            nlinarith [hB_pos, h2a]
          have h3 : Δ ^ 2 * Real.exp (2 * -(Δ ^ 2 / (2 * B))) ≤ Δ ^ 2 * Real.exp (-(Δ ^ 2 / (2 * B))) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg Δ)
          linarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
      have hexp1 : Real.exp (-(Δ ^ 2 / (2 * B))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have h1 : |B - A| * Real.exp (-(Δ ^ 2 / (2 * B))) ≤ 6 * Real.sqrt A := by
        have hrt1 : 1 ≤ Real.sqrt A := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt A := Real.sqrt_le_sqrt hA
        calc |B - A| * Real.exp (-(Δ ^ 2 / (2 * B)))
            ≤ (2 * |Δ| + 2) * Real.exp (-(Δ ^ 2 / (2 * B))) :=
              mul_le_mul_of_nonneg_right hΔ_bound (by positivity)
          _ = 2 * (|Δ| * Real.exp (-(Δ ^ 2 / (2 * B)))) + 2 * Real.exp (-(Δ ^ 2 / (2 * B))) := by ring
          _ ≤ 2 * (2 * Real.sqrt A) + 2 * 1 := by linarith
          _ ≤ 6 * Real.sqrt A := by linarith
      calc |1 / Real.sqrt (Real.pi * B / 2) - 1 / Real.sqrt (Real.pi * A / 2)| *
              Real.exp (-(Δ ^ 2 / (2 * B)))
          ≤ (|B - A| / (A * Real.sqrt A)) * Real.exp (-(Δ ^ 2 / (2 * B))) :=
            mul_le_mul_of_nonneg_right hpref_diff (by positivity)
        _ = (|B - A| * Real.exp (-(Δ ^ 2 / (2 * B)))) / (A * Real.sqrt A) := by ring
        _ ≤ (6 * Real.sqrt A) / (A * Real.sqrt A) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = 6 / A := by field_simp [ne_of_gt (Real.sqrt_pos.mpr hA_pos)]
        _ ≤ 10 / A := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hA_pos)
    -- Term 2: `prefA * |exp(-Δ^2/(2 B)) - exp(-Δ^2/(2 A))| ≤ 30 / A`
    have hterm2 : (1 / Real.sqrt (Real.pi * A / 2)) *
        |Real.exp (-(Δ ^ 2 / (2 * B))) - Real.exp (-(Δ ^ 2 / (2 * A)))| ≤ 30 / A :=
      gaussian_rescale_diff_term2 hA hB_lo hB_hi hΔ_bound
    have htri : |GB - GA| ≤
        |1 / Real.sqrt (Real.pi * B / 2) - 1 / Real.sqrt (Real.pi * A / 2)| *
          Real.exp (-(Δ ^ 2 / (2 * B))) +
        (1 / Real.sqrt (Real.pi * A / 2)) *
          |Real.exp (-(Δ ^ 2 / (2 * B))) - Real.exp (-(Δ ^ 2 / (2 * A)))| := by
      have hsplit : GB - GA =
          (1 / Real.sqrt (Real.pi * B / 2) - 1 / Real.sqrt (Real.pi * A / 2)) *
            Real.exp (-(Δ ^ 2 / (2 * B))) +
          (1 / Real.sqrt (Real.pi * A / 2)) *
            (Real.exp (-(Δ ^ 2 / (2 * B))) - Real.exp (-(Δ ^ 2 / (2 * A)))) := by
        dsimp only [GA, GB]; ring
      rw [hsplit]
      calc _ ≤ |(1 / Real.sqrt (Real.pi * B / 2) - 1 / Real.sqrt (Real.pi * A / 2)) *
                  Real.exp (-(Δ ^ 2 / (2 * B)))| +
                |(1 / Real.sqrt (Real.pi * A / 2)) *
                  (Real.exp (-(Δ ^ 2 / (2 * B))) - Real.exp (-(Δ ^ 2 / (2 * A))))| := abs_add_le _ _
        _ = _ := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul,
              abs_of_pos (by positivity : 0 < 1 / Real.sqrt (Real.pi * A / 2))]
    have h40 : 10 / A + 30 / A = 40 / A := by ring
    linarith only [htri, hterm1, hterm2, h40]

/-- **Uniform `O(k^{-1})` Negative Binomial Local CLT (`negBinomial_local_clt`)**:
for ALL `k ≥ 1` and ALL `M ≥ k`,
`|Nat.choose (M - 1) (k - 1) / 2^M - (1 / √(4 π k)) exp(-(M - 2 k)^2 / (4 k))| ≤ C_nb / k`. -/
theorem negBinomial_local_clt :
    ∃ C_nb : ℝ, 0 < C_nb ∧ ∀ k M : ℕ, 1 ≤ k → k ≤ M →
      |((Nat.choose (M - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ M -
        (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
          Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤
        C_nb / (k : ℝ) := by
  obtain ⟨C_bin, hCbin_pos, hbin⟩ := binomial_local_clt
  refine ⟨C_bin + 100, by linarith, fun k M hk hkM => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hM_ge_k : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
  -- Exact identity: `choose (M - 1) (k - 1) / 2^M = (k / M) * (choose M k / 2^M)`
  have hnb_eq : ((Nat.choose (M - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ M =
      ((k : ℝ) / (M : ℝ)) * (((Nat.choose M k : ℕ) : ℝ) / (2 : ℝ) ^ M) := by
    have hnat : M * Nat.choose (M - 1) (k - 1) = k * Nat.choose M k := by
      have h1 := Nat.add_one_mul_choose_eq (M - 1) (k - 1)
      rw [show M - 1 + 1 = M by omega, show k - 1 + 1 = k by omega] at h1
      linarith
    have hR : (M : ℝ) * ((Nat.choose (M - 1) (k - 1) : ℕ) : ℝ) =
        (k : ℝ) * ((Nat.choose M k : ℕ) : ℝ) := by exact_mod_cast hnat
    field_simp [ne_of_gt hM_pos]
    linarith
  -- Step 1: apply `binomial_local_clt` at `(M, k)`
  have hstep1 :
      |((Nat.choose (M - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ M -
        ((k : ℝ) / (M : ℝ)) * (1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) *
          Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (2 * (M : ℝ))))| ≤ C_bin / (k : ℝ) := by
    have hb := hbin M k (by omega)
    have hsq : (2 * (k : ℝ) - (M : ℝ)) ^ 2 = ((M : ℝ) - 2 * (k : ℝ)) ^ 2 := by ring
    rw [hsq] at hb
    rw [hnb_eq, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (div_pos hk_pos hM_pos)]
    have hkM_le1 : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hM_ge_k
    have hC_le : C_bin / (M : ℝ) ≤ C_bin / (k : ℝ) :=
      div_le_div_of_nonneg_left (le_of_lt hCbin_pos) hk_pos hM_ge_k
    calc ((k : ℝ) / (M : ℝ)) * _ ≤ 1 * (C_bin / (M : ℝ)) :=
          mul_le_mul hkM_le1 hb (abs_nonneg _) zero_le_one
      _ ≤ C_bin / (k : ℝ) := by linarith
  -- Step 2: compare `(k / M) * G_M` against `(1 / 2) * G_{2k} = (1 / √(4 π k)) * exp(-(M - 2k)^2 / (4 k))`
  set Δ : ℝ := (M : ℝ) - 2 * (k : ℝ)
  have hG2k_eq : (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) * Real.exp (-(Δ ^ 2 / (4 * (k : ℝ)))) =
      (1 / 2 : ℝ) * ((1 / Real.sqrt (Real.pi * (2 * (k : ℝ)) / 2)) *
        Real.exp (-(Δ ^ 2 / (2 * (2 * (k : ℝ)))))) := by
    have hrt : Real.sqrt (4 * Real.pi * (k : ℝ)) = 2 * Real.sqrt (Real.pi * (2 * (k : ℝ)) / 2) := by
      have : 4 * Real.pi * (k : ℝ) = 2 ^ 2 * (Real.pi * (2 * (k : ℝ)) / 2) := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [hrt, show 2 * (2 * (k : ℝ)) = 4 * (k : ℝ) by ring]
    ring
  have hstep2 :
      |((k : ℝ) / (M : ℝ)) * (1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) *
          Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) -
        (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) * Real.exp (-(Δ ^ 2 / (4 * (k : ℝ))))| ≤
        100 / (k : ℝ) := by
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hM1R : (1 : ℝ) ≤ (M : ℝ) := le_trans hk1R hM_ge_k
    by_cases hmid : (3 / 4 : ℝ) * (2 * (k : ℝ)) ≤ (M : ℝ) ∧ (M : ℝ) ≤ (5 / 4 : ℝ) * (2 * (k : ℝ))
    · have hresc := gaussian_rescale_diff (A := 2 * (k : ℝ)) (B := (M : ℝ)) (Δ := Δ)
        (by linarith) hmid.1 hmid.2 (by dsimp only [Δ]; linarith [abs_nonneg ((M : ℝ) - 2 * (k : ℝ))])
      -- Also bound `|(k / M - 1 / 2)| * G_M ≤ 20 / k`
      have hfactor : |((k : ℝ) / (M : ℝ) - 1 / 2)| *
          ((1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ))))) ≤
          20 / (k : ℝ) := by
        have hdiff : (k : ℝ) / (M : ℝ) - 1 / 2 = -Δ / (2 * (M : ℝ)) := by
          dsimp only [Δ]; field_simp [ne_of_gt hM_pos]; ring
        rw [hdiff, abs_div, abs_neg, abs_of_pos (mul_pos (by norm_num) hM_pos)]
        have hdec := (mul_exp_neg_le (show 0 ≤ Δ ^ 2 / (2 * (M : ℝ)) by positivity)).1
        have hΔ_exp : |Δ| * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) ≤ Real.sqrt (2 * (M : ℝ)) := by
          have hsq : (|Δ| * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ))))) ^ 2 ≤ (Real.sqrt (2 * (M : ℝ))) ^ 2 := by
            rw [mul_pow, sq_abs, ← Real.exp_nat_mul, Real.sq_sqrt (by positivity)]
            have h1 : Real.exp (2 * -(Δ ^ 2 / (2 * (M : ℝ)))) ≤ Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) :=
              Real.exp_le_exp.mpr (by linarith [show 0 ≤ Δ ^ 2 / (2 * (M : ℝ)) by positivity])
            have h2 : Δ ^ 2 * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) ≤ 2 * (M : ℝ) := by
              have : Δ ^ 2 * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) =
                  (2 * (M : ℝ)) * ((Δ ^ 2 / (2 * (M : ℝ))) * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ))))) := by
                field_simp [ne_of_gt hM_pos]
              rw [this]; nlinarith [hM_pos, hdec]
            have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg Δ)
            linarith
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at hrt
        have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
        have hrt_cancel : Real.sqrt (2 * (M : ℝ)) / Real.sqrt (Real.pi * (M : ℝ) / 2) ≤ 2 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
          have hsq : 2 * (M : ℝ) ≤ (2 * Real.sqrt (Real.pi * (M : ℝ) / 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (by positivity)] at hrt
        calc |Δ| / (2 * (M : ℝ)) *
                (1 / Real.sqrt (Real.pi * (M : ℝ) / 2) * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))))
            = (|Δ| * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ))))) /
                (2 * (M : ℝ) * Real.sqrt (Real.pi * (M : ℝ) / 2)) := by ring
          _ ≤ Real.sqrt (2 * (M : ℝ)) / (2 * (M : ℝ) * Real.sqrt (Real.pi * (M : ℝ) / 2)) :=
              div_le_div_of_nonneg_right hΔ_exp (by positivity)
          _ = (Real.sqrt (2 * (M : ℝ)) / Real.sqrt (Real.pi * (M : ℝ) / 2)) / (2 * (M : ℝ)) := by ring
          _ ≤ 2 / (2 * (M : ℝ)) := div_le_div_of_nonneg_right hrt_cancel (by positivity)
          _ = 1 / (M : ℝ) := by field_simp [ne_of_gt hM_pos]
          _ ≤ 20 / (k : ℝ) := by rw [div_le_div_iff₀ hM_pos hk_pos]; linarith
      rw [hG2k_eq]
      have hsplit : ((k : ℝ) / (M : ℝ)) * (1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) *
            Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) -
          (1 / 2 : ℝ) * ((1 / Real.sqrt (Real.pi * (2 * (k : ℝ)) / 2)) *
            Real.exp (-(Δ ^ 2 / (2 * (2 * (k : ℝ)))))) =
          ((k : ℝ) / (M : ℝ) - 1 / 2) *
            ((1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ))))) +
          (1 / 2 : ℝ) *
            ((1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) -
             (1 / Real.sqrt (Real.pi * (2 * (k : ℝ)) / 2)) *
               Real.exp (-(Δ ^ 2 / (2 * (2 * (k : ℝ)))))) := by ring
      rw [hsplit]
      have htri := abs_add_le
        (((k : ℝ) / (M : ℝ) - 1 / 2) *
          ((1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ))))))
        ((1 / 2 : ℝ) *
          ((1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) * Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) -
           (1 / Real.sqrt (Real.pi * (2 * (k : ℝ)) / 2)) *
             Real.exp (-(Δ ^ 2 / (2 * (2 * (k : ℝ)))))))
      rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) *
        Real.exp (-(Δ ^ 2 / (2 * (M : ℝ))))), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
      have hresc' : (1 / 2 : ℝ) * (40 / (2 * (k : ℝ))) = 10 / (k : ℝ) := by ring
      have h30_le : 20 / (k : ℝ) + 10 / (k : ℝ) ≤ 100 / (k : ℝ) := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      linarith
    · -- Tail `|M - 2 k| > k / 2`: both terms are `≤ 50 / k`!
      have hΔ_ge : (k : ℝ) / 2 < |Δ| := by
        rw [not_and_or] at hmid
        rcases hmid with hlo | hhi
        · push Not at hlo; rw [abs_of_neg (by dsimp only [Δ]; linarith)]; dsimp only [Δ]; linarith
        · push Not at hhi; rw [abs_of_pos (by dsimp only [Δ]; linarith)]; dsimp only [Δ]; linarith
      have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
      have h1_le_rtM : 1 ≤ Real.sqrt (Real.pi * (M : ℝ) / 2) := by
        have : (1 : ℝ) ≤ Real.pi * (M : ℝ) / 2 := by nlinarith
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (Real.pi * (M : ℝ) / 2) := Real.sqrt_le_sqrt this
      have h1_le_rt4k : 1 ≤ Real.sqrt (4 * Real.pi * (k : ℝ)) := by
        have : (1 : ℝ) ≤ 4 * Real.pi * (k : ℝ) := by nlinarith
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (4 * Real.pi * (k : ℝ)) := Real.sqrt_le_sqrt this
      have htermB : (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) * Real.exp (-(Δ ^ 2 / (4 * (k : ℝ)))) ≤
          16 / (k : ℝ) := by
        have hsq : (k : ℝ) / 16 ≤ Δ ^ 2 / (4 * (k : ℝ)) := by
          have h1 : ((k : ℝ) / 2) ^ 2 ≤ Δ ^ 2 := by
            rw [← sq_abs Δ]; exact pow_le_pow_left₀ (by positivity) (le_of_lt hΔ_ge) 2
          rw [le_div_iff₀ (by positivity)]; linarith
        have hexp : Real.exp (-(Δ ^ 2 / (4 * (k : ℝ)))) ≤ 16 / (k : ℝ) := by
          have h1 := Real.exp_le_exp.mpr (show -(Δ ^ 2 / (4 * (k : ℝ))) ≤ -((k : ℝ) / 16) by linarith)
          have h2 := (mul_exp_neg_le (show 0 ≤ (k : ℝ) / 16 by positivity)).1
          have h3 : Real.exp (-((k : ℝ) / 16)) ≤ 16 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
          linarith
        calc (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) * Real.exp (-(Δ ^ 2 / (4 * (k : ℝ))))
            ≤ 1 * (16 / (k : ℝ)) := mul_le_mul (div_le_one_of_le₀ h1_le_rt4k (Real.sqrt_nonneg _))
              hexp (by positivity) zero_le_one
          _ = 16 / (k : ℝ) := one_mul _
      have htermA : ((k : ℝ) / (M : ℝ)) * (1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) *
          Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) ≤ 50 / (k : ℝ) := by
        have hsq : (k : ℝ) / 32 ≤ Δ ^ 2 / (2 * (M : ℝ)) := by
          by_cases hM4 : (M : ℝ) ≤ 4 * (k : ℝ)
          · have h1 : ((k : ℝ) / 2) ^ 2 ≤ Δ ^ 2 := by
              rw [← sq_abs Δ]; exact pow_le_pow_left₀ (by positivity) (le_of_lt hΔ_ge) 2
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          · push Not at hM4
            have h1 : (M : ℝ) / 2 ≤ Δ := by dsimp only [Δ]; linarith
            have h2 : ((M : ℝ) / 2) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
            rw [le_div_iff₀ (by positivity)]
            nlinarith
        have hexp : Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) ≤ 32 / (k : ℝ) := by
          have h1 := Real.exp_le_exp.mpr (show -(Δ ^ 2 / (2 * (M : ℝ))) ≤ -((k : ℝ) / 32) by linarith)
          have h2 := (mul_exp_neg_le (show 0 ≤ (k : ℝ) / 32 by positivity)).1
          have h3 : Real.exp (-((k : ℝ) / 32)) ≤ 32 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
          linarith
        have hkM_le1 : (k : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hM_ge_k
        have hpref_le1 : ((k : ℝ) / (M : ℝ)) * (1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) ≤ 1 := by
          calc ((k : ℝ) / (M : ℝ)) * (1 / Real.sqrt (Real.pi * (M : ℝ) / 2))
              ≤ 1 * 1 := mul_le_mul hkM_le1 (div_le_one_of_le₀ h1_le_rtM (Real.sqrt_nonneg _))
                (by positivity) zero_le_one
            _ = 1 := one_mul 1
        calc _ ≤ 1 * (32 / (k : ℝ)) := mul_le_mul hpref_le1 hexp (by positivity) zero_le_one
          _ ≤ 50 / (k : ℝ) := by rw [one_mul]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      have h50_le : 50 / (k : ℝ) ≤ 100 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      have h16_le : 16 / (k : ℝ) ≤ 100 / (k : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
      rw [abs_le]
      constructor <;> linarith [show (0 : ℝ) ≤ ((k : ℝ) / (M : ℝ)) * (1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) *
        Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))) by positivity,
        show (0 : ℝ) ≤ (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
          Real.exp (-(Δ ^ 2 / (4 * (k : ℝ)))) by positivity]
  have htri := abs_sub_le
    (((Nat.choose (M - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ M)
    (((k : ℝ) / (M : ℝ)) * (1 / Real.sqrt (Real.pi * (M : ℝ) / 2)) *
      Real.exp (-(Δ ^ 2 / (2 * (M : ℝ)))))
    ((1 / Real.sqrt (4 * Real.pi * (k : ℝ))) * Real.exp (-(Δ ^ 2 / (4 * (k : ℝ)))))
  have hsum : C_bin / (k : ℝ) + 100 / (k : ℝ) = (C_bin + 100) / (k : ℝ) := by ring
  linarith

/-- Exact closed-form 2-term Binomial PMF for standard Collatz `C^k` odd count on uniform `n mod 2^k`:
`stdOddPMF k m = C(k - m, m) / 2^(k - m) + (if 1 ≤ m then C(k - m, m - 1) / 2^(k - m + 1) else 0)`. -/
noncomputable def stdOddPMF (k m : ℕ) : ℝ :=
  if m ≤ k then
    ((Nat.choose (k - m) m : ℕ) : ℝ) / (2 : ℝ) ^ (k - m) +
      (if 1 ≤ m then ((Nat.choose (k - m) (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m + 1) else 0)
  else 0

theorem stdOddPMF_nonneg (k m : ℕ) : 0 ≤ stdOddPMF k m := by
  unfold stdOddPMF
  split_ifs <;> positivity

theorem stdOddPMF_zero (m : ℕ) : stdOddPMF 0 m = if m = 0 then 1 else 0 := by
  unfold stdOddPMF
  cases m with
  | zero => simp
  | succ m => simp

theorem stdOddPMF_one (m : ℕ) :
    stdOddPMF 1 m = if m = 0 then 1 / 2 else if m = 1 then 1 / 2 else 0 := by
  unfold stdOddPMF
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ m => simp

/-- Exact 2-step Pascal recurrence satisfied by `stdOddPMF`:
`stdOddPMF (k + 2) m = (1/2) * stdOddPMF (k + 1) m + (1/2) * (if 1 ≤ m then stdOddPMF k (m - 1) else 0)`. -/
theorem stdOddPMF_rec (k m : ℕ) :
    stdOddPMF (k + 2) m =
      (1 / 2 : ℝ) * stdOddPMF (k + 1) m +
      (1 / 2 : ℝ) * (if 1 ≤ m then stdOddPMF k (m - 1) else 0) := by
  cases m with
  | zero =>
    unfold stdOddPMF
    simp only [Nat.zero_le, show ¬ (1 ≤ 0) by decide, ↓reduceIte, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, add_zero, mul_zero, pow_succ]
    ring
  | succ m =>
    cases m with
    | zero =>
      unfold stdOddPMF
      have h1 : k + 2 - 1 = k + 1 := by omega
      have h2 : k + 1 - 1 = k := by omega
      simp only [show 1 ≤ k + 2 by omega, show 1 ≤ k + 1 by omega, show 0 ≤ k by omega,
        show (1 : ℕ) ≤ 1 by decide, show ¬ (1 ≤ 0) by decide, ↓reduceIte,
        Nat.sub_self, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, add_zero, h1, h2]
      rw [Nat.choose_one_right, Nat.choose_one_right]
      push_cast
      rw [pow_succ, pow_succ]
      ring
    | succ m =>
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub0 : m + 1 - 1 = m := by omega
      simp only [show 1 ≤ m + 2 by omega, ↓reduceIte, hsub1]
      unfold stdOddPMF
      by_cases hm : m + 2 ≤ k + 1
      · have hm2 : m + 2 ≤ k + 2 := by omega
        have hm0 : m + 1 ≤ k := by omega
        simp only [hm2, hm, hm0, show 1 ≤ m + 2 by omega, show 1 ≤ m + 1 by omega, ↓reduceIte,
          hsub1, hsub0]
        have heq1 : k + 2 - (m + 2) = k - m := by omega
        have heq2 : k + 1 - (m + 2) = k - m - 1 := by omega
        have heq3 : k - (m + 1) = k - m - 1 := by omega
        set r := k - m - 1
        have hr : k - m = r + 1 := by omega
        rw [heq1, heq2, heq3]
        change ((Nat.choose (k - m) (m + 2) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m) +
            ((Nat.choose (k - m) (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m + 1) =
          (1 / 2 : ℝ) * (((Nat.choose r (m + 2) : ℕ) : ℝ) / (2 : ℝ) ^ r +
            ((Nat.choose r (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1)) +
          (1 / 2 : ℝ) * (((Nat.choose r (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ r +
            ((Nat.choose r m : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1))
        rw [hr, Nat.choose_succ_succ r (m + 1), Nat.choose_succ_succ r m]
        push_cast
        rw [pow_succ (2 : ℝ) r, pow_succ (2 : ℝ) (r + 1), pow_succ (2 : ℝ) r]
        ring
      · by_cases hm2 : m + 2 = k + 2
        · have hk_eq : k = m := by omega
          rw [hk_eq]
          simp only [le_refl, show ¬ (m + 2 ≤ m + 1) by omega, show ¬ (m + 1 ≤ m) by omega,
            show 1 ≤ m + 2 by omega, hsub1, ↓reduceIte, Nat.sub_self, Nat.choose_zero_succ,
            Nat.cast_zero, zero_div, add_zero, mul_zero]
        · have hnot2 : ¬ (m + 2 ≤ k + 2) := by omega
          have hnot1 : ¬ (m + 2 ≤ k + 1) := by omega
          have hnot0 : ¬ (m + 1 ≤ k) := by omega
          simp only [hnot2, hnot1, hnot0, ↓reduceIte, mul_zero, add_zero]

private lemma collatzIter_mod_pow_two : ∀ k n₁ n₂ : ℕ,
    n₁ % 2 ^ k = n₂ % 2 ^ k → stdOddCount k n₁ = stdOddCount k n₂ := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro n₁ n₂ hmod
    have hpar : n₁ % 2 = n₂ % 2 := by
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have h1 : (n₁ % 2 ^ (k + 1)) % 2 = n₁ % 2 := by rw [hpow, Nat.mod_mul_right_mod]
      have h2 : (n₂ % 2 ^ (k + 1)) % 2 = n₂ % 2 := by rw [hpow, Nat.mod_mul_right_mod]
      rw [← h1, ← h2, hmod]
    simp only [stdOddCount, hpar]
    congr 1
    by_cases h0 : n₂ % 2 = 0
    · have h1 : n₁ % 2 = 0 := by omega
      have hs1 : collatzStep n₁ = n₁ / 2 := collatzStep_even h1
      have hs2 : collatzStep n₂ = n₂ / 2 := collatzStep_even h0
      rw [hs1, hs2]
      refine ih (n₁ / 2) (n₂ / 2) ?_
      have hdiv : ∀ n : ℕ, (n % 2 ^ (k + 1)) / 2 = (n / 2) % 2 ^ k := fun n => by
        rw [pow_succ, Nat.mod_mul_left_div_self]
      rw [← hdiv n₁, ← hdiv n₂, hmod]
    · have h1 : n₁ % 2 = 1 := by omega
      have h2 : n₂ % 2 = 1 := by omega
      have hs1 : collatzStep n₁ = 3 * n₁ + 1 := collatzStep_odd h1
      have hs2 : collatzStep n₂ = 3 * n₂ + 1 := collatzStep_odd h2
      rw [hs1, hs2]
      refine ih (3 * n₁ + 1) (3 * n₂ + 1) ?_
      have hmodk : n₁ % 2 ^ k = n₂ % 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        have h1' : (n₁ % 2 ^ (k + 1)) % 2 ^ k = n₁ % 2 ^ k := by rw [hpow, Nat.mod_mul_right_mod]
        have h2' : (n₂ % 2 ^ (k + 1)) % 2 ^ k = n₂ % 2 ^ k := by rw [hpow, Nat.mod_mul_right_mod]
        rw [← h1', ← h2', hmod]
      rw [Nat.add_mod, Nat.mul_mod, hmodk, ← Nat.mul_mod, ← Nat.add_mod]

/-- **Silver-Bullet Standard `C^k` Exact 2-Term Binomial PMF (`std_parity_oddCount_pmf_exact`)**:
for EVERY `k m : ℕ`, the exact fraction of residues `n ∈ Finset.range (2^k)` having
`stdOddCount k n = m` equals `stdOddPMF k m = C(k - m, m) / 2^(k - m) + C(k - m, m - 1) / 2^(k - m + 1)`
(ZERO Markov matrices!). -/
theorem std_parity_oddCount_pmf_exact (k m : ℕ) :
    (((Finset.range (2 ^ k)).filter (fun n => stdOddCount k n = m)).card : ℝ) / (2 : ℝ) ^ k =
      stdOddPMF k m := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    match k with
    | 0 =>
      rw [stdOddPMF_zero]
      simp only [pow_zero, Finset.range_one, div_one, stdOddCount]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp [Ne.symm hm0, hm0]
    | 1 =>
      rw [stdOddPMF_one]
      have h0 : stdOddCount 1 0 = 0 := rfl
      have h1 : stdOddCount 1 1 = 1 := rfl
      have hrange : Finset.range (2 ^ 1) = {0, 1} := by decide
      rw [hrange]
      by_cases hm0 : m = 0
      · subst hm0
        have hc : ((({0, 1} : Finset ℕ).filter (fun n => stdOddCount 1 n = 0)).card : ℕ) = 1 := by decide
        rw [hc]; norm_num
      · by_cases hm1 : m = 1
        · subst hm1
          have hc : ((({0, 1} : Finset ℕ).filter (fun n => stdOddCount 1 n = 1)).card : ℕ) = 1 := by decide
          rw [hc]; norm_num
        · simp [hm0, hm1, h0, h1, Ne.symm hm0, Ne.symm hm1]
    | k + 2 =>
      rw [stdOddPMF_rec k m]
      have hstep_even : ∀ q : ℕ, stdOddCount (k + 2) (2 * q) = stdOddCount (k + 1) q := by
        intro q
        have hpar : (2 * q) % 2 = 0 := by omega
        have hs : collatzStep (2 * q) = q := by rw [collatzStep_even hpar]; omega
        simp [stdOddCount, hs]
      have hstep_odd : ∀ q : ℕ, stdOddCount (k + 2) (2 * q + 1) = 1 + stdOddCount k (3 * q + 2) := by
        intro q
        have hpar1 : (2 * q + 1) % 2 = 1 := by omega
        have hs1 : collatzStep (2 * q + 1) = 6 * q + 4 := by
          rw [collatzStep_odd hpar1]; ring
        have hpar2 : (6 * q + 4) % 2 = 0 := by omega
        have hne2 : (6 * q + 4) % 2 ≠ 1 := by omega
        have hs2 : collatzStep (6 * q + 4) = 3 * q + 2 := by
          rw [collatzStep_even hpar2]; omega
        simp [stdOddCount, hpar1, hs1, hne2, hs2]
      -- Split `Finset.range (2^(k+2))` into even `2 q` (`q < 2^(k+1)`) and odd `2 q + 1` (`q < 2^(k+1)`)
      let S := (Finset.range (2 ^ (k + 2))).filter (fun n => stdOddCount (k + 2) n = m)
      let Se := S.filter (fun n => n % 2 = 0)
      let So := S.filter (fun n => n % 2 ≠ 0)
      have hsplit_card : Se.card + So.card = S.card :=
        Finset.card_filter_add_card_filter_not (s := S) (p := fun n => n % 2 = 0)
      have hcard_even : Se.card =
          ((Finset.range (2 ^ (k + 1))).filter (fun q => stdOddCount (k + 1) q = m)).card := by
        refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_filter] at hn
          have hS := Finset.mem_filter.mp hn.1
          have hlt := Finset.mem_range.mp hS.1
          have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
          have h2q : 2 * (n / 2) = n := by omega
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ?_⟩
          rw [← hstep_even (n / 2), h2q]
          exact hS.2
        · intro n₁ hn₁ n₂ hn₂ hdiv
          have h1 := (Finset.mem_filter.mp hn₁).2
          have h2 := (Finset.mem_filter.mp hn₂).2
          omega
        · intro q hq
          rw [Finset.mem_filter, Finset.mem_range] at hq
          have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
          refine ⟨2 * q, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨by omega, by rw [hstep_even q]; exact hq.2⟩, by omega⟩
      have hcard_odd : So.card =
          if 1 ≤ m then
            2 * ((Finset.range (2 ^ k)).filter (fun r => stdOddCount k r = m - 1)).card
          else 0 := by
        split_ifs with hm1
        · -- `q ↦ (3 * q + 2) % 2^k` is a `2`-to-`1` map from `range (2^(k+1))` to `range (2^k)`
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
          have hpow2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
          have hSo_eq : So.card =
              ((Finset.range (2 ^ (k + 1))).filter
                (fun q => stdOddCount k ((3 * q + 2) % 2 ^ k) = m - 1)).card := by
            refine Finset.card_bij (fun n _ => n / 2) ?_ ?_ ?_
            · intro n hn
              rw [Finset.mem_filter] at hn
              have hS := Finset.mem_filter.mp hn.1
              have hlt := Finset.mem_range.mp hS.1
              have h2q : 2 * (n / 2) + 1 = n := by omega
              rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, ?_⟩
              have hodd_eq := hstep_odd (n / 2)
              rw [h2q] at hodd_eq
              have hmod_eq := collatzIter_mod_pow_two k ((3 * (n / 2) + 2) % 2 ^ k) (3 * (n / 2) + 2)
                (Nat.mod_mod _ _)
              omega
            · intro n₁ hn₁ n₂ hn₂ hdiv
              have h1 := (Finset.mem_filter.mp hn₁).2
              have h2 := (Finset.mem_filter.mp hn₂).2
              omega
            · intro q hq
              rw [Finset.mem_filter, Finset.mem_range] at hq
              refine ⟨2 * q + 1, ?_, by omega⟩
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
              have hmod_eq := collatzIter_mod_pow_two k ((3 * q + 2) % 2 ^ k) (3 * q + 2)
                (Nat.mod_mod _ _)
              refine ⟨⟨by omega, ?_⟩, by omega⟩
              rw [hstep_odd q, ← hmod_eq, hq.2]
              omega
          -- Split `q < 2^(k+1)` into `q < 2^k` and `2^k ≤ q < 2^(k+1)`, each bijecting via `q ↦ (3 q + 2) % 2^k`
          let Q := (Finset.range (2 ^ (k + 1))).filter
            (fun q => stdOddCount k ((3 * q + 2) % 2 ^ k) = m - 1)
          let Q0 := Q.filter (fun q => q < 2 ^ k)
          let Q1 := Q.filter (fun q => ¬ (q < 2 ^ k))
          have hQ_split : Q0.card + Q1.card = Q.card :=
            Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => q < 2 ^ k)
          have hbij3 : ∀ a b : ℕ, a < 2 ^ k → b < 2 ^ k →
              (3 * a + 2) % 2 ^ k = (3 * b + 2) % 2 ^ k → a = b := by
            intro a b ha hb hmod
            have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
            have hdiff : ((2 ^ k : ℕ) : ℤ) ∣ 3 * ((a : ℤ) - (b : ℤ)) := by
              have h1 : ((3 * a + 2 : ℕ) : ℤ) % ((2 ^ k : ℕ) : ℤ) =
                  ((3 * b + 2 : ℕ) : ℤ) % ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hmod
              have h2 : ((2 ^ k : ℕ) : ℤ) ∣ ((3 * a + 2 : ℕ) : ℤ) - ((3 * b + 2 : ℕ) : ℤ) :=
                Int.dvd_iff_emod_eq_zero.mpr (by rw [Int.sub_emod, h1, sub_self, Int.zero_emod])
              convert h2 using 1; push_cast; ring
            have hcopZ : IsCoprime ((2 ^ k : ℕ) : ℤ) (3 : ℤ) := by exact_mod_cast hcop.symm.isCoprime
            obtain ⟨t, ht⟩ := hcopZ.dvd_of_dvd_mul_left hdiff
            have hlt1 : (a : ℤ) - (b : ℤ) < (2 ^ k : ℕ) := by omega
            have hlt2 : -((2 ^ k : ℕ) : ℤ) < (a : ℤ) - (b : ℤ) := by omega
            have hpos : (0 : ℤ) < (2 ^ k : ℕ) := by exact_mod_cast pow_pos (by norm_num : 0 < 2) k
            have ht0 : t = 0 := by nlinarith
            rw [ht0, mul_zero] at ht
            omega
          have hsurj3 : ∀ r < 2 ^ k, ∃ a < 2 ^ k, (3 * a + 2) % 2 ^ k = r := by
            have hinj : Function.Injective (fun a : Fin (2 ^ k) =>
                (⟨(3 * a.val + 2) % 2 ^ k, Nat.mod_lt _ (pow_pos (by norm_num) k)⟩ : Fin (2 ^ k))) :=
              fun a b h => Fin.ext (hbij3 a.val b.val a.isLt b.isLt (congrArg Fin.val h))
            have hsurj := Finite.injective_iff_surjective.mp hinj
            intro r hr
            obtain ⟨a, ha⟩ := hsurj ⟨r, hr⟩
            exact ⟨a.val, a.isLt, congrArg Fin.val ha⟩
          have hQ0_card : Q0.card =
              ((Finset.range (2 ^ k)).filter (fun r => stdOddCount k r = m - 1)).card := by
            refine Finset.card_bij (fun q _ => (3 * q + 2) % 2 ^ k) ?_ ?_ ?_
            · intro q hq
              rw [Finset.mem_filter] at hq
              have hQ := Finset.mem_filter.mp hq.1
              exact Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos (by norm_num) k)), hQ.2⟩
            · intro q₁ hq₁ q₂ hq₂ heq
              exact hbij3 q₁ q₂ (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2 heq
            · intro r hr
              rw [Finset.mem_filter, Finset.mem_range] at hr
              obtain ⟨a, ha, hmod⟩ := hsurj3 r hr.1
              refine ⟨a, ?_, hmod⟩
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨by omega, by rw [hmod]; exact hr.2⟩, ha⟩
          have hQ1_card : Q1.card = Q0.card := by
            refine Finset.card_bij (fun q _ => q - 2 ^ k) ?_ ?_ ?_
            · intro q hq
              rw [Finset.mem_filter] at hq
              have hQ := Finset.mem_filter.mp hq.1
              have hlt := Finset.mem_range.mp hQ.1
              have hge : 2 ^ k ≤ q := by omega
              have hmod : (3 * (q - 2 ^ k) + 2) % 2 ^ k = (3 * q + 2) % 2 ^ k := by
                have hq_eq : 3 * q + 2 = (3 * (q - 2 ^ k) + 2) + 2 ^ k * 3 := by omega
                rw [hq_eq, Nat.add_mul_mod_self_left]
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨by omega, by rw [hmod]; exact hQ.2⟩, by omega⟩
            · intro q₁ hq₁ q₂ hq₂ heq
              have h1 := (Finset.mem_filter.mp hq₁).2
              have h2 := (Finset.mem_filter.mp hq₂).2
              omega
            · intro q hq
              rw [Finset.mem_filter] at hq
              have hQ := Finset.mem_filter.mp hq.1
              have hlt := hq.2
              have hmod : (3 * (q + 2 ^ k) + 2) % 2 ^ k = (3 * q + 2) % 2 ^ k := by
                have : 3 * (q + 2 ^ k) + 2 = (3 * q + 2) + 2 ^ k * 3 := by ring
                rw [this, Nat.add_mul_mod_self_left]
              refine ⟨q + 2 ^ k, ?_, by omega⟩
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
              exact ⟨⟨by omega, by rw [hmod]; exact hQ.2⟩, by omega⟩
          rw [hSo_eq]
          change Q.card = _
          omega
        · -- `m = 0`: impossible for odd `n`
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro n hn hodd
          have hS := Finset.mem_filter.mp hn
          have h2q : 2 * (n / 2) + 1 = n := by omega
          have := hstep_odd (n / 2)
          rw [h2q, hS.2] at this
          omega
      have ih1 := ih (k + 1) (by omega) m
      have ih0 := ih k (by omega) (m - 1)
      change (S.card : ℝ) / (2 : ℝ) ^ (k + 2) = _
      rw [← hsplit_card, hcard_even, hcard_odd]
      split_ifs with hm1
      · push_cast
        rw [add_div]
        have h1 : (((Finset.range (2 ^ (k + 1))).filter (fun q => stdOddCount (k + 1) q = m)).card : ℝ) /
            (2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * stdOddPMF (k + 1) m := by
          rw [← ih1, pow_succ (2 : ℝ) (k + 1)]; ring
        have h2 : 2 * (((Finset.range (2 ^ k)).filter (fun r => stdOddCount k r = m - 1)).card : ℝ) /
            (2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) * stdOddPMF k (m - 1) := by
          rw [← ih0, pow_succ (2 : ℝ) (k + 1), pow_succ (2 : ℝ) k]; ring
        linarith
      · push_cast
        rw [add_zero, mul_zero, add_zero, ← ih1, pow_succ (2 : ℝ) (k + 1)]
        ring

/-- Exact closed-form mean of `stdOddPMF k`: `∑_{m ≤ k} m * stdOddPMF k m = k / 3 + (1/9) * (1 - (-1/2)^k)`. -/
theorem std_parity_oddCount_mean_exact (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), (m : ℝ) * stdOddPMF k m =
      (k : ℝ) / 3 + (1 / 9 : ℝ) * (1 - (-1 / 2 : ℝ) ^ k) := by
  have hsum_one : ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), stdOddPMF n m = 1 := by
    intro n
    have hcard : ∑ m ∈ Finset.range (n + 1),
        ((Finset.range (2 ^ n)).filter (fun x => stdOddCount n x = m)).card = 2 ^ n := by
      have hmaps : ∀ x ∈ Finset.range (2 ^ n), stdOddCount n x ∈ Finset.range (n + 1) := by
        intro x _
        rw [Finset.mem_range]
        have : stdOddCount n x ≤ n := by
          linarith [stdOddCount_add_stdEvenCount n x]
        omega
      have h := Finset.sum_card_fiberwise_eq_card_filter (Finset.range (2 ^ n)) (Finset.range (n + 1))
        (stdOddCount n)
      have hfilt : (Finset.range (2 ^ n)).filter (fun x => stdOddCount n x ∈ Finset.range (n + 1)) =
          Finset.range (2 ^ n) := Finset.filter_true_of_mem hmaps
      rw [hfilt, Finset.card_range] at h
      exact h
    have hcast : (∑ m ∈ Finset.range (n + 1),
        (((Finset.range (2 ^ n)).filter (fun x => stdOddCount n x = m)).card : ℝ)) / (2 : ℝ) ^ n = 1 := by
      rw [← Nat.cast_sum, hcard, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    rw [div_eq_mul_inv, Finset.sum_mul] at hcast
    rw [← hcast]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← div_eq_mul_inv, std_parity_oddCount_pmf_exact]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [stdOddPMF_zero]
    | 1 =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        stdOddPMF_one, stdOddPMF_one]
      norm_num
    | k + 2 =>
      have hterm : ∀ m ∈ Finset.range (k + 3),
          (m : ℝ) * stdOddPMF (k + 2) m =
            (1 / 2 : ℝ) * ((m : ℝ) * stdOddPMF (k + 1) m) +
            (1 / 2 : ℝ) * (if 1 ≤ m then (m : ℝ) * stdOddPMF k (m - 1) else 0) := by
        intro m _
        rw [stdOddPMF_rec]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hpart1 : ∑ m ∈ Finset.range (k + 3), (m : ℝ) * stdOddPMF (k + 1) m =
          ∑ m ∈ Finset.range (k + 2), (m : ℝ) * stdOddPMF (k + 1) m := by
        rw [Finset.sum_range_succ]
        have hzero : stdOddPMF (k + 1) (k + 2) = 0 := by unfold stdOddPMF; simp
        rw [hzero, mul_zero, add_zero]
      have hpart2 : ∑ m ∈ Finset.range (k + 3),
            (if 1 ≤ m then (m : ℝ) * stdOddPMF k (m - 1) else 0) =
          (∑ m ∈ Finset.range (k + 1), (m : ℝ) * stdOddPMF k m) + 1 := by
        rw [Finset.sum_range_succ']
        simp only [show ¬ (1 ≤ 0) by decide, ↓reduceIte, add_zero]
        have hdrop : ∑ j ∈ Finset.range (k + 2),
              (if 1 ≤ j + 1 then ((j + 1 : ℕ) : ℝ) * stdOddPMF k (j + 1 - 1) else 0) =
            ∑ j ∈ Finset.range (k + 1), (((j : ℝ) + 1) * stdOddPMF k j) := by
          rw [Finset.sum_range_succ]
          have hzero : stdOddPMF k (k + 1) = 0 := by unfold stdOddPMF; simp
          simp only [show 1 ≤ k + 2 by omega, Nat.add_sub_cancel, hzero, mul_zero, add_zero, ↓reduceIte]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [show 1 ≤ j + 1 by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        rw [hdrop]
        have hsplit : ∑ j ∈ Finset.range (k + 1), ((j : ℝ) + 1) * stdOddPMF k j =
            (∑ j ∈ Finset.range (k + 1), (j : ℝ) * stdOddPMF k j) +
            (∑ j ∈ Finset.range (k + 1), stdOddPMF k j) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit, hsum_one k]
      rw [hpart1, hpart2, ih (k + 1) (by omega), ih k (by omega)]
      push_cast
      rw [pow_succ (-1 / 2 : ℝ) (k + 1), pow_succ (-1 / 2 : ℝ) k]
      ring

/-- Helper: shifting `3 δ - 2` to `3 δ` inside a Gaussian of variance `A = (2/3) k` changes it by `≤ 12 / k`. -/
private lemma std_local_clt_shift2 {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) :
    |(1 / Real.sqrt (Real.pi * ((2 / 3 : ℝ) * (k : ℝ)) / 2)) *
        Real.exp (-((3 * δ - 2) ^ 2 / (2 * ((2 / 3 : ℝ) * (k : ℝ))))) -
      (1 / Real.sqrt (Real.pi * ((2 / 3 : ℝ) * (k : ℝ)) / 2)) *
        Real.exp (-((3 * δ) ^ 2 / (2 * ((2 / 3 : ℝ) * (k : ℝ)))))| ≤ 12 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  set A : ℝ := (2 / 3 : ℝ) * (k : ℝ)
  have hA_pos : 0 < A := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (Real.pi * A / 2))]
  let φ : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / (2 * A)))
  have hderiv_φ : ∀ t : ℝ, HasDerivAt φ (-(t / A) * Real.exp (-(t ^ 2 / (2 * A)))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / (2 * A))) (-(t / A)) t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 * A)).neg using 1
      field_simp [ne_of_gt hA_pos]
      ring
    convert h1.exp using 1
    ring
  have hφ_lip : |φ (3 * δ - 2) - φ (3 * δ)| ≤ 2 * (Real.sqrt 2 / Real.sqrt A) := by
    have hcont : ContinuousOn φ (Set.Icc (3 * δ - 2) (3 * δ)) := fun s _ =>
      (hderiv_φ s).continuousAt.continuousWithinAt
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun s => -(s / A) * Real.exp (-(s ^ 2 / (2 * A))))
      (by linarith : 3 * δ - 2 < 3 * δ) hcont (fun s _ => hderiv_φ s)
    have hsub : φ (3 * δ) - φ (3 * δ - 2) = 2 * (-(c / A) * Real.exp (-(c ^ 2 / (2 * A)))) := by
      rw [show 3 * δ - (3 * δ - 2) = 2 by ring, eq_div_iff (by norm_num)] at hslope
      linarith
    rw [abs_sub_comm, hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_neg,
      abs_div, abs_of_pos hA_pos, abs_of_pos (Real.exp_pos _)]
    have hdec := (mul_exp_neg_le (show 0 ≤ c ^ 2 / (2 * A) by positivity)).1
    have hc_bound : |c| * Real.exp (-(c ^ 2 / (2 * A))) ≤ Real.sqrt (2 * A) := by
      have hsq : (|c| * Real.exp (-(c ^ 2 / (2 * A)))) ^ 2 ≤ (Real.sqrt (2 * A)) ^ 2 := by
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul, Real.sq_sqrt (by positivity)]
        have h1 : Real.exp (2 * -(c ^ 2 / (2 * A))) ≤ Real.exp (-(c ^ 2 / (2 * A))) :=
          Real.exp_le_exp.mpr (by linarith [show 0 ≤ c ^ 2 / (2 * A) by positivity])
        have h2 : c ^ 2 * Real.exp (-(c ^ 2 / (2 * A))) ≤ 2 * A := by
          have : c ^ 2 * Real.exp (-(c ^ 2 / (2 * A))) =
              (2 * A) * ((c ^ 2 / (2 * A)) * Real.exp (-(c ^ 2 / (2 * A)))) := by
            field_simp [ne_of_gt hA_pos]
          rw [this]; nlinarith [hA_pos, hdec]
        have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
        linarith only [h2, h3]
      have hrt := Real.sqrt_le_sqrt hsq
      have h1' : Real.sqrt ((|c| * Real.exp (-(c ^ 2 / (2 * A)))) ^ 2) =
          |c| * Real.exp (-(c ^ 2 / (2 * A))) :=
        Real.sqrt_sq (mul_nonneg (abs_nonneg c) (le_of_lt (Real.exp_pos _)))
      have h2' : Real.sqrt ((Real.sqrt (2 * A)) ^ 2) = Real.sqrt (2 * A) :=
        Real.sqrt_sq (Real.sqrt_nonneg _)
      linarith only [hrt, h1', h2']
    have hbound : |c| / A * Real.exp (-(c ^ 2 / (2 * A))) ≤ Real.sqrt 2 / Real.sqrt A := by
      calc |c| / A * Real.exp (-(c ^ 2 / (2 * A)))
          = (|c| * Real.exp (-(c ^ 2 / (2 * A)))) / A := by ring
        _ ≤ Real.sqrt (2 * A) / A := div_le_div_of_nonneg_right hc_bound (le_of_lt hA_pos)
        _ = Real.sqrt 2 / Real.sqrt A := by
            rw [Real.sqrt_mul (by norm_num),
              div_eq_div_iff (ne_of_gt hA_pos) (ne_of_gt (Real.sqrt_pos.mpr hA_pos)),
              mul_assoc, Real.mul_self_sqrt (le_of_lt hA_pos)]
    linarith only [hbound]
  have hinvA : 1 / Real.sqrt (Real.pi * A / 2) ≤ 1 / Real.sqrt A :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr hA_pos) (Real.sqrt_le_sqrt (by nlinarith only [hpi_gt2, hA_pos]))
  have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
    have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at this
  calc (1 / Real.sqrt (Real.pi * A / 2)) * |φ (3 * δ - 2) - φ (3 * δ)|
      ≤ (1 / Real.sqrt A) * (2 * (Real.sqrt 2 / Real.sqrt A)) :=
        mul_le_mul hinvA hφ_lip (abs_nonneg _) (by positivity)
    _ = 2 * Real.sqrt 2 / A := by
        rw [show (1 / Real.sqrt A) * (2 * (Real.sqrt 2 / Real.sqrt A)) =
            2 * Real.sqrt 2 / (Real.sqrt A * Real.sqrt A) by ring,
          Real.mul_self_sqrt (le_of_lt hA_pos)]
    _ ≤ 4 / A := div_le_div_of_nonneg_right (by linarith only [hrt2_le2]) (le_of_lt hA_pos)
    _ = 6 / (k : ℝ) := by dsimp only [A]; field_simp [ne_of_gt hk_pos]; ring
    _ ≤ 12 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)

/-- **Uniform `O(k^{-1})` Standard `C^k` Local CLT (`std_local_clt`)**:
for ALL `k ≥ 1` and ALL `m : ℕ`,
`|stdOddPMF k m - (1 / √(4 π k / 27)) exp(-(m - k / 3)^2 / (4 k / 27))| ≤ C_std / k`! -/
theorem std_local_clt :
    ∃ C_std : ℝ, 0 < C_std ∧ ∀ k m : ℕ, 1 ≤ k →
      |stdOddPMF k m -
        (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
          Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27)))| ≤
        C_std / (k : ℝ) := by
  obtain ⟨C_bin, hCbin_pos, hbin⟩ := binomial_local_clt
  refine ⟨5 * C_bin + 250, by linarith, fun k m hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  set δ : ℝ := (m : ℝ) - (k : ℝ) / 3
  set Gstd : ℝ := (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
      Real.exp (-(δ ^ 2 / (4 * (k : ℝ) / 27)))
  have hGstd_nn : 0 ≤ Gstd := by positivity
  -- Case 1: small `k < 18`
  by_cases hk18 : k < 18
  · have hpmf_le1 : stdOddPMF k m ≤ 1 := by
      rw [← std_parity_oddCount_pmf_exact k m]
      rw [div_le_one (by positivity)]
      have hcard := Finset.card_filter_le (Finset.range (2 ^ k)) (fun n => stdOddCount k n = m)
      rw [Finset.card_range] at hcard
      exact_mod_cast hcard
    have hG_le3 : Gstd ≤ 3 := by
      have h1 : 1 / 3 ≤ Real.sqrt (4 * Real.pi * (k : ℝ) / 27) := by
        have hsq : (1 / 3 : ℝ) ^ 2 ≤ 4 * Real.pi * (k : ℝ) / 27 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (by norm_num)] at hrt
      have hinv : 1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27) ≤ 3 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
      have hexp1 : Real.exp (-(δ ^ 2 / (4 * (k : ℝ) / 27))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      calc Gstd ≤ 3 * 1 := mul_le_mul hinv hexp1 (by positivity) (by norm_num)
        _ = 3 := mul_one 3
    have hdiff_le3 : |stdOddPMF k m - Gstd| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith [stdOddPMF_nonneg k m]
    have h3_le : (3 : ℝ) ≤ (5 * C_bin + 250) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have : (k : ℝ) ≤ 18 := by exact_mod_cast (le_of_lt hk18)
      linarith
    linarith
  push Not at hk18
  have hk18R : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk18
  have h1_le_rtstd : 1 ≤ Real.sqrt (4 * Real.pi * (k : ℝ) / 27) := by
    have : (1 : ℝ) ≤ 4 * Real.pi * (k : ℝ) / 27 := by nlinarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (4 * Real.pi * (k : ℝ) / 27) := Real.sqrt_le_sqrt this
  -- Case 2: outside central window `|m - k/3| ≥ k / 6` (so `m ≤ k/6` or `m ≥ k/2`)
  by_cases htail : (k : ℝ) / 6 ≤ |δ|
  · have hG_tail : Gstd ≤ 10 / (k : ℝ) := by
      have hsq : (k : ℝ) / 10 ≤ δ ^ 2 / (4 * (k : ℝ) / 27) := by
        have h1 : ((k : ℝ) / 6) ^ 2 ≤ δ ^ 2 := by
          rw [← sq_abs δ]; exact pow_le_pow_left₀ (by positivity) htail 2
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (k : ℝ)]
      have hexp : Real.exp (-(δ ^ 2 / (4 * (k : ℝ) / 27))) ≤ 10 / (k : ℝ) := by
        have h1 := Real.exp_le_exp.mpr (show -(δ ^ 2 / (4 * (k : ℝ) / 27)) ≤ -((k : ℝ) / 10) by linarith)
        have h2 := (mul_exp_neg_le (show 0 ≤ (k : ℝ) / 10 by positivity)).1
        have h3 : Real.exp (-((k : ℝ) / 10)) ≤ 10 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
        linarith
      calc Gstd ≤ 1 * (10 / (k : ℝ)) :=
            mul_le_mul (div_le_one_of_le₀ h1_le_rtstd (Real.sqrt_nonneg _)) hexp (by positivity) zero_le_one
        _ = 10 / (k : ℝ) := one_mul _
    have hpmf_tail : stdOddPMF k m ≤ 5 * C_bin / (k : ℝ) + 40 / (k : ℝ) := by
      by_cases h2m : 2 * m > k + 1
      · -- Both binomial coefficients vanish!
        unfold stdOddPMF
        split_ifs with hmk hm1
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
          simp; positivity
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp; positivity
        · positivity
      · -- `2 * m ≤ k + 1`, so `n := k - m ≥ (k - 1) / 2 ≥ k / 3 ≥ 6`!
        have hn_ge : 1 ≤ k - m := by omega
        have hn_geR : (k : ℝ) / 3 ≤ ((k - m : ℕ) : ℝ) := by
          have : k ≤ 3 * (k - m) := by omega
          have hR : (k : ℝ) ≤ 3 * ((k - m : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have hmk : m ≤ k := by omega
        have hb1 := hbin (k - m) m hn_ge
        have hB1 : ((Nat.choose (k - m) m : ℕ) : ℝ) / (2 : ℝ) ^ (k - m) ≤
            3 * C_bin / (k : ℝ) + 16 / (k : ℝ) := by
          have h1 : C_bin / ((k - m : ℕ) : ℝ) ≤ 3 * C_bin / (k : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
          have hd1_ge : (k : ℝ) / 2 ≤ |2 * (m : ℝ) - ((k - m : ℕ) : ℝ)| := by
            rw [Nat.cast_sub hmk, show 2 * (m : ℝ) - ((k : ℝ) - (m : ℝ)) = 3 * δ by dsimp only [δ]; ring,
              abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
            linarith
          have hsq1 : (k : ℝ) / 8 ≤ (2 * (m : ℝ) - ((k - m : ℕ) : ℝ)) ^ 2 / (2 * ((k - m : ℕ) : ℝ)) := by
            have hle_k : ((k - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k m
            have hsq : ((k : ℝ) / 2) ^ 2 ≤ (2 * (m : ℝ) - ((k - m : ℕ) : ℝ)) ^ 2 := by
              rw [← sq_abs (2 * (m : ℝ) - ((k - m : ℕ) : ℝ))]
              exact pow_le_pow_left₀ (by positivity) hd1_ge 2
            rw [le_div_iff₀ (by positivity)]; nlinarith
          have hrt1 : 1 ≤ Real.sqrt (Real.pi * ((k - m : ℕ) : ℝ) / 2) := by
            have : (1 : ℝ) ≤ Real.pi * ((k - m : ℕ) : ℝ) / 2 := by nlinarith
            calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
              _ ≤ _ := Real.sqrt_le_sqrt this
          have hexp1 : Real.exp (-((2 * (m : ℝ) - ((k - m : ℕ) : ℝ)) ^ 2 / (2 * ((k - m : ℕ) : ℝ)))) ≤
              8 / (k : ℝ) := by
            have ha := Real.exp_le_exp.mpr (neg_le_neg hsq1)
            have hb' := (mul_exp_neg_le (show 0 ≤ (k : ℝ) / 8 by positivity)).1
            have hc : Real.exp (-((k : ℝ) / 8)) ≤ 8 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
            linarith
          have hG1 : (1 / Real.sqrt (Real.pi * ((k - m : ℕ) : ℝ) / 2)) *
              Real.exp (-((2 * (m : ℝ) - ((k - m : ℕ) : ℝ)) ^ 2 / (2 * ((k - m : ℕ) : ℝ)))) ≤
              8 / (k : ℝ) := by
            calc _ ≤ 1 * (8 / (k : ℝ)) :=
                  mul_le_mul (div_le_one_of_le₀ hrt1 (Real.sqrt_nonneg _)) hexp1 (by positivity) zero_le_one
              _ = 8 / (k : ℝ) := one_mul _
          have h8_le : 8 / (k : ℝ) ≤ 16 / (k : ℝ) :=
            div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
          linarith [(abs_le.mp hb1).2]
        have hB2 : (if 1 ≤ m then ((Nat.choose (k - m) (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m + 1) else 0) ≤
            (3 / 2 : ℝ) * C_bin / (k : ℝ) + 24 / (k : ℝ) := by
          split_ifs with hm1
          · have hb2 := hbin (k - m) (m - 1) hn_ge
            have h1 : C_bin / ((k - m : ℕ) : ℝ) ≤ 3 * C_bin / (k : ℝ) := by
              rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
            have hd2_ge : (k : ℝ) / 3 ≤ |2 * ((m - 1 : ℕ) : ℝ) - ((k - m : ℕ) : ℝ)| := by
              rw [Nat.cast_sub hm1, Nat.cast_sub hmk, Nat.cast_one]
              have hrew : 2 * ((m : ℝ) - 1) - ((k : ℝ) - (m : ℝ)) = 3 * δ - 2 := by
                dsimp only [δ]; ring
              rw [hrew]
              have htri : |3 * δ| - 2 ≤ |3 * δ - 2| := by
                have := abs_sub_abs_le_abs_sub (3 * δ) 2
                rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this; exact this
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
              linarith
            have hsq2 : (k : ℝ) / 18 ≤
                (2 * ((m - 1 : ℕ) : ℝ) - ((k - m : ℕ) : ℝ)) ^ 2 / (2 * ((k - m : ℕ) : ℝ)) := by
              have hle_k : ((k - m : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k m
              have hsq : ((k : ℝ) / 3) ^ 2 ≤ (2 * ((m - 1 : ℕ) : ℝ) - ((k - m : ℕ) : ℝ)) ^ 2 := by
                rw [← sq_abs (2 * ((m - 1 : ℕ) : ℝ) - ((k - m : ℕ) : ℝ))]
                exact pow_le_pow_left₀ (by positivity) hd2_ge 2
              rw [le_div_iff₀ (by positivity)]; nlinarith
            have hrt1 : 1 ≤ Real.sqrt (Real.pi * ((k - m : ℕ) : ℝ) / 2) := by
              have : (1 : ℝ) ≤ Real.pi * ((k - m : ℕ) : ℝ) / 2 := by nlinarith
              calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
                _ ≤ _ := Real.sqrt_le_sqrt this
            have hexp2 : Real.exp (-((2 * ((m - 1 : ℕ) : ℝ) - ((k - m : ℕ) : ℝ)) ^ 2 /
                (2 * ((k - m : ℕ) : ℝ)))) ≤ 18 / (k : ℝ) := by
              have ha := Real.exp_le_exp.mpr (neg_le_neg hsq2)
              have hb' := (mul_exp_neg_le (show 0 ≤ (k : ℝ) / 18 by positivity)).1
              have hc : Real.exp (-((k : ℝ) / 18)) ≤ 18 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
              linarith
            have hG2 : (1 / Real.sqrt (Real.pi * ((k - m : ℕ) : ℝ) / 2)) *
                Real.exp (-((2 * ((m - 1 : ℕ) : ℝ) - ((k - m : ℕ) : ℝ)) ^ 2 /
                  (2 * ((k - m : ℕ) : ℝ)))) ≤ 18 / (k : ℝ) := by
              calc _ ≤ 1 * (18 / (k : ℝ)) :=
                    mul_le_mul (div_le_one_of_le₀ hrt1 (Real.sqrt_nonneg _)) hexp2 (by positivity) zero_le_one
                _ = 18 / (k : ℝ) := one_mul _
            have hhalf : ((Nat.choose (k - m) (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m + 1) =
                (1 / 2 : ℝ) * (((Nat.choose (k - m) (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (k - m)) := by
              rw [pow_succ]; ring
            have h9_le : (1 / 2 : ℝ) * (18 / (k : ℝ)) ≤ 24 / (k : ℝ) := by
              have : (1 / 2 : ℝ) * (18 / (k : ℝ)) = 9 / (k : ℝ) := by ring
              rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
            have hC_half : (1 / 2 : ℝ) * (3 * C_bin / (k : ℝ)) = (3 / 2 : ℝ) * C_bin / (k : ℝ) := by ring
            rw [hhalf]
            linarith [(abs_le.mp hb2).2]
          · positivity
        unfold stdOddPMF
        simp only [hmk, ↓reduceIte]
        have hposC : (0 : ℝ) ≤ (1 / 2 : ℝ) * C_bin / (k : ℝ) := by positivity
        have haddC : 3 * C_bin / (k : ℝ) + (3 / 2 : ℝ) * C_bin / (k : ℝ) + (1 / 2 : ℝ) * C_bin / (k : ℝ) =
            5 * C_bin / (k : ℝ) := by ring
        have hadd40 : 16 / (k : ℝ) + 24 / (k : ℝ) = 40 / (k : ℝ) := by ring
        linarith
    have h40_le : 40 / (k : ℝ) ≤ 250 / (k : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    have h10_le : 10 / (k : ℝ) ≤ 250 / (k : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
    rw [abs_le]
    have hsplit_C : (5 * C_bin + 250) / (k : ℝ) = 5 * C_bin / (k : ℝ) + 250 / (k : ℝ) := by ring
    constructor <;> linarith [stdOddPMF_nonneg k m, show (0 : ℝ) ≤ 5 * C_bin / (k : ℝ) by positivity]
  -- Case 3 (Central window): `k ≥ 18` and `|m - k/3| < k / 6`, so `k / 6 < m < k / 2`!
  push Not at htail
  have hm_ge3 : 3 ≤ m := by
    have h1 : -((k : ℝ) / 6) < δ := (abs_lt.mp htail).1
    have : (3 : ℝ) < (m : ℝ) := by dsimp only [δ] at h1; linarith
    have : 3 < m := by exact_mod_cast this
    omega
  have hm_lt_half : 2 * m < k := by
    have h1 : δ < (k : ℝ) / 6 := (abs_lt.mp htail).2
    have : 2 * (m : ℝ) < (k : ℝ) := by dsimp only [δ] at h1; linarith
    exact_mod_cast this
  have hmk : m ≤ k := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_ge1 : 1 ≤ k - m := by omega
  set n : ℕ := k - m
  have hn_eq : (n : ℝ) = (2 / 3 : ℝ) * (k : ℝ) - δ := by
    dsimp only [n, δ]; rw [Nat.cast_sub hmk]; ring
  have hn_lo : (3 / 4 : ℝ) * ((2 / 3 : ℝ) * (k : ℝ)) ≤ (n : ℝ) := by
    rw [hn_eq]; linarith [(abs_lt.mp htail).2]
  have hn_hi : (n : ℝ) ≤ (5 / 4 : ℝ) * ((2 / 3 : ℝ) * (k : ℝ)) := by
    rw [hn_eq]; linarith [(abs_lt.mp htail).1]
  have hn_ge_half : (k : ℝ) / 2 ≤ (n : ℝ) := by linarith
  -- Apply `binomial_local_clt` to BOTH terms of `stdOddPMF k m`!
  have hb1 := hbin n m hn_ge1
  have hb2 := hbin n (m - 1) hn_ge1
  have hdiff1 : 2 * (m : ℝ) - (n : ℝ) = 3 * δ := by rw [hn_eq]; dsimp only [δ]; ring
  have hdiff2 : 2 * ((m - 1 : ℕ) : ℝ) - (n : ℝ) = 3 * δ - 2 := by
    rw [Nat.cast_sub hm1, hn_eq]; dsimp only [δ]; ring
  rw [hdiff1] at hb1
  rw [hdiff2] at hb2
  -- Rescale BOTH Gaussians from `B = n` to `A = (2/3) * k`!
  have hA_ge1 : (1 : ℝ) ≤ (2 / 3 : ℝ) * (k : ℝ) := by linarith
  have hresc1 := gaussian_rescale_diff (A := (2 / 3 : ℝ) * (k : ℝ)) (B := (n : ℝ)) (Δ := 3 * δ)
    hA_ge1 hn_lo hn_hi (by
      rw [show (n : ℝ) - (2 / 3 : ℝ) * (k : ℝ) = -δ by rw [hn_eq]; ring, abs_neg,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith [abs_nonneg δ])
  have hresc2 := gaussian_rescale_diff (A := (2 / 3 : ℝ) * (k : ℝ)) (B := (n : ℝ)) (Δ := 3 * δ - 2)
    hA_ge1 hn_lo hn_hi (by
      rw [show (n : ℝ) - (2 / 3 : ℝ) * (k : ℝ) = -δ by rw [hn_eq]; ring, abs_neg]
      have htri := abs_sub_abs_le_abs_sub (3 * δ) 2
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith [abs_nonneg (3 * δ - 2)])
  -- Shift `3 δ - 2` → `3 δ` in the second Gaussian at `A = (2/3) k`: diff `≤ 12 / k`!
  set A : ℝ := (2 / 3 : ℝ) * (k : ℝ)
  have hshift2 :
      |(1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ - 2) ^ 2 / (2 * A))) -
        (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A)))| ≤ 12 / (k : ℝ) :=
    std_local_clt_shift2 hk δ
  -- Exact identity: `(3 / 2) * G_A(3 δ) = Gstd`!
  have hGstd_eq : Gstd = (3 / 2 : ℝ) *
      ((1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A)))) := by
    dsimp only [Gstd, A]
    have hrt : Real.sqrt (4 * Real.pi * (k : ℝ) / 27) =
        (2 / 3 : ℝ) * Real.sqrt (Real.pi * ((2 / 3 : ℝ) * (k : ℝ)) / 2) := by
      have : 4 * Real.pi * (k : ℝ) / 27 = (2 / 3 : ℝ) ^ 2 * (Real.pi * ((2 / 3 : ℝ) * (k : ℝ)) / 2) := by ring
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hexp : δ ^ 2 / (4 * (k : ℝ) / 27) = (3 * δ) ^ 2 / (2 * ((2 / 3 : ℝ) * (k : ℝ))) := by
      field_simp [ne_of_gt hk_pos]; ring
    rw [hrt, hexp]
    ring
  -- Assemble all triangle inequalities!
  have hstd_eq : stdOddPMF k m =
      ((Nat.choose n m : ℕ) : ℝ) / (2 : ℝ) ^ n +
      (1 / 2 : ℝ) * (((Nat.choose n (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) := by
    unfold stdOddPMF
    simp only [hmk, hm1, ↓reduceIte]
    rw [pow_succ (2 : ℝ) n]
    ring
  have hCbin_n : C_bin / (n : ℝ) ≤ 2 * C_bin / (k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
  have h40_A : 40 / A = 60 / (k : ℝ) := by dsimp only [A]; field_simp [ne_of_gt hk_pos]; ring
  have h1_tot : |((Nat.choose n m : ℕ) : ℝ) / (2 : ℝ) ^ n -
      (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A)))| ≤
      2 * C_bin / (k : ℝ) + 60 / (k : ℝ) := by
    have htri := abs_sub_le
      (((Nat.choose n m : ℕ) : ℝ) / (2 : ℝ) ^ n)
      ((1 / Real.sqrt (Real.pi * (n : ℝ) / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * (n : ℝ)))))
      ((1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A))))
    linarith
  have h2_tot : |((Nat.choose n (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n -
      (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A)))| ≤
      2 * C_bin / (k : ℝ) + 72 / (k : ℝ) := by
    have htri1 := abs_sub_le
      (((Nat.choose n (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n)
      ((1 / Real.sqrt (Real.pi * (n : ℝ) / 2)) * Real.exp (-((3 * δ - 2) ^ 2 / (2 * (n : ℝ)))))
      ((1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ - 2) ^ 2 / (2 * A))))
    have htri2 := abs_sub_le
      (((Nat.choose n (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n)
      ((1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ - 2) ^ 2 / (2 * A))))
      ((1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A))))
    have h72 : 60 / (k : ℝ) + 12 / (k : ℝ) = 72 / (k : ℝ) := by ring
    linarith only [htri1, htri2, hb2, hCbin_n, hresc2, h40_A, hshift2, h72]
  rw [hstd_eq, hGstd_eq]
  have hsplit_fin :
      ((Nat.choose n m : ℕ) : ℝ) / (2 : ℝ) ^ n +
        (1 / 2 : ℝ) * (((Nat.choose n (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n) -
      (3 / 2 : ℝ) * ((1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A)))) =
      (((Nat.choose n m : ℕ) : ℝ) / (2 : ℝ) ^ n -
        (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A)))) +
      (1 / 2 : ℝ) * (((Nat.choose n (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n -
        (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A)))) := by ring
  rw [hsplit_fin]
  have htri_fin := abs_add_le
    (((Nat.choose n m : ℕ) : ℝ) / (2 : ℝ) ^ n -
      (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A))))
    ((1 / 2 : ℝ) * (((Nat.choose n (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ n -
      (1 / Real.sqrt (Real.pi * A / 2)) * Real.exp (-((3 * δ) ^ 2 / (2 * A)))))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri_fin
  have hsum_bd : (5 * C_bin + 250) / (k : ℝ) = 5 * C_bin / (k : ℝ) + 250 / (k : ℝ) := by ring
  have h3_le5 : 2 * C_bin / (k : ℝ) + (1 / 2 : ℝ) * (2 * C_bin / (k : ℝ)) ≤ 5 * C_bin / (k : ℝ) := by
    have : 2 * C_bin / (k : ℝ) + (1 / 2 : ℝ) * (2 * C_bin / (k : ℝ)) = 3 * C_bin / (k : ℝ) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by linarith only [hCbin_pos]) (le_of_lt hk_pos)
  have h96_le : 60 / (k : ℝ) + (1 / 2 : ℝ) * (72 / (k : ℝ)) ≤ 250 / (k : ℝ) := by
    have : 60 / (k : ℝ) + (1 / 2 : ℝ) * (72 / (k : ℝ)) = 96 / (k : ℝ) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hk_pos)
  linarith only [htri_fin, h1_tot, h2_tot, hsum_bd, h3_le5, h96_le]

end ElementaryStirlingLocalCLTs


/-!
## §2. Unconditional Pointwise Syracuse Local CLT (`0 < c < 1 / log(4/3)`, `4.82×` Past Terras)

Combining `negBinomial_local_clt` (extended uniformly to ALL `M : ℕ`) with the multi-block TV
coupling `tv_fixed_horizon_odd_Icc` at `A = 2` yields unconditional pointwise local CLTs on BOTH
`oddIcc X` and ALL `n ∈ [1, X]` (via the `2`-adic slice decomposition `n = 2^v * N`), together
with exact central-return limits `√(4 π k_X) * ℙ((syracuseVals k_X ·).sum = 2 k_X) → 1`.
-/

section SyracuseLocalCLT

/-- **Uniform `O(k^{-1})` Local CLT for `syrSumProb k M`** over ALL `k ≥ 1` and ALL `M : ℕ`
(including the zero-probability tail `M < k`). -/
theorem syrSumProb_local_clt :
    ∃ C_syr : ℝ, 0 < C_syr ∧ ∀ k M : ℕ, 1 ≤ k →
      |syrSumProb k M -
        (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
          Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤
        C_syr / (k : ℝ) := by
  obtain ⟨C_nb, hCnb_pos, hnb⟩ := negBinomial_local_clt
  refine ⟨C_nb + 4, by linarith, fun k M hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk0 : k ≠ 0 := by omega
  by_cases hMk : k ≤ M
  · have hprob : syrSumProb k M = ((Nat.choose (M - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      unfold syrSumProb
      have hnot : ¬ (M < k) := by omega
      simp only [hk0, hnot, ↓reduceIte]
      rw [one_div, inv_pow, ← div_eq_mul_inv]
    rw [hprob]
    have hle := hnb k M hk hMk
    have hadd : C_nb / (k : ℝ) ≤ (C_nb + 4) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
    exact le_trans hle hadd
  · have hlt : M < k := by omega
    have hprob : syrSumProb k M = 0 := by
      unfold syrSumProb
      simp only [hk0, hlt, ↓reduceIte]
    rw [hprob, zero_sub, abs_neg, abs_of_pos (by positivity)]
    have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hrt1 : 1 ≤ Real.sqrt (4 * Real.pi * (k : ℝ)) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (4 * Real.pi * (k : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
    have hM_lt : (M : ℝ) < (k : ℝ) := by exact_mod_cast hlt
    have hsq : (k : ℝ) / 4 ≤ ((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hexp : Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ)))) ≤ 4 / (k : ℝ) := by
      have h1 := Real.exp_le_exp.mpr (neg_le_neg hsq)
      have h2 := (mul_exp_neg_le (show 0 ≤ (k : ℝ) / 4 by positivity)).1
      have h3 : Real.exp (-((k : ℝ) / 4)) ≤ 4 / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; linarith
      linarith
    have h4_le : 4 / (k : ℝ) ≤ (C_nb + 4) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
    calc (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
            Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))
        ≤ 1 * (4 / (k : ℝ)) :=
          mul_le_mul (div_le_one_of_le₀ hrt1 (Real.sqrt_nonneg _)) hexp (by positivity) zero_le_one
      _ = 4 / (k : ℝ) := one_mul _
      _ ≤ (C_nb + 4) / (k : ℝ) := h4_le

/-- Point-mass evaluation of `syrSumLaw`: `syrSumLaw m (fun S => S = M) = syrSumProb m M`. -/
theorem syrSumLaw_singleton (m M : ℕ) :
    syrSumLaw m (fun S => S = M) = syrSumProb m M := by
  have htrunc := syrSumLaw_eq_trunc_of_bdd (m := m) (L := M + 1) (E := fun S => S = M)
    (fun S hS => by omega)
  rw [htrunc]
  unfold syrSumLawTrunc
  rw [Finset.sum_filter, Finset.sum_eq_single M]
  · simp
  · intro b _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma twoVal_two_pow_mul_odd_lclt {N : ℕ} (hodd : Odd N) (v : ℕ) :
    twoVal (2 ^ v * N) = v := by
  induction v with
  | zero =>
    rw [pow_zero, one_mul]
    exact twoVal_odd (Nat.odd_iff.mp hodd)
  | succ v ih =>
    have hNpos : 0 < N := by
      rcases hodd with ⟨k, rfl⟩; omega
    have hne : 2 ^ (v + 1) * N ≠ 0 := by positivity
    have hev : (2 ^ (v + 1) * N) % 2 = 0 := by
      rw [pow_succ', mul_assoc]; omega
    rw [twoVal_even hne hev,
      show 2 ^ (v + 1) * N / 2 = 2 ^ v * N by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)],
      ih]

private lemma stripTwos_two_pow_mul_odd_lclt {N : ℕ} (hodd : Odd N) (v : ℕ) :
    stripTwos (2 ^ v * N) = N := by
  have htv := twoVal_two_pow_mul_odd_lclt hodd v
  have hmul := twoVal_mul_stripTwos (2 ^ v * N)
  rw [htv] at hmul
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) hmul

/-- **Universal `2`-Adic Slice Lifting Lemma (`probIcc_approx_of_twoVal_slices`)**:
if on each odd slice `v < K` we have `|probOddIcc (X / 2^v) (fun N => P (2^v * N)) - q v| ≤ ε`
with `q v ∈ [0, 1]`, then on ALL positive integers `[1, X]`,
`|probIcc X P - ∑ v < K, q v / 2^(v + 1)| ≤ ε + K / X + 1 / 2^K`.
This single unified lemma lifts BOTH constant-across-slices Syracuse laws (§2, §4) AND
`v`-dependent Compressed/Standard renewal laws (§3, §4)! -/
theorem probIcc_approx_of_twoVal_slices {X K : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop)
    (q : ℕ → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hq0 : ∀ v < K, 0 ≤ q v) (hq1 : ∀ v < K, q v ≤ 1)
    (hslices : ∀ v < K, |probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) - q v| ≤ ε) :
    |probIcc X P - ∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1)| ≤
      ε + (K : ℝ) / (X : ℝ) + 1 / (2 : ℝ) ^ K := by
  let S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun N => 2 ^ v * N)
  let S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  have hinj : ∀ v, Set.InjOn (fun N : ℕ => 2 ^ v * N) ↑(oddIcc (X / 2 ^ v)) := fun v N₁ _ N₂ _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n
    constructor
    · intro hn
      rcases Finset.mem_image.mp hn with ⟨N, hN, rfl⟩
      rcases Finset.mem_filter.mp hN with ⟨hNIcc, hNodd⟩
      rcases Finset.mem_Icc.mp hNIcc with ⟨hN1, hNle⟩
      have h2pos : 0 < 2 ^ v := Nat.two_pow_pos v
      have h1 : 1 ≤ 2 ^ v * N := by nlinarith
      have hle : 2 ^ v * N ≤ X :=
        le_trans (Nat.mul_le_mul_left (2 ^ v) hNle) (Nat.mul_div_le X (2 ^ v))
      exact ⟨Finset.mem_Icc.mpr ⟨h1, hle⟩, twoVal_two_pow_mul_odd_lclt hNodd v⟩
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
      · exact Or.inr ⟨twoVal n, by omega, (hS_v_mem (twoVal n) n).mpr ⟨hn, rfl⟩⟩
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
      ((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card := by
    intro v
    have hfilt : (S_v v).filter P =
        ((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).image (fun N => 2 ^ v * N) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_image, S_v]
      constructor
      · rintro ⟨⟨N, hN, rfl⟩, hp⟩; exact ⟨N, ⟨hN, hp⟩, rfl⟩
      · rintro ⟨N, ⟨hN, hp⟩, rfl⟩; exact ⟨⟨N, hN, rfl⟩, hp⟩
    rw [hfilt]
    exact Finset.card_image_of_injOn ((hinj v).mono (fun N hN => (Finset.mem_filter.mp hN).1))
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hcard_total_le : (∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ)) ≤ (X : ℝ) := by
    have hnat : ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card ≤ X := by
      calc ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card
          = ∑ v ∈ Finset.range K, (S_v v).card := Finset.sum_congr rfl fun v _ => (hcard_Sv v).symm
        _ = ((Finset.range K).biUnion S_v).card := (Finset.card_biUnion hpair).symm
        _ ≤ (Finset.Icc 1 X).card := by
            rw [hpart]; exact Finset.card_le_card Finset.subset_union_right
        _ = X := by rw [Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hcard_P : (((Finset.Icc 1 X).filter P).card : ℝ) =
      ((S_hi.filter P).card : ℝ) +
        ∑ v ∈ Finset.range K, (((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card : ℝ) := by
    have hpartP : (Finset.Icc 1 X).filter P =
        S_hi.filter P ∪ (Finset.range K).biUnion (fun v => (S_v v).filter P) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (S_hi.filter P) ((Finset.range K).biUnion (fun v => (S_v v).filter P)) := by
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => (S_v v).filter P) :=
      fun v₁ hv₁ v₂ hv₂ hne => Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : ((Finset.Icc 1 X).filter P).card =
        (S_hi.filter P).card +
          ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card := by
      rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
      congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : ((S_hi.filter P).card : ℝ) / (X : ℝ) ≤ 1 / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun r => 2 ^ K * r) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hK⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      have hdvd : 2 ^ K ∣ n := by
        rw [← twoVal_mul_stripTwos n]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hK) _
      refine Finset.mem_image.mpr ⟨n / 2 ^ K, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩,
        Nat.mul_div_cancel' hdvd⟩
      rcases hdvd with ⟨r, hr⟩
      have hrpos : 1 ≤ r := by
        by_contra h0; have : r = 0 := by omega
        rw [this, mul_zero] at hr; omega
      rw [hr, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K)]; exact hrpos
    have hnat : (S_hi.filter P).card ≤ X / 2 ^ K := by
      calc (S_hi.filter P).card ≤ S_hi.card := Finset.card_filter_le _ _
        _ ≤ ((Finset.Icc 1 (X / 2 ^ K)).image (fun r => 2 ^ K * r)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / 2 ^ K)).card := Finset.card_image_le
        _ = X / 2 ^ K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    have h1 : ((S_hi.filter P).card : ℝ) ≤ ((X / 2 ^ K : ℕ) : ℝ) := by exact_mod_cast hnat
    have h2 : ((X / 2 ^ K : ℕ) : ℝ) * (2 : ℝ) ^ K ≤ (X : ℝ) := by
      have : X / 2 ^ K * 2 ^ K ≤ X := by rw [mul_comm]; exact Nat.mul_div_le X (2 ^ K)
      exact_mod_cast this
    rw [div_le_div_iff₀ hX_pos (by positivity)]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ K by positivity]
  -- Exact slice-weight error: `|(oddIcc (X / 2^v)).card / X - 1 / 2^(v + 1)| ≤ 1 / X`
  have hweight_err : ∀ v : ℕ,
      |((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ (v + 1)| ≤ 1 / (X : ℝ) := by
    intro v
    rw [oddIcc_card_eq]
    have h2v_pos : 0 < 2 ^ v := Nat.two_pow_pos v
    have h2v1_pos : (0 : ℝ) < (2 : ℝ) ^ (v + 1) := by positivity
    -- Bound `2^(v+1) * ((X / 2^v + 1) / 2)` relative to `X`:
    -- Notice `2 * ((Y + 1) / 2) ∈ {Y, Y + 1}` and `2^v * (X / 2^v) ∈ [X - (2^v - 1), X]`!
    set Y : ℕ := X / 2 ^ v
    have hY_lo : X < 2 ^ v * Y + 2 ^ v := by
      have hdiv := Nat.div_add_mod X (2 ^ v)
      have hmod := Nat.mod_lt X h2v_pos
      dsimp only [Y]; omega
    have hY_hi : 2 ^ v * Y ≤ X := Nat.mul_div_le X (2 ^ v)
    have hodd_lo : Y ≤ 2 * ((Y + 1) / 2) := by omega
    have hodd_hi : 2 * ((Y + 1) / 2) ≤ Y + 1 := by omega
    have hloR : (X : ℝ) - (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (v + 1) * (((Y + 1) / 2 : ℕ) : ℝ) := by
      have hnat : X ≤ 2 ^ (v + 1) * ((Y + 1) / 2) + 2 ^ v := by
        have h1 : 2 ^ v * Y ≤ 2 ^ v * (2 * ((Y + 1) / 2)) := Nat.mul_le_mul_left _ hodd_lo
        have h2 : 2 ^ v * (2 * ((Y + 1) / 2)) = 2 ^ (v + 1) * ((Y + 1) / 2) := by
          rw [pow_succ]; ring
        omega
      have hR : (X : ℝ) ≤ (2 : ℝ) ^ (v + 1) * (((Y + 1) / 2 : ℕ) : ℝ) + (2 : ℝ) ^ v := by
        exact_mod_cast hnat
      linarith
    have hhiR : (2 : ℝ) ^ (v + 1) * (((Y + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) + (2 : ℝ) ^ v := by
      have hnat : 2 ^ (v + 1) * ((Y + 1) / 2) ≤ X + 2 ^ v := by
        have h1 : 2 ^ v * (2 * ((Y + 1) / 2)) ≤ 2 ^ v * (Y + 1) := Nat.mul_le_mul_left _ hodd_hi
        have h2 : 2 ^ v * (2 * ((Y + 1) / 2)) = 2 ^ (v + 1) * ((Y + 1) / 2) := by
          rw [pow_succ]; ring
        have h3 : 2 ^ v * (Y + 1) = 2 ^ v * Y + 2 ^ v := by ring
        omega
      exact_mod_cast hnat
    have hdiff_eq : (((Y + 1) / 2 : ℕ) : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ (v + 1) =
        ((2 : ℝ) ^ (v + 1) * (((Y + 1) / 2 : ℕ) : ℝ) - (X : ℝ)) / ((X : ℝ) * (2 : ℝ) ^ (v + 1)) := by
      field_simp [ne_of_gt hX_pos, ne_of_gt h2v1_pos]
    rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hX_pos h2v1_pos), div_le_div_iff₀ (mul_pos hX_pos h2v1_pos) hX_pos]
    have habs_le : |(2 : ℝ) ^ (v + 1) * (((Y + 1) / 2 : ℕ) : ℝ) - (X : ℝ)| ≤ (2 : ℝ) ^ v := by
      rw [abs_le]; constructor <;> linarith
    have h2v_le : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (v + 1) := by
      rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ v by positivity]
    nlinarith [hX_pos]
  -- Exact decomposition of `probIcc X P - ∑ v < K, q v / 2^(v + 1)`
  have hslice_prod : ∀ v : ℕ,
      (((oddIcc (X / 2 ^ v)).filter (fun N => P (2 ^ v * N))).card : ℝ) / (X : ℝ) =
        (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) * probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) := by
    intro v
    unfold probOddIcc
    by_cases h0 : (oddIcc (X / 2 ^ v)).card = 0
    · have hempty : oddIcc (X / 2 ^ v) = ∅ := Finset.card_eq_zero.mp h0
      rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div, zero_mul]
    · have hpos : ((oddIcc (X / 2 ^ v)).card : ℝ) ≠ 0 := by exact_mod_cast h0
      rw [div_mul_div_comm, mul_comm (((oddIcc (X / 2 ^ v)).card : ℝ)), mul_div_mul_right _ _ hpos]
  have hprob_eq : probIcc X P =
      ((S_hi.filter P).card : ℝ) / (X : ℝ) +
        ∑ v ∈ Finset.range K,
          (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
            probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) := by
    unfold probIcc
    rw [hcard_P, add_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun v _ => hslice_prod v
  have hsplit_diff : probIcc X P - ∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1) =
      ((S_hi.filter P).card : ℝ) / (X : ℝ) +
      (∑ v ∈ Finset.range K,
        (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
          (probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) - q v)) +
      (∑ v ∈ Finset.range K,
        (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ (v + 1)) * q v) := by
    rw [hprob_eq]
    have hcomb : ∑ v ∈ Finset.range K,
          (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
            probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) -
        ∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1) =
        (∑ v ∈ Finset.range K,
          (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
            (probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) - q v)) +
        (∑ v ∈ Finset.range K,
          (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ (v + 1)) * q v) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  rw [hsplit_diff]
  have htri1 := abs_add_le
    (((S_hi.filter P).card : ℝ) / (X : ℝ) +
      ∑ v ∈ Finset.range K,
        (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
          (probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) - q v))
    (∑ v ∈ Finset.range K,
      (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ (v + 1)) * q v)
  have htri2 := abs_add_le
    (((S_hi.filter P).card : ℝ) / (X : ℝ))
    (∑ v ∈ Finset.range K,
      (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
        (probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) - q v))
  have htermA : |((S_hi.filter P).card : ℝ) / (X : ℝ)| ≤ 1 / (2 : ℝ) ^ K := by
    rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hX_pos))]; exact hShi_le
  have htermB : |∑ v ∈ Finset.range K,
        (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
          (probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) - q v)| ≤ ε := by
    calc _ ≤ ∑ v ∈ Finset.range K,
            |(((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) *
              (probOddIcc (X / 2 ^ v) (fun N => P (2 ^ v * N)) - q v)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v ∈ Finset.range K, (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ)) * ε := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hnn : 0 ≤ ((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ) :=
              div_nonneg (Nat.cast_nonneg _) (le_of_lt hX_pos)
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_mul_of_nonneg_left (hslices v (Finset.mem_range.mp hv)) hnn
      _ = ((∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ)) / (X : ℝ)) * ε := by
            rw [← Finset.sum_mul, Finset.sum_div]
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hX_pos).mpr hcard_total_le) hε
      _ = ε := one_mul ε
  have htermC : |∑ v ∈ Finset.range K,
        (((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ (v + 1)) * q v| ≤
      (K : ℝ) / (X : ℝ) := by
    calc _ ≤ ∑ v ∈ Finset.range K,
            |(((oddIcc (X / 2 ^ v)).card : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ (v + 1)) * q v| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v ∈ Finset.range K, (1 / (X : ℝ)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hlt := Finset.mem_range.mp hv
            rw [abs_mul, abs_of_nonneg (hq0 v hlt)]
            calc _ ≤ (1 / (X : ℝ)) * 1 :=
                  mul_le_mul (hweight_err v) (hq1 v hlt) (hq0 v hlt) (by positivity)
              _ = 1 / (X : ℝ) := mul_one _
      _ = (K : ℝ) / (X : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  linarith

/-- Elementary explicit growth lemma: for every `δ > 0` and `B ≥ 1`, there exists `X₀ ≥ 2` such
that for all `X ≥ X₀`, `(Real.log X + 3) ^ B ≤ X ^ δ / 64`. -/
private lemma exists_log_pow_le_rpow {δ : ℝ} (hδ : 0 < δ) (B : ℕ) (hB : 1 ≤ B) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      (Real.log (X : ℝ) + 3) ^ B ≤ (X : ℝ) ^ δ / 64 := by
  -- Use `log x ≤ x^α / α` with `α = δ / (2 * B)`!
  set α : ℝ := δ / (2 * (B : ℝ))
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hα_pos : 0 < α := by positivity
  set C : ℝ := 64 * (1 / α + 3) ^ B
  have hC_pos : 0 < C := by positivity
  set X₀ : ℕ := max 2 (Nat.ceil (C ^ (2 / δ)) + 1)
  refine ⟨X₀, le_max_left _ _, fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) ^ α / α := by
    have h1 : Real.log ((X : ℝ) ^ α) ≤ (X : ℝ) ^ α - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos α)
    rw [Real.log_rpow hX_pos] at h1
    rw [le_div_iff₀ hα_pos]
    linarith
  have hXα_ge1 : 1 ≤ (X : ℝ) ^ α := Real.one_le_rpow hX1 (le_of_lt hα_pos)
  have hbase : Real.log (X : ℝ) + 3 ≤ (1 / α + 3) * (X : ℝ) ^ α := by
    have : (X : ℝ) ^ α / α = (1 / α) * (X : ℝ) ^ α := by ring
    nlinarith
  have hpow : (Real.log (X : ℝ) + 3) ^ B ≤ (1 / α + 3) ^ B * (X : ℝ) ^ (δ / 2) := by
    have h1 := pow_le_pow_left₀ (by have := Real.log_nonneg hX1; linarith) hbase B
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ α) B, ← Real.rpow_mul (le_of_lt hX_pos)] at h1
    have hαB : α * (B : ℝ) = δ / 2 := by dsimp only [α]; field_simp [ne_of_gt hB_pos]
    rwa [hαB] at h1
  have hC_le : C ≤ (X : ℝ) ^ (δ / 2) := by
    have hX_ge_C : C ^ (2 / δ) ≤ (X : ℝ) := by
      have h1 : Nat.ceil (C ^ (2 / δ)) ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) hX)
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hrp := Real.rpow_le_rpow (by positivity) hX_ge_C (show 0 ≤ δ / 2 by positivity)
    rw [← Real.rpow_mul (le_of_lt hC_pos), show (2 / δ) * (δ / 2) = 1 by field_simp [ne_of_gt hδ],
      Real.rpow_one] at hrp
    exact hrp
  have hsplit : (X : ℝ) ^ δ = (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hX_pos]; ring_nf
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 64), hsplit]
  have hprod : 64 * ((1 / α + 3) ^ B * (X : ℝ) ^ (δ / 2)) = C * (X : ℝ) ^ (δ / 2) := by
    dsimp only [C]; ring
  nlinarith [Real.rpow_pos_of_pos hX_pos (δ / 2)]

/-- Geometric sum `∑ v ∈ range K, 1 / 2^(v + 1) = 1 - 1 / 2^K`. -/
private lemma sum_inv_two_pow_succ (K : ℕ) :
    ∑ v ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ (v + 1) = 1 - 1 / (2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ (2 : ℝ) K]
    ring

/-- **Fixed-Horizon Multi-Block TV Coupling on ALL `[1, X]` (`tv_fixed_horizon_Icc`)**:
lifts `tv_fixed_horizon_odd_Icc` to ALL positive integers `n ∈ [1, X]` via `stripTwos n`,
preserving the full Lagarias–Weiss horizon `0 < c < 1 / log(4/3)` and arbitrary polylog saving `A ≥ 1`! -/
theorem tv_fixed_horizon_Icc (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K_tv : ℝ, 0 < K_tv ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ E : ℕ → Prop,
          |probIcc X (fun n => E (syracuseVals m (stripTwos n)).sum) - syrSumLaw m E| ≤
            K_tv * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set c_mid : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc_lt_mid : c < c_mid := by dsimp only [c_mid]; linarith
  have hcmid_pos : 0 < c_mid := lt_trans hc0 hc_lt_mid
  have hcmid_lt : c_mid < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_mid]; linarith
  obtain ⟨K_odd, hKodd_pos, hodd_tv⟩ := tv_fixed_horizon_odd_Icc A hA hcmid_pos hcmid_lt
  set δ : ℝ := 1 - c / c_mid
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [sub_pos, div_lt_one hcmid_pos]; exact hc_lt_mid
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; have : 0 < c / c_mid := div_pos hc0 hcmid_pos; linarith
  obtain ⟨X₀_pow, hX0_2, hpow_bd⟩ := exists_log_pow_le_rpow (δ := δ / 2) (by positivity) A hA
  obtain ⟨X₀_2, _, hpow_bd2⟩ := exists_log_pow_le_rpow (δ := 1 / 2) (by norm_num) (A + 1) (by omega)
  -- Pick explicit threshold `X₁ ≥ max X₀_pow X₀_2` so `(X : ℝ)^(δ/2) ≥ 2^(2 A + 6)` and `X ≥ 16`
  set X₁ : ℕ := max (max X₀_pow X₀_2) (max 16 (Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) ^ (Nat.ceil (2 / δ) + 1) + 1))
  have hX₁_ge2 : 2 ≤ X₁ := le_trans (by omega) (le_max_right _ _)
  -- Constant absorbs small `2 ≤ X < X₁` and large `X ≥ X₁`
  set C_big : ℝ := K_odd * (c_mid / c) ^ A + 5
  set C_small : ℝ := 2 * (Real.log (X₁ : ℝ)) ^ A
  refine ⟨max C_big (max C_small 1), lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun {X m} hX hm E => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hX_small : X < X₁
  · have hprob_bd : |probIcc X (fun n => E (syracuseVals m (stripTwos n)).sum) - syrSumLaw m E| ≤ 2 := by
      rw [abs_le]
      have h1 := probIcc_nonneg X (fun n => E (syracuseVals m (stripTwos n)).sum)
      have h2 := probIcc_le_one X (fun n => E (syracuseVals m (stripTwos n)).sum)
      have h3 := syrSumLaw_nonneg m E
      have h4 := syrSumLaw_le_one m E
      constructor <;> linarith
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₁ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hX_small)
    have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X₁ : ℝ)) ^ A :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le A
    have hrpow_eq : (Real.log (X : ℝ)) ^ (-(A : ℝ)) = 1 / (Real.log (X : ℝ)) ^ A := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_natCast, one_div]
    rw [hrpow_eq]
    have hC_ge : C_small ≤ max C_big (max C_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2_le : (2 : ℝ) ≤ C_small * (1 / (Real.log (X : ℝ)) ^ A) := by
      dsimp only [C_small]
      rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos A)]
      linarith
    have hmon := mul_le_mul_of_nonneg_right hC_ge (show 0 ≤ 1 / (Real.log (X : ℝ)) ^ A by positivity)
    linarith
  · push Not at hX_small
    -- Define `K := A * (Nat.log 2 (Nat.ceil (Real.log X) + 2) + 1) + 2`
    set L : ℕ := Nat.ceil (Real.log (X : ℝ)) + 2
    set K : ℕ := A * (Nat.log 2 L + 1) + 2
    have h2K_ge : (Real.log (X : ℝ)) ^ A ≤ (2 : ℝ) ^ K := by
      have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
      have hlog_le_L : Real.log (X : ℝ) ≤ (L : ℝ) := by
        dsimp only [L]; push_cast; linarith [Nat.le_ceil (Real.log (X : ℝ))]
      have h1 : (Real.log (X : ℝ)) ^ A ≤ ((2 ^ (Nat.log 2 L + 1) : ℕ) : ℝ) ^ A :=
        pow_le_pow_left₀ (le_of_lt hlogX_pos) (le_trans hlog_le_L (by exact_mod_cast le_of_lt hlt)) A
      have h2 : ((2 ^ (Nat.log 2 L + 1) : ℕ) : ℝ) ^ A = (2 : ℝ) ^ (A * (Nat.log 2 L + 1)) := by
        push_cast; rw [← pow_mul, mul_comm]
      rw [h2] at h1
      have h3 : (2 : ℝ) ^ (A * (Nat.log 2 L + 1)) ≤ (2 : ℝ) ^ K :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [K]; omega)
      exact le_trans h1 h3
    have h2K_le : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (A + 2) * (Real.log (X : ℝ) + 3) ^ A := by
      have hle : 2 ^ (Nat.log 2 L) ≤ L := Nat.pow_log_le_self 2 (by dsimp only [L]; omega)
      have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) + 3 := by
        dsimp only [L]; push_cast
        linarith [Nat.ceil_lt_add_one (le_of_lt hlogX_pos)]
      have hstep : (2 : ℝ) ^ (Nat.log 2 L + 1) ≤ 2 * (Real.log (X : ℝ) + 3) := by
        rw [pow_succ']
        have : ((2 ^ Nat.log 2 L : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
        push_cast at this
        linarith
      have hpowA := pow_le_pow_left₀ (by positivity) hstep A
      rw [mul_pow, ← pow_mul, mul_comm (Nat.log 2 L + 1) A] at hpowA
      dsimp only [K]
      rw [pow_add (2 : ℝ) (A * (Nat.log 2 L + 1)) 2, pow_add (2 : ℝ) A 2]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 2 by positivity]
    -- Show `2 ^ K ≤ (X : ℝ) ^ δ / 2`, so every slice `v < K` satisfies `X / 2^v ≥ X^(1 - δ) = X^(c / c_mid)`!
    have h2K_rpow : (2 : ℝ) ^ K ≤ (X : ℝ) ^ δ / 2 := by
      have hX_pow : X₀_pow ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_small
      have hbd := hpow_bd X hX_pow
      have hX_ge_big : (2 : ℝ) ^ (2 * A + 6) ≤ (X : ℝ) ^ (δ / 2) := by
        have hX_ge : (Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) : ℝ) ^ (Nat.ceil (2 / δ) + 1) ≤ (X : ℝ) := by
          have hnat : Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) ^ (Nat.ceil (2 / δ) + 1) ≤ X :=
            le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX_small))
          exact_mod_cast hnat
        have hbase_ge : (2 : ℝ) ^ (2 * A + 6) ≤ (Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) : ℝ) := Nat.le_ceil _
        have hbase_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * A + 6) := one_le_pow₀ (by norm_num)
        have hexp_ge : 2 / δ ≤ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) := by
          push_cast; linarith [Nat.le_ceil (2 / δ)]
        have h1 : ((2 : ℝ) ^ (2 * A + 6)) ^ (2 / δ) ≤
            ((2 : ℝ) ^ (2 * A + 6)) ^ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_ge
        have h2 : ((2 : ℝ) ^ (2 * A + 6)) ^ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) ≤
            (Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) : ℝ) ^ (Nat.ceil (2 / δ) + 1) := by
          rw [Real.rpow_natCast]
          exact pow_le_pow_left₀ (by positivity) hbase_ge _
        have h3 : ((2 : ℝ) ^ (2 * A + 6)) ^ (2 / δ) ≤ (X : ℝ) := le_trans (le_trans h1 h2) hX_ge
        have hrp := Real.rpow_le_rpow (by positivity) h3 (show 0 ≤ δ / 2 by positivity)
        rw [← Real.rpow_mul (by positivity),
          show (2 / δ) * (δ / 2) = 1 by field_simp [ne_of_gt hδ_pos], Real.rpow_one] at hrp
        exact hrp
      have h2_le_big : (2 : ℝ) ^ (A + 2) ≤ (2 : ℝ) ^ (2 * A + 6) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hsplit : (X : ℝ) ^ δ = (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hX_pos]; ring_nf
      calc (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (A + 2) * (Real.log (X : ℝ) + 3) ^ A := h2K_le
        _ ≤ (X : ℝ) ^ (δ / 2) * ((X : ℝ) ^ (δ / 2) / 64) :=
            mul_le_mul (le_trans h2_le_big hX_ge_big) hbd (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ / 64 := by rw [hsplit]; ring
        _ ≤ (X : ℝ) ^ δ / 2 := by linarith [Real.rpow_pos_of_pos hX_pos δ]
    -- Apply `tv_fixed_horizon_odd_Icc` on EVERY slice `v < K`!
    set ε : ℝ := K_odd * (c_mid / c) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))
    have hε_nn : 0 ≤ ε := by positivity
    have hslices : ∀ v < K,
        |probOddIcc (X / 2 ^ v) (fun N => E (syracuseVals m (stripTwos (2 ^ v * N))).sum) -
          syrSumLaw m E| ≤ ε := by
      intro v hv
      have h2v_le : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ K / 2 := by
        have h1 : (2 : ℝ) ^ (v + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ] at h1; linarith
      have hdiv_ge : (X : ℝ) ^ (c / c_mid) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
        have hfloor : (X : ℝ) / (2 : ℝ) ^ v - 1 ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
          have hnat : X < 2 ^ v * (X / 2 ^ v) + 2 ^ v := by
            have := Nat.div_add_mod X (2 ^ v)
            have := Nat.mod_lt X (Nat.two_pow_pos v); omega
          have hR : (X : ℝ) < (2 : ℝ) ^ v * ((X / 2 ^ v : ℕ) : ℝ) + (2 : ℝ) ^ v := by
            exact_mod_cast hnat
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          linarith
        have hquot_ge : 4 * (X : ℝ) ^ (c / c_mid) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
          rw [le_div_iff₀ (by positivity)]
          have h2v_rpow : (2 : ℝ) ^ v ≤ (X : ℝ) ^ δ / 4 := by linarith
          have hprod : (X : ℝ) ^ (c / c_mid) * (X : ℝ) ^ δ = (X : ℝ) := by
            rw [← Real.rpow_add hX_pos]; dsimp only [δ]; ring_nf; exact Real.rpow_one _
          calc 4 * (X : ℝ) ^ (c / c_mid) * (2 : ℝ) ^ v
              ≤ 4 * (X : ℝ) ^ (c / c_mid) * ((X : ℝ) ^ δ / 4) :=
                mul_le_mul_of_nonneg_left h2v_rpow (by positivity)
            _ = (X : ℝ) ^ (c / c_mid) * (X : ℝ) ^ δ := by ring
            _ = (X : ℝ) := hprod
        have h1_le : (1 : ℝ) ≤ (X : ℝ) ^ (c / c_mid) :=
          Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
        linarith
      have hXv_ge2 : 2 ≤ X / 2 ^ v := by
        have h16 : (16 : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX_small)
        have h2v_le_4 : (2 : ℝ) ^ v ≤ (X : ℝ) / 4 := by
          have hXδ_le : (X : ℝ) ^ δ ≤ (X : ℝ) := by
            calc (X : ℝ) ^ δ ≤ (X : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hδ_lt1)
              _ = (X : ℝ) := Real.rpow_one _
          linarith
        have hfloor : (X : ℝ) / (2 : ℝ) ^ v - 1 ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
          have hnat : X < 2 ^ v * (X / 2 ^ v) + 2 ^ v := by
            have := Nat.div_add_mod X (2 ^ v)
            have := Nat.mod_lt X (Nat.two_pow_pos v); omega
          have hR : (X : ℝ) < (2 : ℝ) ^ v * ((X / 2 ^ v : ℕ) : ℝ) + (2 : ℝ) ^ v := by
            exact_mod_cast hnat
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          linarith
        have h4 : (4 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have h2R : (2 : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by linarith
        exact_mod_cast h2R
      have hlog_Xv_ge : (c / c_mid) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos (c / c_mid)) hdiv_ge
        rwa [Real.log_rpow hX_pos] at h1
      have hm_le_Xv : m ≤ ⌊c_mid * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
        refine le_trans hm (Nat.floor_mono ?_)
        have : c * Real.log (X : ℝ) = c_mid * ((c / c_mid) * Real.log (X : ℝ)) := by
          field_simp [ne_of_gt hcmid_pos]
        rw [this]
        exact mul_le_mul_of_nonneg_left hlog_Xv_ge (le_of_lt hcmid_pos)
      -- Simplify `stripTwos (2^v * N) = N` on `oddIcc (X / 2^v)`!
      have hcongr : probOddIcc (X / 2 ^ v) (fun N => E (syracuseVals m (stripTwos (2 ^ v * N))).sum) =
          probOddIcc (X / 2 ^ v) (fun N => E (syracuseVals m N).sum) := by
        unfold probOddIcc
        have hfilt_eq : (oddIcc (X / 2 ^ v)).filter (fun N => E (syracuseVals m (stripTwos (2 ^ v * N))).sum) =
            (oddIcc (X / 2 ^ v)).filter (fun N => E (syracuseVals m N).sum) := by
          ext N
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hN, hE⟩
            have hNodd : Odd N := (Finset.mem_filter.mp hN).2
            rw [stripTwos_two_pow_mul_odd_lclt hNodd v] at hE
            exact ⟨hN, hE⟩
          · rintro ⟨hN, hE⟩
            have hNodd : Odd N := (Finset.mem_filter.mp hN).2
            rw [stripTwos_two_pow_mul_odd_lclt hNodd v]
            exact ⟨hN, hE⟩
        rw [hfilt_eq]
      rw [hcongr]
      have htv := hodd_tv hXv_ge2 hm_le_Xv E
      have hrpow_le : (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(A : ℝ)) ≤
          (c_mid / c) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        have hlogXv_pos : 0 < Real.log ((X / 2 ^ v : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < X / 2 ^ v by omega))
        rw [Real.rpow_neg (le_of_lt hlogXv_pos), Real.rpow_neg (le_of_lt hlogX_pos),
          Real.rpow_natCast, Real.rpow_natCast, ← div_eq_mul_inv, inv_eq_one_div,
          div_le_div_iff₀ (pow_pos hlogXv_pos A) (pow_pos hlogX_pos A), one_mul]
        have hpow_ge := pow_le_pow_left₀ (by positivity) hlog_Xv_ge A
        rw [mul_pow] at hpow_ge
        have hcancel : (c_mid / c) ^ A * (c / c_mid) ^ A = 1 := by
          rw [← mul_pow, show (c_mid / c) * (c / c_mid) = 1 by field_simp [ne_of_gt hc0, ne_of_gt hcmid_pos],
            one_pow]
        calc (Real.log (X : ℝ)) ^ A
            = ((c_mid / c) ^ A * (c / c_mid) ^ A) * (Real.log (X : ℝ)) ^ A := by rw [hcancel, one_mul]
          _ = (c_mid / c) ^ A * ((c / c_mid) ^ A * (Real.log (X : ℝ)) ^ A) := by ring
          _ ≤ (c_mid / c) ^ A * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ A :=
              mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      calc _ ≤ K_odd * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(A : ℝ)) := htv
        _ ≤ K_odd * ((c_mid / c) ^ A * (Real.log (X : ℝ)) ^ (-(A : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hKodd_pos)
        _ = ε := by dsimp only [ε]; ring
    have hlift := probIcc_approx_of_twoVal_slices (show 1 ≤ X by omega)
      (fun n => E (syracuseVals m (stripTwos n)).sum)
      (fun _ => syrSumLaw m E) hε_nn
      (fun _ _ => syrSumLaw_nonneg m E) (fun _ _ => syrSumLaw_le_one m E) hslices
    have hsum_q : ∑ v ∈ Finset.range K, syrSumLaw m E / (2 : ℝ) ^ (v + 1) =
        syrSumLaw m E * (1 - 1 / (2 : ℝ) ^ K) := by
      have : ∑ v ∈ Finset.range K, syrSumLaw m E / (2 : ℝ) ^ (v + 1) =
          syrSumLaw m E * ∑ v ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ (v + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      rw [this, sum_inv_two_pow_succ]
    rw [hsum_q] at hlift
    -- Bound `1 / 2^K ≤ (log X)^(-A)` and `K / X ≤ (log X)^(-A)`
    have hinv2K : 1 / (2 : ℝ) ^ K ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_natCast, one_div]
      exact inv_anti₀ (pow_pos hlogX_pos A) h2K_ge
    have hKX : (K : ℝ) / (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      have hK_le_2K : (K : ℝ) ≤ (2 : ℝ) ^ K := by
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := K))
      have hK_le : (K : ℝ) * (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) := by
        have hX2_ge : X₀_2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_small
        have hbd2 := hpow_bd2 X hX2_ge
        have hlog_le : Real.log (X : ℝ) ≤ Real.log (X : ℝ) + 3 := by linarith
        have hK_le_log : (K : ℝ) ≤ (2 : ℝ) ^ (A + 2) * (Real.log (X : ℝ) + 3) ^ A :=
          le_trans hK_le_2K h2K_le
        -- Even simpler: `K ≤ 2^K ≤ X^δ / 2 ≤ X / 2`, wait: need `K * (log X)^A ≤ X`!
        -- Notice `K ≤ 2 * (A + 2) * (log X + 3)`? Better: `K = A * (Nat.log 2 L + 1) + 2 ≤ A * L + 2 ≤ (A + 2) * (log X + 3)`!
        have hK_lin : (K : ℝ) ≤ ((A + 2 : ℕ) : ℝ) * (Real.log (X : ℝ) + 3) := by
          have hlogL : Nat.log 2 L + 1 ≤ L := by
            have h1 : Nat.log 2 L < L := Nat.log_lt_self 2 (by dsimp only [L]; omega)
            omega
          have hnat : K ≤ (A + 2) * L := by
            dsimp only [K]; nlinarith
          have hR : (K : ℝ) ≤ ((A + 2 : ℕ) : ℝ) * (L : ℝ) := by exact_mod_cast hnat
          have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) + 3 := by
            dsimp only [L]; push_cast; linarith [Nat.ceil_lt_add_one (le_of_lt hlogX_pos)]
          exact le_trans hR (mul_le_mul_of_nonneg_left hL_le (by positivity))
        have hA2_le : ((A + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
          -- Wait: `hX_small` guarantees `2^(2 A + 6) ≤ X^(δ/2) ≤ X^(1/2)`!
          have h1 : ((A + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (A + 2) := by
            exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := A + 2))
          have h2 : (2 : ℝ) ^ (A + 2) ≤ (2 : ℝ) ^ (2 * A + 6) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : (2 : ℝ) ^ (2 * A + 6) ≤ (X : ℝ) ^ (δ / 2) := by
            have hX_ge : (Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) : ℝ) ^ (Nat.ceil (2 / δ) + 1) ≤ (X : ℝ) := by
              have hnat : Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) ^ (Nat.ceil (2 / δ) + 1) ≤ X :=
                le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX_small))
              exact_mod_cast hnat
            have hbase_ge : (2 : ℝ) ^ (2 * A + 6) ≤ (Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) : ℝ) := Nat.le_ceil _
            have hbase_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * A + 6) := one_le_pow₀ (by norm_num)
            have hexp_ge : 2 / δ ≤ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) := by
              push_cast; linarith [Nat.le_ceil (2 / δ)]
            have ha := Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_ge
            have hb : ((2 : ℝ) ^ (2 * A + 6)) ^ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) ≤
                (Nat.ceil ((2 : ℝ) ^ (2 * A + 6)) : ℝ) ^ (Nat.ceil (2 / δ) + 1) := by
              rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) hbase_ge _
            have hrp := Real.rpow_le_rpow (by positivity) (le_trans (le_trans ha hb) hX_ge)
              (show 0 ≤ δ / 2 by positivity)
            rw [← Real.rpow_mul (by positivity),
              show (2 / δ) * (δ / 2) = 1 by field_simp [ne_of_gt hδ_pos], Real.rpow_one] at hrp
            exact hrp
          have h4 : (X : ℝ) ^ (δ / 2) ≤ (X : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by linarith)
          exact le_trans h1 (le_trans h2 (le_trans h3 h4))
        calc (K : ℝ) * (Real.log (X : ℝ)) ^ A
            ≤ ((A + 2 : ℕ) : ℝ) * (Real.log (X : ℝ) + 3) * (Real.log (X : ℝ) + 3) ^ A :=
              mul_le_mul hK_lin (pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le A) (by positivity) (by positivity)
          _ = ((A + 2 : ℕ) : ℝ) * (Real.log (X : ℝ) + 3) ^ (A + 1) := by rw [pow_succ']; ring
          _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / 64) :=
              mul_le_mul hA2_le hbd2 (by positivity) (by positivity)
          _ = (X : ℝ) / 64 := by
              rw [mul_div_assoc', ← Real.rpow_add hX_pos]; norm_num
          _ ≤ (X : ℝ) := by linarith
      rw [Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_natCast, ← one_div,
        div_le_div_iff₀ hX_pos (pow_pos hlogX_pos A), one_mul]
      exact hK_le
    have htri := abs_sub_le
      (probIcc X (fun n => E (syracuseVals m (stripTwos n)).sum))
      (syrSumLaw m E * (1 - 1 / (2 : ℝ) ^ K))
      (syrSumLaw m E)
    have htail_q : |syrSumLaw m E * (1 - 1 / (2 : ℝ) ^ K) - syrSumLaw m E| ≤ 1 / (2 : ℝ) ^ K := by
      rw [show syrSumLaw m E * (1 - 1 / (2 : ℝ) ^ K) - syrSumLaw m E =
            -(syrSumLaw m E * (1 / (2 : ℝ) ^ K)) by ring,
        abs_neg, abs_mul, abs_of_nonneg (syrSumLaw_nonneg m E), abs_of_pos (by positivity)]
      calc syrSumLaw m E * (1 / (2 : ℝ) ^ K) ≤ 1 * (1 / (2 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_right (syrSumLaw_le_one m E) (by positivity)
        _ = 1 / (2 : ℝ) ^ K := one_mul _
    have hC_ge : C_big ≤ max C_big (max C_small 1) := le_max_left _ _
    have htot : ε + (K : ℝ) / (X : ℝ) + 1 / (2 : ℝ) ^ K + 1 / (2 : ℝ) ^ K ≤
        C_big * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      dsimp only [ε, C_big]
      have hpos := Real.rpow_pos_of_pos hlogX_pos (-(A : ℝ))
      linarith
    have hmon := mul_le_mul_of_nonneg_right hC_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(A : ℝ))))
    linarith

/-- **Unconditional Pointwise Syracuse Local CLT on `oddIcc X` (`syracuse_local_clt_odd_Icc`)**:
for EVERY `0 < c < 1 / log(4/3)` (`4.82×` past Terras!), there exist constants `C_syr, K_tv > 0`
such that for ALL `X ≥ 2`, ALL `1 ≤ k ≤ ⌊c * log X⌋₊`, and ALL `M : ℕ`:
`|probOddIcc X (fun N => (syracuseVals k N).sum = M) - (1 / √(4 π k)) exp(-(M - 2 k)^2 / (4 k))|
  ≤ C_syr / k + K_tv / (log X)^2`! -/
theorem syracuse_local_clt_odd_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C_syr K_tv : ℝ, 0 < C_syr ∧ 0 < K_tv ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ M : ℕ,
          |probOddIcc X (fun N => (syracuseVals k N).sum = M) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
              Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤
            C_syr / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  obtain ⟨C_syr, hCsyr_pos, hloc⟩ := syrSumProb_local_clt
  obtain ⟨K_tv, hKtv_pos, htv⟩ := tv_fixed_horizon_odd_Icc 2 (by norm_num) hc0 hclt
  refine ⟨C_syr, K_tv, hCsyr_pos, hKtv_pos, fun {X k} hX hk1 hkM M => ?_⟩
  have h1 := htv hX hkM (fun S => S = M)
  rw [syrSumLaw_singleton] at h1
  have h2 := hloc k M hk1
  have htri := abs_sub_le
    (probOddIcc X (fun N => (syracuseVals k N).sum = M))
    (syrSumProb k M)
    ((1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
      Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ)))))
  rw [Nat.cast_ofNat] at h1
  linarith

/-- **Unconditional Pointwise Syracuse Local CLT on ALL `[1, X]` (`syracuse_local_clt_Icc`)**:
uniform `O(1 / k + 1 / (log X)^2)` pointwise local CLT across ALL positive integers `n ∈ [1, X]`
for EVERY `0 < c < 1 / log(4/3)`! -/
theorem syracuse_local_clt_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ C_syr K_tv : ℝ, 0 < C_syr ∧ 0 < K_tv ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ M : ℕ,
          |probIcc X (fun n => (syracuseVals k (stripTwos n)).sum = M) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
              Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤
            C_syr / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  obtain ⟨C_syr, hCsyr_pos, hloc⟩ := syrSumProb_local_clt
  obtain ⟨K_tv, hKtv_pos, htv⟩ := tv_fixed_horizon_Icc 2 (by norm_num) hc0 hclt
  refine ⟨C_syr, K_tv, hCsyr_pos, hKtv_pos, fun {X k} hX hk1 hkM M => ?_⟩
  have h1 := htv hX hkM (fun S => S = M)
  rw [syrSumLaw_singleton] at h1
  have h2 := hloc k M hk1
  have htri := abs_sub_le
    (probIcc X (fun n => (syracuseVals k (stripTwos n)).sum = M))
    (syrSumProb k M)
    ((1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
      Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ)))))
  rw [Nat.cast_ofNat] at h1
  linarith

/-- Helper: for any `c > 0`, `⌊c * log X⌋₊` eventually satisfies `(c / 2) * log X ≤ ⌊c * log X⌋₊`
and `1 ≤ ⌊c * log X⌋₊`, and `1 / √(log X) → 0`. -/
private lemma eventually_floor_c_log_ge {c : ℝ} (hc0 : 0 < c) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 ≤ X ∧ 1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
      (c / 2) * Real.log (X : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by
  have htend : Filter.Tendsto (fun X : ℕ => c * Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 2, htend.eventually_ge_atTop 2] with X hX2 hclog
  have hfl : (2 : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) + 1 := by
    linarith [Nat.lt_floor_add_one (c * Real.log (X : ℝ))]
  have hk1 : 1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
    have : (1 : ℝ) ≤ (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hX2, hk1, ?_⟩
  linarith [Nat.lt_floor_add_one (c * Real.log (X : ℝ))]

/-- Helper: `√k_X * (C / k_X + K / (log X)^2) → 0` for `k_X = ⌊c * log X⌋₊`. -/
private lemma tendsto_sqrt_horizon_err {c α C K : ℝ} (hc0 : 0 < c) (hα0 : 0 < α) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (α * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          (C / (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))))
      Filter.atTop (nhds 0) := by
  have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrt_top : Filter.Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B => by
      filter_upwards [hlog_top.eventually_ge_atTop (max B 0 ^ 2)] with X hX
      have h1 := Real.sqrt_le_sqrt hX
      rw [Real.sqrt_sq (le_max_right B 0)] at h1
      exact le_trans (le_max_left B 0) h1
  have hinv_rt : Filter.Tendsto (fun X : ℕ => 1 / Real.sqrt (Real.log (X : ℝ))) Filter.atTop (nhds 0) := by
    have hcomp := tendsto_inv_atTop_zero.comp hrt_top
    simpa only [Function.comp_def, one_div] using hcomp
  set M_const : ℝ := Real.sqrt (α * c) * (|C| * (2 / c) + |K|)
  have hM_nn : 0 ≤ M_const := by positivity
  have hbound_tend : Filter.Tendsto (fun X : ℕ => M_const * (1 / Real.sqrt (Real.log (X : ℝ))))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hinv_rt.const_mul M_const
  refine squeeze_zero_norm' ?_ hbound_tend
  filter_upwards [eventually_floor_c_log_ge hc0, hlog_top.eventually_ge_atTop 1] with X ⟨_, hk1, hge⟩ hlog1
  set k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_le : (k : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hrt_le : Real.sqrt (α * (k : ℝ)) ≤ Real.sqrt (α * c) * Real.sqrt (Real.log (X : ℝ)) := by
    calc Real.sqrt (α * (k : ℝ))
        ≤ Real.sqrt (α * (c * Real.log (X : ℝ))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hk_le (le_of_lt hα0))
      _ = Real.sqrt ((α * c) * Real.log (X : ℝ)) := by ring_nf
      _ = Real.sqrt (α * c) * Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_mul (by positivity) _
  have hC_term : |C / (k : ℝ)| ≤ |C| * (2 / c) / Real.log (X : ℝ) := by
    rw [abs_div, abs_of_pos hk_pos, div_le_div_iff₀ hk_pos hlog_pos]
    have : |C| * Real.log (X : ℝ) = |C| * (2 / c) * ((c / 2) * Real.log (X : ℝ)) := by
      field_simp [ne_of_gt hc0]
    rw [this]
    exact mul_le_mul_of_nonneg_left hge (by positivity)
  have hK_term : |K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))| ≤ |K| / Real.log (X : ℝ) := by
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hlog_pos _),
      Real.rpow_neg (le_of_lt hlog_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (abs_nonneg K) hlog_pos (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_abs : |C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))| ≤
      (|C| * (2 / c) + |K|) / Real.log (X : ℝ) := by
    have htri := abs_add_le (C / (k : ℝ)) (K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
    have hadd : |C| * (2 / c) / Real.log (X : ℝ) + |K| / Real.log (X : ℝ) =
        (|C| * (2 / c) + |K|) / Real.log (X : ℝ) := by ring
    linarith
  have hrt_cancel : Real.sqrt (Real.log (X : ℝ)) / Real.log (X : ℝ) =
      1 / Real.sqrt (Real.log (X : ℝ)) := by
    rw [div_eq_div_iff (ne_of_gt hlog_pos) (ne_of_gt (Real.sqrt_pos.mpr hlog_pos)),
      Real.mul_self_sqrt (le_of_lt hlog_pos), one_mul]
  calc Real.sqrt (α * (k : ℝ)) * |C / (k : ℝ) + K * (Real.log (X : ℝ)) ^ (-(2 : ℝ))|
      ≤ (Real.sqrt (α * c) * Real.sqrt (Real.log (X : ℝ))) *
          ((|C| * (2 / c) + |K|) / Real.log (X : ℝ)) :=
        mul_le_mul hrt_le hsum_abs (abs_nonneg _) (by positivity)
    _ = M_const * (Real.sqrt (Real.log (X : ℝ)) / Real.log (X : ℝ)) := by
        dsimp only [M_const]; ring
    _ = M_const * (1 / Real.sqrt (Real.log (X : ℝ))) := by rw [hrt_cancel]

/-- **Exact Syracuse Central Return Limit on `oddIcc X` (`syracuse_central_return_odd_Icc`)**:
for EVERY `0 < c < 1 / log(4/3)` with `k_X = ⌊c * log X⌋₊`,
`√(4 π k_X) * probOddIcc X (fun N => (syracuseVals k_X N).sum = 2 * k_X) → 1`! -/
theorem syracuse_central_return_odd_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun N => (syracuseVals ⌊c * Real.log (X : ℝ)⌋₊ N).sum =
            2 * ⌊c * Real.log (X : ℝ)⌋₊))
      Filter.atTop (nhds 1) := by
  obtain ⟨C_syr, K_tv, hCsyr_pos, hKtv_pos, hloc⟩ := syracuse_local_clt_odd_Icc hc0 hclt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend := tendsto_sqrt_horizon_err (c := c) (α := 4 * Real.pi) (C := C_syr) (K := K_tv)
    hc0 (by positivity)
  rw [Metric.tendsto_nhds] at htend
  filter_upwards [eventually_floor_c_log_ge hc0, htend ε hε] with X ⟨hX2, hk1, _⟩ herr
  set k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hrt_pos : 0 < Real.sqrt (4 * Real.pi * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hpt := hloc hX2 hk1 le_rfl (2 * k)
  have hzero : (((2 * k : ℕ) : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ)) = 0 := by
    push_cast; ring
  rw [hzero, neg_zero, Real.exp_zero, mul_one] at hpt
  rw [Real.dist_eq] at herr ⊢
  rw [sub_zero, abs_of_nonneg (by
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    positivity)] at herr
  have hmul_eq : Real.sqrt (4 * Real.pi * (k : ℝ)) *
        probOddIcc X (fun N => (syracuseVals k N).sum = 2 * k) - 1 =
      Real.sqrt (4 * Real.pi * (k : ℝ)) *
        (probOddIcc X (fun N => (syracuseVals k N).sum = 2 * k) -
          1 / Real.sqrt (4 * Real.pi * (k : ℝ))) := by
    rw [mul_sub, mul_one_div_cancel (ne_of_gt hrt_pos)]
  rw [hmul_eq, abs_mul, abs_of_pos hrt_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpt (le_of_lt hrt_pos)) herr

/-- **Exact Syracuse Central Return Limit on ALL `[1, X]` (`syracuse_central_return_Icc`)**:
for EVERY `0 < c < 1 / log(4/3)` with `k_X = ⌊c * log X⌋₊`,
`√(4 π k_X) * probIcc X (fun n => (syracuseVals k_X (stripTwos n)).sum = 2 * k_X) → 1`! -/
theorem syracuse_central_return_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probIcc X (fun n => (syracuseVals ⌊c * Real.log (X : ℝ)⌋₊ (stripTwos n)).sum =
            2 * ⌊c * Real.log (X : ℝ)⌋₊))
      Filter.atTop (nhds 1) := by
  obtain ⟨C_syr, K_tv, hCsyr_pos, hKtv_pos, hloc⟩ := syracuse_local_clt_Icc hc0 hclt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend := tendsto_sqrt_horizon_err (c := c) (α := 4 * Real.pi) (C := C_syr) (K := K_tv)
    hc0 (by positivity)
  rw [Metric.tendsto_nhds] at htend
  filter_upwards [eventually_floor_c_log_ge hc0, htend ε hε] with X ⟨hX2, hk1, _⟩ herr
  set k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hrt_pos : 0 < Real.sqrt (4 * Real.pi * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hpt := hloc hX2 hk1 le_rfl (2 * k)
  have hzero : (((2 * k : ℕ) : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ)) = 0 := by
    push_cast; ring
  rw [hzero, neg_zero, Real.exp_zero, mul_one] at hpt
  rw [Real.dist_eq] at herr ⊢
  rw [sub_zero, abs_of_nonneg (by
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    positivity)] at herr
  have hmul_eq : Real.sqrt (4 * Real.pi * (k : ℝ)) *
        probIcc X (fun n => (syracuseVals k (stripTwos n)).sum = 2 * k) - 1 =
      Real.sqrt (4 * Real.pi * (k : ℝ)) *
        (probIcc X (fun n => (syracuseVals k (stripTwos n)).sum = 2 * k) -
          1 / Real.sqrt (4 * Real.pi * (k : ℝ))) := by
    rw [mul_sub, mul_one_div_cancel (ne_of_gt hrt_pos)]
  rw [hmul_eq, abs_mul, abs_of_pos hrt_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpt (le_of_lt hrt_pos)) herr

end SyracuseLocalCLT


/-!
## §3. Unconditional Pointwise Compressed `T^k` & Standard `C^k` Local CLTs (`4.82×` Past Terras)

Using the exact renewal equivalences between `compOddCount` / `stdOddCount` and Syracuse truncated
sums `syracuseVals`, together with the exact Hockey-Stick renewal-binomial identities and the
`2`-adic slice lift `probIcc_approx_of_twoVal_slices`, we lift `tv_fixed_horizon_odd_Icc` (`A = 2`)
directly to unconditional pointwise local CLTs across ALL positive integers `n ∈ [1, X]`:
- **Compressed `T^k`** (`0 < c < 2 / log(4/3)`): `compressed_local_clt_Icc` & `compressed_central_hit_Icc`
- **Standard `C^k`** (`0 < c < 3 / log(4/3)`): `standard_local_clt_Icc` & `standard_central_hit_Icc`
-/

section CompressedAndStandardLocalCLT

/-- Helper: congruence of `probOddIcc` under predicate equivalence on `oddIcc X`. -/
private lemma probOddIcc_congr_lclt {X : ℕ} {P Q : ℕ → Prop}
    (h : ∀ N ∈ oddIcc X, P N ↔ Q N) : probOddIcc X P = probOddIcc X Q := by
  unfold probOddIcc
  have hf : (oddIcc X).filter P = (oddIcc X).filter Q := by
    ext N
    simp only [Finset.mem_filter]
    exact and_congr_right fun hN => h N hN
  rw [hf]

/-- Helper: `probOddIcc X P = 0` whenever `P` never holds on `oddIcc X`. -/
private lemma probOddIcc_eq_zero_lclt {X : ℕ} {P : ℕ → Prop}
    (h : ∀ N ∈ oddIcc X, ¬ P N) : probOddIcc X P = 0 := by
  unfold probOddIcc
  have hf : (oddIcc X).filter P = ∅ := Finset.filter_eq_empty_iff.mpr h
  rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Helper: `probIcc X P = 0` whenever `P` never holds on `Finset.Icc 1 X`. -/
private lemma probIcc_eq_zero_lclt {X : ℕ} {P : ℕ → Prop}
    (h : ∀ n ∈ Finset.Icc 1 X, ¬ P n) : probIcc X P = 0 := by
  unfold probIcc
  have hf : (Finset.Icc 1 X).filter P = ∅ := Finset.filter_eq_empty_iff.mpr h
  rw [hf, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Exact `2^v` shift for `compOddCount`: `compOddCount k (2^v * N) = if k ≤ v then 0 else compOddCount (k - v) N`. -/
theorem compOddCount_two_pow_mul (v k N : ℕ) :
    compOddCount k (2 ^ v * N) = if k ≤ v then 0 else compOddCount (k - v) N := by
  induction v generalizing k with
  | zero =>
    rw [pow_zero, one_mul]
    cases k with
    | zero => simp [compOddCount]
    | succ k => simp
  | succ v ih =>
    cases k with
    | zero => simp [compOddCount]
    | succ k =>
      have hev : (2 ^ (v + 1) * N) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      have hstep : compStep (2 ^ (v + 1) * N) = 2 ^ v * N := by
        rw [compStep_even hev, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      simp only [compOddCount, hev, ↓reduceIte, zero_add, hstep, ih k]
      by_cases hk : k ≤ v
      · have hk1 : k + 1 ≤ v + 1 := by omega
        simp [hk, hk1]
      · have hk1 : ¬ (k + 1 ≤ v + 1) := by omega
        have hsub : k + 1 - (v + 1) = k - v := by omega
        simp [hk, hk1, hsub]

/-- Exact one-Syracuse-block decomposition of `compOddCount` for odd `N`. -/
private lemma compOddCount_odd_step {N : ℕ} (hodd : N % 2 = 1) (k : ℕ) :
    compOddCount k N =
      if k = 0 then 0
      else if k ≤ syracuseVal N then 1
      else 1 + compOddCount (k - syracuseVal N) (syracuseStep N) := by
  cases k with
  | zero => simp [compOddCount]
  | succ k =>
    have hne : N % 2 ≠ 0 := by omega
    have hstep_odd : compStep N = (3 * N + 1) / 2 := compStep_odd hodd
    have hmul : 2 ^ syracuseVal N * syracuseStep N = 3 * N + 1 := twoVal_mul_stripTwos (3 * N + 1)
    have hva_ge1 : 1 ≤ syracuseVal N := by
      have hev3 : (3 * N + 1) % 2 = 0 := by omega
      have hne3 : 3 * N + 1 ≠ 0 := by omega
      have htv := twoVal_even hne3 hev3
      change 1 ≤ twoVal (3 * N + 1)
      omega
    have hcomp_eq : compStep N = 2 ^ (syracuseVal N - 1) * syracuseStep N := by
      rw [hstep_odd, ← hmul]
      have hpow : 2 ^ syracuseVal N = 2 * 2 ^ (syracuseVal N - 1) := by
        conv_lhs => rw [show syracuseVal N = (syracuseVal N - 1) + 1 by omega, pow_succ']
      rw [hpow, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    simp only [compOddCount, hne, ↓reduceIte, hcomp_eq, compOddCount_two_pow_mul]
    have hne0 : k + 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    by_cases hkle : k + 1 ≤ syracuseVal N
    · have hle1 : k ≤ syracuseVal N - 1 := by omega
      simp [hkle, hle1]
    · have hgt1 : ¬ (k ≤ syracuseVal N - 1) := by omega
      have hsub : k - (syracuseVal N - 1) = k + 1 - syracuseVal N := by omega
      simp [hkle, hgt1, hsub]

/-- **Exact Renewal Equivalence for Compressed `T^k` (`compOddCount_ge_iff`)**:
for any odd `N` and any `v, k, m : ℕ`,
`m + 1 ≤ compOddCount k (2^v * N) ↔ v + (syracuseVals m N).sum < k`! -/
theorem compOddCount_ge_iff {N : ℕ} (hodd : N % 2 = 1) (v k m : ℕ) :
    m + 1 ≤ compOddCount k (2 ^ v * N) ↔ v + (syracuseVals m N).sum < k := by
  have hodd_case : ∀ m k N : ℕ, N % 2 = 1 →
      (m + 1 ≤ compOddCount k N ↔ (syracuseVals m N).sum < k) := by
    intro m
    induction m with
    | zero =>
      intro k N hN
      simp only [syracuseVals, List.sum_nil]
      rw [compOddCount_odd_step hN]
      cases k with
      | zero => simp
      | succ k =>
        have hk0 : k + 1 ≠ 0 := by omega
        simp only [hk0, ↓reduceIte]
        by_cases hle : k + 1 ≤ syracuseVal N <;> simp only [hle, ↓reduceIte] <;>
          constructor <;> intro _ <;> omega
    | succ m ih =>
      intro k N hN
      have hstep_odd : syracuseStep N % 2 = 1 := stripTwos_mod_two (show 0 < 3 * N + 1 by omega)
      rw [compOddCount_odd_step hN]
      change m + 2 ≤ _ ↔ (syracuseVal N :: syracuseVals m (syracuseStep N)).sum < k
      rw [List.sum_cons]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        by_cases hkle : k ≤ syracuseVal N
        · simp only [hkle, ↓reduceIte]
          omega
        · simp only [hkle, ↓reduceIte]
          have hih := ih (k - syracuseVal N) (syracuseStep N) hstep_odd
          omega
  rw [compOddCount_two_pow_mul]
  by_cases hkv : k ≤ v
  · simp only [hkv, ↓reduceIte]; omega
  · simp only [hkv, ↓reduceIte, hodd_case m (k - v) N hodd]; omega

/-- Exact `2^v` shift for `stdOddCount`: `stdOddCount k (2^v * N) = if k ≤ v then 0 else stdOddCount (k - v) N`. -/
theorem stdOddCount_two_pow_mul (v k N : ℕ) :
    stdOddCount k (2 ^ v * N) = if k ≤ v then 0 else stdOddCount (k - v) N := by
  induction v generalizing k with
  | zero =>
    rw [pow_zero, one_mul]
    cases k with
    | zero => simp [stdOddCount]
    | succ k => simp
  | succ v ih =>
    cases k with
    | zero => simp [stdOddCount]
    | succ k =>
      have hev : (2 ^ (v + 1) * N) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      have hne1 : (2 ^ (v + 1) * N) % 2 ≠ 1 := by omega
      have hstep : collatzStep (2 ^ (v + 1) * N) = 2 ^ v * N := by
        rw [collatzStep_even hev, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      simp only [stdOddCount, hne1, ↓reduceIte, zero_add, hstep, ih k]
      by_cases hk : k ≤ v
      · have hk1 : k + 1 ≤ v + 1 := by omega
        simp [hk, hk1]
      · have hk1 : ¬ (k + 1 ≤ v + 1) := by omega
        have hsub : k + 1 - (v + 1) = k - v := by omega
        simp [hk, hk1, hsub]

/-- Exact one-Syracuse-block decomposition of `stdOddCount` for odd `N`. -/
private lemma stdOddCount_odd_step {N : ℕ} (hodd : N % 2 = 1) (k : ℕ) :
    stdOddCount k N =
      if k = 0 then 0
      else if k ≤ syracuseVal N + 1 then 1
      else 1 + stdOddCount (k - (syracuseVal N + 1)) (syracuseStep N) := by
  cases k with
  | zero => simp [stdOddCount]
  | succ k =>
    have hstep_odd : collatzStep N = 2 ^ syracuseVal N * syracuseStep N := by
      rw [collatzStep_odd hodd]
      exact (twoVal_mul_stripTwos (3 * N + 1)).symm
    conv_lhs => rw [stdOddCount]
    simp only [hodd, ↓reduceIte, hstep_odd]
    rw [stdOddCount_two_pow_mul]
    have hne0 : k + 1 ≠ 0 := by omega
    simp only [hne0, ↓reduceIte]
    by_cases hkle : k + 1 ≤ syracuseVal N + 1
    · have hle1 : k ≤ syracuseVal N := by omega
      simp [hkle, hle1]
    · have hgt1 : ¬ (k ≤ syracuseVal N) := by omega
      have hsub : k - syracuseVal N = k + 1 - (syracuseVal N + 1) := by omega
      simp only [hkle, hgt1, hsub, ↓reduceIte]

/-- **Exact Renewal Equivalence for Standard `C^k` (`stdOddCount_ge_iff`)**:
for any odd `N` and any `v, k, m : ℕ`,
`m + 1 ≤ stdOddCount k (2^v * N) ↔ v + m + (syracuseVals m N).sum < k`! -/
theorem stdOddCount_ge_iff {N : ℕ} (hodd : N % 2 = 1) (v k m : ℕ) :
    m + 1 ≤ stdOddCount k (2 ^ v * N) ↔ v + m + (syracuseVals m N).sum < k := by
  have hodd_case : ∀ m k N : ℕ, N % 2 = 1 →
      (m + 1 ≤ stdOddCount k N ↔ m + (syracuseVals m N).sum < k) := by
    intro m
    induction m with
    | zero =>
      intro k N hN
      simp only [syracuseVals, List.sum_nil, add_zero]
      rw [stdOddCount_odd_step hN]
      cases k with
      | zero => simp
      | succ k =>
        have hk0 : k + 1 ≠ 0 := by omega
        simp only [hk0, ↓reduceIte]
        by_cases hle : k + 1 ≤ syracuseVal N + 1 <;> simp only [hle, ↓reduceIte] <;>
          constructor <;> intro _ <;> omega
    | succ m ih =>
      intro k N hN
      have hstep_odd : syracuseStep N % 2 = 1 := stripTwos_mod_two (show 0 < 3 * N + 1 by omega)
      rw [stdOddCount_odd_step hN]
      change m + 2 ≤ _ ↔ m + 1 + (syracuseVal N :: syracuseVals m (syracuseStep N)).sum < k
      rw [List.sum_cons]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · simp only [hk0, ↓reduceIte]
        by_cases hkle : k ≤ syracuseVal N + 1
        · simp only [hkle, ↓reduceIte]
          omega
        · simp only [hkle, ↓reduceIte]
          have hih := ih (k - (syracuseVal N + 1)) (syracuseStep N) hstep_odd
          omega
  rw [stdOddCount_two_pow_mul]
  by_cases hkv : k ≤ v
  · simp only [hkv, ↓reduceIte]; omega
  · simp only [hkv, ↓reduceIte, hodd_case m (k - v) N hodd]; omega

/-- Hockey-Stick identity: `∑ j ∈ range n, choose j r = choose n (r + 1)`. -/
private lemma hockey_stick (n r : ℕ) :
    ∑ j ∈ Finset.range n, Nat.choose j r = Nat.choose n (r + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

/-- `syrSumLaw m (fun S => S < L) = ∑ S ∈ range L, syrSumProb m S`. -/
private lemma syrSumLaw_lt_eq_sum (m L : ℕ) :
    syrSumLaw m (fun S => S < L) = ∑ S ∈ Finset.range L, syrSumProb m S := by
  rw [syrSumLaw_eq_trunc_of_bdd (L := L) (fun S hS => hS)]
  unfold syrSumLawTrunc
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S hS => by simp [Finset.mem_range.mp hS]

/-- Exact one-step Pascal renewal difference: for ALL `m : ℕ` and ALL `L ≥ 1`,
`syrSumLaw m {S < L} - syrSumLaw (m + 1) {S < L} = C(L - 1, m) / 2^(L - 1)`! -/
theorem syrSumLaw_lt_sub_succ (m : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    syrSumLaw m (fun S => S < L) - syrSumLaw (m + 1) (fun S => S < L) =
      ((Nat.choose (L - 1) m : ℕ) : ℝ) / (2 : ℝ) ^ (L - 1) := by
  rw [syrSumLaw_lt_eq_sum, syrSumLaw_lt_eq_sum]
  obtain ⟨r, rfl⟩ : ∃ r, L = r + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction r with
  | zero =>
    simp only [pow_zero, div_one]
    cases m with
    | zero => simp [syrSumProb]
    | succ m => simp [syrSumProb]
  | succ r ih =>
    have hih := ih (by omega)
    conv_lhs =>
      rw [Finset.sum_range_succ (fun S => syrSumProb m S) (r + 1),
        Finset.sum_range_succ (fun S => syrSumProb (m + 1) S) (r + 1)]
    have hrew : (∑ S ∈ Finset.range (r + 1), syrSumProb m S + syrSumProb m (r + 1)) -
        (∑ S ∈ Finset.range (r + 1), syrSumProb (m + 1) S + syrSumProb (m + 1) (r + 1)) =
        (∑ S ∈ Finset.range (r + 1), syrSumProb m S -
          ∑ S ∈ Finset.range (r + 1), syrSumProb (m + 1) S) +
        (syrSumProb m (r + 1) - syrSumProb (m + 1) (r + 1)) := by ring
    rw [hrew, hih]
    cases m with
    | zero =>
      have h0 : syrSumProb 0 (r + 1) = 0 := by simp [syrSumProb]
      have h1 : syrSumProb 1 (r + 1) = 1 / (2 : ℝ) ^ (r + 1) := by
        unfold syrSumProb
        simp only [show (1 : ℕ) ≠ 0 by decide, show ¬ (r + 1 < 1) by omega, ↓reduceIte,
          Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, one_div, inv_pow]
      rw [h0, h1, Nat.choose_zero_right, Nat.choose_zero_right, Nat.cast_one, pow_succ (2 : ℝ) r]
      ring
    | succ m =>
      have hp1 : syrSumProb (m + 1) (r + 1) = ((Nat.choose r m : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) := by
        unfold syrSumProb
        simp only [show m + 1 ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : r + 1 < m + 1
        · simp only [hlt, ↓reduceIte, Nat.choose_eq_zero_of_lt (by omega : r < m), Nat.cast_zero, zero_div]
        · simp only [hlt, ↓reduceIte, Nat.add_sub_cancel, one_div, inv_pow, ← div_eq_mul_inv]
      have hp2 : syrSumProb (m + 2) (r + 1) = ((Nat.choose r (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (r + 1) := by
        unfold syrSumProb
        simp only [show m + 2 ≠ 0 by omega, ↓reduceIte]
        by_cases hlt : r + 1 < m + 2
        · simp only [hlt, ↓reduceIte, Nat.choose_eq_zero_of_lt (by omega : r < m + 1), Nat.cast_zero, zero_div]
        · simp only [hlt, ↓reduceIte, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega,
            one_div, inv_pow, ← div_eq_mul_inv]
      rw [hp1, hp2, Nat.choose_succ_succ r m]
      push_cast
      rw [pow_succ (2 : ℝ) r]
      ring

/-- **Silver-Bullet Compressed `T^k` Renewal-Binomial Identity (`sum_comp_renewal_eq_binom`)**:
for ALL `k ≥ 1` and ALL `m ≥ 1`,
`∑_{v < k} 2^{-(v+1)} * (syrSumLaw (m - 1) {v + S < k} - syrSumLaw m {v + S < k}) = C(k, m) / 2^k`! -/
theorem sum_comp_renewal_eq_binom {k m : ℕ} (_hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) *
        (syrSumLaw (m - 1) (fun S => v + S < k) - syrSumLaw m (fun S => v + S < k)) =
      ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hterm : ∀ v ∈ Finset.range k,
      (1 / (2 : ℝ) ^ (v + 1)) *
        (syrSumLaw r (fun S => v + S < k) - syrSumLaw (r + 1) (fun S => v + S < k)) =
      ((Nat.choose (k - 1 - v) r : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    intro v hv
    have hvk : v < k := Finset.mem_range.mp hv
    have hpred : (fun S : ℕ => v + S < k) = (fun S : ℕ => S < k - v) := by
      ext S; omega
    rw [hpred]
    have hdiff := syrSumLaw_lt_sub_succ r (show 1 ≤ k - v by omega)
    rw [show k - v - 1 = k - 1 - v by omega] at hdiff
    rw [hdiff]
    have hpow : (2 : ℝ) ^ (v + 1) * (2 : ℝ) ^ (k - 1 - v) = (2 : ℝ) ^ k := by
      rw [← pow_add, show v + 1 + (k - 1 - v) = k by omega]
    rw [div_mul_div_comm, one_mul, hpow]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  congr 1
  have hrev : ∑ v ∈ Finset.range k, Nat.choose (k - 1 - v) r =
      ∑ j ∈ Finset.range k, Nat.choose j r := by
    refine Finset.sum_bij (fun v _ => k - 1 - v) ?_ ?_ ?_ ?_
    · intro v hv; rw [Finset.mem_range] at hv ⊢; omega
    · intro v₁ hv₁ v₂ hv₂ h; rw [Finset.mem_range] at hv₁ hv₂; omega
    · intro j hj; rw [Finset.mem_range] at hj; exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro v _; rfl
  have hnat : ∑ v ∈ Finset.range k, Nat.choose (k - 1 - v) r = Nat.choose k (r + 1) :=
    hrev.trans (hockey_stick k r)
  exact_mod_cast hnat

/-- **Silver-Bullet Standard `C^k` Renewal-Binomial Identity (`sum_std_renewal_eq_stdOddPMF`)**:
for ALL `k ≥ 1` and ALL `m ≥ 1`,
`∑_{v < k} 2^{-(v+1)} * (syrSumLaw (m - 1) {v + (m - 1) + S < k} - syrSumLaw m {v + m + S < k}) = stdOddPMF k m`! -/
theorem sum_std_renewal_eq_stdOddPMF {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) *
        (syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k) -
         syrSumLaw m (fun S => v + m + S < k)) =
      stdOddPMF k m := by
  by_cases hmk : m ≤ k
  · -- Split `m = 1` vs `m ≥ 2`
    by_cases hm1 : m = 1
    · subst hm1
      have hterm : ∀ v ∈ Finset.range k,
          (1 / (2 : ℝ) ^ (v + 1)) *
            (syrSumLaw 0 (fun S => v + 0 + S < k) - syrSumLaw 1 (fun S => v + 1 + S < k)) =
          if v < k - 1 then (2 : ℝ) / (2 : ℝ) ^ k else 1 / (2 : ℝ) ^ k := by
        intro v hv
        have hvk : v < k := Finset.mem_range.mp hv
        have hp1 : (fun S : ℕ => v + 0 + S < k) = (fun S => S < k - v) := by ext S; omega
        have hp2 : (fun S : ℕ => v + 1 + S < k) = (fun S => S < k - v - 1) := by ext S; omega
        rw [hp1, hp2]
        by_cases hlt : v < k - 1
        · simp only [hlt, ↓reduceIte]
          have hkv1 : 1 ≤ k - v - 1 := by omega
          have h0 : syrSumLaw 0 (fun S => S < k - v) = syrSumLaw 0 (fun S => S < k - v - 1) := by
            rw [syrSumLaw_lt_eq_sum, syrSumLaw_lt_eq_sum]
            conv_lhs => rw [show k - v = (k - v - 1) + 1 by omega, Finset.sum_range_succ]
            have hz : syrSumProb 0 (k - v - 1) = 0 := by
              unfold syrSumProb; simp [show k - v - 1 ≠ 0 by omega]
            linarith
          rw [h0, syrSumLaw_lt_sub_succ 0 hkv1, Nat.choose_zero_right, Nat.cast_one]
          have hpow : (2 : ℝ) ^ (v + 1) * (2 : ℝ) ^ (k - v - 1 - 1) * 2 = (2 : ℝ) ^ k := by
            rw [← pow_add, ← pow_succ, show v + 1 + (k - v - 1 - 1) + 1 = k by omega]
          rw [div_mul_div_comm, one_mul, div_eq_div_iff (by positivity) (by positivity)]
          linarith
        · simp only [hlt, ↓reduceIte]
          have hv_eq : v = k - 1 := by omega
          have hkv0 : k - v - 1 = 0 := by omega
          have hkv1 : k - v = 1 := by omega
          rw [hkv0, hkv1, syrSumLaw_lt_eq_sum, syrSumLaw_lt_eq_sum]
          simp only [Finset.range_one, Finset.sum_singleton, Finset.range_zero, Finset.sum_empty,
            syrSumProb, ↓reduceIte, sub_zero, mul_one, show v + 1 = k by omega]
      rw [Finset.sum_congr rfl hterm]
      have hsplit : ∑ v ∈ Finset.range k, (if v < k - 1 then (2 : ℝ) / (2 : ℝ) ^ k else 1 / (2 : ℝ) ^ k) =
          ((k - 1 : ℕ) : ℝ) * (2 / (2 : ℝ) ^ k) + 1 / (2 : ℝ) ^ k := by
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Finset.sum_range_succ]
        simp only [lt_irrefl, ↓reduceIte]
        have hcon : ∑ x ∈ Finset.range r,
            (if x < r then (2 : ℝ) / (2 : ℝ) ^ (r + 1) else 1 / (2 : ℝ) ^ (r + 1)) =
            ∑ _x ∈ Finset.range r, (2 : ℝ) / (2 : ℝ) ^ (r + 1) :=
          Finset.sum_congr rfl fun x hx => by simp [Finset.mem_range.mp hx]
        rw [hcon, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsplit]
      unfold stdOddPMF
      simp only [hmk, show (1 : ℕ) ≤ 1 by decide, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one]
      rw [show k - 1 + 1 = k by omega, show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 by
        rw [← pow_succ, show k - 1 + 1 = k by omega]]
      ring
    · -- Case `m ≥ 2` and `m ≤ k`!
      have hm2 : 2 ≤ m := by omega
      have hterm : ∀ v ∈ Finset.range k,
          (1 / (2 : ℝ) ^ (v + 1)) *
            (syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k) -
             syrSumLaw m (fun S => v + m + S < k)) =
          if v < k - m then
            (((Nat.choose (k - m - v - 1) (m - 1) : ℕ) : ℝ) +
              ((Nat.choose (k - m - v) (m - 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (k - m + 1)
          else 0 := by
        intro v hv
        have hvk : v < k := Finset.mem_range.mp hv
        have hp1 : (fun S : ℕ => v + (m - 1) + S < k) = (fun S => S < k - (v + (m - 1))) := by
          ext S; omega
        have hp2 : (fun S : ℕ => v + m + S < k) = (fun S => S < k - (v + m)) := by
          ext S; omega
        rw [hp1, hp2]
        by_cases hlt : v < k - m
        · simp only [hlt, ↓reduceIte]
          set L : ℕ := k - m - v
          have hL1 : 1 ≤ L := by dsimp only [L]; omega
          have heq1 : k - (v + (m - 1)) = L + 1 := by dsimp only [L]; omega
          have heq2 : k - (v + m) = L := by dsimp only [L]; omega
          rw [heq1, heq2]
          have hsplitL : syrSumLaw (m - 1) (fun S => S < L + 1) - syrSumLaw m (fun S => S < L) =
              (syrSumLaw (m - 1) (fun S => S < L) - syrSumLaw m (fun S => S < L)) +
              syrSumProb (m - 1) L := by
            rw [syrSumLaw_lt_eq_sum (m - 1) (L + 1), syrSumLaw_lt_eq_sum (m - 1) L,
              Finset.sum_range_succ]
            ring
          rw [hsplitL]
          have hdiff := syrSumLaw_lt_sub_succ (m - 1) hL1
          rw [show m - 1 + 1 = m by omega] at hdiff
          rw [hdiff]
          have hprob : syrSumProb (m - 1) L =
              ((Nat.choose (L - 1) (m - 2) : ℕ) : ℝ) / (2 : ℝ) ^ L := by
            unfold syrSumProb
            simp only [show m - 1 ≠ 0 by omega, ↓reduceIte]
            by_cases hLm : L < m - 1
            · simp only [hLm, ↓reduceIte, Nat.choose_eq_zero_of_lt (by omega : L - 1 < m - 2),
                Nat.cast_zero, zero_div]
            · simp only [hLm, ↓reduceIte, show m - 1 - 1 = m - 2 by omega, one_div, inv_pow,
                ← div_eq_mul_inv]
          rw [hprob]
          have hpascal : Nat.choose L (m - 1) = Nat.choose (L - 1) (m - 2) + Nat.choose (L - 1) (m - 1) := by
            have h := Nat.choose_succ_succ (L - 1) (m - 2)
            change Nat.choose (L - 1 + 1) (m - 2 + 1) =
              Nat.choose (L - 1) (m - 2) + Nat.choose (L - 1) (m - 2 + 1) at h
            rw [show L - 1 + 1 = L by omega, show m - 2 + 1 = m - 1 by omega] at h
            exact h
          have hpascalR : ((Nat.choose L (m - 1) : ℕ) : ℝ) =
              ((Nat.choose (L - 1) (m - 2) : ℕ) : ℝ) + ((Nat.choose (L - 1) (m - 1) : ℕ) : ℝ) := by
            exact_mod_cast hpascal
          have hpowL : (2 : ℝ) ^ L = (2 : ℝ) ^ (L - 1) * 2 := by
            rw [← pow_succ, show L - 1 + 1 = L by omega]
          have hpowK : (2 : ℝ) ^ (v + 1) * (2 : ℝ) ^ L = (2 : ℝ) ^ (k - m + 1) := by
            rw [← pow_add, show v + 1 + L = k - m + 1 by dsimp only [L]; omega]
          rw [hpascalR, ← hpowK, hpowL]
          field_simp [show (2 : ℝ) ^ (v + 1) ≠ 0 by positivity,
            show (2 : ℝ) ^ (L - 1) ≠ 0 by positivity]
          ring
        · simp only [hlt, ↓reduceIte]
          have h0_1 : syrSumLaw (m - 1) (fun S => S < k - (v + (m - 1))) = 0 := by
            rw [syrSumLaw_lt_eq_sum]
            refine Finset.sum_eq_zero fun S hS => ?_
            have hSlt : S < k - (v + (m - 1)) := Finset.mem_range.mp hS
            unfold syrSumProb
            simp [show m - 1 ≠ 0 by omega, show S < m - 1 by omega]
          have h0_2 : syrSumLaw m (fun S => S < k - (v + m)) = 0 := by
            rw [show k - (v + m) = 0 by omega, syrSumLaw_lt_eq_sum, Finset.range_zero, Finset.sum_empty]
          rw [h0_1, h0_2, sub_self, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      have htrunc_sum : ∑ v ∈ Finset.range k,
            (if v < k - m then
              (((Nat.choose (k - m - v - 1) (m - 1) : ℕ) : ℝ) +
                ((Nat.choose (k - m - v) (m - 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (k - m + 1)
            else 0) =
          ∑ v ∈ Finset.range (k - m),
            (((Nat.choose (k - m - v - 1) (m - 1) : ℕ) : ℝ) +
              ((Nat.choose (k - m - v) (m - 1) : ℕ) : ℝ)) / (2 : ℝ) ^ (k - m + 1) := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.range k).filter (fun v => v < k - m) = Finset.range (k - m) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      rw [htrunc_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      set n : ℕ := k - m
      have hsum1 : ∑ v ∈ Finset.range n, Nat.choose (n - v - 1) (m - 1) = Nat.choose n m := by
        have hrev : ∑ v ∈ Finset.range n, Nat.choose (n - v - 1) (m - 1) =
            ∑ j ∈ Finset.range n, Nat.choose j (m - 1) := by
          refine Finset.sum_bij (fun v _ => n - v - 1) ?_ ?_ ?_ ?_
          · intro v hv; rw [Finset.mem_range] at hv ⊢; omega
          · intro v₁ hv₁ v₂ hv₂ h; rw [Finset.mem_range] at hv₁ hv₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro v _; rfl
        rw [hrev, hockey_stick, show m - 1 + 1 = m by omega]
      have hsum2 : ∑ v ∈ Finset.range n, Nat.choose (n - v) (m - 1) = Nat.choose (n + 1) m := by
        have hrev : ∑ v ∈ Finset.range n, Nat.choose (n - v) (m - 1) =
            ∑ j ∈ Finset.range n, Nat.choose (j + 1) (m - 1) := by
          refine Finset.sum_bij (fun v _ => n - v - 1) ?_ ?_ ?_ ?_
          · intro v hv; rw [Finset.mem_range] at hv ⊢; omega
          · intro v₁ hv₁ v₂ hv₂ h; rw [Finset.mem_range] at hv₁ hv₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro v hv; rw [Finset.mem_range] at hv; congr 1; omega
        have hshift : ∑ j ∈ Finset.range (n + 1), Nat.choose j (m - 1) =
            ∑ j ∈ Finset.range n, Nat.choose (j + 1) (m - 1) := by
          rw [Finset.sum_range_succ', Nat.choose_eq_zero_of_lt (by omega : 0 < m - 1), add_zero]
        rw [hrev, ← hshift, hockey_stick, show m - 1 + 1 = m by omega]
      have hsum1R : ∑ v ∈ Finset.range n, ((Nat.choose (n - v - 1) (m - 1) : ℕ) : ℝ) =
          ((Nat.choose n m : ℕ) : ℝ) := by exact_mod_cast hsum1
      have hsum2R : ∑ v ∈ Finset.range n, ((Nat.choose (n - v) (m - 1) : ℕ) : ℝ) =
          ((Nat.choose (n + 1) m : ℕ) : ℝ) := by exact_mod_cast hsum2
      rw [hsum1R, hsum2R]
      have hpas : Nat.choose (n + 1) m = Nat.choose n (m - 1) + Nat.choose n m := by
        have h := Nat.choose_succ_succ n (m - 1)
        change Nat.choose (n + 1) (m - 1 + 1) = Nat.choose n (m - 1) + Nat.choose n (m - 1 + 1) at h
        rw [show m - 1 + 1 = m by omega] at h
        exact h
      have hpasR : ((Nat.choose (n + 1) m : ℕ) : ℝ) =
          ((Nat.choose n (m - 1) : ℕ) : ℝ) + ((Nat.choose n m : ℕ) : ℝ) := by exact_mod_cast hpas
      rw [hpasR]
      unfold stdOddPMF
      simp only [hmk, hm, ↓reduceIte]
      change (((Nat.choose n m : ℕ) : ℝ) + (((Nat.choose n (m - 1) : ℕ) : ℝ) +
          ((Nat.choose n m : ℕ) : ℝ))) / (2 : ℝ) ^ (n + 1) =
        ((Nat.choose n m : ℕ) : ℝ) / (2 : ℝ) ^ n +
        ((Nat.choose n (m - 1) : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
      rw [pow_succ (2 : ℝ) n]
      ring
  · -- Case `m > k`: both sides are `0`!
    unfold stdOddPMF
    simp only [hmk, ↓reduceIte]
    refine Finset.sum_eq_zero fun v hv => ?_
    have h0_1 : syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k) = 0 := by
      have hp : (fun S : ℕ => v + (m - 1) + S < k) = (fun S => S < k - (v + (m - 1))) := by
        ext S; omega
      rw [hp, syrSumLaw_lt_eq_sum]
      refine Finset.sum_eq_zero fun S hS => ?_
      have hSlt : S < k - (v + (m - 1)) := Finset.mem_range.mp hS
      unfold syrSumProb
      by_cases hm1 : m - 1 = 0
      · omega
      · simp [hm1, show S < m - 1 by omega]
    have h0_2 : syrSumLaw m (fun S => v + m + S < k) = 0 := by
      have hp : (fun S : ℕ => v + m + S < k) = (fun S => S < 0) := by ext S; omega
      rw [hp, syrSumLaw_lt_eq_sum, Finset.range_zero, Finset.sum_empty]
    rw [h0_1, h0_2, sub_self, mul_zero]

/-- Elementary finite-sum geometric bound for negative binomial tilting:
for `0 ≤ p < 1`, `m ≥ 1`, and ANY `L : ℕ`,
`∑_{S < L, m ≤ S} C(S - 1, m - 1) * p^S ≤ (p / (1 - p))^m`. -/
private lemma negBinom_trunc_sum_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∀ m : ℕ, 1 ≤ m → ∀ L : ℕ,
      ∑ S ∈ Finset.range L, (if m ≤ S then ((Nat.choose (S - 1) (m - 1) : ℕ) : ℝ) * p ^ S else 0) ≤
        (p / (1 - p)) ^ m := by
  have hgeom : ∀ a L : ℕ, ∑ S ∈ Finset.range L, (if a < S then p ^ S else 0) ≤ p ^ (a + 1) / (1 - p) := by
    intro a L
    have h1mp : 0 < 1 - p := by linarith
    have hmul : (1 - p) * ∑ S ∈ Finset.range L, (if a < S then p ^ S else 0) ≤ p ^ (a + 1) := by
      by_cases hL : L ≤ a + 1
      · have hz : ∑ S ∈ Finset.range L, (if a < S then p ^ S else 0) = 0 :=
          Finset.sum_eq_zero fun S hS => by
            have := Finset.mem_range.mp hS; simp [show ¬ (a < S) by omega]
        rw [hz, mul_zero]; positivity
      · have hfilt : ∑ S ∈ Finset.range L, (if a < S then p ^ S else 0) =
            ∑ j ∈ Finset.range (L - (a + 1)), p ^ (a + 1 + j) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun S _ => S - (a + 1)) ?_ ?_ ?_ ?_
          · intro S hS; rw [Finset.mem_filter, Finset.mem_range] at hS; exact Finset.mem_range.mpr (by omega)
          · intro S₁ hS₁ S₂ hS₂ h
            rw [Finset.mem_filter] at hS₁ hS₂; omega
          · intro j hj; rw [Finset.mem_range] at hj
            exact ⟨a + 1 + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro S hS; rw [Finset.mem_filter] at hS; congr 1; omega
        rw [hfilt]
        have hpull : ∑ j ∈ Finset.range (L - (a + 1)), p ^ (a + 1 + j) =
            p ^ (a + 1) * ∑ j ∈ Finset.range (L - (a + 1)), p ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => pow_add p (a + 1) j
        rw [hpull]
        have hgeom_eq : (1 - p) * (p ^ (a + 1) * ∑ j ∈ Finset.range (L - (a + 1)), p ^ j) =
            p ^ (a + 1) * (1 - p ^ (L - (a + 1))) := by
          calc (1 - p) * (p ^ (a + 1) * ∑ j ∈ Finset.range (L - (a + 1)), p ^ j)
              = p ^ (a + 1) * ((∑ j ∈ Finset.range (L - (a + 1)), p ^ j) * (1 - p)) := by ring
            _ = p ^ (a + 1) * (1 - p ^ (L - (a + 1))) := by rw [geom_sum_mul_neg]
        rw [hgeom_eq]
        have hle1 : 1 - p ^ (L - (a + 1)) ≤ 1 := by linarith [pow_nonneg hp0 (L - (a + 1))]
        nlinarith [pow_nonneg hp0 (a + 1)]
    exact (le_div_iff₀ h1mp).mpr (by linarith)
  intro m hm
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  induction r with
  | zero =>
    intro L
    simp only [zero_add, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_one]
    have h := hgeom 0 L
    simp only [zero_add, pow_one] at h
    convert h using 2 with S
    by_cases h1 : 1 ≤ S
    · simp [h1, show 0 < S by omega]
    · simp [h1, show ¬ (0 < S) by omega]
  | succ r ih =>
    intro L
    have h1mp : 0 < 1 - p := by linarith
    -- Express `C(S - 1, r + 1) = ∑ j ∈ range (S - 1), C(j, r)` via Hockey-Stick and swap sums!
    have hterm : ∀ S ∈ Finset.range L,
        (if r + 2 ≤ S then ((Nat.choose (S - 1) (r + 1) : ℕ) : ℝ) * p ^ S else 0) =
        ∑ a ∈ Finset.range L,
          (if r + 1 ≤ a then ((Nat.choose (a - 1) r : ℕ) : ℝ) * (if a < S then p ^ S else 0) else 0) := by
      intro S hS
      have hSL : S < L := Finset.mem_range.mp hS
      by_cases hS2 : r + 2 ≤ S
      · simp only [hS2, ↓reduceIte]
        have hhs' : Nat.choose (S - 1) (r + 1) =
            ∑ a ∈ Finset.range L, (if r + 1 ≤ a then (if a < S then Nat.choose (a - 1) r else 0) else 0) := by
          rw [← hockey_stick (S - 1) r]
          have hdrop : ∑ j ∈ Finset.range (S - 1), Nat.choose j r =
              ∑ j ∈ (Finset.range (S - 1)).filter (fun j => r ≤ j), Nat.choose j r := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : r ≤ j
            · simp [hj]
            · simp [hj, Nat.choose_eq_zero_of_lt (by omega : j < r)]
          rw [hdrop]
          have hsum_ite : ∑ a ∈ Finset.range L,
                (if r + 1 ≤ a then (if a < S then Nat.choose (a - 1) r else 0) else 0) =
              ∑ a ∈ (Finset.range L).filter (fun a => r + 1 ≤ a ∧ a < S), Nat.choose (a - 1) r := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => by split_ifs <;> omega
          rw [hsum_ite]
          refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
          · intro j₁ _ j₂ _ h; omega
          · intro a ha
            rw [Finset.mem_filter, Finset.mem_range] at ha
            exact ⟨a - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
          · intro j _; simp
        have hhsR : ((Nat.choose (S - 1) (r + 1) : ℕ) : ℝ) =
            ∑ a ∈ Finset.range L,
              (if r + 1 ≤ a then (if a < S then ((Nat.choose (a - 1) r : ℕ) : ℝ) else 0) else 0) := by
          rw [hhs']; push_cast
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [hhsR, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
      · simp only [hS2, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun a _ => ?_
        split_ifs with h1 h2
        · omega
        · simp
        · rfl
    have hswap : ∑ S ∈ Finset.range L,
          (if r + 1 + 1 ≤ S then ((Nat.choose (S - 1) (r + 1 + 1 - 1) : ℕ) : ℝ) * p ^ S else 0) =
        ∑ a ∈ Finset.range L, ∑ S ∈ Finset.range L,
          (if r + 1 ≤ a then ((Nat.choose (a - 1) r : ℕ) : ℝ) * (if a < S then p ^ S else 0) else 0) := by
      have h1 : ∑ S ∈ Finset.range L,
            (if r + 1 + 1 ≤ S then ((Nat.choose (S - 1) (r + 1 + 1 - 1) : ℕ) : ℝ) * p ^ S else 0) =
          ∑ S ∈ Finset.range L,
            (if r + 2 ≤ S then ((Nat.choose (S - 1) (r + 1) : ℕ) : ℝ) * p ^ S else 0) := by
        refine Finset.sum_congr rfl fun S _ => by simp only [Nat.add_sub_cancel]
      rw [h1, Finset.sum_congr rfl hterm, Finset.sum_comm]
    rw [hswap]
    calc ∑ a ∈ Finset.range L, ∑ S ∈ Finset.range L,
            (if r + 1 ≤ a then ((Nat.choose (a - 1) r : ℕ) : ℝ) * (if a < S then p ^ S else 0) else 0)
        = ∑ a ∈ Finset.range L,
            (if r + 1 ≤ a then ((Nat.choose (a - 1) r : ℕ) : ℝ) *
              ∑ S ∈ Finset.range L, (if a < S then p ^ S else 0) else 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : r + 1 ≤ a
          · simp only [ha, ↓reduceIte, Finset.mul_sum]
          · simp [ha]
      _ ≤ ∑ a ∈ Finset.range L,
            (if r + 1 ≤ a then ((Nat.choose (a - 1) r : ℕ) : ℝ) * (p ^ (a + 1) / (1 - p)) else 0) := by
          refine Finset.sum_le_sum fun a _ => ?_
          by_cases ha : r + 1 ≤ a
          · simp only [ha, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (hgeom a L) (Nat.cast_nonneg _)
          · simp [ha]
      _ = (p / (1 - p)) * ∑ a ∈ Finset.range L,
            (if r + 1 ≤ a then ((Nat.choose (a - 1) r : ℕ) : ℝ) * p ^ a else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : r + 1 ≤ a
          · simp only [ha, ↓reduceIte, pow_succ]; ring
          · simp [ha]
      _ ≤ (p / (1 - p)) * (p / (1 - p)) ^ (r + 1) :=
          mul_le_mul_of_nonneg_left (ih (by omega) L) (by positivity)
      _ = (p / (1 - p)) ^ (r + 2) := by rw [← pow_succ']

/-- **Elementary Exponential Lower-Tail Chernoff Bound for `syrSumLaw`**:
for ANY `0 < α < 2`, ANY `m ≥ 1`, and ANY `L : ℕ` with `L ≤ α * m`:
`syrSumLaw m {S < L} ≤ exp(-((2 - α) / 4)^2 * m)`! -/
theorem syrSumLaw_lower_tail_exp {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {m L : ℕ} (hm : 1 ≤ m) (hL : (L : ℝ) ≤ α * (m : ℝ)) :
    syrSumLaw m (fun S => S < L) ≤ Real.exp (-(((2 - α) / 4) ^ 2 * (m : ℝ))) := by
  rw [syrSumLaw_lt_eq_sum]
  set y : ℝ := (2 - α) / 4
  have hy_pos : 0 < y := by dsimp only [y]; linarith
  have hy_lt : y < 1 / 2 := by dsimp only [y]; linarith
  set u : ℝ := 1 + y / 2
  have hu_gt1 : 1 < u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := by linarith
  set p : ℝ := 1 / (2 * u)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p < 1 := by dsimp only [p]; rw [div_lt_one (by positivity)]; linarith
  have hstep1 : ∑ S ∈ Finset.range L, syrSumProb m S ≤
      u ^ L * ∑ S ∈ Finset.range L,
        (if m ≤ S then ((Nat.choose (S - 1) (m - 1) : ℕ) : ℝ) * p ^ S else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hSL : S < L := Finset.mem_range.mp hS
    unfold syrSumProb
    have hm0 : m ≠ 0 := by omega
    by_cases hSm : S < m
    · have hnot : ¬ (m ≤ S) := by omega
      simp [hm0, hSm, hnot]
    · have hmS : m ≤ S := by omega
      simp only [hm0, hSm, hmS, ↓reduceIte]
      have hpow_le : u ^ S ≤ u ^ L := pow_le_pow_right₀ (le_of_lt hu_gt1) (le_of_lt hSL)
      have hp_eq : u ^ S * p ^ S = (1 / 2 : ℝ) ^ S := by
        rw [← mul_pow]; dsimp only [p]; field_simp [ne_of_gt hu_pos]
      calc ((Nat.choose (S - 1) (m - 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ S
          = ((Nat.choose (S - 1) (m - 1) : ℕ) : ℝ) * (u ^ S * p ^ S) := by rw [hp_eq]
        _ ≤ ((Nat.choose (S - 1) (m - 1) : ℕ) : ℝ) * (u ^ L * p ^ S) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity))
              (Nat.cast_nonneg _)
        _ = u ^ L * (((Nat.choose (S - 1) (m - 1) : ℕ) : ℝ) * p ^ S) := by ring
  have hnb := negBinom_trunc_sum_le hp0 hp1 m hm L
  have hratio : p / (1 - p) = 1 / (1 + y) := by
    dsimp only [p, u]
    have h1 : 2 * (1 + y / 2) ≠ 0 := by linarith
    have h2 : 1 - 1 / (2 * (1 + y / 2)) = (1 + y) / (2 * (1 + y / 2)) := by
      field_simp [h1]; ring
    rw [h2, div_div_div_cancel_right₀ h1]
  have huL_le : u ^ L ≤ Real.exp ((y - 2 * y ^ 2) * (m : ℝ)) := by
    have hu_exp : u ≤ Real.exp (y / 2) := by
      dsimp only [u]; linarith [Real.add_one_le_exp (y / 2)]
    have h1 : u ^ L ≤ (Real.exp (y / 2)) ^ L := pow_le_pow_left₀ (le_of_lt hu_pos) hu_exp L
    rw [← Real.exp_nat_mul] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have hα_eq : α = 2 - 4 * y := by dsimp only [y]; ring
    have hmul := mul_le_mul_of_nonneg_right hL (show 0 ≤ y / 2 by linarith)
    have hrhs : α * (m : ℝ) * (y / 2) = (y - 2 * y ^ 2) * (m : ℝ) := by rw [hα_eq]; ring
    linarith only [hmul, hrhs]
  have h1py_ge : Real.exp ((y - y ^ 2) * (m : ℝ)) ≤ (1 + y) ^ m := by
    have h1 : Real.exp (y - y ^ 2) ≤ 1 + y := by
      have ha : 1 - y + y ^ 2 ≤ Real.exp (-y + y ^ 2) := by
        linarith [Real.add_one_le_exp (-y + y ^ 2)]
      have hb : 1 ≤ (1 + y) * (1 - y + y ^ 2) := by
        have : (1 + y) * (1 - y + y ^ 2) = 1 + y ^ 3 := by ring
        rw [this]; linarith [pow_pos hy_pos 3]
      have hc : 1 ≤ (1 + y) * Real.exp (-y + y ^ 2) :=
        le_trans hb (mul_le_mul_of_nonneg_left ha (by linarith))
      have hd : Real.exp (y - y ^ 2) * Real.exp (-y + y ^ 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      nlinarith [Real.exp_pos (y - y ^ 2), Real.exp_pos (-y + y ^ 2)]
    have hpow := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 m
    rw [← Real.exp_nat_mul] at hpow
    rwa [mul_comm] at hpow
  calc ∑ S ∈ Finset.range L, syrSumProb m S
      ≤ u ^ L * (1 / (1 + y)) ^ m := by
        rw [← hratio]; exact le_trans hstep1 (mul_le_mul_of_nonneg_left hnb (by positivity))
    _ = u ^ L / (1 + y) ^ m := by rw [one_div, inv_pow, ← div_eq_mul_inv]
    _ ≤ Real.exp ((y - 2 * y ^ 2) * (m : ℝ)) / Real.exp ((y - y ^ 2) * (m : ℝ)) :=
        div_le_div₀ (by positivity) huL_le (Real.exp_pos _) h1py_ge
    _ = Real.exp (-(((2 - α) / 4) ^ 2 * (m : ℝ))) := by
        rw [← Real.exp_sub]; congr 1; dsimp only [y]; ring

/-- Exact `m = 0` error bound for `compOddCount` and `stdOddCount` on `[1, X]`:
`probIcc X {k ≤ twoVal n} = ⌊X / 2^k⌋ / X`, which differs from `1 / 2^k` by `≤ 1 / X`. -/
private lemma probIcc_twoVal_ge_sub (X k : ℕ) (hX : 1 ≤ X) :
    |probIcc X (fun n => k ≤ twoVal n) - 1 / (2 : ℝ) ^ k| ≤ 1 / (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hcard : ((Finset.Icc 1 X).filter (fun n => k ≤ twoVal n)).card = X / 2 ^ k := by
    have heq : (Finset.Icc 1 X).filter (fun n => k ≤ twoVal n) =
        (Finset.Icc 1 (X / 2 ^ k)).image (fun q => 2 ^ k * q) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnX⟩, hkv⟩
        have hdvd : 2 ^ k ∣ n := by
          rw [← twoVal_mul_stripTwos n]
          exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hkv) _
        refine ⟨n / 2 ^ k, ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdvd⟩
        rcases hdvd with ⟨q, hq⟩
        have hq1 : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          rw [hq0, mul_zero] at hq
          omega
        rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]; exact hq1
      · rintro ⟨q, ⟨hq1, hqle⟩, rfl⟩
        have h2pos : 0 < 2 ^ k := Nat.two_pow_pos k
        refine ⟨⟨by nlinarith, le_trans (Nat.mul_le_mul_left _ hqle) (Nat.mul_div_le X (2 ^ k))⟩, ?_⟩
        have hmul : 2 ^ k * q = 2 ^ (k + twoVal q) * stripTwos q := by
          rw [pow_add, mul_assoc, twoVal_mul_stripTwos]
        rw [hmul, twoVal_two_pow_mul_odd_lclt (Nat.odd_iff.mpr (stripTwos_mod_two hq1))]
        omega
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) h),
      Nat.card_Icc, Nat.add_sub_cancel]
  have hprob_eq : probIcc X (fun n => k ≤ twoVal n) = ((X / 2 ^ k : ℕ) : ℝ) / (X : ℝ) := by
    unfold probIcc
    congr 1
    exact_mod_cast (by convert hcard)
  rw [hprob_eq]
  have hlo : (X : ℝ) - (2 : ℝ) ^ k ≤ ((X / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k := by
    have hnat : X < 2 ^ k * (X / 2 ^ k) + 2 ^ k := by
      have := Nat.div_add_mod X (2 ^ k); have := Nat.mod_lt X (Nat.two_pow_pos k); omega
    have hR : (X : ℝ) < (2 : ℝ) ^ k * ((X / 2 ^ k : ℕ) : ℝ) + (2 : ℝ) ^ k := by exact_mod_cast hnat
    linarith
  have hhi : ((X / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ (X : ℝ) := by
    have : X / 2 ^ k * 2 ^ k ≤ X := by rw [mul_comm]; exact Nat.mul_div_le X (2 ^ k)
    exact_mod_cast this
  have hdiff : ((X / 2 ^ k : ℕ) : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ k =
      (((X / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k - (X : ℝ)) / ((X : ℝ) * (2 : ℝ) ^ k) := by
    field_simp [ne_of_gt hX_pos, ne_of_gt h2k_pos]
  rw [hdiff, abs_div, abs_of_pos (mul_pos hX_pos h2k_pos),
    div_le_div_iff₀ (mul_pos hX_pos h2k_pos) hX_pos, one_mul]
  have habs : |((X / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k - (X : ℝ)| ≤ (2 : ℝ) ^ k := by
    rw [abs_le]; constructor <;> linarith
  nlinarith

/-- Helper: difference between truncated slice sum `∑_{v < K} q v / 2^(v+1)` and full sum
`∑_{v < k} q v / 2^(v+1)` when `q v ∈ [0, 1]` and `q v = 0` for `v ≥ k` is `≤ 1 / 2^K`. -/
private lemma sum_slice_trunc_diff {k K : ℕ} {q : ℕ → ℝ}
    (hq0 : ∀ v, 0 ≤ q v) (hq1 : ∀ v, q v ≤ 1) (hzero : ∀ v, k ≤ v → q v = 0) :
    |∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1) -
      ∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1)| ≤ 1 / (2 : ℝ) ^ K := by
  by_cases hKk : K ≤ k
  · have hsub : ∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1) -
        ∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1) =
        ∑ v ∈ (Finset.range k).filter (fun v => K ≤ v), q v / (2 : ℝ) ^ (v + 1) := by
      have hsplit : Finset.range k = Finset.range K ∪ (Finset.range k).filter (fun v => K ≤ v) := by
        ext v; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
      have hdisj : Disjoint (Finset.range K) ((Finset.range k).filter (fun v => K ≤ v)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have := Finset.mem_range.mp hv1; have := (Finset.mem_filter.mp hv2).2; omega
      conv_lhs => rw [hsplit, Finset.sum_union hdisj]
      ring
    rw [abs_sub_comm, hsub, abs_of_nonneg (Finset.sum_nonneg fun v _ => div_nonneg (hq0 v) (by positivity))]
    calc ∑ v ∈ (Finset.range k).filter (fun v => K ≤ v), q v / (2 : ℝ) ^ (v + 1)
        ≤ ∑ v ∈ (Finset.range k).filter (fun v => K ≤ v), (1 : ℝ) / (2 : ℝ) ^ (v + 1) :=
          Finset.sum_le_sum fun v _ => div_le_div_of_nonneg_right (hq1 v) (by positivity)
      _ = ∑ v ∈ Finset.range k, (1 : ℝ) / (2 : ℝ) ^ (v + 1) -
          ∑ v ∈ Finset.range K, (1 : ℝ) / (2 : ℝ) ^ (v + 1) := by
          have hsplit : Finset.range k = Finset.range K ∪ (Finset.range k).filter (fun v => K ≤ v) := by
            ext v; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
          have hdisj : Disjoint (Finset.range K) ((Finset.range k).filter (fun v => K ≤ v)) := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2; have := Finset.mem_range.mp hv1; have := (Finset.mem_filter.mp hv2).2; omega
          conv_rhs => rw [hsplit, Finset.sum_union hdisj]
          ring
      _ = 1 / (2 : ℝ) ^ K - 1 / (2 : ℝ) ^ k := by
          rw [sum_inv_two_pow_succ, sum_inv_two_pow_succ]; ring
      _ ≤ 1 / (2 : ℝ) ^ K := by linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k by positivity]
  · have hEq : ∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1) =
        ∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1) := by
      have hsplit : Finset.range K = Finset.range k ∪ (Finset.range K).filter (fun v => k ≤ v) := by
        ext v; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_filter]; omega
      have hdisj : Disjoint (Finset.range k) ((Finset.range K).filter (fun v => k ≤ v)) := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2; have := Finset.mem_range.mp hv1; have := (Finset.mem_filter.mp hv2).2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hz : ∑ v ∈ (Finset.range K).filter (fun v => k ≤ v), q v / (2 : ℝ) ^ (v + 1) = 0 :=
        Finset.sum_eq_zero fun v hv => by rw [hzero v (Finset.mem_filter.mp hv).2, zero_div]
      rw [hz, add_zero]
    rw [hEq, sub_self, abs_zero]; positivity

/-- Helper: difference of two `probOddIcc` events when `Q ⊆ P` equals `probOddIcc X (P ∧ ¬ Q)`. -/
private lemma probOddIcc_sub_of_imp {X : ℕ} {P Q : ℕ → Prop}
    (himp : ∀ N ∈ oddIcc X, Q N → P N) :
    probOddIcc X (fun N => P N ∧ ¬ Q N) = probOddIcc X P - probOddIcc X Q := by
  unfold probOddIcc
  rw [← sub_div]
  congr 1
  have hsub : (oddIcc X).filter Q ⊆ (oddIcc X).filter P := fun N hN => by
    rcases Finset.mem_filter.mp hN with ⟨hN1, hQ⟩
    exact Finset.mem_filter.mpr ⟨hN1, himp N hN1 hQ⟩
  have hsdiff : (oddIcc X).filter (fun N => P N ∧ ¬ Q N) =
      (oddIcc X).filter P \ (oddIcc X).filter Q := by
    ext N; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hcard_sdiff : ((oddIcc X).filter (fun N => P N ∧ ¬ Q N)).card +
      ((oddIcc X).filter Q).card = ((oddIcc X).filter P).card := by
    rw [hsdiff]
    exact Finset.card_sdiff_add_card_eq_card hsub
  have hcast : (((oddIcc X).filter (fun N => P N ∧ ¬ Q N)).card : ℝ) +
      (((oddIcc X).filter Q).card : ℝ) = (((oddIcc X).filter P).card : ℝ) := by
    exact_mod_cast hcard_sdiff
  have hsubR : (((oddIcc X).filter (fun N => P N ∧ ¬ Q N)).card : ℝ) =
      (((oddIcc X).filter P).card : ℝ) - (((oddIcc X).filter Q).card : ℝ) := by linarith
  convert hsubR

/-- Elementary exponential-to-inverse-square bound: `exp(-(γ * x)) ≤ (2 / γ^2) * x^(-2)`. -/
private lemma exp_neg_mul_le_rpow_neg_two {γ x : ℝ} (hγ : 0 < γ) (hx : 0 < x) :
    Real.exp (-(γ * x)) ≤ (2 / γ ^ 2) * x ^ (-(2 : ℝ)) := by
  have h2 := (mul_exp_neg_le (mul_nonneg (le_of_lt hγ) (le_of_lt hx))).2
  have hpow : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hx), Real.rpow_two]
  rw [hpow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hx 2), le_div_iff₀ (sq_pos_of_pos hγ)]
  have : Real.exp (-(γ * x)) * x ^ 2 * γ ^ 2 = (γ * x) ^ 2 * Real.exp (-(γ * x)) := by ring
  linarith only [h2, this]

/-- Helper: for any `0 < c_lo < c_hi < 1 / log(4/3)` and `A = 2`, explicit large-`X` slice
parameters `K(X)` so every `v < K(X)` satisfies `X / 2^v ≥ 2`, `m ≤ ⌊c_hi * log(X / 2^v)⌋₊`
whenever `m ≤ ⌊c_lo * log X⌋₊`, `1 / 2^K ≤ (log X)^(-2)`, `K / X ≤ (log X)^(-2)`, and
`(log(X / 2^v))^(-2) ≤ (c_hi / c_lo)^2 * (log X)^(-2)`. -/
private lemma exists_twoVal_slice_params {c_lo c_hi : ℝ}
    (hc0 : 0 < c_lo) (hclt : c_lo < c_hi) :
    ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
      ∃ K : ℕ,
        1 / (2 : ℝ) ^ K ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
        (K : ℝ) / (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ∧
        ∀ v < K, 2 ≤ X / 2 ^ v ∧
          (c_lo / c_hi) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) ∧
          (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ)) ≤
            (c_hi / c_lo) ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hchi_pos : 0 < c_hi := lt_trans hc0 hclt
  set δ : ℝ := 1 - c_lo / c_hi
  have hδ_pos : 0 < δ := by dsimp only [δ]; rw [sub_pos, div_lt_one hchi_pos]; exact hclt
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; have : 0 < c_lo / c_hi := div_pos hc0 hchi_pos; linarith
  obtain ⟨X₀_pow, _, hpow_bd⟩ := exists_log_pow_le_rpow (δ := δ / 2) (by positivity) 2 (by norm_num)
  obtain ⟨X₀_3, _, hpow_bd3⟩ := exists_log_pow_le_rpow (δ := 1 / 2) (by norm_num) 3 (by norm_num)
  set X₀ : ℕ := max (max X₀_pow X₀_3) (max 16 (Nat.ceil ((2 : ℝ) ^ 10) ^ (Nat.ceil (2 / δ) + 1) + 1))
  refine ⟨X₀, le_trans (by omega) (le_max_right _ _), fun X hX => ?_⟩
  have hX2 : 2 ≤ X := le_trans (by omega) (le_trans (le_max_right _ _) hX)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set L : ℕ := Nat.ceil (Real.log (X : ℝ)) + 2
  set K : ℕ := 2 * (Nat.log 2 L + 1) + 2
  refine ⟨K, ?_, ?_, ?_⟩
  · have hlt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have hlog_le_L : Real.log (X : ℝ) ≤ (L : ℝ) := by
      dsimp only [L]; push_cast; linarith [Nat.le_ceil (Real.log (X : ℝ))]
    have h2K_ge : (Real.log (X : ℝ)) ^ 2 ≤ (2 : ℝ) ^ K := by
      have h1 : (Real.log (X : ℝ)) ^ 2 ≤ ((2 ^ (Nat.log 2 L + 1) : ℕ) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlogX_pos) (le_trans hlog_le_L (by exact_mod_cast le_of_lt hlt)) 2
      have h2 : ((2 ^ (Nat.log 2 L + 1) : ℕ) : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (Nat.log 2 L + 1)) := by
        push_cast; rw [← pow_mul, mul_comm]
      rw [h2] at h1
      exact le_trans h1 (pow_le_pow_right₀ (by norm_num) (by dsimp only [K]; omega))
    rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
    exact inv_anti₀ (pow_pos hlogX_pos 2) h2K_ge
  · have hX3_ge : X₀_3 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hbd3 := hpow_bd3 X hX3_ge
    have hK_lin : (K : ℝ) ≤ 4 * (Real.log (X : ℝ) + 3) := by
      have hLne : L ≠ 0 := by dsimp only [L]; omega
      have hlogL : Nat.log 2 L + 1 ≤ L := by
        have := Nat.log_lt_self 2 hLne; omega
      have hnat : K ≤ 4 * L := by dsimp only [K]; omega
      have hR : (K : ℝ) ≤ 4 * (L : ℝ) := by exact_mod_cast hnat
      have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) + 3 := by
        dsimp only [L]; push_cast; linarith [Nat.ceil_lt_add_one (le_of_lt hlogX_pos)]
      linarith
    have h4_le : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
      have hsq : (4 : ℝ) ^ 2 ≤ ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((X : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (le_of_lt hX_pos)]
        have hexp : (1 / 2 : ℝ) * (2 : ℕ) = 1 := by norm_num
        rw [hexp, Real.rpow_one]; linarith
      nlinarith [Real.rpow_nonneg (le_of_lt hX_pos) (1 / 2 : ℝ)]
    have hK_prod : (K : ℝ) * (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) := by
      calc (K : ℝ) * (Real.log (X : ℝ)) ^ 2
          ≤ (4 * (Real.log (X : ℝ) + 3)) * (Real.log (X : ℝ) + 3) ^ 2 :=
            mul_le_mul hK_lin (pow_le_pow_left₀ (le_of_lt hlogX_pos) (by linarith) 2) (by positivity) (by positivity)
        _ = 4 * (Real.log (X : ℝ) + 3) ^ 3 := by ring
        _ ≤ (X : ℝ) ^ (1 / 2 : ℝ) * ((X : ℝ) ^ (1 / 2 : ℝ) / 64) :=
            mul_le_mul h4_le hbd3 (by positivity) (by positivity)
        _ = (X : ℝ) / 64 := by rw [mul_div_assoc', ← Real.rpow_add hX_pos]; norm_num
        _ ≤ (X : ℝ) := by linarith
    rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← one_div, div_le_div_iff₀ hX_pos (pow_pos hlogX_pos 2), one_mul]
    exact hK_prod
  · have h2K_le : (2 : ℝ) ^ K ≤ 16 * (Real.log (X : ℝ) + 3) ^ 2 := by
      have hle : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by dsimp only [L]; omega)
      have hL_le : (L : ℝ) ≤ Real.log (X : ℝ) + 3 := by
        dsimp only [L]; push_cast; linarith [Nat.ceil_lt_add_one (le_of_lt hlogX_pos)]
      have hstep : (2 : ℝ) ^ (Nat.log 2 L + 1) ≤ 2 * (Real.log (X : ℝ) + 3) := by
        rw [pow_succ']
        have : ((2 ^ Nat.log 2 L : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
        push_cast at this; linarith
      have hpow2 := pow_le_pow_left₀ (by positivity) hstep 2
      rw [mul_pow, ← pow_mul, mul_comm (Nat.log 2 L + 1) 2] at hpow2
      dsimp only [K]; rw [pow_add]; norm_num; linarith
    have h2K_rpow : (2 : ℝ) ^ K ≤ (X : ℝ) ^ δ / 2 := by
      have hX_pow : X₀_pow ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
      have hbd := hpow_bd X hX_pow
      have h1024 : (2 : ℝ) ^ 10 ≤ (X : ℝ) ^ (δ / 2) := by
        have hX_ge : (Nat.ceil ((2 : ℝ) ^ 10) : ℝ) ^ (Nat.ceil (2 / δ) + 1) ≤ (X : ℝ) := by
          have hnat : Nat.ceil ((2 : ℝ) ^ 10) ^ (Nat.ceil (2 / δ) + 1) ≤ X :=
            le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hX))
          exact_mod_cast hnat
        have hbase_ge : (2 : ℝ) ^ 10 ≤ (Nat.ceil ((2 : ℝ) ^ 10) : ℝ) := Nat.le_ceil _
        have h1 : ((2 : ℝ) ^ 10) ^ (2 / δ) ≤ ((2 : ℝ) ^ 10) ^ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [Nat.le_ceil (2 / δ)])
        have h2 : ((2 : ℝ) ^ 10) ^ ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) ≤
            (Nat.ceil ((2 : ℝ) ^ 10) : ℝ) ^ (Nat.ceil (2 / δ) + 1) := by
          rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by positivity) hbase_ge _
        have hrp := Real.rpow_le_rpow (by positivity) (le_trans (le_trans h1 h2) hX_ge)
          (show 0 ≤ δ / 2 by positivity)
        rw [← Real.rpow_mul (by positivity),
          show (2 / δ) * (δ / 2) = 1 by field_simp [ne_of_gt hδ_pos], Real.rpow_one] at hrp
        exact hrp
      have hsplit : (X : ℝ) ^ δ = (X : ℝ) ^ (δ / 2) * (X : ℝ) ^ (δ / 2) := by
        rw [← Real.rpow_add hX_pos]; ring_nf
      calc (2 : ℝ) ^ K ≤ 16 * (Real.log (X : ℝ) + 3) ^ 2 := h2K_le
        _ ≤ (X : ℝ) ^ (δ / 2) * ((X : ℝ) ^ (δ / 2) / 64) :=
            mul_le_mul (by linarith [h1024]) hbd (by positivity) (by positivity)
        _ = (X : ℝ) ^ δ / 64 := by rw [hsplit]; ring
        _ ≤ (X : ℝ) ^ δ / 2 := by linarith [Real.rpow_pos_of_pos hX_pos δ]
    intro v hv
    have h2v_le : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ K / 2 := by
      have h1 : (2 : ℝ) ^ (v + 1) ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [pow_succ] at h1; linarith
    have hfloor : (X : ℝ) / (2 : ℝ) ^ v - 1 ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
      have hnat : X < 2 ^ v * (X / 2 ^ v) + 2 ^ v := by
        have := Nat.div_add_mod X (2 ^ v); have := Nat.mod_lt X (Nat.two_pow_pos v); omega
      have hR : (X : ℝ) < (2 : ℝ) ^ v * ((X / 2 ^ v : ℕ) : ℝ) + (2 : ℝ) ^ v := by exact_mod_cast hnat
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith
    have hdiv_ge : (X : ℝ) ^ (c_lo / c_hi) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by
      have hquot : 4 * (X : ℝ) ^ (c_lo / c_hi) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (by positivity)]
        have hprod : (X : ℝ) ^ (c_lo / c_hi) * (X : ℝ) ^ δ = (X : ℝ) := by
          rw [← Real.rpow_add hX_pos]; dsimp only [δ]; ring_nf; exact Real.rpow_one _
        calc 4 * (X : ℝ) ^ (c_lo / c_hi) * (2 : ℝ) ^ v
            ≤ 4 * (X : ℝ) ^ (c_lo / c_hi) * ((X : ℝ) ^ δ / 4) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (X : ℝ) := by linarith
      have h1 : (1 : ℝ) ≤ (X : ℝ) ^ (c_lo / c_hi) :=
        Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
      linarith
    have hXv2 : 2 ≤ X / 2 ^ v := by
      have h16 : (16 : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX)
      have hXδ_le : (X : ℝ) ^ δ ≤ (X : ℝ) := by
        calc (X : ℝ) ^ δ ≤ (X : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (le_of_lt hδ_lt1)
          _ = (X : ℝ) := Real.rpow_one _
      have h4 : (4 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ v := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2R : (2 : ℝ) ≤ ((X / 2 ^ v : ℕ) : ℝ) := by linarith
      exact_mod_cast h2R
    have hlog_ge : (c_lo / c_hi) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hX_pos (c_lo / c_hi)) hdiv_ge
      rwa [Real.log_rpow hX_pos] at h1
    refine ⟨hXv2, hlog_ge, ?_⟩
    have hlogXv_pos : 0 < Real.log ((X / 2 ^ v : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < X / 2 ^ v by omega))
    rw [Real.rpow_neg (le_of_lt hlogXv_pos), Real.rpow_neg (le_of_lt hlogX_pos),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
      ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (pow_pos hlogXv_pos 2) (pow_pos hlogX_pos 2), one_mul]
    have hpow := pow_le_pow_left₀ (by positivity) hlog_ge 2
    rw [mul_pow] at hpow
    have hcancel : (c_hi / c_lo) ^ 2 * (c_lo / c_hi) ^ 2 = 1 := by
      rw [← mul_pow, show (c_hi / c_lo) * (c_lo / c_hi) = 1 by field_simp [ne_of_gt hc0, ne_of_gt hchi_pos],
        one_pow]
    calc (Real.log (X : ℝ)) ^ 2
        = ((c_hi / c_lo) ^ 2 * (c_lo / c_hi) ^ 2) * (Real.log (X : ℝ)) ^ 2 := by rw [hcancel, one_mul]
      _ = (c_hi / c_lo) ^ 2 * ((c_lo / c_hi) ^ 2 * (Real.log (X : ℝ)) ^ 2) := by ring
      _ ≤ (c_hi / c_lo) ^ 2 * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Helper for Case 2 (`1 ≤ m ≤ ⌊c' * log X⌋₊`) of `compressed_local_clt_Icc`. -/
private lemma compressed_local_clt_case_mid {c' c_mid K_odd : ℝ}
    (hc'_pos : 0 < c') (hcmid_pos : 0 < c_mid) (hKodd_pos : 0 < K_odd)
    (hodd_tv : ∀ {Y m : ℕ}, 2 ≤ Y → m ≤ ⌊c_mid * Real.log (Y : ℝ)⌋₊ →
      ∀ E : ℕ → Prop,
        |probOddIcc Y (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
          K_odd * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)))
    {X K k m : ℕ} (hX : 2 ≤ X) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m)
    (hm_le : m ≤ ⌊c' * Real.log (X : ℝ)⌋₊)
    (h2K_le : 1 / (2 : ℝ) ^ K ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
    (hKX_le : (K : ℝ) / (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
    (hsl_v : ∀ v < K, 2 ≤ X / 2 ^ v ∧
      (c' / c_mid) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) ∧
      (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ)) ≤
        (c_mid / c') ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) :
    |probIcc X (fun n => compOddCount k n = m) - ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k| ≤
      (2 * K_odd * (c_mid / c') ^ 2 + 3) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  let q : ℕ → ℝ := fun v =>
    if v < k then
      syrSumLaw (m - 1) (fun S => v + S < k) - syrSumLaw m (fun S => v + S < k)
    else 0
  have hq_nn : ∀ v, 0 ≤ q v := by
    intro v; dsimp only [q]
    split_ifs with hvk
    · have hp : (fun S : ℕ => v + S < k) = (fun S => S < k - v) := by ext S; omega
      rw [hp]
      have hdiff := syrSumLaw_lt_sub_succ (m - 1) (show 1 ≤ k - v by omega)
      rw [show m - 1 + 1 = m by omega] at hdiff
      rw [hdiff]; positivity
    · exact le_rfl
  have hq_le1 : ∀ v, q v ≤ 1 := by
    intro v; dsimp only [q]
    split_ifs with hvk
    · linarith [syrSumLaw_le_one (m - 1) (fun S => v + S < k), syrSumLaw_nonneg m (fun S => v + S < k)]
    · norm_num
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set ε : ℝ := 2 * K_odd * (c_mid / c') ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
  have hε_nn : 0 ≤ ε := by positivity
  have hslices : ∀ v < K,
      |probOddIcc (X / 2 ^ v) (fun N => compOddCount k (2 ^ v * N) = m) - q v| ≤ ε := by
    intro v hv
    obtain ⟨hXv2, hlog_ge, hrpow_le⟩ := hsl_v v hv
    by_cases hvk : v < k
    · have hq_eq : q v = syrSumLaw (m - 1) (fun S => v + S < k) - syrSumLaw m (fun S => v + S < k) := by
        dsimp only [q]; simp [hvk]
      rw [hq_eq]
      have hprob_eq : probOddIcc (X / 2 ^ v) (fun N => compOddCount k (2 ^ v * N) = m) =
          probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals (m - 1) N).sum < k) -
          probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals m N).sum < k) := by
        have hcon : probOddIcc (X / 2 ^ v) (fun N => compOddCount k (2 ^ v * N) = m) =
            probOddIcc (X / 2 ^ v)
              (fun N => (v + (syracuseVals (m - 1) N).sum < k) ∧ ¬ (v + (syracuseVals m N).sum < k)) := by
          refine probOddIcc_congr_lclt fun N hN => ?_
          have hNodd : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
          constructor
          · intro hEq
            have hge1 := (compOddCount_ge_iff hNodd v k (m - 1)).mp (by omega)
            have hnot2 : ¬ (v + (syracuseVals m N).sum < k) := fun h => by
              have := (compOddCount_ge_iff hNodd v k m).mpr h; omega
            exact ⟨hge1, hnot2⟩
          · rintro ⟨hge1, hnot2⟩
            have h1 := (compOddCount_ge_iff hNodd v k (m - 1)).mpr hge1
            have h2 : ¬ (m + 1 ≤ compOddCount k (2 ^ v * N)) := fun h =>
              hnot2 ((compOddCount_ge_iff hNodd v k m).mp h)
            omega
        rw [hcon]
        refine probOddIcc_sub_of_imp fun N hN hlt => ?_
        have hNodd : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
        have h1 := (compOddCount_ge_iff hNodd v k m).mpr hlt
        exact (compOddCount_ge_iff hNodd v k (m - 1)).mp (by omega)
      rw [hprob_eq]
      have hm_le_Xv : m ≤ ⌊c_mid * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
        refine le_trans hm_le (Nat.floor_mono ?_)
        have : c' * Real.log (X : ℝ) = c_mid * ((c' / c_mid) * Real.log (X : ℝ)) := by
          field_simp [ne_of_gt hcmid_pos]
        rw [this]; exact mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hcmid_pos)
      have htv1 := hodd_tv hXv2 (le_trans (Nat.sub_le m 1) hm_le_Xv) (fun S => v + S < k)
      have htv2 := hodd_tv hXv2 hm_le_Xv (fun S => v + S < k)
      have hsplit : (probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals (m - 1) N).sum < k) -
            probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals m N).sum < k)) -
          (syrSumLaw (m - 1) (fun S => v + S < k) - syrSumLaw m (fun S => v + S < k)) =
          (probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals (m - 1) N).sum < k) -
            syrSumLaw (m - 1) (fun S => v + S < k)) -
          (probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals m N).sum < k) -
            syrSumLaw m (fun S => v + S < k)) := by ring
      rw [hsplit]
      have htri := abs_sub
        (probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals (m - 1) N).sum < k) -
          syrSumLaw (m - 1) (fun S => v + S < k))
        (probOddIcc (X / 2 ^ v) (fun N => v + (syracuseVals m N).sum < k) -
          syrSumLaw m (fun S => v + S < k))
      have hbound : 2 * (K_odd * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) ≤ ε := by
        dsimp only [ε]
        have := mul_le_mul_of_nonneg_left hrpow_le (show 0 ≤ 2 * K_odd by positivity)
        linarith
      linarith
    · have hq0 : q v = 0 := by dsimp only [q]; simp [hvk]
      have hp0 : probOddIcc (X / 2 ^ v) (fun N => compOddCount k (2 ^ v * N) = m) = 0 := by
        refine probOddIcc_eq_zero_lclt fun N _ => ?_
        rw [compOddCount_two_pow_mul]
        simp only [show k ≤ v by omega, ↓reduceIte]
        omega
      rw [hq0, hp0, sub_self, abs_zero]; exact hε_nn
  have hlift := probIcc_approx_of_twoVal_slices (show 1 ≤ X by omega)
    (fun n => compOddCount k n = m) q hε_nn (fun v _ => hq_nn v) (fun v _ => hq_le1 v) hslices
  have htrunc := sum_slice_trunc_diff (k := k) (K := K) hq_nn hq_le1
    (fun v hkv => by dsimp only [q]; simp [show ¬ (v < k) by omega])
  have hsum_exact : ∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1) =
      ((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    have hcon : ∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1) =
        ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) *
          (syrSumLaw (m - 1) (fun S => v + S < k) - syrSumLaw m (fun S => v + S < k)) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      dsimp only [q]; simp only [Finset.mem_range.mp hv, ↓reduceIte]; ring
    rw [hcon, sum_comp_renewal_eq_binom hk1 hm1]
  have htri1 := abs_sub_le (probIcc X (fun n => compOddCount k n = m))
    (∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1))
    (∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1))
  rw [hsum_exact] at htri1 htrunc
  have hadd : ε + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
      (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
      (2 * K_odd * (c_mid / c') ^ 2 + 3) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    dsimp only [ε]; ring
  linarith only [htri1, hlift, htrunc, h2K_le, hKX_le, hadd]

/-- **Unconditional Pointwise Compressed `T^k` Local CLT on ALL `[1, X]` (`compressed_local_clt_Icc`)**:
for EVERY `0 < c < 2 / log(4/3)` (`4.82×` past Terras!), there exist `C_comp, K_tv > 0` such that
for ALL `X ≥ 2`, ALL `1 ≤ k ≤ ⌊c * log X⌋₊`, and ALL `m : ℕ`:
`|probIcc X (fun n => compOddCount k n = m) - (1 / √(π k / 2)) exp(-(2 m - k)^2 / (2 k))|
  ≤ C_comp / k + K_tv * (log X)^(-2)`! -/
theorem compressed_local_clt_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ C_comp K_tv : ℝ, 0 < C_comp ∧ 0 < K_tv ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ m : ℕ,
          |probIcc X (fun n => compOddCount k n = m) -
            (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
              Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))| ≤
            C_comp / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  obtain ⟨C_bin, hCbin_pos, hbin⟩ := binomial_local_clt
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  -- Choose `c / 2 < c' < c_mid < 1 / log(4/3)`
  set c' : ℝ := (c / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'_gt : c / 2 < c' := by
    dsimp only [c']; have : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43_pos] at *; nlinarith [div_mul_cancel₀ (2 : ℝ) (ne_of_gt hlog43_pos)]
    linarith
  have hc'_pos : 0 < c' := lt_trans (by positivity) hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c']; have : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [lt_div_iff₀ hlog43_pos] at hclt; rw [div_lt_div_iff₀ (by norm_num) hlog43_pos]; linarith
    linarith
  set c_mid : ℝ := (c' + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcmid_gt : c' < c_mid := by dsimp only [c_mid]; linarith
  have hcmid_pos : 0 < c_mid := lt_trans hc'_pos hcmid_gt
  have hcmid_lt : c_mid < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_mid]; linarith
  obtain ⟨K_odd, hKodd_pos, hodd_tv⟩ := tv_fixed_horizon_odd_Icc 2 (by norm_num) hcmid_pos hcmid_lt
  obtain ⟨K_all, hKall_pos, hall_tv⟩ := tv_fixed_horizon_Icc 2 (by norm_num) hc'_pos hc'_lt
  obtain ⟨X₀_sl, _, hsl⟩ := exists_twoVal_slice_params hc'_pos hcmid_gt
  -- Tail parameters for `m > m_max = ⌊c' * log X⌋₊`
  set α : ℝ := (c / c' + 2) / 2
  have hcc'_lt2 : c / c' < 2 := by rw [div_lt_iff₀ hc'_pos]; linarith
  have hα_gt : c / c' < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := lt_trans (div_pos hc0 hc'_pos) hα_gt
  have hα_lt2 : α < 2 := by dsimp only [α]; linarith
  set η_g : ℝ := (2 * c' / c - 1) / 2
  have hηg_pos : 0 < η_g := by
    dsimp only [η_g]; rw [div_pos_iff_of_pos_right (by norm_num), sub_pos, lt_div_iff₀ hc0]; linarith
  set γ_e : ℝ := ((2 - α) / 4) ^ 2 * (c' / 2)
  have hγe_pos : 0 < γ_e := by positivity
  -- Explicit threshold `X₁` so `m_max ≥ (c'/2) log X`, `c log X ≤ α * m_max`, `m_max ≥ (1/2 + η_g) c log X`, and `(log X)^2 ≤ X`
  obtain ⟨X₀_sq, _, hsq_bd⟩ := exists_log_pow_le_rpow (δ := 1) (by norm_num) 2 (by norm_num)
  have hX1_ex : ∃ X₁ : ℕ, max X₀_sl X₀_sq ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      1 ≤ ⌊c' * Real.log (X : ℝ)⌋₊ ∧
      (c' / 2) * Real.log (X : ℝ) ≤ (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) ∧
      c * Real.log (X : ℝ) ≤ α * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) ∧
      ((1 / 2 : ℝ) + η_g / 2) * (c * Real.log (X : ℝ)) ≤ (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) := by
    have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h1 : ∀ᶠ X : ℕ in Filter.atTop,
        max (2 / c') (max (α / (α * c' - c)) (2 / (η_g * c))) ≤ Real.log (X : ℝ) :=
      hlog_top.eventually_ge_atTop _
    have hgap1 : 0 < α * c' - c := by
      have := (div_lt_iff₀ hc'_pos).mp hα_gt; linarith
    have hgap2 : (1 / 2 + η_g) * c = c' := by dsimp only [η_g]; field_simp [ne_of_gt hc0]; ring
    rw [Filter.eventually_atTop] at h1
    obtain ⟨N, hN⟩ := h1
    refine ⟨max (max X₀_sl X₀_sq) (max N 2), le_max_left _ _, fun X hX => ?_⟩
    have hlog := hN X (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
    have hlog_c' : 2 / c' ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog
    have hlog_α : α / (α * c' - c) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog
    have hlog_η : 2 / (η_g * c) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog
    have hfl := Nat.lt_floor_add_one (c' * Real.log (X : ℝ))
    have hc'log_ge2 : 2 ≤ c' * Real.log (X : ℝ) := by
      rw [div_le_iff₀ hc'_pos] at hlog_c'; linarith
    refine ⟨by have : (1 : ℝ) ≤ (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) := by linarith
               exact_mod_cast this,
      by linarith,
      ?_, ?_⟩
    · have : α ≤ Real.log (X : ℝ) * (α * c' - c) := (div_le_iff₀ hgap1).mp hlog_α
      nlinarith
    · have hηc_pos : 0 < η_g * c := mul_pos hηg_pos hc0
      have : 2 ≤ Real.log (X : ℝ) * (η_g * c) := (div_le_iff₀ hηc_pos).mp hlog_η
      nlinarith
  obtain ⟨X₁, hX1_ge, hX1_prop⟩ := hX1_ex
  set C_comp : ℝ := max (C_bin + 1) (8 / η_g ^ 2)
  set K_big : ℝ := 2 * K_odd * (c_mid / c') ^ 2 + K_all + 2 / γ_e ^ 2 + 6
  set K_small : ℝ := 2 * (Real.log (X₁ : ℝ)) ^ 2
  refine ⟨C_comp, max K_big (max K_small 1),
    lt_of_lt_of_le (by linarith) (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun {X k} hX hk1 hkM m => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set G : ℝ := (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
      Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))
  have hG_nn : 0 ≤ G := by positivity
  have hG_le1 : G ≤ 1 := by
    have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hrt1 : 1 ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hexp1 : Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc G ≤ 1 * 1 := mul_le_mul (div_le_one_of_le₀ hrt1 (Real.sqrt_nonneg _)) hexp1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  -- Small `X < X₁`
  by_cases hX_sm : X < X₁
  · have hdiff2 : |probIcc X (fun n => compOddCount k n = m) - G| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [probIcc_nonneg X (fun n => compOddCount k n = m),
        probIcc_le_one X (fun n => compOddCount k n = m)]
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₁ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hX_sm)
    have hrpow : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (X : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    have h2_le : 2 ≤ K_small * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      rw [hrpow]; dsimp only [K_small]
      rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos 2)]
      nlinarith [pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2]
    have hK_ge : K_small ≤ max K_big (max K_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmon := mul_le_mul_of_nonneg_right hK_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    have hCpos : 0 ≤ C_comp / (k : ℝ) := by
      have : 0 < C_comp := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      exact div_nonneg (le_of_lt this) (le_of_lt hk_pos)
    linarith only [hdiff2, h2_le, hmon, hCpos]
  push Not at hX_sm
  obtain ⟨hmmax1, hmmax_ge, hclog_le_α, hclog_ge_η⟩ := hX1_prop X hX_sm
  set m_max : ℕ := ⌊c' * Real.log (X : ℝ)⌋₊
  have hinvX_le : 1 / (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    have hsq := hsq_bd X (le_trans (le_trans (le_max_right _ _) hX1_ge) hX_sm)
    rw [Real.rpow_one] at hsq
    have hlog2_le : (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) := by
      have h1 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ) + 3) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlogX_pos) (by linarith) 2
      linarith
    rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
    exact inv_anti₀ (pow_pos hlogX_pos 2) hlog2_le
  -- Case 1: `m = 0`
  by_cases hm0 : m = 0
  · subst hm0
    have hcongr : probIcc X (fun n => compOddCount k n = 0) = probIcc X (fun n => k ≤ twoVal n) := by
      refine probIcc_congr X fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      conv_lhs => rw [← twoVal_mul_stripTwos n]
      rw [compOddCount_two_pow_mul]
      by_cases hkv : k ≤ twoVal n
      · simp [hkv]
      · simp only [hkv, ↓reduceIte, iff_false]
        have h1 : 1 ≤ compOddCount (k - twoVal n) (stripTwos n) := by
          have := (compOddCount_ge_iff (stripTwos_mod_two hn1) 0 (k - twoVal n) 0).mpr
            (by simp [syracuseVals]; omega)
          simpa using this
        omega
    rw [hcongr]
    have h0 := probIcc_twoVal_ge_sub X k (by omega)
    have hb0 := hbin k 0 hk1
    simp only [Nat.choose_zero_right, Nat.cast_one] at hb0
    have htri := abs_sub_le (probIcc X (fun n => k ≤ twoVal n)) (1 / (2 : ℝ) ^ k) G
    have hC_ge : C_bin ≤ C_comp := le_trans (by linarith) (le_max_left _ _)
    have hK_ge : 1 ≤ max K_big (max K_small 1) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 := div_le_div_of_nonneg_right hC_ge (le_of_lt hk_pos)
    have h2 := mul_le_mul_of_nonneg_right hK_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    dsimp only [G] at htri ⊢
    linarith only [htri, h0, hb0, hinvX_le, h1, h2]
  -- Case 2: `1 ≤ m ≤ m_max` (renewal-binomial slice lift!)
  by_cases hm_le : m ≤ m_max
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨K, h2K_le, hKX_le, hsl_v⟩ := hsl X (le_trans (le_trans (le_max_left _ _) hX1_ge) hX_sm)
    have hmid := compressed_local_clt_case_mid hc'_pos hcmid_pos hKodd_pos
      (fun hY hmY E => by have h := hodd_tv hY hmY E; rwa [Nat.cast_ofNat] at h)
      hX hk1 hm1 hm_le h2K_le hKX_le hsl_v
    have hbin_err := hbin k m hk1
    have htri2 := abs_sub_le (probIcc X (fun n => compOddCount k n = m))
      (((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k) G
    have hC_ge : C_bin ≤ C_comp := le_trans (by linarith) (le_max_left _ _)
    have hK_ge : 2 * K_odd * (c_mid / c') ^ 2 + 3 ≤ max K_big (max K_small 1) := by
      refine le_trans ?_ (le_max_left _ _)
      dsimp only [K_big]
      have hnn : 0 ≤ K_all + 2 / γ_e ^ 2 := by positivity
      linarith
    have hC_div := div_le_div_of_nonneg_right hC_ge (le_of_lt hk_pos)
    have hK_mul := mul_le_mul_of_nonneg_right hK_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    linarith only [htri2, hmid, hbin_err, hC_div, hK_mul]
  -- Case 3: `m > m_max` (exponential Chernoff lower tail for `probIcc` + Gaussian upper tail for `G`!)
  push Not at hm_le
  have hprob_tail : probIcc X (fun n => compOddCount k n = m) ≤
      (K_all + 2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    have hmono : probIcc X (fun n => compOddCount k n = m) ≤
        probIcc X (fun n => (syracuseVals m_max (stripTwos n)).sum < k) := by
      refine probIcc_mono X fun n hn hEq => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hge : m_max + 1 ≤ compOddCount k (2 ^ twoVal n * stripTwos n) := by
        rw [twoVal_mul_stripTwos, hEq]; omega
      have hlt := (compOddCount_ge_iff (stripTwos_mod_two hn1) (twoVal n) k m_max).mp hge
      omega
    have htv := hall_tv hX (le_refl m_max) (fun S => S < k)
    rw [Nat.cast_ofNat] at htv
    have hk_le_α : (k : ℝ) ≤ α * (m_max : ℝ) :=
      le_trans (le_trans (by exact_mod_cast hkM) (Nat.floor_le (by positivity))) hclog_le_α
    have hexp := syrSumLaw_lower_tail_exp hα_pos hα_lt2 hmmax1 hk_le_α
    have hdecay : Real.exp (-(((2 - α) / 4) ^ 2 * (m_max : ℝ))) ≤
        (2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      have harg_ge : γ_e * Real.log (X : ℝ) ≤ ((2 - α) / 4) ^ 2 * (m_max : ℝ) := by
        dsimp only [γ_e]
        have := mul_le_mul_of_nonneg_left hmmax_ge (sq_nonneg ((2 - α) / 4))
        linarith only [this]
      exact le_trans (Real.exp_le_exp.mpr (neg_le_neg harg_ge))
        (exp_neg_mul_le_rpow_neg_two hγe_pos hlogX_pos)
    have hle := (abs_le.mp htv).2
    have hadd : K_all * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
        (2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
        (K_all + 2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
    linarith only [hmono, hle, hexp, hdecay, hadd]
  have hG_tail : G ≤ (8 / η_g ^ 2) / (k : ℝ) := by
    have hm_gt : ((1 / 2 : ℝ) + η_g / 2) * (k : ℝ) ≤ (m : ℝ) := by
      have hk_le_c : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (by exact_mod_cast hkM) (Nat.floor_le (mul_nonneg (le_of_lt hc0) (le_of_lt hlogX_pos)))
      have hm_ge : (m_max : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hm_le
      nlinarith only [hk_le_c, hm_ge, hclog_ge_η, hηg_pos]
    have hdiff : η_g * (k : ℝ) ≤ 2 * (m : ℝ) - (k : ℝ) := by linarith only [hm_gt]
    have hsq : (η_g ^ 2 / 2) * (k : ℝ) ≤ (2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)) := by
      have h1 : (η_g * (k : ℝ)) ^ 2 ≤ (2 * (m : ℝ) - (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt hηg_pos) (le_of_lt hk_pos)) hdiff 2
      rw [le_div_iff₀ (mul_pos (by norm_num) hk_pos)]
      nlinarith only [h1, hk_pos]
    have hexp : Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)))) ≤ (2 / η_g ^ 2) / (k : ℝ) := by
      have h1 := Real.exp_le_exp.mpr (neg_le_neg hsq)
      have h2 := (mul_exp_neg_le (mul_nonneg (div_nonneg (sq_nonneg η_g) (by norm_num : (0 : ℝ) ≤ 2)) (le_of_lt hk_pos))).1
      have h3 : Real.exp (-((η_g ^ 2 / 2) * (k : ℝ))) ≤ (2 / η_g ^ 2) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos, le_div_iff₀ (sq_pos_of_pos hηg_pos)]
        have : Real.exp (-((η_g ^ 2 / 2) * (k : ℝ))) * (k : ℝ) * η_g ^ 2 =
            2 * (((η_g ^ 2 / 2) * (k : ℝ)) * Real.exp (-((η_g ^ 2 / 2) * (k : ℝ)))) := by ring
        linarith only [h2, this]
      exact le_trans h1 h3
    have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hrt1 : 1 ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) := Real.sqrt_le_sqrt (by nlinarith only [hpi_gt2, hk1R])
    have h2_le8 : (2 / η_g ^ 2) / (k : ℝ) ≤ (8 / η_g ^ 2) / (k : ℝ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η_g)) (le_of_lt hk_pos)
    calc G ≤ 1 * ((2 / η_g ^ 2) / (k : ℝ)) :=
          mul_le_mul (div_le_one_of_le₀ hrt1 (Real.sqrt_nonneg _)) hexp (le_of_lt (Real.exp_pos _)) zero_le_one
      _ = (2 / η_g ^ 2) / (k : ℝ) := one_mul _
      _ ≤ (8 / η_g ^ 2) / (k : ℝ) := h2_le8
  have hC_ge : 8 / η_g ^ 2 ≤ C_comp := le_max_right _ _
  have hK_ge : K_all + 2 / γ_e ^ 2 ≤ max K_big (max K_small 1) := by
    refine le_trans ?_ (le_max_left _ _)
    dsimp only [K_big]
    have hnn : 0 ≤ 2 * K_odd * (c_mid / c') ^ 2 + 6 := by positivity
    linarith
  have h1 := div_le_div_of_nonneg_right hC_ge (le_of_lt hk_pos)
  have h2 := mul_le_mul_of_nonneg_right hK_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
  have hC_nn : 0 ≤ C_comp / (k : ℝ) :=
    div_nonneg (le_of_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))) (le_of_lt hk_pos)
  have hK_nn : 0 ≤ max K_big (max K_small 1) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
    mul_nonneg (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
  rw [abs_le]
  constructor <;> linarith only [hprob_tail, hG_tail, h1, h2, hC_nn, hK_nn, hG_nn,
    probIcc_nonneg X (fun n => compOddCount k n = m)]

/-- **Exact Compressed `T^k` Central Hit Limit on ALL `[1, X]` (`compressed_central_hit_Icc`)**:
for EVERY `0 < c < 2 / log(4/3)` with `k_X = ⌊c * log X⌋₊`,
`√(π k_X / 2) * probIcc X (fun n => compOddCount k_X n = k_X / 2) → 1`! -/
theorem compressed_central_hit_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 2) *
          probIcc X (fun n => compOddCount ⌊c * Real.log (X : ℝ)⌋₊ n =
            ⌊c * Real.log (X : ℝ)⌋₊ / 2))
      Filter.atTop (nhds 1) := by
  obtain ⟨C_comp, K_tv, hC_pos, hK_pos, hloc⟩ := compressed_local_clt_Icc hc0 hclt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend := tendsto_sqrt_horizon_err (c := c) (α := Real.pi / 2) (C := C_comp + 1) (K := K_tv)
    hc0 (by positivity)
  rw [Metric.tendsto_nhds] at htend
  filter_upwards [eventually_floor_c_log_ge hc0, htend ε hε] with X ⟨hX2, hk1, _⟩ herr
  set k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hrt_eq : Real.pi * (k : ℝ) / 2 = Real.pi / 2 * (k : ℝ) := by ring
  have hrt_pos : 0 < Real.sqrt (Real.pi * (k : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hpt := hloc hX2 hk1 le_rfl (k / 2)
  -- Since `|2 * (k / 2) - k| ≤ 1`, `|exp(-(2*(k/2)-k)^2/(2 k)) - 1| ≤ 1 / (2 k) ≤ 1 / k`!
  have hparity : (2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 ≤ 1 := by
    have hnat : 2 * (k / 2) = k ∨ 2 * (k / 2) + 1 = k := by omega
    rcases hnat with h | h
    · have hR : 2 * ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h
      rw [hR, sub_self]; norm_num
    · have hR : 2 * ((k / 2 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast h
      have : 2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ) = -1 := by linarith
      rw [this]; norm_num
  have hexp_diff : |Real.exp (-((2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)))) - 1| ≤
      1 / (k : ℝ) := by
    have hle1 : Real.exp (-((2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [abs_of_nonpos (by linarith)]
    have h1 := Real.add_one_le_exp (-((2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))
    have h2 : (2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)) ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith [hparity, hk_pos]
    linarith
  have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hrt1 : 1 ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Real.pi * (k : ℝ) / 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hdiff_center :
      |probIcc X (fun n => compOddCount k n = k / 2) - 1 / Real.sqrt (Real.pi * (k : ℝ) / 2)| ≤
        (C_comp + 1) / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    have htri := abs_sub_le
      (probIcc X (fun n => compOddCount k n = k / 2))
      ((1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
        Real.exp (-((2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)))))
      (1 / Real.sqrt (Real.pi * (k : ℝ) / 2))
    have hsecond : |(1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
          Real.exp (-((2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)))) -
        1 / Real.sqrt (Real.pi * (k : ℝ) / 2)| ≤ 1 / (k : ℝ) := by
      rw [show (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
            Real.exp (-((2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)))) -
          1 / Real.sqrt (Real.pi * (k : ℝ) / 2) =
          (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
            (Real.exp (-((2 * ((k / 2 : ℕ) : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ)))) - 1) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (Real.pi * (k : ℝ) / 2))]
      calc _ ≤ 1 * (1 / (k : ℝ)) :=
            mul_le_mul (div_le_one_of_le₀ hrt1 (Real.sqrt_nonneg _)) hexp_diff (abs_nonneg _) zero_le_one
        _ = 1 / (k : ℝ) := one_mul _
    have hadd : C_comp / (k : ℝ) + 1 / (k : ℝ) = (C_comp + 1) / (k : ℝ) := by ring
    linarith
  rw [Real.dist_eq] at herr ⊢
  rw [sub_zero, abs_of_nonneg (by
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    positivity), ← hrt_eq] at herr
  have hmul_eq : Real.sqrt (Real.pi * (k : ℝ) / 2) *
        probIcc X (fun n => compOddCount k n = k / 2) - 1 =
      Real.sqrt (Real.pi * (k : ℝ) / 2) *
        (probIcc X (fun n => compOddCount k n = k / 2) - 1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) := by
    rw [mul_sub, mul_one_div_cancel (ne_of_gt hrt_pos)]
  rw [hmul_eq, abs_mul, abs_of_pos hrt_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff_center (le_of_lt hrt_pos)) herr

/-- Helper for Case 2 (`1 ≤ m ≤ ⌊c' * log X⌋₊`) of `standard_local_clt_Icc`. -/
private lemma standard_local_clt_case_mid {c' c_mid K_odd : ℝ}
    (hc'_pos : 0 < c') (hcmid_pos : 0 < c_mid) (hKodd_pos : 0 < K_odd)
    (hodd_tv : ∀ {Y m : ℕ}, 2 ≤ Y → m ≤ ⌊c_mid * Real.log (Y : ℝ)⌋₊ →
      ∀ E : ℕ → Prop,
        |probOddIcc Y (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
          K_odd * (Real.log (Y : ℝ)) ^ (-(2 : ℝ)))
    {X K k m : ℕ} (hX : 2 ≤ X) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m)
    (hm_le : m ≤ ⌊c' * Real.log (X : ℝ)⌋₊)
    (h2K_le : 1 / (2 : ℝ) ^ K ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
    (hKX_le : (K : ℝ) / (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
    (hsl_v : ∀ v < K, 2 ≤ X / 2 ^ v ∧
      (c' / c_mid) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ v : ℕ) : ℝ) ∧
      (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ)) ≤
        (c_mid / c') ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) :
    |probIcc X (fun n => stdOddCount k n = m) - stdOddPMF k m| ≤
      (2 * K_odd * (c_mid / c') ^ 2 + 3) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  let q : ℕ → ℝ := fun v =>
    if v < k then
      syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k) - syrSumLaw m (fun S => v + m + S < k)
    else 0
  have hq_nn : ∀ v, 0 ≤ q v := by
    intro v; dsimp only [q]
    split_ifs with hvk
    · have hp1 : (fun S : ℕ => v + (m - 1) + S < k) = (fun S => S < k - (v + (m - 1))) := by ext S; omega
      have hp2 : (fun S : ℕ => v + m + S < k) = (fun S => S < k - (v + m)) := by ext S; omega
      rw [hp1, hp2]
      by_cases hvm : v + m < k
      · have hL1 : 1 ≤ k - (v + m) := by omega
        have h1 : syrSumLaw (m - 1) (fun S => S < k - (v + m)) ≤
            syrSumLaw (m - 1) (fun S => S < k - (v + (m - 1))) := by
          rw [syrSumLaw_lt_eq_sum, syrSumLaw_lt_eq_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun S _ _ => syrSumProb_nonneg _ _)
        have hdiff := syrSumLaw_lt_sub_succ (m - 1) hL1
        rw [show m - 1 + 1 = m by omega] at hdiff
        have : 0 ≤ syrSumLaw (m - 1) (fun S => S < k - (v + m)) -
            syrSumLaw m (fun S => S < k - (v + m)) := by rw [hdiff]; positivity
        linarith
      · have hz : syrSumLaw m (fun S => S < k - (v + m)) = 0 := by
          rw [show k - (v + m) = 0 by omega, syrSumLaw_lt_eq_sum, Finset.range_zero, Finset.sum_empty]
        rw [hz, sub_zero]; exact syrSumLaw_nonneg _ _
    · exact le_rfl
  have hq_le1 : ∀ v, q v ≤ 1 := by
    intro v; dsimp only [q]
    split_ifs with hvk
    · linarith [syrSumLaw_le_one (m - 1) (fun S => v + (m - 1) + S < k),
        syrSumLaw_nonneg m (fun S => v + m + S < k)]
    · norm_num
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set ε : ℝ := 2 * K_odd * (c_mid / c') ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
  have hε_nn : 0 ≤ ε := by positivity
  have hslices : ∀ v < K,
      |probOddIcc (X / 2 ^ v) (fun N => stdOddCount k (2 ^ v * N) = m) - q v| ≤ ε := by
    intro v hv
    obtain ⟨hXv2, hlog_ge, hrpow_le⟩ := hsl_v v hv
    by_cases hvk : v < k
    · have hq_eq : q v = syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k) -
          syrSumLaw m (fun S => v + m + S < k) := by dsimp only [q]; simp [hvk]
      rw [hq_eq]
      have hprob_eq : probOddIcc (X / 2 ^ v) (fun N => stdOddCount k (2 ^ v * N) = m) =
          probOddIcc (X / 2 ^ v) (fun N => v + (m - 1) + (syracuseVals (m - 1) N).sum < k) -
          probOddIcc (X / 2 ^ v) (fun N => v + m + (syracuseVals m N).sum < k) := by
        have hcon : probOddIcc (X / 2 ^ v) (fun N => stdOddCount k (2 ^ v * N) = m) =
            probOddIcc (X / 2 ^ v)
              (fun N => (v + (m - 1) + (syracuseVals (m - 1) N).sum < k) ∧
                ¬ (v + m + (syracuseVals m N).sum < k)) := by
          refine probOddIcc_congr_lclt fun N hN => ?_
          have hNodd : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
          constructor
          · intro hEq
            have hge1 := (stdOddCount_ge_iff hNodd v k (m - 1)).mp (by omega)
            have hnot2 : ¬ (v + m + (syracuseVals m N).sum < k) := fun h => by
              have := (stdOddCount_ge_iff hNodd v k m).mpr h; omega
            exact ⟨hge1, hnot2⟩
          · rintro ⟨hge1, hnot2⟩
            have h1 := (stdOddCount_ge_iff hNodd v k (m - 1)).mpr hge1
            have h2 : ¬ (m + 1 ≤ stdOddCount k (2 ^ v * N)) := fun h =>
              hnot2 ((stdOddCount_ge_iff hNodd v k m).mp h)
            omega
        rw [hcon]
        refine probOddIcc_sub_of_imp fun N hN hlt => ?_
        have hNodd : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
        have h1 := (stdOddCount_ge_iff hNodd v k m).mpr hlt
        exact (stdOddCount_ge_iff hNodd v k (m - 1)).mp (by omega)
      rw [hprob_eq]
      have hm_le_Xv : m ≤ ⌊c_mid * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
        refine le_trans hm_le (Nat.floor_mono ?_)
        have : c' * Real.log (X : ℝ) = c_mid * ((c' / c_mid) * Real.log (X : ℝ)) := by
          field_simp [ne_of_gt hcmid_pos]
        rw [this]; exact mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hcmid_pos)
      have htv1 := hodd_tv hXv2 (le_trans (Nat.sub_le m 1) hm_le_Xv) (fun S => v + (m - 1) + S < k)
      have htv2 := hodd_tv hXv2 hm_le_Xv (fun S => v + m + S < k)
      have hsplit : (probOddIcc (X / 2 ^ v) (fun N => v + (m - 1) + (syracuseVals (m - 1) N).sum < k) -
            probOddIcc (X / 2 ^ v) (fun N => v + m + (syracuseVals m N).sum < k)) -
          (syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k) - syrSumLaw m (fun S => v + m + S < k)) =
          (probOddIcc (X / 2 ^ v) (fun N => v + (m - 1) + (syracuseVals (m - 1) N).sum < k) -
            syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k)) -
          (probOddIcc (X / 2 ^ v) (fun N => v + m + (syracuseVals m N).sum < k) -
            syrSumLaw m (fun S => v + m + S < k)) := by ring
      rw [hsplit]
      have htri := abs_sub
        (probOddIcc (X / 2 ^ v) (fun N => v + (m - 1) + (syracuseVals (m - 1) N).sum < k) -
          syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k))
        (probOddIcc (X / 2 ^ v) (fun N => v + m + (syracuseVals m N).sum < k) -
          syrSumLaw m (fun S => v + m + S < k))
      have hbound : 2 * (K_odd * (Real.log ((X / 2 ^ v : ℕ) : ℝ)) ^ (-(2 : ℝ))) ≤ ε := by
        dsimp only [ε]
        have := mul_le_mul_of_nonneg_left hrpow_le (show 0 ≤ 2 * K_odd by positivity)
        linarith
      linarith
    · have hq0 : q v = 0 := by dsimp only [q]; simp [hvk]
      have hp0 : probOddIcc (X / 2 ^ v) (fun N => stdOddCount k (2 ^ v * N) = m) = 0 := by
        refine probOddIcc_eq_zero_lclt fun N _ => ?_
        rw [stdOddCount_two_pow_mul]
        simp only [show k ≤ v by omega, ↓reduceIte]
        omega
      rw [hq0, hp0, sub_self, abs_zero]; exact hε_nn
  have hlift := probIcc_approx_of_twoVal_slices (show 1 ≤ X by omega)
    (fun n => stdOddCount k n = m) q hε_nn (fun v _ => hq_nn v) (fun v _ => hq_le1 v) hslices
  have htrunc := sum_slice_trunc_diff (k := k) (K := K) hq_nn hq_le1
    (fun v hkv => by dsimp only [q]; simp [show ¬ (v < k) by omega])
  have hsum_exact : ∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1) = stdOddPMF k m := by
    have hcon : ∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1) =
        ∑ v ∈ Finset.range k, (1 / (2 : ℝ) ^ (v + 1)) *
          (syrSumLaw (m - 1) (fun S => v + (m - 1) + S < k) -
           syrSumLaw m (fun S => v + m + S < k)) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      dsimp only [q]; simp only [Finset.mem_range.mp hv, ↓reduceIte]; ring
    rw [hcon, sum_std_renewal_eq_stdOddPMF hk1 hm1]
  have htri1 := abs_sub_le (probIcc X (fun n => stdOddCount k n = m))
    (∑ v ∈ Finset.range K, q v / (2 : ℝ) ^ (v + 1))
    (∑ v ∈ Finset.range k, q v / (2 : ℝ) ^ (v + 1))
  rw [hsum_exact] at htri1 htrunc
  have hadd : ε + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) + (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
      (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
      (2 * K_odd * (c_mid / c') ^ 2 + 3) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    dsimp only [ε]; ring
  linarith only [htri1, hlift, htrunc, h2K_le, hKX_le, hadd]

/-- **Unconditional Pointwise Standard `C^k` Local CLT on ALL `[1, X]` (`standard_local_clt_Icc`)**:
for EVERY `0 < c < 3 / log(4/3)` (`4.82×` past Terras!), there exist `C_std, K_tv > 0` such that
for ALL `X ≥ 2`, ALL `1 ≤ k ≤ ⌊c * log X⌋₊`, and ALL `m : ℕ`:
`|probIcc X (fun n => stdOddCount k n = m) - (1 / √(4 π k / 27)) exp(-(m - k / 3)^2 / (4 k / 27))|
  ≤ C_std / k + K_tv * (log X)^(-2)`! -/
theorem standard_local_clt_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ)) :
    ∃ C_std K_tv : ℝ, 0 < C_std ∧ 0 < K_tv ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        ∀ m : ℕ,
          |probIcc X (fun n => stdOddCount k n = m) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
              Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27)))| ≤
            C_std / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  obtain ⟨C_std0, hCstd0_pos, hstd⟩ := std_local_clt
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  -- Choose `c / 3 < c' < c_mid < 1 / log(4/3)`
  set c' : ℝ := (c / 3 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc3_lt : c / 3 < 1 / Real.log (4 / 3 : ℝ) := by
    rw [lt_div_iff₀ hlog43_pos] at hclt; rw [div_lt_div_iff₀ (by norm_num) hlog43_pos]; linarith
  have hc'_gt : c / 3 < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := lt_trans (by positivity) hc'_gt
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  set c_mid : ℝ := (c' + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcmid_gt : c' < c_mid := by dsimp only [c_mid]; linarith
  have hcmid_pos : 0 < c_mid := lt_trans hc'_pos hcmid_gt
  have hcmid_lt : c_mid < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_mid]; linarith
  obtain ⟨K_odd, hKodd_pos, hodd_tv⟩ := tv_fixed_horizon_odd_Icc 2 (by norm_num) hcmid_pos hcmid_lt
  obtain ⟨K_all, hKall_pos, hall_tv⟩ := tv_fixed_horizon_Icc 2 (by norm_num) hc'_pos hc'_lt
  obtain ⟨X₀_sl, _, hsl⟩ := exists_twoVal_slice_params hc'_pos hcmid_gt
  -- Tail parameters for `m > m_max = ⌊c' * log X⌋₊`: `k - m_max ≤ (c - c') log X + 1 ≤ α * m_max` with `α < 2`!
  set α : ℝ := ((c / c' - 1) + 2) / 2
  have hcc'_lt3 : c / c' < 3 := by rw [div_lt_iff₀ hc'_pos]; linarith
  have hα_gt : c / c' - 1 < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by
    dsimp only [α]; have : 0 < c / c' := div_pos hc0 hc'_pos; linarith
  have hα_lt2 : α < 2 := by dsimp only [α]; linarith
  set η_g : ℝ := (c' / c - 1 / 3) / 2
  have hηg_pos : 0 < η_g := by
    dsimp only [η_g]; rw [div_pos_iff_of_pos_right (by norm_num), sub_pos, div_lt_div_iff₀ (by norm_num) hc0]; linarith
  set γ_e : ℝ := ((2 - α) / 4) ^ 2 * (c' / 2)
  have hγe_pos : 0 < γ_e := by positivity
  obtain ⟨X₀_sq, _, hsq_bd⟩ := exists_log_pow_le_rpow (δ := 1) (by norm_num) 2 (by norm_num)
  have hX1_ex : ∃ X₁ : ℕ, max X₀_sl X₀_sq ≤ X₁ ∧ ∀ X : ℕ, X₁ ≤ X →
      1 ≤ ⌊c' * Real.log (X : ℝ)⌋₊ ∧
      (c' / 2) * Real.log (X : ℝ) ≤ (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) ∧
      c * Real.log (X : ℝ) - (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) ≤ α * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) ∧
      ((1 / 3 : ℝ) + η_g) * (c * Real.log (X : ℝ)) ≤ (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) := by
    have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hgap1 : 0 < (α + 1) * c' - c := by
      have h1 : c / c' < α + 1 := by linarith
      have h2 := (div_lt_iff₀ hc'_pos).mp h1
      linarith
    have hgap2 : (1 / 3 + 2 * η_g) * c = c' := by dsimp only [η_g]; field_simp [ne_of_gt hc0]; ring
    have h1 : ∀ᶠ X : ℕ in Filter.atTop,
        max (2 / c') (max ((α + 1) / ((α + 1) * c' - c)) (1 / (η_g * c))) ≤ Real.log (X : ℝ) :=
      hlog_top.eventually_ge_atTop _
    rw [Filter.eventually_atTop] at h1
    obtain ⟨N, hN⟩ := h1
    refine ⟨max (max X₀_sl X₀_sq) (max N 2), le_max_left _ _, fun X hX => ?_⟩
    have hlog := hN X (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hX))
    have hlog_c' : 2 / c' ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlog
    have hlog_α : (α + 1) / ((α + 1) * c' - c) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlog
    have hlog_η : 1 / (η_g * c) ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlog
    have hfl := Nat.lt_floor_add_one (c' * Real.log (X : ℝ))
    have hc'log_ge2 : 2 ≤ c' * Real.log (X : ℝ) := by
      rw [div_le_iff₀ hc'_pos] at hlog_c'; linarith
    refine ⟨by have : (1 : ℝ) ≤ (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) := by linarith
               exact_mod_cast this,
      by linarith,
      ?_, ?_⟩
    · have : α + 1 ≤ Real.log (X : ℝ) * ((α + 1) * c' - c) := (div_le_iff₀ hgap1).mp hlog_α
      nlinarith
    · have hηc_pos : 0 < η_g * c := mul_pos hηg_pos hc0
      have : 1 ≤ Real.log (X : ℝ) * (η_g * c) := (div_le_iff₀ hηc_pos).mp hlog_η
      nlinarith
  obtain ⟨X₁, hX1_ge, hX1_prop⟩ := hX1_ex
  set C_std : ℝ := max (C_std0 + 1) (2 / η_g ^ 2)
  set K_big : ℝ := 2 * K_odd * (c_mid / c') ^ 2 + K_all + 2 / γ_e ^ 2 + 6
  set K_small : ℝ := 4 * (Real.log (X₁ : ℝ)) ^ 2
  refine ⟨C_std, max K_big (max K_small 1),
    lt_of_lt_of_le (by linarith) (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun {X k} hX hk1 hkM m => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  set G : ℝ := (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
      Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27)))
  have hG_nn : 0 ≤ G := by positivity
  have hinv_rt_le3 : 1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27) ≤ 3 := by
    have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h1 : (1 / 3 : ℝ) ≤ Real.sqrt (4 * Real.pi * (k : ℝ) / 27) := by
      have hsq : (1 / 3 : ℝ) ^ 2 ≤ 4 * Real.pi * (k : ℝ) / 27 := by nlinarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num)] at hrt
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
  have hG_le3 : G ≤ 3 := by
    have hexp1 : Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    calc G ≤ 3 * 1 := mul_le_mul hinv_rt_le3 hexp1 (by positivity) (by norm_num)
      _ = 3 := mul_one 3
  -- Small `X < X₁`
  by_cases hX_sm : X < X₁
  · have hdiff4 : |probIcc X (fun n => stdOddCount k n = m) - G| ≤ 4 := by
      rw [abs_le]
      constructor <;> linarith [probIcc_nonneg X (fun n => stdOddCount k n = m),
        probIcc_le_one X (fun n => stdOddCount k n = m)]
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₁ : ℝ) :=
      Real.log_le_log hX_pos (by exact_mod_cast le_of_lt hX_sm)
    have hrpow : (Real.log (X : ℝ)) ^ (-(2 : ℝ)) = 1 / (Real.log (X : ℝ)) ^ 2 := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    have h4_le : 4 ≤ K_small * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      rw [hrpow]; dsimp only [K_small]
      rw [mul_one_div, le_div_iff₀ (pow_pos hlogX_pos 2)]
      nlinarith [pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2]
    have hK_ge : K_small ≤ max K_big (max K_small 1) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmon := mul_le_mul_of_nonneg_right hK_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    have hCpos : 0 ≤ C_std / (k : ℝ) := by
      have : 0 < C_std := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      exact div_nonneg (le_of_lt this) (le_of_lt hk_pos)
    linarith only [hdiff4, h4_le, hmon, hCpos]
  push Not at hX_sm
  obtain ⟨hmmax1, hmmax_ge, hclog_le_α, hclog_ge_η⟩ := hX1_prop X hX_sm
  set m_max : ℕ := ⌊c' * Real.log (X : ℝ)⌋₊
  have hinvX_le : 1 / (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    have hsq := hsq_bd X (le_trans (le_trans (le_max_right _ _) hX1_ge) hX_sm)
    rw [Real.rpow_one] at hsq
    have hlog2_le : (Real.log (X : ℝ)) ^ 2 ≤ (X : ℝ) := by
      have h1 : (Real.log (X : ℝ)) ^ 2 ≤ (Real.log (X : ℝ) + 3) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlogX_pos) (by linarith) 2
      linarith
    rw [Real.rpow_neg (le_of_lt hlogX_pos), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, one_div]
    exact inv_anti₀ (pow_pos hlogX_pos 2) hlog2_le
  -- Case 1: `m = 0`
  by_cases hm0 : m = 0
  · subst hm0
    have hcongr : probIcc X (fun n => stdOddCount k n = 0) = probIcc X (fun n => k ≤ twoVal n) := by
      refine probIcc_congr X fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      conv_lhs => rw [← twoVal_mul_stripTwos n]
      rw [stdOddCount_two_pow_mul]
      by_cases hkv : k ≤ twoVal n
      · simp [hkv]
      · simp only [hkv, ↓reduceIte, iff_false]
        have h1 : 1 ≤ stdOddCount (k - twoVal n) (stripTwos n) := by
          have := (stdOddCount_ge_iff (stripTwos_mod_two hn1) 0 (k - twoVal n) 0).mpr
            (by simp [syracuseVals]; omega)
          simpa using this
        omega
    rw [hcongr]
    have h0 := probIcc_twoVal_ge_sub X k (by omega)
    have hs0 := hstd k 0 hk1
    have hpmf0 : stdOddPMF k 0 = 1 / (2 : ℝ) ^ k := by
      unfold stdOddPMF
      simp only [Nat.zero_le, show ¬ (1 ≤ 0) by decide, ↓reduceIte, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, add_zero]
    rw [hpmf0] at hs0
    have htri := abs_sub_le (probIcc X (fun n => k ≤ twoVal n)) (1 / (2 : ℝ) ^ k) G
    have hC_ge : C_std0 ≤ C_std := le_trans (by linarith) (le_max_left _ _)
    have hK_ge : 1 ≤ max K_big (max K_small 1) := le_trans (le_max_right _ _) (le_max_right _ _)
    have h1 := div_le_div_of_nonneg_right hC_ge (le_of_lt hk_pos)
    have h2 := mul_le_mul_of_nonneg_right hK_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    dsimp only [G] at htri ⊢
    linarith only [htri, h0, hs0, hinvX_le, h1, h2]
  -- Case 2: `1 ≤ m ≤ m_max` (renewal-binomial slice lift to `stdOddPMF k m`!)
  by_cases hm_le : m ≤ m_max
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨K, h2K_le, hKX_le, hsl_v⟩ := hsl X (le_trans (le_trans (le_max_left _ _) hX1_ge) hX_sm)
    have hmid := standard_local_clt_case_mid hc'_pos hcmid_pos hKodd_pos
      (fun hY hmY E => by have h := hodd_tv hY hmY E; rwa [Nat.cast_ofNat] at h)
      hX hk1 hm1 hm_le h2K_le hKX_le hsl_v
    have hstd_err : |stdOddPMF k m - G| ≤ C_std0 / (k : ℝ) := hstd k m hk1
    have htri2 := abs_sub_le (probIcc X (fun n => stdOddCount k n = m)) (stdOddPMF k m) G
    have hC_ge : C_std0 ≤ C_std := le_trans (by linarith) (le_max_left _ _)
    have hK_ge : 2 * K_odd * (c_mid / c') ^ 2 + 3 ≤ max K_big (max K_small 1) := by
      refine le_trans ?_ (le_max_left _ _)
      dsimp only [K_big]
      have hnn : 0 ≤ K_all + 2 / γ_e ^ 2 := by positivity
      linarith
    have hC_div := div_le_div_of_nonneg_right hC_ge (le_of_lt hk_pos)
    have hK_mul := mul_le_mul_of_nonneg_right hK_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    linarith only [htri2, hmid, hstd_err, hC_div, hK_mul]
  -- Case 3: `m > m_max` (exponential Chernoff lower tail + Gaussian upper tail!)
  push Not at hm_le
  have hprob_tail : probIcc X (fun n => stdOddCount k n = m) ≤
      (K_all + 2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    by_cases hkm : k ≤ m_max
    · have hz : probIcc X (fun n => stdOddCount k n = m) = 0 := by
        refine probIcc_eq_zero_lclt fun n _ => ?_
        have hle := stdOddCount_add_stdEvenCount k n
        omega
      rw [hz]
      exact mul_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    · have hmono : probIcc X (fun n => stdOddCount k n = m) ≤
          probIcc X (fun n => (syracuseVals m_max (stripTwos n)).sum < k - m_max) := by
        refine probIcc_mono X fun n hn hEq => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hge : m_max + 1 ≤ stdOddCount k (2 ^ twoVal n * stripTwos n) := by
          rw [twoVal_mul_stripTwos, hEq]; omega
        have hlt := (stdOddCount_ge_iff (stripTwos_mod_two hn1) (twoVal n) k m_max).mp hge
        omega
      have htv := hall_tv hX (le_refl m_max) (fun S => S < k - m_max)
      rw [Nat.cast_ofNat] at htv
      have hk_le_α : ((k - m_max : ℕ) : ℝ) ≤ α * (m_max : ℝ) := by
        rw [Nat.cast_sub (by omega : m_max ≤ k)]
        have hk_le_c : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
          le_trans (by exact_mod_cast hkM) (Nat.floor_le (mul_nonneg (le_of_lt hc0) (le_of_lt hlogX_pos)))
        linarith only [hk_le_c, hclog_le_α]
      have hexp := syrSumLaw_lower_tail_exp hα_pos hα_lt2 hmmax1 hk_le_α
      have hdecay : Real.exp (-(((2 - α) / 4) ^ 2 * (m_max : ℝ))) ≤
          (2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        have harg_ge : γ_e * Real.log (X : ℝ) ≤ ((2 - α) / 4) ^ 2 * (m_max : ℝ) := by
          dsimp only [γ_e]
          have := mul_le_mul_of_nonneg_left hmmax_ge (sq_nonneg ((2 - α) / 4))
          linarith only [this]
        exact le_trans (Real.exp_le_exp.mpr (neg_le_neg harg_ge))
          (exp_neg_mul_le_rpow_neg_two hγe_pos hlogX_pos)
      have hle := (abs_le.mp htv).2
      have hadd : K_all * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
          (2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
          (K_all + 2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
      linarith only [hmono, hle, hexp, hdecay, hadd]
  have hG_tail : G ≤ (2 / η_g ^ 2) / (k : ℝ) := by
    have hm_gt : ((1 / 3 : ℝ) + η_g) * (k : ℝ) ≤ (m : ℝ) := by
      have hk_le_c : (k : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (by exact_mod_cast hkM) (Nat.floor_le (mul_nonneg (le_of_lt hc0) (le_of_lt hlogX_pos)))
      have hm_ge : (m_max : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hm_le
      nlinarith only [hk_le_c, hm_ge, hclog_ge_η, hηg_pos]
    have hdiff : η_g * (k : ℝ) ≤ (m : ℝ) - (k : ℝ) / 3 := by linarith only [hm_gt]
    have hsq : 6 * η_g ^ 2 * (k : ℝ) ≤ ((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27) := by
      have h1 : (η_g * (k : ℝ)) ^ 2 ≤ ((m : ℝ) - (k : ℝ) / 3) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt hηg_pos) (le_of_lt hk_pos)) hdiff 2
      rw [le_div_iff₀ (div_pos (mul_pos (by norm_num) hk_pos) (by norm_num))]
      nlinarith only [h1, hk_pos, sq_nonneg η_g]
    have hexp : Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27))) ≤
        (1 / (6 * η_g ^ 2)) / (k : ℝ) := by
      have h1 := Real.exp_le_exp.mpr (neg_le_neg hsq)
      have h2 := (mul_exp_neg_le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) (sq_nonneg η_g)) (le_of_lt hk_pos))).1
      have h3 : Real.exp (-(6 * η_g ^ 2 * (k : ℝ))) ≤ (1 / (6 * η_g ^ 2)) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos, le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hηg_pos))]
        have : Real.exp (-(6 * η_g ^ 2 * (k : ℝ))) * (k : ℝ) * (6 * η_g ^ 2) =
            (6 * η_g ^ 2 * (k : ℝ)) * Real.exp (-(6 * η_g ^ 2 * (k : ℝ))) := by ring
        linarith only [h2, this]
      exact le_trans h1 h3
    calc G ≤ 3 * ((1 / (6 * η_g ^ 2)) / (k : ℝ)) :=
          mul_le_mul hinv_rt_le3 hexp (le_of_lt (Real.exp_pos _)) (by norm_num)
      _ = (1 / (2 * η_g ^ 2)) / (k : ℝ) := by field_simp [ne_of_gt hηg_pos, ne_of_gt hk_pos]; ring
      _ ≤ (2 / η_g ^ 2) / (k : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hk_pos)
          rw [div_le_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hηg_pos)) (sq_pos_of_pos hηg_pos)]
          nlinarith only [sq_pos_of_pos hηg_pos]
  have hC_ge : 2 / η_g ^ 2 ≤ C_std := le_max_right _ _
  have hK_ge : K_all + 2 / γ_e ^ 2 ≤ max K_big (max K_small 1) := by
    refine le_trans ?_ (le_max_left _ _)
    dsimp only [K_big]
    have hnn : 0 ≤ 2 * K_odd * (c_mid / c') ^ 2 + 6 := by positivity
    linarith
  have h1 := div_le_div_of_nonneg_right hC_ge (le_of_lt hk_pos)
  have h2 := mul_le_mul_of_nonneg_right hK_ge (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
  have hC_nn : 0 ≤ C_std / (k : ℝ) :=
    div_nonneg (le_of_lt (lt_of_lt_of_le (by linarith) (le_max_left _ _))) (le_of_lt hk_pos)
  have hK_nn : 0 ≤ max K_big (max K_small 1) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
    mul_nonneg (le_trans zero_le_one (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
  rw [abs_le]
  constructor <;> linarith only [hprob_tail, hG_tail, h1, h2, hC_nn, hK_nn, hG_nn,
    probIcc_nonneg X (fun n => stdOddCount k n = m)]

/-- **Exact Standard `C^k` Central Hit Limit on ALL `[1, X]` (`standard_central_hit_Icc`)**:
for EVERY `0 < c < 3 / log(4/3)` with `k_X = ⌊c * log X⌋₊`,
`√(4 π k_X / 27) * probIcc X (fun n => stdOddCount k_X n = k_X / 3) → 1`! -/
theorem standard_central_hit_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 27) *
          probIcc X (fun n => stdOddCount ⌊c * Real.log (X : ℝ)⌋₊ n =
            ⌊c * Real.log (X : ℝ)⌋₊ / 3))
      Filter.atTop (nhds 1) := by
  obtain ⟨C_std, K_tv, hC_pos, hK_pos, hloc⟩ := standard_local_clt_Icc hc0 hclt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htend := tendsto_sqrt_horizon_err (c := c) (α := 4 * Real.pi / 27) (C := C_std + 21) (K := K_tv)
    hc0 (by positivity)
  rw [Metric.tendsto_nhds] at htend
  filter_upwards [eventually_floor_c_log_ge hc0, htend ε hε] with X ⟨hX2, hk1, _⟩ herr
  set k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hrt_eq : 4 * Real.pi * (k : ℝ) / 27 = (4 * Real.pi / 27) * (k : ℝ) := by ring
  have hrt_pos : 0 < Real.sqrt (4 * Real.pi * (k : ℝ) / 27) := Real.sqrt_pos.mpr (by positivity)
  have hpt := hloc hX2 hk1 le_rfl (k / 3)
  -- `|(k / 3 : ℕ) - k / 3| ≤ 1`, so `|exp(-((k/3 : ℕ) - k/3)^2 / (4 k / 27)) - 1| ≤ 7 / k`!
  have hmod3 : (((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 ≤ 1 := by
    have hlo : (k : ℝ) - 3 ≤ 3 * ((k / 3 : ℕ) : ℝ) := by
      have : k < 3 * (k / 3) + 3 := by omega
      have hR : (k : ℝ) < 3 * ((k / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast this
      linarith
    have hhi : 3 * ((k / 3 : ℕ) : ℝ) ≤ (k : ℝ) := by
      have : 3 * (k / 3) ≤ k := by omega
      exact_mod_cast this
    have habs : |((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rwa [sq_abs, one_pow] at this
  have hexp_diff :
      |Real.exp (-((((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27))) - 1| ≤
        7 / (k : ℝ) := by
    have hle1 : Real.exp (-((((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [abs_of_nonpos (by linarith)]
    have h1 := Real.add_one_le_exp (-((((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27)))
    have h2 : (((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27) ≤ 7 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith [hmod3, hk_pos]
    linarith
  have hinv_rt_le3 : 1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27) ≤ 3 := by
    have hpi_gt2 : 2 < Real.pi := by linarith [Real.pi_gt_three]
    have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h1 : (1 / 3 : ℝ) ≤ Real.sqrt (4 * Real.pi * (k : ℝ) / 27) := by
      have hsq : (1 / 3 : ℝ) ^ 2 ≤ 4 * Real.pi * (k : ℝ) / 27 := by nlinarith
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by norm_num)] at hrt
    rw [div_le_iff₀ hrt_pos]; linarith
  have hdiff_center :
      |probIcc X (fun n => stdOddCount k n = k / 3) - 1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)| ≤
        (C_std + 21) / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    have htri := abs_sub_le
      (probIcc X (fun n => stdOddCount k n = k / 3))
      ((1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
        Real.exp (-((((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27))))
      (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27))
    have hsecond : |(1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
          Real.exp (-((((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27))) -
        1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)| ≤ 21 / (k : ℝ) := by
      rw [show (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
            Real.exp (-((((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27))) -
          1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27) =
          (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
            (Real.exp (-((((k / 3 : ℕ) : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27))) - 1) by ring,
        abs_mul, abs_of_pos (by positivity : 0 < 1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27))]
      calc _ ≤ 3 * (7 / (k : ℝ)) :=
            mul_le_mul hinv_rt_le3 hexp_diff (abs_nonneg _) (by norm_num)
        _ = 21 / (k : ℝ) := by ring
    have hadd : C_std / (k : ℝ) + 21 / (k : ℝ) = (C_std + 21) / (k : ℝ) := by ring
    linarith
  rw [Real.dist_eq] at herr ⊢
  rw [sub_zero, abs_of_nonneg (by
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    positivity), ← hrt_eq] at herr
  have hmul_eq : Real.sqrt (4 * Real.pi * (k : ℝ) / 27) *
        probIcc X (fun n => stdOddCount k n = k / 3) - 1 =
      Real.sqrt (4 * Real.pi * (k : ℝ) / 27) *
        (probIcc X (fun n => stdOddCount k n = k / 3) - 1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) := by
    rw [mul_sub, mul_one_div_cancel (ne_of_gt hrt_pos)]
  rw [hmul_eq, abs_mul, abs_of_pos hrt_pos]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdiff_center (le_of_lt hrt_pos)) herr

end CompressedAndStandardLocalCLT


/-!
## Section 4: Lattice-Aware Stone `O(1)`-Window Local Limit Laws & Master Theorem

In this final section we upgrade the macroscopic `Θ(√(log X))`-width Gaussian CLT of
`Collatz.CollatzCLT` all the way down to **microscopic `O(1)`-width lattice-aligned windows**
for ALL THREE Collatz log-orbits (`log(S^k n / n)` with spacing `log 2`, `log(T^k n / n)` with
spacing `log 3`, and `log(C^k n / n)` with spacing `log 6`), unconditionally across the entire
`4.82×`-past-Terras horizon (`0 < c < 1/log(4/3)`, `2/log(4/3)`, `3/log(4/3)`).

Key ingredients:
1. **Exact Log-Orbit Identities** (`log_compIter_eq`, `log_collatzIter_eq`) matching
   `log_syracuseIter_eq`, isolating the strictly positive linearization remainder
   `η = ∑ j < m, log(1 + 1 / (3 * S^j (stripTwos n)))`.
2. **Unconditional `O((log X)^(-2))` Linearization Tail Bounds** across `[1, X]` via dyadic
   `2`-adic slice lifting (`probOddIcc_log_orbit_approx`, `probOddIcc_min_orbit_ge`) and the
   elementary Chernoff lower-tail bound (`syrSumLaw_lower_tail_exp`).
3. **Exact Lattice-Aligned Window Equivalences**: for EVERY width `h ≥ 1` and EVERY fixed lattice
   phase `θ ∈ [0, 1)`, once `0 < η < δ_θ`, the half-open `O(1)`-width interval `(u_X, u_X + h L]`
   captures **EXACTLY `h` consecutive integer lattice points**, yielding the Stone limit
   `h * exp(-z^2 / 2)`!
-/

section StoneLocalLimitLaws

/-- Exact `2^v` shift for `compIter`: `compIter k (2^v * N) = if k ≤ v then 2^(v - k) * N else compIter (k - v) N`. -/
private lemma compIter_two_pow_mul (v k N : ℕ) :
    compIter k (2 ^ v * N) = if k ≤ v then 2 ^ (v - k) * N else compIter (k - v) N := by
  induction v generalizing k with
  | zero =>
    rw [pow_zero, one_mul]
    cases k with
    | zero => simp [compIter_zero]
    | succ k => simp
  | succ v ih =>
    cases k with
    | zero => simp [compIter_zero]
    | succ k =>
      have hev : (2 ^ (v + 1) * N) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      have hstep : compStep (2 ^ (v + 1) * N) = 2 ^ v * N := by
        rw [compStep_even hev, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [compIter_succ, hstep, ih k]
      by_cases hk : k ≤ v
      · have hk1 : k + 1 ≤ v + 1 := by omega
        have hsub : v + 1 - (k + 1) = v - k := by omega
        simp [hk, hk1, hsub]
      · have hk1 : ¬ (k + 1 ≤ v + 1) := by omega
        have hsub : k + 1 - (v + 1) = k - v := by omega
        simp [hk, hk1, hsub]

/-- Exact `2^v` shift for `collatzIter`:
`collatzIter k (2^v * N) = if k ≤ v then 2^(v - k) * N else collatzIter (k - v) N`. -/
private lemma collatzIter_two_pow_mul (v k N : ℕ) :
    collatzIter k (2 ^ v * N) = if k ≤ v then 2 ^ (v - k) * N else collatzIter (k - v) N := by
  induction v generalizing k with
  | zero =>
    rw [pow_zero, one_mul]
    cases k with
    | zero => simp [collatzIter_zero]
    | succ k => simp
  | succ v ih =>
    cases k with
    | zero => simp [collatzIter_zero]
    | succ k =>
      have hev : (2 ^ (v + 1) * N) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      have hstep : collatzStep (2 ^ (v + 1) * N) = 2 ^ v * N := by
        rw [collatzStep_even hev, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      rw [collatzIter_succ, hstep, ih k]
      by_cases hk : k ≤ v
      · have hk1 : k + 1 ≤ v + 1 := by omega
        have hsub : v + 1 - (k + 1) = v - k := by omega
        simp [hk, hk1, hsub]
      · have hk1 : ¬ (k + 1 ≤ v + 1) := by omega
        have hsub : k + 1 - (v + 1) = k - v := by omega
        simp [hk, hk1, hsub]

private lemma compIter_pos_lclt {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < compIter k n := by
  induction k with
  | zero => simpa [compIter_zero] using hn
  | succ k ih => rw [compIter_succ']; exact compStep_pos ih

private lemma syracuseIter_pos_lclt {N : ℕ} (hodd : N % 2 = 1) (j : ℕ) : 0 < syracuseIter j N := by
  have h := syracuseIter_mod_two hodd j
  omega

/-- Helper: `log(2^a * M) = a * log 2 + log M` for `0 < M`. -/
private lemma log_two_pow_mul_nat (a : ℕ) {M : ℕ} (hM : 0 < M) :
    Real.log ((2 ^ a * M : ℕ) : ℝ) = (a : ℝ) * Real.log 2 + Real.log (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_mul (by positivity) (ne_of_gt hM_pos), Real.log_pow]

/-- Helper: `log(3 * N + 1) = log N + log 3 + log(1 + 1 / (3 * N))` for `0 < N`. -/
private lemma log_three_mul_add_one {N : ℕ} (hN : 0 < N) :
    Real.log ((3 * N + 1 : ℕ) : ℝ) =
      Real.log (N : ℝ) + Real.log 3 + Real.log (1 + 1 / (3 * (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h3N_pos : (0 : ℝ) < 3 * (N : ℝ) := by positivity
  have hfac : ((3 * N + 1 : ℕ) : ℝ) = (3 * (N : ℝ)) * (1 + 1 / (3 * (N : ℝ))) := by
    push_cast; field_simp [ne_of_gt h3N_pos]
  rw [hfac, Real.log_mul (ne_of_gt h3N_pos) (by positivity),
    Real.log_mul (by norm_num) (ne_of_gt hN_pos)]
  ring

/-- Helper: `log_compIter_eq` for odd `N`. -/
private lemma log_compIter_eq_odd :
    ∀ k N : ℕ, N % 2 = 1 →
      Real.log (compIter k N : ℝ) =
        Real.log (N : ℝ) + (compOddCount k N : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.range (compOddCount k N),
            Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro N hodd
    have hN_pos : 0 < N := by omega
    by_cases hk0 : k = 0
    · subst hk0
      simp [compIter_zero, compOddCount]
    · set a : ℕ := syracuseVal N
      set N' : ℕ := syracuseStep N
      have hmul : 2 ^ a * N' = 3 * N + 1 := twoVal_mul_stripTwos (3 * N + 1)
      have ha1 : 1 ≤ a := by
        have hev3 : (3 * N + 1) % 2 = 0 := by omega
        have hne3 : 3 * N + 1 ≠ 0 := by omega
        have htv := twoVal_even hne3 hev3
        change 1 ≤ twoVal (3 * N + 1)
        omega
      have hN'_odd : N' % 2 = 1 := stripTwos_mod_two (show 0 < 3 * N + 1 by omega)
      have hN'_pos : 0 < N' := by omega
      have hcomp_step : compStep N = 2 ^ (a - 1) * N' := by
        rw [compStep_odd hodd, ← hmul]
        have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
          conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
        rw [hpow, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
      have hiter_eq : compIter k N = compIter (k - 1) (2 ^ (a - 1) * N') := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, compIter_succ, hcomp_step]
      rw [hiter_eq, compIter_two_pow_mul, compOddCount_odd_step hodd]
      simp only [hk0, ↓reduceIte]
      by_cases hka : k ≤ syracuseVal N
      · have hle1 : k - 1 ≤ a - 1 := by change k ≤ a at hka; omega
        have hsub : a - 1 - (k - 1) = a - k := by change k ≤ a at hka; omega
        simp only [hka, hle1, hsub, ↓reduceIte, Nat.cast_one, one_mul, Finset.sum_range_one,
          syracuseIter_zero]
        have h2k_mul : 2 ^ k * (2 ^ (a - k) * N') = 3 * N + 1 := by
          rw [← mul_assoc, ← pow_add, show k + (a - k) = a by change k ≤ a at hka; omega, hmul]
        have hlog1 := log_two_pow_mul_nat k (show 0 < 2 ^ (a - k) * N' by positivity)
        rw [h2k_mul, log_three_mul_add_one hN_pos] at hlog1
        linarith
      · have hgt1 : ¬ (k - 1 ≤ a - 1) := by change ¬ (k ≤ a) at hka; omega
        have hsub : k - 1 - (a - 1) = k - a := by change ¬ (k ≤ a) at hka; omega
        simp only [hka, hgt1, hsub, ↓reduceIte]
        have hka_lt : k - a < k := by change ¬ (k ≤ a) at hka; omega
        have hih := ih (k - a) hka_lt N' hN'_odd
        have hlogN' : Real.log (N' : ℝ) =
            Real.log (N : ℝ) + Real.log 3 - (a : ℝ) * Real.log 2 +
              Real.log (1 + 1 / (3 * (N : ℝ))) := by
          have h1 := log_two_pow_mul_nat a hN'_pos
          rw [hmul, log_three_mul_add_one hN_pos] at h1
          linarith
        have hsum_split :
            ∑ j ∈ Finset.range (1 + compOddCount (k - a) N'),
                Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) =
              Real.log (1 + 1 / (3 * (N : ℝ))) +
                ∑ j ∈ Finset.range (compOddCount (k - a) N'),
                  Real.log (1 + 1 / (3 * (syracuseIter j N' : ℝ))) := by
          rw [add_comm 1, Finset.sum_range_succ', syracuseIter_zero, add_comm]
          congr 1
        change Real.log (compIter (k - a) N' : ℝ) =
          Real.log (N : ℝ) + ((1 + compOddCount (k - a) N' : ℕ) : ℝ) * Real.log 3 -
            (k : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.range (1 + compOddCount (k - a) N'),
            Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ)))
        rw [hih, hlogN', hsum_split, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (show a ≤ k by change ¬ (k ≤ a) at hka; omega)]
        ring

/-- **Exact Log-Orbit Identity for Compressed Collatz `T^k` (`log_compIter_eq`)**:
for EVERY `n ≥ 1` and `k : ℕ`,
`log(T^k n) = log n + compOddCount k n * log 3 - k * log 2 + ∑ j < compOddCount k n, log(1 + 1 / (3 * S^j (stripTwos n)))`. -/
theorem log_compIter_eq {k n : ℕ} (hn : 1 ≤ n) :
    Real.log (compIter k n : ℝ) =
      Real.log (n : ℝ) + (compOddCount k n : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 +
        ∑ j ∈ Finset.range (compOddCount k n),
          Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) := by
  set v : ℕ := twoVal n
  set N : ℕ := stripTwos n
  have hodd : N % 2 = 1 := stripTwos_mod_two hn
  have hN_pos : 0 < N := by omega
  have hn_eq : 2 ^ v * N = n := twoVal_mul_stripTwos n
  rw [← hn_eq, compIter_two_pow_mul, compOddCount_two_pow_mul]
  by_cases hkv : k ≤ v
  · simp only [hkv, ↓reduceIte, Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty,
      add_zero]
    rw [log_two_pow_mul_nat (v - k) hN_pos, log_two_pow_mul_nat v hN_pos, Nat.cast_sub hkv]
    ring
  · simp only [hkv, ↓reduceIte]
    rw [log_compIter_eq_odd (k - v) N hodd, log_two_pow_mul_nat v hN_pos,
      Nat.cast_sub (show v ≤ k by omega)]
    ring

/-- Helper: `log_collatzIter_eq` for odd `N`. -/
private lemma log_collatzIter_eq_odd :
    ∀ k N : ℕ, N % 2 = 1 →
      Real.log (collatzIter k N : ℝ) =
        Real.log (N : ℝ) + (stdOddCount k N : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.range (stdOddCount k N),
            Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro N hodd
    have hN_pos : 0 < N := by omega
    have hlog6 : Real.log 6 = Real.log 3 + Real.log 2 := by
      rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    by_cases hk0 : k = 0
    · subst hk0
      simp [collatzIter_zero, stdOddCount]
    · set a : ℕ := syracuseVal N
      set N' : ℕ := syracuseStep N
      have hmul : 2 ^ a * N' = 3 * N + 1 := twoVal_mul_stripTwos (3 * N + 1)
      have ha1 : 1 ≤ a := by
        have hev3 : (3 * N + 1) % 2 = 0 := by omega
        have hne3 : 3 * N + 1 ≠ 0 := by omega
        have htv := twoVal_even hne3 hev3
        change 1 ≤ twoVal (3 * N + 1)
        omega
      have hN'_odd : N' % 2 = 1 := stripTwos_mod_two (show 0 < 3 * N + 1 by omega)
      have hN'_pos : 0 < N' := by omega
      have hstep_eq : collatzStep N = 2 ^ a * N' := by
        rw [collatzStep_odd hodd, hmul]
      have hiter_eq : collatzIter k N = collatzIter (k - 1) (2 ^ a * N') := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, collatzIter_succ, hstep_eq]
      rw [hiter_eq, collatzIter_two_pow_mul, stdOddCount_odd_step hodd]
      simp only [hk0, ↓reduceIte]
      by_cases hka : k ≤ syracuseVal N + 1
      · have hle1 : k - 1 ≤ a := by change k ≤ a + 1 at hka; omega
        simp only [hka, hle1, ↓reduceIte, Nat.cast_one, one_mul, Finset.sum_range_one,
          syracuseIter_zero]
        have h2k_mul : 2 ^ (k - 1) * (2 ^ (a - (k - 1)) * N') = 3 * N + 1 := by
          rw [← mul_assoc, ← pow_add,
            show (k - 1) + (a - (k - 1)) = a by change k ≤ a + 1 at hka; omega, hmul]
        have hlog1 := log_two_pow_mul_nat (k - 1) (show 0 < 2 ^ (a - (k - 1)) * N' by positivity)
        rw [h2k_mul, log_three_mul_add_one hN_pos, Nat.cast_sub (show 1 ≤ k by omega),
          Nat.cast_one] at hlog1
        linarith [hlog6]
      · have hgt1 : ¬ (k - 1 ≤ a) := by change ¬ (k ≤ a + 1) at hka; omega
        have hsub : k - 1 - a = k - (a + 1) := by change ¬ (k ≤ a + 1) at hka; omega
        simp only [hka, hgt1, hsub, ↓reduceIte]
        have hka_lt : k - (a + 1) < k := by change ¬ (k ≤ a + 1) at hka; omega
        have hih := ih (k - (a + 1)) hka_lt N' hN'_odd
        have hlogN' : Real.log (N' : ℝ) =
            Real.log (N : ℝ) + Real.log 3 - (a : ℝ) * Real.log 2 +
              Real.log (1 + 1 / (3 * (N : ℝ))) := by
          have h1 := log_two_pow_mul_nat a hN'_pos
          rw [hmul, log_three_mul_add_one hN_pos] at h1
          linarith
        have hsum_split :
            ∑ j ∈ Finset.range (1 + stdOddCount (k - (a + 1)) N'),
                Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) =
              Real.log (1 + 1 / (3 * (N : ℝ))) +
                ∑ j ∈ Finset.range (stdOddCount (k - (a + 1)) N'),
                  Real.log (1 + 1 / (3 * (syracuseIter j N' : ℝ))) := by
          rw [add_comm 1, Finset.sum_range_succ', syracuseIter_zero, add_comm]
          congr 1
        change Real.log (collatzIter (k - (a + 1)) N' : ℝ) =
          Real.log (N : ℝ) + ((1 + stdOddCount (k - (a + 1)) N' : ℕ) : ℝ) * Real.log 6 -
            (k : ℝ) * Real.log 2 +
          ∑ j ∈ Finset.range (1 + stdOddCount (k - (a + 1)) N'),
            Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ)))
        rw [hih, hlogN', hsum_split, Nat.cast_add, Nat.cast_one,
          Nat.cast_sub (show a + 1 ≤ k by change ¬ (k ≤ a + 1) at hka; omega),
          Nat.cast_add, Nat.cast_one, hlog6]
        ring

/-- **Exact Log-Orbit Identity for Standard Collatz `C^k` (`log_collatzIter_eq`)**:
for EVERY `n ≥ 1` and `k : ℕ`,
`log(C^k n) = log n + stdOddCount k n * log 6 - k * log 2 + ∑ j < stdOddCount k n, log(1 + 1 / (3 * S^j (stripTwos n)))`. -/
theorem log_collatzIter_eq {k n : ℕ} (hn : 1 ≤ n) :
    Real.log (collatzIter k n : ℝ) =
      Real.log (n : ℝ) + (stdOddCount k n : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2 +
        ∑ j ∈ Finset.range (stdOddCount k n),
          Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) := by
  set v : ℕ := twoVal n
  set N : ℕ := stripTwos n
  have hodd : N % 2 = 1 := stripTwos_mod_two hn
  have hN_pos : 0 < N := by omega
  have hn_eq : 2 ^ v * N = n := twoVal_mul_stripTwos n
  rw [← hn_eq, collatzIter_two_pow_mul, stdOddCount_two_pow_mul]
  by_cases hkv : k ≤ v
  · simp only [hkv, ↓reduceIte, Nat.cast_zero, zero_mul, Finset.range_zero, Finset.sum_empty,
      add_zero]
    rw [log_two_pow_mul_nat (v - k) hN_pos, log_two_pow_mul_nat v hN_pos, Nat.cast_sub hkv]
    ring
  · simp only [hkv, ↓reduceIte]
    rw [log_collatzIter_eq_odd (k - v) N hodd, log_two_pow_mul_nat v hN_pos,
      Nat.cast_sub (show v ≤ k by omega)]
    ring

/-- Strict positivity of the log-linearization remainder when `m ≥ 1` and `N` is odd. -/
private lemma syracuse_rem_pos {m N : ℕ} (hm : 1 ≤ m) (hodd : N % 2 = 1) :
    0 < ∑ j ∈ Finset.range m, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) := by
  have hterm_pos : ∀ j ∈ Finset.range m,
      0 < Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) := by
    intro j _
    have hs : (0 : ℝ) < (syracuseIter j N : ℝ) :=
      Nat.cast_pos.mpr (syracuseIter_pos_lclt hodd j)
    exact Real.log_pos (by linarith [div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hs)])
  exact Finset.sum_pos hterm_pos ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- Upper bound on the log-linearization remainder when every orbit value is `≥ B > 0`. -/
private lemma syracuse_rem_le {m N : ℕ} {B : ℝ} (hB : 0 < B)
    (hodd : N % 2 = 1) (hge : ∀ j < m, B ≤ (syracuseIter j N : ℝ)) :
    (∑ j ∈ Finset.range m, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ)))) ≤
      (m : ℝ) / (3 * B) := by
  calc ∑ j ∈ Finset.range m, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ)))
      ≤ ∑ _j ∈ Finset.range m, (1 / (3 * B)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hs : (0 : ℝ) < (syracuseIter j N : ℝ) :=
          Nat.cast_pos.mpr (syracuseIter_pos_lclt hodd j)
        have h1 : Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) ≤
            1 / (3 * (syracuseIter j N : ℝ)) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (syracuseIter j N : ℝ)) by positivity)
          linarith
        have h2 : 1 / (3 * (syracuseIter j N : ℝ)) ≤ 1 / (3 * B) :=
          one_div_le_one_div_of_le (by positivity) (by linarith [hge j (Finset.mem_range.mp hj)])
        exact le_trans h1 h2
    _ = (m : ℝ) / (3 * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Coupling bound on `oddIcc X`: if `A` and `B` agree outside `Bad`, then
`|probOddIcc X A - probOddIcc X B| ≤ probOddIcc X Bad`. -/
private lemma probOddIcc_abs_sub_le_of_iff_compl (X : ℕ) {A B Bad : ℕ → Prop}
    (hiff : ∀ N ∈ oddIcc X, ¬ Bad N → (A N ↔ B N)) :
    |probOddIcc X A - probOddIcc X B| ≤ probOddIcc X Bad := by
  have hle_AB : probOddIcc X A - probOddIcc X B ≤ probOddIcc X Bad := by
    unfold probOddIcc
    rw [sub_le_iff_le_add, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [add_comm, ← Nat.cast_add]
    refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
    intro N hN
    rw [Finset.mem_filter] at hN
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb : Bad N
    · exact Or.inr ⟨hN.1, hb⟩
    · exact Or.inl ⟨hN.1, (hiff N hN.1 hb).mp hN.2⟩
  have hle_BA : probOddIcc X B - probOddIcc X A ≤ probOddIcc X Bad := by
    unfold probOddIcc
    rw [sub_le_iff_le_add, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [add_comm, ← Nat.cast_add]
    refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
    intro N hN
    rw [Finset.mem_filter] at hN
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb : Bad N
    · exact Or.inr ⟨hN.1, hb⟩
    · exact Or.inl ⟨hN.1, (hiff N hN.1 hb).mpr hN.2⟩
  exact abs_le.mpr ⟨by linarith, hle_AB⟩

/-- Coupling bound on `Finset.Icc 1 X`: if `A` and `B` agree outside `Bad`, then
`|probIcc X A - probIcc X B| ≤ probIcc X Bad`. -/
private lemma probIcc_abs_sub_le_of_iff_compl (X : ℕ) {A B Bad : ℕ → Prop}
    (hiff : ∀ n ∈ Finset.Icc 1 X, ¬ Bad n → (A n ↔ B n)) :
    |probIcc X A - probIcc X B| ≤ probIcc X Bad := by
  have hle_AB : probIcc X A - probIcc X B ≤ probIcc X Bad := by
    unfold probIcc
    rw [sub_le_iff_le_add, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [add_comm, ← Nat.cast_add]
    refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb : Bad n
    · exact Or.inr ⟨hn.1, hb⟩
    · exact Or.inl ⟨hn.1, (hiff n hn.1 hb).mp hn.2⟩
  have hle_BA : probIcc X B - probIcc X A ≤ probIcc X Bad := by
    unfold probIcc
    rw [sub_le_iff_le_add, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [add_comm, ← Nat.cast_add]
    refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
    intro n hn
    rw [Finset.mem_filter] at hn
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hb : Bad n
    · exact Or.inr ⟨hn.1, hb⟩
    · exact Or.inl ⟨hn.1, (hiff n hn.1 hb).mpr hn.2⟩
  exact abs_le.mpr ⟨by linarith, hle_AB⟩

/-- Union bound on `Finset.Icc 1 X`. -/
private lemma probIcc_or_le (X : ℕ) (P Q : ℕ → Prop) :
    probIcc X (fun n => P n ∨ Q n) ≤ probIcc X P + probIcc X Q := by
  unfold probIcc
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr (le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _))
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_union] at hn ⊢
  rcases hn.2 with hp | hq
  · exact Or.inl ⟨hn.1, hp⟩
  · exact Or.inr ⟨hn.1, hq⟩

/-- Exact disjoint-union additivity for consecutive integer values on `oddIcc X`. -/
private lemma probOddIcc_exists_range_eq_sum (X a h : ℕ) (Y : ℕ → ℕ) :
    probOddIcc X (fun N => ∃ j < h, Y N = a + j) =
      ∑ j ∈ Finset.range h, probOddIcc X (fun N => Y N = a + j) := by
  unfold probOddIcc
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have hbi : @Finset.filter ℕ (fun N => ∃ j < h, Y N = a + j) (Classical.decPred _) (oddIcc X) =
      (Finset.range h).biUnion
        (fun j => @Finset.filter ℕ (fun N => Y N = a + j) (Classical.decPred _) (oddIcc X)) := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hN, j, hj, hY⟩; exact ⟨j, hj, hN, hY⟩
    · rintro ⟨j, hj, hN, hY⟩; exact ⟨hN, j, hj, hY⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range h : Set ℕ)
      (fun j => @Finset.filter ℕ (fun N => Y N = a + j) (Classical.decPred _) (oddIcc X)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro N hNi hNj
    simp only [Finset.mem_filter] at hNi hNj
    omega
  rw [hbi, Finset.card_biUnion hdisj]

/-- Exact disjoint-union additivity for consecutive integer values on `Finset.Icc 1 X`. -/
private lemma probIcc_exists_range_eq_sum (X a h : ℕ) (Y : ℕ → ℕ) :
    probIcc X (fun n => ∃ j < h, Y n = a + j) =
      ∑ j ∈ Finset.range h, probIcc X (fun n => Y n = a + j) := by
  unfold probIcc
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  have hbi : @Finset.filter ℕ (fun n => ∃ j < h, Y n = a + j) (Classical.decPred _) (Finset.Icc 1 X) =
      (Finset.range h).biUnion
        (fun j => @Finset.filter ℕ (fun n => Y n = a + j) (Classical.decPred _) (Finset.Icc 1 X)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hn, j, hj, hY⟩; exact ⟨j, hj, hn, hY⟩
    · rintro ⟨j, hj, hn, hY⟩; exact ⟨hn, j, hj, hY⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range h : Set ℕ)
      (fun j => @Finset.filter ℕ (fun n => Y n = a + j) (Classical.decPred _) (Finset.Icc 1 X)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hni hnj
    simp only [Finset.mem_filter] at hni hnj
    omega
  rw [hbi, Finset.card_biUnion hdisj]

/-- Exact lattice-aligned window equivalence (decreasing sign, Syracuse `L = log 2`):
for every `θ ∈ [0, 1)`, `h ≥ 1`, `h ≤ M`, `L > 0`, and `0 < η < (1 - θ) * L`,
`D - (M + θ) * L < D - S * L + η ≤ D - (M + θ) * L + h * L ↔ ∃ j < h, S = (M - h + 1) + j`. -/
private lemma stone_window_decreasing_iff {D L θ η : ℝ} {M h S : ℕ}
    (hL : 0 < L) (hθ0 : 0 ≤ θ) (_hh : 1 ≤ h) (hM : h ≤ M)
    (hη0 : 0 < η) (hη_lt : η < (1 - θ) * L) :
    (D - ((M : ℝ) + θ) * L < D - (S : ℝ) * L + η ∧
      D - (S : ℝ) * L + η ≤ D - ((M : ℝ) + θ) * L + (h : ℝ) * L) ↔
      ∃ j < h, S = (M - h + 1) + j := by
  have hη_add_pos : 0 < θ * L + η := by nlinarith
  have hη_add_lt : θ * L + η < L := by linarith
  constructor
  · rintro ⟨hlo, hhi⟩
    have hS_le : S ≤ M := by
      by_contra hgt
      push Not at hgt
      have hgeR : ((M : ℝ) + 1) ≤ (S : ℝ) := by exact_mod_cast hgt
      nlinarith
    have hS_ge : M - h + 1 ≤ S := by
      by_contra hlt
      push Not at hlt
      have hleR : (S : ℝ) ≤ (M : ℝ) - (h : ℝ) := by
        have hnat : S ≤ M - h := by omega
        have := (Nat.cast_le (α := ℝ)).mpr hnat
        rwa [Nat.cast_sub hM] at this
      nlinarith
    exact ⟨S - (M - h + 1), by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    have h1 : ((M - h + 1 + j : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show M - h + 1 + j ≤ M by omega)
    have h2 : (M : ℝ) - (h : ℝ) + 1 ≤ ((M - h + 1 + j : ℕ) : ℝ) := by
      have hnat : M - h + 1 ≤ M - h + 1 + j := by omega
      have hle := (Nat.cast_le (α := ℝ)).mpr hnat
      rw [Nat.cast_add, Nat.cast_sub hM, Nat.cast_one] at hle
      exact hle
    constructor <;> nlinarith

/-- Exact lattice-aligned window equivalence (increasing sign, Compressed `L = log 3` & Standard `L = log 6`):
for every `θ ∈ [0, 1)`, `h ≥ 1`, `1 ≤ M`, `L > 0`, and remainder `η` satisfying
`m = 0 → η = 0` and `1 ≤ m → 0 < η ∧ η < (if θ = 0 then L else θ * L)`,
`((M + θ) * L - D) < m * L - D + η ≤ ((M + θ) * L - D) + h * L ↔ ∃ j < h, m = (if θ = 0 then M else M + 1) + j`. -/
private lemma stone_window_increasing_iff {D L θ η : ℝ} {M h m : ℕ}
    (hL : 0 < L) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (_hh : 1 ≤ h) (hM : 1 ≤ M)
    (hη_zero : m = 0 → η = 0)
    (hη_pos : 1 ≤ m → 0 < η ∧ η < (if θ = 0 then L else θ * L)) :
    (((M : ℝ) + θ) * L - D < (m : ℝ) * L - D + η ∧
      (m : ℝ) * L - D + η ≤ ((M : ℝ) + θ) * L - D + (h : ℝ) * L) ↔
      ∃ j < h, m = (if θ = 0 then M else M + 1) + j := by
  by_cases hθz : θ = 0
  · subst hθz
    simp only [↓reduceIte, add_zero] at hη_pos ⊢
    constructor
    · rintro ⟨hlo, hhi⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        have hη0 := hη_zero hm_eq
        subst hm_eq
        have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        simp only [Nat.cast_zero, zero_mul] at hlo
        nlinarith
      obtain ⟨hη0, hηL⟩ := hη_pos hm1
      have hm_ge : M ≤ m := by
        by_contra hlt
        push Not at hlt
        have hleR : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hlt
        nlinarith
      have hm_lt : m < M + h := by
        by_contra hge
        push Not at hge
        have hgeR : (M : ℝ) + (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        nlinarith
      exact ⟨m - M, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hη0, hηL⟩ := hη_pos (by omega)
      have h1 : (M : ℝ) ≤ ((M + j : ℕ) : ℝ) := by exact_mod_cast (show M ≤ M + j by omega)
      have h2 : ((M + j : ℕ) : ℝ) + 1 ≤ (M : ℝ) + (h : ℝ) := by
        exact_mod_cast (show M + j + 1 ≤ M + h by omega)
      constructor <;> nlinarith
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
    simp only [hθz, ↓reduceIte] at hη_pos ⊢
    constructor
    · rintro ⟨hlo, hhi⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        have hη0 := hη_zero hm_eq
        subst hm_eq
        have hM1R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        simp only [Nat.cast_zero, zero_mul] at hlo
        nlinarith
      obtain ⟨hη0, hηθ⟩ := hη_pos hm1
      have hm_ge : M + 1 ≤ m := by
        by_contra hlt
        push Not at hlt
        have hleR : (m : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show m ≤ M by omega)
        nlinarith
      have hm_lt : m < M + 1 + h := by
        by_contra hge
        push Not at hge
        have hgeR : (M : ℝ) + 1 + (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
        nlinarith
      exact ⟨m - (M + 1), by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hη0, hηθ⟩ := hη_pos (by omega)
      have h1 : (M : ℝ) + 1 ≤ ((M + 1 + j : ℕ) : ℝ) := by
        exact_mod_cast (show M + 1 ≤ M + 1 + j by omega)
      have h2 : ((M + 1 + j : ℕ) : ℝ) ≤ (M : ℝ) + (h : ℝ) := by
        exact_mod_cast (show M + 1 + j ≤ M + h by omega)
      constructor <;> nlinarith

/-- Anchor z-score convergence & eventual lower bound:
for `k_X = ⌊c * log X⌋₊` and `M_X = ⌊μ * k_X + z' * √(v * k_X)⌋₊`, eventually `B ≤ M_X`,
and for every fixed `s_sub s_add j : ℕ`,
`(((M_X - s_sub + s_add + j : ℕ) : ℝ) - μ * k_X) / √(v * k_X) → z'`. -/
private lemma tendsto_stone_anchor {c μ v : ℝ} (hc0 : 0 < c) (hμ0 : 0 < μ) (hv0 : 0 < v)
    (z' : ℝ) (s_sub s_add : ℕ) :
    (∀ᶠ X : ℕ in Filter.atTop,
      s_sub + 1 ≤ ⌊μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
        z' * Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊) ∧
    ∀ j : ℕ,
      Filter.Tendsto
        (fun X : ℕ =>
          ((((⌊μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
              z' * Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊ - s_sub + s_add + j : ℕ) : ℝ) -
            μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) /
          Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))))
        Filter.atTop (nhds z') := by
  have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk_top : Filter.Tendsto (fun X : ℕ => (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [eventually_floor_c_log_ge hc0,
      hlog_top.eventually_ge_atTop (max B 0 / (c / 2))] with X ⟨_, _, hge⟩ hlog
    have h1 : max B 0 ≤ (c / 2) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ (show 0 < c / 2 by linarith)).mp hlog
      linarith
    linarith [le_max_left B 0]
  have hrt_top : Filter.Tendsto
      (fun X : ℕ => Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    filter_upwards [hk_top.eventually_ge_atTop ((max B 0) ^ 2 / v)] with X hX
    have h1 : (max B 0) ^ 2 ≤ v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by
      have := (div_le_iff₀ hv0).mp hX
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (le_max_right B 0)] at h2
    exact le_trans (le_max_left B 0) h2
  have hM_ev : ∀ᶠ X : ℕ in Filter.atTop,
      (s_sub + 1 : ℝ) ≤ μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
        z' * Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) := by
    set R : ℝ := max ((|z'| * Real.sqrt v + 1) / (μ / 2)) (Real.sqrt ((s_sub + 1 : ℝ) / (μ / 2)))
    filter_upwards [hk_top.eventually_ge_atTop (max (R ^ 2) 1)] with X hX
    set kR : ℝ := (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)
    have hk1 : 1 ≤ kR := le_trans (le_max_right _ _) hX
    have hk_nn : 0 ≤ kR := by linarith
    have hrt_k : R ≤ Real.sqrt kR := by
      have h1 : R ^ 2 ≤ kR := le_trans (le_max_left _ _) hX
      have hR_nn : 0 ≤ R := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hR_nn] at h2
    have hrt_eq : Real.sqrt (v * kR) = Real.sqrt v * Real.sqrt kR :=
      Real.sqrt_mul (le_of_lt hv0) kR
    have hterm1 : |z'| * Real.sqrt (v * kR) ≤ (μ / 2) * kR := by
      have hR1 : (|z'| * Real.sqrt v + 1) / (μ / 2) ≤ Real.sqrt kR :=
        le_trans (le_max_left _ _) hrt_k
      have hmul : |z'| * Real.sqrt v + 1 ≤ (μ / 2) * Real.sqrt kR := by
        have := (div_le_iff₀ (show 0 < μ / 2 by linarith)).mp hR1
        linarith
      have hsq : Real.sqrt kR * Real.sqrt kR = kR := Real.mul_self_sqrt hk_nn
      rw [hrt_eq]
      nlinarith [Real.sqrt_nonneg kR]
    have hterm2 : (s_sub + 1 : ℝ) ≤ (μ / 2) * kR := by
      have hR2 : Real.sqrt ((s_sub + 1 : ℝ) / (μ / 2)) ≤ Real.sqrt kR :=
        le_trans (le_max_right _ _) hrt_k
      have hsq : (s_sub + 1 : ℝ) / (μ / 2) ≤ kR := by
        have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR2 2
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hk_nn] at h1
        exact h1
      have := (div_le_iff₀ (show 0 < μ / 2 by linarith)).mp hsq
      linarith
    have hz_bd : -( |z'| * Real.sqrt (v * kR)) ≤ z' * Real.sqrt (v * kR) := by
      have := neg_abs_le z'
      nlinarith [Real.sqrt_nonneg (v * kR)]
    linarith
  have hM_nat : ∀ᶠ X : ℕ in Filter.atTop,
      s_sub + 1 ≤ ⌊μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
        z' * Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊ := by
    filter_upwards [hM_ev] with X hX
    exact Nat.le_floor (by exact_mod_cast hX)
  refine ⟨hM_nat, fun j => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set C_num : ℝ := 1 + (s_sub : ℝ) + (s_add : ℝ) + (j : ℝ)
  have hC_pos : 0 < C_num := by positivity
  have hev_all : ∀ᶠ X : ℕ in Filter.atTop,
      (s_sub + 1 : ℝ) ≤ μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
        z' * Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ∧
      C_num / ε < Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) := by
    filter_upwards [hM_ev, hrt_top.eventually_gt_atTop (C_num / ε)] with X h1 h2
    exact ⟨h1, h2⟩
  rcases Filter.eventually_atTop.mp hev_all with ⟨X₀, hX₀⟩
  refine ⟨X₀, fun X hX => ?_⟩
  obtain ⟨hM_ge, hrt_gt⟩ := hX₀ X hX
  set kR : ℝ := (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)
  set target : ℝ := μ * kR + z' * Real.sqrt (v * kR)
  set M : ℕ := ⌊target⌋₊
  have hM_ge_nat : s_sub + 1 ≤ M := Nat.le_floor (by exact_mod_cast hM_ge)
  have hrt_pos : 0 < Real.sqrt (v * kR) := lt_trans (div_pos hC_pos hε) hrt_gt
  have htarget_nn : 0 ≤ target := by linarith
  have hfloor_le : (M : ℝ) ≤ target := Nat.floor_le htarget_nn
  have hlt_floor : target < (M : ℝ) + 1 := Nat.lt_floor_add_one target
  have hcast : ((M - s_sub + s_add + j : ℕ) : ℝ) =
      (M : ℝ) - (s_sub : ℝ) + (s_add : ℝ) + (j : ℝ) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : s_sub ≤ M)]
  rw [Real.dist_eq, hcast]
  have hsub_eq :
      ((M : ℝ) - (s_sub : ℝ) + (s_add : ℝ) + (j : ℝ) - μ * kR) / Real.sqrt (v * kR) - z' =
        (((M : ℝ) - target) - (s_sub : ℝ) + (s_add : ℝ) + (j : ℝ)) / Real.sqrt (v * kR) := by
    rw [← mul_div_cancel_right₀ z' (ne_of_gt hrt_pos), ← sub_div]
    congr 1
    dsimp only [target]
    ring
  rw [hsub_eq, abs_div, abs_of_pos hrt_pos]
  have hnum_le : |((M : ℝ) - target) - (s_sub : ℝ) + (s_add : ℝ) + (j : ℝ)| ≤ C_num := by
    have h1 : |(M : ℝ) - target| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |(M : ℝ) - target - (s_sub : ℝ)| ≤ |(M : ℝ) - target| + (s_sub : ℝ) := by
      have ha : |(s_sub : ℝ)| = (s_sub : ℝ) := abs_of_nonneg (Nat.cast_nonneg s_sub)
      linarith [abs_sub ((M : ℝ) - target) (s_sub : ℝ)]
    have h3 : |(M : ℝ) - target - (s_sub : ℝ) + (s_add : ℝ)| ≤
        |(M : ℝ) - target - (s_sub : ℝ)| + (s_add : ℝ) := by
      have ha : |(s_add : ℝ)| = (s_add : ℝ) := abs_of_nonneg (Nat.cast_nonneg s_add)
      linarith [abs_add_le ((M : ℝ) - target - (s_sub : ℝ)) (s_add : ℝ)]
    have h4 : |(M : ℝ) - target - (s_sub : ℝ) + (s_add : ℝ) + (j : ℝ)| ≤
        |(M : ℝ) - target - (s_sub : ℝ) + (s_add : ℝ)| + (j : ℝ) := by
      have ha : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
      linarith [abs_add_le ((M : ℝ) - target - (s_sub : ℝ) + (s_add : ℝ)) (j : ℝ)]
    dsimp only [C_num]; linarith
  calc |((M : ℝ) - target) - (s_sub : ℝ) + (s_add : ℝ) + (j : ℝ)| / Real.sqrt (v * kR)
      ≤ C_num / Real.sqrt (v * kR) := div_le_div_of_nonneg_right hnum_le (le_of_lt hrt_pos)
    _ < ε := by
        rw [div_lt_iff₀ hrt_pos]
        have := (div_lt_iff₀ hε).mp hrt_gt
        linarith

/-- Finite-sum limit over `Finset.range h` in `ℝ`. -/
private lemma tendsto_finset_range_sum (h : ℕ) (f : ℕ → ℕ → ℝ) (L : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range h, Filter.Tendsto (f j) Filter.atTop (nhds (L j))) :
    Filter.Tendsto (fun X => ∑ j ∈ Finset.range h, f j X)
      Filter.atTop (nhds (∑ j ∈ Finset.range h, L j)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have h1 := ih (fun j hj => hf j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)))
    have h2 := hf h (Finset.mem_range.mpr (by omega))
    simpa only [Finset.sum_range_succ] using h1.add h2

/-- **Universal Stone `O(1)`-Window Engine**: combines pointwise Local CLT + `O((log X)^(-2))`
linearization tail bound + anchor z-score convergence into `√(2 π v k_X) * P_X W_X → h * exp(-z^2 / 2)`. -/
private lemma stone_window_tendsto_engine {c μ v z z' C_clt K_clt K_bad : ℝ}
    (hc0 : 0 < c) (hv0 : 0 < v) (hz_sq : z' ^ 2 = z ^ 2)
    (h : ℕ)
    (P : ℕ → (ℕ → Prop) → ℝ) (W : ℕ → ℕ → Prop) (Y : ℕ → ℕ → ℕ) (a : ℕ → ℕ)
    (hcouple : ∀ᶠ X : ℕ in Filter.atTop,
      |P X (W X) - ∑ j ∈ Finset.range h, P X (fun n => Y X n = a X + j)| ≤
        K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
    (hclt : ∀ᶠ X : ℕ in Filter.atTop,
      1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ ∧
      ∀ m : ℕ,
        |P X (fun n => Y X n = m) -
          (1 / Real.sqrt (2 * Real.pi * v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))) *
            Real.exp (-(((m : ℝ) - μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ^ 2 /
              (2 * v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))))| ≤
          C_clt / (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) + K_clt * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
    (hanchor : ∀ j ∈ Finset.range h,
      Filter.Tendsto
        (fun X : ℕ =>
          (((a X + j : ℕ) : ℝ) - μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) /
            Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)))
        Filter.atTop (nhds z')) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (2 * Real.pi * v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) * P X (W X))
      Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2)))) := by
  -- Step 1: sum of Gaussian evaluations converges to `h * exp(-z^2 / 2)`
  have hgauss_sum : Filter.Tendsto
      (fun X : ℕ => ∑ j ∈ Finset.range h,
        Real.exp (-((((a X + j : ℕ) : ℝ) - μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ^ 2 /
          (2 * v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)))))
      Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2)))) := by
    have hsum_const : (∑ _j ∈ Finset.range h, Real.exp (-(z ^ 2 / 2))) =
        (h : ℝ) * Real.exp (-(z ^ 2 / 2)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hsum_const]
    refine tendsto_finset_range_sum h _ _ fun j hj => ?_
    have hz_term : Filter.Tendsto
        (fun X : ℕ =>
          Real.exp (-(((((a X + j : ℕ) : ℝ) - μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) /
            Real.sqrt (v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))) ^ 2 / 2)))
        Filter.atTop (nhds (Real.exp (-(z ^ 2 / 2)))) := by
      rw [← hz_sq]
      exact (Real.continuous_exp.tendsto _).comp
        ((((hanchor j hj).pow 2).div_const 2).neg)
    refine hz_term.congr' ?_
    filter_upwards [hclt] with X ⟨hk1, _⟩
    have hk_pos : (0 : ℝ) < (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk1
    have hvk_pos : 0 < v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := mul_pos hv0 hk_pos
    congr 1
    rw [div_pow, Real.sq_sqrt (le_of_lt hvk_pos)]
    ring
  -- Step 2: difference from `hgauss_sum` goes to `0`
  have herr_tend : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (2 * Real.pi * v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          ((h : ℝ) * C_clt / (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
            (K_bad + (h : ℝ) * K_clt) * (Real.log (X : ℝ)) ^ (-(2 : ℝ))))
      Filter.atTop (nhds 0) :=
    tendsto_sqrt_horizon_err hc0 (by positivity : 0 < 2 * Real.pi * v)
  have hdiff_zero : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (2 * Real.pi * v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) * P X (W X) -
          ∑ j ∈ Finset.range h,
            Real.exp (-((((a X + j : ℕ) : ℝ) - μ * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ^ 2 /
              (2 * v * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)))))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ herr_tend
    filter_upwards [hcouple, hclt] with X hcpl ⟨hk1, hloc⟩
    set kR : ℝ := (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)
    set sR : ℝ := Real.sqrt (2 * Real.pi * v * kR)
    have hk_pos : 0 < kR := by dsimp only [kR]; exact_mod_cast (show 0 < ⌊c * Real.log (X : ℝ)⌋₊ by omega)
    have hs_pos : 0 < sR := Real.sqrt_pos.mpr (by positivity)
    have hsum_gauss :
        (∑ j ∈ Finset.range h,
          Real.exp (-((((a X + j : ℕ) : ℝ) - μ * kR) ^ 2 / (2 * v * kR)))) =
        sR * ∑ j ∈ Finset.range h,
          (1 / sR) * Real.exp (-((((a X + j : ℕ) : ℝ) - μ * kR) ^ 2 / (2 * v * kR))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hs_pos), one_mul]
    rw [Real.norm_eq_abs, hsum_gauss, ← mul_sub, abs_mul, abs_of_pos hs_pos]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hs_pos)
    have htri := abs_sub_le (P X (W X))
      (∑ j ∈ Finset.range h, P X (fun n => Y X n = a X + j))
      (∑ j ∈ Finset.range h,
        (1 / sR) * Real.exp (-((((a X + j : ℕ) : ℝ) - μ * kR) ^ 2 / (2 * v * kR))))
    have hsum_err :
        |∑ j ∈ Finset.range h, P X (fun n => Y X n = a X + j) -
          ∑ j ∈ Finset.range h,
            (1 / sR) * Real.exp (-((((a X + j : ℕ) : ℝ) - μ * kR) ^ 2 / (2 * v * kR)))| ≤
          (h : ℝ) * (C_clt / kR + K_clt * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ j ∈ Finset.range h,
              (P X (fun n => Y X n = a X + j) -
                (1 / sR) * Real.exp (-((((a X + j : ℕ) : ℝ) - μ * kR) ^ 2 / (2 * v * kR))))|
          ≤ ∑ j ∈ Finset.range h,
              |P X (fun n => Y X n = a X + j) -
                (1 / sR) * Real.exp (-((((a X + j : ℕ) : ℝ) - μ * kR) ^ 2 / (2 * v * kR)))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range h, (C_clt / kR + K_clt * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) :=
            Finset.sum_le_sum fun j _ => hloc (a X + j)
        _ = (h : ℝ) * (C_clt / kR + K_clt * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hrearr :
        K_bad * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
          (h : ℝ) * (C_clt / kR + K_clt * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) =
        (h : ℝ) * C_clt / kR + (K_bad + (h : ℝ) * K_clt) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      ring
    linarith only [htri, hcpl, hsum_err, hrearr]
  have hadd := hdiff_zero.add hgauss_sum
  simpa only [zero_add, sub_add_cancel] using hadd

/-- Lifted Syracuse log-orbit linearization bound across ALL `[1, X]` via `2`-adic slices. -/
private lemma probIcc_log_orbit_approx_lclt {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
        probIcc X (fun n =>
          (X : ℝ) ^ (-γ) <
            Real.log (syracuseIter m (stripTwos n) : ℝ) -
              (Real.log (stripTwos n : ℝ) + (m : ℝ) * Real.log 3 -
                ((syracuseVals m (stripTwos n)).sum : ℝ) * Real.log 2)) ≤
          K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c_mid : ℝ := (c + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcmid_gt : c < c_mid := by dsimp only [c_mid]; linarith
  have hcmid_pos : 0 < c_mid := lt_trans hc0 hcmid_gt
  have hcmid_lt : c_mid < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_mid]; linarith
  set ε_mid : ℝ := 1 - c_mid * Real.log (4 / 3 : ℝ)
  have hεmid_pos : 0 < ε_mid := by
    dsimp only [ε_mid]; have := (lt_div_iff₀ hlog43_pos).mp hcmid_lt; linarith
  set γ : ℝ := (c / c_mid) * (ε_mid / 4)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨K_odd, hKodd_pos, hodd_lin⟩ := probOddIcc_log_orbit_approx 2 (by norm_num) hcmid_pos hcmid_lt
  obtain ⟨X₀, hX0_ge2, hsl⟩ := exists_twoVal_slice_params hc0 hcmid_gt
  set K_big : ℝ := K_odd * (c_mid / c) ^ 2 + 3
  set K_small : ℝ := (Real.log (X₀ : ℝ)) ^ 2 + 1
  refine ⟨γ, max K_big K_small, hγ_pos, lt_of_lt_of_le (by positivity : 0 < K_big) (le_max_left _ _), ?_⟩
  intro X m hX hm
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hX_sm : X < X₀
  · have hp1 : probIcc X (fun n => (X : ℝ) ^ (-γ) <
        Real.log (syracuseIter m (stripTwos n) : ℝ) -
          (Real.log (stripTwos n : ℝ) + (m : ℝ) * Real.log 3 -
            ((syracuseVals m (stripTwos n)).sum : ℝ) * Real.log 2)) ≤ 1 := by
      unfold probIcc
      rw [div_le_one (by exact_mod_cast (show 0 < X by omega))]
      have hcard := Finset.card_filter_le (Finset.Icc 1 X) (fun n => (X : ℝ) ^ (-γ) <
        Real.log (syracuseIter m (stripTwos n) : ℝ) -
          (Real.log (stripTwos n : ℝ) + (m : ℝ) * Real.log 3 -
            ((syracuseVals m (stripTwos n)).sum : ℝ) * Real.log 2))
      rw [Nat.card_Icc] at hcard
      have : X + 1 - 1 = X := by omega
      rw [this] at hcard
      exact_mod_cast hcard
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hX_sm)
    have hsq_le : (Real.log (X : ℝ)) ^ 2 ≤ K_small := by
      dsimp only [K_small]
      have := pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2
      linarith
    have hone_le : (1 : ℝ) ≤ K_small * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_two, ← div_eq_mul_inv,
        le_div_iff₀ (sq_pos_of_pos hlogX_pos), one_mul]
      exact hsq_le
    exact le_trans hp1 (le_trans hone_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))))
  · push Not at hX_sm
    obtain ⟨K, h2K_le, hKX_le, hsl_v⟩ := hsl X hX_sm
    set P_ev : ℕ → Prop := fun N =>
      (X : ℝ) ^ (-γ) <
        Real.log (syracuseIter m N : ℝ) -
          (Real.log (N : ℝ) + (m : ℝ) * Real.log 3 - ((syracuseVals m N).sum : ℝ) * Real.log 2)
    set ε_sl : ℝ := K_odd * (c_mid / c) ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
    have hεsl_nn : 0 ≤ ε_sl := by positivity
    have hslice := probIcc_approx_of_twoVal_slices (show 1 ≤ X by omega)
      (fun n => P_ev (stripTwos n)) (fun _ => 0) (K := K) hεsl_nn
      (fun _ _ => le_refl 0) (fun _ _ => zero_le_one) fun v hv => by
        obtain ⟨hY2, hlog_ge, hrpow_le⟩ := hsl_v v hv
        have hY_pos : (0 : ℝ) < ((X / 2 ^ v : ℕ) : ℝ) := by exact_mod_cast (show 0 < X / 2 ^ v by omega)
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        have hm_Y : m ≤ ⌊c_mid * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
          refine Nat.le_floor ?_
          have hmR : (m : ℝ) ≤ c * Real.log (X : ℝ) :=
            le_trans (by exact_mod_cast hm) (Nat.floor_le (by positivity))
          have hmul : c * Real.log (X : ℝ) ≤ c_mid * Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hcmid_pos)
            have heq : c_mid * ((c / c_mid) * Real.log (X : ℝ)) = c * Real.log (X : ℝ) := by
              field_simp [ne_of_gt hcmid_pos]
            linarith
          exact le_trans hmR hmul
        have hthr : ((X / 2 ^ v : ℕ) : ℝ) ^ (-(ε_mid / 4)) ≤ (X : ℝ) ^ (-γ) := by
          rw [Real.rpow_def_of_pos hY_pos, Real.rpow_def_of_pos hX_pos]
          refine Real.exp_le_exp.mpr ?_
          have : Real.log (X : ℝ) * (-γ) = ((c / c_mid) * Real.log (X : ℝ)) * (-(ε_mid / 4)) := by
            dsimp only [γ]; ring
          rw [this]
          nlinarith [hlog_ge, hεmid_pos]
        have hcongr : probOddIcc (X / 2 ^ v) (fun N => P_ev (stripTwos (2 ^ v * N))) =
            probOddIcc (X / 2 ^ v) P_ev := by
          refine probOddIcc_congr_lclt fun N hN => ?_
          have hOdd : Odd N := (Finset.mem_filter.mp hN).2
          rw [stripTwos_two_pow_mul_odd_lclt hOdd v]
        have hmono : probOddIcc (X / 2 ^ v) P_ev ≤
            probOddIcc (X / 2 ^ v) (fun N => ∃ j ≤ m,
              ((X / 2 ^ v : ℕ) : ℝ) ^ (-(ε_mid / 4)) <
                Real.log (syracuseIter j N : ℝ) -
                  (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)) := by
          refine probOddIcc_mono (X / 2 ^ v) fun N _ hP => ⟨m, le_refl m, lt_of_le_of_lt hthr hP⟩
        have hlin := hodd_lin hY2 hm_Y
        rw [Nat.cast_ofNat] at hlin
        rw [sub_zero, abs_of_nonneg (by unfold probOddIcc; positivity), hcongr]
        exact le_trans hmono (le_trans hlin (by
          dsimp only [ε_sl]
          have := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hKodd_pos)
          linarith only [this]))
    have hsum_zero : (∑ v ∈ Finset.range K, (0 : ℝ) / (2 : ℝ) ^ (v + 1)) = 0 := by simp
    rw [hsum_zero, sub_zero] at hslice
    have hprob_nn : 0 ≤ probIcc X (fun n => P_ev (stripTwos n)) := by
      unfold probIcc; positivity
    rw [abs_of_nonneg hprob_nn] at hslice
    have hKbig_le : K_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
        max K_big K_small * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    dsimp only [K_big, ε_sl] at hKbig_le hslice
    have hlog_pos_rpow : 0 < (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))
    linarith only [hslice, h2K_le, hKX_le, hKbig_le, hlog_pos_rpow]

/-- Lifted minimum Syracuse orbit bound across ALL `[1, X]` via `2`-adic slices. -/
private lemma probIcc_min_orbit_ge_lclt {c' : ℝ}
    (hc0 : 0 < c') (hclt : c' < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ γ K : ℝ, 0 < γ ∧ 0 < K ∧
      ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c' * Real.log (X : ℝ)⌋₊ →
        probIcc X (fun n => ∃ j ≤ m, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ) ≤
          K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c_mid : ℝ := (c' + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hcmid_gt : c' < c_mid := by dsimp only [c_mid]; linarith
  have hcmid_pos : 0 < c_mid := lt_trans hc0 hcmid_gt
  have hcmid_lt : c_mid < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c_mid]; linarith
  set ε_mid : ℝ := 1 - c_mid * Real.log (4 / 3 : ℝ)
  have hεmid_pos : 0 < ε_mid := by
    dsimp only [ε_mid]; have := (lt_div_iff₀ hlog43_pos).mp hcmid_lt; linarith
  set γ : ℝ := (c' / c_mid) * (ε_mid / 3)
  have hγ_pos : 0 < γ := by positivity
  obtain ⟨K_odd, hKodd_pos, hodd_min⟩ := probOddIcc_min_orbit_ge 2 (by norm_num) hcmid_pos hcmid_lt
  obtain ⟨X₀, hX0_ge2, hsl⟩ := exists_twoVal_slice_params hc0 hcmid_gt
  set K_big : ℝ := K_odd * (c_mid / c') ^ 2 + 3
  set K_small : ℝ := (Real.log (X₀ : ℝ)) ^ 2 + 1
  refine ⟨γ, max K_big K_small, hγ_pos, lt_of_lt_of_le (by positivity : 0 < K_big) (le_max_left _ _), ?_⟩
  intro X m hX hm
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hX_sm : X < X₀
  · have hp1 : probIcc X (fun n => ∃ j ≤ m, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ) ≤ 1 := by
      unfold probIcc
      rw [div_le_one (by exact_mod_cast (show 0 < X by omega))]
      refine Nat.cast_le.mpr ?_
      calc (@Finset.filter ℕ (fun n => ∃ j ≤ m, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)
              (Classical.decPred _) (Finset.Icc 1 X)).card
          ≤ (Finset.Icc 1 X).card :=
            Finset.card_le_card (@Finset.filter_subset ℕ _ (Classical.decPred _) (Finset.Icc 1 X))
        _ = X := by rw [Nat.card_Icc]; omega
    have hlog_le : Real.log (X : ℝ) ≤ Real.log (X₀ : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast le_of_lt hX_sm)
    have hsq_le : (Real.log (X : ℝ)) ^ 2 ≤ K_small := by
      dsimp only [K_small]
      have := pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le 2
      linarith
    have hone_le : (1 : ℝ) ≤ K_small * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (le_of_lt hlogX_pos), Real.rpow_two, ← div_eq_mul_inv,
        le_div_iff₀ (sq_pos_of_pos hlogX_pos), one_mul]
      exact hsq_le
    exact le_trans hp1 (le_trans hone_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))))
  · push Not at hX_sm
    obtain ⟨K, h2K_le, hKX_le, hsl_v⟩ := hsl X hX_sm
    set P_ev : ℕ → Prop := fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < (X : ℝ) ^ γ
    set ε_sl : ℝ := K_odd * (c_mid / c') ^ 2 * (Real.log (X : ℝ)) ^ (-(2 : ℝ))
    have hεsl_nn : 0 ≤ ε_sl := by positivity
    have hslice := probIcc_approx_of_twoVal_slices (show 1 ≤ X by omega)
      (fun n => P_ev (stripTwos n)) (fun _ => 0) (K := K) hεsl_nn
      (fun _ _ => le_refl 0) (fun _ _ => zero_le_one) fun v hv => by
        obtain ⟨hY2, hlog_ge, hrpow_le⟩ := hsl_v v hv
        have hY_pos : (0 : ℝ) < ((X / 2 ^ v : ℕ) : ℝ) := by exact_mod_cast (show 0 < X / 2 ^ v by omega)
        have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
        have hm_Y : m ≤ ⌊c_mid * Real.log ((X / 2 ^ v : ℕ) : ℝ)⌋₊ := by
          refine Nat.le_floor ?_
          have hmR : (m : ℝ) ≤ c' * Real.log (X : ℝ) :=
            le_trans (by exact_mod_cast hm) (Nat.floor_le (by positivity))
          have hmul : c' * Real.log (X : ℝ) ≤ c_mid * Real.log ((X / 2 ^ v : ℕ) : ℝ) := by
            have := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt hcmid_pos)
            have heq : c_mid * ((c' / c_mid) * Real.log (X : ℝ)) = c' * Real.log (X : ℝ) := by
              field_simp [ne_of_gt hcmid_pos]
            linarith
          exact le_trans hmR hmul
        have hthr : (X : ℝ) ^ γ ≤ ((X / 2 ^ v : ℕ) : ℝ) ^ (ε_mid / 3) := by
          rw [Real.rpow_def_of_pos hY_pos, Real.rpow_def_of_pos hX_pos]
          refine Real.exp_le_exp.mpr ?_
          have : Real.log (X : ℝ) * γ = ((c' / c_mid) * Real.log (X : ℝ)) * (ε_mid / 3) := by
            dsimp only [γ]; ring
          rw [this]
          nlinarith [hlog_ge, hεmid_pos]
        have hcongr : probOddIcc (X / 2 ^ v) (fun N => P_ev (stripTwos (2 ^ v * N))) =
            probOddIcc (X / 2 ^ v) P_ev := by
          refine probOddIcc_congr_lclt fun N hN => ?_
          have hOdd : Odd N := (Finset.mem_filter.mp hN).2
          rw [stripTwos_two_pow_mul_odd_lclt hOdd v]
        have hmono : probOddIcc (X / 2 ^ v) P_ev ≤
            probOddIcc (X / 2 ^ v)
              (fun N => ∃ j ≤ m, (syracuseIter j N : ℝ) < ((X / 2 ^ v : ℕ) : ℝ) ^ (ε_mid / 3)) := by
          refine probOddIcc_mono (X / 2 ^ v) fun N _ ⟨j, hj, hlt⟩ => ⟨j, hj, lt_of_lt_of_le hlt hthr⟩
        have hmin := hodd_min hY2 hm_Y
        rw [Nat.cast_ofNat] at hmin
        rw [sub_zero, abs_of_nonneg (by unfold probOddIcc; positivity), hcongr]
        exact le_trans hmono (le_trans hmin (by
          dsimp only [ε_sl]
          have := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hKodd_pos)
          linarith only [this]))
    have hsum_zero : (∑ v ∈ Finset.range K, (0 : ℝ) / (2 : ℝ) ^ (v + 1)) = 0 := by simp
    rw [hsum_zero, sub_zero] at hslice
    have hprob_nn : 0 ≤ probIcc X (fun n => P_ev (stripTwos n)) := by
      unfold probIcc; positivity
    rw [abs_of_nonneg hprob_nn] at hslice
    have hKbig_le : K_big * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) ≤
        max K_big K_small * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _)
        (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
    dsimp only [K_big, ε_sl] at hKbig_le hslice
    have hlog_pos_rpow : 0 < (Real.log (X : ℝ)) ^ (-(2 : ℝ)) :=
      Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))
    linarith only [hslice, h2K_le, hKX_le, hKbig_le, hlog_pos_rpow]

/-- Helper: `(c' * log X) / (3 * X^γ) → 0` for any `γ > 0`. -/
private lemma eventually_log_div_rpow_lt {c' γ δ : ℝ} (hc' : 0 < c') (hγ : 0 < γ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (c' * Real.log (X : ℝ)) / (3 * (X : ℝ) ^ γ) < δ := by
  have hlo : (fun x : ℝ => Real.log x) =o[Filter.atTop] (fun x : ℝ => x ^ γ) :=
    isLittleO_log_rpow_atTop hγ
  have hevR : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ (δ * 3 / (2 * c')) * ‖x ^ γ‖ :=
    hlo.bound (by positivity : 0 < δ * 3 / (2 * c'))
  have hevN := tendsto_natCast_atTop_atTop.eventually hevR
  filter_upwards [hevN, Filter.eventually_ge_atTop (2 : ℕ)] with X hX hX2
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hrpow_pos : 0 < (X : ℝ) ^ γ := Real.rpow_pos_of_pos hX_pos γ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlog_pos, abs_of_pos hrpow_pos] at hX
  rw [div_lt_iff₀ (by positivity : 0 < 3 * (X : ℝ) ^ γ)]
  have hmul : c' * Real.log (X : ℝ) ≤ (δ / 2) * (3 * (X : ℝ) ^ γ) := by
    have := mul_le_mul_of_nonneg_left hX (le_of_lt hc')
    have heq : c' * (δ * 3 / (2 * c') * (X : ℝ) ^ γ) = (δ / 2) * (3 * (X : ℝ) ^ γ) := by
      field_simp [ne_of_gt hc']
    linarith
  nlinarith

/-- **Stone `O(1)`-Window Local Limit Law for Syracuse on `oddIcc X`**
(`stone_local_limit_syracuse_odd_Icc`, `4.82×` past Terras):
for EVERY `0 < c < 1 / log(4/3)`, EVERY window width `h ≥ 1`, EVERY `z ∈ ℝ`, and EVERY fixed
lattice phase `θ ∈ [0, 1)`, setting `k_X := ⌊c * log X⌋₊`,
`M_X := ⌊2 * k_X - z * √(2 * k_X)⌋₊`, and `u_X := k_X * log 3 - (M_X + θ) * log 2`,
we have unconditionally:
`√(4 π k_X) * probOddIcc X (fun N => u_X < log(S^{k_X} N / N) ≤ u_X + h * log 2) → h * exp(-z^2 / 2)`! -/
theorem stone_local_limit_syracuse_odd_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {h : ℕ} (hh : 1 ≤ h) (z : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Filter.Tendsto
      (fun X : ℕ =>
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
        let u := (k : ℝ) * Real.log 3 - ((M : ℝ) + θ) * Real.log 2
        Real.sqrt (4 * Real.pi * (k : ℝ)) *
          probOddIcc X (fun N =>
            u < Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) ∧
            Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) ≤ u + (h : ℝ) * Real.log 2))
      Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2)))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set ε : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := (lt_div_iff₀ hlog43_pos).mp hclt; linarith
  obtain ⟨C_syr, K_tv, _, _, hloc⟩ := syracuse_local_clt_odd_Icc hc0 hclt
  obtain ⟨K_lin, _, hlin⟩ := probOddIcc_log_orbit_approx 2 (by norm_num) hc0 hclt
  obtain ⟨hM_ev, hanch⟩ := tendsto_stone_anchor hc0 (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (-z) h 1
  have hthr_ev : ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ) ^ (-(ε / 4)) < (1 - θ) * Real.log 2 := by
    have ht0 : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-(ε / 4))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : 0 < ε / 4)).comp tendsto_natCast_atTop_atTop
    exact ht0.eventually (gt_mem_nhds (by nlinarith))
  have hM_eq : ∀ X : ℕ,
      ⌊(2 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
          (-z) * Real.sqrt (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊ =
        ⌊(2 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) -
          z * Real.sqrt (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊ := by
    intro X; congr 1; ring
  have hcore := stone_window_tendsto_engine (c := c) (μ := 2) (v := 2) (z := z) (z' := -z)
    (C_clt := C_syr) (K_clt := K_tv) (K_bad := K_lin)
    hc0 (by norm_num) (by ring) h
    (fun X => probOddIcc X)
    (fun X N =>
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
      let u := (k : ℝ) * Real.log 3 - ((M : ℝ) + θ) * Real.log 2
      u < Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) ∧
        Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) ≤ u + (h : ℝ) * Real.log 2)
    (fun X N => (syracuseVals ⌊c * Real.log (X : ℝ)⌋₊ N).sum)
    (fun X =>
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
      M - h + 1)
    (by
      filter_upwards [eventually_floor_c_log_ge hc0, hM_ev, hthr_ev] with X ⟨hX2, hk1, _⟩ hMge hthr
      set k := ⌊c * Real.log (X : ℝ)⌋₊
      set M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
      have hM_ge_h : h ≤ M := by
        dsimp only [M, k]; have := hMge; rw [hM_eq X] at this; omega
      rw [← probOddIcc_exists_range_eq_sum X (M - h + 1) h (fun N => (syracuseVals k N).sum)]
      set Bad : ℕ → Prop := fun N =>
        ∃ j ≤ k, (X : ℝ) ^ (-(ε / 4)) <
          Real.log (syracuseIter j N : ℝ) -
            (Real.log (N : ℝ) + (j : ℝ) * Real.log 3 - ((syracuseVals j N).sum : ℝ) * Real.log 2)
      have hbad := hlin hX2 (le_refl k)
      rw [Nat.cast_ofNat] at hbad
      refine le_trans (probOddIcc_abs_sub_le_of_iff_compl X (Bad := Bad) fun N hN hnb => ?_) hbad
      dsimp only
      have hOdd : Odd N := (Finset.mem_filter.mp hN).2
      have hoddN : N % 2 = 1 := Nat.odd_iff.mp hOdd
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hS_pos : (0 : ℝ) < (syracuseIter k N : ℝ) :=
        Nat.cast_pos.mpr (syracuseIter_pos_lclt hoddN k)
      have hlog_div : Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) =
          (k : ℝ) * Real.log 3 - ((syracuseVals k N).sum : ℝ) * Real.log 2 +
            ∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ))) := by
        rw [Real.log_div (ne_of_gt hS_pos) (ne_of_gt hN_pos), log_syracuseIter_eq hOdd]
        ring
      have hη_le : (∑ j ∈ Finset.range k, Real.log (1 + 1 / (3 * (syracuseIter j N : ℝ)))) ≤
          (X : ℝ) ^ (-(ε / 4)) := by
        by_contra hgt
        push Not at hgt
        apply hnb
        dsimp only [Bad]
        refine ⟨k, le_refl k, ?_⟩
        rw [log_syracuseIter_eq hOdd]
        linarith
      have hη_pos := syracuse_rem_pos hk1 hoddN
      rw [hlog_div]
      exact stone_window_decreasing_iff hlog2_pos hθ0 hh hM_ge_h hη_pos
        (lt_of_le_of_lt hη_le hthr))
    (by
      filter_upwards [eventually_floor_c_log_ge hc0] with X ⟨hX2, hk1, _⟩
      refine ⟨hk1, fun m => ?_⟩
      have h1 := hloc hX2 hk1 (le_refl _) m
      have h41 : 2 * Real.pi * 2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
          4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by ring
      have h42 : 2 * (2 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
          4 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by ring
      rw [h41, h42]
      exact h1)
    (by
      intro j _
      exact (hanch j).congr fun X => by rw [hM_eq X])
  exact hcore.congr fun X => by
    dsimp only
    rw [show 2 * Real.pi * 2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
      4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) by ring]

/-- **Stone `O(1)`-Window Local Limit Law for Syracuse on ALL `[1, X]`**
(`stone_local_limit_syracuse_Icc`, `4.82×` past Terras):
same microscopic `O(1)`-width `(u_X, u_X + h * log 2]` local limit law lifted across ALL positive
integers `n ∈ [1, X]` (`stripTwos n`). -/
theorem stone_local_limit_syracuse_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 1 / Real.log (4 / 3 : ℝ))
    {h : ℕ} (hh : 1 ≤ h) (z : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Filter.Tendsto
      (fun X : ℕ =>
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
        let u := (k : ℝ) * Real.log 3 - ((M : ℝ) + θ) * Real.log 2
        Real.sqrt (4 * Real.pi * (k : ℝ)) *
          probIcc X (fun n =>
            u < Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) ∧
            Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) ≤
              u + (h : ℝ) * Real.log 2))
      Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2)))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C_syr, K_tv, _, _, hloc⟩ := syracuse_local_clt_Icc hc0 hclt
  obtain ⟨γ, K_lin, hγ_pos, _, hlin⟩ := probIcc_log_orbit_approx_lclt hc0 hclt
  obtain ⟨hM_ev, hanch⟩ := tendsto_stone_anchor hc0 (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 2) (-z) h 1
  have hthr_ev : ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ) ^ (-γ) < (1 - θ) * Real.log 2 := by
    have ht0 : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-γ)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
    exact ht0.eventually (gt_mem_nhds (by nlinarith))
  have hM_eq : ∀ X : ℕ,
      ⌊(2 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
          (-z) * Real.sqrt (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊ =
        ⌊(2 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) -
          z * Real.sqrt (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊ := by
    intro X; congr 1; ring
  have hcore := stone_window_tendsto_engine (c := c) (μ := 2) (v := 2) (z := z) (z' := -z)
    (C_clt := C_syr) (K_clt := K_tv) (K_bad := K_lin)
    hc0 (by norm_num) (by ring) h
    (fun X => probIcc X)
    (fun X n =>
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
      let u := (k : ℝ) * Real.log 3 - ((M : ℝ) + θ) * Real.log 2
      u < Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) ∧
        Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) ≤
          u + (h : ℝ) * Real.log 2)
    (fun X n => (syracuseVals ⌊c * Real.log (X : ℝ)⌋₊ (stripTwos n)).sum)
    (fun X =>
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
      M - h + 1)
    (by
      filter_upwards [eventually_floor_c_log_ge hc0, hM_ev, hthr_ev] with X ⟨hX2, hk1, _⟩ hMge hthr
      set k := ⌊c * Real.log (X : ℝ)⌋₊
      set M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
      have hM_ge_h : h ≤ M := by
        dsimp only [M, k]; have := hMge; rw [hM_eq X] at this; omega
      rw [← probIcc_exists_range_eq_sum X (M - h + 1) h
        (fun n => (syracuseVals k (stripTwos n)).sum)]
      set Bad : ℕ → Prop := fun n =>
        (X : ℝ) ^ (-γ) <
          Real.log (syracuseIter k (stripTwos n) : ℝ) -
            (Real.log (stripTwos n : ℝ) + (k : ℝ) * Real.log 3 -
              ((syracuseVals k (stripTwos n)).sum : ℝ) * Real.log 2)
      refine le_trans (probIcc_abs_sub_le_of_iff_compl X (Bad := Bad) fun n hn hnb => ?_)
        (hlin hX2 (le_refl k))
      dsimp only
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hoddN : stripTwos n % 2 = 1 := stripTwos_mod_two hn1
      have hOdd : Odd (stripTwos n) := Nat.odd_iff.mpr hoddN
      have hN_pos : (0 : ℝ) < (stripTwos n : ℝ) := by exact_mod_cast (show 0 < stripTwos n by omega)
      have hS_pos : (0 : ℝ) < (syracuseIter k (stripTwos n) : ℝ) :=
        Nat.cast_pos.mpr (syracuseIter_pos_lclt hoddN k)
      have hlog_div : Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) =
          (k : ℝ) * Real.log 3 - ((syracuseVals k (stripTwos n)).sum : ℝ) * Real.log 2 +
            ∑ j ∈ Finset.range k,
              Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) := by
        rw [Real.log_div (ne_of_gt hS_pos) (ne_of_gt hN_pos), log_syracuseIter_eq hOdd]
        ring
      have hη_le : (∑ j ∈ Finset.range k,
          Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ)))) ≤ (X : ℝ) ^ (-γ) := by
        by_contra hgt
        push Not at hgt
        apply hnb
        dsimp only [Bad]
        rw [log_syracuseIter_eq hOdd]
        linarith
      have hη_pos := syracuse_rem_pos hk1 hoddN
      rw [hlog_div]
      exact stone_window_decreasing_iff hlog2_pos hθ0 hh hM_ge_h hη_pos
        (lt_of_le_of_lt hη_le hthr))
    (by
      filter_upwards [eventually_floor_c_log_ge hc0] with X ⟨hX2, hk1, _⟩
      refine ⟨hk1, fun m => ?_⟩
      have h1 := hloc hX2 hk1 (le_refl _) m
      have h41 : 2 * Real.pi * 2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
          4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by ring
      have h42 : 2 * (2 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
          4 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by ring
      rw [h41, h42]
      exact h1)
    (by
      intro j _
      exact (hanch j).congr fun X => by rw [hM_eq X])
  exact hcore.congr fun X => by
    dsimp only
    rw [show 2 * Real.pi * 2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
      4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) by ring]

/-- Upper-tail probability bound `probIcc X {m_max < compOddCount k_X n} ≤ K * (log X)^(-2)`
for `c / 2 < c' < 1 / log(4/3)`. -/
private lemma probIcc_compOddCount_gt_tail {c c' : ℝ}
    (hc0 : 0 < c) (hc'_gt : c / 2 < c') (hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in Filter.atTop,
      probIcc X (fun n => ⌊c' * Real.log (X : ℝ)⌋₊ < compOddCount ⌊c * Real.log (X : ℝ)⌋₊ n) ≤
        K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hc'_pos : 0 < c' := by linarith
  obtain ⟨K_all, hKall_pos, hall_tv⟩ := tv_fixed_horizon_Icc 2 (by norm_num) hc'_pos hc'_lt
  set α : ℝ := (c / c' + 2) / 2
  have hcc'_lt2 : c / c' < 2 := (div_lt_iff₀ hc'_pos).mpr (by linarith)
  have hα_gt : c / c' < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := lt_trans (div_pos hc0 hc'_pos) hα_gt
  have hα_lt2 : α < 2 := by dsimp only [α]; linarith
  set γ_e : ℝ := ((2 - α) / 4) ^ 2 * (c' / 2)
  have hγe_pos : 0 < γ_e := by positivity
  refine ⟨K_all + 2 / γ_e ^ 2, by positivity, ?_⟩
  have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap : 0 < α * c' - c := by
    have : c < α * c' := (div_lt_iff₀ hc'_pos).mp hα_gt
    linarith
  filter_upwards [eventually_floor_c_log_ge hc'_pos,
    hlog_top.eventually_ge_atTop (α / (α * c' - c))] with X ⟨hX2, hm1, hmge⟩ hlog_ge
  set k := ⌊c * Real.log (X : ℝ)⌋₊
  set m_max := ⌊c' * Real.log (X : ℝ)⌋₊
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hmono : probIcc X (fun n => m_max < compOddCount k n) ≤
      probIcc X (fun n => (syracuseVals m_max (stripTwos n)).sum < k) := by
    refine probIcc_mono X fun n hn hgt => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hge : m_max + 1 ≤ compOddCount k (2 ^ twoVal n * stripTwos n) := by
      rw [twoVal_mul_stripTwos]; omega
    have hlt := (compOddCount_ge_iff (stripTwos_mod_two hn1) (twoVal n) k m_max).mp hge
    omega
  have htv := hall_tv hX2 (le_refl m_max) (fun S => S < k)
  rw [Nat.cast_ofNat] at htv
  have hk_le_α : (k : ℝ) ≤ α * (m_max : ℝ) := by
    have hk_le : (k : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
    have hm_gt : c' * Real.log (X : ℝ) - 1 < (m_max : ℝ) := by
      have := Nat.lt_floor_add_one (c' * Real.log (X : ℝ)); linarith
    have h1 : α ≤ (α * c' - c) * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hgap).mp hlog_ge; linarith
    nlinarith
  have hexp := syrSumLaw_lower_tail_exp hα_pos hα_lt2 hm1 hk_le_α
  have hdecay : Real.exp (-(((2 - α) / 4) ^ 2 * (m_max : ℝ))) ≤
      (2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
    have harg : γ_e * Real.log (X : ℝ) ≤ ((2 - α) / 4) ^ 2 * (m_max : ℝ) := by
      dsimp only [γ_e]
      have := mul_le_mul_of_nonneg_left hmge (sq_nonneg ((2 - α) / 4))
      linarith only [this]
    exact le_trans (Real.exp_le_exp.mpr (neg_le_neg harg))
      (exp_neg_mul_le_rpow_neg_two hγe_pos hlogX_pos)
  have hle := (abs_le.mp htv).2
  have hadd : K_all * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
      (2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
      (K_all + 2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
  linarith only [hmono, hle, hexp, hdecay, hadd]

/-- **Stone `O(1)`-Window Local Limit Law for Compressed Collatz `T^k` on ALL `[1, X]`**
(`stone_local_limit_compressed_Icc`, `4.82×` past Terras):
for EVERY `0 < c < 2 / log(4/3)`, EVERY window width `h ≥ 1`, EVERY `z ∈ ℝ`, and EVERY fixed
lattice phase `θ ∈ [0, 1)`, setting `k_X := ⌊c * log X⌋₊`,
`M_X := ⌊k_X / 2 + z * √k_X / 2⌋₊`, and `u_X := (M_X + θ) * log 3 - k_X * log 2`,
we have unconditionally:
`√(π k_X / 2) * probIcc X (fun n => u_X < log(T^{k_X} n / n) ≤ u_X + h * log 3) → h * exp(-z^2 / 2)`! -/
theorem stone_local_limit_compressed_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ))
    {h : ℕ} (hh : 1 ≤ h) (z : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Filter.Tendsto
      (fun X : ℕ =>
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        let M := ⌊(k : ℝ) / 2 + z * Real.sqrt (k : ℝ) / 2⌋₊
        let u := ((M : ℝ) + θ) * Real.log 3 - (k : ℝ) * Real.log 2
        Real.sqrt (Real.pi * (k : ℝ) / 2) *
          probIcc X (fun n =>
            u < Real.log ((compIter k n : ℝ) / (n : ℝ)) ∧
            Real.log ((compIter k n : ℝ) / (n : ℝ)) ≤ u + (h : ℝ) * Real.log 3))
      Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2)))) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c' : ℝ := (c / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc2_lt : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
    rw [lt_div_iff₀ hlog43_pos] at hclt; rw [div_lt_div_iff₀ (by norm_num) hlog43_pos]; linarith
  have hc'_gt : c / 2 < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := by linarith
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  obtain ⟨C_comp, K_tv, _, _, hloc⟩ := compressed_local_clt_Icc hc0 hclt
  obtain ⟨K_tail, _, htail_ev⟩ := probIcc_compOddCount_gt_tail hc0 hc'_gt hc'_lt
  obtain ⟨γ, K_min, hγ_pos, _, hmin⟩ := probIcc_min_orbit_ge_lclt hc'_pos hc'_lt
  set s_add : ℕ := if θ = 0 then 0 else 1
  obtain ⟨hM_ev, hanch⟩ := tendsto_stone_anchor hc0 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 4) z 0 s_add
  set δ_θ : ℝ := if θ = 0 then Real.log 3 else θ * Real.log 3
  have hδθ_pos : 0 < δ_θ := by
    dsimp only [δ_θ]
    by_cases hθz : θ = 0
    · simp only [hθz, ↓reduceIte]; exact hlog3_pos
    · simp only [hθz, ↓reduceIte]
      exact mul_pos (lt_of_le_of_ne hθ0 (Ne.symm hθz)) hlog3_pos
  have hthr_ev := eventually_log_div_rpow_lt hc'_pos hγ_pos hδθ_pos
  have hM_eq : ∀ X : ℕ,
      ⌊(1 / 2 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
          z * Real.sqrt ((1 / 4 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊ =
        ⌊(⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 2 + z * Real.sqrt (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 2⌋₊ := by
    intro X
    congr 1
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hcore := stone_window_tendsto_engine (c := c) (μ := 1 / 2) (v := 1 / 4) (z := z) (z' := z)
    (C_clt := C_comp) (K_clt := K_tv) (K_bad := K_tail + K_min)
    hc0 (by norm_num) rfl h
    (fun X => probIcc X)
    (fun X n =>
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      let M := ⌊(k : ℝ) / 2 + z * Real.sqrt (k : ℝ) / 2⌋₊
      let u := ((M : ℝ) + θ) * Real.log 3 - (k : ℝ) * Real.log 2
      u < Real.log ((compIter k n : ℝ) / (n : ℝ)) ∧
        Real.log ((compIter k n : ℝ) / (n : ℝ)) ≤ u + (h : ℝ) * Real.log 3)
    (fun X n => compOddCount ⌊c * Real.log (X : ℝ)⌋₊ n)
    (fun X =>
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      let M := ⌊(k : ℝ) / 2 + z * Real.sqrt (k : ℝ) / 2⌋₊
      if θ = 0 then M else M + 1)
    (by
      filter_upwards [eventually_floor_c_log_ge hc0, hM_ev, htail_ev, hthr_ev] with
        X ⟨hX2, _, _⟩ hMge htail hthr
      set k := ⌊c * Real.log (X : ℝ)⌋₊
      set m_max := ⌊c' * Real.log (X : ℝ)⌋₊
      set M := ⌊(k : ℝ) / 2 + z * Real.sqrt (k : ℝ) / 2⌋₊
      have hM1 : 1 ≤ M := by dsimp only [M, k]; have := hMge; rw [hM_eq X] at this; omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      rw [← probIcc_exists_range_eq_sum X (if θ = 0 then M else M + 1) h (fun n => compOddCount k n)]
      set Bad : ℕ → Prop := fun n =>
        m_max < compOddCount k n ∨ ∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ
      have hbad_le : probIcc X Bad ≤ (K_tail + K_min) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        have hor := probIcc_or_le X (fun n => m_max < compOddCount k n)
          (fun n => ∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)
        have hmin_bd := hmin hX2 (le_refl m_max)
        have hadd : K_tail * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
            K_min * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
            (K_tail + K_min) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
        linarith only [hor, htail, hmin_bd, hadd]
      refine le_trans (probIcc_abs_sub_le_of_iff_compl X (Bad := Bad) fun n hn hnb => ?_) hbad_le
      dsimp only
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hoddN : stripTwos n % 2 = 1 := stripTwos_mod_two hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hT_pos : (0 : ℝ) < (compIter k n : ℝ) :=
        Nat.cast_pos.mpr (compIter_pos_lclt (show 0 < n by omega) k)
      have hm_le : compOddCount k n ≤ m_max := by
        by_contra hgt; push Not at hgt; exact hnb (Or.inl hgt)
      have hmin_ge : ∀ j ≤ m_max, (X : ℝ) ^ γ ≤ (syracuseIter j (stripTwos n) : ℝ) := by
        intro j hj
        by_contra hlt; push Not at hlt; exact hnb (Or.inr ⟨j, hj, hlt⟩)
      have hlog_div : Real.log ((compIter k n : ℝ) / (n : ℝ)) =
          (compOddCount k n : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2 +
            ∑ j ∈ Finset.range (compOddCount k n),
              Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) := by
        rw [Real.log_div (ne_of_gt hT_pos) (ne_of_gt hn_pos), log_compIter_eq hn1]
        ring
      rw [hlog_div]
      refine stone_window_increasing_iff hlog3_pos hθ0 hθ1 hh hM1
        (fun hm0 => by simp [hm0])
        (fun hm1 => ?_)
      refine ⟨syracuse_rem_pos hm1 hoddN, ?_⟩
      have hrem_le := syracuse_rem_le (m := compOddCount k n) (Real.rpow_pos_of_pos hX_pos γ) hoddN
        (fun j hj => hmin_ge j (by omega))
      have hmR_le : (compOddCount k n : ℝ) ≤ c' * Real.log (X : ℝ) :=
        le_trans (by exact_mod_cast hm_le) (Nat.floor_le (by positivity))
      have hdiv_le : (compOddCount k n : ℝ) / (3 * (X : ℝ) ^ γ) ≤
          (c' * Real.log (X : ℝ)) / (3 * (X : ℝ) ^ γ) :=
        div_le_div_of_nonneg_right hmR_le (by positivity)
      exact lt_of_le_of_lt (le_trans hrem_le hdiv_le) hthr)
    (by
      filter_upwards [eventually_floor_c_log_ge hc0] with X ⟨hX2, hk1, _⟩
      refine ⟨hk1, fun m => ?_⟩
      have h1 := hloc hX2 hk1 (le_refl _) m
      have hpi : 2 * Real.pi * (1 / 4 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
          Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 2 := by ring
      have hexp_eq :
          ((m : ℝ) - (1 / 2 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ^ 2 /
            (2 * (1 / 4 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) =
          (2 * (m : ℝ) - (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ^ 2 /
            (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) := by
        have hk_pos : (0 : ℝ) < (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk1
        field_simp [ne_of_gt hk_pos]; ring
      rw [hpi, hexp_eq]
      exact h1)
    (by
      intro j _
      exact (hanch j).congr fun X => by
        rw [hM_eq X]
        dsimp only [s_add]
        by_cases hθz : θ = 0 <;> simp [hθz])
  exact hcore.congr fun X => by
    dsimp only
    rw [show 2 * Real.pi * (1 / 4 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
      Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 2 by ring]

/-- Upper-tail probability bound `probIcc X {m_max < stdOddCount k_X n} ≤ K * (log X)^(-2)`
for `c / 3 < c' < 1 / log(4/3)`. -/
private lemma probIcc_stdOddCount_gt_tail {c c' : ℝ}
    (hc0 : 0 < c) (hc'_gt : c / 3 < c') (hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in Filter.atTop,
      probIcc X (fun n => ⌊c' * Real.log (X : ℝ)⌋₊ < stdOddCount ⌊c * Real.log (X : ℝ)⌋₊ n) ≤
        K * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
  have hc'_pos : 0 < c' := by linarith
  obtain ⟨K_all, hKall_pos, hall_tv⟩ := tv_fixed_horizon_Icc 2 (by norm_num) hc'_pos hc'_lt
  set α : ℝ := (c / c' - 1 + 2) / 2
  have hcc'_lt3 : c / c' < 3 := (div_lt_iff₀ hc'_pos).mpr (by linarith)
  have hα_gt : c / c' - 1 < α := by dsimp only [α]; linarith
  have hα_pos : 0 < α := by dsimp only [α]; have := div_pos hc0 hc'_pos; linarith
  have hα_lt2 : α < 2 := by dsimp only [α]; linarith
  set γ_e : ℝ := ((2 - α) / 4) ^ 2 * (c' / 2)
  have hγe_pos : 0 < γ_e := by positivity
  refine ⟨K_all + 2 / γ_e ^ 2, by positivity, ?_⟩
  have hlog_top : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap : 0 < (α + 1) * c' - c := by
    have : c / c' < α + 1 := by linarith
    have := (div_lt_iff₀ hc'_pos).mp this
    linarith
  filter_upwards [eventually_floor_c_log_ge hc'_pos,
    hlog_top.eventually_ge_atTop ((α + 1) / ((α + 1) * c' - c))] with X ⟨hX2, hm1, hmge⟩ hlog_ge
  set k := ⌊c * Real.log (X : ℝ)⌋₊
  set m_max := ⌊c' * Real.log (X : ℝ)⌋₊
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hkm : k ≤ m_max
  · have hz : probIcc X (fun n => m_max < stdOddCount k n) = 0 := by
      refine probIcc_eq_zero_lclt fun n _ => ?_
      have hle := stdOddCount_add_stdEvenCount k n
      omega
    rw [hz]
    exact mul_nonneg (by positivity) (le_of_lt (Real.rpow_pos_of_pos hlogX_pos (-(2 : ℝ))))
  · have hmono : probIcc X (fun n => m_max < stdOddCount k n) ≤
        probIcc X (fun n => (syracuseVals m_max (stripTwos n)).sum < k - m_max) := by
      refine probIcc_mono X fun n hn hgt => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hge : m_max + 1 ≤ stdOddCount k (2 ^ twoVal n * stripTwos n) := by
        rw [twoVal_mul_stripTwos]; omega
      have hlt := (stdOddCount_ge_iff (stripTwos_mod_two hn1) (twoVal n) k m_max).mp hge
      omega
    have htv := hall_tv hX2 (le_refl m_max) (fun S => S < k - m_max)
    rw [Nat.cast_ofNat] at htv
    have hk_le_α : ((k - m_max : ℕ) : ℝ) ≤ α * (m_max : ℝ) := by
      rw [Nat.cast_sub (by omega : m_max ≤ k)]
      have hk_le : (k : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
      have hm_gt : c' * Real.log (X : ℝ) - 1 < (m_max : ℝ) := by
        have := Nat.lt_floor_add_one (c' * Real.log (X : ℝ)); linarith
      have h1 : α + 1 ≤ ((α + 1) * c' - c) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hgap).mp hlog_ge; linarith
      nlinarith
    have hexp := syrSumLaw_lower_tail_exp hα_pos hα_lt2 hm1 hk_le_α
    have hdecay : Real.exp (-(((2 - α) / 4) ^ 2 * (m_max : ℝ))) ≤
        (2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
      have harg : γ_e * Real.log (X : ℝ) ≤ ((2 - α) / 4) ^ 2 * (m_max : ℝ) := by
        dsimp only [γ_e]
        have := mul_le_mul_of_nonneg_left hmge (sq_nonneg ((2 - α) / 4))
        linarith only [this]
      exact le_trans (Real.exp_le_exp.mpr (neg_le_neg harg))
        (exp_neg_mul_le_rpow_neg_two hγe_pos hlogX_pos)
    have hle := (abs_le.mp htv).2
    have hadd : K_all * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
        (2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
        (K_all + 2 / γ_e ^ 2) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
    linarith only [hmono, hle, hexp, hdecay, hadd]

/-- **Stone `O(1)`-Window Local Limit Law for Standard Collatz `C^k` on ALL `[1, X]`**
(`stone_local_limit_standard_Icc`, `4.82×` past Terras):
for EVERY `0 < c < 3 / log(4/3)`, EVERY window width `h ≥ 1`, EVERY `z ∈ ℝ`, and EVERY fixed
lattice phase `θ ∈ [0, 1)`, setting `k_X := ⌊c * log X⌋₊`,
`M_X := ⌊k_X / 3 + z * √(2 * k_X / 27)⌋₊`, and `u_X := (M_X + θ) * log 6 - k_X * log 2`,
we have unconditionally:
`√(4 π k_X / 27) * probIcc X (fun n => u_X < log(C^{k_X} n / n) ≤ u_X + h * log 6) → h * exp(-z^2 / 2)`! -/
theorem stone_local_limit_standard_Icc {c : ℝ}
    (hc0 : 0 < c) (hclt : c < 3 / Real.log (4 / 3 : ℝ))
    {h : ℕ} (hh : 1 ≤ h) (z : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Filter.Tendsto
      (fun X : ℕ =>
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        let M := ⌊(k : ℝ) / 3 + z * Real.sqrt (2 * (k : ℝ) / 27)⌋₊
        let u := ((M : ℝ) + θ) * Real.log 6 - (k : ℝ) * Real.log 2
        Real.sqrt (4 * Real.pi * (k : ℝ) / 27) *
          probIcc X (fun n =>
            u < Real.log ((collatzIter k n : ℝ) / (n : ℝ)) ∧
            Real.log ((collatzIter k n : ℝ) / (n : ℝ)) ≤ u + (h : ℝ) * Real.log 6))
      Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2)))) := by
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  set c' : ℝ := (c / 3 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc3_lt : c / 3 < 1 / Real.log (4 / 3 : ℝ) := by
    rw [lt_div_iff₀ hlog43_pos] at hclt; rw [div_lt_div_iff₀ (by norm_num) hlog43_pos]; linarith
  have hc'_gt : c / 3 < c' := by dsimp only [c']; linarith
  have hc'_pos : 0 < c' := by linarith
  have hc'_lt : c' < 1 / Real.log (4 / 3 : ℝ) := by dsimp only [c']; linarith
  obtain ⟨C_std, K_tv, _, _, hloc⟩ := standard_local_clt_Icc hc0 hclt
  obtain ⟨K_tail, _, htail_ev⟩ := probIcc_stdOddCount_gt_tail hc0 hc'_gt hc'_lt
  obtain ⟨γ, K_min, hγ_pos, _, hmin⟩ := probIcc_min_orbit_ge_lclt hc'_pos hc'_lt
  set s_add : ℕ := if θ = 0 then 0 else 1
  obtain ⟨hM_ev, hanch⟩ := tendsto_stone_anchor hc0 (by norm_num : (0 : ℝ) < 1 / 3)
    (by norm_num : (0 : ℝ) < 2 / 27) z 0 s_add
  set δ_θ : ℝ := if θ = 0 then Real.log 6 else θ * Real.log 6
  have hδθ_pos : 0 < δ_θ := by
    dsimp only [δ_θ]
    by_cases hθz : θ = 0
    · simp only [hθz, ↓reduceIte]; exact hlog6_pos
    · simp only [hθz, ↓reduceIte]
      exact mul_pos (lt_of_le_of_ne hθ0 (Ne.symm hθz)) hlog6_pos
  have hthr_ev := eventually_log_div_rpow_lt hc'_pos hγ_pos hδθ_pos
  have hM_eq : ∀ X : ℕ,
      ⌊(1 / 3 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) +
          z * Real.sqrt ((2 / 27 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ))⌋₊ =
        ⌊(⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 3 +
          z * Real.sqrt (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 27)⌋₊ := by
    intro X
    congr 1
    have h1 : (2 / 27 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
        2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 27 := by ring
    rw [h1]; ring
  have hcore := stone_window_tendsto_engine (c := c) (μ := 1 / 3) (v := 2 / 27) (z := z) (z' := z)
    (C_clt := C_std) (K_clt := K_tv) (K_bad := K_tail + K_min)
    hc0 (by norm_num) rfl h
    (fun X => probIcc X)
    (fun X n =>
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      let M := ⌊(k : ℝ) / 3 + z * Real.sqrt (2 * (k : ℝ) / 27)⌋₊
      let u := ((M : ℝ) + θ) * Real.log 6 - (k : ℝ) * Real.log 2
      u < Real.log ((collatzIter k n : ℝ) / (n : ℝ)) ∧
        Real.log ((collatzIter k n : ℝ) / (n : ℝ)) ≤ u + (h : ℝ) * Real.log 6)
    (fun X n => stdOddCount ⌊c * Real.log (X : ℝ)⌋₊ n)
    (fun X =>
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      let M := ⌊(k : ℝ) / 3 + z * Real.sqrt (2 * (k : ℝ) / 27)⌋₊
      if θ = 0 then M else M + 1)
    (by
      filter_upwards [eventually_floor_c_log_ge hc0, hM_ev, htail_ev, hthr_ev] with
        X ⟨hX2, _, _⟩ hMge htail hthr
      set k := ⌊c * Real.log (X : ℝ)⌋₊
      set m_max := ⌊c' * Real.log (X : ℝ)⌋₊
      set M := ⌊(k : ℝ) / 3 + z * Real.sqrt (2 * (k : ℝ) / 27)⌋₊
      have hM1 : 1 ≤ M := by dsimp only [M, k]; have := hMge; rw [hM_eq X] at this; omega
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
      have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      rw [← probIcc_exists_range_eq_sum X (if θ = 0 then M else M + 1) h (fun n => stdOddCount k n)]
      set Bad : ℕ → Prop := fun n =>
        m_max < stdOddCount k n ∨ ∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ
      have hbad_le : probIcc X Bad ≤ (K_tail + K_min) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by
        have hor := probIcc_or_le X (fun n => m_max < stdOddCount k n)
          (fun n => ∃ j ≤ m_max, (syracuseIter j (stripTwos n) : ℝ) < (X : ℝ) ^ γ)
        have hmin_bd := hmin hX2 (le_refl m_max)
        have hadd : K_tail * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) +
            K_min * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
            (K_tail + K_min) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) := by ring
        linarith only [hor, htail, hmin_bd, hadd]
      refine le_trans (probIcc_abs_sub_le_of_iff_compl X (Bad := Bad) fun n hn hnb => ?_) hbad_le
      dsimp only
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hoddN : stripTwos n % 2 = 1 := stripTwos_mod_two hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hC_pos : (0 : ℝ) < (collatzIter k n : ℝ) :=
        Nat.cast_pos.mpr (collatzIter_pos (show 0 < n by omega) k)
      have hm_le : stdOddCount k n ≤ m_max := by
        by_contra hgt; push Not at hgt; exact hnb (Or.inl hgt)
      have hmin_ge : ∀ j ≤ m_max, (X : ℝ) ^ γ ≤ (syracuseIter j (stripTwos n) : ℝ) := by
        intro j hj
        by_contra hlt; push Not at hlt; exact hnb (Or.inr ⟨j, hj, hlt⟩)
      have hlog_div : Real.log ((collatzIter k n : ℝ) / (n : ℝ)) =
          (stdOddCount k n : ℝ) * Real.log 6 - (k : ℝ) * Real.log 2 +
            ∑ j ∈ Finset.range (stdOddCount k n),
              Real.log (1 + 1 / (3 * (syracuseIter j (stripTwos n) : ℝ))) := by
        rw [Real.log_div (ne_of_gt hC_pos) (ne_of_gt hn_pos), log_collatzIter_eq hn1]
        ring
      rw [hlog_div]
      refine stone_window_increasing_iff hlog6_pos hθ0 hθ1 hh hM1
        (fun hm0 => by simp [hm0])
        (fun hm1 => ?_)
      refine ⟨syracuse_rem_pos hm1 hoddN, ?_⟩
      have hrem_le := syracuse_rem_le (m := stdOddCount k n) (Real.rpow_pos_of_pos hX_pos γ) hoddN
        (fun j hj => hmin_ge j (by omega))
      have hmR_le : (stdOddCount k n : ℝ) ≤ c' * Real.log (X : ℝ) :=
        le_trans (by exact_mod_cast hm_le) (Nat.floor_le (by positivity))
      have hdiv_le : (stdOddCount k n : ℝ) / (3 * (X : ℝ) ^ γ) ≤
          (c' * Real.log (X : ℝ)) / (3 * (X : ℝ) ^ γ) :=
        div_le_div_of_nonneg_right hmR_le (by positivity)
      exact lt_of_le_of_lt (le_trans hrem_le hdiv_le) hthr)
    (by
      filter_upwards [eventually_floor_c_log_ge hc0] with X ⟨hX2, hk1, _⟩
      refine ⟨hk1, fun m => ?_⟩
      have h1 := hloc hX2 hk1 (le_refl _) m
      have hpi : 2 * Real.pi * (2 / 27 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
          4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 27 := by ring
      have hexp_eq :
          ((m : ℝ) - (1 / 3 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ^ 2 /
            (2 * (2 / 27 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) =
          ((m : ℝ) - (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 3) ^ 2 /
            (4 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 27) := by
        have hk_pos : (0 : ℝ) < (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) := by exact_mod_cast hk1
        field_simp [ne_of_gt hk_pos]; ring
      rw [hpi, hexp_eq]
      exact h1)
    (by
      intro j _
      exact (hanch j).congr fun X => by
        rw [hM_eq X]
        dsimp only [s_add]
        by_cases hθz : θ = 0 <;> simp [hθz])
  exact hcore.congr fun X => by
    dsimp only
    rw [show 2 * Real.pi * (2 / 27 : ℝ) * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) =
      4 * Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) / 27 by ring]

/-- **Master Capstone Theorem (`collatz_local_clt_and_stone_master`)**:
bundles ALL FOUR pillars of `Collatz/CollatzLocalCLT.lean` into a single unconditional theorem:
1. **Elementary Stirling Local CLTs** (Binomial, Negative Binomial, and the exact 2-term Standard
   `C^k` parity PMF & Local CLT with ZERO Fourier analysis and ZERO Markov matrices);
2. **Unconditional Pointwise Syracuse Local CLT & Central Return** on BOTH `oddIcc X` and `[1, X]`
   for every `0 < c < 1 / log(4/3)` (`4.82×` past Terras);
3. **Unconditional Pointwise Compressed `T^k` & Standard `C^k` Local CLTs & Central Hits** on ALL
   `[1, X]` for every `0 < c < 2 / log(4/3)` and `0 < c < 3 / log(4/3)` (`4.82×` past Terras);
4. **Lattice-Aware Stone `O(1)`-Window Local Limit Laws** across ALL THREE Collatz log-orbits
   (spacings `log 2`, `log 3`, `log 6`), for every width `h ≥ 1`, every `z ∈ ℝ`, and every fixed
   lattice phase `θ ∈ [0, 1)`. -/
theorem collatz_local_clt_and_stone_master :
    -- (1) Exact Elementary Stirling Local CLTs & exact 2-term `C^k` PMF
    (∃ C_bin : ℝ, 0 < C_bin ∧ ∀ k m : ℕ, 1 ≤ k →
      |((Nat.choose k m : ℕ) : ℝ) / (2 : ℝ) ^ k -
        (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
          Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))| ≤ C_bin / (k : ℝ)) ∧
    (∃ C_nb : ℝ, 0 < C_nb ∧ ∀ k M : ℕ, 1 ≤ k → k ≤ M →
      |((Nat.choose (M - 1) (k - 1) : ℕ) : ℝ) / (2 : ℝ) ^ M -
        (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
          Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤ C_nb / (k : ℝ)) ∧
    (∀ k m : ℕ,
      (((Finset.range (2 ^ k)).filter (fun n => stdOddCount k n = m)).card : ℝ) / (2 : ℝ) ^ k =
        stdOddPMF k m) ∧
    (∃ C_std : ℝ, 0 < C_std ∧ ∀ k m : ℕ, 1 ≤ k →
      |stdOddPMF k m -
        (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
          Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27)))| ≤ C_std / (k : ℝ)) ∧
    -- (2) Unconditional Pointwise Syracuse Local CLT & Central Return (`0 < c < 1 / log(4/3)`)
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      (∃ C_syr K_tv : ℝ, 0 < C_syr ∧ 0 < K_tv ∧
        ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ M : ℕ,
          |probOddIcc X (fun N => (syracuseVals k N).sum = M) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
              Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤
            C_syr / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      (∃ C_syr K_tv : ℝ, 0 < C_syr ∧ 0 < K_tv ∧
        ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ M : ℕ,
          |probIcc X (fun n => (syracuseVals k (stripTwos n)).sum = M) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ))) *
              Real.exp (-(((M : ℝ) - 2 * (k : ℝ)) ^ 2 / (4 * (k : ℝ))))| ≤
            C_syr / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          Real.sqrt (4 * Real.pi * (k : ℝ)) *
            probOddIcc X (fun N => (syracuseVals k N).sum = 2 * k))
        Filter.atTop (nhds 1) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          Real.sqrt (4 * Real.pi * (k : ℝ)) *
            probIcc X (fun n => (syracuseVals k (stripTwos n)).sum = 2 * k))
        Filter.atTop (nhds 1)) ∧
    -- (3) Unconditional Pointwise Compressed `T^k` & Standard `C^k` Local CLTs (`4.82×` past Terras)
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      (∃ C_comp K_tv : ℝ, 0 < C_comp ∧ 0 < K_tv ∧
        ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ m : ℕ,
          |probIcc X (fun n => compOddCount k n = m) -
            (1 / Real.sqrt (Real.pi * (k : ℝ) / 2)) *
              Real.exp (-((2 * (m : ℝ) - (k : ℝ)) ^ 2 / (2 * (k : ℝ))))| ≤
            C_comp / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          Real.sqrt (Real.pi * (k : ℝ) / 2) *
            probIcc X (fun n => compOddCount k n = k / 2))
        Filter.atTop (nhds 1)) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      (∃ C_std K_tv : ℝ, 0 < C_std ∧ 0 < K_tv ∧
        ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k → k ≤ ⌊c * Real.log (X : ℝ)⌋₊ → ∀ m : ℕ,
          |probIcc X (fun n => stdOddCount k n = m) -
            (1 / Real.sqrt (4 * Real.pi * (k : ℝ) / 27)) *
              Real.exp (-(((m : ℝ) - (k : ℝ) / 3) ^ 2 / (4 * (k : ℝ) / 27)))| ≤
            C_std / (k : ℝ) + K_tv * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) ∧
      Filter.Tendsto
        (fun X : ℕ =>
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          Real.sqrt (4 * Real.pi * (k : ℝ) / 27) *
            probIcc X (fun n => stdOddCount k n = k / 3))
        Filter.atTop (nhds 1)) ∧
    -- (4) Lattice-Aware Stone `O(1)`-Window Local Limit Laws Across All Three Maps
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      ∀ {h : ℕ}, 1 ≤ h → ∀ z : ℝ, ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 →
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
            let u := (k : ℝ) * Real.log 3 - ((M : ℝ) + θ) * Real.log 2
            Real.sqrt (4 * Real.pi * (k : ℝ)) *
              probOddIcc X (fun N =>
                u < Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) ∧
                Real.log ((syracuseIter k N : ℝ) / (N : ℝ)) ≤ u + (h : ℝ) * Real.log 2))
          Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2)))) ∧
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            let M := ⌊(2 : ℝ) * (k : ℝ) - z * Real.sqrt (2 * (k : ℝ))⌋₊
            let u := (k : ℝ) * Real.log 3 - ((M : ℝ) + θ) * Real.log 2
            Real.sqrt (4 * Real.pi * (k : ℝ)) *
              probIcc X (fun n =>
                u < Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) ∧
                Real.log ((syracuseIter k (stripTwos n) : ℝ) / (stripTwos n : ℝ)) ≤
                  u + (h : ℝ) * Real.log 2))
          Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2))))) ∧
    (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
      ∀ {h : ℕ}, 1 ≤ h → ∀ z : ℝ, ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 →
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            let M := ⌊(k : ℝ) / 2 + z * Real.sqrt (k : ℝ) / 2⌋₊
            let u := ((M : ℝ) + θ) * Real.log 3 - (k : ℝ) * Real.log 2
            Real.sqrt (Real.pi * (k : ℝ) / 2) *
              probIcc X (fun n =>
                u < Real.log ((compIter k n : ℝ) / (n : ℝ)) ∧
                Real.log ((compIter k n : ℝ) / (n : ℝ)) ≤ u + (h : ℝ) * Real.log 3))
          Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2))))) ∧
    (∀ {c : ℝ}, 0 < c → c < 3 / Real.log (4 / 3 : ℝ) →
      ∀ {h : ℕ}, 1 ≤ h → ∀ z : ℝ, ∀ {θ : ℝ}, 0 ≤ θ → θ < 1 →
        Filter.Tendsto
          (fun X : ℕ =>
            let k := ⌊c * Real.log (X : ℝ)⌋₊
            let M := ⌊(k : ℝ) / 3 + z * Real.sqrt (2 * (k : ℝ) / 27)⌋₊
            let u := ((M : ℝ) + θ) * Real.log 6 - (k : ℝ) * Real.log 2
            Real.sqrt (4 * Real.pi * (k : ℝ) / 27) *
              probIcc X (fun n =>
                u < Real.log ((collatzIter k n : ℝ) / (n : ℝ)) ∧
                Real.log ((collatzIter k n : ℝ) / (n : ℝ)) ≤ u + (h : ℝ) * Real.log 6))
          Filter.atTop (nhds ((h : ℝ) * Real.exp (-(z ^ 2 / 2))))) :=
  ⟨binomial_local_clt, negBinomial_local_clt, std_parity_oddCount_pmf_exact, std_local_clt,
    fun hc0 hclt => ⟨syracuse_local_clt_odd_Icc hc0 hclt, syracuse_local_clt_Icc hc0 hclt,
      syracuse_central_return_odd_Icc hc0 hclt, syracuse_central_return_Icc hc0 hclt⟩,
    fun hc0 hclt => ⟨compressed_local_clt_Icc hc0 hclt, compressed_central_hit_Icc hc0 hclt⟩,
    fun hc0 hclt => ⟨standard_local_clt_Icc hc0 hclt, standard_central_hit_Icc hc0 hclt⟩,
    fun {_c} hc0 hclt {_h} hh z {_θ} hθ0 hθ1 =>
      ⟨stone_local_limit_syracuse_odd_Icc hc0 hclt hh z hθ0 hθ1,
        stone_local_limit_syracuse_Icc hc0 hclt hh z hθ0 hθ1⟩,
    fun {_c} hc0 hclt {_h} hh z {_θ} hθ0 hθ1 => stone_local_limit_compressed_Icc hc0 hclt hh z hθ0 hθ1,
    fun {_c} hc0 hclt {_h} hh z {_θ} hθ0 hθ1 => stone_local_limit_standard_Icc hc0 hclt hh z hθ0 hθ1⟩

end StoneLocalLimitLaws

end
