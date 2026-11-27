module

public import Collatz.RecordRhinAndPostPNTCycles

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Local `3`-Adic Sublevel Memory Principle: Zero-`n_max` Quantile, Geometric-Mean, & Spiky-Strip Cycle Eliminations (`κ = 7.39`)

This module introduces the **Local `3`-Adic Sublevel Memory Principle**, removing the `L^∞`
amplitude cap (`n_max ≤ C₀ * n_min`) across all symbolic-complexity, Shannon/Markov entropy,
alphabet, sticky-binary, and past-`9/4` multiplicative-strip cycle eliminations while retaining
100% of our sharpest `κ = 7.39` (`α = 100 / 839`) thresholds:

1. **§1 Local `3`-Adic Sublevel Injection & Quantile Factor-Complexity Eliminations (Zero `n_max`)**:
   - `syracuse_cycle_sublevel_word_inj`: for ANY primitive odd Syracuse `k`-cycle (with
     arbitrarily large `n_max`), ANY cutoff `R`, and ANY `r` with `R - syrCycleMin n₀ k < 2 * 3^r`,
     the cyclic `r`-step backward valuation word `j ↦ syrBackwardWord n₀ k r j` is injective on
     the sublevel set `syrSublevelSet n₀ k R = {j < k | syracuseIter j n₀ ≤ R}`!
   - `syracuse_cycle_sublevel_card_le_factorCount`: `|G(R)| ≤ syrCycleValFactorCount n₀ k r`.
   - `quantile_syracuse_cycle_factorCount_exp_lower`: even a tiny `α > 0` fraction of steps
     below `C₀ * n_min^B` forces exponential factor complexity `p_C(r) ≥ c₀ * 3^{(100/(839*B)) r}`!
   - `quantile_syracuse_cycle_subexp_complexity_finite` (`p_C(r) ≤ A * exp(c₁ * r^γ)`, `0 < γ < 1`)
     & `quantile_syracuse_cycle_poly_complexity_stretched_exp_finite` (`p_C(r) ≤ A * r^d`,
     `δ * d < 100 / 839`): unconditional `Set.Finite` with ZERO `n_max` hypothesis!

2. **§2 Local Quantile & Geometric-Mean Jensen Shannon / Order-1 Markov Entropy Engine (Zero `n_max`)**:
   - `syracuse_cycle_sublevel_log_card_le_cross_entropy`,
     `syracuse_cycle_sublevel_log_card_le_emp_entropy`, and
     `syracuse_cycle_sublevel_log_card_le_markov_cross_entropy`: exact local Jensen inequalities
     `log |G(R)| ≤ (k / |G(R)|) * r * H_cross` (and order-1 Markov counterpart) via non-negativity
     of `-log q(a_j) ≥ 0`!
   - `log_markov_sublevel_card_ge`: bounded geometric mean `(∏ n_j)^(1/k) ≤ e^L * n_min` yields
     `|G(⌊e^(L/θ) * n_min⌋₊)| ≥ (1 - θ) * k` for every `θ ∈ (0, 1)`.
   - Taking `θ` arbitrarily small preserves 100% of `(100 / 839) * log 3` with ZERO loss, proving
     unconditional `Set.Finite` (ZERO `n_max` assumption!) for:
     * Family A1 `{1, B}`, `B ≥ 22` (`geomMean_syracuse_cycle_twoVal_ge22_finite`),
     * Infinite-Alphabet `{1} ∪ [B, ∞)`, `B ≥ 32` (`geomMean_syracuse_cycle_ge32_tail_finite`),
     * Sticky `{1, 2}` linear run count `syrCycleTransitionCount ≤ (28/1000) * k`
       (`geomMean_syracuse_cycle_sticky_binary_finite`),
     * Arbitrary `α`-quantile empirical entropy floor (`quantile_syracuse_cycle_emp_entropy_lower`).

3. **§3 Spiky-Strip Finiteness Strictly Past `9 / 4` (`C = 91 / 40 = 2.275` & Zero-PNT `2249 / 1000`)**:
   - `syrGoodWindowSet_card_ge`: window-contamination lower bound
     `k - (r + 1) * syrCycleExceedCount n₀ k cNum cDen ≤ |GoodWin(r)|`.
   - `syrGoodWindowSet_card_le_validStripWords`: every `j ∈ GoodWin(Nat.clog 3 n_min)` maps
     injectively into `validStripWords C' r` with ZERO bound on the spike heights!
   - `syracuse_cycles_spiky_strip_91_40_finite`, `syracuse_primitive_cycles_spiky_strip_91_40_finite`,
     `syracuse_cycles_spiky_strip_2249_explicit_finite`, and
     `syracuse_primitive_cycles_spiky_strip_2249_explicit_finite`: `Set.Finite` for cycles with
     UNBOUNDED `n_max` and up to `k / (2 * (Nat.clog 3 (3 * n_min) + 2))` arbitrarily tall spikes!
-/

@[expose] public section

open scoped BigOperators

/-!
## 0. Core Definitions & Shared Zero-`n_max` Cycle Utilities
-/

/-- Cyclic `r`-step predecessor of position `j` modulo `k`: satisfies `(syrPredPos k r j + r) % k = j`. -/
def syrPredPos (k r j : ℕ) : ℕ :=
  (j + k - r % k) % k

/-- Cyclic `r`-step backward valuation word ending at step `j` of a `k`-step Syracuse cycle. -/
def syrBackwardWord (n₀ k r j : ℕ) : List ℕ :=
  syrValWord n₀ r (syrPredPos k r j)

/-- Sublevel index set `G(R) = {j < k | syracuseIter j n₀ ≤ R}` on a `k`-step Syracuse orbit. -/
def syrSublevelSet (n₀ k R : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun j => syracuseIter j n₀ ≤ R)

/-- Average log-height above the cycle minimum: `(1 / k) * ∑_{j < k} log(n_j / n_min)`. -/
noncomputable def syrCycleAvgLogRatio (n₀ k : ℕ) : ℝ :=
  ((1 : ℝ) / (k : ℝ)) *
    ∑ j ∈ Finset.range k, Real.log ((syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ))

/-- Number of cycle steps strictly exceeding the rational threshold `(cNum / cDen) * n_min`. -/
def syrCycleExceedCount (n₀ k cNum cDen : ℕ) : ℕ :=
  ((Finset.range k).filter (fun j => cNum * syrCycleMin n₀ k < cDen * syracuseIter j n₀)).card

/-- Positions `j < k` whose entire length-`(r + 1)` forward window stays at or below `(cNum / cDen) * n_min`. -/
def syrGoodWindowSet (n₀ k cNum cDen r : ℕ) : Finset ℕ :=
  (Finset.range k).filter (fun j => ∀ t ≤ r, cDen * syracuseIter (j + t) n₀ ≤ cNum * syrCycleMin n₀ k)

section SharedUtilities

private theorem syracuseIter_mod_period_qco {n₀ k : ℕ} (hcyc : syracuseIter k n₀ = n₀) (j : ℕ) :
    syracuseIter (j % k) n₀ = syracuseIter j n₀ := by
  have hmul : ∀ q r : ℕ, syracuseIter (r + q * k) n₀ = syracuseIter r n₀ := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * k = (r + q * k) + k by ring, syracuseIter_add_period hcyc, ih]
  conv_rhs => rw [← Nat.mod_add_div j k, mul_comm]
  exact (hmul (j / k) (j % k)).symm

private theorem syrPredPos_lt {k r j : ℕ} (hk : 0 < k) : syrPredPos k r j < k :=
  Nat.mod_lt _ hk

private theorem syrPredPos_add_mod {k r j : ℕ} (hk : 0 < k) (hj : j < k) :
    (syrPredPos k r j + r) % k = j := by
  unfold syrPredPos
  have hrm : r % k < k := Nat.mod_lt r hk
  rw [Nat.mod_add_mod]
  have hdm := Nat.div_add_mod r k
  have hrew : j + k - r % k + r = j + (r / k + 1) * k := by
    have : (r / k + 1) * k = k * (r / k) + k := by ring
    omega
  rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem syrPredPos_of_add_mod {k r j : ℕ} (hk : 0 < k) (hj : j < k) :
    syrPredPos k r ((j + r) % k) = j := by
  unfold syrPredPos
  have hrm : r % k < k := Nat.mod_lt r hk
  have hadd : ((j + r) % k + k - r % k) % k = (j + r + k - r % k) % k := by
    have hge : r % k ≤ (j + r) % k + k := by omega
    have hge2 : r % k ≤ j + r + k := by omega
    have h1 : (j + r) % k + k - r % k = (j + r) % k + (k - r % k) := by omega
    have h2 : j + r + k - r % k = (j + r) + (k - r % k) := by omega
    rw [h1, h2, Nat.mod_add_mod]
  rw [hadd]
  have hdm := Nat.div_add_mod r k
  have hrew : j + r + k - r % k = j + (r / k + 1) * k := by
    have : (r / k + 1) * k = k * (r / k) + k := by ring
    omega
  rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem syrPredPos_injOn {k r : ℕ} (hk : 0 < k) :
    Set.InjOn (syrPredPos k r) (Finset.range k : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ heq
  have h1 := syrPredPos_add_mod (r := r) hk (Finset.mem_range.mp hj₁)
  have h2 := syrPredPos_add_mod (r := r) hk (Finset.mem_range.mp hj₂)
  rw [heq] at h1
  exact h1.symm.trans h2

private theorem syrCycleMin_ge_917505_qco {n₀ k : ℕ}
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
  have := syracuse_no_nontrivial_cycle_le_917504 hodd_m (by omega) hper
  omega

/-- Elementary growth bound: every odd Syracuse step at most doubles (`syracuseStep x ≤ 2 * x`),
hence `syracuseIter t x ≤ 2 ^ t * x`. -/
theorem syracuseIter_le_two_pow_mul {x : ℕ} (hodd : Odd x) (t : ℕ) :
    syracuseIter t x ≤ 2 ^ t * x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hodd_t : Odd (syracuseIter t x) := syracuseIter_odd hodd t
    have hv1 : 1 ≤ syracuseVal (syracuseIter t x) := syracuseVal_pos (Nat.odd_iff.mp hodd_t)
    have hpow2 : 2 ≤ 2 ^ syracuseVal (syracuseIter t x) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
    have hstep := syracuseVal_mul_syracuseStep (syracuseIter t x)
    rw [← syracuseIter_succ'] at hstep
    have hpos_t : 1 ≤ syracuseIter t x := by rcases hodd_t with ⟨m, hm⟩; omega
    have hmul2 : 2 * syracuseIter (t + 1) x ≤ 3 * syracuseIter t x + 1 := by
      calc 2 * syracuseIter (t + 1) x
          ≤ 2 ^ syracuseVal (syracuseIter t x) * syracuseIter (t + 1) x :=
            Nat.mul_le_mul_right _ hpow2
        _ = 3 * syracuseIter t x + 1 := hstep
    have hle2 : syracuseIter (t + 1) x ≤ 2 * syracuseIter t x := by omega
    calc syracuseIter (t + 1) x
        ≤ 2 * syracuseIter t x := hle2
      _ ≤ 2 * (2 ^ t * x) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (t + 1) * x := by rw [pow_succ']; ring

/-- Any element `n₀` on an odd `k`-cycle is bounded by `2 ^ k * syrCycleMin n₀ k` (ZERO `n_max` assumption!). -/
theorem syracuse_cycle_n0_le_two_pow_mul_min {n₀ k : ℕ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    n₀ ≤ 2 ^ k * syrCycleMin n₀ k := by
  rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨imin, himin_lt, himin_eq⟩
  have hodd_m : Odd (syrCycleMin n₀ k) := by rw [← himin_eq]; exact syracuseIter_odd hodd imin
  have hback : syracuseIter (k - imin) (syrCycleMin n₀ k) = n₀ := by
    rw [← himin_eq, ← syracuseIter_add, Nat.sub_add_cancel (le_of_lt himin_lt), hcyc]
  have hgrow := syracuseIter_le_two_pow_mul hodd_m (k - imin)
  rw [hback] at hgrow
  exact le_trans hgrow (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le k imin)))

/-- Any uniform period bound `k ≤ K_max` together with a polynomial lower bound `c * n_min^α ≤ k`
automatically forces `Set.Finite` on primitive cycles `(n₀, k)` (and on elements `n₀`) with ZERO `n_max` cap! -/
private theorem finite_pairs_of_period_bound_and_poly
    {P : ℕ → ℕ → Prop} {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hpoly : ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c * (syrCycleMin n₀ k : ℝ) ^ α ≤ (k : ℝ))
    {K_max : ℕ}
    (hK : ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      P n₀ k → k ≤ K_max) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      P p.1 p.2} := by
  let N_min_cap : ℕ := ⌈((K_max : ℝ) / c) ^ (1 / α)⌉₊
  let N0_cap : ℕ := 2 ^ K_max * N_min_cap
  refine ((Set.finite_le_nat N0_cap).prod (Set.finite_le_nat K_max)).subset ?_
  rintro ⟨n₀, k⟩ ⟨hn, hodd, hk, hcyc, hprim, hP⟩
  have hk_le : k ≤ K_max := hK hn hodd hk hcyc hprim hP
  have hpl := hpoly hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by
    have := syrCycleMin_ge_917505_qco hn hodd hk hcyc; positivity
  have hpow_le : (syrCycleMin n₀ k : ℝ) ^ α ≤ (K_max : ℝ) / c := by
    rw [le_div_iff₀ hc]
    have hkR : (k : ℝ) ≤ (K_max : ℝ) := by exact_mod_cast hk_le
    linarith
  have hnmin_le_R : (syrCycleMin n₀ k : ℝ) ≤ ((K_max : ℝ) / c) ^ (1 / α) := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : 0 ≤ 1 / α)
    rw [← Real.rpow_mul hnmin_pos.le, mul_one_div_cancel hα.ne', Real.rpow_one] at h1
    exact h1
  have hnmin_le : syrCycleMin n₀ k ≤ N_min_cap := by
    have hR : (syrCycleMin n₀ k : ℝ) ≤ (N_min_cap : ℝ) := le_trans hnmin_le_R (Nat.le_ceil _)
    exact_mod_cast hR
  have hn0_le : n₀ ≤ N0_cap := by
    calc n₀ ≤ 2 ^ k * syrCycleMin n₀ k := syracuse_cycle_n0_le_two_pow_mul_min hodd hk hcyc
      _ ≤ 2 ^ K_max * N_min_cap :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk_le) hnmin_le
  exact ⟨hn0_le, hk_le⟩

private theorem log2_gt_693147_qco : (693147 / 1000000 : ℝ) < Real.log 2 := by
  have h := log2_gt_lo
  have hnum : (693147 / 1000000 : ℝ) < (log2NumLo : ℝ) / (10 : ℝ) ^ 50 := by norm_num [log2NumLo]
  linarith

private theorem log2_lt_693148_qco : Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h := log2_lt_hi
  have hnum : (log2NumHi : ℝ) / (10 : ℝ) ^ 50 < (693148 / 1000000 : ℝ) := by norm_num [log2NumHi]
  linarith

private theorem log3_gt_1098612_qco : (1098612 / 1000000 : ℝ) < Real.log 3 := by
  have h := log3_gt_lo
  have hnum : (1098612 / 1000000 : ℝ) < (log3NumLo : ℝ) / (10 : ℝ) ^ 50 := by norm_num [log3NumLo]
  linarith

private theorem log3_lt_1098613_qco : Real.log 3 < (1098613 / 1000000 : ℝ) := by
  have h := log3_lt_hi
  have hnum : (log3NumHi : ℝ) / (10 : ℝ) ^ 50 < (1098613 / 1000000 : ℝ) := by norm_num [log3NumHi]
  linarith

private theorem log_le_rpow_div_qco {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]; linarith

/-- Equivalence between average log-ratio `syrCycleAvgLogRatio n₀ k ≤ L` and the geometric-mean
product bound `∏_{j < k} n_j ≤ (exp L * n_min)^k`. -/
theorem syrCycleAvgLogRatio_le_iff_prod_le {n₀ k : ℕ} {L : ℝ}
    (hodd : Odd n₀) (hk : 0 < k) :
    syrCycleAvgLogRatio n₀ k ≤ L ↔
      (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) ≤
        (Real.exp L * (syrCycleMin n₀ k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnmin_pos_nat : 0 < syrCycleMin n₀ k := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    rw [← hj]; rcases syracuseIter_odd hodd j with ⟨m, hm⟩; omega
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := Nat.cast_pos.mpr hnmin_pos_nat
  have hterm_pos : ∀ j ∈ Finset.range k, (0 : ℝ) < (syracuseIter j n₀ : ℝ) := fun j hj =>
    lt_of_lt_of_le hnmin_pos (by exact_mod_cast syrCycleMin_le (Finset.mem_range.mp hj))
  have hprod_pos : 0 < ∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ) :=
    Finset.prod_pos hterm_pos
  have hlog_sum :
      ∑ j ∈ Finset.range k, Real.log ((syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) =
      Real.log (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) -
        (k : ℝ) * Real.log (syrCycleMin n₀ k : ℝ) := by
    have hsplit :
        ∑ j ∈ Finset.range k, Real.log ((syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) =
        ∑ j ∈ Finset.range k, (Real.log (syracuseIter j n₀ : ℝ) - Real.log (syrCycleMin n₀ k : ℝ)) :=
      Finset.sum_congr rfl fun j hj => Real.log_div (hterm_pos j hj).ne' hnmin_pos.ne'
    rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Real.log_prod (fun j hj => (hterm_pos j hj).ne')]
  have hrhs_pos : 0 < (Real.exp L * (syrCycleMin n₀ k : ℝ)) ^ k := by positivity
  have hlog_rhs :
      Real.log ((Real.exp L * (syrCycleMin n₀ k : ℝ)) ^ k) =
      (k : ℝ) * L + (k : ℝ) * Real.log (syrCycleMin n₀ k : ℝ) := by
    rw [Real.log_pow, Real.log_mul (Real.exp_pos L).ne' hnmin_pos.ne', Real.log_exp]; ring
  unfold syrCycleAvgLogRatio
  rw [hlog_sum, one_div_mul_eq_div, div_le_iff₀ hk_pos]
  constructor
  · intro h
    rw [← Real.log_le_log_iff hprod_pos hrhs_pos, hlog_rhs]; linarith
  · intro h
    have hlog := (Real.log_le_log_iff hprod_pos hrhs_pos).mpr h
    rw [hlog_rhs] at hlog; linarith

end SharedUtilities

/-!
## 1. Local `3`-Adic Sublevel Memory Principle & Quantile Factor-Complexity Eliminations (Zero `n_max`)
-/

section SublevelMemoryAndQuantileComplexity

/-- **Theorem 1.1 — Local `3`-Adic Sublevel Word Injection (ZERO `n_max` Assumption!)**:
for ANY primitive odd Syracuse `k`-cycle (with arbitrarily large `n_max`), ANY height cutoff `R`,
and ANY `r : ℕ` satisfying `R - syrCycleMin n₀ k < 2 * 3 ^ r` (in particular whenever `R ≤ 3 ^ r`),
the cyclic `r`-step backward valuation word `j ↦ syrBackwardWord n₀ k r j` is **injective** on
the sublevel set `syrSublevelSet n₀ k R = {j < k | syracuseIter j n₀ ≤ R}`! -/
theorem syracuse_cycle_sublevel_word_inj {n₀ k R r : ℕ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r) :
    Set.InjOn (syrBackwardWord n₀ k r) (syrSublevelSet n₀ k R : Set ℕ) := by
  intro j₁ hj₁ j₂ hj₂ hw
  have hj₁' := Finset.mem_filter.mp hj₁
  have hj₂' := Finset.mem_filter.mp hj₂
  have hj₁_lt : j₁ < k := Finset.mem_range.mp hj₁'.1
  have hj₂_lt : j₂ < k := Finset.mem_range.mp hj₂'.1
  have hdvd := syracuse_mod_two_mul_three_pow_of_valWord_eq hodd hw
  have hend₁ : syracuseIter (syrPredPos k r j₁ + r) n₀ = syracuseIter j₁ n₀ := by
    rw [← syracuseIter_mod_period_qco hcyc, syrPredPos_add_mod hk hj₁_lt]
  have hend₂ : syracuseIter (syrPredPos k r j₂ + r) n₀ = syracuseIter j₂ n₀ := by
    rw [← syracuseIter_mod_period_qco hcyc, syrPredPos_add_mod hk hj₂_lt]
  rw [hend₁, hend₂] at hdvd
  have hmin₁ : syrCycleMin n₀ k ≤ syracuseIter j₁ n₀ := syrCycleMin_le hj₁_lt
  have hmin₂ : syrCycleMin n₀ k ≤ syracuseIter j₂ n₀ := syrCycleMin_le hj₂_lt
  have hmax₁ : syracuseIter j₁ n₀ ≤ R := hj₁'.2
  have hmax₂ : syracuseIter j₂ n₀ ≤ R := hj₂'.2
  rcases hdvd with ⟨q, hq⟩
  have hbound : -(2 * ((3 ^ r : ℕ) : ℤ)) < (syracuseIter j₁ n₀ : ℤ) - (syracuseIter j₂ n₀ : ℤ) ∧
      (syracuseIter j₁ n₀ : ℤ) - (syracuseIter j₂ n₀ : ℤ) < 2 * ((3 ^ r : ℕ) : ℤ) := by
    constructor <;> omega
  have hq0 : q = 0 := by
    have hpos : (0 : ℤ) < 2 * ((3 ^ r : ℕ) : ℤ) := by positivity
    rw [Nat.cast_mul, Nat.cast_ofNat] at hq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : q ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ q := by omega
      nlinarith
  have heqZ : (syracuseIter j₁ n₀ : ℤ) = (syracuseIter j₂ n₀ : ℤ) := by
    rw [hq0, mul_zero] at hq; linarith
  exact hprim j₁ hj₁_lt j₂ hj₂_lt (Int.ofNat.inj heqZ)

/-- **Corollary 1.2 — Local Sublevel Factor-Complexity Lower Bound (ZERO `n_max` Assumption!)**:
whenever `R - syrCycleMin n₀ k < 2 * 3 ^ r`, the sublevel cardinality `|G(R)|` is bounded above by
the length-`r` valuation factor complexity `syrCycleValFactorCount n₀ k r`! -/
theorem syracuse_cycle_sublevel_card_le_factorCount {n₀ k R r : ℕ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r) :
    (syrSublevelSet n₀ k R).card ≤ syrCycleValFactorCount n₀ k r := by
  have hinj := syracuse_cycle_sublevel_word_inj hodd hk hcyc hprim hspan
  have hsub : (syrSublevelSet n₀ k R).image (syrBackwardWord n₀ k r) ⊆
      (Finset.range k).image (fun i => syrValWord n₀ r i) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
    exact Finset.mem_image.mpr ⟨syrPredPos k r j, Finset.mem_range.mpr (syrPredPos_lt hk), rfl⟩
  calc (syrSublevelSet n₀ k R).card
      = ((syrSublevelSet n₀ k R).image (syrBackwardWord n₀ k r)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range k).image (fun i => syrValWord n₀ r i)).card := Finset.card_le_card hsub
    _ = syrCycleValFactorCount n₀ k r := rfl

/-- **Theorem 1.3 — Quantile Mandatory Exponential Factor Complexity (`κ = 7.39`, ZERO `n_max`!)**:
for EVERY `α > 0`, `C₀ ≥ 1`, `B ≥ 1`, there exists `c₀ > 0` such that EVERY primitive nontrivial
odd Syracuse cycle having even an `α`-fraction of steps `n_j ≤ C₀ * n_min ^ B` (while the remaining
`(1 - α) * k` steps may explode arbitrarily high!) has critical `3`-adic factor complexity
`p_C(r) ≥ c₀ * (3 ^ (100 / (839 * B))) ^ r`! -/
theorem quantile_syracuse_cycle_factorCount_exp_lower {α C₀ B : ℝ}
    (hα : 0 < α) (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      α * (k : ℝ) ≤ ((syrSublevelSet n₀ k ⌊C₀ * (syrCycleMin n₀ k : ℝ) ^ B⌋₊).card : ℝ) →
      ∃ r : ℕ, 1 ≤ r ∧
        ⌊C₀ * (syrCycleMin n₀ k : ℝ) ^ B⌋₊ ≤ 3 ^ r ∧
        3 ^ (r - 1) < ⌊C₀ * (syrCycleMin n₀ k : ℝ) ^ B⌋₊ ∧
        c₀ * ((3 : ℝ) ^ ((100 : ℝ) / (839 * B))) ^ r ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  let c₀ : ℝ := α * c * (1 / (3 * C₀)) ^ ((100 : ℝ) / (839 * B))
  refine ⟨c₀, by positivity, fun {n₀ k} hn hodd hk hcyc hprim hq => ?_⟩
  set R : ℕ := ⌊C₀ * (syrCycleMin n₀ k : ℝ) ^ B⌋₊
  have hnmin917 : 917505 ≤ syrCycleMin n₀ k := syrCycleMin_ge_917505_qco hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by positivity
  have hnmin_ge1 : (1 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast (by omega : 1 ≤ syrCycleMin n₀ k)
  have hR_ge2 : 2 ≤ R := by
    have hpow : (syrCycleMin n₀ k : ℝ) ≤ (syrCycleMin n₀ k : ℝ) ^ B := by
      conv_lhs => rw [← Real.rpow_one (syrCycleMin n₀ k : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hnmin_ge1 hB
    have h2 : (2 : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) ^ B := by
      have : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hnmin917
      nlinarith
    exact Nat.le_floor h2
  set r : ℕ := Nat.clog 3 R
  have hr1 : 1 ≤ r := Nat.clog_pos (by decide : 1 < 3) (by omega)
  have hR_le : R ≤ 3 ^ r := Nat.le_pow_clog (by decide : 1 < 3) R
  have h3prev : 3 ^ (r - 1) < R := Nat.pow_pred_clog_lt_self 3 (by omega)
  refine ⟨r, hr1, hR_le, h3prev, ?_⟩
  have hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r := by
    have : 0 < 3 ^ r := Nat.pow_pos (by decide)
    omega
  have hcard_le : ((syrSublevelSet n₀ k R).card : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
    exact_mod_cast syracuse_cycle_sublevel_card_le_factorCount hodd hk hcyc hprim hspan
  have h3r_le : (1 / (3 * C₀)) * (3 : ℝ) ^ r ≤ (syrCycleMin n₀ k : ℝ) ^ B := by
    have h3eq : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    have h3prevR : (3 : ℝ) ^ (r - 1) ≤ (R : ℝ) := by exact_mod_cast le_of_lt h3prev
    have hR_le_real : (R : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) ^ B := Nat.floor_le (by positivity)
    rw [h3eq]
    have hrew : (1 / (3 * C₀)) * (3 * (3 : ℝ) ^ (r - 1)) = (3 : ℝ) ^ (r - 1) / C₀ := by
      field_simp [show C₀ ≠ 0 by linarith]
    rw [hrew, div_le_iff₀ (by linarith)]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) h3r_le (by positivity : 0 ≤ (100 : ℝ) / (839 * B))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (3 : ℝ) r,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (r : ℝ),
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast,
      ← Real.rpow_mul hnmin_pos.le,
      show B * ((100 : ℝ) / (839 * B)) = (100 : ℝ) / 839 by field_simp [show B ≠ 0 by linarith]] at hrpow
  have hpoly := hper hn hodd hk hcyc
  have h1 := mul_le_mul_of_nonneg_left hrpow (by positivity : 0 ≤ α * c)
  have h2 := mul_le_mul_of_nonneg_left hpoly hα.le
  dsimp only [c₀]
  linarith

/-- **Theorem 1.4(a) — Quantile Sub-Exponential Complexity Period Bound (ZERO `n_max`!)**:
for EVERY `α > 0`, `C₀ ≥ 1`, `B ≥ 1`, `A ≥ 1`, `c₁ > 0`, `0 < γ < 1`, there is an explicit `K_max`
bounding the period of every primitive nontrivial odd Syracuse cycle with an `α`-quantile below
`C₀ * n_min ^ B` and sub-exponential factor complexity `p_C(r) ≤ A * exp(c₁ * r ^ γ)`! -/
theorem quantile_syracuse_cycle_subexp_complexity_period_le {α C₀ B A c₁ γ : ℝ}
    (hα : 0 < α) (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B) (hA : 1 ≤ A) (hc₁ : 0 < c₁)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      α * (k : ℝ) ≤ ((syrSublevelSet n₀ k ⌊C₀ * (syrCycleMin n₀ k : ℝ) ^ B⌋₊).card : ℝ) →
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * Real.exp (c₁ * (r : ℝ) ^ γ)) →
      k ≤ K_max := by
  rcases quantile_syracuse_cycle_factorCount_exp_lower hα hC₀ hB with ⟨c₀, hc₀, hexp⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set lam : ℝ := ((100 : ℝ) / (839 * B)) * Real.log 3
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  set R0 : ℝ := (2 * c₁ / lam) ^ (1 / (1 - γ))
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos (by positivity) _
  set R_cap : ℝ := max R0 (max 1 (2 * (Real.log A - Real.log c₀) / lam))
  have hR_cap_pos : 0 < R_cap := lt_of_lt_of_le hR0_pos (le_max_left _ _)
  set K_cap : ℕ := ⌈α⁻¹ * (A * Real.exp (c₁ * R_cap ^ γ))⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hq hcomp => ?_⟩
  rcases hexp hn hodd hk hcyc hprim hq with ⟨r, hr1, hR_le, _, hfc_lo⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hfc_hi := hcomp r hr1
  have hineq : c₀ * ((3 : ℝ) ^ ((100 : ℝ) / (839 * B))) ^ r ≤ A * Real.exp (c₁ * (r : ℝ) ^ γ) :=
    le_trans hfc_lo hfc_hi
  have hlog_ineq : Real.log c₀ + (r : ℝ) * lam ≤ Real.log A + c₁ * (r : ℝ) ^ γ := by
    have hlog := Real.log_le_log (by positivity) hineq
    rw [Real.log_mul hc₀.ne' (by positivity), Real.log_pow,
        Real.log_rpow (by norm_num : (0 : ℝ) < 3),
        Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at hlog
    dsimp only [lam]; linarith
  have hr_le_cap : (r : ℝ) ≤ R_cap := by
    by_cases hbig : R0 ≤ (r : ℝ)
    · have hpow : (2 * c₁ / lam) ≤ (r : ℝ) ^ (1 - γ) := by
        have h1 := Real.rpow_le_rpow hR0_pos.le hbig (by linarith : 0 ≤ 1 - γ)
        dsimp only [R0] at h1
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 1 - γ ≠ 0),
            Real.rpow_one] at h1
        exact h1
      have hdom : c₁ * (r : ℝ) ^ γ ≤ (lam / 2) * (r : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hr_pos.le γ)
        rw [← Real.rpow_add hr_pos, show 1 - γ + γ = 1 by ring, Real.rpow_one] at hmul
        have h2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ lam / 2)
        have hlhs : (lam / 2) * (2 * c₁ / lam) * (r : ℝ) ^ γ = c₁ * (r : ℝ) ^ γ := by
          field_simp [hlam_pos.ne']
        linarith
      have hr_lin : (r : ℝ) ≤ 2 * (Real.log A - Real.log c₀) / lam := by
        rw [le_div_iff₀ hlam_pos]; linarith
      exact le_trans hr_lin (le_trans (le_max_right _ _) (le_max_right _ _))
    · exact le_trans (le_of_not_ge hbig) (le_max_left _ _)
  have hspan : ⌊C₀ * (syrCycleMin n₀ k : ℝ) ^ B⌋₊ - syrCycleMin n₀ k < 2 * 3 ^ r := by
    have : 0 < 3 ^ r := Nat.pow_pos (by decide); omega
  have hcard_le : ((syrSublevelSet n₀ k ⌊C₀ * (syrCycleMin n₀ k : ℝ) ^ B⌋₊).card : ℝ) ≤
      (syrCycleValFactorCount n₀ k r : ℝ) := by
    exact_mod_cast syracuse_cycle_sublevel_card_le_factorCount hodd hk hcyc hprim hspan
  have hfc_cap : (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * Real.exp (c₁ * R_cap ^ γ) := by
    refine le_trans hfc_hi ?_
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hc₁.le
    exact Real.rpow_le_rpow hr_pos.le hr_le_cap hγ0.le
  have hk_le_real : (k : ℝ) ≤ α⁻¹ * (A * Real.exp (c₁ * R_cap ^ γ)) := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans hq (le_trans hcard_le hfc_cap)) (inv_nonneg.mpr hα.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul
    exact hmul
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (α⁻¹ * (A * Real.exp (c₁ * R_cap ^ γ)))
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

/-- **Theorem 1.4(b) — Quantile Sub-Exponential Complexity `Set.Finite` (ZERO `n_max`!)**:
the set of primitive nontrivial odd Syracuse cycles `(n₀, k)` (with UNBOUNDED `n_max`) having even
an `α`-fraction below `C₀ * n_min ^ B` and sub-exponential factor complexity `p_C(r) ≤ A * exp(c₁ * r^γ)`
(`0 < γ < 1`) is `Set.Finite`! -/
theorem quantile_syracuse_cycle_subexp_complexity_finite {α C₀ B A c₁ γ : ℝ}
    (hα : 0 < α) (hC₀ : 1 ≤ C₀) (hB : 1 ≤ B) (hA : 1 ≤ A) (hc₁ : 0 < c₁)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      α * (p.2 : ℝ) ≤ ((syrSublevelSet p.1 p.2 ⌊C₀ * (syrCycleMin p.1 p.2 : ℝ) ^ B⌋₊).card : ℝ) ∧
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount p.1 p.2 r : ℝ) ≤ A * Real.exp (c₁ * (r : ℝ) ^ γ))} := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  rcases quantile_syracuse_cycle_subexp_complexity_period_le hα hC₀ hB hA hc₁ hγ0 hγ1 with ⟨K_max, hK⟩
  exact finite_pairs_of_period_bound_and_poly
    (P := fun n₀ k =>
      α * (k : ℝ) ≤ ((syrSublevelSet n₀ k ⌊C₀ * (syrCycleMin n₀ k : ℝ) ^ B⌋₊).card : ℝ) ∧
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * Real.exp (c₁ * (r : ℝ) ^ γ)))
    hc (by norm_num) (fun hn hodd hk hcyc => hper hn hodd hk hcyc)
    (fun hn hodd hk hcyc hprim hP => hK hn hodd hk hcyc hprim hP.1 hP.2)

/-- **Theorem 1.5 — Quantile Stretched-Exponential Polynomial-Complexity `Set.Finite` (ZERO `n_max`!)**:
for EVERY `α > 0`, `d : ℕ`, `A ≥ 1`, `c₀ > 0`, `δ > 0` with `δ * d < 100 / 839`, the set of
primitive nontrivial odd Syracuse cycles `(n₀, k)` (with UNBOUNDED `n_max`) having an `α`-fraction
below `n_min * exp(c₀ * n_min ^ δ)` and polynomial complexity `p_C(r) ≤ A * r ^ d` is `Set.Finite`! -/
theorem quantile_syracuse_cycle_poly_complexity_stretched_exp_period_le (d : ℕ) {α A c₀ δ : ℝ}
    (hα : 0 < α) (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hδ0 : 0 < δ) (hδd : δ * (d : ℝ) < (100 : ℝ) / 839) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      α * (k : ℝ) ≤
        ((syrSublevelSet n₀ k ⌊(syrCycleMin n₀ k : ℝ) * Real.exp (c₀ * (syrCycleMin n₀ k : ℝ) ^ δ)⌋₊).card : ℝ) →
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * (r : ℝ) ^ d) →
      k ≤ K_max := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  set gap : ℝ := (100 : ℝ) / 839 - δ * (d : ℝ)
  have hgap_pos : 0 < gap := sub_pos.mpr hδd
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set L_c : ℝ := (1 / δ + c₀) / Real.log 3 + 1
  have hL_pos : 0 < L_c := by positivity
  set M_cap : ℝ := ((α * c)⁻¹ * A * L_c ^ d) ^ (1 / gap)
  set K_cap : ℕ := ⌈α⁻¹ * (A * (L_c * M_cap ^ δ) ^ d)⌉₊ + 1
  refine ⟨K_cap, fun {n₀ k} hn hodd hk hcyc hprim hq hcomp => ?_⟩
  set nmin := syrCycleMin n₀ k
  have hnmin917 : 917505 ≤ nmin := syrCycleMin_ge_917505_qco hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by positivity
  have hnmin_ge1 : (1 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast (by omega : 1 ≤ nmin)
  set R : ℕ := ⌊(nmin : ℝ) * Real.exp (c₀ * (nmin : ℝ) ^ δ)⌋₊
  have hR_ge2 : 2 ≤ R := by
    have hexp1 : (1 : ℝ) ≤ Real.exp (c₀ * (nmin : ℝ) ^ δ) := Real.one_le_exp (by positivity)
    have h917 : (917505 : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast hnmin917
    exact Nat.le_floor (by push_cast; nlinarith)
  set r : ℕ := Nat.clog 3 R
  have hr1 : 1 ≤ r := Nat.clog_pos (by decide : 1 < 3) (by omega)
  have hR_le : R ≤ 3 ^ r := Nat.le_pow_clog (by decide : 1 < 3) R
  have h3prev : 3 ^ (r - 1) < R := Nat.pow_pred_clog_lt_self 3 (by omega)
  have hspan : R - nmin < 2 * 3 ^ r := by
    have : 0 < 3 ^ r := Nat.pow_pos (by decide); omega
  have hcard_le : ((syrSublevelSet n₀ k R).card : ℝ) ≤ (syrCycleValFactorCount n₀ k r : ℝ) := by
    exact_mod_cast syracuse_cycle_sublevel_card_le_factorCount hodd hk hcyc hprim hspan
  have hr_le : (r : ℝ) ≤ L_c * (nmin : ℝ) ^ δ := by
    have h3prevR : (3 : ℝ) ^ (r - 1) ≤ (nmin : ℝ) * Real.exp (c₀ * (nmin : ℝ) ^ δ) :=
      le_trans (by exact_mod_cast le_of_lt h3prev) (Nat.floor_le (by positivity))
    have hlog := Real.log_le_log (by positivity) h3prevR
    rw [Real.log_pow, Real.log_mul hnmin_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub hr1]; simp
    rw [hr1_cast] at hlog
    have hlogn_le : Real.log (nmin : ℝ) ≤ (nmin : ℝ) ^ δ / δ := log_le_rpow_div_qco hδ0 hnmin_pos
    have h1_le_n : (1 : ℝ) ≤ (nmin : ℝ) ^ δ := Real.one_le_rpow hnmin_ge1 hδ0.le
    have hdiv := div_le_div_of_nonneg_right hlog hlog3_pos.le
    rw [mul_div_cancel_right₀ _ hlog3_pos.ne'] at hdiv
    have hr_bound : (r : ℝ) ≤ ((1 / δ + c₀) * (nmin : ℝ) ^ δ) / Real.log 3 + 1 := by
      have hsum : Real.log (nmin : ℝ) + c₀ * (nmin : ℝ) ^ δ ≤ (1 / δ + c₀) * (nmin : ℝ) ^ δ := by
        have : (1 / δ + c₀) * (nmin : ℝ) ^ δ = (nmin : ℝ) ^ δ / δ + c₀ * (nmin : ℝ) ^ δ := by ring
        linarith
      have := div_le_div_of_nonneg_right hsum hlog3_pos.le
      linarith
    have hrew : ((1 / δ + c₀) * (nmin : ℝ) ^ δ) / Real.log 3 =
        ((1 / δ + c₀) / Real.log 3) * (nmin : ℝ) ^ δ := by ring
    rw [hrew] at hr_bound
    dsimp only [L_c]; nlinarith
  have hnmin_le_M : (nmin : ℝ) ≤ M_cap := by
    have hpoly := hper hn hodd hk hcyc
    have hfc_le := hcomp r hr1
    have hpow_r : (r : ℝ) ^ d ≤ L_c ^ d * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le d
      rw [mul_pow, ← Real.rpow_natCast ((nmin : ℝ) ^ δ) d, ← Real.rpow_mul hnmin_pos.le] at h1
      exact h1
    have hcomb : (α * c) * (nmin : ℝ) ^ ((100 : ℝ) / 839) ≤
        A * L_c ^ d * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
      have h1 : (α * c) * (nmin : ℝ) ^ ((100 : ℝ) / 839) ≤ α * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_left hpoly hα.le; linarith
      have h2 : A * (r : ℝ) ^ d ≤ A * L_c ^ d * (nmin : ℝ) ^ (δ * (d : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hpow_r (by linarith : 0 ≤ A); linarith
      linarith
    have hgap_le : (nmin : ℝ) ^ gap ≤ (α * c)⁻¹ * A * L_c ^ d := by
      have hpos_rhs : 0 < (nmin : ℝ) ^ (δ * (d : ℝ)) := Real.rpow_pos_of_pos hnmin_pos _
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (α * c)⁻¹))
        (inv_nonneg.mpr hpos_rhs.le)
      have hlhs : (α * c)⁻¹ * ((α * c) * (nmin : ℝ) ^ ((100 : ℝ) / 839)) *
          ((nmin : ℝ) ^ (δ * (d : ℝ)))⁻¹ = (nmin : ℝ) ^ gap := by
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul, ← div_eq_mul_inv,
            ← Real.rpow_sub hnmin_pos]
      have hrhs : (α * c)⁻¹ * (A * L_c ^ d * (nmin : ℝ) ^ (δ * (d : ℝ))) *
          ((nmin : ℝ) ^ (δ * (d : ℝ)))⁻¹ = (α * c)⁻¹ * A * L_c ^ d := by
        calc (α * c)⁻¹ * (A * L_c ^ d * (nmin : ℝ) ^ (δ * (d : ℝ))) * ((nmin : ℝ) ^ (δ * (d : ℝ)))⁻¹
            = ((α * c)⁻¹ * A * L_c ^ d) * ((nmin : ℝ) ^ (δ * (d : ℝ)) * ((nmin : ℝ) ^ (δ * (d : ℝ)))⁻¹) := by ring
          _ = (α * c)⁻¹ * A * L_c ^ d := by rw [mul_inv_cancel₀ hpos_rhs.ne', mul_one]
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hgap_le (by positivity : 0 ≤ 1 / gap)
    rw [← Real.rpow_mul hnmin_pos.le, mul_one_div_cancel hgap_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have hk_le_real : (k : ℝ) ≤ α⁻¹ * (A * (L_c * M_cap ^ δ) ^ d) := by
    have h1 : (nmin : ℝ) ^ δ ≤ M_cap ^ δ := Real.rpow_le_rpow hnmin_pos.le hnmin_le_M hδ0.le
    have h2 : (r : ℝ) ≤ L_c * M_cap ^ δ := le_trans hr_le (mul_le_mul_of_nonneg_left h1 hL_pos.le)
    have h3 : (r : ℝ) ^ d ≤ (L_c * M_cap ^ δ) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg r) h2 d
    have hfc_cap : (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * (L_c * M_cap ^ δ) ^ d :=
      le_trans (hcomp r hr1) (mul_le_mul_of_nonneg_left h3 (by linarith))
    have hmul := mul_le_mul_of_nonneg_left (le_trans hq (le_trans hcard_le hfc_cap)) (inv_nonneg.mpr hα.le)
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul
    exact hmul
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (α⁻¹ * (A * (L_c * M_cap ^ δ) ^ d))
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

theorem quantile_syracuse_cycle_poly_complexity_stretched_exp_finite (d : ℕ) {α A c₀ δ : ℝ}
    (hα : 0 < α) (hA : 1 ≤ A) (hc₀ : 0 < c₀) (hδ0 : 0 < δ) (hδd : δ * (d : ℝ) < (100 : ℝ) / 839) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      α * (p.2 : ℝ) ≤
        ((syrSublevelSet p.1 p.2 ⌊(syrCycleMin p.1 p.2 : ℝ) * Real.exp (c₀ * (syrCycleMin p.1 p.2 : ℝ) ^ δ)⌋₊).card : ℝ) ∧
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount p.1 p.2 r : ℝ) ≤ A * (r : ℝ) ^ d)} := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  rcases quantile_syracuse_cycle_poly_complexity_stretched_exp_period_le d hα hA hc₀ hδ0 hδd with ⟨K_max, hK⟩
  exact finite_pairs_of_period_bound_and_poly
    (P := fun n₀ k =>
      α * (k : ℝ) ≤
        ((syrSublevelSet n₀ k ⌊(syrCycleMin n₀ k : ℝ) * Real.exp (c₀ * (syrCycleMin n₀ k : ℝ) ^ δ)⌋₊).card : ℝ) ∧
      (∀ r : ℕ, 1 ≤ r → (syrCycleValFactorCount n₀ k r : ℝ) ≤ A * (r : ℝ) ^ d))
    hc (by norm_num) (fun hn hodd hk hcyc => hper hn hodd hk hcyc)
    (fun hn hodd hk hcyc hprim hP => hK hn hodd hk hcyc hprim hP.1 hP.2)

end SublevelMemoryAndQuantileComplexity

/-!
## 2. Local Quantile & Geometric-Mean Jensen Shannon / Order-1 Markov Entropy Engine (Zero `n_max`)
-/

section LocalEntropyAndGeomMean

private def wordProdWeightQ (q : ℕ → ℝ) (w : List ℕ) : ℝ :=
  (w.map q).prod

private def markovTailWeightQ (P : ℕ → ℕ → ℝ) : ℕ → List ℕ → ℝ
  | _, [] => 1
  | prev, b :: tl => P prev b * markovTailWeightQ P b tl

private def markovWordWeightQ (π : ℕ → ℝ) (P : ℕ → ℕ → ℝ) : List ℕ → ℝ
  | [] => 1
  | a :: tl => π a * markovTailWeightQ P a tl

private theorem avg_log_le_log_avg_finset {s : Finset ℕ} (hs : s.Nonempty) {f : ℕ → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) :
    ((1 : ℝ) / (s.card : ℝ)) * ∑ i ∈ s, Real.log (f i) ≤
      Real.log (((1 : ℝ) / (s.card : ℝ)) * ∑ i ∈ s, f i) := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  set μ : ℝ := ((1 : ℝ) / (s.card : ℝ)) * ∑ i ∈ s, f i
  have hμ_pos : 0 < μ := mul_pos (by positivity) (Finset.sum_pos hf hs)
  have hpt : ∀ i ∈ s, Real.log (f i) - Real.log μ ≤ f i / μ - 1 := fun i hi => by
    have hdiv : Real.log (f i / μ) ≤ f i / μ - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (hf i hi) hμ_pos)
    rwa [Real.log_div (hf i hi).ne' hμ_pos.ne'] at hdiv
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div] at hsum
  have hdiv_eq : (∑ i ∈ s, f i) / μ = (s.card : ℝ) := by
    dsimp only [μ]; field_simp [hc_pos.ne', (Finset.sum_pos hf hs).ne']
  rw [hdiv_eq, sub_self] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (s.card : ℝ))
  have hlhs : ((1 : ℝ) / (s.card : ℝ)) * (∑ i ∈ s, Real.log (f i) - (s.card : ℝ) * Real.log μ) =
      ((1 : ℝ) / (s.card : ℝ)) * ∑ i ∈ s, Real.log (f i) - Real.log μ := by
    field_simp [hc_pos.ne']
  linarith

private theorem sum_wordProdWeightQ_le_pow {A : Finset ℕ} {q : ℕ → ℝ}
    (hq_nn : ∀ a ∈ A, 0 ≤ q a) (r : ℕ) :
    ∀ F : Finset (List ℕ), (∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, a ∈ A) →
      ∑ w ∈ F, wordProdWeightQ q w ≤ (∑ a ∈ A, q a) ^ r := by
  induction r with
  | zero =>
    intro F hF
    have hsub : F ⊆ {[]} := by
      intro w hw; simp only [Finset.mem_singleton]
      exact List.eq_nil_of_length_eq_zero (hF w hw).1
    calc ∑ w ∈ F, wordProdWeightQ q w
        ≤ ∑ w ∈ ({[]} : Finset (List ℕ)), wordProdWeightQ q w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => by
            simp only [Finset.mem_singleton] at hw; subst hw; simp [wordProdWeightQ]
      _ = (∑ a ∈ A, q a) ^ 0 := by simp [wordProdWeightQ]
  | succ r ih =>
    intro F hF
    have hpart : ∑ w ∈ F, wordProdWeightQ q w =
        ∑ a ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some a), wordProdWeightQ q w := by
      rw [← Finset.sum_biUnion]
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro hw
          cases w with
          | nil => have := (hF [] hw).1; simp at this
          | cons a tl => exact ⟨a, (hF (a :: tl) hw).2 a (by simp), hw, by simp⟩
        · rintro ⟨_, _, hw, _⟩; exact hw
      · intro a _ b _ hab
        change Disjoint _ _; rw [Finset.disjoint_left]; intro w hwa hwb
        have ha := (Finset.mem_filter.mp hwa).2
        have hb := (Finset.mem_filter.mp hwb).2
        rw [ha] at hb; exact hab (Option.some.inj hb)
    rw [hpart, pow_succ', Finset.sum_mul]
    apply Finset.sum_le_sum; intro a ha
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
          simp only [List.tail_cons] at htl; rw [h1, h2, htl]
    have hsum_eq : ∑ w ∈ F.filter (fun w => w.head? = some a), wordProdWeightQ q w =
        q a * ∑ t ∈ Fa, wordProdWeightQ q t := by
      rw [Finset.mul_sum]; dsimp only [Fa]; rw [Finset.sum_image htail_inj]
      apply Finset.sum_congr rfl; intro w hw
      have hh := (Finset.mem_filter.mp hw).2
      cases w with
      | nil => simp at hh
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; simp [wordProdWeightQ]
    rw [hsum_eq]
    apply mul_le_mul_of_nonneg_left _ (hq_nn a ha)
    apply ih Fa; intro t ht
    rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
    have hwF := (Finset.mem_filter.mp hw).1
    have hh := (Finset.mem_filter.mp hw).2
    cases w with
    | nil => simp at hh
    | cons hd tl =>
      refine ⟨by simpa using (hF (hd :: tl) hwF).1,
              fun b hb => (hF (hd :: tl) hwF).2 b (List.mem_cons_of_mem hd hb)⟩

private theorem sum_markovTailWeightQ_le_one {A : Finset ℕ} {P : ℕ → ℕ → ℝ}
    (hP_nn : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ P a b)
    (hP_sum : ∀ a ∈ A, ∑ b ∈ A, P a b ≤ 1) :
    ∀ r : ℕ, ∀ prev ∈ A, ∀ F : Finset (List ℕ),
      (∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, a ∈ A) →
      ∑ w ∈ F, markovTailWeightQ P prev w ≤ 1 := by
  intro r; induction r with
  | zero =>
    intro prev _ F hF
    have hsub : F ⊆ {[]} := by
      intro w hw; simp only [Finset.mem_singleton]
      exact List.eq_nil_of_length_eq_zero (hF w hw).1
    calc ∑ w ∈ F, markovTailWeightQ P prev w
        ≤ ∑ w ∈ ({[]} : Finset (List ℕ)), markovTailWeightQ P prev w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w hw _ => by
            simp only [Finset.mem_singleton] at hw; subst hw; simp [markovTailWeightQ]
      _ = 1 := by simp [markovTailWeightQ]
  | succ r ih =>
    intro prev hprev F hF
    have hpart : ∑ w ∈ F, markovTailWeightQ P prev w =
        ∑ b ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some b), markovTailWeightQ P prev w := by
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
        change Disjoint _ _; rw [Finset.disjoint_left]; intro w hwa hwb
        have ha := (Finset.mem_filter.mp hwa).2
        have hb := (Finset.mem_filter.mp hwb).2
        rw [ha] at hb; exact hab (Option.some.inj hb)
    rw [hpart]
    calc ∑ b ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some b), markovTailWeightQ P prev w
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
          have hrew : ∑ w ∈ F.filter (fun w => w.head? = some b), markovTailWeightQ P prev w =
              P prev b * ∑ t ∈ Fb, markovTailWeightQ P b t := by
            rw [Finset.mul_sum]; dsimp only [Fb]; rw [Finset.sum_image hinj]
            apply Finset.sum_congr rfl; intro w hw
            have hh := (Finset.mem_filter.mp hw).2
            cases w with
            | nil => simp at hh
            | cons hd tl =>
              simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl
          rw [hrew]
          have hle1 : ∑ t ∈ Fb, markovTailWeightQ P b t ≤ 1 := by
            apply ih b hb Fb; intro t ht
            rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
            have hwF := (Finset.mem_filter.mp hw).1
            have hh := (Finset.mem_filter.mp hw).2
            cases w with
            | nil => simp at hh
            | cons hd tl =>
              refine ⟨by simpa using (hF (hd :: tl) hwF).1,
                      fun c hc => (hF (hd :: tl) hwF).2 c (List.mem_cons_of_mem hd hc)⟩
          have hmul := mul_le_mul_of_nonneg_left hle1 (hP_nn prev hprev b hb)
          simpa using hmul
      _ ≤ 1 := hP_sum prev hprev

private theorem sum_markovWordWeightQ_le_one {A : Finset ℕ} {π : ℕ → ℝ} {P : ℕ → ℕ → ℝ}
    (hπ_nn : ∀ a ∈ A, 0 ≤ π a) (hπ_sum : ∑ a ∈ A, π a ≤ 1)
    (hP_nn : ∀ a ∈ A, ∀ b ∈ A, 0 ≤ P a b) (hP_sum : ∀ a ∈ A, ∑ b ∈ A, P a b ≤ 1)
    {r : ℕ} (hr1 : 1 ≤ r) (F : Finset (List ℕ))
    (hF : ∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, a ∈ A) :
    ∑ w ∈ F, markovWordWeightQ π P w ≤ 1 := by
  have hpart : ∑ w ∈ F, markovWordWeightQ π P w =
      ∑ a ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some a), markovWordWeightQ π P w := by
    rw [← Finset.sum_biUnion]
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext w; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hw
        cases w with
        | nil => have := (hF [] hw).1; simp at this; omega
        | cons a tl => exact ⟨a, (hF (a :: tl) hw).2 a (by simp), hw, by simp⟩
      · rintro ⟨_, _, hw, _⟩; exact hw
    · intro a _ b _ hab
      change Disjoint _ _; rw [Finset.disjoint_left]; intro w hwa hwb
      have ha := (Finset.mem_filter.mp hwa).2
      have hb := (Finset.mem_filter.mp hwb).2
      rw [ha] at hb; exact hab (Option.some.inj hb)
  rw [hpart]
  calc ∑ a ∈ A, ∑ w ∈ F.filter (fun w => w.head? = some a), markovWordWeightQ π P w
      ≤ ∑ a ∈ A, π a := by
        apply Finset.sum_le_sum; intro a ha
        let Fa := (F.filter (fun w => w.head? = some a)).image List.tail
        have hinj : Set.InjOn List.tail ((F.filter (fun w => w.head? = some a)) : Set (List ℕ)) := by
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
        have hrew : ∑ w ∈ F.filter (fun w => w.head? = some a), markovWordWeightQ π P w =
            π a * ∑ t ∈ Fa, markovTailWeightQ P a t := by
          rw [Finset.mul_sum]; dsimp only [Fa]; rw [Finset.sum_image hinj]
          apply Finset.sum_congr rfl; intro w hw
          have hh := (Finset.mem_filter.mp hw).2
          cases w with
          | nil => simp at hh
          | cons hd tl =>
            simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl
        rw [hrew]
        have hle1 : ∑ t ∈ Fa, markovTailWeightQ P a t ≤ 1 := by
          apply sum_markovTailWeightQ_le_one hP_nn hP_sum (r - 1) a ha Fa
          intro t ht
          rcases Finset.mem_image.mp ht with ⟨w, hw, rfl⟩
          have hwF := (Finset.mem_filter.mp hw).1
          have hh := (Finset.mem_filter.mp hw).2
          cases w with
          | nil => simp at hh
          | cons hd tl =>
            have hlen := (hF (hd :: tl) hwF).1
            simp only [List.length_cons] at hlen
            refine ⟨by simp only [List.tail_cons]; omega, fun c hc => (hF (hd :: tl) hwF).2 c (List.mem_cons_of_mem hd hc)⟩
        have hmul := mul_le_mul_of_nonneg_left hle1 (hπ_nn a ha)
        simpa using hmul
    _ ≤ 1 := hπ_sum

private theorem sum_range_add_mod_eq_qco {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) (t : ℕ) :
    ∑ j ∈ Finset.range k, g ((j + t) % k) = ∑ i ∈ Finset.range k, g i := by
  refine Finset.sum_nbij (fun j => (j + t) % k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _; exact Finset.mem_range.mpr (Nat.mod_lt _ hk)
  · intro a ha b hb hab
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have hmod : Nat.ModEq k a b := Nat.ModEq.add_right_cancel' t hab
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hmod
  · intro y hy
    have hy' := Finset.mem_range.mp hy
    refine ⟨syrPredPos k t y, Finset.mem_range.mpr (syrPredPos_lt hk), syrPredPos_add_mod hk hy'⟩

private theorem log_wordProdWeightQ_syrValWord {n₀ k r : ℕ} {q : ℕ → ℝ}
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hq_pos : ∀ j < k, 0 < q (syracuseVal (syracuseIter j n₀))) (i : ℕ) :
    Real.log (wordProdWeightQ q (syrValWord n₀ r i)) =
      ∑ t ∈ Finset.range r, Real.log (q (syracuseVal (syracuseIter (i + t) n₀))) := by
  have hmem_pos : ∀ u : Fin r, 0 < q (syracuseVal (syracuseIter (i + u.1) n₀)) := fun u => by
    rw [← syracuseIter_mod_period_qco hcyc (i + u.1)]
    exact hq_pos _ (Nat.mod_lt _ hk)
  unfold wordProdWeightQ syrValWord
  rw [List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply]
  rw [Real.log_prod (fun u _ => (hmem_pos u).ne')]
  exact Fin.sum_univ_eq_sum_range (fun t => Real.log (q (syracuseVal (syracuseIter (i + t) n₀)))) r

private theorem log_markovTailWeightQ_eq {P : ℕ → ℕ → ℝ} :
    ∀ (prev : ℕ) (tl : List ℕ),
      (∀ u, u < tl.length → 0 < P (if u = 0 then prev else tl.getD (u - 1) 0) (tl.getD u 0)) →
      Real.log (markovTailWeightQ P prev tl) =
        ∑ u ∈ Finset.range tl.length,
          Real.log (P (if u = 0 then prev else tl.getD (u - 1) 0) (tl.getD u 0)) := by
  intro prev tl
  induction tl generalizing prev with
  | nil => intro _; simp [markovTailWeightQ]
  | cons b tl ih =>
    intro hpos
    have hp0 : 0 < P prev b := by simpa using hpos 0 (by simp)
    have hpos_tl : ∀ u, u < tl.length →
        0 < P (if u = 0 then b else tl.getD (u - 1) 0) (tl.getD u 0) := by
      intro u hu
      have h := hpos (u + 1) (by simp; omega)
      cases u with
      | zero => simpa using h
      | succ u' => simpa using h
    have htail_pos : 0 < markovTailWeightQ P b tl := by
      clear hp0 hpos ih
      induction tl generalizing b with
      | nil => simp [markovTailWeightQ]
      | cons c tl' ih' =>
        simp only [markovTailWeightQ]
        apply mul_pos
        · simpa using hpos_tl 0 (by simp)
        · apply ih' c; intro u hu
          have h := hpos_tl (u + 1) (by simp; omega)
          cases u with
          | zero => simpa using h
          | succ u' => simpa using h
    simp only [markovTailWeightQ, List.length_cons]
    rw [Real.log_mul hp0.ne' htail_pos.ne', ih b hpos_tl, Finset.sum_range_succ']
    simp only [↓reduceIte, List.getD_cons_zero, add_comm]
    congr 1
    apply Finset.sum_congr rfl; intro u hu
    cases u with
    | zero => simp
    | succ u' => simp

/-- **Theorem 2.1 — Local Sublevel Jensen Cross-Entropy Inequality (ZERO `n_max` Assumption!)**:
for ANY primitive odd Syracuse `k`-cycle, ANY cutoff `R` and `r : ℕ` with `R - syrCycleMin n₀ k < 2 * 3 ^ r`,
nonempty sublevel set `0 < |G(R)|`, and ANY sub-probability weight `q : ℕ → ℝ` (`0 < q(a_j)`, `∑_{a ∈ A} q a ≤ 1`):
`Real.log |G(R)| ≤ (k / |G(R)|) * r * (-(1 / k) * ∑_{j < k} log q(a_j))`! -/
theorem syracuse_cycle_sublevel_log_card_le_cross_entropy {n₀ k R r : ℕ} {q : ℕ → ℝ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r)
    (hG_pos : 0 < (syrSublevelSet n₀ k R).card)
    (hq_pos : ∀ j < k, 0 < q (syracuseVal (syracuseIter j n₀)))
    (hq_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, q a ≤ 1) :
    Real.log ((syrSublevelSet n₀ k R).card : ℝ) ≤
      ((k : ℝ) / ((syrSublevelSet n₀ k R).card : ℝ)) * (r : ℝ) *
        (-((1 : ℝ) / (k : ℝ)) *
          ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set G := syrSublevelSet n₀ k R
  let G' : Finset ℕ := G.image (syrPredPos k r)
  have hG_sub : G ⊆ Finset.range k := Finset.filter_subset _ _
  have hG'_sub : G' ⊆ Finset.range k := by
    intro i hi; rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (syrPredPos_lt hk)
  have hG'_card : G'.card = G.card :=
    Finset.card_image_of_injOn (syrPredPos_injOn hk |>.mono hG_sub)
  have hG'_ne : G'.Nonempty := Finset.card_pos.mp (by rw [hG'_card]; exact hG_pos)
  have hinj_G : Set.InjOn (syrBackwardWord n₀ k r) (G : Set ℕ) :=
    syracuse_cycle_sublevel_word_inj hodd hk hcyc hprim hspan
  have hinj_G' : Set.InjOn (fun i => syrValWord n₀ r i) (G' : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ hw
    rcases Finset.mem_image.mp hi₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨j₂, hj₂, rfl⟩
    have hj_eq : j₁ = j₂ := hinj_G hj₁ hj₂ hw
    rw [hj_eq]
  have hq_nn_A : ∀ a ∈ syrCycleValAlphabet n₀ k, 0 ≤ q a := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    exact le_of_lt (hq_pos j (Finset.mem_range.mp hj))
  have hq_le1 : ∀ j < k, q (syracuseVal (syracuseIter j n₀)) ≤ 1 := by
    intro j hj
    have hmem : syracuseVal (syracuseIter j n₀) ∈ syrCycleValAlphabet n₀ k :=
      Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    exact le_trans (Finset.single_le_sum hq_nn_A hmem) hq_sum
  have hsum_Q_le1 : ∑ i ∈ G', wordProdWeightQ q (syrValWord n₀ r i) ≤ 1 := by
    let F := G'.image (fun i => syrValWord n₀ r i)
    have heq : ∑ i ∈ G', wordProdWeightQ q (syrValWord n₀ r i) = ∑ w ∈ F, wordProdWeightQ q w :=
      (Finset.sum_image hinj_G').symm
    rw [heq]
    have hF_valid : ∀ w ∈ F, w.length = r ∧ ∀ a ∈ w, a ∈ syrCycleValAlphabet n₀ k := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
      refine ⟨by simp [syrValWord], fun a ha => ?_⟩
      rcases List.mem_ofFn.mp ha with ⟨u, rfl⟩
      refine Finset.mem_image.mpr ⟨(i + u.1) % k, Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
      rw [syracuseIter_mod_period_qco hcyc]
    exact le_trans (sum_wordProdWeightQ_le_pow hq_nn_A r F hF_valid)
      (pow_le_one₀ (Finset.sum_nonneg hq_nn_A) hq_sum)
  have hQ_pos : ∀ i ∈ G', 0 < wordProdWeightQ q (syrValWord n₀ r i) := by
    intro i _; unfold wordProdWeightQ syrValWord; apply List.prod_pos
    intro x hx; rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases List.mem_ofFn.mp ha with ⟨u, rfl⟩
    rw [← syracuseIter_mod_period_qco hcyc (i + u.1)]; exact hq_pos _ (Nat.mod_lt _ hk)
  have hjensen := avg_log_le_log_avg_finset hG'_ne hQ_pos
  have hG_posR : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_pos
  have hlog_ub : Real.log (((1 : ℝ) / (G'.card : ℝ)) * ∑ i ∈ G', wordProdWeightQ q (syrValWord n₀ r i)) ≤
      -Real.log (G.card : ℝ) := by
    have hsum_pos : 0 < ∑ i ∈ G', wordProdWeightQ q (syrValWord n₀ r i) := Finset.sum_pos hQ_pos hG'_ne
    have h1 : ((1 : ℝ) / (G'.card : ℝ)) * ∑ i ∈ G', wordProdWeightQ q (syrValWord n₀ r i) ≤
        (1 : ℝ) / (G.card : ℝ) := by
      rw [hG'_card]
      have := mul_le_mul_of_nonneg_left hsum_Q_le1 (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (G.card : ℝ))
      simpa using this
    calc Real.log (((1 : ℝ) / (G'.card : ℝ)) * ∑ i ∈ G', wordProdWeightQ q (syrValWord n₀ r i))
        ≤ Real.log ((1 : ℝ) / (G.card : ℝ)) := Real.log_le_log (by positivity) h1
      _ = -Real.log (G.card : ℝ) := by rw [one_div, Real.log_inv]
  -- Non-negativity of `-log Q(w_i)` lets us extend `G' ⊆ range k` to ALL `range k`!
  have hneg_nn : ∀ i ∈ Finset.range k, 0 ≤ -Real.log (wordProdWeightQ q (syrValWord n₀ r i)) := by
    intro i _
    rw [log_wordProdWeightQ_syrValWord hk hcyc hq_pos i, ← Finset.sum_neg_distrib]
    apply Finset.sum_nonneg; intro t _
    have hle : q (syracuseVal (syracuseIter (i + t) n₀)) ≤ 1 := by
      rw [← syracuseIter_mod_period_qco hcyc (i + t)]; exact hq_le1 _ (Nat.mod_lt _ hk)
    have hpos : 0 < q (syracuseVal (syracuseIter (i + t) n₀)) := by
      rw [← syracuseIter_mod_period_qco hcyc (i + t)]; exact hq_pos _ (Nat.mod_lt _ hk)
    linarith [Real.log_nonpos hpos.le hle]
  have hext : ∑ i ∈ G', -Real.log (wordProdWeightQ q (syrValWord n₀ r i)) ≤
      ∑ i ∈ Finset.range k, -Real.log (wordProdWeightQ q (syrValWord n₀ r i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hG'_sub fun i hi _ => hneg_nn i hi
  have hfull_eval :
      ∑ i ∈ Finset.range k, -Real.log (wordProdWeightQ q (syrValWord n₀ r i)) =
      (r : ℝ) * (-∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀)))) := by
    have hrew : ∑ i ∈ Finset.range k, Real.log (wordProdWeightQ q (syrValWord n₀ r i)) =
        (r : ℝ) * ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) := by
      have h1 : ∑ i ∈ Finset.range k, Real.log (wordProdWeightQ q (syrValWord n₀ r i)) =
          ∑ i ∈ Finset.range k, ∑ t ∈ Finset.range r, Real.log (q (syracuseVal (syracuseIter (i + t) n₀))) :=
        Finset.sum_congr rfl fun i _ => log_wordProdWeightQ_syrValWord hk hcyc hq_pos i
      rw [h1, Finset.sum_comm]
      have hinner : ∀ t ∈ Finset.range r,
          ∑ i ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter (i + t) n₀))) =
          ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) := by
        intro t _
        have hc : ∑ i ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter (i + t) n₀))) =
            ∑ i ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter ((i + t) % k) n₀))) :=
          Finset.sum_congr rfl fun i _ => by rw [syracuseIter_mod_period_qco hcyc]
        rw [hc]
        exact sum_range_add_mod_eq_qco hk (fun j => Real.log (q (syracuseVal (syracuseIter j n₀)))) t
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_neg_distrib, hrew]; ring
  have hlogG_le : Real.log (G.card : ℝ) ≤
      ((1 : ℝ) / (G.card : ℝ)) * ∑ i ∈ G', -Real.log (wordProdWeightQ q (syrValWord n₀ r i)) := by
    have hcomb := le_trans hjensen hlog_ub
    rw [hG'_card] at hcomb
    rw [Finset.sum_neg_distrib]; linarith
  have hstep := le_trans hlogG_le
    (mul_le_mul_of_nonneg_left (le_trans hext (le_of_eq hfull_eval)) (by positivity : (0 : ℝ) ≤ 1 / (G.card : ℝ)))
  have hrhs_eq :
      ((1 : ℝ) / (G.card : ℝ)) *
        ((r : ℝ) * (-∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))))) =
      ((k : ℝ) / (G.card : ℝ)) * (r : ℝ) *
        (-((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀)))) := by
    field_simp [hG_posR.ne', hk_pos.ne']
  rwa [hrhs_eq] at hstep

/-- **Corollary 2.2 — Local Sublevel Empirical Shannon-Entropy Inequality (ZERO `n_max`!)**:
`Real.log |G(R)| ≤ (k / |G(R)|) * r * syrCycleEmpEntropy n₀ k`! -/
theorem syracuse_cycle_sublevel_log_card_le_emp_entropy {n₀ k R r : ℕ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r)
    (hG_pos : 0 < (syrSublevelSet n₀ k R).card) :
    Real.log ((syrSublevelSet n₀ k R).card : ℝ) ≤
      ((k : ℝ) / ((syrSublevelSet n₀ k R).card : ℝ)) * (r : ℝ) * syrCycleEmpEntropy n₀ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hq_pos : ∀ j < k, 0 < syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀)) := fun j hj => by
    unfold syrCycleValFreq
    apply div_pos _ hk_pos
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, rfl⟩⟩)
  have hpart_eq : (syrCycleValAlphabet n₀ k).biUnion
      (fun a => (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)) =
      Finset.range k := by
    ext j; simp only [Finset.mem_biUnion, Finset.mem_filter, syrCycleValAlphabet, Finset.mem_image]
    constructor
    · rintro ⟨_, _, hj, _⟩; exact hj
    · intro hj; exact ⟨syracuseVal (syracuseIter j n₀), ⟨j, hj, rfl⟩, hj, rfl⟩
  have hdisj : Set.PairwiseDisjoint (syrCycleValAlphabet n₀ k : Set ℕ)
      (fun a => (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)) := by
    intro a _ b _ hab
    change Disjoint _ _; rw [Finset.disjoint_left]; intro j hja hjb
    exact hab ((Finset.mem_filter.mp hja).2.symm.trans (Finset.mem_filter.mp hjb).2)
  have hq_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, syrCycleValFreq n₀ k a ≤ 1 := by
    unfold syrCycleValFreq; rw [← Finset.sum_div, div_le_one hk_pos]
    have hcard : ∑ a ∈ syrCycleValAlphabet n₀ k,
        ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)).card = k := by
      rw [← Finset.card_biUnion hdisj, hpart_eq, Finset.card_range]
    exact_mod_cast le_of_eq hcard
  have hcross := syracuse_cycle_sublevel_log_card_le_cross_entropy hodd hk hcyc hprim hspan hG_pos hq_pos hq_sum
  have hgroup : ((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀))) =
      ∑ a ∈ syrCycleValAlphabet n₀ k, syrCycleValFreq n₀ k a * Real.log (syrCycleValFreq n₀ k a) := by
    have hpart : ∑ j ∈ Finset.range k, Real.log (syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀))) =
        ∑ a ∈ syrCycleValAlphabet n₀ k,
          (((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a)).card : ℝ) *
            Real.log (syrCycleValFreq n₀ k a) := by
      conv_lhs => rw [← hpart_eq]
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl; intro a _
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a),
          Real.log (syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀))) =
          ∑ _ ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = a),
            Real.log (syrCycleValFreq n₀ k a) :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    rw [hpart, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    unfold syrCycleValFreq; ring
  have hrhs : -((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (syrCycleValFreq n₀ k (syracuseVal (syracuseIter j n₀))) =
      syrCycleEmpEntropy n₀ k := by
    unfold syrCycleEmpEntropy; rw [← hgroup]; ring
  rwa [hrhs] at hcross

/-- **Theorem 2.3 — Local Sublevel Order-1 Markov Cross-Entropy Inequality (ZERO `n_max`!)**:
for ANY primitive odd `k`-cycle, ANY `R`, `1 ≤ r` with `R - syrCycleMin n₀ k < 2 * 3 ^ r`,
nonempty `G(R)`, and ANY sub-stochastic Markov model `(π, P)` on `syrCycleValAlphabet n₀ k`:
`log |G(R)| ≤ (k / |G(R)|) * (H_π + (r - 1) * H_P)`! -/
theorem syracuse_cycle_sublevel_log_card_le_markov_cross_entropy {n₀ k R r : ℕ}
    {π : ℕ → ℝ} {P : ℕ → ℕ → ℝ}
    (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hr1 : 1 ≤ r)
    (hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r)
    (hG_pos : 0 < (syrSublevelSet n₀ k R).card)
    (hπ_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, 0 < π a)
    (hπ_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, π a ≤ 1)
    (hP_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, ∀ b ∈ syrCycleValAlphabet n₀ k, 0 < P a b)
    (hP_sum : ∀ a ∈ syrCycleValAlphabet n₀ k, ∑ b ∈ syrCycleValAlphabet n₀ k, P a b ≤ 1) :
    Real.log ((syrSublevelSet n₀ k R).card : ℝ) ≤
      ((k : ℝ) / ((syrSublevelSet n₀ k R).card : ℝ)) *
        ((-((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
         ((r - 1 : ℕ) : ℝ) *
           (-((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k,
             Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set A := syrCycleValAlphabet n₀ k
  have hmemA : ∀ m : ℕ, syracuseVal (syracuseIter m n₀) ∈ A := fun m => by
    rw [← syracuseIter_mod_period_qco hcyc m]
    exact Finset.mem_image.mpr ⟨m % k, Finset.mem_range.mpr (Nat.mod_lt m hk), rfl⟩
  set G := syrSublevelSet n₀ k R
  let G' : Finset ℕ := G.image (syrPredPos k r)
  have hG_sub : G ⊆ Finset.range k := Finset.filter_subset _ _
  have hG'_sub : G' ⊆ Finset.range k := by
    intro i hi; rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩
    exact Finset.mem_range.mpr (syrPredPos_lt hk)
  have hG'_card : G'.card = G.card :=
    Finset.card_image_of_injOn (syrPredPos_injOn hk |>.mono hG_sub)
  have hG'_ne : G'.Nonempty := Finset.card_pos.mp (by rw [hG'_card]; exact hG_pos)
  have hinj_G : Set.InjOn (syrBackwardWord n₀ k r) (G : Set ℕ) :=
    syracuse_cycle_sublevel_word_inj hodd hk hcyc hprim hspan
  have hinj_G' : Set.InjOn (fun i => syrValWord n₀ r i) (G' : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ hw
    rcases Finset.mem_image.mp hi₁ with ⟨j₁, hj₁, rfl⟩
    rcases Finset.mem_image.mp hi₂ with ⟨j₂, hj₂, rfl⟩
    rw [hinj_G hj₁ hj₂ hw]
  have hsum_le1 : ∑ i ∈ G', markovWordWeightQ π P (syrValWord n₀ r i) ≤ 1 := by
    let F := G'.image (fun i => syrValWord n₀ r i)
    have heq : ∑ i ∈ G', markovWordWeightQ π P (syrValWord n₀ r i) =
        ∑ w ∈ F, markovWordWeightQ π P w := (Finset.sum_image hinj_G').symm
    rw [heq]
    apply sum_markovWordWeightQ_le_one (fun a ha => (hπ_pos a ha).le) hπ_sum
      (fun a ha b hb => (hP_pos a ha b hb).le) hP_sum hr1 F
    intro w hw; rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    refine ⟨by simp [syrValWord], fun a ha => ?_⟩
    rcases List.mem_ofFn.mp ha with ⟨u, rfl⟩; exact hmemA (i + u.1)
  have hword_cons : ∀ i : ℕ,
      syrValWord n₀ r i =
        syracuseVal (syracuseIter i n₀) :: syrValWord n₀ (r - 1) (i + 1) := by
    intro i
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    simp only [syrValWord]
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    congr 1; exact congrArg List.ofFn (funext fun u => by congr 2; omega)
  have hlog_word : ∀ i : ℕ,
      0 < markovWordWeightQ π P (syrValWord n₀ r i) ∧
      Real.log (markovWordWeightQ π P (syrValWord n₀ r i)) =
        Real.log (π (syracuseVal (syracuseIter i n₀))) +
          ∑ u ∈ Finset.range (r - 1),
            Real.log (P (syracuseVal (syracuseIter (i + u) n₀))
                        (syracuseVal (syracuseIter (i + u + 1) n₀))) := by
    intro i
    rw [hword_cons i]; simp only [markovWordWeightQ]
    set tl := syrValWord n₀ (r - 1) (i + 1)
    have htl_len : tl.length = r - 1 := by simp [tl, syrValWord]
    have htl_getD : ∀ u < r - 1, tl.getD u 0 = syracuseVal (syracuseIter (i + 1 + u) n₀) := by
      intro u hu
      have hget : tl[u]? = some (syracuseVal (syracuseIter (i + 1 + u) n₀)) := by
        simp [tl, syrValWord, hu]
      rw [List.getD_eq_getElem?_getD, hget]; rfl
    have hstep_eq : ∀ u < tl.length,
        (if u = 0 then syracuseVal (syracuseIter i n₀) else tl.getD (u - 1) 0) =
          syracuseVal (syracuseIter (i + u) n₀) ∧
        tl.getD u 0 = syracuseVal (syracuseIter (i + u + 1) n₀) := by
      intro u hu
      rw [htl_len] at hu
      refine ⟨?_, ?_⟩
      · cases u with
        | zero => simp
        | succ u' =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [htl_getD u' (by omega)]; congr 2; omega
      · rw [htl_getD u hu]; congr 2; omega
    have hpos_tl : ∀ u < tl.length,
        0 < P (if u = 0 then syracuseVal (syracuseIter i n₀) else tl.getD (u - 1) 0) (tl.getD u 0) := by
      intro u hu; rcases hstep_eq u hu with ⟨h1, h2⟩; rw [h1, h2]
      exact hP_pos _ (hmemA _) _ (hmemA _)
    have htail_pos : 0 < markovTailWeightQ P (syracuseVal (syracuseIter i n₀)) tl := by
      have h1 : ∀ (prev : ℕ) (l : List ℕ),
          (∀ u < l.length, 0 < P (if u = 0 then prev else l.getD (u - 1) 0) (l.getD u 0)) →
          0 < markovTailWeightQ P prev l := by
        intro prev l; induction l generalizing prev with
        | nil => intro _; simp [markovTailWeightQ]
        | cons b l' ih' =>
          intro hp; simp only [markovTailWeightQ]
          apply mul_pos (by simpa using hp 0 (by simp))
          apply ih' b; intro u hu
          have h := hp (u + 1) (by simp; omega)
          cases u with | zero => simpa using h | succ u' => simpa using h
      exact h1 _ _ hpos_tl
    have hpi_pos : 0 < π (syracuseVal (syracuseIter i n₀)) := hπ_pos _ (hmemA i)
    refine ⟨mul_pos hpi_pos htail_pos, ?_⟩
    rw [Real.log_mul hpi_pos.ne' htail_pos.ne', log_markovTailWeightQ_eq _ tl hpos_tl, htl_len]
    congr 1; apply Finset.sum_congr rfl; intro u hu
    rcases hstep_eq u (by rw [htl_len]; exact Finset.mem_range.mp hu) with ⟨h1, h2⟩
    rw [h1, h2]
  have hQ_pos : ∀ i ∈ G', 0 < markovWordWeightQ π P (syrValWord n₀ r i) := fun i _ => (hlog_word i).1
  have hjensen := avg_log_le_log_avg_finset hG'_ne hQ_pos
  have hG_posR : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_pos
  have hlog_ub : Real.log (((1 : ℝ) / (G'.card : ℝ)) * ∑ i ∈ G', markovWordWeightQ π P (syrValWord n₀ r i)) ≤
      -Real.log (G.card : ℝ) := by
    have hsum_pos : 0 < ∑ i ∈ G', markovWordWeightQ π P (syrValWord n₀ r i) := Finset.sum_pos hQ_pos hG'_ne
    have h1 : ((1 : ℝ) / (G'.card : ℝ)) * ∑ i ∈ G', markovWordWeightQ π P (syrValWord n₀ r i) ≤
        (1 : ℝ) / (G.card : ℝ) := by
      rw [hG'_card]
      have := mul_le_mul_of_nonneg_left hsum_le1 (by positivity : (0 : ℝ) ≤ 1 / (G.card : ℝ))
      simpa using this
    calc Real.log (((1 : ℝ) / (G'.card : ℝ)) * ∑ i ∈ G', markovWordWeightQ π P (syrValWord n₀ r i))
        ≤ Real.log ((1 : ℝ) / (G.card : ℝ)) := Real.log_le_log (by positivity) h1
      _ = -Real.log (G.card : ℝ) := by rw [one_div, Real.log_inv]
  -- Non-negativity of `-log (markovWordWeightQ π P w_i)` extends `G'` to ALL `range k`!
  have hneg_nn : ∀ i ∈ Finset.range k, 0 ≤ -Real.log (markovWordWeightQ π P (syrValWord n₀ r i)) := by
    intro i _
    rw [(hlog_word i).2, neg_add, ← Finset.sum_neg_distrib]
    apply add_nonneg
    · have hle1 : π (syracuseVal (syracuseIter i n₀)) ≤ 1 :=
        le_trans (Finset.single_le_sum (fun a ha => (hπ_pos a ha).le) (hmemA i)) hπ_sum
      linarith [Real.log_nonpos (hπ_pos _ (hmemA i)).le hle1]
    · apply Finset.sum_nonneg; intro u _
      have hle1 : P (syracuseVal (syracuseIter (i + u) n₀)) (syracuseVal (syracuseIter (i + u + 1) n₀)) ≤ 1 :=
        le_trans (Finset.single_le_sum (fun b hb => (hP_pos _ (hmemA _) b hb).le) (hmemA _)) (hP_sum _ (hmemA _))
      linarith [Real.log_nonpos (hP_pos _ (hmemA _) _ (hmemA _)).le hle1]
  have hext : ∑ i ∈ G', -Real.log (markovWordWeightQ π P (syrValWord n₀ r i)) ≤
      ∑ i ∈ Finset.range k, -Real.log (markovWordWeightQ π P (syrValWord n₀ r i)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hG'_sub fun i hi _ => hneg_nn i hi
  have hfull_eval :
      ∑ i ∈ Finset.range k, -Real.log (markovWordWeightQ π P (syrValWord n₀ r i)) =
      (-∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
      ((r - 1 : ℕ) : ℝ) *
        (-∑ j ∈ Finset.range k,
          Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀)))) := by
    have hrew : ∑ i ∈ Finset.range k, Real.log (markovWordWeightQ π P (syrValWord n₀ r i)) =
        (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
        ((r - 1 : ℕ) : ℝ) *
          ∑ j ∈ Finset.range k,
            Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) := by
      have h1 : ∑ i ∈ Finset.range k, Real.log (markovWordWeightQ π P (syrValWord n₀ r i)) =
          (∑ i ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter i n₀)))) +
          ∑ i ∈ Finset.range k, ∑ u ∈ Finset.range (r - 1),
            Real.log (P (syracuseVal (syracuseIter (i + u) n₀))
                        (syracuseVal (syracuseIter (i + u + 1) n₀))) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (hlog_word i).2
      rw [h1]; congr 1
      rw [Finset.sum_comm]
      have hinner : ∀ u ∈ Finset.range (r - 1),
          ∑ i ∈ Finset.range k,
            Real.log (P (syracuseVal (syracuseIter (i + u) n₀))
                        (syracuseVal (syracuseIter (i + u + 1) n₀))) =
          ∑ j ∈ Finset.range k,
            Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))) := by
        intro u _
        have hc : ∑ i ∈ Finset.range k,
            Real.log (P (syracuseVal (syracuseIter (i + u) n₀))
                        (syracuseVal (syracuseIter (i + u + 1) n₀))) =
            ∑ i ∈ Finset.range k,
              Real.log (P (syracuseVal (syracuseIter ((i + u) % k) n₀))
                          (syracuseVal (syracuseIter (((i + u) % k) + 1) n₀))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [syracuseIter_mod_period_qco hcyc (i + u)]
          have hsucc : syracuseIter ((i + u) % k + 1) n₀ = syracuseIter (i + u + 1) n₀ := by
            rw [← syracuseIter_mod_period_qco hcyc ((i + u) % k + 1),
                ← syracuseIter_mod_period_qco hcyc (i + u + 1), Nat.mod_add_mod]
          rw [hsucc]
        rw [hc]
        exact sum_range_add_mod_eq_qco hk
          (fun j => Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀)))) u
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_neg_distrib, hrew]; ring
  have hlogG_le : Real.log (G.card : ℝ) ≤
      ((1 : ℝ) / (G.card : ℝ)) * ∑ i ∈ G', -Real.log (markovWordWeightQ π P (syrValWord n₀ r i)) := by
    have hcomb := le_trans hjensen hlog_ub
    rw [hG'_card] at hcomb
    rw [Finset.sum_neg_distrib]; linarith
  have hstep := le_trans hlogG_le
    (mul_le_mul_of_nonneg_left (le_trans hext (le_of_eq hfull_eval)) (by positivity : (0 : ℝ) ≤ 1 / (G.card : ℝ)))
  have hrhs_eq :
      ((1 : ℝ) / (G.card : ℝ)) *
        ((-∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
         ((r - 1 : ℕ) : ℝ) *
           (-∑ j ∈ Finset.range k,
             Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))))) =
      ((k : ℝ) / (G.card : ℝ)) *
        ((-((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) +
         ((r - 1 : ℕ) : ℝ) *
           (-((1 : ℝ) / (k : ℝ)) * ∑ j ∈ Finset.range k,
             Real.log (P (syracuseVal (syracuseIter j n₀)) (syracuseVal (syracuseIter (j + 1) n₀))))) := by
    field_simp [hG_posR.ne', hk_pos.ne']
  rwa [hrhs_eq] at hstep

/-- **Theorem 2.4 — 1-Line Log-Markov Quantile Lemma (ZERO `n_max` Assumption!)**:
if a `k`-cycle has bounded geometric mean `syrCycleAvgLogRatio n₀ k ≤ L` (`0 ≤ L`, equivalently
`(∏ n_j)^(1/k) ≤ e^L * n_min`), then for EVERY `θ > 0`, at least `(1 - θ) * k` steps satisfy
`syracuseIter j n₀ ≤ ⌊exp(L / θ) * n_min⌋₊`! -/
theorem log_markov_sublevel_card_ge {n₀ k : ℕ} {L θ : ℝ}
    (hodd : Odd n₀) (hk : 0 < k) (hL : 0 ≤ L) (hθ0 : 0 < θ)
    (havg : syrCycleAvgLogRatio n₀ k ≤ L) :
    (1 - θ) * (k : ℝ) ≤
      ((syrSublevelSet n₀ k ⌊Real.exp (L / θ) * (syrCycleMin n₀ k : ℝ)⌋₊).card : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnmin_pos_nat : 0 < syrCycleMin n₀ k := by
    rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
    rw [← hj]; rcases syracuseIter_odd hodd j with ⟨m, hm⟩; omega
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := Nat.cast_pos.mpr hnmin_pos_nat
  set R : ℕ := ⌊Real.exp (L / θ) * (syrCycleMin n₀ k : ℝ)⌋₊
  set G := syrSublevelSet n₀ k R
  set B := (Finset.range k).filter (fun j => ¬ syracuseIter j n₀ ≤ R)
  have hcard_split : G.card + B.card = k := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.range k)
      (fun j => syracuseIter j n₀ ≤ R) (fun _ => (1 : ℕ))
    simpa [G, B, syrSublevelSet] using this
  have hlog_nn : ∀ j ∈ Finset.range k,
      0 ≤ Real.log ((syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) := fun j hj => by
    apply Real.log_nonneg
    rw [one_le_div hnmin_pos]
    exact_mod_cast syrCycleMin_le (Finset.mem_range.mp hj)
  have hB_gt : ∀ j ∈ B, L / θ < Real.log ((syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) := by
    intro j hj
    have hnot : R < syracuseIter j n₀ := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
    have hlt_R : Real.exp (L / θ) * (syrCycleMin n₀ k : ℝ) < (syracuseIter j n₀ : ℝ) := by
      have h1 : Real.exp (L / θ) * (syrCycleMin n₀ k : ℝ) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (R : ℝ) + 1 ≤ (syracuseIter j n₀ : ℝ) := by exact_mod_cast hnot
      linarith
    have hdiv : Real.exp (L / θ) < (syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ) :=
      (lt_div_iff₀ hnmin_pos).mpr hlt_R
    have hlog := Real.log_lt_log (Real.exp_pos _) hdiv
    rwa [Real.log_exp] at hlog
  have hB_card_le : (B.card : ℝ) ≤ θ * (k : ℝ) := by
    rcases eq_or_lt_of_le hL with rfl | hL_pos
    · have hB_empty : B.card = 0 := by
        by_contra hne
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
        have hgt := hB_gt j hj
        rw [zero_div] at hgt
        have hsum_pos : 0 < ∑ i ∈ Finset.range k,
            Real.log ((syracuseIter i n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) :=
          lt_of_lt_of_le hgt (Finset.single_le_sum hlog_nn (Finset.mem_filter.mp hj).1)
        unfold syrCycleAvgLogRatio at havg
        have : 0 < ((1 : ℝ) / (k : ℝ)) *
            ∑ i ∈ Finset.range k, Real.log ((syracuseIter i n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) :=
          mul_pos (by positivity) hsum_pos
        linarith
      rw [hB_empty, Nat.cast_zero]; positivity
    · have hsum_B : (B.card : ℝ) * (L / θ) ≤
          ∑ j ∈ B, Real.log ((syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) := by
        calc (B.card : ℝ) * (L / θ) = ∑ _ ∈ B, (L / θ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ B, Real.log ((syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) :=
            Finset.sum_le_sum fun j hj => le_of_lt (hB_gt j hj)
      have hsum_all : ∑ j ∈ B, Real.log ((syracuseIter j n₀ : ℝ) / (syrCycleMin n₀ k : ℝ)) ≤
          (k : ℝ) * L := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun j => ¬ syracuseIter j n₀ ≤ R) (Finset.range k)) fun j hj _ => hlog_nn j hj
        unfold syrCycleAvgLogRatio at havg
        have hmul := mul_le_mul_of_nonneg_left havg hk_pos.le
        rw [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at hmul
        exact le_trans hle hmul
      have hcomb : (B.card : ℝ) * (L / θ) ≤ (k : ℝ) * L := le_trans hsum_B hsum_all
      have hLt_pos : 0 < L / θ := div_pos hL_pos hθ0
      have hdiv := (le_div_iff₀ hLt_pos).mpr hcomb
      have hrhs : (k : ℝ) * L / (L / θ) = θ * (k : ℝ) := by field_simp [hL_pos.ne', hθ0.ne']
      rwa [hrhs] at hdiv
  have hsplitR : (G.card : ℝ) + (B.card : ℝ) = (k : ℝ) := by exact_mod_cast hcard_split
  linarith

/-- Generic Zero-`n_max` Geometric-Mean Entropy-vs-Period Finiteness Engine (`κ = 7.39`):
for EVERY `L ≥ 0`, `B₀ ≥ 0`, `0 ≤ H₁ < (100 / 839) * log 3`, picks `θ` small enough that
`H₁ / (1 - θ) < (100 / 839) * log 3` (preserving 100% of the threshold with ZERO loss!) and
produces `K_max` bounding `k` for every primitive cycle with `syrCycleAvgLogRatio n₀ k ≤ L`
and local entropy bound `log |G(R)| ≤ (k / |G(R)|) * (B₀ + r * H₁)`! -/
private theorem k_le_of_geomMean_entropy_739 {L B₀ H₁ : ℝ}
    (hL : 0 ≤ L) (hB₀ : 0 ≤ B₀) (hH₁_nn : 0 ≤ H₁) (hH₁_lt : H₁ < (100 : ℝ) * Real.log 3 / 839) :
    ∃ (θ : ℝ) (K_max : ℕ), 0 < θ ∧ θ < 1 ∧
      ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
        syrCycleAvgLogRatio n₀ k ≤ L →
        (let R := ⌊Real.exp (L / θ) * (syrCycleMin n₀ k : ℝ)⌋₊
         let r := Nat.clog 3 R
         Real.log ((syrSublevelSet n₀ k R).card : ℝ) ≤
           ((k : ℝ) / ((syrSublevelSet n₀ k R).card : ℝ)) * (B₀ + (r : ℝ) * H₁)) →
        k ≤ K_max := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set T : ℝ := (100 : ℝ) * Real.log 3 / 839
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  set gap : ℝ := T - H₁
  have hgap_pos : 0 < gap := sub_pos.mpr hH₁_lt
  set θ : ℝ := gap / (2 * T)
  have hθ0 : 0 < θ := div_pos hgap_pos (by positivity)
  have hθ_le_half : θ ≤ 1 / 2 := by
    dsimp only [θ, gap]; rw [div_le_iff₀ (by positivity)]; linarith
  have hθ1 : θ < 1 := by linarith
  have h1mθ_pos : 0 < 1 - θ := by linarith
  have hH_eff_lt : H₁ / (1 - θ) < T := by
    rw [div_lt_iff₀ h1mθ_pos]
    have hmul : (1 - θ) * T = T - gap / 2 := by dsimp only [θ]; field_simp [hT_pos.ne']
    dsimp only [gap] at hmul ⊢; linarith
  have hden_pos : 0 < (100 : ℝ) / 839 - (H₁ / (1 - θ)) / Real.log 3 := by
    have : (H₁ / (1 - θ)) / Real.log 3 < (100 : ℝ) / 839 := by
      rw [div_lt_iff₀ hlog3_pos]; dsimp only [T] at hH_eff_lt; linarith
    linarith
  set C_eff : ℝ := Real.exp (L / θ)
  have hC_ge1 : 1 ≤ C_eff := Real.one_le_exp (div_nonneg hL hθ0.le)
  have hC_pos : 0 < C_eff := Real.exp_pos _
  set A_const : ℝ := Real.log (3 * C_eff) / Real.log 3
  set M_log : ℝ :=
    (B₀ / (1 - θ) - Real.log ((1 - θ) * c) + A_const * (H₁ / (1 - θ))) /
      ((100 : ℝ) / 839 - (H₁ / (1 - θ)) / Real.log 3)
  set K_cap : ℕ :=
    ⌈(1 - θ)⁻¹ * Real.exp (B₀ / (1 - θ) + (M_log / Real.log 3 + A_const) * (H₁ / (1 - θ)))⌉₊ + 1
  refine ⟨θ, K_cap, hθ0, hθ1, fun {n₀ k} hn hodd hk hcyc havg hent => ?_⟩
  set R : ℕ := ⌊C_eff * (syrCycleMin n₀ k : ℝ)⌋₊
  set r : ℕ := Nat.clog 3 R
  set G := syrSublevelSet n₀ k R
  have hnmin917 : 917505 ≤ syrCycleMin n₀ k := syrCycleMin_ge_917505_qco hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by positivity
  have hR_ge2 : 2 ≤ R := by
    have h917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hnmin917
    exact Nat.le_floor (by push_cast; nlinarith)
  have hr1 : 1 ≤ r := Nat.clog_pos (by decide : 1 < 3) (by omega)
  have h3prev : 3 ^ (r - 1) < R := Nat.pow_pred_clog_lt_self 3 (by omega)
  have hr_le : (r : ℝ) ≤ Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_const := by
    have h3r : (3 : ℝ) ^ r ≤ 3 * C_eff * (syrCycleMin n₀ k : ℝ) := by
      have h3eq : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h1 : (3 : ℝ) ^ (r - 1) ≤ (R : ℝ) := by exact_mod_cast le_of_lt h3prev
      have h2 : (R : ℝ) ≤ C_eff * (syrCycleMin n₀ k : ℝ) := Nat.floor_le (by positivity)
      rw [h3eq]; linarith
    have hlog := Real.log_le_log (by positivity) h3r
    rw [Real.log_pow, Real.log_mul (by positivity) hnmin_pos.ne'] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlog3_pos.le
    rw [mul_div_cancel_right₀ _ hlog3_pos.ne', add_div] at hdiv
    dsimp only [A_const]; linarith
  have hG_ge : (1 - θ) * (k : ℝ) ≤ (G.card : ℝ) := log_markov_sublevel_card_ge hodd hk hL hθ0 havg
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := lt_of_lt_of_le (mul_pos h1mθ_pos hk_pos) hG_ge
  have hkG_le : (k : ℝ) / (G.card : ℝ) ≤ (1 : ℝ) / (1 - θ) := by
    rw [div_le_div_iff₀ hG_pos h1mθ_pos]; linarith
  have hent_eff : Real.log (G.card : ℝ) ≤ B₀ / (1 - θ) + (r : ℝ) * (H₁ / (1 - θ)) := by
    have hbr_nn : 0 ≤ B₀ + (r : ℝ) * H₁ := by positivity
    have h1 := mul_le_mul_of_nonneg_right hkG_le hbr_nn
    have hrew : (1 : ℝ) / (1 - θ) * (B₀ + (r : ℝ) * H₁) = B₀ / (1 - θ) + (r : ℝ) * (H₁ / (1 - θ)) := by ring
    linarith [hent, h1, hrew]
  have hlogG_lo : Real.log ((1 - θ) * c) + ((100 : ℝ) / 839) * Real.log (syrCycleMin n₀ k : ℝ) ≤
      Real.log (G.card : ℝ) := by
    have hpoly := hper hn hodd hk hcyc
    have h1 : ((1 - θ) * c) * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 839) ≤ (G.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpoly h1mθ_pos.le; linarith
    have hlog := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow hnmin_pos] at hlog
  have hH_eff_nn : 0 ≤ H₁ / (1 - θ) := div_nonneg hH₁_nn h1mθ_pos.le
  have hlogn_le : Real.log (syrCycleMin n₀ k : ℝ) ≤ M_log := by
    have hcomb : Real.log ((1 - θ) * c) + ((100 : ℝ) / 839) * Real.log (syrCycleMin n₀ k : ℝ) ≤
        B₀ / (1 - θ) + (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_const) * (H₁ / (1 - θ)) := by
      have hmul := mul_le_mul_of_nonneg_right hr_le hH_eff_nn
      linarith
    dsimp only [M_log]; rw [le_div_iff₀ hden_pos]
    have hrew : Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 * (H₁ / (1 - θ)) =
        Real.log (syrCycleMin n₀ k : ℝ) * ((H₁ / (1 - θ)) / Real.log 3) := by ring
    linarith
  have hr_ub : (r : ℝ) ≤ M_log / Real.log 3 + A_const := by
    have := div_le_div_of_nonneg_right hlogn_le hlog3_pos.le; linarith
  have hG_le : (G.card : ℝ) ≤ Real.exp (B₀ / (1 - θ) + (M_log / Real.log 3 + A_const) * (H₁ / (1 - θ))) := by
    have h1 : Real.log (G.card : ℝ) ≤ B₀ / (1 - θ) + (M_log / Real.log 3 + A_const) * (H₁ / (1 - θ)) := by
      have := mul_le_mul_of_nonneg_right hr_ub hH_eff_nn; linarith
    have hexp := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hG_pos] at hexp
  have hk_le_real : (k : ℝ) ≤
      (1 - θ)⁻¹ * Real.exp (B₀ / (1 - θ) + (M_log / Real.log 3 + A_const) * (H₁ / (1 - θ))) := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hG_ge hG_le) (inv_nonneg.mpr h1mθ_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ h1mθ_pos.ne', one_mul] at h1
    exact h1
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil
      ((1 - θ)⁻¹ * Real.exp (B₀ / (1 - θ) + (M_log / Real.log 3 + A_const) * (H₁ / (1 - θ))))
    dsimp only [K_cap]; push_cast; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

private theorem syracuseExpSum_div_k_sub_one_le_qco {n₀ k : ℕ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    (syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1 ≤ 584965 / 1000000 := by
  have hgap := syracuse_cycle_log_gap_lt_k_div_three_min hn hodd hk hcyc
  have hnmin917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by
    exact_mod_cast syrCycleMin_ge_917505_qco hn hodd hk hcyc
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : (k : ℝ) / (3 * (syrCycleMin n₀ k : ℝ)) ≤ (k : ℝ) / (3 * 917505) :=
    div_le_div_of_nonneg_left hk_pos.le (by norm_num) (by linarith)
  have h2 := log2_gt_693147_qco
  have h3 := log3_lt_1098613_qco
  have hS_nn : (0 : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) := Nat.cast_nonneg _
  have hS_ub : (syracuseExpSum k n₀ : ℝ) ≤ (1584965 / 1000000 : ℝ) * (k : ℝ) := by nlinarith
  have hdiv := (div_le_iff₀ hk_pos).mpr hS_ub
  linarith

/-- **Theorem 2.5 — Zero-`n_max` Geometric-Mean Family A1 `{1, B}` (`B ≥ 22`) Finiteness**:
for EVERY `C₀ ≥ 1` and EVERY `B ≥ 22`, the set of primitive nontrivial `{1, B}`-cycles having
bounded geometric mean `∏_{j < k} n_j ≤ (C₀ * n_min)^k` (ZERO upper bound on `n_max`!) is `Set.Finite`! -/
theorem geomMean_syracuse_cycle_twoVal_ge22_period_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {B : ℕ} (hB : 22 ≤ B) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) ≤ (C₀ * (syrCycleMin n₀ k : ℝ)) ^ k →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = B) →
      k ≤ K_max := by
  set p₀ : ℝ := 2786 / 100000
  set H₁ : ℝ := p₀ * Real.log (1 / p₀) + (1 - p₀) * Real.log (1 / (1 - p₀))
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁, p₀]
    have h1 : 0 ≤ Real.log (1 / (2786 / 100000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (1 - (2786 / 100000 : ℝ))) := Real.log_nonneg (by norm_num)
    positivity
  have hH₁_ub : H₁ < 128 / 1000 := by
    dsimp only [H₁, p₀]
    have hlog_p : Real.log (1 / (2786 / 100000 : ℝ)) < 2 * Real.log 2 + 2 * Real.log 3 := by
      have hp : (1 : ℝ) / (2786 / 100000 : ℝ) < (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 := by norm_num
      have hl := Real.log_lt_log (by norm_num) hp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
      push_cast at hl; linarith
    have hlog_1mp : Real.log (1 / (1 - (2786 / 100000 : ℝ))) ≤ 1 / (1 - (2786 / 100000 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 := log2_lt_693148_qco; have h3 := log3_lt_1098613_qco
    linarith
  have hH₁_lt : H₁ < (100 : ℝ) * Real.log 3 / 839 := by linarith [log3_gt_1098612_qco]
  have hL_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  rcases k_le_of_geomMean_entropy_739 (L := Real.log C₀) (B₀ := 0) hL_nn le_rfl hH₁_nn hH₁_lt with
    ⟨θ, K_max, hθ0, hθ1, hK_max⟩
  refine ⟨K_max, fun {n₀ k} hn hodd hk hcyc hprim hgm hval => ?_⟩
  have havg : syrCycleAvgLogRatio n₀ k ≤ Real.log C₀ := by
    rw [syrCycleAvgLogRatio_le_iff_prod_le hodd hk, Real.exp_log (by linarith)]
    exact hgm
  apply hK_max hn hodd hk hcyc havg
  dsimp only
  set R : ℕ := ⌊Real.exp (Real.log C₀ / θ) * (syrCycleMin n₀ k : ℝ)⌋₊
  set r : ℕ := Nat.clog 3 R
  have hG_ge : (1 - θ) * (k : ℝ) ≤ ((syrSublevelSet n₀ k R).card : ℝ) :=
    log_markov_sublevel_card_ge hodd hk hL_nn hθ0 havg
  have hG_pos : 0 < (syrSublevelSet n₀ k R).card := by
    have : (0 : ℝ) < ((syrSublevelSet n₀ k R).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr hk)) hG_ge
    exact_mod_cast this
  have hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r := by
    have hR_le : R ≤ 3 ^ r := Nat.le_pow_clog (by decide : 1 < 3) R
    have : 0 < 3 ^ r := Nat.pow_pos (by decide); omega
  let q : ℕ → ℝ := fun a => if a = 1 then 1 - p₀ else p₀
  have hBne1 : B ≠ 1 := by omega
  have hA_sub : syrCycleValAlphabet n₀ k ⊆ {1, B} := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rcases hval j (Finset.mem_range.mp hj) with h1 | hB' <;> simp [*]
  have hq_pos : ∀ j < k, 0 < q (syracuseVal (syracuseIter j n₀)) := fun _ _ => by
    dsimp only [q, p₀]; split_ifs <;> norm_num
  have hq_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, q a ≤ 1 := by
    calc ∑ a ∈ syrCycleValAlphabet n₀ k, q a
        ≤ ∑ a ∈ ({1, B} : Finset ℕ), q a :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by dsimp only [q, p₀]; split_ifs <;> norm_num
      _ = 1 := by rw [Finset.sum_pair hBne1.symm]; simp [q, hBne1]
  have hcross := syracuse_cycle_sublevel_log_card_le_cross_entropy hodd hk hcyc hprim hspan hG_pos hq_pos hq_sum
  set cB : ℕ := ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B)).card
  have hcB_le : (cB : ℝ) / (k : ℝ) ≤ p₀ := by
    have hSk := syracuseExpSum_div_k_sub_one_le_qco hn hodd hk hcyc
    have hSge : k ≤ syracuseExpSum k n₀ := by
      rw [syracuseExpSum_eq_sum]
      calc k = ∑ _ ∈ Finset.range k, 1 := by simp
        _ ≤ ∑ j ∈ Finset.range k, syracuseVal (syracuseIter j n₀) :=
          Finset.sum_le_sum fun j _ => syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd j))
    have hsum_ge : (B - 1 : ℕ) * cB ≤ syracuseExpSum k n₀ - k := by
      have h1 : ∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) - 1) = syracuseExpSum k n₀ - k := by
        have hadd : ∑ j ∈ Finset.range k, ((syracuseVal (syracuseIter j n₀) - 1) + 1) = syracuseExpSum k n₀ := by
          rw [syracuseExpSum_eq_sum]
          refine Finset.sum_congr rfl fun j _ =>
            Nat.sub_add_cancel (syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd j)))
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hadd; omega
      rw [← h1]
      calc (B - 1) * cB = ∑ _ ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B), (B - 1) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B),
              (syracuseVal (syracuseIter j n₀) - 1) :=
            Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
        _ ≤ ∑ j ∈ Finset.range k, (syracuseVal (syracuseIter j n₀) - 1) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h21 : (21 : ℝ) * (cB : ℝ) ≤ (syracuseExpSum k n₀ : ℝ) - (k : ℝ) := by
      have hR : ((21 * cB : ℕ) : ℝ) ≤ ((syracuseExpSum k n₀ - k : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_trans (Nat.mul_le_mul_right cB (by omega)) hsum_ge)
      rw [Nat.cast_mul, Nat.cast_sub hSge] at hR; push_cast at hR; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hdiv := div_le_div_of_nonneg_right h21 hk_pos.le
    rw [sub_div, div_self hk_pos.ne', mul_div_assoc] at hdiv
    dsimp only [p₀]; linarith
  have hsum_log : -((1 : ℝ) / (k : ℝ)) *
      ∑ j ∈ Finset.range k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
      ((cB : ℝ) / (k : ℝ)) * Real.log (1 / p₀) + (1 - (cB : ℝ) / (k : ℝ)) * Real.log (1 / (1 - p₀)) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range k)
      (fun j => syracuseVal (syracuseIter j n₀) = B)
      (fun j => Real.log (q (syracuseVal (syracuseIter j n₀))))
    have h1 : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B),
        Real.log (q (syracuseVal (syracuseIter j n₀))) = (cB : ℝ) * Real.log p₀ := by
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B),
          Real.log (q (syracuseVal (syracuseIter j n₀))) =
          ∑ _ ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) = B), Real.log p₀ :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]; simp [q, hBne1]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
    have hcard : cB + ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B)).card = k := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.range k)
        (fun j => syracuseVal (syracuseIter j n₀) = B) (fun _ => (1 : ℕ))
      simpa [cB] using this
    have h2 : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B),
        Real.log (q (syracuseVal (syracuseIter j n₀))) = ((k : ℝ) - (cB : ℝ)) * Real.log (1 - p₀) := by
      have hc : ∑ j ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B),
          Real.log (q (syracuseVal (syracuseIter j n₀))) =
          ∑ _ ∈ (Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B), Real.log (1 - p₀) :=
        Finset.sum_congr rfl fun j hj => by
          have h1' : syracuseVal (syracuseIter j n₀) = 1 :=
            (hval j (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)).resolve_right (Finset.mem_filter.mp hj).2
          rw [h1']; simp [q]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hcR : (((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B)).card : ℝ) =
          (k : ℝ) - (cB : ℝ) := by
        have : ((cB + ((Finset.range k).filter (fun j => syracuseVal (syracuseIter j n₀) ≠ B)).card : ℕ) : ℝ) =
            (k : ℝ) := by exact_mod_cast hcard
        push_cast at this; linarith
      rw [hcR]
    have hl1 : Real.log (1 / p₀) = -Real.log p₀ := by rw [one_div, Real.log_inv]
    have hl2 : Real.log (1 / (1 - p₀)) = -Real.log (1 - p₀) := by rw [one_div, Real.log_inv]
    rw [← hsplit, h1, h2, hl1, hl2]; field_simp [(Nat.cast_pos.mpr hk).ne']; ring
  rw [hsum_log] at hcross
  have hlog_le : Real.log (1 / (1 - p₀)) ≤ Real.log (1 / p₀) :=
    Real.log_le_log (by dsimp only [p₀]; norm_num) (by dsimp only [p₀]; norm_num)
  have hle : ((cB : ℝ) / (k : ℝ)) * Real.log (1 / p₀) + (1 - (cB : ℝ) / (k : ℝ)) * Real.log (1 / (1 - p₀)) ≤ H₁ := by
    dsimp only [H₁]; nlinarith
  rw [zero_add, mul_assoc] at *
  exact le_trans hcross (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r)) (by positivity))

theorem geomMean_syracuse_cycle_twoVal_ge22_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {B : ℕ} (hB : 22 ≤ B) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      (∏ j ∈ Finset.range p.2, (syracuseIter j p.1 : ℝ)) ≤ (C₀ * (syrCycleMin p.1 p.2 : ℝ)) ^ p.2 ∧
      (∀ j < p.2, syracuseVal (syracuseIter j p.1) = 1 ∨ syracuseVal (syracuseIter j p.1) = B)} := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  rcases geomMean_syracuse_cycle_twoVal_ge22_period_le hC₀ hB with ⟨K_max, hK⟩
  exact finite_pairs_of_period_bound_and_poly
    (P := fun n₀ k =>
      (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) ≤ (C₀ * (syrCycleMin n₀ k : ℝ)) ^ k ∧
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = B))
    hc (by norm_num) (fun hn hodd hk hcyc => hper hn hodd hk hcyc)
    (fun hn hodd hk hcyc hprim hP => hK hn hodd hk hcyc hprim hP.1 hP.2)

/-- **Theorem 2.6 — Zero-`n_max` Geometric-Mean Infinite-Alphabet `{1} ∪ [B, ∞)` (`B ≥ 32`) Finiteness**:
for EVERY `C₀ ≥ 1` and EVERY `B ≥ 32`, the set of primitive nontrivial cycles with
`a_j ∈ {1} ∪ [B, ∞)` and bounded geometric mean `∏_{j < k} n_j ≤ (C₀ * n_min)^k` (ZERO `n_max` bound!)
is `Set.Finite`! -/
theorem geomMean_syracuse_cycle_ge32_tail_period_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {B : ℕ} (hB : 32 ≤ B) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) ≤ (C₀ * (syrCycleMin n₀ k : ℝ)) ^ k →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ B ≤ syracuseVal (syracuseIter j n₀)) →
      k ≤ K_max := by
  set lam : ℝ := 207 / 250
  set Z : ℝ := 1 + lam ^ (31 : ℕ) / (1 - lam)
  have hZ_pos : 0 < Z := by dsimp only [Z, lam]; positivity
  set H₁ : ℝ := Real.log Z + (584965 / 1000000 : ℝ) * Real.log (1 / lam)
  have hH₁_nn : 0 ≤ H₁ := by
    have hZ1 : 1 ≤ Z := by dsimp only [Z, lam]; norm_num
    have hlZ : 0 ≤ Real.log Z := Real.log_nonneg hZ1
    have hll : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (by dsimp only [lam]; norm_num)
    dsimp only [H₁]; positivity
  have hH₁_ub : H₁ < 128 / 1000 := by
    have hlogZ : Real.log Z ≤ Z - 1 := Real.log_le_sub_one_of_pos hZ_pos
    have hZ_sub : Z - 1 ≤ 168 / 10000 := by dsimp only [Z, lam]; norm_num
    have hlog_lam : Real.log (1 / lam) ≤ 5 * Real.log 2 - 3 * Real.log 3 + 126 / 6624 := by
      have hfac : 1 / lam = ((2 : ℝ) ^ 5 / (3 : ℝ) ^ 3) * (6750 / 6624 : ℝ) := by dsimp only [lam]; norm_num
      rw [hfac, Real.log_mul (by positivity) (by norm_num),
          Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      push_cast; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6750 / 6624)]
    have h2 := log2_lt_693148_qco; have h3 := log3_gt_1098612_qco
    have hlog_lam_ub : Real.log (1 / lam) ≤ 189 / 1000 := by linarith
    have hlogZ_ub : Real.log Z ≤ 168 / 10000 := le_trans hlogZ hZ_sub
    calc H₁ = Real.log Z + (584965 / 1000000 : ℝ) * Real.log (1 / lam) := rfl
      _ ≤ 168 / 10000 + (584965 / 1000000 : ℝ) * (189 / 1000) :=
          add_le_add hlogZ_ub (mul_le_mul_of_nonneg_left hlog_lam_ub (by norm_num))
      _ < 128 / 1000 := by norm_num
  have hH₁_lt : H₁ < (100 : ℝ) * Real.log 3 / 839 := by linarith [log3_gt_1098612_qco]
  have hL_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  rcases k_le_of_geomMean_entropy_739 (L := Real.log C₀) (B₀ := 0) hL_nn le_rfl hH₁_nn hH₁_lt with
    ⟨θ, K_max, hθ0, hθ1, hK_max⟩
  refine ⟨K_max, fun {n₀ k} hn hodd hk hcyc hprim hgm hval => ?_⟩
  have havg : syrCycleAvgLogRatio n₀ k ≤ Real.log C₀ := by
    rw [syrCycleAvgLogRatio_le_iff_prod_le hodd hk, Real.exp_log (by linarith)]; exact hgm
  apply hK_max hn hodd hk hcyc havg
  dsimp only
  set R : ℕ := ⌊Real.exp (Real.log C₀ / θ) * (syrCycleMin n₀ k : ℝ)⌋₊
  set r : ℕ := Nat.clog 3 R
  have hG_ge : (1 - θ) * (k : ℝ) ≤ ((syrSublevelSet n₀ k R).card : ℝ) :=
    log_markov_sublevel_card_ge hodd hk hL_nn hθ0 havg
  have hG_pos : 0 < (syrSublevelSet n₀ k R).card := by
    have : (0 : ℝ) < ((syrSublevelSet n₀ k R).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr hk)) hG_ge
    exact_mod_cast this
  have hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r := by
    have hR_le : R ≤ 3 ^ r := Nat.le_pow_clog (by decide : 1 < 3) R
    have : 0 < 3 ^ r := Nat.pow_pos (by decide); omega
  let q : ℕ → ℝ := fun a => if a = 1 then 1 / Z else if 32 ≤ a then lam ^ (a - 1) / Z else 0
  set A := syrCycleValAlphabet n₀ k
  have hq_pos : ∀ j < k, 0 < q (syracuseVal (syracuseIter j n₀)) := fun j hj => by
    rcases hval j hj with h1 | hB'
    · rw [h1]; simp only [q, ↓reduceIte]; positivity
    · have hne1 : syracuseVal (syracuseIter j n₀) ≠ 1 := by omega
      have h32 : 32 ≤ syracuseVal (syracuseIter j n₀) := by omega
      simp only [q, hne1, ↓reduceIte, h32]; dsimp only [lam]; positivity
  have hq_sum : ∑ a ∈ A, q a ≤ 1 := by
    set M : ℕ := A.sup id + 1
    have hsub : A ⊆ insert 1 ((Finset.range M).filter (fun a => 32 ≤ a)) := by
      intro a ha; rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      rcases hval j (Finset.mem_range.mp hj) with h1 | hB'
      · rw [h1]; exact Finset.mem_insert_self 1 _
      · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩)
        have hle : syracuseVal (syracuseIter j n₀) ≤ A.sup id := Finset.le_sup (f := id) ha
        omega
    have hnn : ∀ a ∈ insert 1 ((Finset.range M).filter (fun a => 32 ≤ a)), 0 ≤ q a := by
      intro a _; dsimp only [q, lam]; split_ifs <;> positivity
    have h1notmem : (1 : ℕ) ∉ (Finset.range M).filter (fun a => 32 ≤ a) := by simp
    have htail : ∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), q a ≤ lam ^ (31 : ℕ) / (1 - lam) / Z := by
      have heq : ∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), q a =
          (∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), lam ^ (a - 1)) / Z := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun a ha => ?_
        have ha32 : 32 ≤ a := (Finset.mem_filter.mp ha).2
        have hne1 : a ≠ 1 := by omega
        simp only [q, hne1, ↓reduceIte, ha32]
      rw [heq]; refine div_le_div_of_nonneg_right ?_ hZ_pos.le
      have hshift : ∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), lam ^ (a - 1) =
          ∑ t ∈ ((Finset.range M).filter (fun a => 32 ≤ a)).image (fun a => a - 32), lam ^ (31 + t) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun a ha => ?_
          have ha32 : 32 ≤ a := (Finset.mem_filter.mp ha).2; congr 1; omega
        · intro a ha b hb hab
          have ha32 := (Finset.mem_filter.mp ha).2; have hb32 := (Finset.mem_filter.mp hb).2
          dsimp only at hab; omega
      rw [hshift]
      have hsub_rng : ((Finset.range M).filter (fun a => 32 ≤ a)).image (fun a => a - 32) ⊆ Finset.range M := by
        intro t ht; rcases Finset.mem_image.mp ht with ⟨a, ha, rfl⟩
        have haM := Finset.mem_range.mp (Finset.mem_filter.mp ha).1; exact Finset.mem_range.mpr (by omega)
      have hle_full : ∑ t ∈ ((Finset.range M).filter (fun a => 32 ≤ a)).image (fun a => a - 32), lam ^ (31 + t) ≤
          ∑ t ∈ Finset.range M, lam ^ (31 + t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by dsimp only [lam]; positivity
      have hgeom : ∑ t ∈ Finset.range M, lam ^ (31 + t) ≤ lam ^ (31 : ℕ) / (1 - lam) := by
        have hfac : ∑ t ∈ Finset.range M, lam ^ (31 + t) = lam ^ (31 : ℕ) * ∑ t ∈ Finset.range M, lam ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => pow_add lam 31 t
        rw [hfac, div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by dsimp only [lam]; positivity)
        have hgs := geom_sum_mul lam M
        rw [le_div_iff₀ (by dsimp only [lam]; norm_num)]
        have : 0 ≤ lam ^ M := by dsimp only [lam]; positivity
        linarith
      exact le_trans hle_full hgeom
    calc ∑ a ∈ A, q a
        ≤ ∑ a ∈ insert 1 ((Finset.range M).filter (fun a => 32 ≤ a)), q a :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ => hnn a ha
      _ = (1 : ℝ) / Z + ∑ a ∈ (Finset.range M).filter (fun a => 32 ≤ a), q a := by
          rw [Finset.sum_insert h1notmem]; simp [q]
      _ ≤ (1 : ℝ) / Z + lam ^ (31 : ℕ) / (1 - lam) / Z := by linarith
      _ = 1 := by rw [← add_div]; exact div_self hZ_pos.ne'
  have hcross := syracuse_cycle_sublevel_log_card_le_cross_entropy hodd hk hcyc hprim hspan hG_pos hq_pos hq_sum
  have hpt_log : ∀ j < k, Real.log (q (syracuseVal (syracuseIter j n₀))) =
      -Real.log Z - ((syracuseVal (syracuseIter j n₀) : ℝ) - 1) * Real.log (1 / lam) := by
    intro j hj
    rcases hval j hj with h1 | hB'
    · rw [h1]; simp [q, one_div, Real.log_inv]
    · have hne1 : syracuseVal (syracuseIter j n₀) ≠ 1 := by omega
      have h32 : 32 ≤ syracuseVal (syracuseIter j n₀) := by omega
      simp only [q, hne1, ↓reduceIte, h32]
      rw [Real.log_div (by dsimp only [lam]; positivity) hZ_pos.ne', Real.log_pow, one_div, Real.log_inv]
      have hsub : ((syracuseVal (syracuseIter j n₀) - 1 : ℕ) : ℝ) = (syracuseVal (syracuseIter j n₀) : ℝ) - 1 := by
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
    rw [hSsum]; field_simp [(Nat.cast_pos.mpr hk).ne']; ring
  rw [hsum_log] at hcross
  have hSk := syracuseExpSum_div_k_sub_one_le_qco hn hodd hk hcyc
  have hlam_nn : 0 ≤ Real.log (1 / lam) := Real.log_nonneg (by dsimp only [lam]; norm_num)
  have hle : Real.log Z + ((syracuseExpSum k n₀ : ℝ) / (k : ℝ) - 1) * Real.log (1 / lam) ≤ H₁ := by
    dsimp only [H₁]; nlinarith
  rw [zero_add, mul_assoc] at *
  exact le_trans hcross (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg r)) (by positivity))

theorem geomMean_syracuse_cycle_ge32_tail_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {B : ℕ} (hB : 32 ≤ B) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      (∏ j ∈ Finset.range p.2, (syracuseIter j p.1 : ℝ)) ≤ (C₀ * (syrCycleMin p.1 p.2 : ℝ)) ^ p.2 ∧
      (∀ j < p.2, syracuseVal (syracuseIter j p.1) = 1 ∨ B ≤ syracuseVal (syracuseIter j p.1))} := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  rcases geomMean_syracuse_cycle_ge32_tail_period_le hC₀ hB with ⟨K_max, hK⟩
  exact finite_pairs_of_period_bound_and_poly
    (P := fun n₀ k =>
      (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) ≤ (C₀ * (syrCycleMin n₀ k : ℝ)) ^ k ∧
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ B ≤ syracuseVal (syracuseIter j n₀)))
    hc (by norm_num) (fun hn hodd hk hcyc => hper hn hodd hk hcyc)
    (fun hn hodd hk hcyc hprim hP => hK hn hodd hk hcyc hprim hP.1 hP.2)

/-- **Theorem 2.7 — Zero-`n_max` Geometric-Mean Sticky `{1, 2}` Linear-Run-Count Finiteness**:
for EVERY `C₀ ≥ 1`, the set of primitive nontrivial `{1, 2}`-cycles with bounded geometric mean
`∏_{j < k} n_j ≤ (C₀ * n_min)^k` (ZERO `n_max` bound!) and `syrCycleTransitionCount n₀ k ≤ (28/1000) * k`
is `Set.Finite`! -/
theorem geomMean_syracuse_cycle_sticky_binary_period_le {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ K_max : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) ≤ (C₀ * (syrCycleMin n₀ k : ℝ)) ^ k →
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2) →
      (syrCycleTransitionCount n₀ k : ℝ) ≤ (28 / 1000 : ℝ) * (k : ℝ) →
      k ≤ K_max := by
  set q₀ : ℝ := 28 / 1000
  set H₁ : ℝ := q₀ * Real.log (1 / q₀) + (1 - q₀) * Real.log (1 / (1 - q₀))
  have hH₁_nn : 0 ≤ H₁ := by
    dsimp only [H₁, q₀]
    have h1 : 0 ≤ Real.log (1 / (28 / 1000 : ℝ)) := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (1 / (1 - (28 / 1000 : ℝ))) := Real.log_nonneg (by norm_num)
    positivity
  have hH₁_ub : H₁ < 129 / 1000 := by
    dsimp only [H₁, q₀]
    have hlog_q : Real.log (1 / (28 / 1000 : ℝ)) < 2 * Real.log 2 + 2 * Real.log 3 := by
      have hp : (1 : ℝ) / (28 / 1000 : ℝ) < (2 : ℝ) ^ 2 * (3 : ℝ) ^ 2 := by norm_num
      have hl := Real.log_lt_log (by norm_num) hp
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hl
      push_cast at hl; linarith
    have hlog_1mq : Real.log (1 / (1 - (28 / 1000 : ℝ))) ≤ 1 / (1 - (28 / 1000 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h2 := log2_lt_693148_qco; have h3 := log3_lt_1098613_qco
    linarith
  have hH₁_lt : H₁ < (100 : ℝ) * Real.log 3 / 839 := by linarith [log3_gt_1098612_qco]
  have hL_nn : 0 ≤ Real.log C₀ := Real.log_nonneg hC₀
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases k_le_of_geomMean_entropy_739 (L := Real.log C₀) (B₀ := Real.log 2) hL_nn hlog2_nn hH₁_nn hH₁_lt with
    ⟨θ, K_max, hθ0, hθ1, hK_max⟩
  refine ⟨K_max, fun {n₀ k} hn hodd hk hcyc hprim hgm h12 htrans => ?_⟩
  have havg : syrCycleAvgLogRatio n₀ k ≤ Real.log C₀ := by
    rw [syrCycleAvgLogRatio_le_iff_prod_le hodd hk, Real.exp_log (by linarith)]; exact hgm
  apply hK_max hn hodd hk hcyc havg
  dsimp only
  set R : ℕ := ⌊Real.exp (Real.log C₀ / θ) * (syrCycleMin n₀ k : ℝ)⌋₊
  set r : ℕ := Nat.clog 3 R
  have hnmin917 : 917505 ≤ syrCycleMin n₀ k := syrCycleMin_ge_917505_qco hn hodd hk hcyc
  have hR_ge2 : 2 ≤ R := by
    have h1 : (1 : ℝ) ≤ Real.exp (Real.log C₀ / θ) := Real.one_le_exp (div_nonneg hL_nn hθ0.le)
    have h917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hnmin917
    exact Nat.le_floor (by push_cast; nlinarith)
  have hr1 : 1 ≤ r := Nat.clog_pos (by decide : 1 < 3) (by omega)
  have hG_ge : (1 - θ) * (k : ℝ) ≤ ((syrSublevelSet n₀ k R).card : ℝ) :=
    log_markov_sublevel_card_ge hodd hk hL_nn hθ0 havg
  have hG_pos : 0 < (syrSublevelSet n₀ k R).card := by
    have : (0 : ℝ) < ((syrSublevelSet n₀ k R).card : ℝ) :=
      lt_of_lt_of_le (mul_pos (by linarith) (Nat.cast_pos.mpr hk)) hG_ge
    exact_mod_cast this
  have hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r := by
    have hR_le : R ≤ 3 ^ r := Nat.le_pow_clog (by decide : 1 < 3) R
    have : 0 < 3 ^ r := Nat.pow_pos (by decide); omega
  let π : ℕ → ℝ := fun _ => (1 : ℝ) / 2
  let P : ℕ → ℕ → ℝ := fun a b => if a = b then 1 - q₀ else q₀
  have hA_sub : syrCycleValAlphabet n₀ k ⊆ {1, 2} := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    rcases h12 j (Finset.mem_range.mp hj) with h1 | h2 <;> simp [*]
  have hπ_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, 0 < π a := fun _ _ => by norm_num [π]
  have hπ_sum : ∑ a ∈ syrCycleValAlphabet n₀ k, π a ≤ 1 := by
    calc ∑ a ∈ syrCycleValAlphabet n₀ k, π a ≤ ∑ a ∈ ({1, 2} : Finset ℕ), π a :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by norm_num [π]
      _ = 1 := by rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num [π]
  have hP_pos : ∀ a ∈ syrCycleValAlphabet n₀ k, ∀ b ∈ syrCycleValAlphabet n₀ k, 0 < P a b := by
    intro a _ b _; dsimp only [P, q₀]; split_ifs <;> norm_num
  have hP_sum : ∀ a ∈ syrCycleValAlphabet n₀ k, ∑ b ∈ syrCycleValAlphabet n₀ k, P a b ≤ 1 := by
    intro a ha
    have ha12 : a = 1 ∨ a = 2 := by
      have := hA_sub ha; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
    calc ∑ b ∈ syrCycleValAlphabet n₀ k, P a b ≤ ∑ b ∈ ({1, 2} : Finset ℕ), P a b :=
          Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => by dsimp only [P, q₀]; split_ifs <;> norm_num
      _ = 1 := by rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; rcases ha12 with rfl | rfl <;> simp [P]
  have hmk := syracuse_cycle_sublevel_log_card_le_markov_cross_entropy
    hodd hk hcyc hprim hr1 hspan hG_pos hπ_pos hπ_sum hP_pos hP_sum
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hπ_term : -((1 : ℝ) / (k : ℝ)) *
      (∑ j ∈ Finset.range k, Real.log (π (syracuseVal (syracuseIter j n₀)))) = Real.log 2 := by
    simp only [π, Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div, Real.log_inv]
    field_simp [hk_pos.ne']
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
          ∑ _ ∈ (Finset.range k).filter Q, Real.log q₀ :=
        Finset.sum_congr rfl fun j hj => by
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
          ∑ _ ∈ (Finset.range k).filter (fun j => ¬ Q j), Real.log (1 - q₀) :=
        Finset.sum_congr rfl fun j hj => by
          have heq := not_not.mp (Finset.mem_filter.mp hj).2; simp [P, heq]
      rw [hc, Finset.sum_const, nsmul_eq_mul]
      have hcR : (((Finset.range k).filter (fun j => ¬ Q j)).card : ℝ) = (k : ℝ) - (T : ℝ) := by
        have : ((T + ((Finset.range k).filter (fun j => ¬ Q j)).card : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast hcard
        push_cast at this; linarith
      rw [hcR]
    have hl1 : Real.log (1 / q₀) = -Real.log q₀ := by rw [one_div, Real.log_inv]
    have hl2 : Real.log (1 / (1 - q₀)) = -Real.log (1 - q₀) := by rw [one_div, Real.log_inv]
    rw [← hsplit, h1, h2, hl1, hl2]; field_simp [hk_pos.ne']; ring
  rw [hπ_term, hP_term] at hmk
  have hT_le : (T : ℝ) / (k : ℝ) ≤ q₀ := (div_le_iff₀ hk_pos).mpr htrans
  have hlog_lt : Real.log (1 / (1 - q₀)) ≤ Real.log (1 / q₀) :=
    Real.log_le_log (by dsimp only [q₀]; norm_num) (by dsimp only [q₀]; norm_num)
  have hmono : ((T : ℝ) / (k : ℝ)) * Real.log (1 / q₀) + (1 - (T : ℝ) / (k : ℝ)) * Real.log (1 / (1 - q₀)) ≤ H₁ := by
    dsimp only [H₁]; nlinarith
  have hr_le : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (Nat.sub_le r 1)
  have hbr : Real.log 2 + ((r - 1 : ℕ) : ℝ) *
      (((T : ℝ) / (k : ℝ)) * Real.log (1 / q₀) + (1 - (T : ℝ) / (k : ℝ)) * Real.log (1 / (1 - q₀))) ≤
      Real.log 2 + (r : ℝ) * H₁ := by
    have h1 := mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg (r - 1))
    have h2 := mul_le_mul_of_nonneg_right hr_le hH₁_nn
    linarith
  exact le_trans hmk (mul_le_mul_of_nonneg_left hbr (by positivity))

theorem geomMean_syracuse_cycle_sticky_binary_finite {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    Set.Finite {p : ℕ × ℕ | 1 < p.1 ∧ Odd p.1 ∧ 0 < p.2 ∧ syracuseIter p.2 p.1 = p.1 ∧
      (∀ i < p.2, ∀ j < p.2, syracuseIter i p.1 = syracuseIter j p.1 → i = j) ∧
      (∏ j ∈ Finset.range p.2, (syracuseIter j p.1 : ℝ)) ≤ (C₀ * (syrCycleMin p.1 p.2 : ℝ)) ^ p.2 ∧
      (∀ j < p.2, syracuseVal (syracuseIter j p.1) = 1 ∨ syracuseVal (syracuseIter j p.1) = 2) ∧
      (syrCycleTransitionCount p.1 p.2 : ℝ) ≤ (28 / 1000 : ℝ) * (p.2 : ℝ)} := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  rcases geomMean_syracuse_cycle_sticky_binary_period_le hC₀ with ⟨K_max, hK⟩
  exact finite_pairs_of_period_bound_and_poly
    (P := fun n₀ k =>
      (∏ j ∈ Finset.range k, (syracuseIter j n₀ : ℝ)) ≤ (C₀ * (syrCycleMin n₀ k : ℝ)) ^ k ∧
      (∀ j < k, syracuseVal (syracuseIter j n₀) = 1 ∨ syracuseVal (syracuseIter j n₀) = 2) ∧
      (syrCycleTransitionCount n₀ k : ℝ) ≤ (28 / 1000 : ℝ) * (k : ℝ))
    hc (by norm_num) (fun hn hodd hk hcyc => hper hn hodd hk hcyc)
    (fun hn hodd hk hcyc hprim hP => hK hn hodd hk hcyc hprim hP.1 hP.2.1 hP.2.2)

/-- **Theorem 2.8 — Arbitrary `α`-Quantile Empirical Entropy Floor (`κ = 7.39`, ZERO `n_max`!)**:
for EVERY `α > 0`, `C₀ ≥ 1`, `ε > 0`, there exists `N₀ : ℕ` such that EVERY primitive nontrivial
odd Syracuse cycle with `N₀ ≤ syrCycleMin n₀ k` and an `α`-fraction of steps below `C₀ * n_min`
(while `(1 - α) * k` steps may be arbitrarily large!) obeys
`α * ((100 : ℝ) * Real.log 3 / 839) - ε ≤ syrCycleEmpEntropy n₀ k`! -/
theorem quantile_syracuse_cycle_emp_entropy_lower {α C₀ ε : ℝ}
    (hα : 0 < α) (hC₀ : 1 ≤ C₀) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      (∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j) →
      N₀ ≤ syrCycleMin n₀ k →
      α * (k : ℝ) ≤ ((syrSublevelSet n₀ k ⌊C₀ * (syrCycleMin n₀ k : ℝ)⌋₊).card : ℝ) →
      α * ((100 : ℝ) * Real.log 3 / 839) - ε ≤ syrCycleEmpEntropy n₀ k := by
  rcases record_pnt_syracuse_cycle_period_739 with ⟨c, hc, hper⟩
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A_c : ℝ := Real.log (3 * C₀) / Real.log 3
  have hAc_pos : 0 < A_c := div_pos (Real.log_pos (by linarith)) hlog3_pos
  set M_log : ℝ := max 1 ((α * ((100 : ℝ) * Real.log 3 / 839) * A_c - α * Real.log (α * c)) * Real.log 3 / ε)
  refine ⟨⌈Real.exp M_log⌉₊ + 1, fun {n₀ k} hn hodd hk hcyc hprim hN₀ hq => ?_⟩
  set R : ℕ := ⌊C₀ * (syrCycleMin n₀ k : ℝ)⌋₊
  set r : ℕ := Nat.clog 3 R
  set G := syrSublevelSet n₀ k R
  have hnmin917 : 917505 ≤ syrCycleMin n₀ k := syrCycleMin_ge_917505_qco hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (syrCycleMin n₀ k : ℝ) := by positivity
  have hR_ge2 : 2 ≤ R := by
    have h917 : (917505 : ℝ) ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hnmin917
    exact Nat.le_floor (by push_cast; nlinarith)
  have hr1 : 1 ≤ r := Nat.clog_pos (by decide : 1 < 3) (by omega)
  have h3prev : 3 ^ (r - 1) < R := Nat.pow_pred_clog_lt_self 3 (by omega)
  have hspan : R - syrCycleMin n₀ k < 2 * 3 ^ r := by
    have hR_le : R ≤ 3 ^ r := Nat.le_pow_clog (by decide : 1 < 3) R
    have : 0 < 3 ^ r := Nat.pow_pos (by decide); omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hG_posR : (0 : ℝ) < (G.card : ℝ) := lt_of_lt_of_le (mul_pos hα hk_pos) hq
  have hG_pos : 0 < G.card := by exact_mod_cast hG_posR
  have hent := syracuse_cycle_sublevel_log_card_le_emp_entropy hodd hk hcyc hprim hspan hG_pos
  have hH_nn : 0 ≤ syrCycleEmpEntropy n₀ k := by
    have hlog_nn : 0 ≤ Real.log (G.card : ℝ) := Real.log_nonneg (by exact_mod_cast hG_pos)
    have hfac_pos : 0 < ((k : ℝ) / (G.card : ℝ)) * (r : ℝ) := by positivity
    nlinarith
  have hkG_le : (k : ℝ) / (G.card : ℝ) ≤ 1 / α := by
    rw [div_le_div_iff₀ hG_posR hα]; linarith
  have hr_le : (r : ℝ) ≤ Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_c := by
    have h3r : (3 : ℝ) ^ r ≤ 3 * C₀ * (syrCycleMin n₀ k : ℝ) := by
      have h3eq : (3 : ℝ) ^ r = 3 * (3 : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
      have h1 : (3 : ℝ) ^ (r - 1) ≤ (R : ℝ) := by exact_mod_cast le_of_lt h3prev
      have h2 : (R : ℝ) ≤ C₀ * (syrCycleMin n₀ k : ℝ) := Nat.floor_le (by positivity)
      rw [h3eq]; linarith
    have hlog := Real.log_le_log (by positivity) h3r
    rw [Real.log_pow, Real.log_mul (by positivity) hnmin_pos.ne'] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hlog3_pos.le
    rw [mul_div_cancel_right₀ _ hlog3_pos.ne', add_div] at hdiv
    dsimp only [A_c]; linarith
  have hlogG_lo : Real.log (α * c) + ((100 : ℝ) / 839) * Real.log (syrCycleMin n₀ k : ℝ) ≤
      Real.log (G.card : ℝ) := by
    have hpoly := hper hn hodd hk hcyc
    have h1 : (α * c) * (syrCycleMin n₀ k : ℝ) ^ ((100 : ℝ) / 839) ≤ (G.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hpoly hα.le; linarith
    have hlog := Real.log_le_log (by positivity) h1
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_rpow hnmin_pos] at hlog
  have hcomb : α * (Real.log (α * c) + ((100 : ℝ) / 839) * Real.log (syrCycleMin n₀ k : ℝ)) ≤
      (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_c) * syrCycleEmpEntropy n₀ k := by
    have h1 : Real.log (G.card : ℝ) ≤ (1 / α) * (r : ℝ) * syrCycleEmpEntropy n₀ k :=
      le_trans hent (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hkG_le (Nat.cast_nonneg r)) hH_nn)
    have h2 : Real.log (G.card : ℝ) ≤
        (1 / α) * ((Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_c) * syrCycleEmpEntropy n₀ k) := by
      rw [mul_assoc] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr_le hH_nn) (by positivity))
    have h3 := mul_le_mul_of_nonneg_left (le_trans hlogG_lo h2) hα.le
    rw [← mul_assoc, mul_one_div_cancel hα.ne', one_mul] at h3
    exact h3
  have hlogn_ge : M_log ≤ Real.log (syrCycleMin n₀ k : ℝ) := by
    have h1 : Real.exp M_log ≤ (syrCycleMin n₀ k : ℝ) := by
      have h2 : (⌈Real.exp M_log⌉₊ : ℝ) + 1 ≤ (syrCycleMin n₀ k : ℝ) := by exact_mod_cast hN₀
      linarith [Nat.le_ceil (Real.exp M_log)]
    have hl := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at hl
  have hlogn_pos : 0 < Real.log (syrCycleMin n₀ k : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hlogn_ge
  have hD_pos : 0 < Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_c := by positivity
  have hM_ge : (α * ((100 : ℝ) * Real.log 3 / 839) * A_c - α * Real.log (α * c)) * Real.log 3 / ε ≤
      Real.log (syrCycleMin n₀ k : ℝ) := le_trans (le_max_right _ _) hlogn_ge
  have hε_bound : α * ((100 : ℝ) * Real.log 3 / 839) * A_c - α * Real.log (α * c) ≤
      ε * (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3) := by
    have h1 := (div_le_iff₀ hε).mp hM_ge
    have h2 := div_le_div_of_nonneg_right h1 hlog3_pos.le
    rw [mul_div_cancel_right₀ _ hlog3_pos.ne'] at h2
    have hrhs : Real.log (syrCycleMin n₀ k : ℝ) * ε / Real.log 3 =
        ε * (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3) := by ring
    linarith
  have hmul_target : (α * ((100 : ℝ) * Real.log 3 / 839) - ε) *
      (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_c) ≤
      (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_c) * syrCycleEmpEntropy n₀ k := by
    have hrew : (α * ((100 : ℝ) * Real.log 3 / 839) - ε) *
        (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_c) =
        α * ((100 : ℝ) / 839) * Real.log (syrCycleMin n₀ k : ℝ) +
        α * ((100 : ℝ) * Real.log 3 / 839) * A_c -
        ε * (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3) - ε * A_c := by
      field_simp [hlog3_pos.ne']; ring
    have hεA_pos : 0 < ε * A_c := mul_pos hε hAc_pos
    linarith
  rw [mul_comm (Real.log (syrCycleMin n₀ k : ℝ) / Real.log 3 + A_c)] at hmul_target
  exact le_of_mul_le_mul_right hmul_target hD_pos

end LocalEntropyAndGeomMean

/-!
## 3. Spiky-Strip Finiteness Strictly Past `9 / 4` (`C = 91 / 40 = 2.275` & Zero-PNT `2249 / 1000`, Unbounded Spikes!)
-/

section SpikyStripFiniteness

/-- **Theorem 3.1 — Window-Contamination Lower Bound**:
removing all length-`(r + 1)` forward windows touched by any spike above `(cNum / cDen) * n_min`
leaves at least `k - (r + 1) * syrCycleExceedCount n₀ k cNum cDen` completely in-strip windows! -/
theorem syrGoodWindowSet_card_ge {n₀ k cNum cDen r : ℕ}
    (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    k - (r + 1) * syrCycleExceedCount n₀ k cNum cDen ≤
      (syrGoodWindowSet n₀ k cNum cDen r).card := by
  set Good := syrGoodWindowSet n₀ k cNum cDen r
  set Comp := (Finset.range k).filter
    (fun j => ¬ ∀ t ≤ r, cDen * syracuseIter (j + t) n₀ ≤ cNum * syrCycleMin n₀ k)
  set Bad := (Finset.range k).filter
    (fun m => cNum * syrCycleMin n₀ k < cDen * syracuseIter m n₀)
  have hsplit : Good.card + Comp.card = k := by
    have := Finset.sum_filter_add_sum_filter_not (Finset.range k)
      (fun j => ∀ t ≤ r, cDen * syracuseIter (j + t) n₀ ≤ cNum * syrCycleMin n₀ k) (fun _ => (1 : ℕ))
    simpa [Good, Comp, syrGoodWindowSet] using this
  have hsub : Comp ⊆ (Bad ×ˢ Finset.range (r + 1)).image (fun p => syrPredPos k p.2 p.1) := by
    intro j hj
    have hj_lt : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hnot : ¬ ∀ t ≤ r, cDen * syracuseIter (j + t) n₀ ≤ cNum * syrCycleMin n₀ k :=
      (Finset.mem_filter.mp hj).2
    push Not at hnot
    rcases hnot with ⟨t, ht_le, hgt⟩
    refine Finset.mem_image.mpr ⟨((j + t) % k, t), Finset.mem_product.mpr ⟨?_, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hk), ?_⟩
      rwa [syracuseIter_mod_period_qco hcyc (j + t)]
    · exact syrPredPos_of_add_mod hk hj_lt
  have hComp_le : Comp.card ≤ (r + 1) * Bad.card := by
    calc Comp.card
        ≤ ((Bad ×ˢ Finset.range (r + 1)).image (fun p => syrPredPos k p.2 p.1)).card := Finset.card_le_card hsub
      _ ≤ (Bad ×ˢ Finset.range (r + 1)).card := Finset.card_image_le
      _ = Bad.card * (r + 1) := by rw [Finset.card_product, Finset.card_range]
      _ = (r + 1) * Bad.card := mul_comm _ _
  change k - (r + 1) * Bad.card ≤ Good.card
  omega

private theorem syracuse_error_pow_le_qco {nmin r : ℕ} (hnmin : 917505 ≤ nmin)
    (h3r : 3 ^ (r - 1) ≤ nmin) :
    (1 + 1 / (3 * (nmin : ℝ))) ^ r ≤ 1 + 1 / 100000 := by
  have h50k : 50000 * r ≤ nmin := by
    by_cases hr15 : r ≤ 15
    · omega
    · have hind : ∀ m : ℕ, 14 ≤ m → 50000 * (m + 1) ≤ 3 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm14 : 14 ≤ m
          · have hih := ih hm14
            have : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
            omega
          · have hm_eq : m = 13 := by omega
            subst hm_eq; decide
      have h1 := hind (r - 1) (by omega)
      have hr_eq : (r - 1) + 1 = r := by omega
      rw [hr_eq] at h1; omega
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by positivity
  have h1 : (1 + 1 / (3 * (nmin : ℝ))) ^ r ≤ Real.exp ((r : ℝ) / (3 * (nmin : ℝ))) := by
    calc (1 + 1 / (3 * (nmin : ℝ))) ^ r
        ≤ (Real.exp (1 / (3 * (nmin : ℝ)))) ^ r :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (3 * (nmin : ℝ)))]) r
      _ = Real.exp ((r : ℝ) * (1 / (3 * (nmin : ℝ)))) := (Real.exp_nat_mul _ r).symm
      _ = Real.exp ((r : ℝ) / (3 * (nmin : ℝ))) := by ring_nf
  have hfrac : (r : ℝ) / (3 * (nmin : ℝ)) ≤ 1 / 150000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hR : 50000 * (r : ℝ) ≤ (nmin : ℝ) := by exact_mod_cast h50k
    linarith
  have hexp_le : Real.exp (1 / 150000 : ℝ) ≤ 1 + 1 / 100000 := by
    have hneg : 1 - (1 / 150000 : ℝ) ≤ Real.exp (-(1 / 150000 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 150000 : ℝ))]
    have hmul := mul_le_mul_of_nonneg_left hneg (le_of_lt (Real.exp_pos (1 / 150000 : ℝ)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    linarith
  exact le_trans h1 (le_trans (Real.exp_le_exp.mpr hfrac) hexp_le)

private theorem mem_all12Words_iff_qco : ∀ (m : ℕ) (w : List ℕ),
    w ∈ all12Words m ↔ w.length = m ∧ ∀ a ∈ w, a = 1 ∨ a = 2 := by
  intro m; induction m with
  | zero =>
    intro w; simp only [all12Words, Finset.mem_singleton]
    exact ⟨by rintro rfl; simp, fun h => List.eq_nil_of_length_eq_zero h.1⟩
  | succ m ih =>
    intro w; simp only [all12Words, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · rcases (ih u).mp hu with ⟨hl, ha⟩
        refine ⟨by simp [hl], fun a hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact Or.inl rfl
        · exact ha a h'
      · rcases (ih u).mp hu with ⟨hl, ha⟩
        refine ⟨by simp [hl], fun a hmem => ?_⟩
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact Or.inr rfl
        · exact ha a h'
    · rintro ⟨hl, ha⟩
      cases w with
      | nil => simp at hl
      | cons a u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        have hu := (ih u).mpr ⟨hl, fun b hb => ha b (List.mem_cons_of_mem a hb)⟩
        rcases ha a List.mem_cons_self with rfl | rfl
        · exact Or.inl ⟨u, hu, rfl⟩
        · exact Or.inr ⟨u, hu, rfl⟩

private theorem multWalk_append_qco (u v : List ℕ) (x : ℝ) :
    multWalk (u ++ v) x = multWalk v (multWalk u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (multFactor a * x)

private theorem multWalk_mul_qco (w : List ℕ) (c x : ℝ) :
    multWalk w (c * x) = c * multWalk w x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    simp only [multWalk]
    rw [show multFactor a * (c * x) = c * (multFactor a * x) by ring]
    exact ih (multFactor a * x)

private theorem multWalk_pos_qco (w : List ℕ) {x : ℝ} (hx : 0 < x) :
    0 < multWalk w x := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (mul_pos (by unfold multFactor; positivity) hx)

/-- **Theorem 3.2 — Local Good-Window Injection Into `validStripWords` (ZERO `n_max` Assumption!)**:
for ANY primitive nontrivial odd `k`-cycle (with arbitrarily tall spikes outside `GoodWin(r)`!),
rational strip `C = cNum / cDen ≤ 7 / 3` with `C * (1 + 1 / 100000) < C'`, and
`r := Nat.clog 3 (syrCycleMin n₀ k)`, the map `j ↦ syrValWord n₀ r j` maps `GoodWin(r)`
injectively into `validStripWords C' r`, giving `|GoodWin(r)| ≤ (validStripWords C' r).card`! -/
theorem syrGoodWindowSet_card_le_validStripWords {n₀ k cNum cDen : ℕ} {C' : ℝ}
    (hn : 1 < n₀) (hodd : Odd n₀) (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀)
    (hprim : ∀ i < k, ∀ j < k, syracuseIter i n₀ = syracuseIter j n₀ → i = j)
    (hcDen : 0 < cDen)
    (hC_le : (cNum : ℝ) / (cDen : ℝ) ≤ 7 / 3)
    (hCC' : ((cNum : ℝ) / (cDen : ℝ)) * (1 + 1 / 100000 : ℝ) < C') :
    let r := Nat.clog 3 (syrCycleMin n₀ k)
    1 ≤ r ∧ 3 ^ (r - 1) ≤ syrCycleMin n₀ k ∧ 3 ^ r ≤ 3 * syrCycleMin n₀ k ∧
      (syrGoodWindowSet n₀ k cNum cDen r).card ≤ (validStripWords C' r).card := by
  set nmin := syrCycleMin n₀ k
  classical
  have hnmin917 : 917505 ≤ nmin := syrCycleMin_ge_917505_qco hn hodd hk hcyc
  have hnmin_pos : (0 : ℝ) < (nmin : ℝ) := by positivity
  have hcDenR : (0 : ℝ) < (cDen : ℝ) := Nat.cast_pos.mpr hcDen
  set r := Nat.clog 3 nmin
  have hr1 : 1 ≤ r := Nat.clog_pos (by decide : 1 < 3) (by omega)
  have h3prev_lt : 3 ^ (r - 1) < nmin := Nat.pow_pred_clog_lt_self 3 (by omega)
  have h3prev : 3 ^ (r - 1) ≤ nmin := le_of_lt h3prev_lt
  have h3r_ge : nmin ≤ 3 ^ r := Nat.le_pow_clog (by decide : 1 < 3) nmin
  have h3r_le : 3 ^ r ≤ 3 * nmin := by
    have h3eq : 3 ^ r = 3 * 3 ^ (r - 1) := by conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    omega
  refine ⟨hr1, h3prev, h3r_le, ?_⟩
  have hmin_all : ∀ j, nmin ≤ syracuseIter j n₀ := fun j => by
    rw [← syracuseIter_mod_period_qco hcyc j]; exact syrCycleMin_le (Nat.mod_lt j hk)
  have hc37 : 3 * cNum ≤ 7 * cDen := by
    have h1 : (cNum : ℝ) ≤ (7 / 3 : ℝ) * (cDen : ℝ) := (div_le_iff₀ hcDenR).mp hC_le
    have h2 : (3 : ℝ) * (cNum : ℝ) ≤ 7 * (cDen : ℝ) := by linarith
    exact_mod_cast h2
  -- 1. Injectivity of `j ↦ syrValWord n₀ r j` on `GoodWin(r)` (endpoints lie in `[nmin, (7/3)*nmin]`, span `< 2 * 3^r`!).
  set Good := syrGoodWindowSet n₀ k cNum cDen r
  have hinj : Set.InjOn (fun j => syrValWord n₀ r j) (Good : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ hw
    have hj₁_lt : j₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
    have hj₂_lt : j₂ < k := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
    have hle₁ := (Finset.mem_filter.mp hj₁).2 r le_rfl
    have hle₂ := (Finset.mem_filter.mp hj₂).2 r le_rfl
    have h73₁ : 3 * syracuseIter (j₁ + r) n₀ ≤ 7 * nmin := by
      have : cDen * (3 * syracuseIter (j₁ + r) n₀) ≤ cDen * (7 * nmin) := by
        calc cDen * (3 * syracuseIter (j₁ + r) n₀) = 3 * (cDen * syracuseIter (j₁ + r) n₀) := by ring
          _ ≤ 3 * (cNum * nmin) := Nat.mul_le_mul_left 3 hle₁
          _ = (3 * cNum) * nmin := by ring
          _ ≤ (7 * cDen) * nmin := Nat.mul_le_mul_right nmin hc37
          _ = cDen * (7 * nmin) := by ring
      exact Nat.le_of_mul_le_mul_left this hcDen
    have h73₂ : 3 * syracuseIter (j₂ + r) n₀ ≤ 7 * nmin := by
      have : cDen * (3 * syracuseIter (j₂ + r) n₀) ≤ cDen * (7 * nmin) := by
        calc cDen * (3 * syracuseIter (j₂ + r) n₀) = 3 * (cDen * syracuseIter (j₂ + r) n₀) := by ring
          _ ≤ 3 * (cNum * nmin) := Nat.mul_le_mul_left 3 hle₂
          _ = (3 * cNum) * nmin := by ring
          _ ≤ (7 * cDen) * nmin := Nat.mul_le_mul_right nmin hc37
          _ = cDen * (7 * nmin) := by ring
      exact Nat.le_of_mul_le_mul_left this hcDen
    have hdvd := syracuse_mod_two_mul_three_pow_of_valWord_eq hodd hw
    rcases hdvd with ⟨q, hq⟩
    have hm1 := hmin_all (j₁ + r)
    have hm2 := hmin_all (j₂ + r)
    have hq0 : q = 0 := by
      have hpos : (0 : ℤ) < 2 * ((3 ^ r : ℕ) : ℤ) := by positivity
      rw [Nat.cast_mul, Nat.cast_ofNat] at hq
      have hlo : -(2 * ((3 ^ r : ℕ) : ℤ)) < (syracuseIter (j₁ + r) n₀ : ℤ) - (syracuseIter (j₂ + r) n₀ : ℤ) := by omega
      have hhi : (syracuseIter (j₁ + r) n₀ : ℤ) - (syracuseIter (j₂ + r) n₀ : ℤ) < 2 * ((3 ^ r : ℕ) : ℤ) := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : q ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ q := by omega
        nlinarith
    have hend_eq : syracuseIter (j₁ + r) n₀ = syracuseIter (j₂ + r) n₀ := by
      rw [hq0, mul_zero] at hq; omega
    have hmod_eq : (j₁ + r) % k = (j₂ + r) % k := by
      apply hprim _ (Nat.mod_lt _ hk) _ (Nat.mod_lt _ hk)
      rw [syracuseIter_mod_period_qco hcyc, syracuseIter_mod_period_qco hcyc]; exact hend_eq
    have h1 := syrPredPos_of_add_mod hk hj₁_lt (r := r)
    have h2 := syrPredPos_of_add_mod hk hj₂_lt (r := r)
    rw [hmod_eq] at h1; exact h1.symm.trans h2
  -- 2. Every `j ∈ Good` produces a genuine word in `validStripWords C' r`!
  have herr := syracuse_error_pow_le_qco hnmin917 h3prev
  have hsub : Good.image (fun j => syrValWord n₀ r j) ⊆ validStripWords C' r := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨j, hjG, rfl⟩
    have hwin : ∀ t ≤ r, cDen * syracuseIter (j + t) n₀ ≤ cNum * nmin := (Finset.mem_filter.mp hjG).2
    have hwinR : ∀ t ≤ r, (syracuseIter (j + t) n₀ : ℝ) ≤ ((cNum : ℝ) / (cDen : ℝ)) * (nmin : ℝ) := fun t ht => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hcDenR]
      have hR : (cDen : ℝ) * (syracuseIter (j + t) n₀ : ℝ) ≤ (cNum : ℝ) * (nmin : ℝ) := by
        exact_mod_cast hwin t ht
      linarith
    have hw12 : syrValWord n₀ r j ∈ all12Words r := by
      refine (mem_all12Words_iff_qco r _).mpr ⟨by simp [syrValWord], fun a ha => ?_⟩
      simp only [syrValWord, List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      have hv1 : 1 ≤ syracuseVal (syracuseIter (j + i.val) n₀) :=
        syracuseVal_pos (Nat.odd_iff.mp (syracuseIter_odd hodd _))
      by_contra hnot
      have hv3 : 3 ≤ syracuseVal (syracuseIter (j + i.val) n₀) := by omega
      have hpow8 : 8 ≤ 2 ^ syracuseVal (syracuseIter (j + i.val) n₀) :=
        le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
      have hstep := syracuseVal_mul_syracuseStep (syracuseIter (j + i.val) n₀)
      rw [← syracuseIter_succ'] at hstep
      have hlo := Nat.mul_le_mul hpow8 (hmin_all (j + i.val + 1))
      have hhi : 3 * syracuseIter (j + i.val) n₀ ≤ 7 * nmin := by
        have hle := hwin i.val (le_of_lt i.isLt)
        have : cDen * (3 * syracuseIter (j + i.val) n₀) ≤ cDen * (7 * nmin) := by
          calc cDen * (3 * syracuseIter (j + i.val) n₀) = 3 * (cDen * syracuseIter (j + i.val) n₀) := by ring
            _ ≤ 3 * (cNum * nmin) := Nat.mul_le_mul_left 3 hle
            _ = (3 * cNum) * nmin := by ring
            _ ≤ (7 * cDen) * nmin := Nat.mul_le_mul_right nmin hc37
            _ = cDen * (7 * nmin) := by ring
        exact Nat.le_of_mul_le_mul_left this hcDen
      omega
    have horbit : ∀ t ≤ r,
        multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) ≤ (syracuseIter (j + t) n₀ : ℝ) ∧
        (syracuseIter (j + t) n₀ : ℝ) ≤
          multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) *
            (1 + 1 / (3 * (nmin : ℝ))) ^ t := by
      intro t; induction t with
      | zero => intro _; simp [multWalk]
      | succ t ih =>
        intro ht
        rcases ih (by omega) with ⟨hlo, hhi⟩
        set a := syracuseVal (syracuseIter (j + t) n₀)
        have htake : (syrValWord n₀ r j).take (t + 1) = (syrValWord n₀ r j).take t ++ [a] := by
          have hlen : (syrValWord n₀ r j).length = r := by simp [syrValWord]
          rw [List.take_succ_eq_append_getElem (by omega)]; congr 2; simp [syrValWord, a]
        rw [htake, multWalk_append_qco]; simp only [multWalk]
        have hy_pos : (0 : ℝ) < (syracuseIter (j + t) n₀ : ℝ) :=
          lt_of_lt_of_le hnmin_pos (by exact_mod_cast hmin_all (j + t))
        have hstep_eq : (syracuseIter (j + (t + 1)) n₀ : ℝ) =
            multFactor a * (syracuseIter (j + t) n₀ : ℝ) *
              (1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ))) := by
          have hnat := syracuseVal_mul_syracuseStep (syracuseIter (j + t) n₀)
          rw [← syracuseIter_succ', show j + t + 1 = j + (t + 1) by omega] at hnat
          have hR : (2 : ℝ) ^ a * (syracuseIter (j + (t + 1)) n₀ : ℝ) =
              3 * (syracuseIter (j + t) n₀ : ℝ) + 1 := by exact_mod_cast hnat
          unfold multFactor; field_simp [(by positivity : (2 : ℝ) ^ a ≠ 0), hy_pos.ne']; linarith
        have hfac_lo : (1 : ℝ) ≤ 1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)) := by
          have : (0 : ℝ) < 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)) := by positivity
          linarith
        have hfac_hi : 1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)) ≤ 1 + 1 / (3 * (nmin : ℝ)) := by
          have hge : (nmin : ℝ) ≤ (syracuseIter (j + t) n₀ : ℝ) := by exact_mod_cast hmin_all (j + t)
          have hdiv : 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)) ≤ 1 / (3 * (nmin : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        have hmf_pos : 0 < multFactor a := by unfold multFactor; positivity
        have hyj_pos : (0 : ℝ) < (syracuseIter j n₀ : ℝ) :=
          lt_of_lt_of_le hnmin_pos (by exact_mod_cast hmin_all j)
        have hmw_nn : 0 ≤ multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) :=
          (multWalk_pos_qco _ hyj_pos).le
        rw [hstep_eq]
        constructor
        · calc multFactor a * multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ)
              ≤ multFactor a * (syracuseIter (j + t) n₀ : ℝ) := mul_le_mul_of_nonneg_left hlo hmf_pos.le
            _ = multFactor a * (syracuseIter (j + t) n₀ : ℝ) * 1 := (mul_one _).symm
            _ ≤ multFactor a * (syracuseIter (j + t) n₀ : ℝ) *
                  (1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ))) :=
                mul_le_mul_of_nonneg_left hfac_lo (by positivity)
        · calc multFactor a * (syracuseIter (j + t) n₀ : ℝ) *
                (1 + 1 / (3 * (syracuseIter (j + t) n₀ : ℝ)))
              ≤ multFactor a * (multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) *
                  (1 + 1 / (3 * (nmin : ℝ))) ^ t) * (1 + 1 / (3 * (nmin : ℝ))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hhi hmf_pos.le) hfac_hi (by positivity) (by positivity)
            _ = multFactor a * multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) *
                  (1 + 1 / (3 * (nmin : ℝ))) ^ (t + 1) := by rw [pow_succ]; ring
    refine Finset.mem_filter.mpr ⟨hw12, ?_⟩
    set γ : ℝ := (1 + 1 / (3 * (nmin : ℝ))) ^ r
    refine ⟨((syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ, fun t ht => ?_⟩
    have hwalk_eq :
        multWalk ((syrValWord n₀ r j).take t) (((syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ) =
          (multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ := by
      have hre : ((syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ = (γ / (nmin : ℝ)) * (syracuseIter j n₀ : ℝ) := by ring
      rw [hre, multWalk_mul_qco]; ring
    rw [hwalk_eq]
    rcases horbit t ht with ⟨hlo, hhi⟩
    have hbase_ge1 : (1 : ℝ) ≤ 1 + 1 / (3 * (nmin : ℝ)) := by
      have : (0 : ℝ) < 1 / (3 * (nmin : ℝ)) := by positivity
      linarith
    have hγ_ge : (1 + 1 / (3 * (nmin : ℝ))) ^ t ≤ γ := pow_le_pow_right₀ hbase_ge1 ht
    have hyj_pos : (0 : ℝ) < (syracuseIter j n₀ : ℝ) :=
      lt_of_lt_of_le hnmin_pos (by exact_mod_cast hmin_all j)
    constructor
    · rw [div_mul_eq_mul_div, one_le_div hnmin_pos]
      have hmw_nn : 0 ≤ multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) :=
        le_of_lt (multWalk_pos_qco _ hyj_pos)
      have hyt_ge : (nmin : ℝ) ≤ (syracuseIter (j + t) n₀ : ℝ) := by exact_mod_cast hmin_all (j + t)
      exact le_trans hyt_ge (le_trans hhi (mul_le_mul_of_nonneg_left hγ_ge hmw_nn))
    · have h1 : multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) / (nmin : ℝ) ≤
          (cNum : ℝ) / (cDen : ℝ) := by
        rw [div_le_iff₀ hnmin_pos]; exact le_trans hlo (hwinR t ht)
      calc (multWalk ((syrValWord n₀ r j).take t) (syracuseIter j n₀ : ℝ) / (nmin : ℝ)) * γ
          ≤ ((cNum : ℝ) / (cDen : ℝ)) * (1 + 1 / 100000 : ℝ) :=
            mul_le_mul h1 herr (by positivity) (by positivity)
        _ < C' := hCC'
  calc Good.card
      = (Good.image (fun j => syrValWord n₀ r j)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (validStripWords C' r).card := Finset.card_le_card hsub

/-- Minimal-period divisibility helper preserving `syrCycleExceedCount` density! -/
private theorem syracuse_exists_primitive_period_dvd {n₀ k : ℕ} (hk : 0 < k) (hcyc : syracuseIter k n₀ = n₀) :
    ∃ (k' d : ℕ), 0 < k' ∧ 0 < d ∧ k = d * k' ∧ syracuseIter k' n₀ = n₀ ∧
      (∀ i < k', ∀ j < k', syracuseIter i n₀ = syracuseIter j n₀ → i = j) ∧
      syrCycleMin n₀ k' = syrCycleMin n₀ k := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ syracuseIter m n₀ = n₀ := ⟨k, hk, hcyc⟩
  set k' := Nat.find hex
  have hk'_spec : 0 < k' ∧ syracuseIter k' n₀ = n₀ := Nat.find_spec hex
  have hrem0 : k % k' = 0 := by
    by_contra hne
    have hlt : k % k' < k' := Nat.mod_lt k hk'_spec.1
    have hper : syracuseIter (k % k') n₀ = n₀ := by
      rw [syracuseIter_mod_period_qco hk'_spec.2 k, hcyc]
    exact Nat.find_min hex hlt ⟨Nat.pos_of_ne_zero hne, hper⟩
  have hkdvd : k' ∣ k := Nat.dvd_of_mod_eq_zero hrem0
  rcases hkdvd with ⟨d, hd⟩
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0; simp at hd; omega
  have hprim : ∀ i < k', ∀ j < k', syracuseIter i n₀ = syracuseIter j n₀ → i = j := by
    intro i hi j hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    have hshift := congrArg (syracuseIter (k' - i)) heq
    rw [← syracuseIter_add, ← syracuseIter_add, Nat.sub_add_cancel (le_of_lt hi), hk'_spec.2] at hshift
    rw [show k' - i + j = (j - i) + k' by omega, syracuseIter_add_period hk'_spec.2] at hshift
    exact Nat.find_min hex (show j - i < k' by omega) ⟨by omega, hshift.symm⟩
  have hmin_eq : syrCycleMin n₀ k' = syrCycleMin n₀ k := by
    apply le_antisymm
    · rcases exists_syrCycleMin hk (n₀ := n₀) with ⟨j, _, hj⟩
      rw [← hj, ← syracuseIter_mod_period_qco hk'_spec.2 j]
      exact syrCycleMin_le (Nat.mod_lt j hk'_spec.1)
    · rcases exists_syrCycleMin hk'_spec.1 (n₀ := n₀) with ⟨j, hj_lt, hj⟩
      rw [← hj]
      have hk'_le : k' ≤ k := by rw [hd]; exact Nat.le_mul_of_pos_right k' hd_pos
      exact syrCycleMin_le (lt_of_lt_of_le hj_lt hk'_le)
  exact ⟨k', d, hk'_spec.1, hd_pos, by rw [hd, mul_comm], hk'_spec.2, hprim, hmin_eq⟩

private theorem syrCycleExceedCount_mul_period {n₀ k' d cNum cDen : ℕ}
    (hk' : 0 < k') (hd : 0 < d) (hcyc' : syracuseIter k' n₀ = n₀) :
    syrCycleExceedCount n₀ (d * k') cNum cDen = d * syrCycleExceedCount n₀ k' cNum cDen := by
  have hcyc_mul : syracuseIter (d * k') n₀ = n₀ := by
    induction d with
    | zero => omega
    | succ d' ih =>
      cases d' with
      | zero => simpa using hcyc'
      | succ d'' =>
        rw [show (d'' + 1 + 1) * k' = (d'' + 1) * k' + k' by ring,
            syracuseIter_add_period hcyc', ih (by omega)]
  have hmin_eq : syrCycleMin n₀ (d * k') = syrCycleMin n₀ k' := by
    apply le_antisymm
    · rcases exists_syrCycleMin hk' (n₀ := n₀) with ⟨j, hj_lt, hj⟩
      rw [← hj]; exact syrCycleMin_le (lt_of_lt_of_le hj_lt (Nat.le_mul_of_pos_left k' hd))
    · rcases exists_syrCycleMin (Nat.mul_pos hd hk') (n₀ := n₀) with ⟨j, _, hj⟩
      rw [← hj, ← syracuseIter_mod_period_qco hcyc' j]
      exact syrCycleMin_le (Nat.mod_lt j hk')
  unfold syrCycleExceedCount
  rw [hmin_eq]
  set P : ℕ → Prop := fun j => cNum * syrCycleMin n₀ k' < cDen * syracuseIter j n₀
  have hP_mod : ∀ j, P j ↔ P (j % k') := fun j => by
    dsimp only [P]; rw [syracuseIter_mod_period_qco hcyc' j]
  classical
  have hbij : ((Finset.range (d * k')).filter P).card =
      (Finset.range d ×ˢ (Finset.range k').filter P).card := by
    refine Finset.card_bij (fun j _ => (j / k', j % k')) ?_ ?_ ?_
    · intro j hj
      have hj_lt : j < d * k' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hjP : P j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj_lt)),
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt j hk'), (hP_mod j).mp hjP⟩⟩
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have h1 := Nat.div_add_mod a k'
      have h2 := Nat.div_add_mod b k'
      rw [hab.1, hab.2] at h1; omega
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hq, hr⟩
      have hq_lt : p.1 < d := Finset.mem_range.mp hq
      have hr_lt : p.2 < k' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hrP : P p.2 := (Finset.mem_filter.mp hr).2
      refine ⟨p.2 + p.1 * k', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · have h1 : p.1 + 1 ≤ d := hq_lt
        have h2 : (p.1 + 1) * k' ≤ d * k' := Nat.mul_le_mul_right k' h1
        nlinarith
      · rw [hP_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]; exact hrP
      · ext
        · dsimp only; rw [Nat.add_mul_div_right _ _ hk', Nat.div_eq_of_lt hr_lt, zero_add]
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  rw [hbij, Finset.card_product, Finset.card_range]

/-- **Theorem 3.3 — Universal Spiky-Strip Finiteness Engine From Any Verified `StripCert` (ZERO `n_max`!)**:
given ANY verified `StripCert c` with `ρ < 3^(p/q)` and any polynomial period lower bound
`c₀ * n_min^(p/q) ≤ k`, the sets of primitive cycle pairs `(n₀, k)` AND cycle elements `n₀` with
UNBOUNDED `n_max` and `syrCycleExceedCount n₀ k cNum cDen ≤ k / (2 * (Nat.clog 3 (3 * n_min) + 2))`
are BOTH `Set.Finite`! -/
theorem syracuse_primitive_cycles_spiky_strip_finite_of_cert (cert : StripCert)
    (hcert : checkStripCert cert = true) {cNum cDen p q : ℕ}
    (hcDen : 0 < cDen)
    (hC_le : (cNum : ℝ) / (cDen : ℝ) ≤ 7 / 3)
    (hCC' : ((cNum : ℝ) / (cDen : ℝ)) * (1 + 1 / 100000 : ℝ) < (cert.cNum : ℝ) / (cert.cDen : ℝ))
    (hp : 0 < p) (hq : 0 < q) (hrhoDen : 0 < cert.rhoDen)
    (hcontr : cert.rhoNum ^ q < 3 ^ p * cert.rhoDen ^ q)
    (hpoly : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c₀ * (syrCycleMin n₀ k : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (k : ℝ)) :
    Set.Finite {p_pair : ℕ × ℕ | 1 < p_pair.1 ∧ Odd p_pair.1 ∧ 0 < p_pair.2 ∧
      syracuseIter p_pair.2 p_pair.1 = p_pair.1 ∧
      (∀ i < p_pair.2, ∀ j < p_pair.2, syracuseIter i p_pair.1 = syracuseIter j p_pair.1 → i = j) ∧
      syrCycleExceedCount p_pair.1 p_pair.2 cNum cDen ≤
        p_pair.2 / (2 * (Nat.clog 3 (3 * syrCycleMin p_pair.1 p_pair.2) + 2))} := by
  rcases hpoly with ⟨c₀, hc₀, hper⟩
  set ρ : ℝ := (cert.rhoNum : ℝ) / (cert.rhoDen : ℝ)
  have hrhoDenR : (0 : ℝ) < (cert.rhoDen : ℝ) := Nat.cast_pos.mpr hrhoDen
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
  set α : ℝ := (p : ℝ) / (q : ℝ)
  have hα_pos : 0 < α := div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hq)
  set β : ℝ := (3 : ℝ) ^ α
  have hβ_pos : 0 < β := Real.rpow_pos_of_pos (by norm_num) α
  have hρ_lt_β : ρ < β := by
    have hpow : ρ ^ q < β ^ q := by
      have hβq : β ^ q = (3 : ℝ) ^ p := by
        dsimp only [β, α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
            div_mul_cancel₀ _ (Nat.cast_pos.mpr hq).ne', Real.rpow_natCast]
      rw [hβq]; dsimp only [ρ]; rw [div_pow, div_lt_iff₀ (pow_pos hrhoDenR q)]
      exact_mod_cast hcontr
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ hβ_pos.le hge q; linarith
  have hgap_pos : 0 < β - ρ := sub_pos.mpr hρ_lt_β
  -- Handle `ρ = 0` vs `0 < ρ` uniformly via `ρ₁ := max ρ (β / 2) ∈ (0, β)`!
  set ρ₁ : ℝ := max ρ (β / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hρ₁_lt_β : ρ₁ < β := max_lt hρ_lt_β (by linarith)
  have hρ_le_ρ₁ : ρ ≤ ρ₁ := le_max_left _ _
  set η : ℝ := Real.log (β / ρ₁)
  have hη_pos : 0 < η := Real.log_pos ((one_lt_div hρ₁_pos).mpr hρ₁_lt_β)
  set P₀ : ℝ := max 1 (certPrefactor cert)
  have hP₀_pos : 0 < P₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set B_const : ℝ := (2 * 3 ^ α * P₀) / c₀
  have hB_pos : 0 < B_const := by positivity
  -- Bound `r`: `(β / ρ₁)^r ≤ B_const * (r + 1)` ⇒ `η * r ≤ log B_const + log (r + 1) ≤ log B_const + (η/2)*(r + 1) + ...`
  set M_lin : ℝ := (2 / η) * (Real.log B_const + 2 / η + 1)
  set R_cap : ℕ := ⌈max 1 M_lin⌉₊ + 1
  set K_cap : ℕ := ⌈2 * ((R_cap + 1 : ℕ) : ℝ) * P₀ * (max 1 ρ₁) ^ R_cap⌉₊ + 1
  refine finite_pairs_of_period_bound_and_poly
    (P := fun n₀ k =>
      syrCycleExceedCount n₀ k cNum cDen ≤ k / (2 * (Nat.clog 3 (3 * syrCycleMin n₀ k) + 2)))
    hc₀ hα_pos (fun hn hodd hk hcyc => hper hn hodd hk hcyc)
    (K_max := K_cap) fun {n₀ k} hn hodd hk hcyc hprim hspike => ?_
  set nmin := syrCycleMin n₀ k
  set r := Nat.clog 3 nmin
  have hgw := syrGoodWindowSet_card_le_validStripWords hn hodd hk hcyc hprim hcDen hC_le hCC'
  rcases hgw with ⟨hr1, h3prev, h3r_le, hgood_le_vw⟩
  have hcontam := syrGoodWindowSet_card_ge (cNum := cNum) (cDen := cDen) (r := r) hk hcyc
  have hclog_le : r + 1 ≤ Nat.clog 3 (3 * nmin) + 2 := by
    have : r ≤ Nat.clog 3 (3 * nmin) := Nat.clog_mono_right 3 (by omega)
    omega
  have h2spike : (r + 1) * syrCycleExceedCount n₀ k cNum cDen ≤ k / 2 := by
    set E := syrCycleExceedCount n₀ k cNum cDen
    set D := Nat.clog 3 (3 * nmin) + 2
    have hmul : (2 * D) * E ≤ k := by
      have := Nat.mul_le_mul_left (2 * D) hspike
      exact le_trans this (Nat.mul_div_le k (2 * D))
    have hmul2 : 2 * ((r + 1) * E) ≤ k := by
      calc 2 * ((r + 1) * E) = (2 * (r + 1)) * E := by ring
        _ ≤ (2 * D) * E := Nat.mul_le_mul_right E (by omega)
        _ ≤ k := hmul
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have hhalf_k : (k : ℝ) / 2 ≤ ((syrGoodWindowSet n₀ k cNum cDen r).card : ℝ) := by
    have hnat : k - k / 2 ≤ (syrGoodWindowSet n₀ k cNum cDen r).card :=
      le_trans (Nat.sub_le_sub_left h2spike k) hcontam
    have hR : ((k - k / 2 : ℕ) : ℝ) ≤ ((syrGoodWindowSet n₀ k cNum cDen r).card : ℝ) := by
      exact_mod_cast hnat
    have hk2 : k / 2 ≤ k := Nat.div_le_self k 2
    have hk2_le : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
    have hk2R : (k / 2 : ℕ) ≤ (k : ℝ) / 2 := by
      have : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2_le
      linarith
    rw [Nat.cast_sub hk2] at hR; linarith
  have hvw_le := validStripWords_card_le_of_cert cert hcert r
  have hgood_le_R : ((syrGoodWindowSet n₀ k cNum cDen r).card : ℝ) ≤
      ((r + 1 : ℕ) : ℝ) * P₀ * ρ₁ ^ r := by
    have h1 : ((syrGoodWindowSet n₀ k cNum cDen r).card : ℝ) ≤
        ((r + 1 : ℕ) : ℝ) * certPrefactor cert * ρ ^ r :=
      le_trans (by exact_mod_cast hgood_le_vw) hvw_le
    have h2 : certPrefactor cert ≤ P₀ := le_max_right _ _
    have h3 : ρ ^ r ≤ ρ₁ ^ r := pow_le_pow_left₀ hρ_nn hρ_le_ρ₁ r
    have h4 : ((r + 1 : ℕ) : ℝ) * certPrefactor cert ≤ ((r + 1 : ℕ) : ℝ) * P₀ :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    calc ((syrGoodWindowSet n₀ k cNum cDen r).card : ℝ)
        ≤ ((r + 1 : ℕ) : ℝ) * certPrefactor cert * ρ ^ r := h1
      _ ≤ ((r + 1 : ℕ) : ℝ) * P₀ * ρ ^ r := mul_le_mul_of_nonneg_right h4 (pow_nonneg hρ_nn r)
      _ ≤ ((r + 1 : ℕ) : ℝ) * P₀ * ρ₁ ^ r := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hk_le_2 : (k : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) * P₀ * ρ₁ ^ r := by linarith
  -- Compare `c₀ * (3^r / 3)^α ≤ c₀ * nmin^α ≤ k ≤ 2 * (r + 1) * P₀ * ρ₁^r`!
  have hβr_le : β ^ r ≤ B_const * ((r + 1 : ℕ) : ℝ) * ρ₁ ^ r := by
    have h3r_div : (3 : ℝ) ^ r / 3 ≤ (nmin : ℝ) := by
      have hR : (3 : ℝ) ^ r ≤ 3 * (nmin : ℝ) := by exact_mod_cast h3r_le
      linarith
    have hrpow := Real.rpow_le_rpow (by positivity) h3r_div hα_pos.le
    rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast (3 : ℝ) r,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), mul_comm (r : ℝ),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast] at hrpow
    have hpoly_n := hper hn hodd hk hcyc
    have h1 : c₀ * (β ^ r / (3 : ℝ) ^ α) ≤ 2 * ((r + 1 : ℕ) : ℝ) * P₀ * ρ₁ ^ r :=
      le_trans (mul_le_mul_of_nonneg_left hrpow hc₀.le) (le_trans hpoly_n hk_le_2)
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (3 : ℝ) ^ α / c₀)
    have hlhs : ((3 : ℝ) ^ α / c₀) * (c₀ * (β ^ r / (3 : ℝ) ^ α)) = β ^ r := by
      field_simp [hc₀.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) α).ne']
    have hrhs : ((3 : ℝ) ^ α / c₀) * (2 * ((r + 1 : ℕ) : ℝ) * P₀ * ρ₁ ^ r) =
        B_const * ((r + 1 : ℕ) : ℝ) * ρ₁ ^ r := by
      dsimp only [B_const]; field_simp [hc₀.ne']
    linarith
  have hratio_le : (β / ρ₁) ^ r ≤ B_const * ((r + 1 : ℕ) : ℝ) := by
    rw [div_pow, div_le_iff₀ (pow_pos hρ₁_pos r)]; exact hβr_le
  have hr_le_Rcap : r ≤ R_cap := by
    have hlog := Real.log_le_log (by positivity) hratio_le
    rw [Real.log_pow, Real.log_mul hB_pos.ne' (by positivity)] at hlog
    have hlog_r1 : Real.log ((r + 1 : ℕ) : ℝ) ≤ (η / 2) * ((r : ℝ) + 1) + 2 / η := by
      have h1 : Real.log ((η / 2) * ((r + 1 : ℕ) : ℝ)) ≤ (η / 2) * ((r + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_mul (by positivity) (by positivity)] at h1
      have h2 : -Real.log (η / 2) ≤ 2 / η := by
        have hinv := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / η)
        have : Real.log (2 / η) = -Real.log (η / 2) := by
          rw [show (2 : ℝ) / η = (η / 2)⁻¹ by field_simp [hη_pos.ne'], Real.log_inv]
        linarith
      push_cast at h1 ⊢; linarith
    have hr_real : (r : ℝ) ≤ M_lin := by
      have hlin : (η / 2) * (r : ℝ) ≤ Real.log B_const + 2 / η + η / 2 := by
        dsimp only [η] at hlog ⊢; linarith
      have hlin2 : (η / 2) * (r : ℝ) ≤ Real.log B_const + 2 / η + 1 := by
        have hη_le2 : η ≤ 2 := by
          have hβ_lt : β / ρ₁ ≤ 2 := by
            dsimp only [ρ₁]
            rw [div_le_iff₀ hρ₁_pos]
            have : β / 2 ≤ max ρ (β / 2) := le_max_right _ _
            linarith
          have hl := Real.log_le_log (by positivity) hβ_lt
          linarith [log2_lt_693148_qco]
        linarith
      dsimp only [M_lin]
      have hmul := mul_le_mul_of_nonneg_left hlin2 (by positivity : 0 ≤ 2 / η)
      have hlhs : (2 / η) * ((η / 2) * (r : ℝ)) = (r : ℝ) := by field_simp [hη_pos.ne']
      linarith
    have hr_lt : (r : ℝ) < (R_cap : ℝ) := by
      have hceil := Nat.le_ceil (max 1 M_lin)
      dsimp only [R_cap]; push_cast; linarith [le_max_right (1 : ℝ) M_lin]
    exact le_of_lt (Nat.cast_lt.mp hr_lt)
  have hk_le_final : (k : ℝ) ≤ 2 * ((R_cap + 1 : ℕ) : ℝ) * P₀ * (max 1 ρ₁) ^ R_cap := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ ((R_cap + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hr_le_Rcap 1
    have h2 : ρ₁ ^ r ≤ (max 1 ρ₁) ^ R_cap :=
      le_trans (pow_le_pow_left₀ hρ₁_pos.le (le_max_right 1 ρ₁) r)
        (pow_le_pow_right₀ (le_max_left 1 ρ₁) hr_le_Rcap)
    calc (k : ℝ) ≤ 2 * ((r + 1 : ℕ) : ℝ) * P₀ * ρ₁ ^ r := hk_le_2
      _ ≤ 2 * ((R_cap + 1 : ℕ) : ℝ) * P₀ * ρ₁ ^ r := by
          have hpos_fac : 0 ≤ P₀ * ρ₁ ^ r := mul_nonneg hP₀_pos.le (pow_nonneg hρ₁_pos.le r)
          nlinarith
      _ ≤ 2 * ((R_cap + 1 : ℕ) : ℝ) * P₀ * (max 1 ρ₁) ^ R_cap :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
  have hk_lt : (k : ℝ) < (K_cap : ℝ) := by
    have hceil := Nat.le_ceil (2 * ((R_cap + 1 : ℕ) : ℝ) * P₀ * (max 1 ρ₁) ^ R_cap)
    dsimp only [K_cap]; rw [Nat.cast_add, Nat.cast_one]; linarith
  exact le_of_lt (Nat.cast_lt.mp hk_lt)

/-- Element-set spiky-strip finiteness (ANY positive period `k`, reduced via exact minimal-period divisibility!). -/
theorem syracuse_cycles_spiky_strip_finite_of_cert (cert : StripCert)
    (hcert : checkStripCert cert = true) {cNum cDen p q : ℕ}
    (hcDen : 0 < cDen)
    (hC_le : (cNum : ℝ) / (cDen : ℝ) ≤ 7 / 3)
    (hCC' : ((cNum : ℝ) / (cDen : ℝ)) * (1 + 1 / 100000 : ℝ) < (cert.cNum : ℝ) / (cert.cDen : ℝ))
    (hp : 0 < p) (hq : 0 < q) (hrhoDen : 0 < cert.rhoDen)
    (hcontr : cert.rhoNum ^ q < 3 ^ p * cert.rhoDen ^ q)
    (hpoly : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {n₀ k : ℕ}, 1 < n₀ → Odd n₀ → 0 < k → syracuseIter k n₀ = n₀ →
      c₀ * (syrCycleMin n₀ k : ℝ) ^ ((p : ℝ) / (q : ℝ)) ≤ (k : ℝ)) :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      syrCycleExceedCount n₀ k cNum cDen ≤
        k / (2 * (Nat.clog 3 (3 * syrCycleMin n₀ k) + 2))} := by
  have hfin := syracuse_primitive_cycles_spiky_strip_finite_of_cert cert hcert
    hcDen hC_le hCC' hp hq hrhoDen hcontr hpoly
  refine (hfin.image Prod.fst).subset ?_
  rintro n₀ ⟨hn, hodd, k, hk, hcyc, hspike⟩
  rcases syracuse_exists_primitive_period_dvd hk hcyc with ⟨k', d, hk', hd, hk_eq, hcyc', hprim', hmin_eq⟩
  refine ⟨(n₀, k'), ⟨hn, hodd, hk', hcyc', hprim', ?_⟩, rfl⟩
  rw [← hmin_eq, hk_eq, syrCycleExceedCount_mul_period hk' hd hcyc'] at hspike
  set D := 2 * (Nat.clog 3 (3 * syrCycleMin n₀ k') + 2)
  have hD_pos : 0 < D := by dsimp only [D]; omega
  have h1 : D * (d * syrCycleExceedCount n₀ k' cNum cDen) ≤ d * k' :=
    le_trans (Nat.mul_le_mul_left D hspike) (Nat.mul_div_le (d * k') D)
  have h2 : d * (D * syrCycleExceedCount n₀ k' cNum cDen) ≤ d * k' := by
    calc d * (D * syrCycleExceedCount n₀ k' cNum cDen) = D * (d * syrCycleExceedCount n₀ k' cNum cDen) := by ring
      _ ≤ d * k' := h1
  have h3 : D * syrCycleExceedCount n₀ k' cNum cDen ≤ k' := Nat.le_of_mul_le_mul_left h2 hd
  exact (Nat.le_div_iff_mul_le hD_pos).mpr (by rw [mul_comm]; exact h3)

private theorem cert2275_contr_nat_qco :
    (56989 ^ 200 * 56989 ^ 200 * 56989 ^ 200 * 56989 ^ 200 * 56989 ^ 39) + 1 ≤
      3 ^ 100 * (50000 ^ 200 * 50000 ^ 200 * 50000 ^ 200 * 50000 ^ 200 * 50000 ^ 39) :=
  Nat.le_of_ble_eq_true rfl

private theorem cert2275_contr_qco : cert2275.rhoNum ^ 839 < 3 ^ 100 * cert2275.rhoDen ^ 839 := by
  have hsplit : (839 : ℕ) = 200 + 200 + 200 + 200 + 39 := by decide
  rw [hsplit, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact cert2275_contr_nat_qco

private theorem cert2249_contr_nat_qco :
    (14071 ^ 200 * 14071 ^ 200 * 14071 ^ 200 * 14071 ^ 200 * 14071 ^ 120) + 1 ≤
      3 ^ 100 * (12500 ^ 200 * 12500 ^ 200 * 12500 ^ 200 * 12500 ^ 200 * 12500 ^ 120) :=
  Nat.le_of_ble_eq_true rfl

private theorem cert2249_contr_qco : cert2249.rhoNum ^ 920 < 3 ^ 100 * cert2249.rhoDen ^ 920 := by
  have hsplit : (920 : ℕ) = 200 + 200 + 200 + 200 + 120 := by decide
  rw [hsplit, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add, pow_add]
  exact cert2249_contr_nat_qco

/-- **Theorem 3.4(a) — Unconditional Spiky-Strip Finiteness Strictly Past `9 / 4` at `C = 91 / 40 = 2.275`
(ZERO `n_max` Assumption, Up to `Θ(k / log n_min)` Unbounded Spikes!)**:
the set of nontrivial odd Syracuse cycle elements (with arbitrarily tall spikes above `2.275 * n_min`!)
satisfying `syrCycleExceedCount n₀ k 91 40 ≤ k / (2 * (Nat.clog 3 (3 * syrCycleMin n₀ k) + 2))`
is `Set.Finite`! -/
theorem syracuse_cycles_spiky_strip_91_40_finite :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      syrCycleExceedCount n₀ k 91 40 ≤
        k / (2 * (Nat.clog 3 (3 * syrCycleMin n₀ k) + 2))} :=
  syracuse_cycles_spiky_strip_finite_of_cert cert2275 checkStripCert_cert2275
    (cNum := 91) (cDen := 40) (p := 100) (q := 839)
    (by decide) (by norm_num) (by simp [cert2275]; norm_num)
    (by decide) (by decide) (by decide) cert2275_contr_qco
    (by simpa using record_pnt_syracuse_cycle_period_739)

/-- **Theorem 3.4(b) — Primitive-Pair Spiky-Strip Finiteness Strictly Past `9 / 4` at `C = 91 / 40 = 2.275`**. -/
theorem syracuse_primitive_cycles_spiky_strip_91_40_finite :
    Set.Finite {p_pair : ℕ × ℕ | 1 < p_pair.1 ∧ Odd p_pair.1 ∧ 0 < p_pair.2 ∧
      syracuseIter p_pair.2 p_pair.1 = p_pair.1 ∧
      (∀ i < p_pair.2, ∀ j < p_pair.2, syracuseIter i p_pair.1 = syracuseIter j p_pair.1 → i = j) ∧
      syrCycleExceedCount p_pair.1 p_pair.2 91 40 ≤
        p_pair.2 / (2 * (Nat.clog 3 (3 * syrCycleMin p_pair.1 p_pair.2) + 2))} :=
  syracuse_primitive_cycles_spiky_strip_finite_of_cert cert2275 checkStripCert_cert2275
    (cNum := 91) (cDen := 40) (p := 100) (q := 839)
    (by decide) (by norm_num) (by simp [cert2275]; norm_num)
    (by decide) (by decide) (by decide) cert2275_contr_qco
    (by simpa using record_pnt_syracuse_cycle_period_739)

/-- **Theorem 3.5(a) — Zero-PNT Explicit Spiky-Strip Finiteness at `C = 2249 / 1000` (ZERO `n_max`, ZERO PNT!)**:
using only zero-PNT `record_explicit_syracuse_cycle_period_820` (`κ = 8.20`) and `cert2249`,
the set of nontrivial odd Syracuse cycle elements with UNBOUNDED `n_max` and up to
`k / (2 * (Nat.clog 3 (3 * syrCycleMin n₀ k) + 2))` spikes above `2.249 * n_min` is `Set.Finite`! -/
theorem syracuse_cycles_spiky_strip_2249_explicit_finite :
    Set.Finite {n₀ : ℕ | 1 < n₀ ∧ Odd n₀ ∧ ∃ k : ℕ, 0 < k ∧ syracuseIter k n₀ = n₀ ∧
      syrCycleExceedCount n₀ k 2249 1000 ≤
        k / (2 * (Nat.clog 3 (3 * syrCycleMin n₀ k) + 2))} := by
  refine syracuse_cycles_spiky_strip_finite_of_cert cert2249 checkStripCert_cert2249
    (cNum := 2249) (cDen := 1000) (p := 100) (q := 920)
    (by decide) (by norm_num) (by simp [cert2249]; norm_num)
    (by decide) (by decide) (by decide) cert2249_contr_qco ?_
  refine ⟨(10 : ℝ) ^ (-152 : ℤ), by positivity, fun hn hodd hk hcyc => ?_⟩
  exact le_of_lt (by simpa using record_explicit_syracuse_cycle_period_820 hn hodd hk hcyc)

/-- **Theorem 3.5(b) — Zero-PNT Primitive-Pair Spiky-Strip Finiteness at `C = 2249 / 1000`**. -/
theorem syracuse_primitive_cycles_spiky_strip_2249_explicit_finite :
    Set.Finite {p_pair : ℕ × ℕ | 1 < p_pair.1 ∧ Odd p_pair.1 ∧ 0 < p_pair.2 ∧
      syracuseIter p_pair.2 p_pair.1 = p_pair.1 ∧
      (∀ i < p_pair.2, ∀ j < p_pair.2, syracuseIter i p_pair.1 = syracuseIter j p_pair.1 → i = j) ∧
      syrCycleExceedCount p_pair.1 p_pair.2 2249 1000 ≤
        p_pair.2 / (2 * (Nat.clog 3 (3 * syrCycleMin p_pair.1 p_pair.2) + 2))} := by
  refine syracuse_primitive_cycles_spiky_strip_finite_of_cert cert2249 checkStripCert_cert2249
    (cNum := 2249) (cDen := 1000) (p := 100) (q := 920)
    (by decide) (by norm_num) (by simp [cert2249]; norm_num)
    (by decide) (by decide) (by decide) cert2249_contr_qco ?_
  refine ⟨(10 : ℝ) ^ (-152 : ℤ), by positivity, fun hn hodd hk hcyc => ?_⟩
  exact le_of_lt (by simpa using record_explicit_syracuse_cycle_period_820 hn hodd hk hcyc)

end SpikyStripFiniteness

end
