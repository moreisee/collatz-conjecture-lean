module

public import Collatz.TaoFLLN
public import Collatz.TaoTheorem11
public import Collatz.TaoWeakL2Pushforward
public import Collatz.TaoNaturalDensityCore
public import Collatz.TaoProp108
public import Collatz.TaoSection2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Lagarias–Weiss (1992) Descent-Time Scaling Laws in Natural Density 1

Building unconditionally on `Collatz.TaoFLLN`, `Collatz.TaoTheorem11`,
`Collatz.TaoWeakL2Pushforward`, `Collatz.TaoNaturalDensityCore`, `Collatz.TaoProp108`,
and `Collatz.TaoSection2` using purely elementary finite `Finset` sums (no measure-theoretic
machinery, no infinite series, zero edits to existing audited files, and strictly standard
Lean foundations `{propext, Classical.choice, Quot.sound}`), this module establishes:

1. **Sharp-Constant Timed Tao Theorem 1.7 in Logarithmic Density**:
   - `JointTimedDescent` (`E_{N₀, C₀, C₁}^{joint}`), `taoTimedBlockProb`,
     `tao_timed_goodTube_transfer_step`, `tao_timed_goodTube_transfer_final`,
     `tao_timed_block_step_of_goodTube`, `tao_timed_block_tail`.
   - `tao_timed_theorem_1_7_logDensity`: there exists an absolute constant `C_log > 0`
     (independent of `δ` and `N₀`) such that for every `δ > 0`, for all large `N₀`,
     the upper logarithmic density of odd `N` failing joint descent into `[1, N₀]` within
     `(1 / log(4/3) + δ/2) log N` Syracuse steps and `(3 / log(4/3) + δ/2) log N` Collatz
     steps is at most `C_log * (Real.log N₀)^(-1/5)`.

2. **Typical-Step Syracuse Forward Invariance & Upgrade B to Natural Density**:
   - `TypicalSyrForwardInv`, `upperNatDensity_le_rpow_upperLogDensity_of_typical_syr_inv`
     (`upperNatDensity E ≤ C_η * (upperLogDensity E)^(1/2 - η)` for every typical-step
     Syracuse forward-invariant odd predicate `E`).
   - `badJointTimed_typical_syr_inv` & `tao_timed_cutoff_quant_natDensity`
     (`upperNatDensity ≤ K_η * (Real.log N₀)^(-1/10 + η)`).

3. **Exact Lagarias–Weiss (1992) Scaling Laws in Natural Density 1 & Corollaries**:
   - `lagarias_weiss_upper_natDensityOne`: sharp upper bounds `1 / log(4/3) + δ` (Syracuse)
     and `3 / log(4/3) + δ` (full Collatz) in `HasNatDensityOne` for EVERY diverging `f(n) → ∞`.
   - `lagarias_weiss_joint_natDensityOne`, `lagarias_weiss_syracuse_natDensityOne`,
     `lagarias_weiss_collatz_natDensityOne`: exact two-sided concentration around `1 / log(4/3)`
     (Syracuse) and `3 / log(4/3)` (full Collatz) in `HasNatDensityOne` for EVERY diverging
     `f(n) → ∞` satisfying `∀ ε > 0, ∃ N_ε, ∀ n ≥ N_ε, f n ≤ (n : ℝ)^ε`.
   - `lagarias_weiss_log_log_natDensityOne`: concrete specialization `f(n) = log (log n)`.
   - `lagarias_weiss_constant_cutoff_quant_natDensity`: fixed cutoff `N₀ ≥ N_*(δ)` quantitative
     two-sided error bound `≤ K_η * (Real.log N₀)^(-1/10 + η)`.
   - `lagarias_weiss_ap_natDensityOne`: full Lagarias–Weiss scaling law along every arithmetic
     progression `n ↦ a * n + b` (`a ≥ 1`, `b : ℕ`).
-/

@[expose] public section

/-!
## 1. Sharp-Constant Timed Tao Theorem 1.7 in Logarithmic Density
-/

section TimedTaoSection2

open scoped Classical

private theorem log_four_thirds_eq_lw :
    Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
    Real.log_pow]
  push_cast; ring

private theorem log_four_thirds_le_third_lw : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  linarith

private theorem log_three_lt_eight_fifths_log_two_lw :
    Real.log 3 < (8 / 5 : ℝ) * Real.log 2 := by
  have hpow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private theorem syracuseIter_pos_lw {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    1 ≤ syracuseIter m N := by
  cases m with
  | zero => simpa [syracuseIter_zero] using hN
  | succ m =>
    rw [syracuseIter_succ']
    exact syracuseStep_pos _

private theorem logOddProb_mono_on_lw {a b : ℝ} {P Q : ℕ → Prop}
    (h : ∀ N ∈ logOddSet a b, P N → Q N) :
    logOddProb a b P ≤ logOddProb a b Q := by
  unfold logOddProb
  apply div_le_div_of_nonneg_right _ (logOddSum_nonneg a b)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    exact ⟨hN.1, h N hN.1 hN.2⟩
  · intro _ _ _; positivity

private theorem four_le_two_pow_1001_lw : (4 : ℝ) ≤ (2 : ℝ) ^ 1001 := by
  calc
    (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    _ ≤ (2 : ℝ) ^ (1001 : ℕ) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by decide : 2 ≤ 1001)

private theorem one_lt_two_pow_1001_lw : (1 : ℝ) < (2 : ℝ) ^ 1001 :=
  lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) four_le_two_pow_1001_lw

private theorem two_mul_le_rpow_taoAlpha_lw {y : ℝ} (hy : (2 : ℝ) ^ 1001 ≤ y) :
    2 * y ≤ y ^ taoAlpha := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hpow : (2 : ℝ) ≤ y ^ ((1 : ℝ) / 1000) := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((1001 : ℝ) / 1000) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = ((2 : ℝ) ^ (1001 : ℕ)) ^ ((1 : ℝ) / 1000) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ y ^ ((1 : ℝ) / 1000) := Real.rpow_le_rpow (by positivity) hy (by norm_num)
  have hsplit : y ^ taoAlpha = y * y ^ ((1 : ℝ) / 1000) := by
    have hsum : taoAlpha = 1 + (1 : ℝ) / 1000 := by unfold taoAlpha; norm_num
    rw [hsum, Real.rpow_add hy_pos, Real.rpow_one]
  rw [hsplit]
  have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt hy_pos)
  linarith only [hmul]

private theorem rpow_ge_base_lw {x t : ℝ} (hx : 1 ≤ x) (ht : 1 ≤ t) :
    x ≤ x ^ t := by
  calc
    x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ t := Real.rpow_le_rpow_of_exponent_le hx ht

private theorem logOddSum_block_pos_lw {y : ℝ} (hy : (2 : ℝ) ^ 1001 ≤ y) :
    0 < logOddSum y (y ^ taoAlpha) :=
  logOddSum_pos_of_ge_four (le_trans four_le_two_pow_1001_lw hy) (two_mul_le_rpow_taoAlpha_lw hy)

private theorem geom_sum_le_inv_one_sub_lw {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1q]
  have hg := geom_sum_mul q n
  have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
  have hneg : (∑ k ∈ Finset.range n, q ^ k) * (1 - q) = 1 - q ^ n := by
    have := neg_inj.mpr hg
    linarith
  linarith

private theorem log_le_harmonicSum_lw {X : ℕ} (hX : 1 ≤ X) :
    Real.log (X : ℝ) ≤ harmonicSum X := by
  have hstep : ∀ n : ℕ, 1 ≤ n →
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ (1 : ℝ) / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / (n : ℝ))
    rw [Real.log_div (by positivity) (ne_of_gt hn_pos)] at h1
    have hsub : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by
      push_cast; field_simp [ne_of_gt hn_pos]; ring
    linarith only [h1, hsub]
  have hsum : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
      harmonicSum X := by
    unfold harmonicSum
    exact Finset.sum_le_sum fun n hn => hstep n (Finset.mem_Icc.mp hn).1
  have htele : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
      Real.log ((X + 1 : ℕ) : ℝ) := by
    have hrange : ∑ n ∈ Finset.Icc 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
        ∑ j ∈ Finset.range X, (Real.log ((j + 1 + 1 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj
        refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩
      · intro n hn; simp only [Finset.mem_Icc] at hn
        have : n - 1 + 1 = n := by omega
        rw [this]
    rw [hrange, Finset.sum_range_sub (fun j => Real.log ((j + 1 : ℕ) : ℝ)) X]
    simp
  have hmono : Real.log (X : ℝ) ≤ Real.log ((X + 1 : ℕ) : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hX) (by push_cast; linarith)
  linarith

private theorem sum_biUnion_le_of_nonneg_lw {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hunion := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have hinter : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
    linarith only [hunion, hinter, ih]

private theorem three_pow_n0_lt_half_lw {x : ℝ} (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x) :
    ((3 ^ ⌊Real.log x / (10 * Real.log 2)⌋₊ : ℕ) : ℝ) < x / 2 := by
  set L : ℝ := Real.log x
  set n₀ : ℕ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (10 : ℝ) ^ 20 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at h
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hlog2_hi : Real.log 2 < 7 / 10 := log_two_lt_070
  have hn0_le : (n₀ : ℝ) ≤ L / (10 * Real.log 2) := Nat.floor_le (by positivity)
  have hlog3 : Real.log 3 < (8 / 5 : ℝ) * Real.log 2 := log_three_lt_eight_fifths_log_two_lw
  have hlog_lt : Real.log ((3 : ℝ) ^ n₀) < Real.log (x / 2) := by
    rw [Real.log_pow, Real.log_div (ne_of_gt hx_pos) (by norm_num)]
    have h1 : (n₀ : ℝ) * Real.log 3 ≤ (n₀ : ℝ) * ((8 / 5 : ℝ) * Real.log 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlog3) (Nat.cast_nonneg n₀)
    have h2 : (n₀ : ℝ) * Real.log 2 ≤ L / 10 := by
      have hm := mul_le_mul_of_nonneg_right hn0_le (le_of_lt hlog2_pos)
      have hrew : L / (10 * Real.log 2) * Real.log 2 = L / 10 := by
        field_simp [ne_of_gt hlog2_pos]
      rwa [hrew] at hm
    have hrew : (n₀ : ℝ) * ((8 / 5 : ℝ) * Real.log 2) = (8 / 5 : ℝ) * ((n₀ : ℝ) * Real.log 2) := by ring
    linarith only [h1, h2, hrew, hL, hlog2_hi]
  have hlt := (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_lt
  simpa using hlt

private theorem rpow_35_bounds_lw {L : ℝ} (hL : (10 : ℝ) ^ 20 ≤ L) :
    (10 : ℝ) ^ 12 ≤ L ^ ((3 : ℝ) / 5) ∧
    L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 8 ≤ L := by
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL
  have h1 : (10 : ℝ) ^ 12 ≤ L ^ ((3 : ℝ) / 5) := by
    have heq : (10 : ℝ) ^ (12 : ℕ) = ((10 : ℝ) ^ (20 : ℕ)) ^ ((3 : ℝ) / 5) := by
      rw [← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have h25 : (10 : ℝ) ^ 8 ≤ L ^ ((2 : ℝ) / 5) := by
    have heq : (10 : ℝ) ^ (8 : ℕ) = ((10 : ℝ) ^ (20 : ℕ)) ^ ((2 : ℝ) / 5) := by
      rw [← Real.rpow_natCast (10 : ℝ) 20, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [heq]
    exact Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have h2 : L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 8 ≤ L := by
    calc
      L ^ ((3 : ℝ) / 5) * (10 : ℝ) ^ 8
          ≤ L ^ ((3 : ℝ) / 5) * L ^ ((2 : ℝ) / 5) :=
            mul_le_mul_of_nonneg_left h25 (by positivity)
      _ = L := by rw [← Real.rpow_add hL_pos]; norm_num
  exact ⟨h1, h2⟩

private theorem delta_budget_rpow_lw {δ L : ℝ} (hδ : 0 < δ) (hL_pos : 0 < L)
    (hL_δ : ((152000 : ℝ) / δ) ^ ((5 : ℝ) / 2) ≤ L) :
    38 * L ^ ((3 : ℝ) / 5) ≤ (δ / 4000) * L := by
  have h1 : 152000 / δ ≤ L ^ ((2 : ℝ) / 5) := by
    have h := Real.rpow_le_rpow (by positivity) hL_δ (by norm_num : (0 : ℝ) ≤ 2 / 5)
    rw [← Real.rpow_mul (by positivity), show ((5 : ℝ) / 2) * (2 / 5) = 1 by norm_num,
      Real.rpow_one] at h
    exact h
  have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (δ / 4000) * L ^ ((3 : ℝ) / 5))
  have hlhs : 152000 / δ * ((δ / 4000) * L ^ ((3 : ℝ) / 5)) = 38 * L ^ ((3 : ℝ) / 5) := by
    field_simp [ne_of_gt hδ]; norm_num
  have hrhs : L ^ ((2 : ℝ) / 5) * ((δ / 4000) * L ^ ((3 : ℝ) / 5)) = (δ / 4000) * L := by
    calc
      L ^ ((2 : ℝ) / 5) * ((δ / 4000) * L ^ ((3 : ℝ) / 5))
          = (δ / 4000) * (L ^ ((2 : ℝ) / 5) * L ^ ((3 : ℝ) / 5)) := by ring
      _ = (δ / 4000) * L := by rw [← Real.rpow_add hL_pos]; norm_num
  linarith only [h2, hlhs, hrhs]

/-- Joint timed descent predicate `E_{N₀, C₀, C₁}^{joint}(m)`:
there exists `k : ℕ` reaching `syracuseIter k m ≤ N₀` within BOTH Syracuse budget
`k ≤ C₀ log(max 1 m)` AND full Collatz budget `syracuseCollatzSteps k m ≤ C₁ log(max 1 m)`. -/
def JointTimedDescent (N₀ : ℕ) (C₀ C₁ : ℝ) (m : ℕ) : Prop :=
  ∃ k : ℕ, syracuseIter k m ≤ N₀ ∧
    (k : ℝ) ≤ C₀ * Real.log (max 1 (m : ℝ)) ∧
    (syracuseCollatzSteps k m : ℝ) ≤ C₁ * Real.log (max 1 (m : ℝ))

/-- Timed block probability `B_{C₀, C₁}(N₀, x)` on `[x^α, (x^α)^α]`. -/
noncomputable def taoTimedBlockProb (N₀ : ℕ) (C₀ C₁ x : ℝ) : ℝ :=
  logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha)
    (fun N => reachesLe x N ∧ JointTimedDescent N₀ C₀ C₁ (firstPassageLoc x N))

/-- **Unified Core of Lemma 2.1**: under `goodTube x n₀ (syracuseVals n₀ N)`,
if `firstPassageLoc x N` satisfies `JointTimedDescent N₀ C₀ C₁` with
`C₀ = 1/log(4/3) + δ/2` and `C₁ = 3/log(4/3) + δ/2`, then so does `syracuseIter t₁ N`
for every `t₁ ≤ firstPassageTime x N` satisfying either `t₁ = firstPassageTime x N` or
`Real.log (syracuseIter t₁ N) - Real.log x > Real.log x / 2000`. -/
private theorem tao_timed_goodTube_core {δ x : ℝ} {N₀ N t₁ : ℕ}
    (hδ : 0 < δ) (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hL_δ : ((152000 : ℝ) / δ) ^ ((5 : ℝ) / 2) ≤ Real.log x)
    (hN1 : 1 ≤ N)
    (hgt : goodTube x ⌊Real.log x / (10 * Real.log 2)⌋₊
      (syracuseVals ⌊Real.log x / (10 * Real.log 2)⌋₊ N))
    (hrx : reachesLe x N)
    (ht0_le : firstPassageTime x N ≤ ⌊Real.log x / (10 * Real.log 2)⌋₊)
    (hjoint : JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
      (3 / Real.log (4 / 3 : ℝ) + δ / 2) (firstPassageLoc x N))
    (ht1_le : t₁ ≤ firstPassageTime x N)
    (hgap : t₁ = firstPassageTime x N ∨
      Real.log x / 2000 < Real.log (syracuseIter t₁ N : ℝ) - Real.log x) :
    JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
      (3 / Real.log (4 / 3 : ℝ) + δ / 2) (syracuseIter t₁ N) := by
  set t₀ : ℕ := firstPassageTime x N
  set M₀ : ℕ := firstPassageLoc x N
  set M₁ : ℕ := syracuseIter t₁ N
  set L : ℝ := Real.log x
  set n₀ : ℕ := ⌊L / (10 * Real.log 2)⌋₊
  set C₀ : ℝ := 1 / Real.log (4 / 3 : ℝ) + δ / 2
  set C₁ : ℝ := 3 / Real.log (4 / 3 : ℝ) + δ / 2
  rcases hgap with rfl | hlog_gap
  · dsimp only [M₁]; rwa [← firstPassageLoc_eq_syracuseIter hrx]
  · have ht1_lt : t₁ < t₀ := by
      by_contra hge
      have heq : t₁ = t₀ := by omega
      have hM1_le : (M₁ : ℝ) ≤ x := by
        dsimp only [M₁]; rw [heq, ← firstPassageLoc_eq_syracuseIter hrx]
        exact firstPassageLoc_le hrx
      have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (syracuseIter_pos_lw hN1 t₁)
      have hlog_le : Real.log (M₁ : ℝ) ≤ L := Real.log_le_log hM1_pos hM1_le
      have hL_ge : (10 : ℝ) ^ 20 ≤ L := by
        have h := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at h
      linarith only [hlog_gap, hlog_le, hL_ge]
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hL_ge : (10 : ℝ) ^ 20 ≤ L := by
      have h := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at h
    have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
    have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
    have hlog2_hi : Real.log 2 < 7 / 10 := log_two_lt_070
    have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
    have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third_lw
    have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith only [h43_gt]
    have hC0_pos : 0 < C₀ := by positivity
    have hC1_pos : 0 < C₁ := by positivity
    have hM0_pos_nat : 1 ≤ M₀ := by
      dsimp only [M₀]; rw [firstPassageLoc_eq_syracuseIter hrx]; exact syracuseIter_pos_lw hN1 t₀
    have hM1_pos_nat : 1 ≤ M₁ := syracuseIter_pos_lw hN1 t₁
    have hM0_pos : (0 : ℝ) < (M₀ : ℝ) := Nat.cast_pos.mpr hM0_pos_nat
    have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM1_pos_nat
    have hmaxM0 : max 1 (M₀ : ℝ) = (M₀ : ℝ) := max_eq_right (by exact_mod_cast hM0_pos_nat)
    have hmaxM1 : max 1 (M₁ : ℝ) = (M₁ : ℝ) := max_eq_right (by exact_mod_cast hM1_pos_nat)
    have hlogM0_le : Real.log (M₀ : ℝ) ≤ L := Real.log_le_log hM0_pos (firstPassageLoc_le hrx)
    rcases hjoint with ⟨k, hk_le, hk_syr, hk_col⟩
    rw [hmaxM0] at hk_syr hk_col
    have hk_syr_L : (k : ℝ) ≤ C₀ * L := le_trans hk_syr (mul_le_mul_of_nonneg_left hlogM0_le (le_of_lt hC0_pos))
    have hk_col_L : (syracuseCollatzSteps k M₀ : ℝ) ≤ C₁ * L :=
      le_trans hk_col (mul_le_mul_of_nonneg_left hlogM0_le (le_of_lt hC1_pos))
    -- Set `d := t₀ - 1 - t₁`, so `t₁ + d = t₀ - 1 < t₀ ≤ n₀` and `syracuseIter d M₁ > x`.
    set d : ℕ := t₀ - 1 - t₁
    have hd_add : t₁ + d = t₀ - 1 := by omega
    have hstep_gap : t₀ - t₁ = d + 1 := by omega
    have hiter_d : syracuseIter d M₁ = syracuseIter (t₀ - 1) N := by
      dsimp only [M₁]; rw [← syracuseIter_add, add_comm d t₁, hd_add]
    have hgt_x : x < (syracuseIter d M₁ : ℝ) := by
      rw [hiter_d]
      have hlt_find : t₀ - 1 < Nat.find hrx := by
        have ht0_eq : t₀ = Nat.find hrx := by dsimp only [t₀, firstPassageTime]; rw [dite_eq_left hrx]
        omega
      exact lt_of_not_ge (Nat.find_min hrx hlt_find)
    -- Affine bound `x / 2 < (3^d / 2^Sd) * M₁`.
    set Sd : ℕ := (syracuseVals d M₁).sum
    have h3d_lt : (3 : ℝ) ^ d < x / 2 := by
      have hle : (3 : ℝ) ^ d ≤ ((3 ^ n₀ : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (by omega : d ≤ n₀)
      exact lt_of_le_of_lt hle (three_pow_n0_lt_half_lw hx)
    have hhalf_lt : x / 2 < (3 : ℝ) ^ d / (2 : ℝ) ^ Sd * (M₁ : ℝ) := by
      have haff := syracuseIter_affine_eq d M₁
      have hlt_c := syrAffineConst_lt (syracuseVals d M₁)
      rw [syracuseVals_length] at hlt_c
      have hnat_lt : 2 ^ Sd * syracuseIter d M₁ < 3 ^ d * M₁ + 3 ^ d * 2 ^ Sd := by
        dsimp only [Sd]; omega
      have hR_lt : (2 : ℝ) ^ Sd * (syracuseIter d M₁ : ℝ) <
          (3 : ℝ) ^ d * (M₁ : ℝ) + (3 : ℝ) ^ d * (2 : ℝ) ^ Sd := by exact_mod_cast hnat_lt
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ Sd := by positivity
      have hdiv := (div_lt_div_iff_of_pos_right h2_pos).mpr hR_lt
      have hLrew : (2 : ℝ) ^ Sd * (syracuseIter d M₁ : ℝ) / (2 : ℝ) ^ Sd = (syracuseIter d M₁ : ℝ) :=
        mul_div_cancel_left₀ _ (ne_of_gt h2_pos)
      have hRrew : ((3 : ℝ) ^ d * (M₁ : ℝ) + (3 : ℝ) ^ d * (2 : ℝ) ^ Sd) / (2 : ℝ) ^ Sd =
          (3 : ℝ) ^ d / (2 : ℝ) ^ Sd * (M₁ : ℝ) + (3 : ℝ) ^ d := by
        field_simp [ne_of_gt h2_pos]
      linarith only [hgt_x, h3d_lt, hdiv, hLrew, hRrew]
    -- Good-tube deviation on `syracuseVals d M₁` and `syracuseVals (t₀ - t₁) M₁`.
    have hgt_dev := hgt.2.2
    have htake_sum : ∀ j ≤ n₀,
        |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)| < L ^ ((3 : ℝ) / 5) := by
      intro j hj
      have h := hgt_dev j hj
      rwa [syracuseVals_take hj N] at h
    have hSd_gt : 2 * (d : ℝ) - 2 * L ^ ((3 : ℝ) / 5) < (Sd : ℝ) := by
      have hsum_eq : (syracuseVals (t₁ + d) N).sum = (syracuseVals t₁ N).sum + Sd := by
        rw [syracuseVals_add t₁ d N, List.sum_append]
      have hsum_R : ((syracuseVals (t₁ + d) N).sum : ℝ) = ((syracuseVals t₁ N).sum : ℝ) + (Sd : ℝ) := by
        exact_mod_cast hsum_eq
      have h1 := (abs_lt.mp (htake_sum (t₁ + d) (by omega))).1
      have h2 := (abs_lt.mp (htake_sum t₁ (by omega))).2
      have hcast : ((t₁ + d : ℕ) : ℝ) = (t₁ : ℝ) + (d : ℝ) := Nat.cast_add t₁ d
      rw [hcast] at h1
      linarith only [hsum_R, h1, h2]
    have hSt_lt : ((syracuseVals (t₀ - t₁) M₁).sum : ℝ) <
        2 * ((t₀ - t₁ : ℕ) : ℝ) + 2 * L ^ ((3 : ℝ) / 5) := by
      have hsum_eq : (syracuseVals t₀ N).sum =
          (syracuseVals t₁ N).sum + (syracuseVals (t₀ - t₁) M₁).sum := by
        conv_lhs => rw [show t₀ = t₁ + (t₀ - t₁) by omega]
        rw [syracuseVals_add t₁ (t₀ - t₁) N, List.sum_append]
      have hsum_R : ((syracuseVals t₀ N).sum : ℝ) =
          ((syracuseVals t₁ N).sum : ℝ) + ((syracuseVals (t₀ - t₁) M₁).sum : ℝ) := by
        exact_mod_cast hsum_eq
      have h1 := (abs_lt.mp (htake_sum t₀ ht0_le)).2
      have h2 := (abs_lt.mp (htake_sum t₁ (by omega))).1
      have hcast : (t₀ : ℝ) = (t₁ : ℝ) + ((t₀ - t₁ : ℕ) : ℝ) := by
        exact_mod_cast (by omega : t₀ = t₁ + (t₀ - t₁))
      linarith only [hsum_R, h1, h2, hcast]
    -- Bound `(t₀ - t₁ : ℝ) < (log M₁ - L) / log(4/3) + 12 * L^(3/5)`.
    have hL35_ge : (10 : ℝ) ^ 12 ≤ L ^ ((3 : ℝ) / 5) := (rpow_35_bounds_lw hL_ge).1
    have hL35_pos : 0 < L ^ ((3 : ℝ) / 5) := lt_of_lt_of_le (by positivity) hL35_ge
    have hgap_syr : ((t₀ - t₁ : ℕ) : ℝ) <
        (Real.log (M₁ : ℝ) - L) / Real.log (4 / 3 : ℝ) + 12 * L ^ ((3 : ℝ) / 5) := by
      have hlog := Real.log_lt_log (by positivity) hhalf_lt
      rw [Real.log_div (ne_of_gt hx_pos) (by norm_num),
        Real.log_mul (by positivity) (ne_of_gt hM1_pos),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at hlog
      have hSd_log2 : (2 * (d : ℝ) - 2 * L ^ ((3 : ℝ) / 5)) * Real.log 2 < (Sd : ℝ) * Real.log 2 :=
        mul_lt_mul_of_pos_right hSd_gt hlog2_pos
      have hstep_R : ((t₀ - t₁ : ℕ) : ℝ) = (d : ℝ) + 1 := by exact_mod_cast hstep_gap
      have hrew_d : (d : ℝ) * Real.log 3 - 2 * (d : ℝ) * Real.log 2 =
          -(d : ℝ) * Real.log (4 / 3 : ℝ) := by rw [log_four_thirds_eq_lw]; ring
      have hprod_lt : ((t₀ - t₁ : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) <
          (Real.log (M₁ : ℝ) - L) + 3 * L ^ ((3 : ℝ) / 5) := by
        have h3L : Real.log 2 + Real.log (4 / 3 : ℝ) + 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 <
            3 * L ^ ((3 : ℝ) / 5) := by
          have hm := mul_lt_mul_of_pos_left hlog2_hi (by positivity : 0 < 2 * L ^ ((3 : ℝ) / 5))
          linarith only [hm, hlog2_hi, h43_le, hL35_ge]
        have hrew_sd : (2 * (d : ℝ) - 2 * L ^ ((3 : ℝ) / 5)) * Real.log 2 =
            2 * (d : ℝ) * Real.log 2 - 2 * L ^ ((3 : ℝ) / 5) * Real.log 2 := by ring
        have hrew_step : ((t₀ - t₁ : ℕ) : ℝ) * Real.log (4 / 3 : ℝ) =
            (d : ℝ) * Real.log (4 / 3 : ℝ) + Real.log (4 / 3 : ℝ) := by rw [hstep_R]; ring
        linarith only [hlog, hSd_log2, hrew_sd, hrew_d, hrew_step, h3L]
      have hdiv := (div_lt_div_iff_of_pos_right h43_pos).mpr hprod_lt
      rw [mul_div_cancel_right₀ _ (ne_of_gt h43_pos), add_div] at hdiv
      have h12 : 3 * L ^ ((3 : ℝ) / 5) / Real.log (4 / 3 : ℝ) ≤ 12 * L ^ ((3 : ℝ) / 5) := by
        rw [div_le_iff₀ h43_pos]
        have hm := mul_lt_mul_of_pos_left h43_gt (by positivity : 0 < 12 * L ^ ((3 : ℝ) / 5))
        linarith only [hm]
      linarith only [hdiv, h12]
    -- Bound `(syracuseCollatzSteps (t₀ - t₁) M₁ : ℝ) < 3 * (log M₁ - L) / log(4/3) + 38 * L^(3/5)`.
    have hgap_col : (syracuseCollatzSteps (t₀ - t₁) M₁ : ℝ) <
        3 * (Real.log (M₁ : ℝ) - L) / Real.log (4 / 3 : ℝ) + 38 * L ^ ((3 : ℝ) / 5) := by
      rw [syracuseCollatzSteps_eq_add_sum, Nat.cast_add]
      have hrew : 3 * ((Real.log (M₁ : ℝ) - L) / Real.log (4 / 3 : ℝ)) =
          3 * (Real.log (M₁ : ℝ) - L) / Real.log (4 / 3 : ℝ) := by ring
      linarith only [hSt_lt, hgap_syr, hrew]
    -- Assemble `k' := (t₀ - t₁) + k` and close both budgets using `delta_budget_rpow_lw`.
    have h38_le : 38 * L ^ ((3 : ℝ) / 5) ≤ (δ / 2) * (Real.log (M₁ : ℝ) - L) := by
      have h1 := delta_budget_rpow_lw hδ hL_pos hL_δ
      have h2 := mul_lt_mul_of_pos_left hlog_gap (by positivity : 0 < δ / 2)
      have hrew : (δ / 2) * (L / 2000) = (δ / 4000) * L := by ring
      linarith only [h1, h2, hrew]
    refine ⟨(t₀ - t₁) + k, ?_, ?_, ?_⟩
    · rw [add_comm, syracuseIter_add]
      have hiter_eq : syracuseIter (t₀ - t₁) M₁ = M₀ := by
        dsimp only [M₁, M₀]
        rw [← syracuseIter_add, show t₀ - t₁ + t₁ = t₀ by omega, firstPassageLoc_eq_syracuseIter hrx]
      rwa [hiter_eq]
    · rw [hmaxM1, Nat.cast_add]
      have hident : C₀ * L + (Real.log (M₁ : ℝ) - L) / Real.log (4 / 3 : ℝ) =
          C₀ * Real.log (M₁ : ℝ) - (δ / 2) * (Real.log (M₁ : ℝ) - L) := by
        dsimp only [C₀]; ring
      linarith only [hk_syr_L, hgap_syr, hident, h38_le, hL35_pos]
    · rw [hmaxM1, syracuseCollatzSteps_add, Nat.cast_add]
      have hiter_eq : syracuseIter (t₀ - t₁) M₁ = M₀ := by
        dsimp only [M₁, M₀]
        rw [← syracuseIter_add, show t₀ - t₁ + t₁ = t₀ by omega, firstPassageLoc_eq_syracuseIter hrx]
      rw [hiter_eq]
      have hident : C₁ * L + 3 * (Real.log (M₁ : ℝ) - L) / Real.log (4 / 3 : ℝ) =
          C₁ * Real.log (M₁ : ℝ) - (δ / 2) * (Real.log (M₁ : ℝ) - L) := by
        dsimp only [C₁]; ring
      linarith only [hk_col_L, hgap_col, hident, h38_le]

/-- **Lemma 2.1(1) (Interior `B_step` Good-Tube Transfer)**:
for `N ∈ logOddSet (x^(α^2)) ((x^(α^2))^α)` satisfying `goodTube x n₀ (syracuseVals n₀ N)`
and `JointTimedDescent N₀ C₀ C₁ (firstPassageLoc x N)`, BOTH `reachesLe (x^α) N` and
`JointTimedDescent N₀ C₀ C₁ (firstPassageLoc (x^α) N)` hold! -/
theorem tao_timed_goodTube_transfer_step {δ x : ℝ} {N₀ N : ℕ}
    (hδ : 0 < δ) (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hL_δ : ((152000 : ℝ) / δ) ^ ((5 : ℝ) / 2) ≤ Real.log x)
    (hN : N ∈ logOddSet (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha))
    (hgt : goodTube x ⌊Real.log x / (10 * Real.log 2)⌋₊
      (syracuseVals ⌊Real.log x / (10 * Real.log 2)⌋₊ N))
    (hjoint : JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
      (3 / Real.log (4 / 3 : ℝ) + δ / 2) (firstPassageLoc x N)) :
    reachesLe (x ^ taoAlpha) N ∧
      JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
        (3 / Real.log (4 / 3 : ℝ) + δ / 2) (firstPassageLoc (x ^ taoAlpha) N) := by
  set L : ℝ := Real.log x
  set n₀ : ℕ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL_ge : (10 : ℝ) ^ 20 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at h
  have hx_gt1 : 1 < x := by
    have : Real.log 1 < Real.log x := by rw [Real.log_one]; linarith only [hL_ge]
    exact (Real.log_lt_log_iff (by norm_num) hx_pos).mp this
  have hxa_le_xa2 : x ^ taoAlpha ≤ x ^ (taoAlpha ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1)
      (by unfold taoAlpha; norm_num)
  have hx_le_xa : x ≤ x ^ taoAlpha :=
    rpow_ge_base_lw (le_of_lt hx_gt1) (le_of_lt taoAlpha_gt_one)
  have hN_ge_xa2 : x ^ (taoAlpha ^ 2) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1)
  have hN_gt_xa : x ^ taoAlpha < (N : ℝ) := by
    have hlt : x ^ taoAlpha < x ^ (taoAlpha ^ 2) :=
      Real.rpow_lt_rpow_of_exponent_lt hx_gt1 (by unfold taoAlpha; norm_num)
    exact lt_of_lt_of_le hlt hN_ge_xa2
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le hx_gt1 hx_le_xa) (le_of_lt hN_gt_xa)
    exact_mod_cast le_of_lt this
  have hrx : reachesLe x N :=
    ⟨n₀, syracuseIter_n0_le_of_goodTube hx hxa_le_xa2 le_rfl hN hgt⟩
  have hrxa : reachesLe (x ^ taoAlpha) N := by
    rcases hrx with ⟨k, hk⟩; exact ⟨k, le_trans hk hx_le_xa⟩
  refine ⟨hrxa, ?_⟩
  have ht0_le : firstPassageTime x N ≤ n₀ := by
    unfold firstPassageTime; rw [dite_eq_left hrx]
    exact Nat.find_min' hrx (syracuseIter_n0_le_of_goodTube hx hxa_le_xa2 le_rfl hN hgt)
  set t₁ : ℕ := firstPassageTime (x ^ taoAlpha) N
  have ht1_le : t₁ ≤ firstPassageTime x N := firstPassageTime_anti hx_le_xa hrx
  have ht1_pos : 1 ≤ t₁ := by
    by_contra h0
    have hz : t₁ = 0 := by omega
    have hle := firstPassageLoc_le hrxa
    rw [firstPassageLoc_eq_syracuseIter hrxa, show firstPassageTime (x ^ taoAlpha) N = 0 from hz,
      syracuseIter_zero] at hle
    linarith only [hN_gt_xa, hle]
  -- By minimality of `t₁`, `syracuseIter (t₁ - 1) N > x ^ taoAlpha`, and `goodTube` bounds the single valuation `a`.
  have hprev_gt : x ^ taoAlpha < (syracuseIter (t₁ - 1) N : ℝ) := by
    have hlt_find : t₁ - 1 < Nat.find hrxa := by
      have ht1_eq : t₁ = Nat.find hrxa := by dsimp only [t₁, firstPassageTime]; rw [dite_eq_left hrxa]
      omega
    exact lt_of_not_ge (Nat.find_min hrxa hlt_find)
  set prev : ℕ := syracuseIter (t₁ - 1) N
  set a : ℕ := syracuseVal prev
  have hM1_eq : syracuseIter t₁ N = syracuseStep prev := by
    conv_lhs => rw [show t₁ = (t₁ - 1) + 1 by omega, syracuseIter_succ']
  have hmul_gt : x ^ taoAlpha < (2 : ℝ) ^ a * (syracuseIter t₁ N : ℝ) := by
    rw [hM1_eq]
    have hnat : prev < 2 ^ a * syracuseStep prev := by
      have h := syracuseVal_mul_syracuseStep prev; dsimp only [a]; omega
    have hR : (prev : ℝ) < (2 : ℝ) ^ a * (syracuseStep prev : ℝ) := by exact_mod_cast hnat
    linarith only [hprev_gt, hR]
  have ha_lt : (a : ℝ) < 2 + 2 * L ^ ((3 : ℝ) / 5) := by
    have hsum_eq : (syracuseVals t₁ N).sum = (syracuseVals (t₁ - 1) N).sum + a := by
      conv_lhs => rw [show t₁ = (t₁ - 1) + 1 by omega]
      rw [syracuseVals_add (t₁ - 1) 1 N, List.sum_append]
      simp [syracuseVals, a, prev]
    have hsum_R : ((syracuseVals t₁ N).sum : ℝ) = ((syracuseVals (t₁ - 1) N).sum : ℝ) + (a : ℝ) := by
      exact_mod_cast hsum_eq
    have h1 := (abs_lt.mp (by have h := hgt.2.2 t₁ (le_trans ht1_le ht0_le); rwa [syracuseVals_take (le_trans ht1_le ht0_le) N] at h)).2
    have h2 := (abs_lt.mp (by have h := hgt.2.2 (t₁ - 1) (by omega); rwa [syracuseVals_take (by omega) N] at h)).1
    have hcast : (t₁ : ℝ) = ((t₁ - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : t₁ = t₁ - 1 + 1)
    linarith only [hsum_R, h1, h2, hcast]
  have hlog_gap : L / 2000 < Real.log (syracuseIter t₁ N : ℝ) - L := by
    have hM1_pos : (0 : ℝ) < (syracuseIter t₁ N : ℝ) := Nat.cast_pos.mpr (syracuseIter_pos_lw hN1 t₁)
    have hlog := Real.log_lt_log (Real.rpow_pos_of_pos hx_pos _) hmul_gt
    rw [Real.log_rpow hx_pos, Real.log_mul (by positivity) (ne_of_gt hM1_pos), Real.log_pow] at hlog
    have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
    have hlog2_hi : Real.log 2 < 7 / 10 := log_two_lt_070
    have ha_l2 : (a : ℝ) * Real.log 2 < (2 + 2 * L ^ ((3 : ℝ) / 5)) * Real.log 2 :=
      mul_lt_mul_of_pos_right ha_lt hlog2_pos
    have ⟨hL35_ge, hL35_mul⟩ := rpow_35_bounds_lw hL_ge
    have hsmall : (2 + 2 * L ^ ((3 : ℝ) / 5)) * Real.log 2 < L / 2000 := by
      have hm := mul_lt_mul_of_pos_left hlog2_hi (by positivity : 0 < 2 + 2 * L ^ ((3 : ℝ) / 5))
      linarith only [hm, hL35_ge, hL35_mul]
    have hta : taoAlpha = 1 + 1 / 1000 := by unfold taoAlpha; norm_num
    rw [hta] at hlog
    linarith only [hlog, ha_l2, hsmall]
  rw [firstPassageLoc_eq_syracuseIter hrxa]
  exact tao_timed_goodTube_core hδ hx hL_δ hN1 hgt hrx ht0_le hjoint ht1_le (Or.inr hlog_gap)

/-- **Lemma 2.1(2) (Final Block Extraction)**:
for `N ∈ logOddSet (x^α) ((x^α)^α)` satisfying `goodTube x n₀ (syracuseVals n₀ N)` and
`JointTimedDescent N₀ C₀ C₁ (firstPassageLoc x N)`, `JointTimedDescent N₀ C₀ C₁ N` holds! -/
theorem tao_timed_goodTube_transfer_final {δ x : ℝ} {N₀ N : ℕ}
    (hδ : 0 < δ) (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hL_δ : ((152000 : ℝ) / δ) ^ ((5 : ℝ) / 2) ≤ Real.log x)
    (hN : N ∈ logOddSet (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha))
    (hgt : goodTube x ⌊Real.log x / (10 * Real.log 2)⌋₊
      (syracuseVals ⌊Real.log x / (10 * Real.log 2)⌋₊ N))
    (hjoint : JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
      (3 / Real.log (4 / 3 : ℝ) + δ / 2) (firstPassageLoc x N)) :
    JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
      (3 / Real.log (4 / 3 : ℝ) + δ / 2) N := by
  set L : ℝ := Real.log x
  set n₀ : ℕ := ⌊L / (10 * Real.log 2)⌋₊
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL_ge : (10 : ℝ) ^ 20 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at h
  have hx_gt1 : 1 < x := by
    have : Real.log 1 < Real.log x := by rw [Real.log_one]; linarith only [hL_ge]
    exact (Real.log_lt_log_iff (by norm_num) hx_pos).mp this
  have hxa_le_xa2 : x ^ taoAlpha ≤ x ^ (taoAlpha ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le (le_of_lt hx_gt1) (by unfold taoAlpha; norm_num)
  have hN_ge_xa : x ^ taoAlpha ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1).1)
  have hN1 : 1 ≤ N := by
    have hx_le_xa : x ≤ x ^ taoAlpha := rpow_ge_base_lw (le_of_lt hx_gt1) (le_of_lt taoAlpha_gt_one)
    have : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le hx_gt1 hx_le_xa) hN_ge_xa
    exact_mod_cast le_of_lt this
  have hrx : reachesLe x N :=
    ⟨n₀, syracuseIter_n0_le_of_goodTube hx le_rfl hxa_le_xa2 hN hgt⟩
  have ht0_le : firstPassageTime x N ≤ n₀ := by
    unfold firstPassageTime; rw [dite_eq_left hrx]
    exact Nat.find_min' hrx (syracuseIter_n0_le_of_goodTube hx le_rfl hxa_le_xa2 hN hgt)
  have hlog_gap : L / 2000 < Real.log (syracuseIter 0 N : ℝ) - L := by
    rw [syracuseIter_zero]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hN_ge_xa
    rw [Real.log_rpow hx_pos] at h
    have hta : taoAlpha = 1 + 1 / 1000 := by unfold taoAlpha; norm_num
    rw [hta] at h
    linarith only [h, hL_ge]
  simpa only [syracuseIter_zero] using
    tao_timed_goodTube_core hδ hx hL_δ hN1 hgt hrx ht0_le hjoint (Nat.zero_le _) (Or.inr hlog_gap)

/-- **One-Step Timed Block Recursion (`tao_timed_block_step_of_goodTube`)**:
from `Prop110Bound`'s stability clause and `logOddProb_not_goodTube` at `y = x^(α^2)`,
`taoTimedBlockProb N₀ C₀ C₁ x - (C_110 + C_gt) * (Real.log x)^(-1/5) ≤ taoTimedBlockProb N₀ C₀ C₁ (x^α)`. -/
theorem tao_timed_block_step_of_goodTube {δ C_110 C_gt x : ℝ} {N₀ : ℕ}
    (hδ : 0 < δ) (hx : Real.exp ((10 : ℝ) ^ 20) ≤ x)
    (hL_δ : ((152000 : ℝ) / δ) ^ ((5 : ℝ) / 2) ≤ Real.log x)
    (hgt_tail : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => ¬ goodTube x ⌊Real.log x / (10 * Real.log 2)⌋₊
        (syracuseVals ⌊Real.log x / (10 * Real.log 2)⌋₊ N)) ≤
      C_gt * (Real.log x) ^ (-(1 / 5 : ℝ)))
    (hstab : |logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha)
        (fun N => JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
          (3 / Real.log (4 / 3 : ℝ) + δ / 2) (firstPassageLoc x N)) -
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
          (3 / Real.log (4 / 3 : ℝ) + δ / 2) (firstPassageLoc x N))| ≤
      C_110 * (Real.log x) ^ (-(1 / 5 : ℝ))) :
    taoTimedBlockProb N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
        (3 / Real.log (4 / 3 : ℝ) + δ / 2) x -
        (C_110 + C_gt) * (Real.log x) ^ (-(1 / 5 : ℝ)) ≤
      taoTimedBlockProb N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
        (3 / Real.log (4 / 3 : ℝ) + δ / 2) (x ^ taoAlpha) := by
  set C₀ : ℝ := 1 / Real.log (4 / 3 : ℝ) + δ / 2
  set C₁ : ℝ := 3 / Real.log (4 / 3 : ℝ) + δ / 2
  set n₀ : ℕ := ⌊Real.log x / (10 * Real.log 2)⌋₊
  have hx_nn : 0 ≤ x := le_of_lt (lt_of_lt_of_le (Real.exp_pos _) hx)
  have hsq : (x ^ taoAlpha) ^ taoAlpha = x ^ (taoAlpha ^ 2) := by
    rw [← Real.rpow_mul hx_nn, sq]
  let E : ℕ → Prop := JointTimedDescent N₀ C₀ C₁
  have h1 : taoTimedBlockProb N₀ C₀ C₁ x ≤
      logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (firstPassageLoc x N)) :=
    logOddProb_mono _ _ (fun _ h => h.2)
  have h2 : logOddProb (x ^ taoAlpha) ((x ^ taoAlpha) ^ taoAlpha) (fun N => E (firstPassageLoc x N)) -
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => E (firstPassageLoc x N)) ≤ C_110 * (Real.log x) ^ (-(1 / 5 : ℝ)) :=
    (abs_le.mp hstab).2
  have h3 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => E (firstPassageLoc x N)) ≤
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => goodTube x n₀ (syracuseVals n₀ N) ∧ E (firstPassageLoc x N)) +
      logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
        (fun N => ¬ goodTube x n₀ (syracuseVals n₀ N)) := by
    refine le_trans (logOddProb_mono _ _ fun N hEN => ?_) (logOddProb_or_le _ _ _ _)
    by_cases hg : goodTube x n₀ (syracuseVals n₀ N)
    · exact Or.inl ⟨hg, hEN⟩
    · exact Or.inr hg
  have h4 : logOddProb (x ^ (taoAlpha ^ 2)) ((x ^ (taoAlpha ^ 2)) ^ taoAlpha)
      (fun N => goodTube x n₀ (syracuseVals n₀ N) ∧ E (firstPassageLoc x N)) ≤
      taoTimedBlockProb N₀ C₀ C₁ (x ^ taoAlpha) := by
    unfold taoTimedBlockProb
    rw [hsq]
    exact logOddProb_mono_on_lw (fun N hN ⟨hgt, hE⟩ =>
      tao_timed_goodTube_transfer_step hδ hx hL_δ hN hgt hE)
  linarith only [h1, h2, h3, h4, hgt_tail]

/-- **Sharp-Constant Timed Block Tail (`tao_timed_block_tail`)**:
there exists an absolute constant `C_blk > 0` (independent of `δ` and `N₀`) such that for every
`δ > 0`, there exists `X₁(δ) ≥ 2^1001` such that for all `N₀ : ℕ` with `X₁(δ) ^ taoAlpha ≤ N₀`
and all `x ≥ N₀`,
`logOddProb x (x ^ taoAlpha) (fun N => ¬ JointTimedDescent N₀ C₀ C₁ N) ≤ C_blk * (Real.log N₀)^(-1/5)`. -/
theorem tao_timed_block_tail :
    ∃ C_blk : ℝ, 0 < C_blk ∧ ∀ δ : ℝ, 0 < δ →
      ∃ X₁ : ℝ, (2 : ℝ) ^ 1001 ≤ X₁ ∧
        ∀ N₀ : ℕ, X₁ ^ taoAlpha ≤ (N₀ : ℝ) →
          ∀ x : ℝ, (N₀ : ℝ) ≤ x →
            logOddProb x (x ^ taoAlpha)
              (fun N => ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
                (3 / Real.log (4 / 3 : ℝ) + δ / 2) N) ≤
              C_blk * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_prop_110_unconditional with ⟨X_110, _, C_110, hC110_pos, h110⟩
  rcases logOddProb_not_goodTube with ⟨X_gt, _, C_gt, hCgt_pos, hgt_prob⟩
  set q : ℝ := taoAlpha ^ (-(1 / 5 : ℝ))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos taoAlpha_pos _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg taoAlpha_gt_one (by norm_num)
  have h1q_pos : 0 < 1 - q := by linarith only [hq_lt1]
  set C_blk : ℝ := (C_110 + C_gt + (C_110 + C_gt) / (1 - q)) * taoAlpha ^ ((1 : ℝ) / 5)
  have hCblk_pos : 0 < C_blk := mul_pos (by positivity) (Real.rpow_pos_of_pos taoAlpha_pos _)
  refine ⟨C_blk, hCblk_pos, fun δ hδ => ?_⟩
  set C₀ : ℝ := 1 / Real.log (4 / 3 : ℝ) + δ / 2
  set C₁ : ℝ := 3 / Real.log (4 / 3 : ℝ) + δ / 2
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  have hC0_pos : 0 < C₀ := by positivity
  have hC1_pos : 0 < C₁ := by positivity
  -- Explicitly include `Real.exp ((10 : ℝ) ^ 20)` in `X₁(δ)` alongside `X_110`, `X_gt`, `2^1001`, and the `δ` threshold.
  set X₁ : ℝ := max (max (max X_110 X_gt) (max ((2 : ℝ) ^ 1001) (Real.exp ((10 : ℝ) ^ 20))))
    (Real.exp (((152000 : ℝ) / δ) ^ ((5 : ℝ) / 2)))
  have hX₁_ge2 : (2 : ℝ) ^ 1001 ≤ X₁ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX₁_ge110 : X_110 ≤ X₁ :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hX₁_gegt : X_gt ≤ X₁ :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hX₁_ge1e20 : Real.exp ((10 : ℝ) ^ 20) ≤ X₁ :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hX₁_geδ : Real.exp (((152000 : ℝ) / δ) ^ ((5 : ℝ) / 2)) ≤ X₁ := le_max_right _ _
  have hX₁_gt1 : 1 < X₁ := lt_of_lt_of_le one_lt_two_pow_1001_lw hX₁_ge2
  have hX₁_pos : 0 < X₁ := lt_trans zero_lt_one hX₁_gt1
  refine ⟨X₁, hX₁_ge2, fun N₀ hN₀ x hx => ?_⟩
  have hN₀_ge_X₁ : X₁ ≤ (N₀ : ℝ) :=
    le_trans (rpow_ge_base_lw (le_of_lt hX₁_gt1) (le_of_lt taoAlpha_gt_one)) hN₀
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le hX₁_gt1 hN₀_ge_X₁
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_trans zero_lt_one hN₀_gt1
  have hx_gt1 : 1 < x := lt_of_lt_of_le hN₀_gt1 hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
  -- Find minimal `J : ℕ` with `x ^ ((taoAlpha ^ (J + 1))⁻¹) ≤ N₀`.
  have hexJ : ∃ m : ℕ, x ^ ((taoAlpha ^ (m + 1))⁻¹) ≤ (N₀ : ℝ) := by
    have htend : Filter.Tendsto (fun m : ℕ => taoAlpha ^ m) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt taoAlpha_gt_one
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp htend) (Real.log x / Real.log (N₀ : ℝ))
    refine ⟨m, ?_⟩
    have hm1 : Real.log x / Real.log (N₀ : ℝ) ≤ taoAlpha ^ (m + 1) := by
      have hmono : taoAlpha ^ m ≤ taoAlpha ^ (m + 1) := by
        rw [pow_succ]; nlinarith only [taoAlpha_gt_one, pow_pos taoAlpha_pos m]
      exact le_trans (hm m le_rfl) hmono
    have hlog_le : Real.log (x ^ ((taoAlpha ^ (m + 1))⁻¹)) ≤ Real.log (N₀ : ℝ) := by
      rw [Real.log_rpow hx_pos, inv_mul_eq_div, div_le_iff₀ (pow_pos taoAlpha_pos (m + 1))]
      have h1 := (div_le_iff₀ hlogN₀_pos).mp hm1
      linarith only [h1]
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx_pos _) hN₀_pos).mp hlog_le
  set J : ℕ := Nat.find hexJ
  set x₀ : ℝ := x ^ ((taoAlpha ^ (J + 1))⁻¹)
  have hx₀_le_N₀ : x₀ ≤ (N₀ : ℝ) := Nat.find_spec hexJ
  have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hx_pos _
  have hN₀_le_x₀a : (N₀ : ℝ) ≤ x₀ ^ taoAlpha := by
    have hpow_eq : x₀ ^ taoAlpha = x ^ ((taoAlpha ^ J)⁻¹) := by
      dsimp only [x₀]
      rw [← Real.rpow_mul (le_of_lt hx_pos)]
      congr 1
      rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt taoAlpha_pos), mul_one]
    rw [hpow_eq]
    cases hJ : J with
    | zero => simp only [pow_zero, inv_one, Real.rpow_one]; exact hx
    | succ j => exact le_of_lt (not_le.mp (Nat.find_min hexJ (by omega : j < J)))
  have hX₁_le_x₀ : X₁ ≤ x₀ := by
    have hpow := Real.rpow_le_rpow (by positivity) (le_trans hN₀ hN₀_le_x₀a)
      (le_of_lt (inv_pos.mpr taoAlpha_pos))
    rwa [← Real.rpow_mul (le_of_lt hX₁_pos), ← Real.rpow_mul (le_of_lt hx₀_pos),
      mul_inv_cancel₀ (ne_of_gt taoAlpha_pos), Real.rpow_one, Real.rpow_one] at hpow
  have hN₀inv_le_x₀ : (N₀ : ℝ) ^ (taoAlpha⁻¹) ≤ x₀ := by
    have hpow := Real.rpow_le_rpow (by positivity) hN₀_le_x₀a (le_of_lt (inv_pos.mpr taoAlpha_pos))
    rwa [← Real.rpow_mul (le_of_lt hx₀_pos),
      mul_inv_cancel₀ (ne_of_gt taoAlpha_pos), Real.rpow_one] at hpow
  have hx₀_gt1 : 1 < x₀ := lt_of_lt_of_le hX₁_gt1 hX₁_le_x₀
  have hlogx₀_pos : 0 < Real.log x₀ := Real.log_pos hx₀_gt1
  -- Geometric ladder `u k = x₀ ^ (taoAlpha ^ k)` for `0 ≤ k ≤ J`.
  let u : ℕ → ℝ := fun k => x₀ ^ (taoAlpha ^ k)
  have hu_ge_X₁ : ∀ k, X₁ ≤ u k := fun k =>
    le_trans hX₁_le_x₀ (rpow_ge_base_lw (le_of_lt hx₀_gt1) (one_le_pow₀ (le_of_lt taoAlpha_gt_one)))
  have hu_step : ∀ k, u (k + 1) = (u k) ^ taoAlpha := fun k => by
    dsimp only [u]; rw [← Real.rpow_mul (le_of_lt hx₀_pos), pow_succ]
  have hu_log_rpow : ∀ k, (Real.log (u k)) ^ (-(1 / 5 : ℝ)) =
      q ^ k * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := fun k => by
    dsimp only [u, q]
    rw [Real.log_rpow hx₀_pos, Real.mul_rpow (le_of_lt (pow_pos taoAlpha_pos k)) (le_of_lt hlogx₀_pos)]
    congr 1
    rw [← Real.rpow_natCast taoAlpha k, ← Real.rpow_mul (le_of_lt taoAlpha_pos),
      mul_comm (k : ℝ), Real.rpow_mul (le_of_lt taoAlpha_pos), Real.rpow_natCast]
  have hu_log_δ : ∀ k, ((152000 : ℝ) / δ) ^ ((5 : ℝ) / 2) ≤ Real.log (u k) := fun k => by
    have h := Real.log_le_log (Real.exp_pos _) (le_trans hX₁_geδ (hu_ge_X₁ k))
    rwa [Real.log_exp] at h
  -- Telescope `tao_timed_block_step_of_goodTube` from `k = 0` to `k = J`.
  have htele : ∀ k : ℕ,
      taoTimedBlockProb N₀ C₀ C₁ x₀ -
        (C_110 + C_gt) * (∑ j ∈ Finset.range k, q ^ j) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
        taoTimedBlockProb N₀ C₀ C₁ (u k) := by
    intro k
    induction k with
    | zero => simp [u]
    | succ k ih =>
      have huk_X1 : X₁ ≤ u k := hu_ge_X₁ k
      have huk_gt1 : 1 < u k := lt_of_lt_of_le hX₁_gt1 huk_X1
      have ⟨_, _, hstab_all⟩ := h110 (u k) (le_trans hX₁_ge110 huk_X1)
      have hxa_le_xa2 : (u k) ^ taoAlpha ≤ (u k) ^ (taoAlpha ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_lt huk_gt1) (by unfold taoAlpha; norm_num)
      have hgt_k := hgt_prob (u k) (le_trans hX₁_gegt huk_X1) ((u k) ^ (taoAlpha ^ 2))
        hxa_le_xa2 le_rfl ⌊Real.log (u k) / (10 * Real.log 2)⌋₊ le_rfl
      have hstep := tao_timed_block_step_of_goodTube (N₀ := N₀) hδ
        (le_trans hX₁_ge1e20 huk_X1) (hu_log_δ k) hgt_k (hstab_all (JointTimedDescent N₀ C₀ C₁))
      rw [← hu_step k, hu_log_rpow k] at hstep
      rw [Finset.sum_range_succ]
      linarith only [ih, hstep]
  have hJ_bound := htele J
  -- Base case at `x₀`: since `x₀ ≤ N₀`, `reachesLe x₀ N` implies `k = 0` witnesses `JointTimedDescent N₀ C₀ C₁ (Pass_{x₀} N)`.
  have hbase : 1 - C_110 * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤ taoTimedBlockProb N₀ C₀ C₁ x₀ := by
    have ⟨hfail1, _, _⟩ := h110 x₀ (le_trans hX₁_ge110 hX₁_le_x₀)
    have hsum_pos : 0 < logOddSum (x₀ ^ taoAlpha) ((x₀ ^ taoAlpha) ^ taoAlpha) :=
      logOddSum_block_pos_lw (le_trans hX₁_ge2
        (le_trans hX₁_le_x₀ (rpow_ge_base_lw (le_of_lt hx₀_gt1) (le_of_lt taoAlpha_gt_one))))
    have hcompl := logOddProb_add_compl hsum_pos (fun N => reachesLe x₀ N)
    have hmono : logOddProb (x₀ ^ taoAlpha) ((x₀ ^ taoAlpha) ^ taoAlpha) (fun N => reachesLe x₀ N) ≤
        taoTimedBlockProb N₀ C₀ C₁ x₀ := by
      unfold taoTimedBlockProb
      apply logOddProb_mono
      intro N hr
      refine ⟨hr, 0, ?_, ?_, ?_⟩
      · rw [syracuseIter_zero]
        exact Nat.cast_le.mp (le_trans (firstPassageLoc_le hr) hx₀_le_N₀)
      · simp only [Nat.cast_zero]
        exact mul_nonneg (le_of_lt hC0_pos) (Real.log_nonneg (le_max_left 1 _))
      · simp only [syracuseCollatzSteps, Nat.cast_zero]
        exact mul_nonneg (le_of_lt hC1_pos) (Real.log_nonneg (le_max_left 1 _))
    linarith only [hfail1, hcompl, hmono]
  -- Identify `(u J) ^ taoAlpha = x` and extract `JointTimedDescent N₀ C₀ C₁ N` on `[x, x^α]` via Lemma 2.1(2).
  have huJ_a : (u J) ^ taoAlpha = x := by
    dsimp only [u, x₀]
    rw [← Real.rpow_mul (le_of_lt hx_pos), ← Real.rpow_mul (le_of_lt hx_pos)]
    have hexp : (taoAlpha ^ (J + 1))⁻¹ * taoAlpha ^ J * taoAlpha = 1 := by
      rw [mul_assoc, ← pow_succ, inv_mul_cancel₀ (ne_of_gt (pow_pos taoAlpha_pos (J + 1)))]
    rw [hexp, Real.rpow_one]
  have htail_le :
      logOddProb x (x ^ taoAlpha) (fun N => ¬ JointTimedDescent N₀ C₀ C₁ N) ≤
        (1 - taoTimedBlockProb N₀ C₀ C₁ (u J)) + C_gt * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := by
    have hsum_pos : 0 < logOddSum x (x ^ taoAlpha) :=
      logOddSum_block_pos_lw (le_trans hX₁_ge2 (le_trans hN₀_ge_X₁ hx))
    have hcompl := logOddProb_add_compl hsum_pos (fun N => JointTimedDescent N₀ C₀ C₁ N)
    set nJ : ℕ := ⌊Real.log (u J) / (10 * Real.log 2)⌋₊
    have hgood_split : taoTimedBlockProb N₀ C₀ C₁ (u J) ≤
        logOddProb x (x ^ taoAlpha) (fun N => JointTimedDescent N₀ C₀ C₁ N) +
        logOddProb x (x ^ taoAlpha) (fun N => ¬ goodTube (u J) nJ (syracuseVals nJ N)) := by
      unfold taoTimedBlockProb
      rw [huJ_a]
      refine le_trans (logOddProb_mono_on_lw (fun N hN ⟨_, hE⟩ => ?_)) (logOddProb_or_le _ _ _ _)
      by_cases hg : goodTube (u J) nJ (syracuseVals nJ N)
      · exact Or.inl (tao_timed_goodTube_transfer_final hδ (le_trans hX₁_ge1e20 (hu_ge_X₁ J))
          (hu_log_δ J) (by rwa [huJ_a]) hg hE)
      · exact Or.inr hg
    have huJ_gt1 : 1 < u J := lt_of_lt_of_le hX₁_gt1 (hu_ge_X₁ J)
    have hxa_le_xa2 : (u J) ^ taoAlpha ≤ (u J) ^ (taoAlpha ^ 2) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_lt huJ_gt1) (by unfold taoAlpha; norm_num)
    have hgt_J : logOddProb x (x ^ taoAlpha) (fun N => ¬ goodTube (u J) nJ (syracuseVals nJ N)) ≤
        C_gt * (Real.log (u J)) ^ (-(1 / 5 : ℝ)) := by
      have h := hgt_prob (u J) (le_trans hX₁_gegt (hu_ge_X₁ J)) ((u J) ^ taoAlpha)
        le_rfl hxa_le_xa2 nJ le_rfl
      rwa [huJ_a] at h
    have huJ_log_le : (Real.log (u J)) ^ (-(1 / 5 : ℝ)) ≤ (Real.log x₀) ^ (-(1 / 5 : ℝ)) := by
      rw [hu_log_rpow J]
      have hqJ : q ^ J ≤ 1 := pow_le_one₀ (le_of_lt hq_pos) (le_of_lt hq_lt1)
      have h1 := mul_le_mul_of_nonneg_right hqJ (by positivity : 0 ≤ (Real.log x₀) ^ (-(1 / 5 : ℝ)))
      linarith only [h1]
    have hgt_x0 : C_gt * (Real.log (u J)) ^ (-(1 / 5 : ℝ)) ≤ C_gt * (Real.log x₀) ^ (-(1 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_left huJ_log_le (le_of_lt hCgt_pos)
    linarith only [hcompl, hgood_split, hgt_J, hgt_x0]
  -- Compare `(Real.log x₀)^(-1/5)` with `(Real.log N₀)^(-1/5)`.
  have hlog_comp : (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
      taoAlpha ^ ((1 : ℝ) / 5) * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    have hlog_ge : taoAlpha⁻¹ * Real.log (N₀ : ℝ) ≤ Real.log x₀ := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hN₀_pos _) hN₀inv_le_x₀
      rwa [Real.log_rpow hN₀_pos] at h
    have hrpow := Real.rpow_le_rpow_of_nonpos
      (mul_pos (inv_pos.mpr taoAlpha_pos) hlogN₀_pos) hlog_ge (by norm_num : -(1 / 5 : ℝ) ≤ 0)
    rw [Real.mul_rpow (le_of_lt (inv_pos.mpr taoAlpha_pos)) (le_of_lt hlogN₀_pos),
      Real.inv_rpow (le_of_lt taoAlpha_pos), ← Real.rpow_neg (le_of_lt taoAlpha_pos), neg_neg] at hrpow
    exact hrpow
  have hgeom := geom_sum_le_inv_one_sub_lw (le_of_lt hq_pos) hq_lt1 J
  have hlogx₀_rpow_pos : 0 < (Real.log x₀) ^ (-(1 / 5 : ℝ)) := Real.rpow_pos_of_pos hlogx₀_pos _
  have hcomb1 : (1 - taoTimedBlockProb N₀ C₀ C₁ (u J)) + C_gt * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
      (C_110 + C_gt + (C_110 + C_gt) / (1 - q)) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := by
    have hmul : (C_110 + C_gt) * (∑ j ∈ Finset.range J, q ^ j) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
        ((C_110 + C_gt) / (1 - q)) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hgeom (by positivity : 0 ≤ C_110 + C_gt)
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogx₀_rpow_pos)
      have hrew : (C_110 + C_gt) * (1 / (1 - q)) = (C_110 + C_gt) / (1 - q) := by ring
      rwa [hrew] at h2
    linarith only [hbase, hJ_bound, hmul]
  have hcomb2 : (C_110 + C_gt + (C_110 + C_gt) / (1 - q)) * (Real.log x₀) ^ (-(1 / 5 : ℝ)) ≤
      C_blk * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hlog_comp
      (by positivity : 0 ≤ C_110 + C_gt + (C_110 + C_gt) / (1 - q))
    have hrew : (C_110 + C_gt + (C_110 + C_gt) / (1 - q)) *
        (taoAlpha ^ ((1 : ℝ) / 5) * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) =
        C_blk * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by dsimp only [C_blk]; ring
    linarith only [h, hrew]
  exact le_trans htail_le (le_trans hcomb1 hcomb2)

/-- **Theorem 2.2 (Sharp-Constant Timed Tao Theorem 1.7 in Logarithmic Density)**:
there exists an absolute constant `C_log > 0` (independent of `δ` and `N₀`) such that for every
`δ > 0`, there exists `X₁(δ) ≥ 2^1001` such that for ALL `N₀ : ℕ` with `X₁(δ) ^ taoAlpha ≤ N₀`:
`upperLogDensity {N | Odd N ∧ ¬ JointTimedDescent N₀ (1/log(4/3) + δ/2) (3/log(4/3) + δ/2) N} ≤ C_log * (Real.log N₀)^(-1/5)`. -/
theorem tao_timed_theorem_1_7_logDensity :
    ∃ C_log : ℝ, 0 < C_log ∧ ∀ δ : ℝ, 0 < δ →
      ∃ X₁ : ℝ, (2 : ℝ) ^ 1001 ≤ X₁ ∧
        ∀ N₀ : ℕ, X₁ ^ taoAlpha ≤ (N₀ : ℝ) →
          upperLogDensity (fun N => Odd N ∧
            ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
              (3 / Real.log (4 / 3 : ℝ) + δ / 2) N) ≤
            C_log * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
  rcases tao_timed_block_tail with ⟨C_blk, hCblk_pos, htail⟩
  set C_log : ℝ := taoAlpha * C_blk
  refine ⟨C_log, mul_pos taoAlpha_pos hCblk_pos, fun δ hδ => ?_⟩
  rcases htail δ hδ with ⟨X₁, hX₁_ge2, hblock⟩
  refine ⟨X₁, hX₁_ge2, fun N₀ hN₀ => ?_⟩
  have hX₁_gt1 : 1 < X₁ := lt_of_lt_of_le one_lt_two_pow_1001_lw hX₁_ge2
  have hN₀_ge_X₁ : X₁ ≤ (N₀ : ℝ) :=
    le_trans (rpow_ge_base_lw (le_of_lt hX₁_gt1) (le_of_lt taoAlpha_gt_one)) hN₀
  have hN₀_ge2 : (2 : ℝ) ^ 1001 ≤ (N₀ : ℝ) := le_trans hX₁_ge2 hN₀_ge_X₁
  have hN₀_gt1 : (1 : ℝ) < (N₀ : ℝ) := lt_of_lt_of_le hX₁_gt1 hN₀_ge_X₁
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := lt_trans zero_lt_one hN₀_gt1
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos hN₀_gt1
  set C₀ : ℝ := 1 / Real.log (4 / 3 : ℝ) + δ / 2
  set C₁ : ℝ := 3 / Real.log (4 / 3 : ℝ) + δ / 2
  set A_bad : ℕ → Prop := fun N => Odd N ∧ ¬ JointTimedDescent N₀ C₀ C₁ N
  have hweight : ∀ X : ℕ, N₀ < X →
      logWeight A_bad X ≤
        harmonicSum N₀ + C_log * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * harmonicSum X := by
    intro X hX_gt
    have hX1 : 1 ≤ X := by
      have : 1 ≤ N₀ := by exact_mod_cast le_of_lt hN₀_gt1
      omega
    have hsplit : logWeight A_bad X ≤
        harmonicSum N₀ + ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ) := by
      unfold logWeight harmonicSum
      let S1 := (Finset.Icc 1 X).filter A_bad
      let S2 := (Finset.Icc (N₀ + 1) X).filter A_bad
      have hEq1 : ∑ n ∈ @Finset.filter ℕ A_bad (fun a => Classical.propDecidable (A_bad a)) (Finset.Icc 1 X),
          (1 : ℝ) / (n : ℝ) = ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) :=
        Finset.sum_congr (by ext x; simp [S1]) (fun _ _ => rfl)
      have hsub : S1 ⊆ Finset.Icc 1 N₀ ∪ S2 := by
        intro n hn
        simp only [S1, S2, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
        by_cases hle : n ≤ N₀
        · exact Or.inl ⟨hn.1.1, hle⟩
        · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
      have hdisj : Disjoint (Finset.Icc 1 N₀) S2 := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        simp only [S2, Finset.mem_Icc, Finset.mem_filter] at h1 h2
        omega
      calc
        ∑ n ∈ @Finset.filter ℕ A_bad (fun a => Classical.propDecidable (A_bad a)) (Finset.Icc 1 X),
            (1 : ℝ) / (n : ℝ)
            = ∑ n ∈ S1, (1 : ℝ) / (n : ℝ) := hEq1
        _ ≤ ∑ n ∈ Finset.Icc 1 N₀ ∪ S2, (1 : ℝ) / (n : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = (∑ n ∈ Finset.Icc 1 N₀, (1 : ℝ) / (n : ℝ)) + (∑ n ∈ S2, (1 : ℝ) / (n : ℝ)) :=
              Finset.sum_union hdisj
    -- Geometric cover `a j = N₀ ^ (taoAlpha ^ j)`.
    let a : ℕ → ℝ := fun j => (N₀ : ℝ) ^ (taoAlpha ^ j)
    have ha_step : ∀ j, a j ^ taoAlpha = a (j + 1) := fun j => by
      dsimp only [a]; rw [← Real.rpow_mul (le_of_lt hN₀_pos), pow_succ]
    have ha_ge_N₀ : ∀ j, (N₀ : ℝ) ≤ a j := fun j =>
      rpow_ge_base_lw (le_of_lt hN₀_gt1) (one_le_pow₀ (le_of_lt taoAlpha_gt_one))
    have ha_ge2 : ∀ j, (2 : ℝ) ^ 1001 ≤ a j := fun j => le_trans hN₀_ge2 (ha_ge_N₀ j)
    have ha_pos : ∀ j, 0 < a j := fun j => lt_of_lt_of_le (by positivity) (ha_ge2 j)
    have hexM : ∃ m : ℕ, (X : ℝ) ≤ a (m + 1) := by
      have htend : Filter.Tendsto (fun m : ℕ => taoAlpha ^ m) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt taoAlpha_gt_one
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop_atTop.mp htend) (Real.log (X : ℝ) / Real.log (N₀ : ℝ))
      refine ⟨m, ?_⟩
      have hm1 : Real.log (X : ℝ) / Real.log (N₀ : ℝ) ≤ taoAlpha ^ (m + 1) := by
        have hmono : taoAlpha ^ m ≤ taoAlpha ^ (m + 1) := by
          rw [pow_succ]; nlinarith only [taoAlpha_gt_one, pow_pos taoAlpha_pos m]
        exact le_trans (hm m le_rfl) hmono
      have hlog_le : Real.log (X : ℝ) ≤ Real.log (a (m + 1)) := by
        dsimp only [a]; rw [Real.log_rpow hN₀_pos]
        exact (div_le_iff₀ hlogN₀_pos).mp hm1
      exact (Real.log_le_log_iff (Nat.cast_pos.mpr hX1) (ha_pos (m + 1))).mp hlog_le
    set M : ℕ := Nat.find hexM
    have hX_le_aM1 : (X : ℝ) ≤ a (M + 1) := Nat.find_spec hexM
    have haM_lt_X : a M < (X : ℝ) := by
      cases hM : M with
      | zero => simp only [a, pow_zero, Real.rpow_one]; exact_mod_cast hX_gt
      | succ m => exact not_le.mp (Nat.find_min hexM (by omega : m < M))
    have haM1_lt_Xa : a (M + 1) < (X : ℝ) ^ taoAlpha := by
      rw [← ha_step M]
      exact Real.rpow_lt_rpow (le_of_lt (ha_pos M)) haM_lt_X taoAlpha_pos
    let blk : ℕ → Finset ℕ := fun j =>
      (logOddSet (a j) (a j ^ taoAlpha)).filter (fun N => ¬ JointTimedDescent N₀ C₀ C₁ N)
    have hcov : (Finset.Icc (N₀ + 1) X).filter A_bad ⊆ (Finset.range (M + 1)).biUnion blk := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, A_bad] at hn
      have hn_gt_N₀ : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : N₀ < n)
      have hn_le_aM1 : (n : ℝ) ≤ a (M + 1) := le_trans (Nat.cast_le.mpr hn.1.2) hX_le_aM1
      have hexj : ∃ j : ℕ, (n : ℝ) ≤ a (j + 1) := ⟨M, hn_le_aM1⟩
      set j := Nat.find hexj
      have hj_le_M : j ≤ M := Nat.find_min' hexj hn_le_aM1
      have hn_le_bj : (n : ℝ) ≤ a j ^ taoAlpha := by rw [ha_step j]; exact Nat.find_spec hexj
      have haj_le_n : a j ≤ (n : ℝ) := by
        cases hj : j with
        | zero => simp only [a, pow_zero, Real.rpow_one]; exact le_of_lt hn_gt_N₀
        | succ j' => exact le_of_lt (not_le.mp (Nat.find_min hexj (by omega : j' < j)))
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le_M), ?_⟩
      simp only [blk, logOddSet, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨⟨Nat.ceil_le.mpr haj_le_n, Nat.le_floor hn_le_bj⟩, hn.2.1⟩, hn.2.2⟩
    have hsum_cov :
        ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ) ≤
          ∑ j ∈ Finset.range (M + 1), ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => by positivity))
        (sum_biUnion_le_of_nonneg_lw (Finset.range (M + 1)) blk (fun n : ℕ => (1 : ℝ) / (n : ℝ))
          (fun _ => by positivity))
    have hper_j : ∀ j ∈ Finset.range (M + 1),
        ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) ≤
          (C_blk * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) *
            (Real.log (a (j + 1)) - Real.log (a j)) := by
      intro j _
      have htail_j := hblock N₀ hN₀ (a j) (ha_ge_N₀ j)
      have hS_pos : 0 < logOddSum (a j) (a j ^ taoAlpha) := logOddSum_block_pos_lw (ha_ge2 j)
      have hblk_eq : ∑ n ∈ blk j, (1 : ℝ) / (n : ℝ) =
          logOddProb (a j) (a j ^ taoAlpha) (fun N => ¬ JointTimedDescent N₀ C₀ C₁ N) *
            logOddSum (a j) (a j ^ taoAlpha) := by
        unfold logOddProb blk
        rw [div_mul_cancel₀ _ (ne_of_gt hS_pos)]
        congr 1; ext N; simp
      rw [hblk_eq]
      have hS_le_log : logOddSum (a j) (a j ^ taoAlpha) ≤
          Real.log (a (j + 1)) - Real.log (a j) := by
        have h4 : 4 ≤ a j := le_trans four_le_two_pow_1001_lw (ha_ge2 j)
        have hup := (abs_le.mp (logOddSum_approx_sharp h4 (two_mul_le_rpow_taoAlpha_lw (ha_ge2 j)))).2
        rw [ha_step j] at hup ⊢
        rw [Real.log_div (ne_of_gt (ha_pos (j + 1))) (ne_of_gt (ha_pos j))] at hup
        have hlog_diff : Real.log (a (j + 1)) - Real.log (a j) ≥ 1 / 2 := by
          rw [← Real.log_div (ne_of_gt (ha_pos (j + 1))) (ne_of_gt (ha_pos j)), ← ha_step j]
          have h2le : (2 : ℝ) ≤ a j ^ taoAlpha / a j :=
            (le_div_iff₀ (ha_pos j)).mpr (by linarith only [two_mul_le_rpow_taoAlpha_lw (ha_ge2 j)])
          exact le_of_lt (lt_of_lt_of_le (by linarith only [log_two_gt_069])
            (Real.log_le_log (by norm_num) h2le))
        have h1a : 1 / a j ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
        linarith only [hup, hlog_diff, h1a]
      calc
        logOddProb (a j) (a j ^ taoAlpha) (fun N => ¬ JointTimedDescent N₀ C₀ C₁ N) *
            logOddSum (a j) (a j ^ taoAlpha)
            ≤ (C_blk * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) * logOddSum (a j) (a j ^ taoAlpha) :=
              mul_le_mul_of_nonneg_right htail_j (le_of_lt hS_pos)
        _ ≤ (C_blk * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) *
              (Real.log (a (j + 1)) - Real.log (a j)) :=
              mul_le_mul_of_nonneg_left hS_le_log (by positivity)
    have hsum_blk := Finset.sum_le_sum hper_j
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => Real.log (a j)) (M + 1)] at hsum_blk
    have htele_log : Real.log (a (M + 1)) - Real.log (a 0) ≤ taoAlpha * harmonicSum X := by
      have ha0_nn : 0 ≤ Real.log (a 0) := by
        simp only [a, pow_zero, Real.rpow_one]; exact le_of_lt hlogN₀_pos
      have htop : Real.log (a (M + 1)) ≤ taoAlpha * Real.log (X : ℝ) := by
        have h := Real.log_le_log (ha_pos (M + 1)) (le_of_lt haM1_lt_Xa)
        rwa [Real.log_rpow (Nat.cast_pos.mpr hX1)] at h
      have hmul := mul_le_mul_of_nonneg_left (log_le_harmonicSum_lw hX1) (le_of_lt taoAlpha_pos)
      linarith only [ha0_nn, htop, hmul]
    have hfinal_tail :
        ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ) ≤
          C_log * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * harmonicSum X := by
      calc
        ∑ n ∈ (Finset.Icc (N₀ + 1) X).filter A_bad, (1 : ℝ) / (n : ℝ)
            ≤ (C_blk * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) *
                (Real.log (a (M + 1)) - Real.log (a 0)) := le_trans hsum_cov hsum_blk
        _ ≤ (C_blk * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ))) * (taoAlpha * harmonicSum X) :=
              mul_le_mul_of_nonneg_left htele_log (by positivity)
        _ = C_log * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) * harmonicSum X := by
              dsimp only [C_log]; ring
    linarith only [hsplit, hfinal_tail]
  -- Take `limsup` as `X → ∞` using `harmonicSum_tendsto_atTop`.
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨X₂, hX₂⟩ :=
    (Filter.tendsto_atTop_atTop.mp harmonicSum_tendsto_atTop) (harmonicSum N₀ / ε + 1)
  apply upperLogDensity_le_of_eventually
  refine ⟨max X₂ (N₀ + 1), fun X hX => ?_⟩
  have hX_gt : N₀ < X := by have := le_trans (le_max_right _ _) hX; omega
  have hX1 : 1 ≤ X := by omega
  have hHX_pos : 0 < harmonicSum X := harmonicSum_pos hX1
  have hw := hweight X hX_gt
  have hdiv : logRatio A_bad X ≤
      harmonicSum N₀ / harmonicSum X + C_log * (Real.log (N₀ : ℝ)) ^ (-(1 / 5 : ℝ)) := by
    unfold logRatio
    have h1 := div_le_div_of_nonneg_right hw (le_of_lt hHX_pos)
    rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hHX_pos)] at h1
    exact h1
  have hsmall : harmonicSum N₀ / harmonicSum X ≤ ε := by
    rw [div_le_iff₀ hHX_pos]
    have hbig : harmonicSum N₀ / ε < harmonicSum X := by
      have := hX₂ X (le_trans (le_max_left _ _) hX); linarith
    have := (div_lt_iff₀ hε).mp hbig; linarith
  linarith only [hdiv, hsmall]

end TimedTaoSection2

/-!
## 2. Typical-Step Forward Invariance & Upgrade B to Natural Density
-/

section TypicalUpgradeB

open scoped Classical

private theorem log_le_rpow_div_lw {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ x ^ δ / δ := by
  have hx_pos : 0 < x := by linarith
  have h1 : δ * Real.log x ≤ Real.exp (δ * Real.log x) := by
    have := Real.add_one_le_exp (δ * Real.log x); linarith
  have h2 : Real.exp (δ * Real.log x) = x ^ δ := by
    rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  rw [h2] at h1
  exact (le_div_iff₀ hδ).mpr (by linarith)

/-- **Definition 2.3 (Typical-Step Syracuse Forward Invariance)**:
an odd predicate `E : ℕ → Prop` is typical-step Syracuse forward-invariant if for every `C ≥ 0`,
there exists `n₀ : ℕ` such that for all `n ≥ n₀`, all `X ≥ 16` with `8 * 2^⌊2n + C √n⌋₊ ≤ X`,
and all `N ∈ dyadicOdd X`, `E N ∧ |(syracuseVals n N).sum - 2 n| ≤ C √n → E (syracuseIter n N)`. -/
def TypicalSyrForwardInv (E : ℕ → Prop) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ X : ℕ, 16 ≤ X →
    8 * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X →
    ∀ N ∈ dyadicOdd X, E N →
      |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ) →
      E (syracuseIter n N)

/-- Core Upgrade B bound for typical-step invariant odd sets in the regime `0 < η < 1/2`
and `0 < δ' < exp(-16)` with `upperLogDensity E ≤ δ'`. -/
private theorem upperNatDensity_le_rpow_of_typical_syr_inv_core {η : ℝ}
    (hη0 : 0 < η) (hη_half : η < 1 / 2) :
    ∃ Cfin : ℝ, Real.exp 8 ≤ Cfin ∧
      ∀ δ' : ℝ, 0 < δ' → δ' < Real.exp (-16) →
        ∀ E : ℕ → Prop, (∀ N : ℕ, E N → Odd N) → TypicalSyrForwardInv E →
          upperLogDensity E ≤ δ' →
          upperNatDensity E ≤ Cfin * δ' ^ ((1 / 2 : ℝ) - η) := by
  set A : ℕ := ⌈1 / η⌉₊ + 1
  have hA_ge : 1 / η ≤ (A : ℝ) := by
    have h1 : 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    dsimp only [A]; push_cast; linarith
  obtain ⟨Ctot, hCtot_pos, hosc_tot⟩ := sum_osc3_syrSumWeight_superpoly A
  set Klog : ℝ := 4 / η
  have hKlog_pos : 0 < Klog := by positivity
  have hlog_rpow : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ Klog * x ^ (η / 4) := fun x hx => by
    have h := log_le_rpow_div_lw (δ := η / 4) (by positivity) hx
    have hrew : x ^ (η / 4) / (η / 4) = Klog * x ^ (η / 4) := by
      dsimp only [Klog]; field_simp [ne_of_gt hη0]
    rwa [hrew] at h
  set C0 : ℝ := 4 + 2 * Ctot + (4 + 32640 * Real.sqrt 2) * (2 * Real.sqrt 2) * (12 * Klog)
  set Cfin : ℝ := max (Real.exp 8) (C0 + 1)
  refine ⟨Cfin, le_max_left _ _, fun δ' hδ'_pos hδ'_big E hE_odd hE_typ hlog_le => ?_⟩
  have hδ'_le1 : δ' ≤ 1 := by
    have h1 : Real.exp (-16 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith only [hδ'_big, h1]
  have hinv_gt : Real.exp 16 < 1 / δ' := by
    rw [lt_div_iff₀ hδ'_pos]
    have h := mul_lt_mul_of_pos_left hδ'_big (Real.exp_pos 16)
    rwa [← Real.exp_add, show (16 : ℝ) + -16 = 0 by norm_num, Real.exp_zero] at h
  have hlog_gt16 : (16 : ℝ) < Real.log (1 / δ') := by
    have h := Real.log_lt_log (Real.exp_pos 16) hinv_gt
    rwa [Real.log_exp] at h
  have hinv_ge1 : (1 : ℝ) ≤ 1 / δ' := (one_le_div hδ'_pos).mpr hδ'_le1
  -- Parameters `C`, `m`, `Λ` depending ONLY on `η` and `δ'`.
  set C : ℝ := Real.sqrt (12 * Real.log (1 / δ'))
  have hC_sq : C ^ 2 = 12 * Real.log (1 / δ') := Real.sq_sqrt (by positivity)
  have hC_ge3 : 3 ≤ C := by
    have h9 : (9 : ℝ) ≤ 12 * Real.log (1 / δ') := by linarith only [hlog_gt16]
    have h := Real.sqrt_le_sqrt h9
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hC_nn : 0 ≤ C := by linarith only [hC_ge3]
  have hterm1 : 2 * Real.exp (-(C ^ 2 / 12)) = 2 * δ' := by
    rw [hC_sq, show 12 * Real.log (1 / δ') / 12 = Real.log (1 / δ') by ring,
      Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  set m : ℕ := ⌈δ' ^ (-(η / 2))⌉₊
  have hm_ge_rpow : δ' ^ (-(η / 2)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_ge1_rpow : (1 : ℝ) ≤ δ' ^ (-(η / 2)) := by
    have := Real.rpow_le_rpow_of_nonpos hδ'_pos hδ'_le1 (by linarith only [hη0] : -(η / 2) ≤ 0)
    rwa [Real.one_rpow] at this
  have hm1 : 1 ≤ m := by exact_mod_cast (le_trans hm_ge1_rpow hm_ge_rpow)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_le_2rpow : (m : ℝ) ≤ 2 * δ' ^ (-(η / 2)) := by
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ δ' ^ (-(η / 2)))
    linarith only [hlt, hm_ge1_rpow]
  have hm_negA : (m : ℝ) ^ (-(A : ℝ)) ≤ δ' ^ ((1 / 2 : ℝ)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hm_ge_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) A] : -(A : ℝ) ≤ 0)
    rw [← Real.rpow_mul (le_of_lt hδ'_pos)] at h1
    have hexp : (1 / 2 : ℝ) ≤ -(η / 2) * -(A : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hA_ge (le_of_lt hη0)
      rw [mul_one_div_cancel (ne_of_gt hη0)] at hmul
      linarith only [hmul]
    have h2 : δ' ^ (-(η / 2) * -(A : ℝ)) ≤ δ' ^ ((1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ'_pos hδ'_le1 hexp
    linarith only [h1, h2]
  have hmCδ_lt1 : (m : ℝ) * C * δ' < 1 := by
    have hC_le2 : C ≤ 10 * δ' ^ (-(1 / 8 : ℝ)) := by
      have hlog := log_le_rpow_div_lw (δ := 1 / 4) (by norm_num) hinv_ge1
      have h1 : 12 * Real.log (1 / δ') ≤ 100 * (δ' ^ (-(1 / 8 : ℝ))) ^ 2 := by
        have hpow2 : (δ' ^ (-(1 / 8 : ℝ))) ^ 2 = (1 / δ') ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (δ' ^ (-(1 / 8 : ℝ))) 2, ← Real.rpow_mul (le_of_lt hδ'_pos),
            one_div δ', Real.inv_rpow (le_of_lt hδ'_pos), ← Real.rpow_neg (le_of_lt hδ'_pos)]
          congr 1; norm_num
        rw [hpow2]
        have h4 : (1 / δ') ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * (1 / δ') ^ (1 / 4 : ℝ) := by ring
        have hnn : (0 : ℝ) ≤ (1 / δ') ^ (1 / 4 : ℝ) := by positivity
        linarith only [hlog, h4, hnn]
      have hsq := Real.sqrt_le_sqrt h1
      dsimp only [C]
      calc
        Real.sqrt (12 * Real.log (1 / δ'))
            ≤ Real.sqrt (100 * (δ' ^ (-(1 / 8 : ℝ))) ^ 2) := hsq
        _ = Real.sqrt (10 ^ 2) * Real.sqrt ((δ' ^ (-(1 / 8 : ℝ))) ^ 2) := by
              rw [Real.sqrt_mul (by norm_num)]; norm_num
        _ = 10 * δ' ^ (-(1 / 8 : ℝ)) := by
              rw [Real.sqrt_sq (by norm_num), Real.sqrt_sq (by positivity)]
    have hprod_le : (m : ℝ) * C * δ' ≤ 20 * δ' ^ ((5 / 8 : ℝ)) := by
      have h1 : (m : ℝ) * C * δ' ≤ (2 * δ' ^ (-(η / 2))) * (10 * δ' ^ (-(1 / 8 : ℝ))) * δ' :=
        mul_le_mul_of_nonneg_right (mul_le_mul hm_le_2rpow hC_le2 hC_nn (by positivity))
          (le_of_lt hδ'_pos)
      have h2 : (2 * δ' ^ (-(η / 2))) * (10 * δ' ^ (-(1 / 8 : ℝ))) * δ' =
          20 * δ' ^ (1 - η / 2 - 1 / 8) := by
        have hδ1 : δ' = δ' ^ (1 : ℝ) := (Real.rpow_one δ').symm
        calc
          (2 * δ' ^ (-(η / 2))) * (10 * δ' ^ (-(1 / 8 : ℝ))) * δ'
              = 20 * (δ' ^ (-(η / 2)) * δ' ^ (-(1 / 8 : ℝ)) * δ' ^ (1 : ℝ)) := by rw [← hδ1]; ring
          _ = 20 * δ' ^ (-(η / 2) + -(1 / 8 : ℝ) + 1) := by
                rw [← Real.rpow_add hδ'_pos, ← Real.rpow_add hδ'_pos]
          _ = 20 * δ' ^ (1 - η / 2 - 1 / 8) := by congr 2; ring
      have h3 : δ' ^ (1 - η / 2 - 1 / 8) ≤ δ' ^ ((5 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ'_pos hδ'_le1 (by linarith only [hη_half])
      linarith only [h1, h2, h3]
    have h20_lt : 20 * δ' ^ ((5 / 8 : ℝ)) < 1 := by
      have h1 : δ' ^ ((5 / 8 : ℝ)) < (Real.exp (-16)) ^ ((5 / 8 : ℝ)) :=
        Real.rpow_lt_rpow (le_of_lt hδ'_pos) hδ'_big (by norm_num)
      rw [← Real.exp_mul, show (-16 : ℝ) * (5 / 8 : ℝ) = -10 by norm_num] at h1
      have hexp10 : Real.exp (-10 : ℝ) < 1 / 20 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 10) (by norm_num), one_div, inv_inv]
        have h2 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
        have h2p : (2 : ℝ) ^ (10 : ℕ) < (Real.exp 1) ^ (10 : ℕ) :=
          pow_lt_pow_left₀ h2 (by norm_num) (by decide)
        rw [← Real.exp_nat_mul] at h2p
        norm_num at h2p; linarith
      linarith only [h1, hexp10]
    linarith only [hprod_le, h20_lt]
  set Λ : ℝ := (Real.sqrt ((m : ℝ) * C * δ'))⁻¹
  have hΛ_ge1 : 1 ≤ Λ := by
    dsimp only [Λ]
    rw [one_le_inv₀ (Real.sqrt_pos.mpr (by positivity))]
    have h := Real.sqrt_le_sqrt (le_of_lt hmCδ_lt1)
    rwa [Real.sqrt_one] at h
  -- Eventually `logRatio E X < 2 * δ'`.
  obtain ⟨X₂, hX₂⟩ :=
    eventually_logRatio_lt_of_upperLogDensity_lt (A := E) (c := 2 * δ') (by linarith only [hlog_le, hδ'_pos])
  -- Obtain threshold `n₀(C)` from `TypicalSyrForwardInv E`, and apply `syr_scale_average_inv_sqrt_le_logRatio`
  -- with `N₀ := max (2 * m) n₀` and `B := 1`!
  obtain ⟨n₀, hn₀_step⟩ := hE_typ C hC_nn
  rcases syr_scale_average_inv_sqrt_le_logRatio hC_nn (max (2 * m) n₀) 1 le_rfl with ⟨X₁, hX₁16, hL31⟩
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  set Ltail : ℝ := 100 * (max 0 (Real.log (2 / δ')) + 1) ^ 2
  set X₃ : ℕ := max (⌈Real.exp (Ltail * Real.log 2)⌉₊ + 1) (⌈(8 / δ') ^ 2⌉₊ + 1)
  set X₀ : ℕ := max (max X₁ X₂) X₃
  -- Balance product bound independent of `X`.
  have hbal_prod : ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ' ≤
      (2 * Real.sqrt 2) * (12 * Klog) * δ' ^ ((1 / 2 : ℝ) - η) := by
    have hm32_le : (m : ℝ) * Real.sqrt (m : ℝ) ≤ (2 * Real.sqrt 2) * δ' ^ (-(3 * η / 4)) := by
      have hrt_m : Real.sqrt (m : ℝ) ≤ Real.sqrt 2 * δ' ^ (-(η / 4)) := by
        have h1 := Real.sqrt_le_sqrt hm_le_2rpow
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (δ' ^ (-(η / 2))),
          ← Real.rpow_mul (le_of_lt hδ'_pos)] at h1
        have harg : -(η / 2) * (1 / 2 : ℝ) = -(η / 4) := by ring
        rwa [harg] at h1
      calc
        (m : ℝ) * Real.sqrt (m : ℝ)
            ≤ (2 * δ' ^ (-(η / 2))) * (Real.sqrt 2 * δ' ^ (-(η / 4))) :=
              mul_le_mul hm_le_2rpow hrt_m (Real.sqrt_nonneg _) (by positivity)
        _ = (2 * Real.sqrt 2) * (δ' ^ (-(η / 2)) * δ' ^ (-(η / 4))) := by ring
        _ = (2 * Real.sqrt 2) * δ' ^ (-(3 * η / 4)) := by
              rw [← Real.rpow_add hδ'_pos]; congr 2; ring
    have hrtC_le : Real.sqrt C ≤ (12 * Klog) * δ' ^ (-(η / 4)) := by
      have hC_ge1 : (1 : ℝ) ≤ C := by linarith only [hC_ge3]
      have hrtC_le_C : Real.sqrt C ≤ C := by
        have hsq : (Real.sqrt C) ^ 2 ≤ C ^ 2 := by rw [Real.sq_sqrt hC_nn]; nlinarith only [hC_ge1]
        nlinarith only [hsq, Real.sqrt_nonneg C, hC_nn]
      have hC_le_sq : C ≤ C ^ 2 := by nlinarith only [hC_ge1]
      have hlog_le' := hlog_rpow (1 / δ') hinv_ge1
      rw [show (1 / δ') ^ (η / 4) = δ' ^ (-(η / 4)) by
        rw [one_div, Real.inv_rpow (le_of_lt hδ'_pos), ← Real.rpow_neg (le_of_lt hδ'_pos)]] at hlog_le'
      rw [hC_sq] at hC_le_sq
      nlinarith only [hrtC_le_C, hC_le_sq, hlog_le']
    have h1 := mul_le_mul hm32_le hrtC_le (Real.sqrt_nonneg C) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg δ')
    have hrew : ((2 * Real.sqrt 2) * δ' ^ (-(3 * η / 4))) * ((12 * Klog) * δ' ^ (-(η / 4))) * Real.sqrt δ' =
        (2 * Real.sqrt 2) * (12 * Klog) * δ' ^ ((1 / 2 : ℝ) - η) := by
      rw [Real.sqrt_eq_rpow δ']
      calc
        ((2 * Real.sqrt 2) * δ' ^ (-(3 * η / 4))) * ((12 * Klog) * δ' ^ (-(η / 4))) * δ' ^ ((1 / 2 : ℝ))
            = (2 * Real.sqrt 2) * (12 * Klog) * (δ' ^ (-(3 * η / 4)) * δ' ^ (-(η / 4)) * δ' ^ ((1 / 2 : ℝ))) := by ring
        _ = (2 * Real.sqrt 2) * (12 * Klog) * δ' ^ (-(3 * η / 4) + -(η / 4) + (1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hδ'_pos, ← Real.rpow_add hδ'_pos]
        _ = (2 * Real.sqrt 2) * (12 * Klog) * δ' ^ ((1 / 2 : ℝ) - η) := by congr 2; ring
    linarith only [h2, hrew]
  have hbal1 : 4 * (m : ℝ) / Λ = 4 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ' := by
    dsimp only [Λ]
    rw [div_inv_eq_mul, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    ring
  have hbal2 : 32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ * C * δ' =
      32640 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ' := by
    dsimp only [Λ]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hprod : Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ' ≠ 0 := by positivity
    apply mul_right_cancel₀ hprod
    have hinv : (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ')⁻¹ *
        (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ') = 1 := inv_mul_cancel₀ hprod
    calc
      32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ')⁻¹ * C * δ' *
          (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ')
          = 32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * C * δ' *
              ((Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ')⁻¹ *
                (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ')) := by ring
      _ = 32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * C * δ' := by rw [hinv, mul_one]
      _ = 32640 * Real.sqrt 2 * (m : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) *
            (Real.sqrt C * Real.sqrt C) * (Real.sqrt δ' * Real.sqrt δ') := by
            rw [Real.mul_self_sqrt (le_of_lt hm_pos), Real.mul_self_sqrt hC_nn,
              Real.mul_self_sqrt (le_of_lt hδ'_pos)]; ring
      _ = 32640 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ' *
            (Real.sqrt (m : ℝ) * Real.sqrt C * Real.sqrt δ') := by ring
  -- Dyadic counting bound on `(X/2, X]` for all `X ≥ X₀`.
  have hdyad_bound : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Ioc (X / 2) X).filter E).card : ℝ) ≤
        (C0 / 4) * δ' ^ ((1 / 2 : ℝ) - η) * (X : ℝ) := by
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
    rcases hL31 X hX_X1 with ⟨hn1_max, hn1_20, hn1_le_n2, _, hpow_b, _, havg_le⟩
    change max (2 * m) n₀ ≤ n₁ at hn1_max
    change n₁ ≤ n₂ at hn1_le_n2
    have hn1_2m : 2 * m ≤ n₁ := le_trans (le_max_left _ _) hn1_max
    have hn1_n0 : n₀ ≤ n₁ := le_trans (le_max_right _ _) hn1_max
    have hL_ge_tail : Ltail ≤ L := by
      have h1 : ⌈Real.exp (Ltail * Real.log 2)⌉₊ ≤ X :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hX_X3)
      have h2 : Real.exp (Ltail * Real.log 2) ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rw [Real.log_exp] at h3
      exact (le_div_iff₀ hlog2_pos).mpr h3
    have hL_ge_100 : 100 ≤ L := by
      have h0 : (0 : ℝ) ≤ max 0 (Real.log (2 / δ')) := le_max_left _ _
      have h1 : (100 : ℝ) ≤ Ltail := by dsimp only [Ltail]; nlinarith only [h0]
      linarith only [h1, hL_ge_tail]
    have hn1_ge_L25 : L / 25 ≤ (n₁ : ℝ) := by
      have := Nat.lt_floor_add_one (L / 20); linarith only [this, hL_ge_100]
    have htail2 : 2 * Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) < δ' := by
      have hsqrt_L : 10 * (max 0 (Real.log (2 / δ')) + 1) ≤ Real.sqrt L := by
        have hsq : (10 * (max 0 (Real.log (2 / δ')) + 1)) ^ 2 ≤ (Real.sqrt L) ^ 2 := by
          rw [Real.sq_sqrt (by linarith only [hL_ge_100])]
          dsimp only [Ltail] at hL_ge_tail; nlinarith only [hL_ge_tail]
        nlinarith only [hsq, show (0 : ℝ) ≤ 10 * (max 0 (Real.log (2 / δ')) + 1) by positivity, Real.sqrt_nonneg L]
      have hsqrt_n1 : Real.sqrt L / 5 ≤ Real.sqrt (n₁ : ℝ) := by
        have h := Real.sqrt_le_sqrt hn1_ge_L25
        rwa [Real.sqrt_div (by linarith only [hL_ge_100]), show (25 : ℝ) = 5 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)] at h
      have hgt : Real.log (2 / δ') < C * Real.sqrt (n₁ : ℝ) / 6 := by
        have h1 : Real.log (2 / δ') ≤ max 0 (Real.log (2 / δ')) := le_max_right _ _
        have h3mul : 3 * Real.sqrt (n₁ : ℝ) ≤ C * Real.sqrt (n₁ : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge3 (Real.sqrt_nonneg _)
        linarith only [h1, hsqrt_L, hsqrt_n1, h3mul]
      have hexp : Real.exp (-(C * Real.sqrt (n₁ : ℝ) / 6)) < Real.exp (-Real.log (2 / δ')) :=
        Real.exp_lt_exp.mpr (by linarith only [hgt])
      rw [Real.exp_neg (Real.log (2 / δ')), Real.exp_log (by positivity), inv_div] at hexp
      linarith only [hexp]
    have htail3 : (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) < δ' := by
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
      have hsqrt_big : 8 / δ' < Real.sqrt (X : ℝ) := by
        have h1 : ⌈(8 / δ') ^ 2⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX_X3
        have h2 : (8 / δ') ^ 2 < (X : ℝ) := by
          have hceil := Nat.le_ceil ((8 / δ') ^ 2)
          have hcast : ((⌈(8 / δ') ^ 2⌉₊ : ℝ) + 1) ≤ (X : ℝ) := by exact_mod_cast h1
          linarith only [hceil, hcast]
        rw [← Real.sq_sqrt (le_of_lt hX_pos)] at h2
        nlinarith only [h2, show (0 : ℝ) ≤ 8 / δ' by positivity, Real.sqrt_nonneg (X : ℝ)]
      have hdiv_le : (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ) ≤ 8 / Real.sqrt (X : ℝ) := by
        calc
          (4 * (2 : ℝ) ^ ⌊(9 / 20 : ℝ) * L⌋₊ + 4) / (X : ℝ)
              ≤ (8 * Real.sqrt (X : ℝ)) / (X : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hX_pos)
          _ = 8 / Real.sqrt (X : ℝ) := by
              have hXsq := (Real.mul_self_sqrt (le_of_lt hX_pos)).symm
              rw [show (8 * Real.sqrt (X : ℝ)) / (X : ℝ) =
                (8 * Real.sqrt (X : ℝ)) / (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) by rw [← hXsq]]
              field_simp [ne_of_gt (Real.sqrt_pos.mpr hX_pos)]
      have hlt_δ : 8 / Real.sqrt (X : ℝ) < δ' := by
        rw [div_lt_iff₀ (Real.sqrt_pos.mpr hX_pos)]
        have := (div_lt_iff₀ hδ'_pos).mp hsqrt_big
        linarith only [this]
      linarith only [hdiv_le, hlt_δ]
    -- Apply `syr_pushforward_dyadic_weakL2_bound` to each `n ∈ Icc n₁ n₂`, using `hn₀_step` directly!
    have hper_n : ∀ n ∈ Finset.Icc n₁ n₂,
        (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
          (4 * δ' + 2 * Ctot * δ' ^ ((1 / 2 : ℝ)) + 4 * (m : ℝ) / Λ) +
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
      rcases hpow_b n hn with ⟨h8pow, _, hSm_le⟩
      have hpush := syr_pushforward_dyadic_weakL2_bound (E_in := E) (E_out := E)
        hm1 h2mn hC_nn hX16 hΛ_ge1 h8pow
        (hn₀_step n (le_trans hn1_n0 hn_lo) X hX16 h8pow)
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
      have hosc_le : 2 * (Ctot * (m : ℝ) ^ (-(A : ℝ))) ≤ 2 * Ctot * δ' ^ ((1 / 2 : ℝ)) := by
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
    have hlogE : logRatio E X < 2 * δ' := hX₂ X hX_X2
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
        32640 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ * C * δ' := by
      have h1 := mul_le_mul_of_nonneg_left havgE
        (by positivity : (0 : ℝ) ≤ 16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ)
      have h2 : 20 * (45 * C + 18) * logRatio E X ≤ 20 * (51 * C) * (2 * δ') := by
        have h51 : 45 * C + 18 ≤ 51 * C := by linarith only [hC_ge3]
        have hlog_nn : 0 ≤ logRatio E X :=
          div_nonneg (logWeight_nonneg E X) (le_of_lt (harmonicSum_pos (by omega : 1 ≤ X)))
        nlinarith only [h51, hlogE, hlog_nn, hC_nn]
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : (0 : ℝ) ≤ 16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ)
      linarith only [h1, h3]
    have hδ_le_rpow : δ' ≤ δ' ^ ((1 / 2 : ℝ) - η) := by
      conv_lhs => rw [← Real.rpow_one δ']
      exact Real.rpow_le_rpow_of_exponent_ge hδ'_pos hδ'_le1 (by linarith only [hη0])
    have hδ12_le_rpow : δ' ^ ((1 / 2 : ℝ)) ≤ δ' ^ ((1 / 2 : ℝ) - η) :=
      Real.rpow_le_rpow_of_exponent_ge hδ'_pos hδ'_le1 (by linarith only [hη0])
    have hdyad_ratio : (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
        C0 * δ' ^ ((1 / 2 : ℝ) - η) := by
      have h1 : (((dyadicOdd X).filter E).card : ℝ) / ((X : ℝ) / 4) ≤
          4 * δ' + 2 * Ctot * δ' ^ ((1 / 2 : ℝ)) +
          (4 + 32640 * Real.sqrt 2) * (((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ') := by
        rw [← mul_div_assoc (4 : ℝ), mul_div_assoc (16 * Real.sqrt 2 * (m : ℝ) ^ 2 * Λ)] at hdiv_n
        have hdist :
            4 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ' +
            32640 * Real.sqrt 2 * ((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ' =
            (4 + 32640 * Real.sqrt 2) * (((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ') := by ring
        linarith only [hdiv_n, havg_mul, hbal1, hbal2, hdist]
      have h2 : (4 + 32640 * Real.sqrt 2) * (((m : ℝ) * Real.sqrt (m : ℝ)) * Real.sqrt C * Real.sqrt δ') ≤
          (4 + 32640 * Real.sqrt 2) * ((2 * Real.sqrt 2) * (12 * Klog) * δ' ^ ((1 / 2 : ℝ) - η)) :=
        mul_le_mul_of_nonneg_left hbal_prod (by positivity)
      dsimp only [C0]
      nlinarith only [h1, h2, hδ_le_rpow, hδ12_le_rpow, hCtot_pos]
    have hflt_eq : (dyadicOdd X).filter E = (Finset.Ioc (X / 2) X).filter E := by
      ext N; simp only [dyadicOdd, Finset.mem_filter]
      exact ⟨fun ⟨⟨hI, _⟩, hE⟩ => ⟨hI, hE⟩, fun ⟨hI, hE⟩ => ⟨⟨hI, hE_odd N hE⟩, hE⟩⟩
    rw [hflt_eq, div_le_iff₀ hX4_pos] at hdyad_ratio
    linarith only [hdyad_ratio]
  have hup := upperNatDensity_le_of_dyadic_Ioc (A := E) (η := (C0 / 4) * δ' ^ ((1 / 2 : ℝ) - η))
    (by positivity) ⟨X₀, hdyad_bound⟩
  have hC_ge : C0 / 2 ≤ Cfin := by
    have h1 : C0 + 1 ≤ Cfin := le_max_right _ _
    have hC0_nn : 0 ≤ C0 := by positivity
    linarith only [h1, hC0_nn]
  have hmul : (C0 / 2) * δ' ^ ((1 / 2 : ℝ) - η) ≤ Cfin * δ' ^ ((1 / 2 : ℝ) - η) :=
    mul_le_mul_of_nonneg_right hC_ge (by positivity)
  linarith only [hup, hmul]

/-- **Theorem 2.4 (Upgrade B for Typical-Step Syracuse Forward-Invariant Odd Predicates)**:
for every `η > 0`, there exists `C_η > 0` such that EVERY typical-step Syracuse forward-invariant
odd predicate `E : ℕ → Prop` satisfies `upperNatDensity E ≤ C_η * (upperLogDensity E) ^ (1/2 - η)`. -/
theorem upperNatDensity_le_rpow_upperLogDensity_of_typical_syr_inv {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : ℕ → Prop,
      (∀ N : ℕ, E N → Odd N) →
      TypicalSyrForwardInv E →
      upperNatDensity E ≤ C * (upperLogDensity E) ^ ((1 / 2 : ℝ) - η) := by
  -- Helper: `upperLogDensity E = 0 → upperNatDensity E = 0` for any typical-step invariant odd `E`.
  have hzero_imp : ∀ E : ℕ → Prop, (∀ N : ℕ, E N → Odd N) → TypicalSyrForwardInv E →
      upperLogDensity E = 0 → upperNatDensity E = 0 := by
    intro E hE_odd hE_typ hlog0
    obtain ⟨C14, hC14_ge, hcore14⟩ :=
      upperNatDensity_le_rpow_of_typical_syr_inv_core (η := 1 / 4) (by norm_num) (by norm_num)
    have hC14_pos : 0 < C14 := lt_of_lt_of_le (Real.exp_pos 8) hC14_ge
    apply le_antisymm _ (upperNatDensity_nonneg E)
    apply le_of_forall_pos_le_add
    intro ρ hρ
    set δ' : ℝ := min (Real.exp (-17)) ((ρ / (2 * C14)) ^ (4 : ℕ))
    have hδ'_pos : 0 < δ' := lt_min (Real.exp_pos _) (by positivity)
    have hδ'_lt : δ' < Real.exp (-16) :=
      lt_of_le_of_lt (min_le_left _ _) (Real.exp_lt_exp.mpr (by norm_num))
    have hbound := hcore14 δ' hδ'_pos hδ'_lt E hE_odd hE_typ (by rw [hlog0]; exact le_of_lt hδ'_pos)
    have hrpow_le : δ' ^ ((1 / 2 : ℝ) - 1 / 4) ≤ ρ / (2 * C14) := by
      have h1 : δ' ^ ((1 / 4 : ℝ)) ≤ ((ρ / (2 * C14)) ^ (4 : ℕ)) ^ ((1 / 4 : ℝ)) :=
        Real.rpow_le_rpow (le_of_lt hδ'_pos) (min_le_right _ _) (by norm_num)
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1 ⊢
      exact h1
    have hmul : C14 * δ' ^ ((1 / 2 : ℝ) - 1 / 4) ≤ ρ / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hC14_pos)
      have hrew : C14 * (ρ / (2 * C14)) = ρ / 2 := by field_simp [ne_of_gt hC14_pos]
      linarith only [h1, hrew]
    linarith only [hbound, hmul, hρ]
  by_cases hη_half : (1 / 2 : ℝ) ≤ η
  · refine ⟨1, by norm_num, fun E hE_odd hE_typ => ?_⟩
    set δ := upperLogDensity E
    rcases eq_or_lt_of_le (upperLogDensity_nonneg E) with hδ0 | hδ_pos
    · dsimp only [δ]
      rw [hzero_imp E hE_odd hE_typ hδ0.symm, ← hδ0]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
    · have hge1 : (1 : ℝ) ≤ δ ^ ((1 / 2 : ℝ) - η) := by
        have h := Real.rpow_le_rpow_of_nonpos hδ_pos (upperLogDensity_le_one E)
          (by linarith only [hη_half] : (1 / 2 : ℝ) - η ≤ 0)
        rwa [Real.one_rpow] at h
      linarith only [upperNatDensity_le_one E, hge1]
  · push Not at hη_half
    obtain ⟨Cfin, hCfin_ge, hcore⟩ := upperNatDensity_le_rpow_of_typical_syr_inv_core hη hη_half
    have hCfin_pos : 0 < Cfin := lt_of_lt_of_le (Real.exp_pos 8) hCfin_ge
    refine ⟨Cfin, hCfin_pos, fun E hE_odd hE_typ => ?_⟩
    set δ := upperLogDensity E
    rcases eq_or_lt_of_le (upperLogDensity_nonneg E) with hδ0 | hδ_pos
    · dsimp only [δ]
      rw [hzero_imp E hE_odd hE_typ hδ0.symm, ← hδ0]
      exact mul_nonneg (le_of_lt hCfin_pos) (Real.rpow_nonneg le_rfl _)
    · by_cases hδ_big : Real.exp (-16) ≤ δ
      · have hpow_ge : Real.exp (-8) ≤ δ ^ ((1 / 2 : ℝ) - η) := by
          have h1 : (Real.exp (-16)) ^ ((1 / 2 : ℝ) - η) ≤ δ ^ ((1 / 2 : ℝ) - η) :=
            Real.rpow_le_rpow (by positivity) hδ_big (by linarith only [hη_half])
          have h2 : Real.exp (-8) ≤ (Real.exp (-16)) ^ ((1 / 2 : ℝ) - η) := by
            rw [← Real.exp_mul]
            exact Real.exp_le_exp.mpr (by linarith only [hη])
          linarith only [h1, h2]
        have hprod : (1 : ℝ) ≤ Real.exp 8 * Real.exp (-8) := by rw [← Real.exp_add]; norm_num
        have hmul := mul_le_mul hCfin_ge hpow_ge (by positivity) (by positivity)
        linarith only [upperNatDensity_le_one E, hprod, hmul]
      · push Not at hδ_big
        exact hcore δ hδ_pos hδ_big E hE_odd hE_typ le_rfl

/-- **Lemma 2.5 (Typical-Step Forward Invariance of `B_{N₀, δ}`)**:
for every `δ > 0` and every `N₀ : ℕ`, the bad set
`B_{N₀, δ}(N) := Odd N ∧ ¬ JointTimedDescent N₀ (1/log(4/3) + δ/2) (3/log(4/3) + δ/2) N`
is typical-step Syracuse forward-invariant! -/
theorem badJointTimed_typical_syr_inv {δ : ℝ} (hδ : 0 < δ) (N₀ : ℕ) :
    TypicalSyrForwardInv (fun N => Odd N ∧
      ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
        (3 / Real.log (4 / 3 : ℝ) + δ / 2) N) := by
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith only [h43_gt]
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hlog2_lt1 : Real.log 2 < 1 := lt_trans log_two_lt_070 (by norm_num)
  set C₀ : ℝ := 1 / Real.log (4 / 3 : ℝ) + δ / 2
  set C₁ : ℝ := 3 / Real.log (4 / 3 : ℝ) + δ / 2
  have hC0_pos : 0 < C₀ := by positivity
  have hC1_pos : 0 < C₁ := by positivity
  have hC0_le_C1 : C₀ ≤ C₁ := by
    dsimp only [C₀, C₁]
    have h1 : (1 : ℝ) / Real.log (4 / 3 : ℝ) ≤ 3 / Real.log (4 / 3 : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt h43_pos)
    linarith only [h1]
  intro C hC
  refine ⟨⌈(8 * (C₁ + 1) * (C + 1) / δ) ^ 2⌉₊ + 1, fun n hn X hX16 hpow N hN ⟨hN_odd, hN_not⟩ hdev => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
  have hN1 : 1 ≤ N := by omega
  set N' : ℕ := syracuseIter n N
  have hN'_odd : Odd N' := Nat.odd_iff.mpr (syracuseIter_mod_two (Nat.odd_iff.mp hN_odd) n)
  have hN'1 : 1 ≤ N' := syracuseIter_pos_lw hN1 n
  refine ⟨hN'_odd, fun hjoint' => hN_not ?_⟩
  rcases hjoint' with ⟨k, hk_le, hk_syr, hk_col⟩
  have hmaxN : max 1 (N : ℝ) = (N : ℝ) := max_eq_right (by exact_mod_cast hN1)
  have hmaxN' : max 1 (N' : ℝ) = (N' : ℝ) := max_eq_right (by exact_mod_cast hN'1)
  rw [hmaxN'] at hk_syr hk_col
  -- Apply single-block log sandwich (Lemma 1.3 from `TaoFLLN`).
  have hsand := (syracuse_single_block_log_sandwich hN hX16 hpow hdev).2
  have hdev_lo := (abs_le.mp hdev).1
  have hdev_hi := (abs_le.mp hdev).2
  have hlogN'_ub : Real.log (N' : ℝ) ≤
      Real.log (N : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) + C * Real.sqrt (n : ℝ) * Real.log 2 + Real.log 2 := by
    have hm := mul_le_mul_of_nonneg_right hdev_lo (le_of_lt hlog2_pos)
    linarith only [hsand, hm]
  -- Lower bound `√n ≥ 8 * (C₁ + 1) * (C + 1) / δ`, hence `(C₁ + 1) * (C + 1) * √n ≤ (δ / 8) * n`.
  have hsq_ge : 8 * (C₁ + 1) * (C + 1) / δ ≤ Real.sqrt (n : ℝ) := by
    have h1 : (8 * (C₁ + 1) * (C + 1) / δ) ^ 2 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn1)
  have herr_le : (C₁ + 1) * (C + 1) * Real.sqrt (n : ℝ) ≤ (δ / 8) * (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ δ / 8)
    have hrew : (δ / 8) * (8 * (C₁ + 1) * (C + 1) / δ) = (C₁ + 1) * (C + 1) := by
      field_simp [ne_of_gt hδ]
    rw [hrew] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (n : ℝ))
    rw [mul_assoc (δ / 8), Real.mul_self_sqrt (Nat.cast_nonneg n)] at h2
    exact h2
  have hC0_drift : (δ / 8) * (n : ℝ) ≤ (C₀ * Real.log (4 / 3 : ℝ) - 1) * (n : ℝ) := by
    have h1 : C₀ * Real.log (4 / 3 : ℝ) - 1 = (δ / 2) * Real.log (4 / 3 : ℝ) := by
      dsimp only [C₀]; field_simp [ne_of_gt h43_pos]; ring
    have h2 : δ / 8 ≤ (δ / 2) * Real.log (4 / 3 : ℝ) := by
      have hm := mul_lt_mul_of_pos_left h43_gt (by positivity : 0 < δ / 2)
      linarith only [hm]
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
  have hC1_drift : (δ / 8) * (n : ℝ) ≤ (C₁ * Real.log (4 / 3 : ℝ) - 3) * (n : ℝ) := by
    have h1 : C₁ * Real.log (4 / 3 : ℝ) - 3 = (δ / 2) * Real.log (4 / 3 : ℝ) := by
      dsimp only [C₁]; field_simp [ne_of_gt h43_pos]; ring
    have h2 : δ / 8 ≤ (δ / 2) * Real.log (4 / 3 : ℝ) := by
      have hm := mul_lt_mul_of_pos_left h43_gt (by positivity : 0 < δ / 2)
      linarith only [hm]
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
  have htail_C : C * Real.sqrt (n : ℝ) * Real.log 2 + Real.log 2 ≤ (C + 1) * Real.sqrt (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt1) (mul_nonneg hC (Real.sqrt_nonneg (n : ℝ)))
    have hrew : (C + 1) * Real.sqrt (n : ℝ) = C * Real.sqrt (n : ℝ) + Real.sqrt (n : ℝ) := by ring
    linarith only [h1, hlog2_lt1, hsq_ge1, hrew]
  -- Witness `k_tot := n + k` for `JointTimedDescent N₀ C₀ C₁ N`.
  refine ⟨n + k, ?_, ?_, ?_⟩
  · rw [add_comm, syracuseIter_add]; exact hk_le
  · rw [hmaxN, Nat.cast_add]
    have h1 := mul_le_mul_of_nonneg_left hlogN'_ub (le_of_lt hC0_pos)
    have h2 := mul_le_mul_of_nonneg_left htail_C (le_of_lt hC0_pos)
    have h3 : C₀ * ((C + 1) * Real.sqrt (n : ℝ)) ≤ (C₁ + 1) * (C + 1) * Real.sqrt (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right (by linarith only [hC0_le_C1] : C₀ ≤ C₁ + 1)
        (by positivity : 0 ≤ (C + 1) * Real.sqrt (n : ℝ))
      have hrew : (C₁ + 1) * ((C + 1) * Real.sqrt (n : ℝ)) = (C₁ + 1) * (C + 1) * Real.sqrt (n : ℝ) := by ring
      linarith only [hm, hrew]
    have hrew_dist : (n : ℝ) + C₀ * (Real.log (N : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) +
          C * Real.sqrt (n : ℝ) * Real.log 2 + Real.log 2) =
        C₀ * Real.log (N : ℝ) - (C₀ * Real.log (4 / 3 : ℝ) - 1) * (n : ℝ) +
          C₀ * (C * Real.sqrt (n : ℝ) * Real.log 2 + Real.log 2) := by ring
    linarith only [hk_syr, h1, h2, h3, herr_le, hC0_drift, hrew_dist]
  · rw [hmaxN, syracuseCollatzSteps_add, syracuseCollatzSteps_eq_add_sum, Nat.cast_add, Nat.cast_add]
    have h1 := mul_le_mul_of_nonneg_left hlogN'_ub (le_of_lt hC1_pos)
    have h2 := mul_le_mul_of_nonneg_left htail_C (le_of_lt hC1_pos)
    have hrew_tail : C * Real.sqrt (n : ℝ) + C₁ * ((C + 1) * Real.sqrt (n : ℝ)) ≤
        (C₁ + 1) * (C + 1) * Real.sqrt (n : ℝ) := by
      have hrew : (C₁ + 1) * (C + 1) * Real.sqrt (n : ℝ) =
          C * Real.sqrt (n : ℝ) + C₁ * ((C + 1) * Real.sqrt (n : ℝ)) + Real.sqrt (n : ℝ) := by ring
      linarith only [hrew, Real.sqrt_nonneg (n : ℝ)]
    have hrew_dist : 3 * (n : ℝ) + C * Real.sqrt (n : ℝ) +
          C₁ * (Real.log (N : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) +
            C * Real.sqrt (n : ℝ) * Real.log 2 + Real.log 2) =
        C₁ * Real.log (N : ℝ) - (C₁ * Real.log (4 / 3 : ℝ) - 3) * (n : ℝ) +
          C * Real.sqrt (n : ℝ) + C₁ * (C * Real.sqrt (n : ℝ) * Real.log 2 + Real.log 2) := by ring
    linarith only [hk_col, hdev_hi, h1, h2, hrew_tail, herr_le, hC1_drift, hrew_dist]

/-- **Corollary 2.6 (Quantitative Sharp-Constant Timed Cutoff Bound in Natural Density)**:
for every `η > 0`, there exists `K_η > 0` (independent of `δ` and `N₀`) such that for every
`δ > 0`, there exists `N_*(δ) : ℕ` such that for ALL `N₀ ≥ N_*(δ)`:
`upperNatDensity {N | Odd N ∧ ¬ JointTimedDescent N₀ (1/log(4/3) + δ/2) (3/log(4/3) + δ/2) N} ≤ K_η * (Real.log N₀)^(-1/10 + η)`. -/
theorem tao_timed_cutoff_quant_natDensity {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ →
      ∃ N_star : ℕ, 3 ≤ N_star ∧ ∀ N₀ : ℕ, N_star ≤ N₀ →
        upperNatDensity (fun N => Odd N ∧
          ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
            (3 / Real.log (4 / 3 : ℝ) + δ / 2) N) ≤
          K * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) := by
  by_cases hη_big : (1 / 10 : ℝ) ≤ η
  · refine ⟨1, by norm_num, fun _ _ => ⟨3, le_rfl, fun N₀ hN₀ => ?_⟩⟩
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (N₀ : ℝ) := by
      have h3 : Real.exp 1 ≤ (3 : ℝ) := by have := Real.exp_one_lt_d9; linarith
      have h3N : (3 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      have h := Real.log_le_log (Real.exp_pos 1) (le_trans h3 h3N)
      rwa [Real.log_exp] at h
    have hge1 : (1 : ℝ) ≤ (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) :=
      Real.one_le_rpow hlog_ge1 (by linarith only [hη_big])
    exact le_trans (upperNatDensity_le_one _) (by linarith only [hge1])
  · push Not at hη_big
    obtain ⟨C_log, hClog_pos, h17⟩ := tao_timed_theorem_1_7_logDensity
    obtain ⟨C_B, hCB_pos, hupB⟩ :=
      upperNatDensity_le_rpow_upperLogDensity_of_typical_syr_inv (η := 5 * η) (by positivity)
    set K : ℝ := C_B * C_log ^ ((1 / 2 : ℝ) - 5 * η)
    refine ⟨K, by positivity, fun δ hδ => ?_⟩
    rcases h17 δ hδ with ⟨X₁, hX₁_ge2, h17_N₀⟩
    refine ⟨max 3 (⌈X₁ ^ taoAlpha⌉₊ + 1), le_max_left _ _, fun N₀ hN₀ => ?_⟩
    have hN₀_ge : X₁ ^ taoAlpha ≤ (N₀ : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right _ _) hN₀; omega))
    have hN₀_3 : 3 ≤ N₀ := le_trans (le_max_left _ _) hN₀
    have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    set E : ℕ → Prop := fun N => Odd N ∧
      ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
        (3 / Real.log (4 / 3 : ℝ) + δ / 2) N
    have hnat := hupB E (fun _ h => h.1) (badJointTimed_typical_syr_inv hδ N₀)
    have hlog := h17_N₀ N₀ hN₀_ge
    have hrpow := Real.rpow_le_rpow (upperLogDensity_nonneg E) hlog (by linarith only [hη_big] : (0 : ℝ) ≤ 1 / 2 - 5 * η)
    rw [Real.mul_rpow (le_of_lt hClog_pos) (by positivity), ← Real.rpow_mul (le_of_lt hlogN₀_pos)] at hrpow
    have hexp : -(1 / 5 : ℝ) * ((1 / 2 : ℝ) - 5 * η) = -(1 / 10 : ℝ) + η := by ring
    rw [hexp] at hrpow
    have hmul := mul_le_mul_of_nonneg_left hrpow (le_of_lt hCB_pos)
    have hrew : C_B * (C_log ^ ((1 / 2 : ℝ) - 5 * η) * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η)) =
        K * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) := by dsimp only [K]; ring
    linarith only [hnat, hmul, hrew]

end TypicalUpgradeB

/-!
## 3. Exact Lagarias–Weiss (1992) Scaling Laws in Natural Density 1 & Corollaries
-/

section LagariasWeissLaws

open scoped Classical

/-- For every `c > 0`, `{n | c * Real.log n ≤ twoVal n}` has upper natural density `0`. -/
theorem upperNatDensity_twoVal_ge_log_eq_zero {c : ℝ} (hc : 0 < c) :
    upperNatDensity (fun n : ℕ => c * Real.log (n : ℝ) ≤ (twoVal n : ℝ)) = 0 := by
  -- For every `a : ℕ`, `upperNatDensity {n | c * log n ≤ twoVal n} ≤ (1 / 2) ^ a`.
  have hpow : ∀ a : ℕ,
      upperNatDensity (fun n : ℕ => c * Real.log (n : ℝ) ≤ (twoVal n : ℝ)) ≤ (1 / 2 : ℝ) ^ a := by
    intro a
    set M : ℕ := ⌈Real.exp ((a : ℝ) / c)⌉₊ + 2
    have hmono : upperNatDensity (fun n : ℕ => c * Real.log (n : ℝ) ≤ (twoVal n : ℝ)) ≤
        upperNatDensity (fun n : ℕ => 2 ^ a ∣ n) := by
      apply upperNatDensity_mono_eventually (N₀ := M)
      intro n hn hle
      have hne_exp : Real.exp ((a : ℝ) / c) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by dsimp only [M] at hn; omega))
      have hlog : (a : ℝ) / c ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hne_exp; rwa [Real.log_exp] at h
      have ha_le : (a : ℝ) ≤ c * Real.log (n : ℝ) := by
        have := (div_le_iff₀ hc).mp hlog; linarith only [this]
      have ha_nat : a ≤ twoVal n := Nat.cast_le.mp (le_trans ha_le hle)
      exact dvd_trans (Nat.pow_dvd_pow 2 ha_nat) ⟨stripTwos n, (twoVal_mul_stripTwos n).symm⟩
    have hdvd_le : upperNatDensity (fun n : ℕ => 2 ^ a ∣ n) ≤ (1 / 2 : ℝ) ^ a := by
      apply upperNatDensity_le_of_eventually
      refine ⟨1, fun X hX => ?_⟩
      have hcard_nat : ((Finset.Icc 1 X).filter (fun n : ℕ => 2 ^ a ∣ n)).card ≤ X / 2 ^ a := by
        have h1 : ((Finset.Icc 1 X).filter (fun n : ℕ => 2 ^ a ∣ n)).card ≤
            (Finset.Icc 1 (X / 2 ^ a)).card := by
          refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) ?_ ?_
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            rcases hn.2 with ⟨q, hq⟩
            have hpos : 1 ≤ n / 2 ^ a := by
              rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a)]
              have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
              omega
            exact ⟨hpos, Nat.div_le_div_right hn.1.2⟩
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
            dsimp only at heq
            rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
        rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
      unfold natRatio
      have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
      rw [div_le_iff₀ hX_pos]
      have hcard_R : (((Finset.Icc 1 X).filter (fun n : ℕ => 2 ^ a ∣ n)).card : ℝ) ≤
          ((X / 2 ^ a : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      have hdiv_le : ((X / 2 ^ a : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ a * (X : ℝ) := by
        have hR : ((X / 2 ^ a : ℕ) : ℝ) * (2 : ℝ) ^ a ≤ (X : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self X (2 ^ a)
        rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        exact hR
      refine le_trans (le_of_eq ?_) (le_trans hcard_R hdiv_le)
      congr 2; ext n; simp
    exact le_trans hmono hdvd_le
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  have htend : Filter.Tendsto (fun a : ℕ => (1 / 2 : ℝ) ^ a) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨a, ha⟩ := Metric.tendsto_atTop.mp htend ε hε
  have ha' := ha a le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ha'
  linarith only [hpow a, ha']

/-- **Sharp Upper-Bound Cutoff Bridge (`upperNatDensity_bad_upper_cutoff_le`)**:
for every `δ > 0` and `N₀ : ℕ`, the upper natural density of all `n` failing BOTH the Syracuse
`< 1/log(4/3) + δ` AND full Collatz `< 3/log(4/3) + δ` upper passage bounds into `[1, N₀]` is
at most `2 * upperNatDensity (BadJoint N₀ δ)` (with ZERO `2^{-a₀}` loss!). -/
theorem upperNatDensity_bad_upper_cutoff_le {δ : ℝ} (hδ : 0 < δ) (N₀ : ℕ) :
    upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (N₀ : ℝ) (stripTwos n) ∧
      collatzReachesLe (N₀ : ℝ) n ∧
      (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
        1 / Real.log (4 / 3 : ℝ) + δ ∧
      (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) <
        3 / Real.log (4 / 3 : ℝ) + δ)) ≤
      2 * upperNatDensity (fun N : ℕ => Odd N ∧
        ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + δ / 2)
          (3 / Real.log (4 / 3 : ℝ) + δ / 2) N) := by
  set C₀ : ℝ := 1 / Real.log (4 / 3 : ℝ) + δ / 2
  set C₁ : ℝ := 3 / Real.log (4 / 3 : ℝ) + δ / 2
  set BadOdd : ℕ → Prop := fun N => Odd N ∧ ¬ JointTimedDescent N₀ C₀ C₁ N
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  have hC0_pos : 0 < C₀ := by positivity
  have hC1_pos : 0 < C₁ := by positivity
  have hsub : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (N₀ : ℝ) (stripTwos n) ∧
      collatzReachesLe (N₀ : ℝ) n ∧
      (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
        1 / Real.log (4 / 3 : ℝ) + δ ∧
      (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) <
        3 / Real.log (4 / 3 : ℝ) + δ)) ≤
      upperNatDensity (fun n : ℕ =>
        (δ / 2) * Real.log (n : ℝ) ≤ (twoVal n : ℝ) ∨ BadOdd (stripTwos n)) := by
    apply upperNatDensity_mono_eventually (N₀ := 2)
    intro n hn hfail
    by_cases htv : (δ / 2) * Real.log (n : ℝ) ≤ (twoVal n : ℝ)
    · exact Or.inl htv
    · push Not at htv
      right
      set N : ℕ := stripTwos n
      have hN_odd : Odd N := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
      refine ⟨hN_odd, fun hjoint => hfail ?_⟩
      have hN1 : 1 ≤ N := stripTwos_pos (by omega)
      have hN_le_n : N ≤ n := by
        have h : 2 ^ twoVal n * N = n := twoVal_mul_stripTwos n
        have h1 : N ≤ 2 ^ twoVal n * N := Nat.le_mul_of_pos_left N Nat.one_le_two_pow
        omega
      have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hmaxN : max 1 (N : ℝ) = (N : ℝ) := max_eq_right (by exact_mod_cast hN1)
      have hlogN_le : Real.log (N : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hN1) (Nat.cast_le.mpr hN_le_n)
      rcases hjoint with ⟨k, hk_le, hk_syr, hk_col⟩
      rw [hmaxN] at hk_syr hk_col
      have hreach_syr : reachesLe (N₀ : ℝ) N := ⟨k, Nat.cast_le.mpr hk_le⟩
      have hreach_col : collatzReachesLe (N₀ : ℝ) n :=
        ⟨syracuseCollatzSteps k N + twoVal n, by
          rw [collatzIter_add, collatzIter_twoVal,
            collatzIter_syracuseCollatzSteps (stripTwos_mod_two (by omega))]
          exact Nat.cast_le.mpr hk_le⟩
      have hτ_syr : (firstPassageTime (N₀ : ℝ) N : ℝ) ≤ (k : ℝ) := by
        unfold firstPassageTime; rw [dite_eq_left hreach_syr]
        exact Nat.cast_le.mpr (Nat.find_min' hreach_syr (Nat.cast_le.mpr hk_le))
      have hτ_col : (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) ≤
          (twoVal n : ℝ) + (syracuseCollatzSteps k N : ℝ) := by
        unfold collatzFirstPassageTime; rw [dite_eq_left hreach_col]
        have hle_nat : Nat.find hreach_col ≤ syracuseCollatzSteps k N + twoVal n :=
          Nat.find_min' hreach_col (by
            rw [collatzIter_add, collatzIter_twoVal,
              collatzIter_syracuseCollatzSteps (stripTwos_mod_two (by omega))]
            exact Nat.cast_le.mpr hk_le)
        have hR : ((Nat.find hreach_col : ℕ) : ℝ) ≤ ((syracuseCollatzSteps k N + twoVal n : ℕ) : ℝ) :=
          Nat.cast_le.mpr hle_nat
        push_cast at hR
        linarith only [hR]
      refine ⟨hreach_syr, hreach_col, ?_, ?_⟩
      · rw [div_lt_iff₀ hlogn_pos]
        have h1 := mul_le_mul_of_nonneg_left hlogN_le (le_of_lt hC0_pos)
        have hrew : (1 / Real.log (4 / 3 : ℝ) + δ) * Real.log (n : ℝ) =
            C₀ * Real.log (n : ℝ) + (δ / 2) * Real.log (n : ℝ) := by dsimp only [C₀]; ring
        have hpos : 0 < (δ / 2) * Real.log (n : ℝ) := by positivity
        linarith only [hτ_syr, hk_syr, h1, hrew, hpos]
      · rw [div_lt_iff₀ hlogn_pos]
        have h1 := mul_le_mul_of_nonneg_left hlogN_le (le_of_lt hC1_pos)
        have hrew : (3 / Real.log (4 / 3 : ℝ) + δ) * Real.log (n : ℝ) =
            C₁ * Real.log (n : ℝ) + (δ / 2) * Real.log (n : ℝ) := by dsimp only [C₁]; ring
        linarith only [hτ_col, hk_col, h1, htv, hrew]
  have hor := upperNatDensity_or_le (fun n : ℕ => (δ / 2) * Real.log (n : ℝ) ≤ (twoVal n : ℝ))
    (fun n : ℕ => BadOdd (stripTwos n))
  have htv0 : upperNatDensity (fun n : ℕ => (δ / 2) * Real.log (n : ℝ) ≤ (twoVal n : ℝ)) = 0 :=
    upperNatDensity_twoVal_ge_log_eq_zero (by positivity)
  have hstrip : upperNatDensity (fun n : ℕ => BadOdd (stripTwos n)) ≤ 2 * upperNatDensity BadOdd :=
    upperNatDensity_le_two_mul_of_stripTwos (fun _ _ h => h)
  linarith only [hsub, hor, htv0, hstrip]

/-- **Theorem 2.7 (Sharp Lagarias–Weiss Upper Bound for EVERY Diverging `f(n) → ∞`)**:
for EVERY `f : ℕ → ℝ` with `f n → +∞` and EVERY `δ > 0`, BOTH the Syracuse upper passage bound
`< 1/log(4/3) + δ` and the full Collatz upper passage bound `< 3/log(4/3) + δ` hold with
`HasNatDensityOne`! -/
theorem lagarias_weiss_upper_natDensityOne {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop) {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      collatzReachesLe (f n) n ∧
      (firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
        1 / Real.log (4 / 3 : ℝ) + δ ∧
      (collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) <
        3 / Real.log (4 / 3 : ℝ) + δ) := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ρ hρ
  obtain ⟨K, hK_pos, hquant⟩ := tao_timed_cutoff_quant_natDensity (η := 1 / 20) (by norm_num)
  rcases hquant δ hδ with ⟨N_star, hNstar3, hquant_N₀⟩
  -- Pick `N₀ ≥ N_star` so `2 * K * (Real.log N₀)^(-1/20) < ρ`.
  set B : ℝ := (2 * K / ρ + 1) ^ (20 : ℕ)
  set N₀ : ℕ := max N_star (⌈Real.exp B⌉₊ + 2)
  have hN₀_ge : N_star ≤ N₀ := le_max_left _ _
  have hlogN₀_gt : B < Real.log (N₀ : ℝ) := by
    have h1 : Real.exp B < (N₀ : ℝ) := by
      have hc := Nat.le_ceil (Real.exp B)
      have hcast : ((⌈Real.exp B⌉₊ : ℝ) + 2) ≤ (N₀ : ℝ) := by exact_mod_cast le_max_right N_star _
      linarith only [hc, hcast]
    have h2 := Real.log_lt_log (Real.exp_pos B) h1
    rwa [Real.log_exp] at h2
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hsmall : 2 * K * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + 1 / 20) < ρ := by
    have hexp : -(1 / 10 : ℝ) + 1 / 20 = -(1 / 20 : ℝ) := by norm_num
    rw [hexp]
    have h1 : (Real.log (N₀ : ℝ)) ^ (-(1 / 20 : ℝ)) ≤ B ^ (-(1 / 20 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hB_pos (le_of_lt hlogN₀_gt) (by norm_num)
    have hBeval : B ^ (-(1 / 20 : ℝ)) = (2 * K / ρ + 1)⁻¹ := by
      dsimp only [B]
      rw [← Real.rpow_natCast (2 * K / ρ + 1) 20, ← Real.rpow_mul (by positivity)]
      norm_num; rw [Real.rpow_neg_one]
    have hlt : (2 * K / ρ + 1)⁻¹ < ρ / (2 * K) := by
      rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
      have hrew : (ρ / (2 * K)) * (2 * K / ρ + 1) = 1 + ρ / (2 * K) := by
        field_simp [ne_of_gt hK_pos, ne_of_gt hρ]
      rw [hrew]; linarith [div_pos hρ (by positivity : 0 < 2 * K)]
    have h2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt (hBeval ▸ h1) hlt) (by positivity : 0 < 2 * K)
    rwa [mul_div_cancel₀ _ (by positivity)] at h2
  -- Pick `M_f` such that `∀ n ≥ M_f, (N₀ : ℝ) ≤ f n`.
  obtain ⟨M_f, hM_f⟩ := (Filter.tendsto_atTop_atTop.mp hf) (N₀ : ℝ)
  have hmono : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      collatzReachesLe (f n) n ∧
      (firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
        1 / Real.log (4 / 3 : ℝ) + δ ∧
      (collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) <
        3 / Real.log (4 / 3 : ℝ) + δ)) ≤
      upperNatDensity (fun n : ℕ => ¬ (
        reachesLe (N₀ : ℝ) (stripTwos n) ∧
        collatzReachesLe (N₀ : ℝ) n ∧
        (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
          1 / Real.log (4 / 3 : ℝ) + δ ∧
        (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) <
          3 / Real.log (4 / 3 : ℝ) + δ)) := by
    apply upperNatDensity_mono_eventually (N₀ := max M_f 2)
    intro n hn hfail hgood
    apply hfail
    have hfn : (N₀ : ℝ) ≤ f n := hM_f n (le_trans (le_max_left _ _) hn)
    have hlogn_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by have := le_trans (le_max_right _ _) hn; omega : 1 < n))
    rcases hgood with ⟨hrs, hrc, hs_lt, hc_lt⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases hrs with ⟨k, hk⟩; exact ⟨k, le_trans hk hfn⟩
    · rcases hrc with ⟨k, hk⟩; exact ⟨k, le_trans hk hfn⟩
    · have hle : (firstPassageTime (f n) (stripTwos n) : ℝ) ≤ (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) :=
        Nat.cast_le.mpr (firstPassageTime_anti hfn hrs)
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle (le_of_lt hlogn_pos)) hs_lt
    · have hle : (collatzFirstPassageTime (f n) n : ℝ) ≤ (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) :=
        Nat.cast_le.mpr (collatzFirstPassageTime_anti hfn hrc)
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle (le_of_lt hlogn_pos)) hc_lt
  have hup := upperNatDensity_bad_upper_cutoff_le hδ N₀
  have hq := hquant_N₀ N₀ hN₀_ge
  linarith only [hmono, hup, hq, hsmall]

/-- Reusable lower-bound companion in `HasNatDensityOne`:
for ANY `f : ℕ → ℝ` satisfying `∀ ε > 0, ∃ N_ε, ∀ n ≥ N_ε, f n ≤ (n : ℝ)^ε` (not necessarily
diverging — in particular valid for constant cutoffs `f n = N₀` too!), for every `δ > 0`,
both Syracuse and Collatz first-passage times exceed `1/log(4/3) - δ` and `3/log(4/3) - δ`
respectively (whenever reached) on a set of natural density `1`. -/
theorem lagarias_weiss_lower_natDensityOne {f : ℕ → ℝ}
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      (reachesLe (f n) (stripTwos n) →
        1 / Real.log (4 / 3 : ℝ) - δ < (firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ)) ∧
      (collatzReachesLe (f n) n →
        3 / Real.log (4 / 3 : ℝ) - δ < (collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ))) := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  set ε : ℝ := min (1 / 4 : ℝ) (δ * Real.log (4 / 3 : ℝ) / 10)
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨N_ε, hN_ε⟩ := hf_sub ε hε0
  obtain ⟨C, hC_pos, hht⟩ := tao_hitting_time_rpow_superpoly hε0 hε1 (by positivity : 0 < δ / 2) 1
  have hbase : HasNatDensityOne (fun n : ℕ =>
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      collatzReachesLe ((n : ℝ) ^ ε) n ∧
      |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - ε) / Real.log (4 / 3 : ℝ)| < δ / 2 ∧
      |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
        3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ / 2) :=
    hasNatDensityOne_of_Icc2_log_saving hC_pos (fun X hX => by
      have hX' := hht X hX
      rw [pow_one] at hX'
      refine le_trans (le_of_eq ?_) hX'
      congr 2; ext n; simp)
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff] at hbase ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  rw [← hbase]
  apply upperNatDensity_mono_eventually (N₀ := max N_ε 2)
  intro n hn hfail hgood
  apply hfail
  have hfn : f n ≤ (n : ℝ) ^ ε := hN_ε n (le_trans (le_max_left _ _) hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by have := le_trans (le_max_right _ _) hn; omega : 1 < n))
  have hε_div : ε / Real.log (4 / 3 : ℝ) ≤ δ / 10 := by
    rw [div_le_iff₀ h43_pos]
    have : ε ≤ δ * Real.log (4 / 3 : ℝ) / 10 := min_le_right _ _
    linarith only [this]
  rcases hgood with ⟨_, _, hs_abs, hc_abs⟩
  have hs_lo := (abs_lt.mp hs_abs).1
  have hc_lo := (abs_lt.mp hc_abs).1
  constructor
  · intro hrs
    have hge : (firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) ≤
        (firstPassageTime (f n) (stripTwos n) : ℝ) :=
      Nat.cast_le.mpr (firstPassageTime_anti hfn hrs)
    have hdiv := div_le_div_of_nonneg_right hge (le_of_lt hlogn_pos)
    have hrew : (1 - ε) / Real.log (4 / 3 : ℝ) =
        1 / Real.log (4 / 3 : ℝ) - ε / Real.log (4 / 3 : ℝ) := by ring
    linarith only [hdiv, hs_lo, hrew, hε_div, hδ]
  · intro hrc
    have hge : (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) ≤
        (collatzFirstPassageTime (f n) n : ℝ) :=
      Nat.cast_le.mpr (collatzFirstPassageTime_anti hfn hrc)
    have hdiv := div_le_div_of_nonneg_right hge (le_of_lt hlogn_pos)
    have hrew : 3 * (1 - ε) / Real.log (4 / 3 : ℝ) =
        3 / Real.log (4 / 3 : ℝ) - 3 * (ε / Real.log (4 / 3 : ℝ)) := by ring
    linarith only [hdiv, hc_lo, hrew, hε_div, hδ]

/-- **Theorem 2.8 (Unconditional Exact Lagarias–Weiss 1992 Joint Scaling Law in Natural Density 1)**:
for EVERY diverging `f : ℕ → ℝ` (`f n → +∞`) with `∀ ε > 0, ∃ N_ε, ∀ n ≥ N_ε, f n ≤ (n : ℝ)^ε`,
and EVERY `δ > 0`, BOTH Syracuse (`1 / log(4/3)`) AND full Collatz (`3 / log(4/3)`) first-passage
times down to `f(n)` concentrate within `± δ` in `HasNatDensityOne`! -/
theorem lagarias_weiss_joint_natDensityOne {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      collatzReachesLe (f n) n ∧
      |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ)| < δ ∧
      |(collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) -
        3 / Real.log (4 / 3 : ℝ)| < δ) := by
  have hup := (hasNatDensityOne_iff_compl_zero _).mp (lagarias_weiss_upper_natDensityOne hf hδ)
  have hlo := (hasNatDensityOne_iff_compl_zero _).mp (lagarias_weiss_lower_natDensityOne hf_sub hδ)
  rw [hasNatDensityOne_iff_compl_zero]
  refine hasNatDensityZero_mono (hasNatDensityZero_or hup hlo) (fun n _ hfail => ?_)
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨hrs, hrc, hs_up, hc_up⟩, ⟨hs_lo, hc_lo⟩⟩
  apply hfail
  refine ⟨hrs, hrc, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
  · linarith only [hs_lo hrs]
  · linarith only [hs_up]
  · linarith only [hc_lo hrc]
  · linarith only [hc_up]

/-- **Theorem 2.8(1) (Standalone Syracuse Lagarias–Weiss Law in Natural Density 1)**:
`HasNatDensityOne {n | reachesLe (f n) (stripTwos n) ∧ |firstPassageTime (f n) (stripTwos n) / log n - 1 / log(4/3)| < δ}`. -/
theorem lagarias_weiss_syracuse_natDensityOne {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ)| < δ) := by
  have hj := (hasNatDensityOne_iff_compl_zero _).mp (lagarias_weiss_joint_natDensityOne hf hf_sub hδ)
  rw [hasNatDensityOne_iff_compl_zero]
  exact hasNatDensityZero_mono hj (fun _ _ hfail hgood => hfail ⟨hgood.1, hgood.2.2.1⟩)

/-- **Theorem 2.8(2) (Standalone Full Collatz Lagarias–Weiss Law in Natural Density 1)**:
`HasNatDensityOne {n | collatzReachesLe (f n) n ∧ |collatzFirstPassageTime (f n) n / log n - 3 / log(4/3)| < δ}`. -/
theorem lagarias_weiss_collatz_natDensityOne {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f n) n ∧
      |(collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) -
        3 / Real.log (4 / 3 : ℝ)| < δ) := by
  have hj := (hasNatDensityOne_iff_compl_zero _).mp (lagarias_weiss_joint_natDensityOne hf hf_sub hδ)
  rw [hasNatDensityOne_iff_compl_zero]
  exact hasNatDensityZero_mono hj (fun _ _ hfail hgood => hfail ⟨hgood.2.1, hgood.2.2.2⟩)

/-- **Corollary 2.9(1) (Concrete `log (log n)` Specialization)**:
exact two-sided Lagarias–Weiss scaling laws (`1 / log(4/3)` for Syracuse, `3 / log(4/3)` for
full Collatz) at the doubly-logarithmic cutoff `f(n) = Real.log (Real.log n)` in `HasNatDensityOne`! -/
theorem lagarias_weiss_log_log_natDensityOne {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (Real.log (Real.log (n : ℝ))) (stripTwos n) ∧
      collatzReachesLe (Real.log (Real.log (n : ℝ))) n ∧
      |(firstPassageTime (Real.log (Real.log (n : ℝ))) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ)| < δ ∧
      |(collatzFirstPassageTime (Real.log (Real.log (n : ℝ))) n : ℝ) / Real.log (n : ℝ) -
        3 / Real.log (4 / 3 : ℝ)| < δ) := by
  refine lagarias_weiss_joint_natDensityOne ?_ ?_ hδ
  · exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  · intro ε hε
    refine ⟨max 3 (⌈Real.exp ((2 / ε) ^ 2)⌉₊ + 1), fun n hn => ?_⟩
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) := by
      have h3 : Real.exp 1 ≤ (3 : ℝ) := by have := Real.exp_one_lt_d9; linarith
      have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have h := Real.log_le_log (Real.exp_pos 1) (le_trans h3 h3n)
      rwa [Real.log_exp] at h
    have h1 : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by linarith only [hlogn_ge1] : 0 < Real.log (n : ℝ))
      linarith only [this]
    have h2 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (ε / 2) / (ε / 2) :=
      log_le_rpow_div_lw (by positivity) (by exact_mod_cast (by omega : 1 ≤ n))
    have h3 : 2 / ε ≤ (n : ℝ) ^ (ε / 2) := by
      have hne : Real.exp ((2 / ε) ^ 2) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by have := le_trans (le_max_right _ _) hn; omega))
      have hlog : (2 / ε) ^ 2 ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hne; rwa [Real.log_exp] at h
      have hlog_ge : Real.log (2 / ε) ≤ (ε / 2) * Real.log (n : ℝ) := by
        have hl : Real.log (2 / ε) ≤ 2 / ε := by
          have := Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / ε); linarith only [this]
        have hm := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ ε / 2)
        have hrew : (ε / 2) * (2 / ε) ^ 2 = 2 / ε := by field_simp [ne_of_gt hε]
        linarith only [hl, hm, hrew]
      have hlog_rpow : Real.log (2 / ε) ≤ Real.log ((n : ℝ) ^ (ε / 2)) := by
        rwa [Real.log_rpow hn_pos]
      exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hn_pos _)).mp hlog_rpow
    have h4 : (n : ℝ) ^ (ε / 2) / (ε / 2) ≤ (n : ℝ) ^ ε := by
      rw [div_eq_mul_inv, inv_div]
      have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (n : ℝ) ^ (ε / 2))
      rw [← Real.rpow_add hn_pos, show ε / 2 + ε / 2 = ε by ring] at hmul
      exact hmul
    exact le_trans h1 (le_trans h2 h4)

/-- **Corollary 2.9(2) (Quantitative Two-Sided Constant-Cutoff Natural Density Bound)**:
for every `η > 0`, there exists `K_η > 0` (independent of `δ` and `N₀`) such that for every
`δ > 0`, there exists `N_*(δ) : ℕ` such that for ALL `N₀ ≥ N_*(δ)`, the upper natural density
of integers failing two-sided Syracuse (`1 / log(4/3) ± δ`) OR full Collatz (`3 / log(4/3) ± δ`)
first-passage concentration down to fixed `N₀` is at most `K_η * (Real.log N₀)^(-1/10 + η)`! -/
theorem lagarias_weiss_constant_cutoff_quant_natDensity {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ →
      ∃ N_star : ℕ, 3 ≤ N_star ∧ ∀ N₀ : ℕ, N_star ≤ N₀ →
        upperNatDensity (fun n : ℕ => ¬ (
          reachesLe (N₀ : ℝ) (stripTwos n) ∧
          collatzReachesLe (N₀ : ℝ) n ∧
          |(firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
            1 / Real.log (4 / 3 : ℝ)| < δ ∧
          |(collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) -
            3 / Real.log (4 / 3 : ℝ)| < δ)) ≤
          K * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) := by
  obtain ⟨K_odd, hKodd_pos, hquant⟩ := tao_timed_cutoff_quant_natDensity hη
  refine ⟨2 * K_odd, by positivity, fun δ hδ => ?_⟩
  rcases hquant δ hδ with ⟨N_star, hNstar3, hquant_N₀⟩
  refine ⟨N_star, hNstar3, fun N₀ hN₀ => ?_⟩
  -- Lower bound holds on natural density `1` for the constant cutoff `f n = N₀`.
  have hlo0 : upperNatDensity (fun n : ℕ => ¬ (
      (reachesLe (N₀ : ℝ) (stripTwos n) →
        1 / Real.log (4 / 3 : ℝ) - δ < (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ)) ∧
      (collatzReachesLe (N₀ : ℝ) n →
        3 / Real.log (4 / 3 : ℝ) - δ < (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ)))) = 0 := by
    rw [upperNatDensity_eq_zero_iff, ← hasNatDensityOne_iff_compl_zero]
    refine lagarias_weiss_lower_natDensityOne (f := fun _ => (N₀ : ℝ)) ?_ hδ
    intro ε hε
    refine ⟨⌈(max 1 (N₀ : ℝ)) ^ (ε⁻¹)⌉₊ + 1, fun n hn => ?_⟩
    have h1 : (max 1 (N₀ : ℝ)) ^ (ε⁻¹) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h2 := Real.rpow_le_rpow (by positivity) h1 (le_of_lt hε)
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (ne_of_gt hε), Real.rpow_one] at h2
    exact le_trans (le_max_right 1 _) h2
  have hsub : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (N₀ : ℝ) (stripTwos n) ∧
      collatzReachesLe (N₀ : ℝ) n ∧
      |(firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ)| < δ ∧
      |(collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) -
        3 / Real.log (4 / 3 : ℝ)| < δ)) ≤
      upperNatDensity (fun n : ℕ =>
        ¬ (reachesLe (N₀ : ℝ) (stripTwos n) ∧
          collatzReachesLe (N₀ : ℝ) n ∧
          (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
            1 / Real.log (4 / 3 : ℝ) + δ ∧
          (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) <
            3 / Real.log (4 / 3 : ℝ) + δ) ∨
        ¬ ((reachesLe (N₀ : ℝ) (stripTwos n) →
            1 / Real.log (4 / 3 : ℝ) - δ < (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ)) ∧
          (collatzReachesLe (N₀ : ℝ) n →
            3 / Real.log (4 / 3 : ℝ) - δ < (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ)))) := by
    apply upperNatDensity_mono
    intro n _ hfail
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨⟨hrs, hrc, hs_up, hc_up⟩, ⟨hs_lo, hc_lo⟩⟩
    exact hfail ⟨hrs, hrc,
      abs_lt.mpr ⟨by linarith only [hs_lo hrs], by linarith only [hs_up]⟩,
      abs_lt.mpr ⟨by linarith only [hc_lo hrc], by linarith only [hc_up]⟩⟩
  have hor := upperNatDensity_or_le
    (fun n : ℕ => ¬ (reachesLe (N₀ : ℝ) (stripTwos n) ∧
      collatzReachesLe (N₀ : ℝ) n ∧
      (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
        1 / Real.log (4 / 3 : ℝ) + δ ∧
      (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) <
        3 / Real.log (4 / 3 : ℝ) + δ))
    (fun n : ℕ => ¬ ((reachesLe (N₀ : ℝ) (stripTwos n) →
        1 / Real.log (4 / 3 : ℝ) - δ < (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ)) ∧
      (collatzReachesLe (N₀ : ℝ) n →
        3 / Real.log (4 / 3 : ℝ) - δ < (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ))))
  have hup := upperNatDensity_bad_upper_cutoff_le hδ N₀
  have hq := hquant_N₀ N₀ hN₀
  have hrew : 2 * (K_odd * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η)) =
      2 * K_odd * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) := by ring
  linarith only [hsub, hor, hlo0, hup, hq, hrew]

/-- Generic arithmetic-progression pullback for `HasNatDensityOne`:
if `HasNatDensityOne P`, then `HasNatDensityOne (fun n => P (a * n + b))` for every `a ≥ 1, b : ℕ`. -/
theorem hasNatDensityOne_ap_of_hasNatDensityOne {P : ℕ → Prop} (hP : HasNatDensityOne P)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    HasNatDensityOne (fun n : ℕ => P (a * n + b)) := by
  rw [hasNatDensityOne_iff_compl_zero] at hP ⊢
  rw [← upperNatDensity_eq_zero_iff] at hP ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_natRatio_lt_of_upperNatDensity_lt (A := fun m => ¬ P m)
    (c := ε / ((a : ℝ) + (b : ℝ) + 1)) (by rw [hP]; positivity)
  apply upperNatDensity_le_of_eventually
  refine ⟨max M₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hM_ge : M₀ ≤ a * N + b := by
    have h1 : M₀ ≤ N := le_trans (le_max_left _ _) hN
    have h2 : N ≤ a * N := Nat.le_mul_of_pos_left N ha
    omega
  have hcard_nat :
      ((Finset.Icc 1 N).filter (fun n : ℕ => ¬ P (a * n + b))).card ≤
        ((Finset.Icc 1 (a * N + b)).filter (fun m : ℕ => ¬ P m)).card := by
    refine Finset.card_le_card_of_injOn (fun n => a * n + b) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨⟨by nlinarith, by nlinarith⟩, hn.2⟩
    · intro n₁ _ n₂ _ heq
      dsimp only at heq
      exact Nat.eq_of_mul_eq_mul_left (by omega) (by omega : a * n₁ = a * n₂)
  have hAB_pos : (0 : ℝ) < ((a * N + b : ℕ) : ℝ) := by positivity
  have hAB_le : ((a * N + b : ℕ) : ℝ) / (N : ℝ) ≤ (a : ℝ) + (b : ℝ) + 1 := by
    push_cast
    rw [div_le_iff₀ hN_pos]
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have hratio_m := hM₀ (a * N + b) hM_ge
  unfold natRatio at hratio_m ⊢
  have hcard_R :
      (((Finset.Icc 1 N).filter (fun n : ℕ => ¬ P (a * n + b))).card : ℝ) ≤
        (((Finset.Icc 1 (a * N + b)).filter (fun m : ℕ => ¬ P m)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hmul :
      (((Finset.Icc 1 N).filter (fun n : ℕ => ¬ P (a * n + b))).card : ℝ) / (N : ℝ) ≤
        ((((Finset.Icc 1 (a * N + b)).filter (fun m : ℕ => ¬ P m)).card : ℝ) / ((a * N + b : ℕ) : ℝ)) *
          (((a * N + b : ℕ) : ℝ) / (N : ℝ)) := by
    rw [div_mul_div_cancel₀ (ne_of_gt hAB_pos)]
    exact div_le_div_of_nonneg_right hcard_R (le_of_lt hN_pos)
  have hratio_m' :
      (((Finset.Icc 1 (a * N + b)).filter (fun m : ℕ => ¬ P m)).card : ℝ) / ((a * N + b : ℕ) : ℝ) <
        ε / ((a : ℝ) + (b : ℝ) + 1) := by
    refine lt_of_eq_of_lt ?_ hratio_m
    congr 3; ext m; simp
  have hprod :
      ((((Finset.Icc 1 (a * N + b)).filter (fun m : ℕ => ¬ P m)).card : ℝ) / ((a * N + b : ℕ) : ℝ)) *
        (((a * N + b : ℕ) : ℝ) / (N : ℝ)) ≤
      ε := by
    have h1 := mul_le_mul (le_of_lt hratio_m') hAB_le (by positivity) (by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h1
  have hfinal : (((Finset.Icc 1 N).filter (fun n : ℕ => ¬ P (a * n + b))).card : ℝ) / (N : ℝ) ≤
      0 + ε := by linarith only [hmul, hprod]
  refine le_trans (le_of_eq ?_) hfinal
  congr 3; ext n; simp

/-- **Corollary 2.9(3) (Exact Lagarias–Weiss Law in Every Arithmetic Progression `a * n + b`)**:
for every `a ≥ 1`, `b : ℕ`, every diverging `f : ℕ → ℝ` with `∀ ε > 0, ∃ N_ε, ∀ n ≥ N_ε, f n ≤ n^ε`,
and every `δ > 0`, BOTH Syracuse (`1 / log(4/3)`) and full Collatz (`3 / log(4/3)`) first-passage
times along `n ↦ a * n + b` concentrate within `± δ` in `HasNatDensityOne`! -/
theorem lagarias_weiss_ap_natDensityOne {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    {f : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hf_sub : ∀ ε : ℝ, 0 < ε → ∃ N_ε : ℕ, ∀ n : ℕ, N_ε ≤ n → f n ≤ (n : ℝ) ^ ε)
    {δ : ℝ} (hδ : 0 < δ) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos (a * n + b)) ∧
      collatzReachesLe (f n) (a * n + b) ∧
      |(firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ)| < δ ∧
      |(collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log (n : ℝ) -
        3 / Real.log (4 / 3 : ℝ)| < δ) := by
  let fTilde : ℕ → ℝ := fun m => f ((m - b) / a)
  have hfTilde : Filter.Tendsto fTilde Filter.atTop Filter.atTop := by
    refine hf.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨a * K + b, fun m hm => ?_⟩
    have hsub : a * K ≤ m - b := by omega
    calc
      K = (a * K) / a := (Nat.mul_div_right K (by omega)).symm
      _ ≤ (m - b) / a := Nat.div_le_div_right hsub
  have hfTilde_sub : ∀ ε : ℝ, 0 < ε → ∃ M_ε : ℕ, ∀ m : ℕ, M_ε ≤ m → fTilde m ≤ (m : ℝ) ^ ε := by
    intro ε hε
    obtain ⟨N_ε, hN_ε⟩ := hf_sub ε hε
    refine ⟨a * N_ε + b, fun m hm => ?_⟩
    have hge : N_ε ≤ (m - b) / a := by
      calc
        N_ε = (a * N_ε) / a := (Nat.mul_div_right N_ε (by omega)).symm
        _ ≤ (m - b) / a := Nat.div_le_div_right (by omega)
    have hle : (m - b) / a ≤ m := le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
    exact le_trans (hN_ε _ hge) (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) (le_of_lt hε))
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  have hmain := hasNatDensityOne_ap_of_hasNatDensityOne
    (lagarias_weiss_joint_natDensityOne hfTilde hfTilde_sub (by positivity : 0 < δ / 2)) ha b
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff] at hmain ⊢
  apply le_antisymm _ (upperNatDensity_nonneg _)
  rw [← hmain]
  -- For large `n`, `0 ≤ log(a n + b) - log n ≤ log(a + b + 1)` makes the normalization shift `< δ / 2`.
  set M_c : ℝ := 3 / Real.log (4 / 3 : ℝ) + δ / 2
  have hMc_pos : 0 < M_c := by positivity
  set L_ab : ℝ := Real.log ((a : ℝ) + (b : ℝ) + 1)
  have hLab_pos : 0 < L_ab := Real.log_pos (by
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith [Nat.cast_nonneg (α := ℝ) b])
  set N_shift : ℕ := max 2 (⌈Real.exp (2 * M_c * L_ab / δ)⌉₊ + 1)
  apply upperNatDensity_mono_eventually (N₀ := N_shift)
  intro n hn hfail hgood
  apply hfail
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hdiv_eq : (a * n + b - b) / a = n := by
    rw [Nat.add_sub_cancel, Nat.mul_div_right n (by omega)]
  dsimp only [fTilde] at hgood
  rw [hdiv_eq] at hgood
  rcases hgood with ⟨hrs, hrc, hs_abs, hc_abs⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm_ge_n : (n : ℝ) ≤ ((a * n + b : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : n ≤ a * n + b)
  have hm_le_mul : ((a * n + b : ℕ) : ℝ) ≤ ((a : ℝ) + (b : ℝ) + 1) * (n : ℝ) := by
    push_cast; nlinarith [show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast (by omega : 1 ≤ n)]
  have hlogm_ge : Real.log (n : ℝ) ≤ Real.log ((a * n + b : ℕ) : ℝ) :=
    Real.log_le_log hn_pos hm_ge_n
  have hlogm_le : Real.log ((a * n + b : ℕ) : ℝ) ≤ Real.log (n : ℝ) + L_ab := by
    have h := Real.log_le_log (by positivity) hm_le_mul
    rw [Real.log_mul (by positivity) (ne_of_gt hn_pos)] at h
    dsimp only [L_ab]
    linarith only [h]
  have hlogn_big : 2 * M_c * L_ab / δ < Real.log (n : ℝ) := by
    have h1 : Real.exp (2 * M_c * L_ab / δ) < (n : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (2 * M_c * L_ab / δ))
      have hcast : ((⌈Real.exp (2 * M_c * L_ab / δ)⌉₊ : ℝ) + 1) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right 2 _) hn
      linarith only [hc, hcast]
    have h2 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hratio_shift : ∀ T : ℝ, 0 ≤ T → T / Real.log ((a * n + b : ℕ) : ℝ) ≤ M_c →
      |T / Real.log (n : ℝ) - T / Real.log ((a * n + b : ℕ) : ℝ)| < δ / 2 := by
    intro T hT_nn hT_ub
    have hlogm_pos : 0 < Real.log ((a * n + b : ℕ) : ℝ) := lt_of_lt_of_le hlogn_pos hlogm_ge
    have hdiff_eq : T / Real.log (n : ℝ) - T / Real.log ((a * n + b : ℕ) : ℝ) =
        (T / Real.log ((a * n + b : ℕ) : ℝ)) *
          ((Real.log ((a * n + b : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
      field_simp [ne_of_gt hlogn_pos, ne_of_gt hlogm_pos]
    rw [hdiff_eq, abs_of_nonneg (mul_nonneg (div_nonneg hT_nn (le_of_lt hlogm_pos))
      (div_nonneg (by linarith only [hlogm_ge]) (le_of_lt hlogn_pos)))]
    have h1 : (T / Real.log ((a * n + b : ℕ) : ℝ)) *
        ((Real.log ((a * n + b : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log (n : ℝ)) ≤
        M_c * (L_ab / Real.log (n : ℝ)) :=
      mul_le_mul hT_ub (div_le_div_of_nonneg_right (by linarith only [hlogm_le]) (le_of_lt hlogn_pos))
        (div_nonneg (by linarith only [hlogm_ge]) (le_of_lt hlogn_pos)) (le_of_lt hMc_pos)
    have h2 : M_c * (L_ab / Real.log (n : ℝ)) < δ / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ hlogn_pos]
      have hm := (div_lt_iff₀ hδ).mp hlogn_big
      linarith only [hm]
    linarith only [h1, h2]
  have hs_ub : (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ) ≤ M_c := by
    have h1 := (abs_lt.mp hs_abs).2
    have h2 : 1 / Real.log (4 / 3 : ℝ) ≤ 3 / Real.log (4 / 3 : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (le_of_lt h43_pos)
    dsimp only [M_c]; linarith only [h1, h2]
  have hc_ub : (collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ) ≤ M_c := by
    have h1 := (abs_lt.mp hc_abs).2
    dsimp only [M_c]; linarith only [h1]
  have hs_sh := hratio_shift _ (Nat.cast_nonneg _) hs_ub
  have hc_sh := hratio_shift _ (Nat.cast_nonneg _) hc_ub
  refine ⟨hrs, hrc, ?_, ?_⟩
  · have htri := abs_add_le
      ((firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log (n : ℝ) -
        (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ))
      ((firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ) -
        1 / Real.log (4 / 3 : ℝ))
    have hrew : ((firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log (n : ℝ) -
        (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ)) +
      ((firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ) -
        1 / Real.log (4 / 3 : ℝ)) =
      (firstPassageTime (f n) (stripTwos (a * n + b)) : ℝ) / Real.log (n : ℝ) -
        1 / Real.log (4 / 3 : ℝ) := by ring
    rw [hrew] at htri
    linarith only [htri, hs_sh, hs_abs]
  · have htri := abs_add_le
      ((collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log (n : ℝ) -
        (collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ))
      ((collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ) -
        3 / Real.log (4 / 3 : ℝ))
    have hrew : ((collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log (n : ℝ) -
        (collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ)) +
      ((collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ) -
        3 / Real.log (4 / 3 : ℝ)) =
      (collatzFirstPassageTime (f n) (a * n + b) : ℝ) / Real.log (n : ℝ) -
        3 / Real.log (4 / 3 : ℝ) := by ring
    rw [hrew] at htri
    linarith only [htri, hc_sh, hc_abs]

end LagariasWeissLaws

end
