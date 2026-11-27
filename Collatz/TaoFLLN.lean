module

public import Collatz.TaoWeakL2Pushforward
public import Collatz.TaoProp108
public import Collatz.TaoSection2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Functional Law of Large Numbers & `n^ε` Hitting-Time Concentration

This module proves the unconditional Functional Law of Large Numbers (FLLN) and exact two-sided
`n^ε` hitting-time concentration laws for the Syracuse and full Collatz maps with **superpolynomial
natural-density savings** `O_{ε, δ, A}(X / (log X)^A)`, building cleanly on the already-audited
weak-`L²` pushforward engine `Collatz.TaoWeakL2Pushforward` using purely elementary finite
`Finset` sums (no measure-theoretic machinery, no infinite series, zero edits to existing
modules, and strictly standard Lean foundations):

1. **Deterministic Log-Telescoping & Exact Collatz–Syracuse Hitting-Time Sandwich**:
   - `collatzReachesLe`, `collatzFirstPassageTime`, `collatzFirstPassageTime_anti`, and
     `collatzReachesLe_iff_reachesLe_stripTwos`.
   - `syracuseCollatzSteps_eq_add_sum`, `syracuseCollatzSteps_add`,
     `syracuseIter_pow_two_sum_mul_le`, and the exact deterministic two-sided Collatz–Syracuse
     hitting-time sandwich (`collatzFirstPassageTime_le_add_syracuseCollatzSteps` and
     `add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime`).
   - `syracuse_log_lower_of_pos`, two-line multiplicative log-telescoping `syracuse_log_telescope`,
     and single-block one-shot log sandwich `syracuse_single_block_log_sandwich`.
2. **Single-Block Maximal-Deviation Union Bound (`syr_max_dev_dyadic_count_le`)**:
   - Union-bounding `TaoNaturalDensityCore.syr_atypical_sum_count_le` over `j ∈ Icc 1 n` with
     `C_j = C √(n / j) ≥ C`, plus the zero-loss `√X`-split dyadic-to-prefix lift.
3. **Master Scale-Invariant Prefix-Sum FLLN (`BadSum`)**:
   - Single-block base case at `θ = 19/20` (zero Korec needed), weak-`L²` pushforward induction
     `θ ↦ min (19/20) ((105/100) θ)` preserving `η`, and lift from odd integers to all `n ∈ [2, X]`
     (`syracuse_partial_sum_flln_odd_superpoly`, `syracuse_partial_sum_flln_all_superpoly`).
4. **Uniform Trajectory FLLN, Sub-Power Peak, & Exact Two-Sided `n^ε` Hitting Times**:
   - `tao_flln_uniform_trajectory_superpoly` (uniform trajectory concentration AND sub-power peak
     `S^m(stripTwos n) ≤ n^{1 + δ}` with `O_{ε, δ, A}(X / (log X)^A)` exceptions).
   - `tao_hitting_time_rpow_superpoly`, `tao_hitting_time_rpow_syracuse_superpoly`,
     `tao_hitting_time_rpow_collatz_superpoly` (exact two-sided `(1 - ε)/log(4/3)` Syracuse and
     `3(1 - ε)/log(4/3)` full Collatz hitting-time concentration with `O_{ε, δ, A}(X / (log X)^A)`
     savings), plus arithmetic-progression versions and general power-scale `f(n) ~ n^α` density `1`.
-/

@[expose] public section

/-!
## 1. Deterministic Log-Telescoping & Exact Collatz–Syracuse Hitting-Time Sandwich
-/

section DeterministicToolkit

open scoped Classical

/-- Full-Collatz first-passage reachability: `n` reaches `≤ B` under `collatzIter`. -/
def collatzReachesLe (B : ℝ) (n : ℕ) : Prop :=
  ∃ k : ℕ, (collatzIter k n : ℝ) ≤ B

/-- Full-Collatz first-passage time `τ_B^{Col}(n)`: least `k` with `collatzIter k n ≤ B`
(or `0` if `¬ collatzReachesLe B n`). -/
noncomputable def collatzFirstPassageTime (B : ℝ) (n : ℕ) : ℕ :=
  if h : collatzReachesLe B n then Nat.find h else 0

theorem collatzFirstPassageTime_anti {x y : ℝ} {n : ℕ} (hxy : x ≤ y)
    (hx : collatzReachesLe x n) :
    collatzFirstPassageTime y n ≤ collatzFirstPassageTime x n := by
  have hy : collatzReachesLe y n := by
    rcases hx with ⟨k, hk⟩
    exact ⟨k, le_trans hk hxy⟩
  unfold collatzFirstPassageTime
  rw [dite_eq_left hy, dite_eq_left hx]
  exact Nat.find_min' hy (le_trans (Nat.find_spec hx) hxy)

theorem collatzReachesLe_iff_reachesLe_stripTwos {B : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    collatzReachesLe B n ↔ reachesLe B (stripTwos n) := by
  by_cases hB : B < 0
  · constructor
    · rintro ⟨k, hk⟩; linarith [Nat.cast_nonneg (α := ℝ) (collatzIter k n)]
    · rintro ⟨k, hk⟩; linarith [Nat.cast_nonneg (α := ℝ) (syracuseIter k (stripTwos n))]
  · push Not at hB
    set M : ℕ := ⌊B⌋₊ + 1
    have hle_iff : ∀ m : ℕ, (m : ℝ) ≤ B ↔ m < M := by
      intro m
      constructor
      · intro hm
        have := Nat.le_floor hm
        omega
      · intro hm
        have h1 : m ≤ ⌊B⌋₊ := by omega
        exact le_trans (Nat.cast_le.mpr h1) (Nat.floor_le hB)
    have hnot : (∀ k : ℕ, M ≤ collatzIter k n) ↔ ∀ j : ℕ, M ≤ syracuseIter j (stripTwos n) :=
      forall_collatzIter_ge_iff_syracuseIter hn
    constructor
    · rintro ⟨k, hk⟩
      by_contra hno
      unfold reachesLe at hno; push Not at hno
      have hall : ∀ j : ℕ, M ≤ syracuseIter j (stripTwos n) := by
        intro j
        by_contra hlt
        have := (hle_iff (syracuseIter j (stripTwos n))).mpr (by omega)
        linarith [hno j]
      have hkc := hnot.mpr hall k
      have hklt := (hle_iff (collatzIter k n)).mp hk
      omega
    · rintro ⟨j, hj⟩
      by_contra hno
      unfold collatzReachesLe at hno; push Not at hno
      have hall : ∀ k : ℕ, M ≤ collatzIter k n := by
        intro k
        by_contra hlt
        have := (hle_iff (collatzIter k n)).mpr (by omega)
        linarith [hno k]
      have hjs := hnot.mp hall j
      have hjlt := (hle_iff (syracuseIter j (stripTwos n))).mp hj
      omega

/-- Exact identity `syracuseCollatzSteps k n = k + (syracuseVals k n).sum`. -/
theorem syracuseCollatzSteps_eq_add_sum (k n : ℕ) :
    syracuseCollatzSteps k n = k + (syracuseVals k n).sum := by
  induction k generalizing n with
  | zero => simp [syracuseCollatzSteps, syracuseVals]
  | succ k ih =>
    simp only [syracuseCollatzSteps, syracuseVals, List.sum_cons, ih (syracuseStep n)]
    omega

/-- Exact additivity of `syracuseCollatzSteps` along Syracuse trajectories:
`syracuseCollatzSteps (a + b) n = syracuseCollatzSteps a n + syracuseCollatzSteps b (syracuseIter a n)`. -/
theorem syracuseCollatzSteps_add (a b n : ℕ) :
    syracuseCollatzSteps (a + b) n =
      syracuseCollatzSteps a n + syracuseCollatzSteps b (syracuseIter a n) := by
  rw [syracuseCollatzSteps_eq_add_sum, syracuseCollatzSteps_eq_add_sum,
    syracuseCollatzSteps_eq_add_sum, syracuseVals_add, List.sum_append]
  omega

/-- Elementary upper bound `2 ^ (syracuseVals m n).sum * syracuseIter m n ≤ 4 ^ m * n`
for all `n ≥ 1` and `m ≥ 0`. -/
theorem syracuseIter_pow_two_sum_mul_le (m n : ℕ) (hn : 1 ≤ n) :
    2 ^ (syracuseVals m n).sum * syracuseIter m n ≤ 4 ^ m * n := by
  induction m generalizing n with
  | zero => simp [syracuseVals, syracuseIter_zero]
  | succ m ih =>
    rw [syracuseVals, List.sum_cons, pow_add, syracuseIter_succ, pow_succ']
    have hstep_pos : 1 ≤ syracuseStep n := syracuseStep_pos n
    have hih := ih (syracuseStep n) hstep_pos
    have hmul := syracuseVal_mul_syracuseStep n
    calc
      2 ^ syracuseVal n * 2 ^ (syracuseVals m (syracuseStep n)).sum *
          syracuseIter m (syracuseStep n)
          = 2 ^ syracuseVal n *
              (2 ^ (syracuseVals m (syracuseStep n)).sum * syracuseIter m (syracuseStep n)) := by
            ring
      _ ≤ 2 ^ syracuseVal n * (4 ^ m * syracuseStep n) := Nat.mul_le_mul_left _ hih
      _ = 4 ^ m * (2 ^ syracuseVal n * syracuseStep n) := by ring
      _ = 4 ^ m * (3 * n + 1) := by rw [hmul]
      _ ≤ 4 ^ m * (4 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * 4 ^ m * n := by ring

private theorem collatzIter_pow_two_mul_flln (a m : ℕ) :
    ∀ k ≤ a, collatzIter k (2 ^ a * m) = 2 ^ (a - k) * m := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzIter_succ', ih (by omega)]
    have hsub : a - k = (a - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]
    have hev : (2 * (2 ^ (a - (k + 1)) * m)) % 2 = 0 := Nat.mul_mod_right 2 _
    rw [collatzStep_even hev]
    exact Nat.mul_div_cancel_left _ (by omega)

private theorem collatzIter_within_syracuse_step_flln {x : ℕ} (hodd : x % 2 = 1) :
    ∀ r ≤ syracuseVal x,
      collatzIter (r + 1) x = 2 ^ (syracuseVal x - r) * syracuseStep x := by
  intro r hr
  have h1 : collatzIter 1 x = 2 ^ syracuseVal x * syracuseStep x := by
    rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hodd]
    exact (syracuseVal_mul_syracuseStep x).symm
  rw [collatzIter_add, h1]
  exact collatzIter_pow_two_mul_flln (syracuseVal x) (syracuseStep x) r hr

private theorem syracuseCollatzSteps_succ_right_flln (j m : ℕ) :
    syracuseCollatzSteps (j + 1) m =
      syracuseCollatzSteps j m + (1 + syracuseVal (syracuseIter j m)) := by
  rw [syracuseCollatzSteps_add j 1 m]
  simp [syracuseCollatzSteps]
  omega

/-- Deterministic upper half of the Collatz–Syracuse hitting-time sandwich:
`collatzFirstPassageTime B n ≤ twoVal n + syracuseCollatzSteps (firstPassageTime B (stripTwos n)) (stripTwos n)`. -/
theorem collatzFirstPassageTime_le_add_syracuseCollatzSteps {B : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hr : reachesLe B (stripTwos n)) :
    collatzFirstPassageTime B n ≤
      twoVal n + syracuseCollatzSteps (firstPassageTime B (stripTwos n)) (stripTwos n) := by
  have hcr : collatzReachesLe B n := (collatzReachesLe_iff_reachesLe_stripTwos hn).mpr hr
  unfold collatzFirstPassageTime
  rw [dite_eq_left hcr]
  have hspec : (syracuseIter (firstPassageTime B (stripTwos n)) (stripTwos n) : ℝ) ≤ B := by
    rw [← firstPassageLoc_eq_syracuseIter hr]
    exact firstPassageLoc_le hr
  have heq : collatzIter
      (twoVal n + syracuseCollatzSteps (firstPassageTime B (stripTwos n)) (stripTwos n)) n =
      syracuseIter (firstPassageTime B (stripTwos n)) (stripTwos n) := by
    rw [add_comm, collatzIter_add, collatzIter_twoVal,
      collatzIter_syracuseCollatzSteps (stripTwos_mod_two hn)]
  exact Nat.find_min' hcr (by rw [heq]; exact hspec)

/-- Deterministic lower half of the Collatz–Syracuse hitting-time sandwich:
whenever `1 ≤ firstPassageTime B (stripTwos n)`, every Collatz iterate up through
`twoVal n + syracuseCollatzSteps (m_* - 1) (stripTwos n)` stays strictly above `B`, so
`twoVal n + syracuseCollatzSteps (m_* - 1) (stripTwos n) < collatzFirstPassageTime B n`. -/
theorem add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime {B : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hr : reachesLe B (stripTwos n))
    (hm : 1 ≤ firstPassageTime B (stripTwos n)) :
    twoVal n + syracuseCollatzSteps (firstPassageTime B (stripTwos n) - 1) (stripTwos n) <
      collatzFirstPassageTime B n := by
  set N := stripTwos n
  set a := twoVal n
  set mstar := firstPassageTime B N
  have hN_odd : N % 2 = 1 := stripTwos_mod_two hn
  have hcr : collatzReachesLe B n := (collatzReachesLe_iff_reachesLe_stripTwos hn).mpr hr
  have hmin_syr : ∀ j < mstar, B < (syracuseIter j N : ℝ) := by
    intro j hj
    have hj' : j < Nat.find hr := by
      unfold mstar firstPassageTime at hj
      rwa [dite_eq_left hr] at hj
    exact lt_of_not_ge (Nat.find_min hr hj')
  -- Show `(collatzIter k n : ℝ) > B` for all `k ≤ a + syracuseCollatzSteps (mstar - 1) N`.
  have hall_gt : ∀ k ≤ a + syracuseCollatzSteps (mstar - 1) N, B < (collatzIter k n : ℝ) := by
    intro k hk
    by_cases hka : k ≤ a
    · have hn_eq : n = 2 ^ a * N := (twoVal_mul_stripTwos n).symm
      rw [hn_eq, collatzIter_pow_two_mul_flln a N k hka]
      have hge : N ≤ 2 ^ (a - k) * N := Nat.le_mul_of_pos_left N Nat.one_le_two_pow
      have h0 : B < (N : ℝ) := by simpa [syracuseIter_zero] using hmin_syr 0 (by omega)
      have hgeR : (N : ℝ) ≤ ((2 ^ (a - k) * N : ℕ) : ℝ) := Nat.cast_le.mpr hge
      linarith
    · set t := k - a
      have ht_le : t ≤ syracuseCollatzSteps (mstar - 1) N := by omega
      have hk_eq : k = t + a := by omega
      rw [hk_eq, collatzIter_add, collatzIter_twoVal]
      change B < (collatzIter t N : ℝ)
      by_cases ht_eq : t = syracuseCollatzSteps (mstar - 1) N
      · rw [ht_eq, collatzIter_syracuseCollatzSteps hN_odd]
        exact hmin_syr (mstar - 1) (by omega)
      · have ht_lt : t < syracuseCollatzSteps (mstar - 1) N := by omega
        -- Find the unique Syracuse step `j` with `syracuseCollatzSteps j N ≤ t < syracuseCollatzSteps (j + 1) N`.
        have hstep_pos : ∀ j, syracuseCollatzSteps j N < syracuseCollatzSteps (j + 1) N := by
          intro j; rw [syracuseCollatzSteps_succ_right_flln]; omega
        have hstep_mono : ∀ j₁ j₂, j₁ ≤ j₂ → syracuseCollatzSteps j₁ N ≤ syracuseCollatzSteps j₂ N := by
          intro j₁ j₂ hle
          induction hle with
          | refl => exact le_rfl
          | @step k _ ih => exact le_trans ih (le_of_lt (hstep_pos k))
        have hex : ∃ j, syracuseCollatzSteps j N ≤ t ∧ t < syracuseCollatzSteps (j + 1) N := by
          have hsub : ∀ d, syracuseCollatzSteps d N ≤ t →
              ∃ j, syracuseCollatzSteps j N ≤ t ∧ t < syracuseCollatzSteps (j + 1) N := by
            intro d
            induction hrem : t - syracuseCollatzSteps d N using Nat.strongRecOn generalizing d with
            | ind rem ih =>
              intro hd
              by_cases hlt : t < syracuseCollatzSteps (d + 1) N
              · exact ⟨d, hd, hlt⟩
              · have hge : syracuseCollatzSteps (d + 1) N ≤ t := by omega
                have hgt := hstep_pos d
                exact ih (t - syracuseCollatzSteps (d + 1) N) (by omega) (d + 1) rfl hge
          exact hsub 0 (by simp [syracuseCollatzSteps])
        rcases hex with ⟨j, hj_le, hj_lt⟩
        have hj1_lt : j + 1 < mstar := by
          by_contra hge
          have hle_j : mstar - 1 ≤ j := by omega
          have := hstep_mono (mstar - 1) j hle_j
          omega
        set r := t - syracuseCollatzSteps j N
        have ht_split : t = r + syracuseCollatzSteps j N := by omega
        rw [ht_split, collatzIter_add, collatzIter_syracuseCollatzSteps hN_odd]
        cases hr_eq : r with
        | zero =>
          simpa using hmin_syr j (by omega)
        | succ r' =>
          have hr'_le : r' ≤ syracuseVal (syracuseIter j N) := by
            rw [syracuseCollatzSteps_succ_right_flln] at hj_lt
            omega
          have hj_odd : syracuseIter j N % 2 = 1 := syracuseIter_mod_two hN_odd j
          rw [collatzIter_within_syracuse_step_flln hj_odd r' hr'_le]
          have hge : syracuseStep (syracuseIter j N) ≤
              2 ^ (syracuseVal (syracuseIter j N) - r') * syracuseStep (syracuseIter j N) :=
            Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
          have hnext : B < (syracuseStep (syracuseIter j N) : ℝ) := by
            have := hmin_syr (j + 1) hj1_lt
            rwa [syracuseIter_succ'] at this
          have hgeR : (syracuseStep (syracuseIter j N) : ℝ) ≤
              ((2 ^ (syracuseVal (syracuseIter j N) - r') * syracuseStep (syracuseIter j N) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hge
          linarith
  unfold collatzFirstPassageTime
  rw [dite_eq_left hcr]
  by_contra hle
  have hspec : (collatzIter (Nat.find hcr) n : ℝ) ≤ B := Nat.find_spec hcr
  have hgt := hall_gt (Nat.find hcr) (by omega)
  linarith

private theorem log_four_thirds_eq_flln :
    Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
  rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
    Real.log_pow]
  push_cast; ring

private theorem log_four_thirds_le_third_flln : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  linarith

private theorem syracuseIter_pos_flln {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    1 ≤ syracuseIter m N := by
  cases m with
  | zero => simpa [syracuseIter_zero] using hN
  | succ m =>
    rw [syracuseIter_succ']
    exact syracuseStep_pos _

/-- Unconditional pure lower bound from `2^S * S^m N = 3^m N + syrAffineConst ≥ 3^m N`:
`log N - m log(4/3) - (S_m(N) - 2m) log 2 ≤ log(S^m N)`. -/
theorem syracuse_log_lower_of_pos {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) -
        (((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2 ≤
      Real.log (syracuseIter m N : ℝ) := by
  have haff := syracuseIter_affine_eq m N
  have hge_nat : 3 ^ m * N ≤ 2 ^ (syracuseVals m N).sum * syracuseIter m N := by omega
  have hgeR : (3 : ℝ) ^ m * (N : ℝ) ≤ (2 : ℝ) ^ (syracuseVals m N).sum * (syracuseIter m N : ℝ) := by
    exact_mod_cast hge_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hS_pos : (0 : ℝ) < (syracuseIter m N : ℝ) := Nat.cast_pos.mpr (syracuseIter_pos_flln hN m)
  have hlog := Real.log_le_log (by positivity) hgeR
  rw [Real.log_mul (by positivity) (ne_of_gt hN_pos),
    Real.log_mul (by positivity) (ne_of_gt hS_pos),
    Real.log_pow, Real.log_pow] at hlog
  rw [log_four_thirds_eq_flln]
  linarith

/-- **Two-Line Multiplicative Log-Telescoping (Lemma 1.2)**:
if every iterate `S^j(N)` for `j < T` stays at least `M_min > 0`, then for all `m ≤ T`,
`0 ≤ log(S^m N) - (log N - m log(4/3) - (S_m(N) - 2m) log 2) ≤ m / (3 M_min)`. -/
theorem syracuse_log_telescope {N T : ℕ} (hN : 1 ≤ N) {M_min : ℝ} (hM_pos : 0 < M_min)
    (hM : ∀ j < T, M_min ≤ (syracuseIter j N : ℝ)) :
    ∀ m ≤ T,
      0 ≤ Real.log (syracuseIter m N : ℝ) -
            (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) -
              (((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2) ∧
      Real.log (syracuseIter m N : ℝ) -
            (Real.log (N : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ) -
              (((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2) ≤
        (m : ℝ) / (3 * M_min) := by
  intro m hm
  refine ⟨by linarith [syracuse_log_lower_of_pos hN m], ?_⟩
  induction m with
  | zero =>
    simp [syracuseIter_zero, syracuseVals]
  | succ m ih =>
    have hih := ih (by omega)
    set y : ℕ := syracuseIter m N
    set a : ℕ := syracuseVal y
    have hy_ge : M_min ≤ (y : ℝ) := hM m (by omega)
    have hy_pos : (0 : ℝ) < (y : ℝ) := lt_of_lt_of_le hM_pos hy_ge
    have hstep_pos : (0 : ℝ) < (syracuseStep y : ℝ) := Nat.cast_pos.mpr (syracuseStep_pos y)
    have hstep_eq : (2 : ℝ) ^ a * (syracuseStep y : ℝ) = 3 * (y : ℝ) + 1 := by
      exact_mod_cast syracuseVal_mul_syracuseStep y
    have h3y1 : 3 * (y : ℝ) + 1 = (3 * (y : ℝ)) * (1 + 1 / (3 * (y : ℝ))) := by
      field_simp [ne_of_gt hy_pos]
    have hlog_step :
        Real.log (syracuseStep y : ℝ) - (Real.log (y : ℝ) + Real.log 3 - (a : ℝ) * Real.log 2) ≤
          1 / (3 * M_min) := by
      have hlog_eq := congrArg Real.log hstep_eq
      rw [h3y1, Real.log_mul (by positivity) (ne_of_gt hstep_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (ne_of_gt hy_pos),
        Real.log_pow] at hlog_eq
      have hlog1 : Real.log (1 + 1 / (3 * (y : ℝ))) ≤ 1 / (3 * (y : ℝ)) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (y : ℝ)))
        linarith
      have hinv_le : 1 / (3 * (y : ℝ)) ≤ 1 / (3 * M_min) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hsum_succ : (syracuseVals (m + 1) N).sum = (syracuseVals m N).sum + a := by
      rw [syracuseVals_add m 1 N, List.sum_append]
      simp [syracuseVals, a, y]
    have hiter_succ : syracuseIter (m + 1) N = syracuseStep y := syracuseIter_succ' m N
    rw [hiter_succ, hsum_succ, log_four_thirds_eq_flln]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [add_div]
    rw [log_four_thirds_eq_flln] at hih
    change Real.log (y : ℝ) -
        (Real.log (N : ℝ) - (m : ℝ) * (2 * Real.log 2 - Real.log 3) -
          (((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2) ≤
      (m : ℝ) / (3 * M_min) at hih
    have hident :
        Real.log (syracuseStep y : ℝ) -
            (Real.log (N : ℝ) - ((m : ℝ) + 1) * (2 * Real.log 2 - Real.log 3) -
              (((syracuseVals m N).sum : ℝ) + (a : ℝ) - 2 * ((m : ℝ) + 1)) * Real.log 2) =
          (Real.log (y : ℝ) -
            (Real.log (N : ℝ) - (m : ℝ) * (2 * Real.log 2 - Real.log 3) -
              (((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2)) +
          (Real.log (syracuseStep y : ℝ) -
            (Real.log (y : ℝ) + Real.log 3 - (a : ℝ) * Real.log 2)) := by ring
    linarith only [hident, hih, hlog_step]

/-- **Single-Block One-Shot Log Sandwich (Lemma 1.3)**:
whenever `N ∈ dyadicOdd X`, `16 ≤ X`, `8 * 2 ^ ⌊2n + C √n⌋₊ ≤ X`, and `|S_n(N) - 2n| ≤ C √n`,
`log N' := log(syracuseIter n N)` lies within `[0, log 2]` of
`log N - n log(4/3) - (S_n(N) - 2n) log 2`. -/
theorem syracuse_single_block_log_sandwich {N n X : ℕ} {C : ℝ}
    (hN : N ∈ dyadicOdd X) (_hX16 : 16 ≤ X)
    (hpow : 8 * 2 ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤ X)
    (hdev : |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ)) :
    Real.log (N : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) -
        (((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)) * Real.log 2 ≤
      Real.log (syracuseIter n N : ℝ) ∧
    Real.log (syracuseIter n N : ℝ) ≤
      Real.log (N : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) -
        (((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)) * Real.log 2 + Real.log 2 := by
  have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
  have hN1 : 1 ≤ N := by omega
  refine ⟨syracuse_log_lower_of_pos hN1 n, ?_⟩
  set S : ℕ := (syracuseVals n N).sum
  have hS_le : S ≤ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ :=
    Nat.le_floor (by linarith [(abs_le.mp hdev).2])
  have h2S_le : 8 * 2 ^ S ≤ X :=
    le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hS_le)) hpow
  have h2S_lt_N : 2 ^ S < N := by omega
  have haff := syracuseIter_affine_eq n N
  have hlt_aff := syrAffineConst_lt (syracuseVals n N)
  rw [syracuseVals_length] at hlt_aff
  have hnat_lt : 2 ^ S * syracuseIter n N < 2 * (3 ^ n * N) := by
    have h1 : syrAffineConst (syracuseVals n N) < 3 ^ n * N :=
      lt_trans hlt_aff (Nat.mul_lt_mul_of_pos_left h2S_lt_N (Nat.pow_pos (by decide)))
    dsimp only [S] at h1 ⊢
    omega
  have hR_lt : (2 : ℝ) ^ S * (syracuseIter n N : ℝ) < 2 * ((3 : ℝ) ^ n * (N : ℝ)) := by
    exact_mod_cast hnat_lt
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hS_pos : (0 : ℝ) < (syracuseIter n N : ℝ) := Nat.cast_pos.mpr (syracuseIter_pos_flln hN1 n)
  have hlog := Real.log_lt_log (by positivity) hR_lt
  rw [Real.log_mul (by positivity) (ne_of_gt hS_pos),
    Real.log_mul (by norm_num) (by positivity),
    Real.log_mul (by positivity) (ne_of_gt hN_pos),
    Real.log_pow, Real.log_pow] at hlog
  rw [log_four_thirds_eq_flln]
  dsimp only [S] at hlog
  linarith

end DeterministicToolkit

/-!
## 2. Single-Block Maximal-Deviation Union Bound & Dyadic-to-Prefix Lift
-/

section SingleBlockAndLift

open scoped Classical

/-- **Single-Block Maximal-Deviation Union Bound (Lemma 1.5)**:
for all `n ≥ 1`, `X : ℕ`, and `C ≥ 0`, the dyadic fraction of odd integers in `(X/2, X]`
violating `max_{j ≤ n} |S_j(N) - 2 j| ≤ C √n` is bounded by `n` times the endpoint tail. -/
theorem syr_max_dev_dyadic_count_le {n X : ℕ} (hn : 1 ≤ n) {C : ℝ} (hC : 0 ≤ C) :
    (((dyadicOdd X).filter (fun N =>
        ∃ j ≤ n, C * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)).card : ℝ) /
        ((X : ℝ) / 4) ≤
      2 * (n : ℝ) * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6))) +
      (4 * (n : ℝ) * ((2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1)) / (X : ℝ) := by
  by_cases hX0 : X = 0
  · subst hX0; simp only [Nat.cast_zero, zero_div, div_zero, add_zero]; positivity
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX0)
  have hX4_pos : (0 : ℝ) < (X : ℝ) / 4 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub :
      (dyadicOdd X).filter (fun N =>
        ∃ j ≤ n, C * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) ⊆
      (Finset.Icc 1 n).biUnion (fun j =>
        (dyadicOdd X).filter (fun N =>
          C * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc] at hN ⊢
    rcases hN.2 with ⟨j, hjn, hj_dev⟩
    have hj1 : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      subst hjz
      simp only [syracuseVals, List.sum_nil, Nat.cast_zero, mul_zero, sub_zero, abs_zero] at hj_dev
      have hnn : 0 ≤ C * Real.sqrt (n : ℝ) := by positivity
      linarith
    exact ⟨j, ⟨hj1, hjn⟩, hN.1, hj_dev⟩
  have hcard_nat :
      ((dyadicOdd X).filter (fun N =>
        ∃ j ≤ n, C * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)).card ≤
      ∑ j ∈ Finset.Icc 1 n,
        ((dyadicOdd X).filter (fun N =>
          C * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hcard_R :
      (((dyadicOdd X).filter (fun N =>
        ∃ j ≤ n, C * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)).card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 n,
        (((dyadicOdd X).filter (fun N =>
          C * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)).card : ℝ) := by
    exact_mod_cast hcard_nat
  have hper_j : ∀ j ∈ Finset.Icc 1 n,
      (((dyadicOdd X).filter (fun N =>
        C * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)).card : ℝ) ≤
      ((X : ℝ) / 4) * (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) +
        (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ + 1 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    set Cj : ℝ := C * Real.sqrt ((n : ℝ) / (j : ℝ))
    have hCj_nn : 0 ≤ Cj := by positivity
    have hCj_sqrt : Cj * Real.sqrt (j : ℝ) = C * Real.sqrt (n : ℝ) := by
      dsimp only [Cj]
      rw [mul_assoc, ← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ (ne_of_gt hj_pos)]
    have htail := syr_atypical_sum_count_le (n := j) (X := X) hj1 hCj_nn
    rw [hCj_sqrt] at htail
    have hC_le_Cj : C ^ 2 / 12 ≤ Cj ^ 2 / 12 := by
      dsimp only [Cj]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hratio : (1 : ℝ) ≤ (n : ℝ) / (j : ℝ) := (one_le_div hj_pos).mpr (Nat.cast_le.mpr hjn)
      have hC2_nn : 0 ≤ C ^ 2 := sq_nonneg C
      have hmul : C ^ 2 * 1 ≤ C ^ 2 * ((n : ℝ) / (j : ℝ)) := mul_le_mul_of_nonneg_left hratio hC2_nn
      linarith
    have hexp_le : Real.exp (-(Cj ^ 2 / 12)) ≤ Real.exp (-(C ^ 2 / 12)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hfl_le : ⌊2 * (j : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤
        ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ :=
      Nat.floor_mono (by linarith [show (j : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hjn])
    have h2pow_le : (2 : ℝ) ^ ⌊2 * (j : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ ≤
        (2 : ℝ) ^ ⌊2 * (n : ℝ) + C * Real.sqrt (n : ℝ)⌋₊ :=
      pow_le_pow_right₀ (by norm_num) hfl_le
    have h1 : ((X : ℝ) / 4) *
        (2 * (Real.exp (-(Cj ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) ≤
        ((X : ℝ) / 4) *
        (2 * (Real.exp (-(C ^ 2 / 12)) + Real.exp (-(C * Real.sqrt (n : ℝ) / 6)))) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hX4_pos)
    linarith
  have hsum_le := le_trans hcard_R (Finset.sum_le_sum hper_j)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum_le
  have hdiv := div_le_div_of_nonneg_right hsum_le (le_of_lt hX4_pos)
  refine le_trans hdiv (le_of_eq ?_)
  field_simp [ne_of_gt hX_pos]
  ring

/-- Elementary polynomial-vs-exponential bound: for all `k : ℕ` and `u ≥ 0`,
`u ^ k ≤ (k : ℝ) ^ k * Real.exp u`. -/
private theorem pow_le_pow_mul_exp_flln (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ k ≤ (k : ℝ) ^ k * Real.exp u := by
  cases k with
  | zero =>
    simp [Real.one_le_exp hu]
  | succ k' =>
    set k := k' + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k')
    have hstep : u / (k : ℝ) ≤ Real.exp (u / (k : ℝ)) := by
      have := Real.add_one_le_exp (u / (k : ℝ)); linarith
    have hpow := pow_le_pow_left₀ (by positivity) hstep k
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hk_pos)] at hpow
    exact (div_le_iff₀ (by positivity)).mp hpow |>.trans_eq (mul_comm _ _)

/-- Elementary log-vs-power bound: for all `k : ℕ`, `c > 0`, and `t ≥ 1`,
`(Real.log t) ^ k ≤ ((k : ℝ) / c) ^ k * t ^ c`. -/
private theorem log_pow_le_rpow_flln (k : ℕ) {c t : ℝ} (hc : 0 < c) (ht : 1 ≤ t) :
    (Real.log t) ^ k ≤ ((k : ℝ) / c) ^ k * t ^ c := by
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht
  have h := pow_le_pow_mul_exp_flln k (u := c * Real.log t) (by positivity)
  rw [mul_pow, mul_comm c (Real.log t), ← Real.rpow_def_of_pos ht_pos] at h
  have hc_pow_pos : 0 < c ^ k := by positivity
  have hdiv : (Real.log t) ^ k ≤ ((k : ℝ) ^ k * t ^ c) / c ^ k := by
    rw [le_div_iff₀ hc_pow_pos]
    linarith only [h]
  have hrew : (k : ℝ) ^ k * t ^ c / c ^ k = ((k : ℝ) / c) ^ k * t ^ c := by
    rw [div_pow]; ring
  linarith only [hdiv, hrew]

/-- Elementary `X_0`-free `log^A / X` bound for `X ≥ 2`: for every `A : ℕ` and `M ≥ 0`,
there exists `C > 0` such that `M + √X ≤ C * X / (Real.log X) ^ A` for all `X ≥ 2`. -/
private theorem add_sqrt_le_div_log_pow (A : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      M + Real.sqrt (X : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  set C1 : ℝ := M * ((A : ℝ) / 1) ^ A + ((A : ℝ) / (1 / 2 : ℝ)) ^ A + 1
  refine ⟨C1, by positivity, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX2 : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by linarith)
  have h1 := log_pow_le_rpow_flln A (c := 1) (t := (X : ℝ)) (by norm_num) hX1
  rw [Real.rpow_one] at h1
  have h2 := log_pow_le_rpow_flln A (c := 1 / 2) (t := (X : ℝ)) (by norm_num) hX1
  rw [← Real.sqrt_eq_rpow] at h2
  rw [le_div_iff₀ (by positivity)]
  have hM_mul : M * (Real.log (X : ℝ)) ^ A ≤ M * ((A : ℝ) / 1) ^ A * (X : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 hM; linarith
  have hsq_mul : Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ A ≤
      ((A : ℝ) / (1 / 2 : ℝ)) ^ A * (X : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (X : ℝ))
    have hsq_eq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hX_pos)
    calc
      Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ A
          ≤ Real.sqrt (X : ℝ) * (((A : ℝ) / (1 / 2 : ℝ)) ^ A * Real.sqrt (X : ℝ)) := hm
      _ = ((A : ℝ) / (1 / 2 : ℝ)) ^ A * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
      _ = ((A : ℝ) / (1 / 2 : ℝ)) ^ A * (X : ℝ) := by rw [hsq_eq]
  have hcomb : (M + Real.sqrt (X : ℝ)) * (Real.log (X : ℝ)) ^ A =
      M * (Real.log (X : ℝ)) ^ A + Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ A := by ring
  have hC1_eq : C1 * (X : ℝ) =
      M * ((A : ℝ) / 1) ^ A * (X : ℝ) + ((A : ℝ) / (1 / 2 : ℝ)) ^ A * (X : ℝ) + (X : ℝ) := by
    dsimp only [C1]; ring
  linarith only [hM_mul, hsq_mul, hcomb, hC1_eq, hX_pos]

private theorem sum_inv_two_pow_le_two_flln (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have heq : ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ K ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]
  linarith [show (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ K by positivity]

/-- **Zero-Loss `√X`-Split Dyadic-to-Prefix Superpolynomial Lift**:
if an odd predicate `P` satisfies `|P ∩ dyadicOdd Y| / (Y / 4) ≤ C_d / (Real.log Y)^A` for all
`Y ≥ X₀`, then `|P ∩ [1, X]| ≤ C * X / (Real.log X)^A` for ALL `X ≥ 2`. -/
private theorem prefix_superpoly_of_dyadic_odd {P : ℕ → Prop} (hodd : ∀ N, P N → Odd N)
    {A : ℕ} {C_d : ℝ} (hCd : 0 < C_d) {X₀ : ℕ} (hX₀ : 4 ≤ X₀)
    (hdyad : ∀ Y : ℕ, X₀ ≤ Y →
      (((dyadicOdd Y).filter P).card : ℝ) / ((Y : ℝ) / 4) ≤ C_d / (Real.log (Y : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter P).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C_sm, hCsm_pos, hsm⟩ := add_sqrt_le_div_log_pow A ((X₀ : ℝ) + 1) (by positivity)
  set C_tot : ℝ := C_sm + (2 : ℝ) ^ A * C_d
  refine ⟨C_tot, by positivity, fun X hX => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  set B : ℕ := max X₀ (⌊Real.sqrt (X : ℝ)⌋₊ + 1)
  set K : ℕ := Nat.log 2 X + 1
  -- Cover `(Icc 1 X).filter P` by `Icc 1 B` and the dyadic shells `dyadicOdd (X / 2^k)` with `X / 2^k ≥ B`.
  let goodK : Finset ℕ := (Finset.range K).filter (fun k => B ≤ X / 2 ^ k)
  have hsub :
      (Finset.Icc 1 X).filter P ⊆
        Finset.Icc 1 B ∪ goodK.biUnion (fun k => (dyadicOdd (X / 2 ^ k)).filter P) := by
    intro N hN
    simp only [Finset.mem_filter, Finset.mem_Icc] at hN
    rw [Finset.mem_union]
    by_cases hle : N ≤ B
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hN.1.1, hle⟩)
    · right
      -- Let `k` be the largest index such that `N ≤ X / 2^k` (equivalently `Nat.log 2 (X / N)`).
      have hhex : ∃ k : ℕ, X / 2 ^ (k + 1) < N := by
        refine ⟨K, ?_⟩
        have hlt : X < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
        have hlt1 : X < 2 ^ (K + 1) :=
          lt_trans hlt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self K))
        have hdiv0 : X / 2 ^ (K + 1) = 0 := Nat.div_eq_of_lt hlt1
        omega
      set k := Nat.find hhex
      have hk_lo : X / 2 ^ (k + 1) < N := Nat.find_spec hhex
      have hk_hi : N ≤ X / 2 ^ k := by
        cases hk : k with
        | zero => simpa using hN.1.2
        | succ k' =>
          have hmin := Nat.find_min hhex (by omega : k' < k)
          omega
      have hk_lt_K : k < K := by
        by_contra hge
        have hlt : X < 2 ^ K := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
        have hpow_le : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hdiv0 : X / 2 ^ k = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hlt hpow_le)
        omega
      have hBk : B ≤ X / 2 ^ k := by omega
      refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt_K, hBk⟩, ?_⟩
      simp only [dyadicOdd, Finset.mem_filter, Finset.mem_Ioc]
      have hdiv_half : (X / 2 ^ k) / 2 = X / 2 ^ (k + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hdiv_half]
      exact ⟨⟨⟨hk_lo, hk_hi⟩, hodd N hN.2⟩, hN.2⟩
  have hcard_nat :
      ((Finset.Icc 1 X).filter P).card ≤
        B + ∑ k ∈ goodK, ((dyadicOdd (X / 2 ^ k)).filter P).card := by
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 : (Finset.Icc 1 B).card = B := by rw [Nat.card_Icc]; omega
    have h3 := Finset.card_biUnion_le (s := goodK) (t := fun k => (dyadicOdd (X / 2 ^ k)).filter P)
    omega
  have hcard_R :
      (((Finset.Icc 1 X).filter P).card : ℝ) ≤
        (B : ℝ) + ∑ k ∈ goodK, (((dyadicOdd (X / 2 ^ k)).filter P).card : ℝ) := by
    exact_mod_cast hcard_nat
  -- Bound `(B : ℝ) ≤ (X₀ + 1) + √X ≤ C_sm * X / (log X)^A`.
  have hB_le : (B : ℝ) ≤ C_sm * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hB1 : (B : ℝ) ≤ ((X₀ : ℝ) + 1) + Real.sqrt (X : ℝ) := by
      dsimp only [B]
      have hfl : (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (X : ℝ) :=
        Nat.floor_le (Real.sqrt_nonneg _)
      rcases le_total X₀ (⌊Real.sqrt (X : ℝ)⌋₊ + 1) with hle | hle
      · rw [max_eq_right hle]; push_cast; linarith [show (0 : ℝ) ≤ (X₀ : ℝ) by positivity]
      · rw [max_eq_left hle]; linarith [Real.sqrt_nonneg (X : ℝ)]
    exact le_trans hB1 (hsm X hX)
  -- Bound each dyadic shell `k ∈ goodK`.
  have hshell : ∀ k ∈ goodK,
      (((dyadicOdd (X / 2 ^ k)).filter P).card : ℝ) ≤
        ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
    intro k hk
    have hBk : B ≤ X / 2 ^ k := (Finset.mem_filter.mp hk).2
    set Y := X / 2 ^ k
    have hY_X0 : X₀ ≤ Y := le_trans (le_max_left _ _) hBk
    have hY_sq : Real.sqrt (X : ℝ) ≤ (Y : ℝ) := by
      have h1 : ⌊Real.sqrt (X : ℝ)⌋₊ + 1 ≤ Y := le_trans (le_max_right _ _) hBk
      have h2 := Nat.lt_floor_add_one (Real.sqrt (X : ℝ))
      have h3 : ((⌊Real.sqrt (X : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr h1
      push_cast at h3
      linarith
    have hY_pos : (0 : ℝ) < (Y : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.mpr hX_pos) hY_sq
    have hlogY_ge : Real.log (X : ℝ) / 2 ≤ Real.log (Y : ℝ) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hY_sq
      rw [Real.sqrt_eq_rpow, Real.log_rpow hX_pos] at h
      linarith
    have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
    have hY_le_div : (Y : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ k := by
      have hnat : Y * 2 ^ k ≤ X := Nat.div_mul_le_self X (2 ^ k)
      have hR : (Y : ℝ) * (2 : ℝ) ^ k ≤ (X : ℝ) := by exact_mod_cast hnat
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact hR
    have hd := hdyad Y hY_X0
    have hd_mul : (((dyadicOdd Y).filter P).card : ℝ) ≤
        ((Y : ℝ) / 4) * (C_d / (Real.log (Y : ℝ)) ^ A) :=
      (div_le_iff₀ (by positivity)).mp hd |>.trans_eq (mul_comm _ _)
    have hpow_log : (Real.log (X : ℝ) / 2) ^ A ≤ (Real.log (Y : ℝ)) ^ A :=
      pow_le_pow_left₀ (by positivity) hlogY_ge A
    have hinv_log : C_d / (Real.log (Y : ℝ)) ^ A ≤
        (2 : ℝ) ^ A * C_d / (Real.log (X : ℝ)) ^ A := by
      have h1 : C_d / (Real.log (Y : ℝ)) ^ A ≤ C_d / (Real.log (X : ℝ) / 2) ^ A :=
        div_le_div_of_nonneg_left (le_of_lt hCd) (by positivity) hpow_log
      have hrew : C_d / (Real.log (X : ℝ) / 2) ^ A = (2 : ℝ) ^ A * C_d / (Real.log (X : ℝ)) ^ A := by
        rw [div_pow, div_div_eq_mul_div]; ring
      linarith
    calc
      (((dyadicOdd Y).filter P).card : ℝ)
          ≤ ((Y : ℝ) / 4) * (C_d / (Real.log (Y : ℝ)) ^ A) := hd_mul
      _ ≤ (((X : ℝ) * (1 / 2 : ℝ) ^ k) / 4) * ((2 : ℝ) ^ A * C_d / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul (by linarith) hinv_log (by positivity) (by positivity)
      _ = ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by ring
  have hsum_shells :
      ∑ k ∈ goodK, (((dyadicOdd (X / 2 ^ k)).filter P).card : ℝ) ≤
        (2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    calc
      ∑ k ∈ goodK, (((dyadicOdd (X / 2 ^ k)).filter P).card : ℝ)
          ≤ ∑ k ∈ goodK,
              ((1 / 2 : ℝ) ^ k) * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            Finset.sum_le_sum hshell
      _ = (∑ k ∈ goodK, (1 / 2 : ℝ) ^ k) *
            ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
            rw [← Finset.sum_mul]
      _ ≤ (∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k) *
            ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_right
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity))
              (by positivity)
      _ ≤ 2 * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_right (sum_inv_two_pow_le_two_flln K) (by positivity)
      _ ≤ (2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
            have hrew : 2 * ((2 : ℝ) ^ A * (C_d / 4) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) =
                ((2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A) / 2 := by ring
            have hnn : 0 ≤ (2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
            linarith only [hrew, hnn]
  have hcomb : C_sm * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
      (2 : ℝ) ^ A * C_d * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      C_tot * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    dsimp only [C_tot]; ring
  linarith

/-- Superpolynomial single-block bundle (Corollary 1.6): for any `A : ℕ` and `μ > 0`, for all
sufficiently large `X`, setting `n := ⌊(log X / log 2) / 5⌋₊` and
`C_dev := √(12 (A + 2) log n)` satisfies all scale, power, and maximal-deviation bounds
simultaneously. -/
private theorem single_block_superpoly_bundle (A : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ X_blk : ℕ, 100 ≤ X_blk ∧ ∃ C_blk : ℝ, 0 < C_blk ∧
      ∀ X : ℕ, X_blk ≤ X →
        let L : ℝ := Real.log (X : ℝ) / Real.log 2
        let n : ℕ := ⌊L / 5⌋₊
        let C_dev : ℝ := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ))
        200 ≤ Real.log (X : ℝ) ∧
        16 ≤ n ∧
        0 ≤ C_dev ∧
        Real.log 2 ≤ (1 / 200 : ℝ) * μ * Real.log (X : ℝ) ∧
        C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * μ * Real.log (X : ℝ) ∧
        C_dev * Real.sqrt (n : ℝ) ≤ (1 / 100 : ℝ) * L ∧
        8 * 2 ^ ⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊ ≤ X ∧
        2 * (Real.exp (-(C_dev ^ 2 / 12)) + Real.exp (-(C_dev * Real.sqrt (n : ℝ) / 6))) +
            (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) ≤
          C_blk / (Real.log (X : ℝ)) ^ (A + 1) ∧
        (((dyadicOdd X).filter (fun N =>
            ∃ j ≤ n, C_dev * Real.sqrt (n : ℝ) <
              |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)).card : ℝ) / ((X : ℝ) / 4) ≤
          C_blk / (Real.log (X : ℝ)) ^ (A + 1) := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hlog2_pos : 0 < Real.log 2 := by linarith
  -- Choose threshold on `log X` so `C_dev √n` is tiny relative to `μ * log X` and `L`.
  set K_A : ℝ := 12 * ((A + 2 : ℕ) : ℝ)
  set μ0 : ℝ := min 1 μ
  have hμ0_pos : 0 < μ0 := lt_min zero_lt_one hμ
  -- For `n ≥ 1`, `log n ≤ 4 * n^(1/4)`, so `C_dev * √n ≤ √(4 K_A) * n^(5/8)`, and `(n : ℝ) ≤ (1/3) log X`.
  -- Requiring `(log X)^(3/8) ≥ 2000 * √(4 K_A) / μ0` makes `C_dev * √n ≤ (1/200) μ0 * log X`.
  set M_log : ℝ :=
    max 200
      (max (200 / μ0)
        (max ((2000 * Real.sqrt (4 * K_A) / μ0 + 1) ^ 3)
          ((48 * ((A + 2 : ℕ) : ℝ) + 1) ^ 4)))
  -- Also require `X` large enough for `(log X)^(A+2) ≤ X^(1/20)`.
  set M_pow : ℝ := (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2)
  set X_blk : ℕ := max 100 (max (⌈Real.exp M_log⌉₊ + 1) (⌈M_pow ^ 20⌉₊ + 1))
  -- Constant `C_blk`: `n ≥ (1/4) log X`, so `n^{-(A+1)} ≤ 4^{A+1} (log X)^{-(A+1)}`.
  set C_blk : ℝ := 12 * (4 : ℝ) ^ (A + 1) + 16 * (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2)
  refine ⟨X_blk, le_max_left _ _, C_blk, by positivity, fun X hX => ?_⟩
  intro L n C_dev
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_ge_M : M_log ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp M_log⌉₊ + 1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
    have h2 : Real.exp M_log ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h3 := Real.log_le_log (Real.exp_pos M_log) h2
    rwa [Real.log_exp] at h3
  have hlogX_200 : 200 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_M
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hL_ge : (10 / 7 : ℝ) * Real.log (X : ℝ) ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlog2_pos]; nlinarith
  have hL_le : L ≤ (100 / 69 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [L]; rw [div_le_iff₀ hlog2_pos]; nlinarith
  have hn_le_L5 : (n : ℝ) ≤ L / 5 := Nat.floor_le (by positivity)
  have hn_gt_L5 : L / 5 - 1 < (n : ℝ) := by have := Nat.lt_floor_add_one (L / 5); linarith
  have hn_ge_quarter : Real.log (X : ℝ) / 4 ≤ (n : ℝ) := by linarith
  have hn_le_logX : (n : ℝ) ≤ Real.log (X : ℝ) := by linarith
  have hn16 : 16 ≤ n := by
    have : (16 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hCdev_nn : 0 ≤ C_dev := Real.sqrt_nonneg _
  have hlog2_small : Real.log 2 ≤ (1 / 200 : ℝ) * μ * Real.log (X : ℝ) := by
    have h1 : 200 / μ0 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge_M
    have h2 : 200 ≤ μ0 * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hμ0_pos).mp h1; linarith
    have hμ0_le : μ0 ≤ μ := min_le_right 1 μ
    have h3 : μ0 * Real.log (X : ℝ) ≤ μ * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right hμ0_le (le_of_lt hlogX_pos)
    linarith
  -- Bound `C_dev * √n ≤ (1/200) * μ0 * log X`.
  have hCdev_sqrt_small : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * μ0 * Real.log (X : ℝ) := by
    -- `log n ≤ 4 * n^(1/4)` from `log_pow_le_rpow_flln 1 (c := 1/4)`.
    have hlogn_le : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h := log_pow_le_rpow_flln 1 (c := 1 / 4) (t := (n : ℝ)) (by norm_num) (by linarith)
      norm_num at h
      exact h
    have hprod_sq : (C_dev * Real.sqrt (n : ℝ)) ^ 2 ≤ 4 * K_A * (n : ℝ) ^ ((5 : ℝ) / 4) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hn_pos)]
      have hn_rpow : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) = (n : ℝ) ^ ((5 : ℝ) / 4) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn_pos]; norm_num
      have hK_nn : 0 ≤ K_A := by positivity
      calc
        K_A * Real.log (n : ℝ) * (n : ℝ)
            ≤ K_A * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogn_le hK_nn) (le_of_lt hn_pos)
        _ = 4 * K_A * ((n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ)) := by ring
        _ = 4 * K_A * (n : ℝ) ^ ((5 : ℝ) / 4) := by rw [hn_rpow]
    have hlogX_cube : (2000 * Real.sqrt (4 * K_A) / μ0 + 1) ^ 3 ≤ Real.log (X : ℝ) :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hlogX_ge_M
    have hlogX_38 : 2000 * Real.sqrt (4 * K_A) / μ0 ≤ (Real.log (X : ℝ)) ^ ((3 : ℝ) / 8) := by
      have hbase_nn : 0 ≤ 2000 * Real.sqrt (4 * K_A) / μ0 + 1 := by positivity
      have h13 : 2000 * Real.sqrt (4 * K_A) / μ0 + 1 ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 3) := by
        have h := Real.rpow_le_rpow (by positivity) hlogX_cube (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [← Real.rpow_natCast _ 3, ← Real.rpow_mul hbase_nn, show (3 : ℕ) * ((1 : ℝ) / 3) = 1 by norm_num,
          Real.rpow_one] at h
      have hmon : (Real.log (X : ℝ)) ^ ((1 : ℝ) / 3) ≤ (Real.log (X : ℝ)) ^ ((3 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      linarith
    have hsqrt_le : C_dev * Real.sqrt (n : ℝ) ≤
        Real.sqrt (4 * K_A) * (Real.log (X : ℝ)) ^ ((5 : ℝ) / 8) := by
      have h1 : (C_dev * Real.sqrt (n : ℝ)) ^ 2 ≤
          (Real.sqrt (4 * K_A) * (Real.log (X : ℝ)) ^ ((5 : ℝ) / 8)) ^ 2 := by
        have hrhs : (Real.sqrt (4 * K_A) * (Real.log (X : ℝ)) ^ ((5 : ℝ) / 8)) ^ 2 =
            4 * K_A * (Real.log (X : ℝ)) ^ ((5 : ℝ) / 4) := by
          rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (le_of_lt hlogX_pos)]
          norm_num
        rw [hrhs]
        have hn_rpow_le : (n : ℝ) ^ ((5 : ℝ) / 4) ≤ (Real.log (X : ℝ)) ^ ((5 : ℝ) / 4) :=
          Real.rpow_le_rpow (le_of_lt hn_pos) hn_le_logX (by norm_num)
        exact le_trans hprod_sq (mul_le_mul_of_nonneg_left hn_rpow_le (by positivity))
      have hnn1 : 0 ≤ C_dev * Real.sqrt (n : ℝ) := by positivity
      have hnn2 : 0 ≤ Real.sqrt (4 * K_A) * (Real.log (X : ℝ)) ^ ((5 : ℝ) / 8) := by positivity
      nlinarith only [h1, hnn1, hnn2]
    have hmul := mul_le_mul_of_nonneg_right hlogX_38 (le_of_lt (Real.rpow_pos_of_pos hlogX_pos ((5 : ℝ) / 8)))
    rw [← Real.rpow_add hlogX_pos, show (3 : ℝ) / 8 + 5 / 8 = 1 by norm_num, Real.rpow_one] at hmul
    have h2000 : 2000 * (Real.sqrt (4 * K_A) * (Real.log (X : ℝ)) ^ ((5 : ℝ) / 8)) ≤
        μ0 * Real.log (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hmul (le_of_lt hμ0_pos)
      have hrew : μ0 * (2000 * Real.sqrt (4 * K_A) / μ0 * (Real.log (X : ℝ)) ^ ((5 : ℝ) / 8)) =
          2000 * (Real.sqrt (4 * K_A) * (Real.log (X : ℝ)) ^ ((5 : ℝ) / 8)) := by
        field_simp [ne_of_gt hμ0_pos]
      linarith only [h1, hrew]
    have hassoc : (1 / 200 : ℝ) * μ0 * Real.log (X : ℝ) = (1 / 200 : ℝ) * (μ0 * Real.log (X : ℝ)) := by ring
    have hnn : 0 ≤ μ0 * Real.log (X : ℝ) := by positivity
    linarith only [hsqrt_le, h2000, hassoc, hnn]
  have hCdev_mu : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * μ * Real.log (X : ℝ) := by
    have h1 : μ0 * Real.log (X : ℝ) ≤ μ * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right 1 μ) (le_of_lt hlogX_pos)
    have h2 : (1 / 200 : ℝ) * μ0 * Real.log (X : ℝ) = (1 / 200 : ℝ) * (μ0 * Real.log (X : ℝ)) := by ring
    have h3 : (1 / 200 : ℝ) * μ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (μ * Real.log (X : ℝ)) := by ring
    linarith only [hCdev_sqrt_small, h1, h2, h3]
  have hCdev_L : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 100 : ℝ) * L := by
    have h1 : μ0 * Real.log (X : ℝ) ≤ 1 * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left 1 μ) (le_of_lt hlogX_pos)
    have h2 : (1 / 200 : ℝ) * μ0 * Real.log (X : ℝ) = (1 / 200 : ℝ) * (μ0 * Real.log (X : ℝ)) := by ring
    linarith only [hCdev_sqrt_small, h1, h2, hL_ge, hlogX_pos]
  -- Power bound `8 * 2 ^ ⌊2n + C_dev √n⌋₊ ≤ X` and `2 ^ Smax ≤ X ^ (9 / 20)`.
  set Smax : ℕ := ⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊
  have hSmax_le : (Smax : ℝ) ≤ (9 / 20 : ℝ) * L := by
    have h1 : (Smax : ℝ) ≤ 2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
    linarith
  have h2Smax_le : (2 : ℝ) ^ Smax ≤ (X : ℝ) ^ ((9 : ℝ) / 20) := by
    have hlog : Real.log ((2 : ℝ) ^ Smax) ≤ Real.log ((X : ℝ) ^ ((9 : ℝ) / 20)) := by
      rw [Real.log_pow, Real.log_rpow hX_pos]
      have hL_eq : L * Real.log 2 = Real.log (X : ℝ) := div_mul_cancel₀ _ (ne_of_gt hlog2_pos)
      have h1 := mul_le_mul_of_nonneg_right hSmax_le (le_of_lt hlog2_pos)
      have hrew : (9 / 20 : ℝ) * L * Real.log 2 = (9 / 20 : ℝ) * (L * Real.log 2) := by ring
      linarith only [h1, hrew, hL_eq]
    exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog
  have h8_pow : 8 * 2 ^ Smax ≤ X := by
    have hR : (8 : ℝ) * (2 : ℝ) ^ Smax ≤ (X : ℝ) := by
      have hlog : Real.log ((8 : ℝ) * (X : ℝ) ^ ((9 : ℝ) / 20)) ≤ Real.log (X : ℝ) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)),
          Real.log_rpow hX_pos]
        have hlog8 : Real.log (8 : ℝ) ≤ 7 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8); linarith
        linarith
      have h8x := (Real.log_le_log_iff (by positivity) hX_pos).mp hlog
      linarith
    exact_mod_cast hR
  -- Apply `syr_max_dev_dyadic_count_le` and bound all 3 terms by `C_blk / (log X)^(A+1)`.
  have hmax := syr_max_dev_dyadic_count_le (n := n) (X := X) (by omega) hCdev_nn
  -- Term 1: `exp(-C_dev^2 / 12) = n^{-(A+2)}`.
  have hCdev_sq : C_dev ^ 2 / 12 = ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ) := by
    dsimp only [C_dev]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hexp1 : Real.exp (-(C_dev ^ 2 / 12)) = ((n : ℝ) ^ (A + 2))⁻¹ := by
    rw [hCdev_sq, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
  -- Term 2: `C_dev * √n / 6 ≥ (A + 2) * log n` (so `exp(-C_dev √n / 6) ≤ n^{-(A+2)}`).
  have hCdev_ge1 : 1 ≤ C_dev := by
    dsimp only [C_dev]
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    have h1 : (24 : ℝ) ≤ 12 * ((A + 2 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have hge16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
      have h16_eq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      have hmono := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hge16
      linarith only [h16_eq, hmono, hlog2_lo]
    nlinarith only [h1, h2]
  have hexp2 : Real.exp (-(C_dev * Real.sqrt (n : ℝ) / 6)) ≤ ((n : ℝ) ^ (A + 2))⁻¹ := by
    rw [← hexp1]
    apply Real.exp_le_exp.mpr
    rw [hCdev_sq]
    have hlogn_4 : Real.log (n : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h := log_pow_le_rpow_flln 1 (c := 1 / 4) (t := (n : ℝ)) (by norm_num) (by linarith)
      norm_num at h; exact h
    have hn_4 : (48 * ((A + 2 : ℕ) : ℝ) + 1) ^ 4 ≤ Real.log (X : ℝ) := by
      have hstep1 : (48 * ((A + 2 : ℕ) : ℝ) + 1) ^ 4 ≤ M_log :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact le_trans hstep1 hlogX_ge_M
    have hn_14 : 24 * ((A + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : ((24 * ((A + 2 : ℕ) : ℝ)) : ℝ) ^ 4 ≤ (n : ℝ) := by
        have h4 : (24 * ((A + 2 : ℕ) : ℝ)) ^ 4 * 4 ≤ (48 * ((A + 2 : ℕ) : ℝ) + 1) ^ 4 := by
          have h2 : 24 * ((A + 2 : ℕ) : ℝ) * 2 ≤ 48 * ((A + 2 : ℕ) : ℝ) + 1 := by linarith
          have hp := pow_le_pow_left₀ (by positivity) h2 4
          have hr : (24 * ((A + 2 : ℕ) : ℝ) * 2) ^ 4 = 16 * (24 * ((A + 2 : ℕ) : ℝ)) ^ 4 := by ring
          have hnn : 0 ≤ (24 * ((A + 2 : ℕ) : ℝ)) ^ 4 := by positivity
          linarith only [hp, hr, hnn]
        linarith only [h4, hn_4, hn_ge_quarter]
      have h := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
        show (4 : ℕ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one] at h
    have hsq_eq : (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]; norm_num
    have hmul : 6 * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      calc
        6 * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ)
            ≤ 6 * ((A + 2 : ℕ) : ℝ) * (4 * (n : ℝ) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul_of_nonneg_left hlogn_4 (by positivity)
        _ = (24 * ((A + 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((1 : ℝ) / 4) :=
              mul_le_mul_of_nonneg_right hn_14 (by positivity)
        _ = Real.sqrt (n : ℝ) := hsq_eq
    have hmul2 : Real.sqrt (n : ℝ) ≤ C_dev * Real.sqrt (n : ℝ) := by
      nlinarith only [hCdev_ge1, Real.sqrt_nonneg (n : ℝ)]
    linarith only [hmul, hmul2]
  -- Combine Terms 1 & 2: `2 n * (2 * n^{-(A+2)}) = 4 / n^(A+1) ≤ 4 * 4^{A+1} / (log X)^{A+1}`.
  have h12 :
      2 * (n : ℝ) * (Real.exp (-(C_dev ^ 2 / 12)) + Real.exp (-(C_dev * Real.sqrt (n : ℝ) / 6))) ≤
        12 * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hsum : Real.exp (-(C_dev ^ 2 / 12)) + Real.exp (-(C_dev * Real.sqrt (n : ℝ) / 6)) ≤
        2 * ((n : ℝ) ^ (A + 2))⁻¹ := by linarith only [hexp1, hexp2]
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hsimp : 2 * (n : ℝ) * (2 * ((n : ℝ) ^ (A + 2))⁻¹) = 4 / (n : ℝ) ^ (A + 1) := by
      rw [show A + 2 = (A + 1) + 1 by omega, pow_succ]
      field_simp [ne_of_gt hn_pos]
      ring
    have hn_pow : (Real.log (X : ℝ) / 4) ^ (A + 1) ≤ (n : ℝ) ^ (A + 1) :=
      pow_le_pow_left₀ (by positivity) hn_ge_quarter (A + 1)
    have hdiv : 4 / (n : ℝ) ^ (A + 1) ≤ 4 * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by
      have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) hn_pow
      rw [div_pow, div_div_eq_mul_div] at h1
      exact h1
    have hrew12 : 12 * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) =
        3 * (4 * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1)) := by ring
    have hnn : 0 ≤ 4 * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by positivity
    linarith only [hmul, hsimp, hdiv, hrew12, hnn]
  -- Term 3: `4 n * (2^Smax + 1) / X ≤ 8 * log X * X^(9/20) / X ≤ 16 * (20(A+2)+1)^(A+2) / (log X)^(A+1)`.
  have h3 :
      (4 * (n : ℝ) * ((2 : ℝ) ^ Smax + 1)) / (X : ℝ) ≤
        16 * (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) := by
    have h1_le_pow : (1 : ℝ) ≤ (X : ℝ) ^ ((9 : ℝ) / 20) :=
      Real.one_le_rpow hX1 (by norm_num)
    have hnum : 4 * (n : ℝ) * ((2 : ℝ) ^ Smax + 1) ≤
        8 * Real.log (X : ℝ) * (X : ℝ) ^ ((9 : ℝ) / 20) := by
      have h2 : (2 : ℝ) ^ Smax + 1 ≤ 2 * (X : ℝ) ^ ((9 : ℝ) / 20) := by linarith
      have h3' := mul_le_mul hn_le_logX h2 (by positivity) (le_of_lt hlogX_pos)
      linarith
    -- `(log X)^(A+2) ≤ (20 * (A+2))^(A+2) * X^(1/20)`.
    have hlog_pow := log_pow_le_rpow_flln (A + 2) (c := 1 / 20) (t := (X : ℝ)) (by norm_num) hX1
    have hcoef_le : (((A + 2 : ℕ) : ℝ) / (1 / 20 : ℝ)) ^ (A + 2) ≤
        (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2) := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [show ((A + 2 : ℕ) : ℝ) / (1 / 20 : ℝ) = 20 * ((A + 2 : ℕ) : ℝ) by ring]
    have hX_split : (X : ℝ) ^ ((9 : ℝ) / 20) * (X : ℝ) ^ ((1 : ℝ) / 20) ≤ (X : ℝ) := by
      rw [← Real.rpow_add hX_pos, show (9 : ℝ) / 20 + 1 / 20 = 1 / 2 by norm_num]
      exact le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num : (1 : ℝ) / 2 ≤ 1))
        (le_of_eq (Real.rpow_one (X : ℝ)))
    rw [div_le_div_iff₀ hX_pos (by positivity)]
    have hprod_log : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) = (Real.log (X : ℝ)) ^ (A + 2) := by
      rw [show A + 2 = (A + 1) + 1 by omega, pow_succ']; ring
    calc
      4 * (n : ℝ) * ((2 : ℝ) ^ Smax + 1) * (Real.log (X : ℝ)) ^ (A + 1)
          ≤ (8 * Real.log (X : ℝ) * (X : ℝ) ^ ((9 : ℝ) / 20)) * (Real.log (X : ℝ)) ^ (A + 1) :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 8 * (X : ℝ) ^ ((9 : ℝ) / 20) * (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1)) := by ring
      _ = 8 * (X : ℝ) ^ ((9 : ℝ) / 20) * (Real.log (X : ℝ)) ^ (A + 2) := by rw [hprod_log]
      _ ≤ 8 * (X : ℝ) ^ ((9 : ℝ) / 20) *
            ((20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2) * (X : ℝ) ^ ((1 : ℝ) / 20)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact le_trans hlog_pow (mul_le_mul_of_nonneg_right hcoef_le (by positivity))
      _ = 8 * (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2) *
            ((X : ℝ) ^ ((9 : ℝ) / 20) * (X : ℝ) ^ ((1 : ℝ) / 20)) := by ring
      _ ≤ 8 * (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2) * (X : ℝ) :=
            mul_le_mul_of_nonneg_left hX_split (by positivity)
      _ ≤ 16 * (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2) * (X : ℝ) := by
            have hnn : 0 ≤ (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2) * (X : ℝ) := by positivity
            linarith
  have hsum_blk :
      12 * (4 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) +
        16 * (20 * ((A + 2 : ℕ) : ℝ) + 1) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) =
      C_blk / (Real.log (X : ℝ)) ^ (A + 1) := by
    dsimp only [C_blk]; ring
  have h12_1 :
      2 * (Real.exp (-(C_dev ^ 2 / 12)) + Real.exp (-(C_dev * Real.sqrt (n : ℝ) / 6))) ≤
        2 * (n : ℝ) * (Real.exp (-(C_dev ^ 2 / 12)) + Real.exp (-(C_dev * Real.sqrt (n : ℝ) / 6))) := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnn : 0 ≤ Real.exp (-(C_dev ^ 2 / 12)) + Real.exp (-(C_dev * Real.sqrt (n : ℝ) / 6)) := by
      positivity
    nlinarith only [hn_ge1, hnn]
  have h3_1 :
      (4 * (2 : ℝ) ^ Smax + 4) / (X : ℝ) ≤ (4 * (n : ℝ) * ((2 : ℝ) ^ Smax + 1)) / (X : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hX_pos)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnn : 0 ≤ (2 : ℝ) ^ Smax + 1 := by positivity
    nlinarith only [hn_ge1, hnn]
  exact ⟨hlogX_200, hn16, hCdev_nn, hlog2_small, hCdev_mu, hCdev_L, h8_pow,
    by linarith only [h12_1, h3_1, h12, h3, hsum_blk],
    by linarith only [hmax, h12, h3, hsum_blk]⟩

end SingleBlockAndLift

/-!
## 3. Master Scale-Invariant Prefix-Sum FLLN (`BadSum`, Odd & All `ℕ`)
-/

section MasterPartialSumFLLN

open scoped Classical

/-- Scale-invariant prefix-sum bad event up to horizon `((1 - θ) / log(4/3)) log N`:
`Odd N` and `∃ m ≤ ⌊((1 - θ) / log(4/3)) log N⌋₊` with `|S_m(N) - 2 m| > η log N`. -/
def BadSum (θ η : ℝ) (N : ℕ) : Prop :=
  Odd N ∧ ∃ m ≤ ⌊((1 - θ) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ)⌋₊,
    η * Real.log (N : ℝ) < |((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)|

private theorem badSum_mono_theta {θ₁ θ₂ η : ℝ} (hθ : θ₁ ≤ θ₂) {N : ℕ}
    (h : BadSum θ₂ η N) : BadSum θ₁ η N := by
  rcases h with ⟨hodd, m, hm, hdev⟩
  refine ⟨hodd, m, le_trans hm (Nat.floor_mono ?_), hdev⟩
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := by
    rcases hodd with ⟨k, rfl⟩
    exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * k + 1))
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) (le_of_lt h43_pos)) hlog_nn

/-- **Base Case `θ = 19 / 20` (Lemma 1.7 — Zero Korec Needed)**:
the horizon `((1 - 19/20) / log(4/3)) log N ≤ (1/5) log Y` already lies inside a single block
`n = ⌊(log Y / log 2) / 5⌋₊`. -/
private theorem badSum_base_19_20 {η : ℝ} (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (BadSum (19 / 20 : ℝ) η)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨X_blk, hX_blk100, C_blk, hC_blk_pos, hblk⟩ := single_block_superpoly_bundle A hη
  apply prefix_superpoly_of_dyadic_odd (fun _ h => h.1) hC_blk_pos (X₀ := X_blk) (by omega)
  intro Y hY
  have hY100 : 100 ≤ Y := le_trans hX_blk100 hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
  rcases hblk Y hY with ⟨hlogY200, hn16, hCdev_nn, hlog2_sm, hCdev_eta, _, _, _, htail⟩
  set L : ℝ := Real.log (Y : ℝ) / Real.log 2
  set n : ℕ := ⌊L / 5⌋₊
  set C_dev : ℝ := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ))
  -- Show every `N ∈ dyadicOdd Y` with `BadSum (19/20) η N` satisfies the single-block bad event.
  have hsub :
      (dyadicOdd Y).filter (BadSum (19 / 20 : ℝ) η) ⊆
        (dyadicOdd Y).filter (fun N =>
          ∃ j ≤ n, C_dev * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|) := by
    intro N hN
    simp only [Finset.mem_filter] at hN ⊢
    refine ⟨hN.1, ?_⟩
    have hN_lo : Y / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN.1).1).1
    have hN_hi : N ≤ Y := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN.1).1).2
    have hN_gt_half : (Y : ℝ) / 2 < (N : ℝ) := by
      have : (Y : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : Y < 2 * N)
      linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hlogN_le : Real.log (N : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log hN_pos (Nat.cast_le.mpr hN_hi)
    have hlogN_ge : Real.log (Y : ℝ) / 2 ≤ Real.log (N : ℝ) := by
      have h1 := Real.log_lt_log (by positivity) hN_gt_half
      rw [Real.log_div (ne_of_gt hY_pos) (by norm_num)] at h1
      linarith
    rcases hN.2 with ⟨_, m, hm, hdev⟩
    refine ⟨m, ?_, ?_⟩
    · -- `m ≤ ((1/20) / log(4/3)) log N ≤ (1/5) log Y ≤ (2/7) log Y - 1 < n`.
      have hmR : (m : ℝ) ≤ ((1 - (19 / 20 : ℝ)) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ) :=
        le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
      have hcoef : (1 - (19 / 20 : ℝ)) / Real.log (4 / 3 : ℝ) ≤ 1 / 5 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hm_le_fifth : (m : ℝ) ≤ (1 / 5 : ℝ) * Real.log (Y : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_right hcoef (by linarith : 0 ≤ Real.log (N : ℝ))
        linarith
      have hL_ge : (10 / 7 : ℝ) * Real.log (Y : ℝ) ≤ L := by
        dsimp only [L]; rw [le_div_iff₀ hlog2_pos]; nlinarith
      have hn_gt : L / 5 - 1 < (n : ℝ) := by have := Nat.lt_floor_add_one (L / 5); linarith
      have hm_lt_n : (m : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast le_of_lt hm_lt_n
    · -- `C_dev * √n ≤ (1/200) η log Y < η log N < |S_m - 2m|`.
      have h1 : C_dev * Real.sqrt (n : ℝ) < η * Real.log (N : ℝ) := by
        have : (1 / 200 : ℝ) * η * Real.log (Y : ℝ) < η * (Real.log (Y : ℝ) / 2) := by
          nlinarith
        nlinarith
      linarith
  have hcard_le :
      (((dyadicOdd Y).filter (BadSum (19 / 20 : ℝ) η)).card : ℝ) / ((Y : ℝ) / 4) ≤
        C_blk / (Real.log (Y : ℝ)) ^ (A + 1) := by
    have h1 : (((dyadicOdd Y).filter (BadSum (19 / 20 : ℝ) η)).card : ℝ) ≤
        (((dyadicOdd Y).filter (fun N =>
          ∃ j ≤ n, C_dev * Real.sqrt (n : ℝ) <
            |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans (div_le_div_of_nonneg_right h1 (by positivity)) htail
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (Y : ℝ) := by linarith
  have hpow_le : (Real.log (Y : ℝ)) ^ A ≤ (Real.log (Y : ℝ)) ^ (A + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : 0 < Real.log (Y : ℝ)) A]
  exact le_trans hcard_le (div_le_div_of_nonneg_left (le_of_lt hC_blk_pos) (by positivity) hpow_le)

/-- Deterministic pushforward implication for `BadSum` across one block of length `n = ⌊(log₂ X)/5⌋₊`. -/
private theorem badSum_pushforward_hstep {θ η C_dev : ℝ} {X n N : ℕ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 19 / 20) (hη : 0 < η)
    (hX16 : 16 ≤ X) (hlogX200 : 200 ≤ Real.log (X : ℝ))
    (hn16 : 16 ≤ n) (hCdev_nn : 0 ≤ C_dev)
    (hn_eq : n = ⌊(Real.log (X : ℝ) / Real.log 2) / 5⌋₊)
    (hCdev_mu : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ))
    (h8_pow : 8 * 2 ^ ⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊ ≤ X)
    (hN : N ∈ dyadicOdd X)
    (hBad : BadSum θ η N)
    (hnot_blk : ¬ ∃ j ≤ n, C_dev * Real.sqrt (n : ℝ) <
      |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|)
    (hdev_n : |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ)) :
    BadSum (min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)) η (syracuseIter n N) := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_lo]
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third_flln
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith only [h43_gt]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX200]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  have hL_ge : (10 / 7 : ℝ) * Real.log (X : ℝ) ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlog2_pos]; nlinarith only [hlog2_hi, hlogX_pos]
  have hL_le : L ≤ (100 / 69 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [L]; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hlogX_pos]
  have hn_le_L5 : (n : ℝ) ≤ L / 5 := by rw [hn_eq]; exact Nat.floor_le (by positivity)
  have hn_gt_L5 : L / 5 - 1 < (n : ℝ) := by
    rw [hn_eq]; have := Nat.lt_floor_add_one (L / 5); linarith only [this]
  rcases hBad with ⟨hN_odd, m, hm_le, hdev_m⟩
  set N' := syracuseIter n N
  set θ' : ℝ := min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)
  have hN'_odd : Odd N' := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    dsimp only [N']; rw [hk, syracuseIter_succ', Nat.odd_iff]
    exact syracuseStep_mod_two _
  have hN_lo : X / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
  have hN_hi : N ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).2
  have hN_gt_half : (X : ℝ) / 2 < (N : ℝ) := by
    have : (X : ℝ) < 2 * (N : ℝ) := by exact_mod_cast (by omega : X < 2 * N)
    linarith only [this]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith only [hN_gt_half, hX_pos]
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hN_pos (Nat.cast_le.mpr hN_hi)
  have hlogN_ge : Real.log (X : ℝ) - Real.log 2 < Real.log (N : ℝ) := by
    have h1 := Real.log_lt_log (by positivity) hN_gt_half
    rwa [Real.log_div (ne_of_gt hX_pos) (by norm_num)] at h1
  have hlogN_half : Real.log (X : ℝ) / 2 ≤ Real.log (N : ℝ) := by
    linarith only [hlogN_ge, hlog2_hi, hlogX200]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := by linarith only [hlogN_half, hlogX200]
  have hCdev_eta : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * (η * Real.log (X : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left η θ) (le_of_lt hlogX_pos)
    have hrew : (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (min η θ * Real.log (X : ℝ)) := by ring
    linarith only [hCdev_mu, h1, hrew]
  have hCdev_theta : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * (θ * Real.log (X : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right η θ) (le_of_lt hlogX_pos)
    have hrew : (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (min η θ * Real.log (X : ℝ)) := by ring
    linarith only [hCdev_mu, h1, hrew]
  have hCdev_1 : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
    have h1 : min η θ ≤ 1 := le_trans (min_le_right η θ) (by linarith only [hθ_lt])
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlogX_pos)
    have hrew : (1 / 200 : ℝ) * min η θ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (min η θ * Real.log (X : ℝ)) := by ring
    linarith only [hCdev_mu, h2, hrew]
  have hn_lt_m : n < m := by
    by_contra hle
    have hmn' : m ≤ n := by omega
    have hlt_dev : C_dev * Real.sqrt (n : ℝ) < |((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)| := by
      have h1 := mul_le_mul_of_nonneg_left hlogN_half (le_of_lt hη)
      have hpos : 0 < η * Real.log (X : ℝ) := mul_pos hη hlogX_pos
      linarith only [hdev_m, hCdev_eta, h1, hpos]
    exact hnot_blk ⟨m, hmn', hlt_dev⟩
  set m' : ℕ := m - n
  have hm_eq : n + m' = m := by omega
  have ⟨hlogN'_lo, hlogN'_hi⟩ := syracuse_single_block_log_sandwich hN hX16 h8_pow hdev_n
  have hn_43_ge : (7 / 100 : ℝ) * Real.log (X : ℝ) ≤ (n : ℝ) * Real.log (4 / 3 : ℝ) := by
    have h1 : (2 / 7 : ℝ) * Real.log (X : ℝ) - 1 < (n : ℝ) := by linarith only [hL_ge, hn_gt_L5]
    have h3 := mul_le_mul_of_nonneg_right (le_of_lt h1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h4 := mul_le_mul_of_nonneg_left (le_of_lt h43_gt) (le_of_lt hn_pos)
    linarith only [h3, h4, hlogX200]
  have hn_43_le : (n : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 / 10 : ℝ) * Real.log (X : ℝ) := by
    have h1 : (n : ℝ) ≤ (20 / 69 : ℝ) * Real.log (X : ℝ) := by linarith only [hL_le, hn_le_L5]
    have h2 := mul_le_mul h1 h43_le (le_of_lt h43_pos) (by positivity)
    linarith only [h2, hlogX_pos]
  have hdev_abs_lo : -(C_dev * Real.sqrt (n : ℝ) * Real.log 2) ≤
      (((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hdev_n).1 (le_of_lt hlog2_pos)
    linarith only [h1]
  have hdev_abs_hi : (((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)) * Real.log 2 ≤
      C_dev * Real.sqrt (n : ℝ) * Real.log 2 := by
    have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hdev_n).2 (le_of_lt hlog2_pos)
    linarith only [h1]
  have hC_l2_1 : C_dev * Real.sqrt (n : ℝ) * Real.log 2 ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt hlog2_hi) (mul_nonneg hCdev_nn (Real.sqrt_nonneg (n : ℝ)))
    linarith only [h1, hCdev_1, hlogX200]
  have hlogN'_le_95 : Real.log (N' : ℝ) ≤ (95 / 100 : ℝ) * Real.log (N : ℝ) := by
    have hlog2_le : Real.log 2 ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by linarith only [hlog2_hi, hlogX200]
    linarith only [hlogN'_hi, hdev_abs_lo, hn_43_ge, hC_l2_1, hlog2_le, hlogN_le, hlogN_half]
  have hlogN'_ge_half : Real.log (X : ℝ) / 2 ≤ Real.log (N' : ℝ) := by
    linarith only [hlogN'_lo, hdev_abs_hi, hn_43_le, hC_l2_1, hlogN_ge, hlog2_hi, hlogX200]
  have hlogN'_nn : 0 ≤ Real.log (N' : ℝ) := by linarith only [hlogN'_ge_half, hlogX200]
  have hdev_m' : η * Real.log (N' : ℝ) < |((syracuseVals m' N').sum : ℝ) - 2 * (m' : ℝ)| := by
    have hsum_add : (syracuseVals m N).sum =
        (syracuseVals n N).sum + (syracuseVals m' N').sum := by
      rw [← hm_eq, syracuseVals_add, List.sum_append]
    have hsplit_R : ((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ) =
        (((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)) +
        (((syracuseVals m' N').sum : ℝ) - 2 * (m' : ℝ)) := by
      rw [hsum_add, ← hm_eq]; push_cast; ring
    have htri : |((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)| ≤
        |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| +
        |((syracuseVals m' N').sum : ℝ) - 2 * (m' : ℝ)| := by
      rw [hsplit_R]; exact abs_add_le _ _
    have h1 : η * Real.log (N' : ℝ) ≤ (95 / 100 : ℝ) * (η * Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlogN'_le_95 (le_of_lt hη); linarith only [this]
    have h2 : η * Real.log (X : ℝ) ≤ 2 * (η * Real.log (N : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlogN_half (le_of_lt hη); linarith only [this]
    have hnn : 0 ≤ η * Real.log (N : ℝ) := mul_nonneg (le_of_lt hη) hlogN_nn
    linarith only [hdev_m, hdev_n, htri, h1, h2, hCdev_eta, hnn]
  have hm'_le : m' ≤ ⌊((1 - θ') / Real.log (4 / 3 : ℝ)) * Real.log (N' : ℝ)⌋₊ := by
    apply Nat.le_floor
    have h1mt_nn : 0 ≤ 1 - θ := by linarith only [hθ_lt]
    have h1mt_le1 : 1 - θ ≤ 1 := by linarith only [hθ_pos]
    have hmR : (m : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - θ) * Real.log (N : ℝ) := by
      have h1 : (m : ℝ) ≤ ((1 - θ) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ) :=
        le_trans (Nat.cast_le.mpr hm_le) (Nat.floor_le (mul_nonneg (div_nonneg h1mt_nn (le_of_lt h43_pos)) hlogN_nn))
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h43_pos)
      have hrew : ((1 - θ) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ) * Real.log (4 / 3 : ℝ) =
          (1 - θ) * Real.log (N : ℝ) := by field_simp [ne_of_gt h43_pos]
      linarith only [h2, hrew]
    have hlogN_ub : Real.log (N : ℝ) ≤
        Real.log (N' : ℝ) + (n : ℝ) * Real.log (4 / 3 : ℝ) + C_dev * Real.sqrt (n : ℝ) * Real.log 2 := by
      linarith only [hlogN'_lo, hdev_abs_hi]
    have hm'R : (m' : ℝ) = (m : ℝ) - (n : ℝ) := by
      have : (n : ℝ) + (m' : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
      linarith only [this]
    have hmul_ub := mul_le_mul_of_nonneg_left hlogN_ub h1mt_nn
    have hθ'_le : θ' ≤ (105 / 100 : ℝ) * θ := min_le_right _ _
    have hn43_N' : (7 / 100 : ℝ) * Real.log (N' : ℝ) ≤ (n : ℝ) * Real.log (4 / 3 : ℝ) := by
      linarith only [hn_43_ge, hlogN'_le_95, hlogN_le, hlogN_nn]
    have hC_N' : (1 - θ) * (C_dev * Real.sqrt (n : ℝ) * Real.log 2) ≤
        (1 / 100 : ℝ) * (θ * Real.log (N' : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left (le_of_lt hlog2_hi) (mul_nonneg hCdev_nn (Real.sqrt_nonneg (n : ℝ)))
      have hb := mul_le_mul_of_nonneg_left hlogN'_ge_half (le_of_lt hθ_pos)
      have hnn : 0 ≤ θ * Real.log (X : ℝ) := mul_nonneg (le_of_lt hθ_pos) (le_of_lt hlogX_pos)
      have h1 : C_dev * Real.sqrt (n : ℝ) * Real.log 2 ≤ (1 / 100 : ℝ) * (θ * Real.log (N' : ℝ)) := by
        linarith only [ha, hCdev_theta, hb, hnn]
      have h2 := mul_le_mul_of_nonneg_right h1mt_le1
        (mul_nonneg (mul_nonneg hCdev_nn (Real.sqrt_nonneg (n : ℝ))) (le_of_lt hlog2_pos))
      linarith only [h1, h2]
    have h1 : (m' : ℝ) * Real.log (4 / 3 : ℝ) ≤
        (1 - θ) * Real.log (N' : ℝ) - θ * ((n : ℝ) * Real.log (4 / 3 : ℝ)) +
        (1 - θ) * (C_dev * Real.sqrt (n : ℝ) * Real.log 2) := by
      have hdist : (1 - θ) * (Real.log (N' : ℝ) + (n : ℝ) * Real.log (4 / 3 : ℝ) +
          C_dev * Real.sqrt (n : ℝ) * Real.log 2) - (n : ℝ) * Real.log (4 / 3 : ℝ) =
        (1 - θ) * Real.log (N' : ℝ) - θ * ((n : ℝ) * Real.log (4 / 3 : ℝ)) +
          (1 - θ) * (C_dev * Real.sqrt (n : ℝ) * Real.log 2) := by ring
      have hm'mul : (m' : ℝ) * Real.log (4 / 3 : ℝ) =
          (m : ℝ) * Real.log (4 / 3 : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) := by rw [hm'R]; ring
      linarith only [hm'mul, hmR, hmul_ub, hdist]
    have h2 : θ * ((7 / 100 : ℝ) * Real.log (N' : ℝ)) ≤ θ * ((n : ℝ) * Real.log (4 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hn43_N' (le_of_lt hθ_pos)
    have h3 : θ' * Real.log (N' : ℝ) ≤ ((105 / 100 : ℝ) * θ) * Real.log (N' : ℝ) :=
      mul_le_mul_of_nonneg_right hθ'_le hlogN'_nn
    have hrew1 : (1 - θ) * Real.log (N' : ℝ) - θ * ((7 / 100 : ℝ) * Real.log (N' : ℝ)) +
        (1 / 100 : ℝ) * (θ * Real.log (N' : ℝ)) =
        Real.log (N' : ℝ) - ((105 / 100 : ℝ) * θ) * Real.log (N' : ℝ) -
          (1 / 100 : ℝ) * (θ * Real.log (N' : ℝ)) := by ring
    have hrew2 : (1 - θ') * Real.log (N' : ℝ) = Real.log (N' : ℝ) - θ' * Real.log (N' : ℝ) := by ring
    have hnn : 0 ≤ θ * Real.log (N' : ℝ) := mul_nonneg (le_of_lt hθ_pos) hlogN'_nn
    have hprod_le : (m' : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - θ') * Real.log (N' : ℝ) := by
      linarith only [h1, h2, hC_N', h3, hrew1, hrew2, hnn]
    rw [div_mul_eq_mul_div, le_div_iff₀ h43_pos]
    exact hprod_le
  exact ⟨hN'_odd, m', hm'_le, hdev_m'⟩

private theorem badSum_pushforward_term5 {θ' η C_IH C_dev : ℝ} {A n m_mix X : ℕ}
    (hCIH_pos : 0 < C_IH) (hCdev_nn : 0 ≤ C_dev) (hX_pos : (0 : ℝ) < (X : ℝ))
    (hlogX200 : 200 ≤ Real.log (X : ℝ)) (hn16 : 16 ≤ n) (hm1 : 1 ≤ m_mix)
    (hm_le : (m_mix : ℝ) ≤ Real.log (X : ℝ))
    (hn_le_L5 : (n : ℝ) ≤ (Real.log (X : ℝ) / Real.log 2) / 5)
    (hCdev_1 : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * Real.log (X : ℝ))
    (hIH_bound : ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter (BadSum θ' η)).card : ℝ) ≤
        C_IH * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6)) :
    (16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * ((m_mix : ℝ) ^ (A + 2)) / Real.sqrt (n : ℝ)) *
      ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
          (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ)),
        ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
            (fun M : ℕ => BadSum θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
              (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
      (24 * ((2 : ℝ) ^ (2 * A + 7) * C_IH)) / (Real.log (X : ℝ)) ^ (A + 1) := by
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_lo]
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third_flln
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX200]
  have hm_pos : (0 : ℝ) < (m_mix : ℝ) := Nat.cast_pos.mpr hm1
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  have hL_le : L ≤ (100 / 69 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [L]; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hlogX_pos]
  set Smax : ℕ := ⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊
  set goodS : Finset ℕ :=
    (Finset.range (Smax + 1)).filter
      (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ))
  have hterm5_per_S : ∀ S ∈ goodS,
      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
          (fun M : ℕ => BadSum θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
        ((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
    intro S hS
    have hS_dev : |(S : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ) :=
      (Finset.mem_filter.mp hS).2
    set YS : ℝ := targetScale n S X
    have hYS_pos : 0 < YS := by unfold YS targetScale; positivity
    have hlogYS_eq : Real.log YS =
        Real.log (X : ℝ) - (n : ℝ) * Real.log (4 / 3 : ℝ) -
          ((S : ℝ) - 2 * (n : ℝ)) * Real.log 2 := by
      unfold YS targetScale
      rw [Real.log_mul (by positivity) (ne_of_gt hX_pos),
        Real.log_div (by positivity) (by positivity),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        Real.log_pow, Real.log_pow, log_four_thirds_eq_flln]
      ring
    have hn_43_le : (n : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 / 10 : ℝ) * Real.log (X : ℝ) := by
      have h1 : (n : ℝ) ≤ (20 / 69 : ℝ) * Real.log (X : ℝ) := by linarith only [hn_le_L5, hL_le]
      have h2 := mul_le_mul h1 h43_le (by linarith only [h43_gt]) (by positivity)
      linarith only [h2, hlogX_pos]
    have hlogYS_ge : Real.log (X : ℝ) / 2 ≤ Real.log YS := by
      have hS_ub : ((S : ℝ) - 2 * (n : ℝ)) * Real.log 2 ≤ C_dev * Real.sqrt (n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (abs_le.mp hS_dev).2 (le_of_lt hlog2_pos)
      have hC_l2 : C_dev * Real.sqrt (n : ℝ) * Real.log 2 ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt hlog2_hi)
          (mul_nonneg hCdev_nn (Real.sqrt_nonneg (n : ℝ)))
        linarith only [h1, hCdev_1, hlogX_pos]
      linarith only [hlogYS_eq, hn_43_le, hS_ub, hC_l2, hlogX_pos]
    have hYS_ge4 : 4 ≤ YS := by
      have hlog4 : Real.log (4 : ℝ) ≤ Real.log YS := by
        have h1 : Real.log (4 : ℝ) ≤ 3 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith only [this]
        linarith only [h1, hlogYS_ge, hlogX200]
      exact (Real.log_le_log_iff (by norm_num) hYS_pos).mp hlog4
    set Ynat : ℕ := ⌊2 * YS⌋₊
    have hYnat_ge_YS : YS ≤ (Ynat : ℝ) := by
      have h := Nat.lt_floor_add_one (2 * YS); linarith only [h, hYS_ge4]
    have hYnat_le_2YS : (Ynat : ℝ) ≤ 2 * YS := Nat.floor_le (by positivity)
    have hYnat2 : 2 ≤ Ynat := by
      have : (2 : ℝ) ≤ (Ynat : ℝ) := by linarith only [hYnat_ge_YS, hYS_ge4]
      exact_mod_cast this
    have hsubM :
        (Finset.range (Ynat + 1)).filter
          (fun M : ℕ => BadSum θ' η M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS) ⊆
        (Finset.Icc 1 Ynat).filter (BadSum θ' η) := by
      intro M hM
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hM ⊢
      have hM1 : 1 ≤ M := by
        have : (1 : ℝ) < (M : ℝ) := by linarith only [hM.2.2.1, hYS_ge4]
        exact_mod_cast le_of_lt this
      exact ⟨⟨hM1, by omega⟩, hM.2.1⟩
    have hcard_le :
        (((Finset.range (Ynat + 1)).filter
            (fun M : ℕ => BadSum θ' η M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) ≤
          C_IH * (Ynat : ℝ) / (Real.log (Ynat : ℝ)) ^ (2 * A + 6) := by
      have h1 : (((Finset.range (Ynat + 1)).filter
            (fun M : ℕ => BadSum θ' η M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) ≤
          (((Finset.Icc 1 Ynat).filter (BadSum θ' η)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubM
      exact le_trans h1 (hIH_bound Ynat hYnat2)
    have hlogYnat_ge : Real.log (X : ℝ) / 2 ≤ Real.log (Ynat : ℝ) :=
      le_trans hlogYS_ge (Real.log_le_log hYS_pos hYnat_ge_YS)
    have hpow_Ynat : (Real.log (X : ℝ) / 2) ^ (2 * A + 6) ≤ (Real.log (Ynat : ℝ)) ^ (2 * A + 6) :=
      pow_le_pow_left₀ (by positivity) hlogYnat_ge (2 * A + 6)
    have hYnat_div : (Ynat : ℝ) / YS ≤ 2 := (div_le_iff₀ hYS_pos).mpr hYnat_le_2YS
    calc
      ((((Finset.range (Ynat + 1)).filter
            (fun M : ℕ => BadSum θ' η M ∧ YS / 2 < (M : ℝ) ∧ (M : ℝ) ≤ 2 * YS)).card : ℝ) / YS)
          ≤ (C_IH * (Ynat : ℝ) / (Real.log (Ynat : ℝ)) ^ (2 * A + 6)) / YS :=
            div_le_div_of_nonneg_right hcard_le (le_of_lt hYS_pos)
      _ = C_IH * ((Ynat : ℝ) / YS) / (Real.log (Ynat : ℝ)) ^ (2 * A + 6) := by ring
      _ ≤ (C_IH * 2) / (Real.log (Ynat : ℝ)) ^ (2 * A + 6) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYnat_div (le_of_lt hCIH_pos))
              (by positivity)
      _ ≤ (C_IH * 2) / (Real.log (X : ℝ) / 2) ^ (2 * A + 6) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_Ynat
      _ = ((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6) := by
            rw [div_pow, div_div_eq_mul_div, show 2 * A + 7 = (2 * A + 6) + 1 by omega, pow_succ]
            ring
  have hsum_S :
      ∑ S ∈ goodS,
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => BadSum θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
        (goodS.card : ℝ) * (((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6)) := by
    refine le_trans (Finset.sum_le_sum hterm5_per_S) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hgoodS_le : (goodS.card : ℝ) ≤ Real.log (X : ℝ) := by
    have hcard_nat : goodS.card ≤ Smax + 1 := by
      simpa using Finset.card_le_card (Finset.filter_subset _ (Finset.range (Smax + 1)))
    have hcard_R : (goodS.card : ℝ) ≤ (Smax : ℝ) + 1 := by exact_mod_cast hcard_nat
    have hSmax_le : (Smax : ℝ) ≤ 2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ) :=
      Nat.floor_le (by positivity)
    linarith only [hcard_R, hSmax_le, hn_le_L5, hL_le, hCdev_1, hlogX200]
  have hpref_le :
      16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * ((m_mix : ℝ) ^ (A + 2)) / Real.sqrt (n : ℝ) ≤
        24 * (Real.log (X : ℝ)) ^ (A + 4) := by
    have hrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      have hsq : (Real.sqrt 2) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [hsq, Real.sqrt_nonneg 2]
    have hsq_n : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    have hm_pow : (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) ≤ (Real.log (X : ℝ)) ^ (A + 4) := by
      have heq : (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) = (m_mix : ℝ) ^ (A + 4) := by
        rw [← pow_add]; congr 1; omega
      rw [heq]
      exact pow_le_pow_left₀ (le_of_lt hm_pos) hm_le (A + 4)
    have hnum : 16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) ≤
        24 * (Real.log (X : ℝ)) ^ (A + 4) := by
      have h16 : 16 * Real.sqrt 2 ≤ 24 := by linarith only [hrt2]
      have h1 := mul_le_mul h16 hm_pow (by positivity) (by norm_num)
      have hrew : 16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) =
          (16 * Real.sqrt 2) * ((m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2)) := by ring
      linarith only [h1, hrew]
    exact le_trans (div_le_self (by positivity) hsq_n) hnum
  have hcomb_S :
      (24 * (Real.log (X : ℝ)) ^ (A + 4)) *
          (Real.log (X : ℝ) * (((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6))) =
        (24 * ((2 : ℝ) ^ (2 * A + 7) * C_IH)) / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hexp : (Real.log (X : ℝ)) ^ (2 * A + 6) =
        (Real.log (X : ℝ)) ^ (A + 4) * Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [hexp]
    field_simp [ne_of_gt hlogX_pos]
  have hsum_nn : 0 ≤ ∑ S ∈ goodS,
      ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
          (fun M : ℕ => BadSum θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
            (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) :=
    Finset.sum_nonneg fun S _ => div_nonneg (Nat.cast_nonneg _) (by unfold targetScale; positivity)
  calc
    (16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * (m_mix : ℝ) ^ (A + 2) / Real.sqrt (n : ℝ)) *
        ∑ S ∈ goodS,
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => BadSum θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X)
        ≤ (24 * (Real.log (X : ℝ)) ^ (A + 4)) *
            (Real.log (X : ℝ) * (((2 : ℝ) ^ (2 * A + 7) * C_IH) / (Real.log (X : ℝ)) ^ (2 * A + 6))) :=
          mul_le_mul hpref_le
            (le_trans hsum_S (mul_le_mul_of_nonneg_right hgoodS_le (by positivity)))
            hsum_nn (by positivity)
    _ = (24 * ((2 : ℝ) ^ (2 * A + 7) * C_IH)) / (Real.log (X : ℝ)) ^ (A + 1) := hcomb_S

/-- **Single-Block Weak-`L²` Pushforward Step (Lemma 1.8)**:
given superpolynomial savings for `BadSum (min (19/20) ((105/100) θ)) η` at exponent `2 A + 6`,
deduce superpolynomial savings for `BadSum θ η` at exponent `A` (preserving `η`!). -/
private theorem badSum_pushforward_step {θ η : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 19 / 20)
    (hη : 0 < η) (A : ℕ)
    (hIH : ∃ C_IH : ℝ, 0 < C_IH ∧ ∀ Y : ℕ, 2 ≤ Y →
      (((Finset.Icc 1 Y).filter (BadSum (min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)) η)).card : ℝ) ≤
        C_IH * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * A + 6)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (BadSum θ η)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  set θ' : ℝ := min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)
  rcases hIH with ⟨C_IH, hCIH_pos, hIH_bound⟩
  obtain ⟨C_tot, hCtot_pos, hosc_tot⟩ := sum_osc3_syrSumWeight_superpoly (A + 2)
  set μ : ℝ := min η θ
  have hμ_pos : 0 < μ := lt_min hη hθ_pos
  obtain ⟨X_blk, hX_blk100, C_blk, hC_blk_pos, hblk⟩ := single_block_superpoly_bundle A hμ_pos
  have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069
  have hlog2_hi : Real.log 2 < (7 / 10 : ℝ) := log_two_lt_070
  have hlog2_pos : 0 < Real.log 2 := by linarith only [hlog2_lo]
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third_flln
  -- Dyadic constant `C_d` covering all 6 terms (`E_blk` + 5 terms of `syr_pushforward_dyadic_weakL2_bound`).
  set C_osc : ℝ := (2 * C_tot + 4) * (32 : ℝ) ^ (A + 2)
  set C_bulk : ℝ := 24 * ((2 : ℝ) ^ (2 * A + 7) * C_IH)
  set C_d : ℝ := 2 * C_blk + C_osc + C_bulk
  apply prefix_superpoly_of_dyadic_odd (fun _ h => h.1) (by positivity : 0 < C_d)
    (X₀ := X_blk) (by omega)
  intro X hX
  have hX100 : 100 ≤ X := le_trans hX_blk100 hX
  have hX16 : 16 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hblk X hX with
    ⟨hlogX200, hn16, hCdev_nn, hlog2_sm, hCdev_mu, hCdev_L, h8_pow, hweak_12, hblk_tail⟩
  set L : ℝ := Real.log (X : ℝ) / Real.log 2
  set n : ℕ := ⌊L / 5⌋₊
  set C_dev : ℝ := Real.sqrt (12 * ((A + 2 : ℕ) : ℝ) * Real.log (n : ℝ))
  set m_mix : ℕ := n / 4
  have hm1 : 1 ≤ m_mix := by dsimp only [m_mix]; omega
  have h2mn : 2 * m_mix ≤ n := by dsimp only [m_mix]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX200]
  have hL_ge : (10 / 7 : ℝ) * Real.log (X : ℝ) ≤ L := by
    dsimp only [L]; rw [le_div_iff₀ hlog2_pos]; nlinarith only [hlog2_hi, hlogX_pos]
  have hL_le : L ≤ (100 / 69 : ℝ) * Real.log (X : ℝ) := by
    dsimp only [L]; rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hlogX_pos]
  have hn_le_L5 : (n : ℝ) ≤ L / 5 := Nat.floor_le (by positivity)
  have hn_gt_L5 : L / 5 - 1 < (n : ℝ) := by have := Nat.lt_floor_add_one (L / 5); linarith only [this]
  have hn_ge_quarter : Real.log (X : ℝ) / 4 ≤ (n : ℝ) := by linarith only [hL_ge, hn_gt_L5, hlogX200]
  have hn_le_logX : (n : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hL_le, hn_le_L5, hlogX200]
  have hm_ge : Real.log (X : ℝ) / 32 ≤ (m_mix : ℝ) := by
    have hnat : n ≤ 4 * m_mix + 3 := by dsimp only [m_mix]; omega
    have hR : (n : ℝ) ≤ 4 * (m_mix : ℝ) + 3 := by exact_mod_cast hnat
    linarith only [hR, hn_ge_quarter, hlogX200]
  have hm_le : (m_mix : ℝ) ≤ Real.log (X : ℝ) := by
    have : (m_mix : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    linarith only [this, hn_le_logX]
  have hm_pos : (0 : ℝ) < (m_mix : ℝ) := Nat.cast_pos.mpr hm1
  set Λ : ℝ := (m_mix : ℝ) ^ (A + 2)
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ (by exact_mod_cast hm1)
  -- Split `BadSum θ η` into `E_blk` and `E_in := BadSum θ η ∧ ¬ E_blk`.
  let E_blk : ℕ → Prop := fun N =>
    ∃ j ≤ n, C_dev * Real.sqrt (n : ℝ) < |((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)|
  let E_in : ℕ → Prop := fun N => BadSum θ η N ∧ ¬ E_blk N
  have hsplit_card :
      (((dyadicOdd X).filter (BadSum θ η)).card : ℝ) / ((X : ℝ) / 4) ≤
        (((dyadicOdd X).filter E_blk).card : ℝ) / ((X : ℝ) / 4) +
        (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : (dyadicOdd X).filter (BadSum θ η) ⊆
        (dyadicOdd X).filter E_blk ∪ (dyadicOdd X).filter E_in := by
      intro N hN
      simp only [Finset.mem_filter, Finset.mem_union] at hN ⊢
      by_cases hb : E_blk N
      · exact Or.inl ⟨hN.1, hb⟩
      · exact Or.inr ⟨hN.1, hN.2, hb⟩
    have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast hnat
  have hstep : ∀ N ∈ dyadicOdd X, E_in N →
      |((syracuseVals n N).sum : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ) →
      BadSum θ' η (syracuseIter n N) :=
    fun N hN ⟨hBad, hnot⟩ hdev_n =>
      badSum_pushforward_hstep hθ_pos hθ_lt hη hX16 hlogX200 hn16 hCdev_nn rfl hCdev_mu h8_pow
        hN hBad hnot hdev_n
  -- Apply `syr_pushforward_dyadic_weakL2_bound` to `E_in → E_out := BadSum θ' η`.
  set Smax : ℕ := ⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊
  have hosc_bound := hosc_tot m_mix n (Smax + 1) hm1 (by omega)
  have hweak := syr_pushforward_dyadic_weakL2_bound (E_in := E_in) (E_out := BadSum θ' η)
    hm1 h2mn hCdev_nn hX16 hΛ1 h8_pow hstep hosc_bound
  -- Term 3 (`2 * η_osc`) and Term 4 (`4 * m_mix / Λ`), bounded by `C_osc / (log X)^(A+1)`.
  have hlogX_ge1 : (1 : ℝ) ≤ Real.log (X : ℝ) := by linarith only [hlogX200]
  have hpow_log_mono : (Real.log (X : ℝ)) ^ (A + 1) ≤ (Real.log (X : ℝ)) ^ (A + 2) :=
    pow_le_pow_right₀ hlogX_ge1 (by omega)
  have hweak_34 :
      2 * (C_tot * (m_mix : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) + 4 * (m_mix : ℝ) / Λ ≤
        C_osc / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hm_pow2 : (Real.log (X : ℝ) / 32) ^ (A + 2) ≤ (m_mix : ℝ) ^ (A + 2) :=
      pow_le_pow_left₀ (by positivity) hm_ge (A + 2)
    have hm_pow1 : (Real.log (X : ℝ) / 32) ^ (A + 1) ≤ (m_mix : ℝ) ^ (A + 1) :=
      pow_le_pow_left₀ (by positivity) hm_ge (A + 1)
    have hterm3 : 2 * (C_tot * (m_mix : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) ≤
        2 * C_tot * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast, ← div_eq_mul_inv]
      have h1 : 2 * (C_tot / (m_mix : ℝ) ^ (A + 2)) = (2 * C_tot) / (m_mix : ℝ) ^ (A + 2) := by ring
      rw [h1]
      have h2 : (2 * C_tot) / (m_mix : ℝ) ^ (A + 2) ≤
          (2 * C_tot) / (Real.log (X : ℝ) / 32) ^ (A + 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hm_pow2
      have hrew : (2 * C_tot) / (Real.log (X : ℝ) / 32) ^ (A + 2) =
          2 * C_tot * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 2) := by
        rw [div_pow, div_div_eq_mul_div]
      rw [hrew] at h2
      exact le_trans h2 (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log_mono)
    have hterm4 : 4 * (m_mix : ℝ) / Λ ≤ 4 * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) := by
      have hrew : 4 * (m_mix : ℝ) / Λ = 4 / (m_mix : ℝ) ^ (A + 1) := by
        dsimp only [Λ]; rw [show A + 2 = (A + 1) + 1 by omega, pow_succ]
        field_simp [ne_of_gt hm_pos]
      rw [hrew]
      have h1 : 4 / (m_mix : ℝ) ^ (A + 1) ≤ 4 / (Real.log (X : ℝ) / 32) ^ (A + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_pow1
      have hrew2 : 4 / (Real.log (X : ℝ) / 32) ^ (A + 1) =
          4 * (32 : ℝ) ^ (A + 1) / (Real.log (X : ℝ)) ^ (A + 1) := by
        rw [div_pow, div_div_eq_mul_div]
      rw [hrew2] at h1
      have h32_mono : (32 : ℝ) ^ (A + 1) ≤ (32 : ℝ) ^ (A + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h32_mono (by norm_num : (0 : ℝ) ≤ 4))
        (by positivity : 0 ≤ (Real.log (X : ℝ)) ^ (A + 1))
      exact le_trans h1 h2
    have hsum_osc :
        2 * C_tot * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) +
          4 * (32 : ℝ) ^ (A + 2) / (Real.log (X : ℝ)) ^ (A + 1) =
        C_osc / (Real.log (X : ℝ)) ^ (A + 1) := by
      dsimp only [C_osc]; ring
    linarith only [hterm3, hterm4, hsum_osc]
  -- Term 5 (weak-`L²` bulk sum over `goodS`), bounded by `C_bulk / (log X)^(A+1)`.
  have hCdev_1 : C_dev * Real.sqrt (n : ℝ) ≤ (1 / 200 : ℝ) * Real.log (X : ℝ) := by
    have h1 : μ ≤ 1 := le_trans (min_le_right η θ) (by linarith only [hθ_lt])
    have h2 : μ * Real.log (X : ℝ) ≤ 1 * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hlogX_pos)
    have hrew : (1 / 200 : ℝ) * μ * Real.log (X : ℝ) = (1 / 200 : ℝ) * (μ * Real.log (X : ℝ)) := by ring
    linarith only [hCdev_mu, h2, hrew]
  have hweak_5 :
      (16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ)) *
        ∑ S ∈ (Finset.range (Smax + 1)).filter
            (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ)),
          ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
              (fun M : ℕ => BadSum θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) ≤
        C_bulk / (Real.log (X : ℝ)) ^ (A + 1) :=
    badSum_pushforward_term5 hCIH_pos hCdev_nn hX_pos hlogX200 hn16 hm1 hm_le hn_le_L5 hCdev_1 hIH_bound
  -- Assemble `E_blk + E_in ≤ C_d / (log X)^(A+1) ≤ C_d / (log X)^A`.
  have htot_A1 :
      (((dyadicOdd X).filter (BadSum θ η)).card : ℝ) / ((X : ℝ) / 4) ≤
        C_d / (Real.log (X : ℝ)) ^ (A + 1) := by
    have hsum_d :
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) +
          (C_blk / (Real.log (X : ℝ)) ^ (A + 1) + C_osc / (Real.log (X : ℝ)) ^ (A + 1) +
            C_bulk / (Real.log (X : ℝ)) ^ (A + 1)) =
        C_d / (Real.log (X : ℝ)) ^ (A + 1) := by
      dsimp only [C_d]; ring
    have h1 : (((dyadicOdd X).filter E_blk).card : ℝ) / ((X : ℝ) / 4) ≤
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) := by
      exact hblk_tail
    have h2 : (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) ≤
        C_blk / (Real.log (X : ℝ)) ^ (A + 1) + C_osc / (Real.log (X : ℝ)) ^ (A + 1) +
          C_bulk / (Real.log (X : ℝ)) ^ (A + 1) := by
      dsimp only [Smax] at hweak_12 hweak_5
      have hweak' : (((dyadicOdd X).filter E_in).card : ℝ) / ((X : ℝ) / 4) ≤
          2 * (Real.exp (-(C_dev ^ 2 / 12)) + Real.exp (-(C_dev * Real.sqrt (n : ℝ) / 6))) +
            (4 * (2 : ℝ) ^ ⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊ + 4) / (X : ℝ) +
            2 * (C_tot * (m_mix : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) + 4 * (m_mix : ℝ) / Λ +
            16 * Real.sqrt 2 * (m_mix : ℝ) ^ 2 * Λ / Real.sqrt (n : ℝ) *
              ∑ S ∈ (Finset.range (⌊2 * (n : ℝ) + C_dev * Real.sqrt (n : ℝ)⌋₊ + 1)).filter
                  (fun S : ℕ => |(S : ℝ) - 2 * (n : ℝ)| ≤ C_dev * Real.sqrt (n : ℝ)),
                ((((Finset.range (⌊2 * targetScale n S X⌋₊ + 1)).filter
                    (fun M : ℕ => BadSum θ' η M ∧ targetScale n S X / 2 < (M : ℝ) ∧
                      (M : ℝ) ≤ 2 * targetScale n S X)).card : ℝ) / targetScale n S X) := by
        refine le_trans (le_of_eq ?_) hweak
        congr 3; ext N; simp
      linarith only [hweak', hweak_12, hweak_34, hweak_5]
    linarith only [hsplit_card, h1, h2, hsum_d]
  have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) :=
    pow_le_pow_right₀ hlogX_ge1 (by omega)
  exact le_trans htot_A1 (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le)

/-- **Theorem 1.9(1) (Master Scale-Invariant Prefix-Sum FLLN on Odd Integers)**:
for every `ε ∈ (0, 1)`, `η > 0`, and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
`#{N ∈ [1, X] | BadSum ε η N} ≤ C * X / (Real.log X)^A`. -/
theorem syracuse_partial_sum_flln_odd_superpoly {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (BadSum ε η)).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  -- Induction on `r : ℕ`: holds for every `θ ≥ (19/20) * (100/105)^r` and EVERY `A' : ℕ`.
  have hind : ∀ r : ℕ, ∀ (θ : ℝ), (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r ≤ θ →
      ∀ A' : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
        (((Finset.Icc 1 X).filter (BadSum θ η)).card : ℝ) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ A' := by
    intro r
    induction r with
    | zero =>
      intro θ hθ A'
      simp only [pow_zero, mul_one] at hθ
      obtain ⟨C, hC, hbase⟩ := badSum_base_19_20 hη A'
      refine ⟨C, hC, fun X hX => le_trans ?_ (hbase X hX)⟩
      exact_mod_cast Finset.card_le_card (fun N hN => by
        simp only [Finset.mem_filter] at hN ⊢
        exact ⟨hN.1, badSum_mono_theta hθ hN.2⟩)
    | succ r ih =>
      intro θ hθ A'
      by_cases h19 : 19 / 20 ≤ θ
      · obtain ⟨C, hC, hbase⟩ := badSum_base_19_20 hη A'
        refine ⟨C, hC, fun X hX => le_trans ?_ (hbase X hX)⟩
        exact_mod_cast Finset.card_le_card (fun N hN => by
          simp only [Finset.mem_filter] at hN ⊢
          exact ⟨hN.1, badSum_mono_theta h19 hN.2⟩)
      · push Not at h19
        have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ
        have hθ'_ge : (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r ≤
            min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ) := by
          apply le_min
          · have hle1 : (100 / 105 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          · have hmul := mul_le_mul_of_nonneg_left hθ (by norm_num : (0 : ℝ) ≤ 105 / 100)
            have hrew : (105 / 100 : ℝ) * ((19 / 20 : ℝ) * (100 / 105 : ℝ) ^ (r + 1)) =
                (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r := by
              rw [pow_succ]; ring
            linarith
        exact badSum_pushforward_step hθ_pos h19 hη A'
          (ih (min (19 / 20 : ℝ) ((105 / 100 : ℝ) * θ)) hθ'_ge (2 * A' + 6))
  -- Choose `r` with `(19 / 20) * (100 / 105)^r ≤ ε`.
  have htend : Filter.Tendsto (fun r : ℕ => (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r)
      Filter.atTop (nhds ((19 / 20 : ℝ) * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at htend
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htend) ε hε0
  have hε_ge : (19 / 20 : ℝ) * (100 / 105 : ℝ) ^ r ≤ ε := by
    have hd := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact le_of_lt hd
  have _ := hε1
  exact hind r ε hε_ge A

/-- Helper: upgrade an eventually-valid `X ≥ X₀` superpolynomial count bound on `Icc 2 X`
to ALL `X ≥ 2` by enlarging `C`. -/
private theorem superpoly_Icc2_of_eventually {P : ℕ → ℕ → Prop} [∀ X, DecidablePred (P X)]
    {A X₀ : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hev : ∀ X : ℕ, X₀ ≤ X →
      (((Finset.Icc 2 X).filter (P X)).card : ℝ) ≤ C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (P X)).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  set C : ℝ := max C₀ ((Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC_pos, fun X hX => ?_⟩
  by_cases hbig : X₀ ≤ X
  · exact le_trans (hev X hbig)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg X))
        (by positivity))
  · have hX_le : X ≤ max 2 X₀ := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hlog_le : Real.log (X : ℝ) ≤ Real.log ((max 2 X₀ : ℕ) : ℝ) :=
      Real.log_le_log hX_pos (Nat.cast_le.mpr hX_le)
    have hpow_le : (Real.log (X : ℝ)) ^ A ≤ C := by
      have h1 : (Real.log (X : ℝ)) ^ A ≤ (Real.log ((max 2 X₀ : ℕ) : ℝ)) ^ A :=
        pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le A
      exact le_trans h1 (le_trans (by linarith) (le_max_right C₀ _))
    have hcard_le : (((Finset.Icc 2 X).filter (P X)).card : ℝ) ≤ (X : ℝ) := by
      have h1 : ((Finset.Icc 2 X).filter (P X)).card ≤ (Finset.Icc 2 X).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      exact_mod_cast (by omega : ((Finset.Icc 2 X).filter (P X)).card ≤ X)
    have hdiv : (X : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hpow_le (le_of_lt hX_pos) |>.trans_eq (mul_comm _ _)
    exact le_trans hcard_le hdiv

/-- **Theorem 1.9(2) (Master Prefix-Sum FLLN on All `n ∈ [2, X]`)**:
for every `ε ∈ (0, 1)`, `η > 0`, and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
the number of `n ∈ Finset.Icc 2 X` failing ANY of:
1. `Real.sqrt (X : ℝ) ≤ (n : ℝ)`,
2. `(twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1`,
3. `∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊, |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ)`,
is at most `C * X / (Real.log X)^A`. -/
theorem syracuse_partial_sum_flln_all_superpoly {ε η : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : 0 < η) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
        (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
        ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ)))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C_odd, hCodd_pos, hodd_flln⟩ :=
    syracuse_partial_sum_flln_odd_superpoly (ε := ε / 2) (η := η) (by linarith) (by linarith) hη A
  obtain ⟨C_sq, hCsq_pos, hsq⟩ := add_sqrt_le_div_log_pow A 1 (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hlog2_hi : Real.log 2 < 7 / 10 := log_two_lt_070
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  -- Choose `X₀` large enough that for all `X ≥ X₀`:
  -- `log X ≥ 16`, `a₀ * log 2 ≤ min ((1/6) log X) ((ε / 8) log X)`, and `X^(1/3) ≥ 2`.
  set K_a : ℝ := ((A + 1 : ℕ) : ℝ)
  set c_eps : ℝ := min (1 / 12 : ℝ) (ε / 16)
  have hc_eps_pos : 0 < c_eps := lt_min (by norm_num) (by positivity)
  set L_thr : ℝ := max 100 ((4 * (K_a + 1) / c_eps + 1) ^ 2)
  set X₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  set C₀ : ℝ := C_sq + 2 + 2 * (3 : ℝ) ^ A * C_odd
  refine superpoly_Icc2_of_eventually
    (P := fun X n => ¬ (
      Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
      (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
      ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
        |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ)))
    (A := A) (X₀ := X₀) (C₀ := C₀) (by positivity) (fun X hX => ?_)
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_ge_thr : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h3 := Real.log_le_log (Real.exp_pos L_thr) h2
    rwa [Real.log_exp] at h3
  have hlogX_100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_thr
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (X : ℝ)) := Real.log_pos (by linarith)
  set a₀ : ℕ := ⌈K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2)⌉₊ + 1
  -- Key bound: `a₀ * log 2 ≤ c_eps * log X`.
  have ha0_log2 : (a₀ : ℝ) * Real.log 2 ≤ c_eps * Real.log (X : ℝ) := by
    have hceil_lt : (⌈K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2)⌉₊ : ℝ) <
        K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have ha0_lt : (a₀ : ℝ) * Real.log 2 ≤ K_a * Real.log (Real.log (X : ℝ)) + 2 * Real.log 2 := by
      have h1 : (a₀ : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 2 := by
        dsimp only [a₀]; push_cast; linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      have hrew : (K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 2) * Real.log 2 =
          K_a * Real.log (Real.log (X : ℝ)) + 2 * Real.log 2 := by
        field_simp [ne_of_gt hlog2_pos]
      linarith
    have hloglog_le : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
      have h := log_pow_le_rpow_flln 1 (c := 1 / 2) (t := Real.log (X : ℝ)) (by norm_num) (by linarith)
      rw [pow_one, pow_one, ← Real.sqrt_eq_rpow] at h
      linarith [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
    have hsq_ge : 4 * (K_a + 1) / c_eps ≤ Real.sqrt (Real.log (X : ℝ)) := by
      have h1 : (4 * (K_a + 1) / c_eps + 1) ^ 2 ≤ Real.log (X : ℝ) :=
        le_trans (le_max_right _ _) hlogX_ge_thr
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by positivity)] at h2
      linarith
    have hsq_mul : 4 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) ≤ c_eps * Real.log (X : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hc_eps_pos)
      have hrew : c_eps * (4 * (K_a + 1) / c_eps) = 4 * (K_a + 1) := by
        field_simp [ne_of_gt hc_eps_pos]
      rw [hrew] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
      rw [mul_assoc c_eps, Real.mul_self_sqrt (le_of_lt hlogX_pos)] at h2
      exact h2
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hK_nn : 0 ≤ K_a := by positivity
    nlinarith
  -- Split the failing `n ∈ Icc 2 X` into 3 buckets:
  -- B1: `n < √X`, B2: `a₀ ≤ twoVal n`, B3: `n ≥ √X ∧ twoVal n < a₀ ∧ BadSum (ε/2) η (stripTwos n)`.
  let Bad := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
    (twoVal n : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
    ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ)))
  let B1 := (Finset.Icc 2 X).filter (fun n : ℕ => (n : ℝ) < Real.sqrt (X : ℝ))
  let B2 := (Finset.Icc 2 X).filter (fun n : ℕ => a₀ ≤ twoVal n)
  let B3 := (Finset.Icc 2 X).filter (fun n : ℕ =>
    Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧ twoVal n < a₀ ∧ BadSum (ε / 2) η (stripTwos n))
  have hsub : Bad ⊆ B1 ∪ B2 ∪ B3 := by
    intro n hn
    simp only [Bad, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union, Finset.mem_union]
    by_cases h1 : (n : ℝ) < Real.sqrt (X : ℝ)
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, h1⟩))
    · push Not at h1
      by_cases h2 : a₀ ≤ twoVal n
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, h2⟩))
      · push Not at h2
        right
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, h1, h2, ?_⟩
        -- Since `twoVal n < a₀`, condition (2) holds automatically, so condition (3) must fail!
        have htv_ok : (twoVal n : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 := by
          have hle : twoVal n ≤ ⌈K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2)⌉₊ := by
            dsimp only [a₀] at h2; omega
          have hlt := Nat.ceil_lt_add_one (by positivity :
            0 ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2))
          have hR : (twoVal n : ℝ) ≤ (⌈K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2)⌉₊ : ℝ) :=
            Nat.cast_le.mpr hle
          linarith
        have hfail3 : ¬ ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
            |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ) :=
          fun h3 => hn.2 ⟨h1, htv_ok, h3⟩
        push Not at hfail3
        rcases hfail3 with ⟨m, hm_le, hm_dev⟩
        set N := stripTwos n
        have hN_odd : Odd N := Nat.odd_iff.mpr (stripTwos_mod_two (by omega))
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (stripTwos_pos (by omega))
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlogn_ge : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
          have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) h1
          rw [Real.sqrt_eq_rpow, Real.log_rpow hX_pos] at h; linarith
        have hlogN_eq : Real.log (N : ℝ) = Real.log (n : ℝ) - (twoVal n : ℝ) * Real.log 2 := by
          have hmul : (2 : ℝ) ^ twoVal n * (N : ℝ) = (n : ℝ) := by
            exact_mod_cast twoVal_mul_stripTwos n
          have h := congrArg Real.log hmul
          rw [Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_pow] at h
          linarith
        have hlogN_le_logn : Real.log (N : ℝ) ≤ Real.log (n : ℝ) := by
          have : 0 ≤ (twoVal n : ℝ) * Real.log 2 := by positivity
          linarith
        have htv_log2 : (twoVal n : ℝ) * Real.log 2 ≤ (ε / 8) * Real.log (n : ℝ) := by
          have h1' : (twoVal n : ℝ) ≤ (a₀ : ℝ) := Nat.cast_le.mpr (le_of_lt h2)
          have h2' : (twoVal n : ℝ) * Real.log 2 ≤ c_eps * Real.log (X : ℝ) :=
            le_trans (mul_le_mul_of_nonneg_right h1' (le_of_lt hlog2_pos)) ha0_log2
          have h3' : c_eps ≤ ε / 16 := min_le_right _ _
          nlinarith
        have hm_le_N : m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (N : ℝ)⌋₊ := by
          refine le_trans hm_le (Nat.floor_mono ?_)
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ (le_of_lt h43_pos)
          have hlogN_ge_eps : (1 - ε / 8) * Real.log (n : ℝ) ≤ Real.log (N : ℝ) := by linarith
          have hcoef : 1 - ε ≤ (1 - ε / 2) * (1 - ε / 8) := by nlinarith
          have hmul := mul_le_mul_of_nonneg_left hlogN_ge_eps (by linarith : 0 ≤ 1 - ε / 2)
          nlinarith
        have hdev_N : η * Real.log (N : ℝ) < |((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)| := by
          nlinarith
        exact ⟨hN_odd, m, hm_le_N, hdev_N⟩
  have hcard_union : (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  -- Bound `B1.card ≤ √X + 1 ≤ C_sq * X / (log X)^A`.
  have hB1 : (B1.card : ℝ) ≤ C_sq * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hsub1 : B1 ⊆ Finset.Icc 1 (⌊Real.sqrt (X : ℝ)⌋₊) := by
      intro n hn
      simp only [B1, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨by omega, Nat.le_floor (le_of_lt hn.2)⟩
    have hnat1 : B1.card ≤ ⌊Real.sqrt (X : ℝ)⌋₊ := by
      have h := Finset.card_le_card hsub1; rw [Nat.card_Icc] at h; omega
    have hR1 : (B1.card : ℝ) ≤ 1 + Real.sqrt (X : ℝ) := by
      have h1 : (B1.card : ℝ) ≤ (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hnat1
      have h2 : (⌊Real.sqrt (X : ℝ)⌋₊ : ℝ) ≤ Real.sqrt (X : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      linarith
    exact le_trans hR1 (hsq X hX2)
  -- Bound `B2.card ≤ X / 2^{a₀} ≤ X / (log X)^A`.
  have hB2 : (B2.card : ℝ) ≤ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    -- Every `n ∈ B2` is a multiple of `2^a₀`, so `n ↦ n / 2^a₀` injects `B2` into `Icc 1 (X / 2^a₀)`.
    have hcard_nat : B2.card ≤ X / 2 ^ a₀ := by
      have h1 : B2.card ≤ (Finset.Icc 1 (X / 2 ^ a₀)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / 2 ^ a₀) ?_ ?_
        · intro n hn
          simp only [B2, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          have hdvd : 2 ^ a₀ ∣ n := by
            have hmul := twoVal_mul_stripTwos n
            have hp : 2 ^ a₀ ∣ 2 ^ twoVal n := Nat.pow_dvd_pow 2 hn.2
            exact dvd_trans hp ⟨stripTwos n, hmul.symm⟩
          have hpos : 1 ≤ n / 2 ^ a₀ := by
            rcases hdvd with ⟨q, hq⟩
            rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos a₀)]
            have : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
            omega
          exact ⟨hpos, Nat.div_le_div_right hn.1.2⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [B2, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
          have hd1 : 2 ^ a₀ ∣ n₁ :=
            dvd_trans (Nat.pow_dvd_pow 2 hn₁.2) ⟨stripTwos n₁, (twoVal_mul_stripTwos n₁).symm⟩
          have hd2 : 2 ^ a₀ ∣ n₂ :=
            dvd_trans (Nat.pow_dvd_pow 2 hn₂.2) ⟨stripTwos n₂, (twoVal_mul_stripTwos n₂).symm⟩
          dsimp only at heq
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at h1
    have h2a_ge : (Real.log (X : ℝ)) ^ (A + 1) ≤ (2 : ℝ) ^ a₀ := by
      have hlog : Real.log ((Real.log (X : ℝ)) ^ (A + 1)) ≤ Real.log ((2 : ℝ) ^ a₀) := by
        rw [Real.log_pow, Real.log_pow]
        have hceil : K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) ≤ (a₀ : ℝ) := by
          dsimp only [a₀]
          have h := Nat.le_ceil (K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2))
          push_cast; linarith
        have hmul := mul_le_mul_of_nonneg_right hceil (le_of_lt hlog2_pos)
        have hrew : K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) * Real.log 2 =
            ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) := by
          dsimp only [K_a]; field_simp [ne_of_gt hlog2_pos]
        linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
    have hdiv_le : ((X / 2 ^ a₀ : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ a₀ := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (2 ^ a₀)
    have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ (A + 1) := by
      rw [pow_succ]; nlinarith [pow_pos hlogX_pos A]
    have hB2_1 : (B2.card : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      le_trans (Nat.cast_le.mpr hcard_nat)
        (le_trans hdiv_le (div_le_div_of_nonneg_left (le_of_lt hX_pos) (by positivity)
          (le_trans hpow_le h2a_ge)))
    have hnn : 0 ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ A := by positivity
    have h2eq : 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A = 2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ A) := by ring
    linarith only [hB2_1, hnn, h2eq]
  -- Bound `B3.card ≤ ∑_{a < a₀} |BadSum (ε/2) η ∩ [1, X / 2^a]| ≤ 2 * 3^A * C_odd * X / (log X)^A`.
  have hB3 : (B3.card : ℝ) ≤ 2 * (3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hcard_sigma :
        B3.card ≤ ((Finset.range a₀).sigma
          (fun a => (Finset.Icc 1 (X / 2 ^ a)).filter (BadSum (ε / 2) η))).card := by
      refine Finset.card_le_card_of_injOn (fun n => (⟨twoVal n, stripTwos n⟩ : Σ _a : ℕ, ℕ)) ?_ ?_
      · intro n hn
        simp only [B3, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_sigma,
          Finset.mem_range] at hn ⊢
        refine ⟨hn.2.2.1, ⟨stripTwos_pos (by omega), ?_⟩, hn.2.2.2⟩
        rw [stripTwos_eq_div]
        exact Nat.div_le_div_right hn.1.2
      · intro n₁ _ n₂ _ heq
        have ha : twoVal n₁ = twoVal n₂ := congrArg Sigma.fst heq
        have hs : stripTwos n₁ = stripTwos n₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        rw [← twoVal_mul_stripTwos n₁, ← twoVal_mul_stripTwos n₂, ha, hs]
    rw [Finset.card_sigma] at hcard_sigma
    have hcast : (B3.card : ℝ) ≤
        ∑ a ∈ Finset.range a₀, (((Finset.Icc 1 (X / 2 ^ a)).filter (BadSum (ε / 2) η)).card : ℝ) := by
      exact_mod_cast hcard_sigma
    have hper_a : ∀ a ∈ Finset.range a₀,
        (((Finset.Icc 1 (X / 2 ^ a)).filter (BadSum (ε / 2) η)).card : ℝ) ≤
          ((1 / 2 : ℝ) ^ a) * ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
      intro a ha
      have ha_lt : a < a₀ := Finset.mem_range.mp ha
      set Y := X / 2 ^ a
      have ha_log2 : (a : ℝ) * Real.log 2 ≤ (1 / 12 : ℝ) * Real.log (X : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_lt ha_lt)) (le_of_lt hlog2_pos))
          (le_trans ha0_log2 (mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hlogX_pos)))
      have h2a_le : (2 : ℝ) ^ a ≤ (X : ℝ) ^ ((1 : ℝ) / 12) := by
        have hlog : Real.log ((2 : ℝ) ^ a) ≤ Real.log ((X : ℝ) ^ ((1 : ℝ) / 12)) := by
          rw [Real.log_pow, Real.log_rpow hX_pos]; exact ha_log2
        exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog
      have hY_ge_rpow : (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (Y : ℝ) := by
        -- `X / 2^a ≥ X / X^(1/12) - 1 = X^(11/12) - 1 ≥ X^(1/3)` since `log X ≥ 100`.
        have hdiv_ge : (X : ℝ) / (2 : ℝ) ^ a - 1 < (Y : ℝ) := by
          have hnat : X < (Y + 1) * 2 ^ a := by
            dsimp only [Y]
            have h1 := Nat.div_add_mod X (2 ^ a)
            have h2 := Nat.mod_lt X (Nat.two_pow_pos a)
            nlinarith only [h1, h2]
          have hR : (X : ℝ) < ((Y : ℝ) + 1) * (2 : ℝ) ^ a := by exact_mod_cast hnat
          have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ a)).mpr hR
          linarith
        have h1112 : (X : ℝ) ^ ((11 : ℝ) / 12) ≤ (X : ℝ) / (2 : ℝ) ^ a := by
          rw [le_div_iff₀ (by positivity)]
          calc
            (X : ℝ) ^ ((11 : ℝ) / 12) * (2 : ℝ) ^ a
                ≤ (X : ℝ) ^ ((11 : ℝ) / 12) * (X : ℝ) ^ ((1 : ℝ) / 12) :=
                  mul_le_mul_of_nonneg_left h2a_le (by positivity)
            _ = (X : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
        have hgap : (X : ℝ) ^ ((1 : ℝ) / 3) + 1 ≤ (X : ℝ) ^ ((11 : ℝ) / 12) := by
          have h13_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
          have h2_le : 2 * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (X : ℝ) ^ ((11 : ℝ) / 12) := by
            have hlog : Real.log (2 * (X : ℝ) ^ ((1 : ℝ) / 3)) ≤ Real.log ((X : ℝ) ^ ((11 : ℝ) / 12)) := by
              rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)),
                Real.log_rpow hX_pos, Real.log_rpow hX_pos]
              linarith
            exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog
          linarith
        linarith
      have hY_ge2 : 2 ≤ Y := by
        have hlog2_le : Real.log 2 ≤ Real.log ((X : ℝ) ^ ((1 : ℝ) / 3)) := by
          rw [Real.log_rpow hX_pos]; linarith
        have h2le := (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hX_pos _)).mp hlog2_le
        have : (2 : ℝ) ≤ (Y : ℝ) := le_trans h2le hY_ge_rpow
        exact_mod_cast this
      have hlogY_ge : Real.log (X : ℝ) / 3 ≤ Real.log (Y : ℝ) := by
        have h := Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) hY_ge_rpow
        rw [Real.log_rpow hX_pos] at h; linarith
      have hY_le_div : (Y : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ a := by
        have hR : (Y : ℝ) * (2 : ℝ) ^ a ≤ (X : ℝ) := by exact_mod_cast Nat.div_mul_le_self X (2 ^ a)
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        exact hR
      have hpow_log : (Real.log (X : ℝ) / 3) ^ A ≤ (Real.log (Y : ℝ)) ^ A :=
        pow_le_pow_left₀ (by positivity) hlogY_ge A
      calc
        (((Finset.Icc 1 Y).filter (BadSum (ε / 2) η)).card : ℝ)
            ≤ C_odd * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := hodd_flln Y hY_ge2
        _ ≤ C_odd * ((X : ℝ) * (1 / 2 : ℝ) ^ a) / (Real.log (Y : ℝ)) ^ A :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY_le_div (le_of_lt hCodd_pos))
                (by positivity)
        _ ≤ C_odd * ((X : ℝ) * (1 / 2 : ℝ) ^ a) / (Real.log (X : ℝ) / 3) ^ A :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_log
        _ = ((1 / 2 : ℝ) ^ a) * ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
              rw [div_pow (Real.log (X : ℝ)) 3 A, div_div_eq_mul_div]; ring
    calc
      (B3.card : ℝ)
          ≤ ∑ a ∈ Finset.range a₀,
              ((1 / 2 : ℝ) ^ a) * ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            le_trans hcast (Finset.sum_le_sum hper_a)
      _ = (∑ a ∈ Finset.range a₀, (1 / 2 : ℝ) ^ a) *
            ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by rw [← Finset.sum_mul]
      _ ≤ 2 * ((3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_right (sum_inv_two_pow_le_two_flln a₀) (by positivity)
      _ = 2 * (3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  have hsum_C0 :
      C_sq * (X : ℝ) / (Real.log (X : ℝ)) ^ A + 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        2 * (3 : ℝ) ^ A * C_odd * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      C₀ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    dsimp only [C₀]; ring
  linarith

end MasterPartialSumFLLN

/-!
## 4. Uniform Trajectory FLLN, Sub-Power Peak, & Exact Two-Sided `n^ε` Hitting Times
-/

section TrajectoryAndHittingTimes

open scoped Classical

/-- **Theorem 1.10 (Unconditional Uniform Trajectory FLLN & Sub-Power Peak Bound)**:
for every `ε ∈ (0, 1)`, `δ > 0`, and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
the number of `n ∈ Finset.Icc 2 X` failing EITHER:
- uniform trajectory concentration
  `∀ m ≤ ⌊((1 - ε)/log(4/3)) log n⌋₊, |log(S^m(stripTwos n)) / log n - (1 - (log(4/3)/log n) m)| < δ`, OR
- sub-power peak bound
  `∀ m ≤ ⌊((1 - ε)/log(4/3)) log n⌋₊, (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + δ)`,
is at most `C * X / (Real.log X)^A`. -/
theorem tao_flln_uniform_trajectory_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
            (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < δ) ∧
        (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + δ))))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have hlog2_hi : Real.log 2 < 7 / 10 := log_two_lt_070
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter
  set η : ℝ := min (δ / (4 * Real.log 2)) (ε / (4 * Real.log 2))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨C_ps, hCps_pos, hps⟩ := syracuse_partial_sum_flln_all_superpoly hε0 hε1 hη_pos A
  -- Choose `X₀` large enough so that for all `X ≥ X₀` and `n ≥ √X`:
  -- `a * log 2 ≤ (1/4) * min ε δ * log n` and `4 / n^(ε/2) < δ / 4`.
  set K_a : ℝ := ((A + 1 : ℕ) : ℝ)
  set c_min : ℝ := min ε δ
  have hc_min_pos : 0 < c_min := lt_min hε0 hδ
  set L_thr : ℝ := max 100
    (max ((16 * (K_a + 1) / c_min + 1) ^ 2)
      ((4 / ε) * (max 0 (Real.log (32 / δ)) + 1)))
  set X₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  refine superpoly_Icc2_of_eventually
    (P := fun _ n => ¬ (
      (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
        |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
          (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < δ) ∧
      (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
        (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + δ))))
    (A := A) (X₀ := X₀) (C₀ := C_ps) hCps_pos (fun X hX => ?_)
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_ge_thr : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h3 := Real.log_le_log (Real.exp_pos L_thr) h2
    rwa [Real.log_exp] at h3
  have hlogX_100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_thr
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  -- Show every `n ∈ Icc 2 X` satisfying the good condition of `hps` satisfies BOTH FLLN & peak!
  refine le_trans ?_ (hps X (by omega))
  have hsub :
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
            (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < δ) ∧
        (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + δ)))) ⊆
      (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
        (twoVal n : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
        ∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    refine ⟨hn.1, fun ⟨hn_sq, htv, hsum_ok⟩ => hn.2 ?_⟩
    set N := stripTwos n
    set T : ℕ := ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN1 : 1 ≤ N := stripTwos_pos (by omega)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hlogn_ge : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
      have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hn_sq
      rw [Real.sqrt_eq_rpow, Real.log_rpow hX_pos] at h; linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlogN_eq : Real.log (N : ℝ) = Real.log (n : ℝ) - (twoVal n : ℝ) * Real.log 2 := by
      have hmul : (2 : ℝ) ^ twoVal n * (N : ℝ) = (n : ℝ) := by exact_mod_cast twoVal_mul_stripTwos n
      have h := congrArg Real.log hmul
      rw [Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_pow] at h; linarith
    -- Bound `(twoVal n : ℝ) * log 2 ≤ (c_min / 4) * log n`.
    have htv_log2 : (twoVal n : ℝ) * Real.log 2 ≤ (c_min / 4) * Real.log (n : ℝ) := by
      have h1 : (twoVal n : ℝ) * Real.log 2 ≤ K_a * Real.log (Real.log (X : ℝ)) + Real.log 2 := by
        have hm := mul_le_mul_of_nonneg_right htv (le_of_lt hlog2_pos)
        have hrew : (K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1) * Real.log 2 =
            K_a * Real.log (Real.log (X : ℝ)) + Real.log 2 := by
          field_simp [ne_of_gt hlog2_pos]
        linarith
      have hloglog_le : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
        have h := log_pow_le_rpow_flln 1 (c := 1 / 2) (t := Real.log (X : ℝ)) (by norm_num) (by linarith)
        rw [pow_one, pow_one, ← Real.sqrt_eq_rpow] at h
        linarith [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
      have hsq_ge : 16 * (K_a + 1) / c_min ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have h1' : (16 * (K_a + 1) / c_min + 1) ^ 2 ≤ Real.log (X : ℝ) :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge_thr
        have h2' := Real.sqrt_le_sqrt h1'
        rw [Real.sqrt_sq (by positivity)] at h2'; linarith
      have hsq_mul : 16 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) ≤ c_min * Real.log (X : ℝ) := by
        have h1' := mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hc_min_pos)
        have hrew : c_min * (16 * (K_a + 1) / c_min) = 16 * (K_a + 1) := by
          field_simp [ne_of_gt hc_min_pos]
        rw [hrew] at h1'
        have h2' := mul_le_mul_of_nonneg_right h1' (Real.sqrt_nonneg (Real.log (X : ℝ)))
        rw [mul_assoc c_min, Real.mul_self_sqrt (le_of_lt hlogX_pos)] at h2'
        exact h2'
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlogX_100])
      have hK_nn : 0 ≤ K_a := by positivity
      have h1_mul := mul_le_mul_of_nonneg_left hloglog_le hK_nn
      have h2_rew : K_a * (2 * Real.sqrt (Real.log (X : ℝ))) + 1 * Real.sqrt (Real.log (X : ℝ)) ≤
          2 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) := by
        have hsq_nn : 0 ≤ Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_nonneg _
        have hrew : 2 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) =
            K_a * (2 * Real.sqrt (Real.log (X : ℝ))) + 2 * Real.sqrt (Real.log (X : ℝ)) := by ring
        linarith only [hsq_nn, hrew]
      have hlogn_mul := mul_le_mul_of_nonneg_left hlogn_ge (le_of_lt hc_min_pos)
      have hrew_n : c_min * (Real.log (X : ℝ) / 2) = (1 / 2 : ℝ) * (c_min * Real.log (X : ℝ)) := by ring
      have hrew_c : (c_min / 4) * Real.log (n : ℝ) = (1 / 4 : ℝ) * (c_min * Real.log (n : ℝ)) := by ring
      have hrew_16 : 16 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) =
          8 * (2 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ))) := by ring
      linarith only [h1, h1_mul, h2_rew, hsq_ge1, hlog2_hi, hsq_mul, hlogn_mul, hrew_n, hrew_c, hrew_16]
    have htv_eps : (twoVal n : ℝ) * Real.log 2 ≤ (ε / 4) * Real.log (n : ℝ) := by
      have hle : c_min ≤ ε := min_le_left ε δ
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hlogn_pos)
      have hrew1 : (c_min / 4) * Real.log (n : ℝ) = (1 / 4 : ℝ) * (c_min * Real.log (n : ℝ)) := by ring
      have hrew2 : (ε / 4) * Real.log (n : ℝ) = (1 / 4 : ℝ) * (ε * Real.log (n : ℝ)) := by ring
      linarith only [htv_log2, hmul, hrew1, hrew2]
    have htv_delta : (twoVal n : ℝ) * Real.log 2 ≤ (δ / 4) * Real.log (n : ℝ) := by
      have hle : c_min ≤ δ := min_le_right ε δ
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hlogn_pos)
      have hrew1 : (c_min / 4) * Real.log (n : ℝ) = (1 / 4 : ℝ) * (c_min * Real.log (n : ℝ)) := by ring
      have hrew2 : (δ / 4) * Real.log (n : ℝ) = (1 / 4 : ℝ) * (δ * Real.log (n : ℝ)) := by ring
      linarith only [htv_log2, hmul, hrew1, hrew2]
    have hη_eps : η * Real.log 2 ≤ ε / 4 := by
      have h1 : η ≤ ε / (4 * Real.log 2) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      have hrew : ε / (4 * Real.log 2) * Real.log 2 = ε / 4 := by field_simp [ne_of_gt hlog2_pos]
      linarith only [h2, hrew]
    have hη_delta : η * Real.log 2 ≤ δ / 4 := by
      have h1 : η ≤ δ / (4 * Real.log 2) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      have hrew : δ / (4 * Real.log 2) * Real.log 2 = δ / 4 := by field_simp [ne_of_gt hlog2_pos]
      linarith only [h2, hrew]
    -- Unconditional lower bound `S^j(N) ≥ n^(ε/2)` for all `j ≤ T`.
    have hmin_ge : ∀ j ≤ T, (n : ℝ) ^ (ε / 2) ≤ (syracuseIter j N : ℝ) := by
      intro j hj
      have hjR : (j : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - ε) * Real.log (n : ℝ) := by
        have h1 : (j : ℝ) ≤ ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) :=
          le_trans (Nat.cast_le.mpr hj) (Nat.floor_le
            (mul_nonneg (div_nonneg (by linarith only [hε1]) (le_of_lt h43_pos)) (le_of_lt hlogn_pos)))
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt h43_pos)
        have hrew : ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) * Real.log (4 / 3 : ℝ) =
            (1 - ε) * Real.log (n : ℝ) := by field_simp [ne_of_gt h43_pos]
        linarith only [h2, hrew]
      have hlow := syracuse_log_lower_of_pos hN1 j
      have hdev_j := hsum_ok j hj
      have hdev_ub : (((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 ≤
          (ε / 4) * Real.log (n : ℝ) := by
        have h1 : (((syracuseVals j N).sum : ℝ) - 2 * (j : ℝ)) * Real.log 2 ≤
            η * Real.log (n : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (abs_le.mp hdev_j).2 (le_of_lt hlog2_pos)
        have h2 := mul_le_mul_of_nonneg_right hη_eps (le_of_lt hlogn_pos)
        have hrew : η * Real.log (n : ℝ) * Real.log 2 = η * Real.log 2 * Real.log (n : ℝ) := by ring
        linarith only [h1, h2, hrew]
      have hlog_ge : Real.log ((n : ℝ) ^ (ε / 2)) ≤ Real.log (syracuseIter j N : ℝ) := by
        rw [Real.log_rpow hn_pos]
        linarith only [hlow, hlogN_eq, hjR, htv_eps, hdev_ub]
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hn_pos _)
        (Nat.cast_pos.mpr (syracuseIter_pos_flln hN1 j))).mp hlog_ge
    -- Apply 2-line multiplicative log-telescoping (`syracuse_log_telescope`) with `M_min = n^(ε/2)`.
    have htele := syracuse_log_telescope hN1 (M_min := (n : ℝ) ^ (ε / 2))
      (Real.rpow_pos_of_pos hn_pos _) (fun j hj => hmin_ge j (le_of_lt hj))
    -- Error term `T / (3 * n^(ε/2)) < (δ / 4) * log n`.
    have herr_lt : (T : ℝ) / (3 * (n : ℝ) ^ (ε / 2)) < (δ / 4) * Real.log (n : ℝ) := by
      have hT_le : (T : ℝ) ≤ 4 * Real.log (n : ℝ) := by
        have h1 : (T : ℝ) ≤ ((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) :=
          Nat.floor_le (mul_nonneg (div_nonneg (by linarith only [hε1]) (le_of_lt h43_pos)) (le_of_lt hlogn_pos))
        have h2 : (1 - ε) / Real.log (4 / 3 : ℝ) ≤ 4 := by
          rw [div_le_iff₀ h43_pos]; linarith only [hε0, h43_gt]
        have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hlogn_pos)
        linarith only [h1, h3]
      have hne_big : 32 / δ < (n : ℝ) ^ (ε / 2) := by
        have h1 : (4 / ε) * (max 0 (Real.log (32 / δ)) + 1) ≤ Real.log (X : ℝ) :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX_ge_thr
        have h2 : Real.log (32 / δ) < (ε / 2) * Real.log (n : ℝ) := by
          have hm : Real.log (32 / δ) ≤ max 0 (Real.log (32 / δ)) := le_max_right _ _
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 4)
          have hrew : (ε / 4) * ((4 / ε) * (max 0 (Real.log (32 / δ)) + 1)) =
              max 0 (Real.log (32 / δ)) + 1 := by field_simp [ne_of_gt hε0]
          rw [hrew] at hmul
          have hlog_mul := mul_le_mul_of_nonneg_left hlogn_ge (by positivity : 0 ≤ ε / 2)
          have hrew2 : (ε / 2) * (Real.log (X : ℝ) / 2) = (ε / 4) * Real.log (X : ℝ) := by ring
          linarith only [hm, hmul, hlog_mul, hrew2]
        have h3 : Real.log (32 / δ) < Real.log ((n : ℝ) ^ (ε / 2)) := by
          rwa [Real.log_rpow hn_pos]
        exact (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos hn_pos _)).mp h3
      rw [div_lt_iff₀ (by positivity)]
      have hmul : 32 < δ * (n : ℝ) ^ (ε / 2) := by
        have := (div_lt_iff₀ hδ).mp hne_big; linarith only [this]
      have hmul2 := mul_lt_mul_of_pos_right hmul hlogn_pos
      have hrew : (δ / 4) * Real.log (n : ℝ) * (3 * (n : ℝ) ^ (ε / 2)) =
          (3 / 4 : ℝ) * (δ * (n : ℝ) ^ (ε / 2) * Real.log (n : ℝ)) := by ring
      linarith only [hT_le, hmul2, hrew, hlogn_pos]
    have hconc : ∀ m ≤ T,
        |Real.log (syracuseIter m N : ℝ) / Real.log (n : ℝ) -
          (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < δ := by
      intro m hm
      have ⟨ht_lo, ht_hi⟩ := htele m hm
      have hdev_m := hsum_ok m hm
      have hdev_abs : |(((syracuseVals m N).sum : ℝ) - 2 * (m : ℝ)) * Real.log 2| ≤
          (δ / 4) * Real.log (n : ℝ) := by
        rw [abs_mul, abs_of_pos hlog2_pos]
        have h1 := mul_le_mul_of_nonneg_right hdev_m (le_of_lt hlog2_pos)
        have h2 := mul_le_mul_of_nonneg_right hη_delta (le_of_lt hlogn_pos)
        have hrew : η * Real.log (n : ℝ) * Real.log 2 = η * Real.log 2 * Real.log (n : ℝ) := by ring
        linarith only [h1, h2, hrew]
      have hmt_le : (m : ℝ) / (3 * (n : ℝ) ^ (ε / 2)) ≤ (T : ℝ) / (3 * (n : ℝ) ^ (ε / 2)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)
      have habs_log : |Real.log (syracuseIter m N : ℝ) - (Real.log (n : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))| <
          δ * Real.log (n : ℝ) := by
        rw [abs_lt]
        have hda := abs_le.mp hdev_abs
        have htv_nn : 0 ≤ (twoVal n : ℝ) * Real.log 2 := by positivity
        have hmt_nn : 0 ≤ (m : ℝ) / (3 * (n : ℝ) ^ (ε / 2)) := by positivity
        constructor <;>
          linarith only [ht_lo, ht_hi, hlogN_eq, htv_delta, htv_nn, hda.1, hda.2, hmt_le, herr_lt, hmt_nn, hlogn_pos, hδ]
      have hrew : Real.log (syracuseIter m N : ℝ) / Real.log (n : ℝ) -
            (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ)) =
          (Real.log (syracuseIter m N : ℝ) - (Real.log (n : ℝ) - (m : ℝ) * Real.log (4 / 3 : ℝ))) /
            Real.log (n : ℝ) := by
        field_simp [ne_of_gt hlogn_pos]
      rw [hrew, abs_div, abs_of_pos hlogn_pos, div_lt_iff₀ hlogn_pos]
      exact habs_log
    refine ⟨hconc, fun m hm => ?_⟩
    have hc := (abs_lt.mp (hconc m hm)).2
    have hlog_lt : Real.log (syracuseIter m N : ℝ) ≤ Real.log ((n : ℝ) ^ (1 + δ)) := by
      rw [Real.log_rpow hn_pos]
      have h1 : Real.log (syracuseIter m N : ℝ) / Real.log (n : ℝ) <
          1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ) + δ := by linarith
      have h2 : Real.log (syracuseIter m N : ℝ) < (1 + δ) * Real.log (n : ℝ) := by
        have hm_nn : 0 ≤ (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ) := by positivity
        have h3 := (div_lt_iff₀ hlogn_pos).mp (by linarith : Real.log (syracuseIter m N : ℝ) / Real.log (n : ℝ) < 1 + δ)
        linarith
      exact le_of_lt h2
    exact (Real.log_le_log_iff (Nat.cast_pos.mpr (syracuseIter_pos_flln hN1 m))
      (Real.rpow_pos_of_pos hn_pos _)).mp hlog_lt
  exact_mod_cast Finset.card_le_card hsub

/-- **Theorem 1.11 (Joint Exact Two-Sided `n^ε` Hitting-Time Concentration — Syracuse & Full Collatz)**:
for every `ε ∈ (0, 1)`, `δ > 0`, and `A : ℕ`, there exists `C > 0` such that for all `X ≥ 2`,
the number of `n ∈ Finset.Icc 2 X` failing ANY of:
1. `reachesLe ((n : ℝ) ^ ε) (stripTwos n)` AND `collatzReachesLe ((n : ℝ) ^ ε) n`,
2. `|(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log n - (1 - ε) / Real.log (4/3)| < δ`,
3. `|(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log n - 3 * (1 - ε) / Real.log (4/3)| < δ`,
is at most `C * X / (Real.log X)^A`. -/
theorem tao_hitting_time_rpow_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
          (1 - ε) / Real.log (4 / 3 : ℝ)| < δ ∧
        |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
          3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) log_two_gt_069
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  set δ' : ℝ := min (δ * Real.log (4 / 3 : ℝ) / 24) (ε / 8)
  have hδ'_pos : 0 < δ' := lt_min (by positivity) (by positivity)
  set η : ℝ := min (δ / 6) (δ' / (4 * Real.log 2))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨C_ps, hCps_pos, hps⟩ :=
    syracuse_partial_sum_flln_all_superpoly (ε := ε / 2) (η := η) (by linarith) (by linarith) hη_pos A
  obtain ⟨C_tr, hCtr_pos, htr⟩ :=
    tao_flln_uniform_trajectory_superpoly (ε := ε / 2) (δ := δ') (by linarith) (by linarith) hδ'_pos A
  set K_a : ℝ := ((A + 1 : ℕ) : ℝ)
  set c_small : ℝ := min (min (1 - ε) (δ / 6)) (δ' / Real.log (4 / 3 : ℝ))
  have hc_small_pos : 0 < c_small :=
    lt_min (lt_min (by linarith) (by positivity)) (by positivity)
  set L_thr : ℝ := max 100
    (max ((16 * (K_a + 1) / c_small + 1) ^ 2)
      (max (64 / (δ * Real.log (4 / 3 : ℝ))) (16 * Real.log (4 / 3 : ℝ) / ε + 16 / c_small)))
  set X₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  refine superpoly_Icc2_of_eventually
    (P := fun _ n => ¬ (
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      collatzReachesLe ((n : ℝ) ^ ε) n ∧
      |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - ε) / Real.log (4 / 3 : ℝ)| < δ ∧
      |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
        3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ))
    (A := A) (X₀ := X₀) (C₀ := C_ps + C_tr) (by positivity) (fun X hX => ?_)
  have hX100 : 100 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_ge_thr : L_thr ≤ Real.log (X : ℝ) := by
    have h1 : ⌈Real.exp L_thr⌉₊ + 1 ≤ X := le_trans (le_max_right _ _) hX
    have h2 : Real.exp L_thr ≤ (X : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by omega))
    have h3 := Real.log_le_log (Real.exp_pos L_thr) h2
    rwa [Real.log_exp] at h3
  have hlogX_100 : 100 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_thr
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  -- Union-bound the bad set against the bad sets of `hps` and `htr`.
  let BadHT := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
    collatzReachesLe ((n : ℝ) ^ ε) n ∧
    |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
      (1 - ε) / Real.log (4 / 3 : ℝ)| < δ ∧
    |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
      3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ))
  let BadPS := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
    (twoVal n : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
    ∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ η * Real.log (n : ℝ)))
  let BadTR := (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
    (∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < δ') ∧
    (∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + δ'))))
  have hsub : BadHT ⊆ BadPS ∪ BadTR := by
    intro n hn
    simp only [BadHT, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union]
    by_cases hps_bad : n ∈ BadPS
    · exact Or.inl hps_bad
    · right
      by_contra htr_good
      simp only [BadPS, BadTR, Finset.mem_filter, Finset.mem_Icc] at hps_bad htr_good
      have ⟨hn_sq, htv, hsum_ok⟩ := not_not.mp (fun h => hps_bad ⟨hn.1, h⟩)
      have ⟨htraj_ok, _⟩ := not_not.mp (fun h => htr_good ⟨hn.1, h⟩)
      apply hn.2
      set N := stripTwos n
      set a := twoVal n
      set T := ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊
      have hn1 : 1 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hN1 : 1 ≤ N := stripTwos_pos (by omega)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have hlogn_ge : Real.log (X : ℝ) / 2 ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hn_sq
        rw [Real.sqrt_eq_rpow, Real.log_rpow hX_pos] at h; linarith
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      -- Bound `(a : ℝ) * log 2` and `(a + 3 : ℝ) / log n` using `htv` and `L_thr`.
      have ha_small : (a : ℝ) * Real.log 2 < (c_small / 2) * Real.log (n : ℝ) ∧
          ((a : ℝ) + 3) / Real.log (n : ℝ) < δ / 6 := by
        have ha_ub : (a : ℝ) ≤ K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 := htv
        have hloglog_le : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
          have h := log_pow_le_rpow_flln 1 (c := 1 / 2) (t := Real.log (X : ℝ)) (by norm_num) (by linarith)
          rw [pow_one, pow_one, ← Real.sqrt_eq_rpow] at h
          linarith [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
        have hsq_ge : 16 * (K_a + 1) / c_small ≤ Real.sqrt (Real.log (X : ℝ)) := by
          have h1' : (16 * (K_a + 1) / c_small + 1) ^ 2 ≤ Real.log (X : ℝ) :=
            le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge_thr
          have h2' := Real.sqrt_le_sqrt h1'
          rw [Real.sqrt_sq (by positivity)] at h2'; linarith
        have hsq_mul : 16 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) ≤ c_small * Real.log (X : ℝ) := by
          have h1' := mul_le_mul_of_nonneg_left hsq_ge (le_of_lt hc_small_pos)
          have hrew : c_small * (16 * (K_a + 1) / c_small) = 16 * (K_a + 1) := by
            field_simp [ne_of_gt hc_small_pos]
          rw [hrew] at h1'
          have h2' := mul_le_mul_of_nonneg_right h1' (Real.sqrt_nonneg (Real.log (X : ℝ)))
          rw [mul_assoc c_small, Real.mul_self_sqrt (le_of_lt hlogX_pos)] at h2'
          exact h2'
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hlogX_100])
        have hK_nn : 0 ≤ K_a := by positivity
        have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := log_two_gt_069
        have hlog2_hi : Real.log 2 < 7 / 10 := log_two_lt_070
        have ha_le_sq : (a : ℝ) ≤ 4 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) := by
          have h1 : Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by
            rw [div_le_iff₀ hlog2_pos]
            have hmul := mul_le_mul_of_nonneg_left (le_of_lt hlog2_lo)
              (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Real.sqrt_nonneg (Real.log (X : ℝ))))
            linarith only [hloglog_le, hmul, Real.sqrt_nonneg (Real.log (X : ℝ))]
          have h2 : K_a * (Real.log (Real.log (X : ℝ)) / Real.log 2) ≤
              K_a * (4 * Real.sqrt (Real.log (X : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hK_nn
          have hrew : K_a * (4 * Real.sqrt (Real.log (X : ℝ))) + 4 * Real.sqrt (Real.log (X : ℝ)) =
              4 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) := by ring
          linarith only [ha_ub, h2, hsq_ge1, hrew]
        have ha_csmall : (a : ℝ) ≤ (c_small / 2) * Real.log (n : ℝ) := by
          have hmul := mul_le_mul_of_nonneg_left hlogn_ge (le_of_lt hc_small_pos)
          have hrew1 : 4 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ)) =
              (1 / 4 : ℝ) * (16 * (K_a + 1) * Real.sqrt (Real.log (X : ℝ))) := by ring
          have hrew2 : c_small * (Real.log (X : ℝ) / 2) = (1 / 2 : ℝ) * (c_small * Real.log (X : ℝ)) := by ring
          have hrew3 : (c_small / 2) * Real.log (n : ℝ) = (1 / 2 : ℝ) * (c_small * Real.log (n : ℝ)) := by ring
          linarith only [ha_le_sq, hsq_mul, hmul, hrew1, hrew2, hrew3]
        have h3_csmall : (3 : ℝ) < (c_small / 2) * Real.log (n : ℝ) := by
          have h1 : 16 / c_small ≤ Real.log (X : ℝ) := by
            have := le_trans (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))) hlogX_ge_thr
            linarith only [this, show (0 : ℝ) ≤ 16 * Real.log (4 / 3 : ℝ) / ε by positivity]
          have h2 : 16 ≤ c_small * Real.log (X : ℝ) := by
            have := (div_le_iff₀ hc_small_pos).mp h1; linarith only [this]
          have hmul := mul_le_mul_of_nonneg_left hlogn_ge (le_of_lt hc_small_pos)
          have hrew1 : c_small * (Real.log (X : ℝ) / 2) = (1 / 2 : ℝ) * (c_small * Real.log (X : ℝ)) := by ring
          have hrew2 : (c_small / 2) * Real.log (n : ℝ) = (1 / 2 : ℝ) * (c_small * Real.log (n : ℝ)) := by ring
          linarith only [h2, hmul, hrew1, hrew2]
        have hcs_d6 : c_small ≤ δ / 6 := le_trans (min_le_left _ _) (min_le_right _ _)
        have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        have hcs_n_pos : 0 < (c_small / 2) * Real.log (n : ℝ) := by positivity
        refine ⟨?_, ?_⟩
        · have h1 := mul_le_mul_of_nonneg_right ha_csmall (le_of_lt hlog2_pos)
          have h2 := mul_lt_mul_of_pos_left hlog2_hi hcs_n_pos
          linarith only [h1, h2, hcs_n_pos]
        · rw [div_lt_iff₀ hlogn_pos]
          have hmul := mul_le_mul_of_nonneg_right hcs_d6 (le_of_lt hlogn_pos)
          have hrew : (c_small / 2) * Real.log (n : ℝ) + (c_small / 2) * Real.log (n : ℝ) =
              c_small * Real.log (n : ℝ) := by ring
          linarith only [ha_csmall, h3_csmall, hmul, hrew]
      -- Upper passage witness `m_+ := ⌈((1 - ε + 2 δ') / log(4/3)) log n⌉₊ ≤ T`.
      set mplus : ℕ := ⌈((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌉₊
      have hmplus_le_T : mplus ≤ T := by
        have h1 : (mplus : ℝ) < ((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (by linarith only [hε1, hδ'_pos]) (le_of_lt h43_pos))
            (le_of_lt hlogn_pos))
        have h2 : (1 : ℝ) ≤ (ε / (4 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ) := by
          have hbig : 16 * Real.log (4 / 3 : ℝ) / ε ≤ Real.log (X : ℝ) := by
            have := le_trans (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))) hlogX_ge_thr
            linarith only [this, show (0 : ℝ) ≤ 16 / c_small by positivity]
          have hmul : 16 * Real.log (4 / 3 : ℝ) ≤ ε * Real.log (X : ℝ) := by
            have := (div_le_iff₀ hε0).mp hbig; linarith only [this]
          have hdiv : 1 ≤ (ε / (4 * Real.log (4 / 3 : ℝ))) * (Real.log (X : ℝ) / 2) := by
            rw [div_mul_div_comm, one_le_div (by positivity)]
            linarith only [hmul, h43_pos]
          have hlog_mul := mul_le_mul_of_nonneg_left hlogn_ge
            (by positivity : 0 ≤ ε / (4 * Real.log (4 / 3 : ℝ)))
          linarith only [hdiv, hlog_mul]
        have hδ'_eps : 2 * δ' ≤ ε / 4 := by
          have : δ' ≤ ε / 8 := min_le_right _ _; linarith only [this]
        have hlt : (mplus : ℝ) ≤ ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) := by
          have hgap : (1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ) + ε / (4 * Real.log (4 / 3 : ℝ)) ≤
              (1 - ε / 2) / Real.log (4 / 3 : ℝ) := by
            have hrew1 : (1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ) + ε / (4 * Real.log (4 / 3 : ℝ)) =
                (1 - ε + 2 * δ' + ε / 4) / Real.log (4 / 3 : ℝ) := by
              field_simp [ne_of_gt h43_pos]
            rw [hrew1]
            exact div_le_div_of_nonneg_right (by linarith only [hδ'_eps]) (le_of_lt h43_pos)
          have hmul := mul_le_mul_of_nonneg_right hgap (le_of_lt hlogn_pos)
          have hrew : ((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ) + ε / (4 * Real.log (4 / 3 : ℝ))) *
              Real.log (n : ℝ) =
            ((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) +
              (ε / (4 * Real.log (4 / 3 : ℝ))) * Real.log (n : ℝ) := by ring
          linarith only [h1, h2, hmul, hrew]
        exact Nat.le_floor hlt
      -- At `mplus`, `S^{mplus}(N) < n^ε`, hence `reachesLe (n^ε) N` and `mstar ≤ mplus`.
      have hreach_syr : reachesLe ((n : ℝ) ^ ε) N := by
        refine ⟨mplus, ?_⟩
        have htr_p := (abs_lt.mp (htraj_ok mplus hmplus_le_T)).2
        have hmp_ge : ((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤ (mplus : ℝ) :=
          Nat.le_ceil _
        have hmul_p : 1 - ε + 2 * δ' ≤ (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (mplus : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hmp_ge (by positivity : 0 ≤ Real.log (4 / 3 : ℝ) / Real.log (n : ℝ))
          have hrew : (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) *
              (((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)) =
              1 - ε + 2 * δ' := by
            field_simp [ne_of_gt h43_pos, ne_of_gt hlogn_pos]
          linarith
        have hlog_lt : Real.log (syracuseIter mplus N : ℝ) < Real.log ((n : ℝ) ^ ε) := by
          rw [Real.log_rpow hn_pos]
          have h1 : Real.log (syracuseIter mplus N : ℝ) / Real.log (n : ℝ) < ε := by linarith
          exact (div_lt_iff₀ hlogn_pos).mp h1
        exact le_of_lt ((Real.log_lt_log_iff (Nat.cast_pos.mpr (syracuseIter_pos_flln hN1 mplus))
          (Real.rpow_pos_of_pos hn_pos _)).mp hlog_lt)
      have hreach_col : collatzReachesLe ((n : ℝ) ^ ε) n :=
        (collatzReachesLe_iff_reachesLe_stripTwos hn1).mpr hreach_syr
      set mstar : ℕ := firstPassageTime ((n : ℝ) ^ ε) N
      have hmstar_le_mplus : mstar ≤ mplus := by
        unfold mstar firstPassageTime
        rw [dite_eq_left hreach_syr]
        have htr_p := (abs_lt.mp (htraj_ok mplus hmplus_le_T)).2
        have hmp_ge : ((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) ≤ (mplus : ℝ) :=
          Nat.le_ceil _
        have hmul_p : 1 - ε + 2 * δ' ≤ (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (mplus : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_left hmp_ge (by positivity : 0 ≤ Real.log (4 / 3 : ℝ) / Real.log (n : ℝ))
          have hrew : (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) *
              (((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)) =
              1 - ε + 2 * δ' := by
            field_simp [ne_of_gt h43_pos, ne_of_gt hlogn_pos]
          linarith
        have hlog_lt : Real.log (syracuseIter mplus N : ℝ) < Real.log ((n : ℝ) ^ ε) := by
          rw [Real.log_rpow hn_pos]
          have h1 : Real.log (syracuseIter mplus N : ℝ) / Real.log (n : ℝ) < ε := by linarith
          exact (div_lt_iff₀ hlogn_pos).mp h1
        exact Nat.find_min' hreach_syr (le_of_lt
          ((Real.log_lt_log_iff (Nat.cast_pos.mpr (syracuseIter_pos_flln hN1 mplus))
            (Real.rpow_pos_of_pos hn_pos _)).mp hlog_lt))
      have hmstar_le_T : mstar ≤ T := le_trans hmstar_le_mplus hmplus_le_T
      -- Report O Note 2: derive `1 ≤ mstar` directly from `log(stripTwos n) > ε log n` (valid for ALL `δ > 0`)!
      have hmstar_ge1 : 1 ≤ mstar := by
        have hlogN_eq : Real.log (N : ℝ) = Real.log (n : ℝ) - (a : ℝ) * Real.log 2 := by
          have hmul : (2 : ℝ) ^ a * (N : ℝ) = (n : ℝ) := by exact_mod_cast twoVal_mul_stripTwos n
          have h := congrArg Real.log hmul
          rw [Real.log_mul (by positivity) (ne_of_gt hN_pos), Real.log_pow] at h; linarith
        have hcs_1me : c_small ≤ 1 - ε := le_trans (min_le_left _ _) (min_le_left _ _)
        have hlogN_gt : Real.log ((n : ℝ) ^ ε) < Real.log (N : ℝ) := by
          rw [Real.log_rpow hn_pos]
          have hmul := mul_le_mul_of_nonneg_right hcs_1me (le_of_lt hlogn_pos)
          have hrew : (c_small / 2) * Real.log (n : ℝ) = (1 / 2 : ℝ) * (c_small * Real.log (n : ℝ)) := by ring
          have h1me_pos : 0 < (1 - ε) * Real.log (n : ℝ) := mul_pos (by linarith only [hε1]) hlogn_pos
          linarith only [hlogN_eq, ha_small.1, hmul, hrew, h1me_pos]
        have hN_gt : (n : ℝ) ^ ε < (N : ℝ) :=
          (Real.log_lt_log_iff (Real.rpow_pos_of_pos hn_pos _) hN_pos).mp hlogN_gt
        by_contra h0
        have hm0 : mstar = 0 := by omega
        have hle := firstPassageLoc_le hreach_syr
        rw [firstPassageLoc_eq_syracuseIter hreach_syr, show firstPassageTime ((n : ℝ) ^ ε) N = 0 from hm0,
          syracuseIter_zero] at hle
        linarith only [hN_gt, hle]
      -- Two-sided Syracuse hitting-time concentration within `δ / 6`!
      have hsyr_tight : |(mstar : ℝ) / Real.log (n : ℝ) - (1 - ε) / Real.log (4 / 3 : ℝ)| < δ / 6 := by
        have hδ'_d6 : 2 * δ' / Real.log (4 / 3 : ℝ) ≤ δ / 12 := by
          have h1 : δ' ≤ δ * Real.log (4 / 3 : ℝ) / 24 := min_le_left _ _
          rw [div_le_iff₀ h43_pos]; linarith only [h1]
        have h1_d12 : 1 / Real.log (n : ℝ) < δ / 12 := by
          have h1 : 64 / (δ * Real.log (4 / 3 : ℝ)) ≤ Real.log (X : ℝ) :=
            le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
              hlogX_ge_thr
          have h43_le1 : Real.log (4 / 3 : ℝ) ≤ 1 := le_trans log_four_thirds_le_third_flln (by norm_num)
          have h2 : 64 ≤ δ * Real.log (4 / 3 : ℝ) * Real.log (X : ℝ) := by
            have := (div_le_iff₀ (by positivity)).mp h1; linarith only [this]
          have h3 : δ * Real.log (4 / 3 : ℝ) * Real.log (X : ℝ) ≤ δ * Real.log (X : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left h43_le1 (le_of_lt hδ)
            have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hlogX_pos)
            linarith only [hmul2]
          have h4 := mul_le_mul_of_nonneg_left hlogn_ge (le_of_lt hδ)
          have hrew : δ * (Real.log (X : ℝ) / 2) = (1 / 2 : ℝ) * (δ * Real.log (X : ℝ)) := by ring
          rw [div_lt_iff₀ hlogn_pos]
          linarith only [h2, h3, h4, hrew]
        rw [abs_lt]
        constructor
        · -- Lower bound: `mstar / log n > (1 - ε) / log(4/3) - δ / 6`.
          have htr_m := (abs_lt.mp (htraj_ok mstar hmstar_le_T)).1
          have hspec : (syracuseIter mstar N : ℝ) ≤ (n : ℝ) ^ ε := by
            rw [← firstPassageLoc_eq_syracuseIter hreach_syr]; exact firstPassageLoc_le hreach_syr
          have hlog_le : Real.log (syracuseIter mstar N : ℝ) / Real.log (n : ℝ) ≤ ε := by
            rw [div_le_iff₀ hlogn_pos]
            have h := Real.log_le_log (Nat.cast_pos.mpr (syracuseIter_pos_flln hN1 mstar)) hspec
            rwa [Real.log_rpow hn_pos] at h
          have hmul_lo : 1 - ε - δ' < (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (mstar : ℝ) := by
            linarith only [htr_m, hlog_le]
          have hdiv_lo : (1 - ε - δ') / Real.log (4 / 3 : ℝ) < (mstar : ℝ) / Real.log (n : ℝ) := by
            rw [div_lt_iff₀ h43_pos]
            have hrew : (mstar : ℝ) / Real.log (n : ℝ) * Real.log (4 / 3 : ℝ) =
                (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (mstar : ℝ) := by ring
            linarith only [hmul_lo, hrew]
          have hrew_sub : (1 - ε - δ') / Real.log (4 / 3 : ℝ) =
              (1 - ε) / Real.log (4 / 3 : ℝ) - δ' / Real.log (4 / 3 : ℝ) := by ring
          have hδ'_div : δ' / Real.log (4 / 3 : ℝ) ≤ δ / 12 := by
            have hpos : 0 < δ' / Real.log (4 / 3 : ℝ) := by positivity
            have hrew2 : 2 * δ' / Real.log (4 / 3 : ℝ) = 2 * (δ' / Real.log (4 / 3 : ℝ)) := by ring
            linarith only [hδ'_d6, hpos, hrew2]
          linarith only [hdiv_lo, hrew_sub, hδ'_div, hδ]
        · -- Upper bound: `mstar ≤ mplus < ((1 - ε + 2 δ') / log(4/3)) log n + 1`.
          have hmp_lt : (mplus : ℝ) <
              ((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) + 1 :=
            Nat.ceil_lt_add_one (mul_nonneg (div_nonneg (by linarith only [hε1, hδ'_pos]) (le_of_lt h43_pos))
              (le_of_lt hlogn_pos))
          have hmstar_lt : (mstar : ℝ) <
              ((1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) + 1 :=
            lt_of_le_of_lt (Nat.cast_le.mpr hmstar_le_mplus) hmp_lt
          have hdiv_lt : (mstar : ℝ) / Real.log (n : ℝ) <
              (1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ) + 1 / Real.log (n : ℝ) := by
            have h := (div_lt_div_iff_of_pos_right hlogn_pos).mpr hmstar_lt
            rw [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlogn_pos)] at h
            exact h
          have hrew_add : (1 - ε + 2 * δ') / Real.log (4 / 3 : ℝ) =
              (1 - ε) / Real.log (4 / 3 : ℝ) + 2 * δ' / Real.log (4 / 3 : ℝ) := by ring
          linarith
      -- Two-sided full Collatz hitting-time concentration via exact deterministic sandwich (Lemma 1.4)!
      have hcol_tight :
          |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
            3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ := by
        have hup_nat := collatzFirstPassageTime_le_add_syracuseCollatzSteps hn1 hreach_syr
        have hlo_nat := add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime hn1 hreach_syr hmstar_ge1
        rw [syracuseCollatzSteps_eq_add_sum] at hup_nat hlo_nat
        have hdev_m := abs_le.mp (hsum_ok mstar hmstar_le_T)
        have hdev_p := abs_le.mp (hsum_ok (mstar - 1) (by omega))
        have hup_R : (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) ≤
            (a : ℝ) + 3 * (mstar : ℝ) + η * Real.log (n : ℝ) := by
          have h1 : (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) ≤
              (a : ℝ) + ((mstar : ℝ) + ((syracuseVals mstar N).sum : ℝ)) := by
            exact_mod_cast hup_nat
          linarith
        have hlo_R : (a : ℝ) + 3 * (mstar : ℝ) - 3 - η * Real.log (n : ℝ) <
            (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) := by
          have h1 : (a : ℝ) + (((mstar - 1 : ℕ) : ℝ) + ((syracuseVals (mstar - 1) N).sum : ℝ)) <
              (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) := by
            exact_mod_cast hlo_nat
          have hpred : ((mstar - 1 : ℕ) : ℝ) = (mstar : ℝ) - 1 := by
            rw [Nat.cast_sub hmstar_ge1, Nat.cast_one]
          rw [hpred] at h1 hdev_p
          linarith
        have hη_d6 : η ≤ δ / 6 := min_le_left _ _
        have hsyr_abs := abs_lt.mp hsyr_tight
        have hup_div : (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) ≤
            (a : ℝ) / Real.log (n : ℝ) + 3 * ((mstar : ℝ) / Real.log (n : ℝ)) + η := by
          have h := div_le_div_of_nonneg_right hup_R (le_of_lt hlogn_pos)
          rw [add_div, add_div, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt hlogn_pos)] at h
          exact h
        have hlo_div :
            3 * ((mstar : ℝ) / Real.log (n : ℝ)) - 3 / Real.log (n : ℝ) - η <
              (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) := by
          have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
          have h1 : 3 * (mstar : ℝ) - 3 - η * Real.log (n : ℝ) <
              (collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) := by linarith
          have h := (div_lt_div_iff_of_pos_right hlogn_pos).mpr h1
          rw [sub_div, sub_div, mul_div_assoc, mul_div_cancel_right₀ _ (ne_of_gt hlogn_pos)] at h
          exact h
        have ha_div : (a : ℝ) / Real.log (n : ℝ) < δ / 6 := by
          have h1 : (a : ℝ) / Real.log (n : ℝ) ≤ ((a : ℝ) + 3) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogn_pos)
          linarith [ha_small.2]
        have h3_div : 3 / Real.log (n : ℝ) < δ / 6 := by
          have h1 : 3 / Real.log (n : ℝ) ≤ ((a : ℝ) + 3) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (a : ℝ) by positivity])
              (le_of_lt hlogn_pos)
          linarith [ha_small.2]
        rw [abs_lt]
        have h3mul : 3 * (1 - ε) / Real.log (4 / 3 : ℝ) = 3 * ((1 - ε) / Real.log (4 / 3 : ℝ)) := by ring
        rw [h3mul]
        constructor <;> linarith
      refine ⟨hreach_syr, hreach_col, ?_, hcol_tight⟩
      linarith [hsyr_tight]
  have hcard : (BadHT.card : ℝ) ≤ (BadPS.card : ℝ) + (BadTR.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have h1 := hps X (by omega)
  have h2 := htr X (by omega)
  have hsum : C_ps * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C_tr * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
      (C_ps + C_tr) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
  linarith

/-- Standalone Syracuse two-sided `n^ε` hitting-time concentration (`(1 - ε) / log(4/3)`). -/
theorem tao_hitting_time_rpow_syracuse_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        |(firstPassageTime ((n : ℝ) ^ ε) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
          (1 - ε) / Real.log (4 / 3 : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C, hC, hmain⟩ := tao_hitting_time_rpow_superpoly hε0 hε1 hδ A
  refine ⟨C, hC, fun X hX => le_trans ?_ (hmain X hX)⟩
  exact_mod_cast Finset.card_le_card (fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun h => hn.2 ⟨h.1, h.2.2.1⟩⟩)

/-- Standalone full-Collatz two-sided `n^ε` hitting-time concentration (`3(1 - ε) / log(4/3)`). -/
theorem tao_hitting_time_rpow_collatz_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        |(collatzFirstPassageTime ((n : ℝ) ^ ε) n : ℝ) / Real.log (n : ℝ) -
          3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C, hC, hmain⟩ := tao_hitting_time_rpow_superpoly hε0 hε1 hδ A
  refine ⟨C, hC, fun X hX => le_trans ?_ (hmain X hX)⟩
  exact_mod_cast Finset.card_le_card (fun n hn => by
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun h => hn.2 ⟨h.2.1, h.2.2.2⟩⟩)

/-- Helper: lift any superpolynomial exception bound on `Icc 2 X` to any arithmetic progression
`n ↦ a * n + b` (`a ≥ 1`, `b : ℕ`). -/
private theorem superpoly_ap_lift {P : ℕ → Prop} [DecidablePred P] {A : ℕ} {C : ℝ} (hC : 0 < C)
    (hmain : ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter P).card : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
    {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∃ C_ap : ℝ, 0 < C_ap ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => P (a * n + b))).card : ℝ) ≤
        C_ap * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  refine ⟨C * ((a + b : ℕ) : ℝ), by positivity, fun X hX => ?_⟩
  set Y : ℕ := (a + b) * X
  have hY_ge_X : X ≤ Y := by dsimp only [Y]; nlinarith
  have hY2 : 2 ≤ Y := le_trans hX hY_ge_X
  have hcard_nat : ((Finset.Icc 2 X).filter (fun n : ℕ => P (a * n + b))).card ≤
      ((Finset.Icc 2 Y).filter P).card := by
    refine Finset.card_le_card_of_injOn (fun n => a * n + b) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      refine ⟨⟨by nlinarith, ?_⟩, hn.2⟩
      dsimp only [Y]; nlinarith
    · intro n₁ _ n₂ _ heq
      dsimp only at heq
      have hmul : a * n₁ = a * n₂ := Nat.add_right_cancel heq
      exact Nat.eq_of_mul_eq_mul_left ha hmul
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog_le : Real.log (X : ℝ) ≤ Real.log (Y : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hY_ge_X)
  have hpow_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (Y : ℝ)) ^ A :=
    pow_le_pow_left₀ (le_of_lt hlogX_pos) hlog_le A
  calc
    (((Finset.Icc 2 X).filter (fun n => P (a * n + b))).card : ℝ)
        ≤ (((Finset.Icc 2 Y).filter P).card : ℝ) := Nat.cast_le.mpr hcard_nat
    _ ≤ C * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := hmain Y hY2
    _ ≤ C * (Y : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le
    _ = (C * ((a + b : ℕ) : ℝ)) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          dsimp only [Y]; push_cast; ring

/-- **Corollary 1.12(1) (Uniform Trajectory FLLN along Every Arithmetic Progression `a n + b`)**. -/
theorem tao_flln_uniform_trajectory_ap_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log ((a * n + b : ℕ) : ℝ)⌋₊,
          |Real.log (syracuseIter m (stripTwos (a * n + b)) : ℝ) / Real.log ((a * n + b : ℕ) : ℝ) -
            (1 - (Real.log (4 / 3 : ℝ) / Real.log ((a * n + b : ℕ) : ℝ)) * (m : ℝ))| < δ) ∧
        (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log ((a * n + b : ℕ) : ℝ)⌋₊,
          (syracuseIter m (stripTwos (a * n + b)) : ℝ) ≤ ((a * n + b : ℕ) : ℝ) ^ (1 + δ))))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C, hC, hmain⟩ := tao_flln_uniform_trajectory_superpoly hε0 hε1 hδ A
  exact superpoly_ap_lift
    (P := fun m0 : ℕ => ¬ (
      (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (m0 : ℝ)⌋₊,
        |Real.log (syracuseIter m (stripTwos m0) : ℝ) / Real.log (m0 : ℝ) -
          (1 - (Real.log (4 / 3 : ℝ) / Real.log (m0 : ℝ)) * (m : ℝ))| < δ) ∧
      (∀ m ≤ ⌊((1 - ε) / Real.log (4 / 3 : ℝ)) * Real.log (m0 : ℝ)⌋₊,
        (syracuseIter m (stripTwos m0) : ℝ) ≤ (m0 : ℝ) ^ (1 + δ))))
    hC hmain ha b

/-- **Corollary 1.12(1b) (Exact Two-Sided `n^ε` Hitting Times along Every Arithmetic Progression `a n + b`)**. -/
theorem tao_hitting_time_rpow_ap_superpoly {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ : 0 < δ) (A : ℕ) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        reachesLe (((a * n + b : ℕ) : ℝ) ^ ε) (stripTwos (a * n + b)) ∧
        collatzReachesLe (((a * n + b : ℕ) : ℝ) ^ ε) (a * n + b) ∧
        |(firstPassageTime (((a * n + b : ℕ) : ℝ) ^ ε) (stripTwos (a * n + b)) : ℝ) /
            Real.log ((a * n + b : ℕ) : ℝ) -
          (1 - ε) / Real.log (4 / 3 : ℝ)| < δ ∧
        |(collatzFirstPassageTime (((a * n + b : ℕ) : ℝ) ^ ε) (a * n + b) : ℝ) /
            Real.log ((a * n + b : ℕ) : ℝ) -
          3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ))).card : ℝ) ≤
        C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  obtain ⟨C, hC, hmain⟩ := tao_hitting_time_rpow_superpoly hε0 hε1 hδ A
  exact superpoly_ap_lift
    (P := fun m0 : ℕ => ¬ (
      reachesLe ((m0 : ℝ) ^ ε) (stripTwos m0) ∧
      collatzReachesLe ((m0 : ℝ) ^ ε) m0 ∧
      |(firstPassageTime ((m0 : ℝ) ^ ε) (stripTwos m0) : ℝ) / Real.log (m0 : ℝ) -
        (1 - ε) / Real.log (4 / 3 : ℝ)| < δ ∧
      |(collatzFirstPassageTime ((m0 : ℝ) ^ ε) m0 : ℝ) / Real.log (m0 : ℝ) -
        3 * (1 - ε) / Real.log (4 / 3 : ℝ)| < δ))
    hC hmain ha b

/-- Helper: any predicate failing on `O(X / log X)` integers in `Icc 2 X` holds with `HasNatDensityOne`. -/
theorem hasNatDensityOne_of_Icc2_log_saving {P : ℕ → Prop} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 2 X).filter (fun n => ¬ P n)).card : ℝ) ≤ C * (X : ℝ) / Real.log (X : ℝ)) :
    HasNatDensityOne P := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg _)
  apply le_of_forall_pos_le_add
  intro ρ hρ
  set X₀ : ℕ := max 3 (max (⌈2 / ρ⌉₊ + 1) (⌈Real.exp (2 * C / ρ)⌉₊ + 1))
  have hle : upperNatDensity (fun n => ¬ P n) ≤ ρ := by
    apply upperNatDensity_le_of_eventually
    refine ⟨X₀, fun X hX => ?_⟩
    have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsub : (Finset.Icc 1 X).filter (fun n => ¬ P n) ⊆
        {1} ∪ (Finset.Icc 2 X).filter (fun n => ¬ P n) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hn ⊢
      by_cases h1 : n = 1
      · exact Or.inl h1
      · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have hcard_le : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
        1 + C * (X : ℝ) / Real.log (X : ℝ) := by
      have hnat : ((Finset.Icc 1 X).filter (fun n => ¬ P n)).card ≤
          1 + ((Finset.Icc 2 X).filter (fun n => ¬ P n)).card := by
        have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        simpa using h1
      have hR : (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) ≤
          1 + (((Finset.Icc 2 X).filter (fun n => ¬ P n)).card : ℝ) := by exact_mod_cast hnat
      have hb := hbound X (by omega)
      linarith only [hR, hb]
    have h1_X : 1 / (X : ℝ) ≤ ρ / 2 := by
      have h1 : 2 / ρ ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
          have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX; omega))
      rw [div_le_iff₀ hX_pos]
      have h2 := (div_le_iff₀ hρ).mp h1
      linarith only [h2]
    have hC_log : C / Real.log (X : ℝ) ≤ ρ / 2 := by
      have h1 : Real.exp (2 * C / ρ) ≤ (X : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (by
          have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX; omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rw [Real.log_exp] at h2
      rw [div_le_iff₀ hlogX_pos]
      have h3 := (div_le_iff₀ hρ).mp h2
      linarith only [h3]
    unfold natRatio
    have hrew : (1 + C * (X : ℝ) / Real.log (X : ℝ)) / (X : ℝ) =
        1 / (X : ℝ) + C / Real.log (X : ℝ) := by
      field_simp [ne_of_gt hX_pos, ne_of_gt hlogX_pos]
    refine le_trans (div_le_div_of_nonneg_right ?_ (le_of_lt hX_pos))
      (by linarith only [hrew, h1_X, hC_log])
    exact le_trans (le_of_eq (by congr 2; ext n; simp)) hcard_le
  linarith only [hle]

/-- **Corollary 1.12(2) (General Power Scale `f(n) ~ n^α`, `α ∈ (0, 1)`, Natural Density 1)**:
for every `α ∈ (0, 1)`, every `f : ℕ → ℝ` with `Real.log (max 1 (f n)) / Real.log n → α`, and
every `δ > 0`, BOTH Syracuse (`(1 - α) / log(4/3)`) and full Collatz (`3(1 - α) / log(4/3)`)
hitting times concentrate within `± δ` in `HasNatDensityOne`. -/
theorem tao_hitting_time_general_rpow_natDensityOne {α δ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hδ : 0 < δ) {f : ℕ → ℝ}
    (hf : Filter.Tendsto (fun n : ℕ => Real.log (max 1 (f n)) / Real.log (n : ℝ))
      Filter.atTop (nhds α)) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      collatzReachesLe (f n) n ∧
      |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - α) / Real.log (4 / 3 : ℝ)| < δ ∧
      |(collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) -
        3 * (1 - α) / Real.log (4 / 3 : ℝ)| < δ) := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := lt_trans (by norm_num) log_four_thirds_gt_quarter
  set η : ℝ := min (min (α / 2) ((1 - α) / 2)) (δ * Real.log (4 / 3 : ℝ) / 8)
  have hη_pos : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
  have hlo0 : 0 < α - η := by have : η ≤ α / 2 := le_trans (min_le_left _ _) (min_le_left _ _); linarith
  have hlo1 : α - η < 1 := by linarith
  have hhi0 : 0 < α + η := by linarith
  have hhi1 : α + η < 1 := by
    have : η ≤ (1 - α) / 2 := le_trans (min_le_left _ _) (min_le_right _ _); linarith
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hf) (η / 2) (by positivity)
  obtain ⟨C₁, hC₁, hht_lo⟩ :=
    tao_hitting_time_rpow_superpoly (ε := α - η) (δ := δ / 2) hlo0 hlo1 (by positivity) 1
  obtain ⟨C₂, hC₂, hht_hi⟩ :=
    tao_hitting_time_rpow_superpoly (ε := α + η) (δ := δ / 2) hhi0 hhi1 (by positivity) 1
  let B_lo : ℕ → Prop := fun n : ℕ => ¬ (
      reachesLe ((n : ℝ) ^ (α - η)) (stripTwos n) ∧
      collatzReachesLe ((n : ℝ) ^ (α - η)) n ∧
      |(firstPassageTime ((n : ℝ) ^ (α - η)) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - (α - η)) / Real.log (4 / 3 : ℝ)| < δ / 2 ∧
      |(collatzFirstPassageTime ((n : ℝ) ^ (α - η)) n : ℝ) / Real.log (n : ℝ) -
        3 * (1 - (α - η)) / Real.log (4 / 3 : ℝ)| < δ / 2)
  let B_hi : ℕ → Prop := fun n : ℕ => ¬ (
      reachesLe ((n : ℝ) ^ (α + η)) (stripTwos n) ∧
      collatzReachesLe ((n : ℝ) ^ (α + η)) n ∧
      |(firstPassageTime ((n : ℝ) ^ (α + η)) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - (α + η)) / Real.log (4 / 3 : ℝ)| < δ / 2 ∧
      |(collatzFirstPassageTime ((n : ℝ) ^ (α + η)) n : ℝ) / Real.log (n : ℝ) -
        3 * (1 - (α + η)) / Real.log (4 / 3 : ℝ)| < δ / 2)
  have hD₁ : upperNatDensity B_lo = 0 := by
    rw [upperNatDensity_eq_zero_iff, ← hasNatDensityOne_iff_compl_zero]
    exact hasNatDensityOne_of_Icc2_log_saving hC₁ (fun X hX => by simpa [B_lo] using hht_lo X hX)
  have hD₂ : upperNatDensity B_hi = 0 := by
    rw [upperNatDensity_eq_zero_iff, ← hasNatDensityOne_iff_compl_zero]
    exact hasNatDensityOne_of_Icc2_log_saving hC₂ (fun X hX => by simpa [B_hi] using hht_hi X hX)
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  apply le_antisymm _ (upperNatDensity_nonneg _)
  have hor := upperNatDensity_or_le B_lo B_hi
  have hmono : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (f n) (stripTwos n) ∧
      collatzReachesLe (f n) n ∧
      |(firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - α) / Real.log (4 / 3 : ℝ)| < δ ∧
      |(collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) -
        3 * (1 - α) / Real.log (4 / 3 : ℝ)| < δ)) ≤
    upperNatDensity (fun n => B_lo n ∨ B_hi n) := by
    apply upperNatDensity_mono_eventually (N₀ := max N₀ 3)
    intro n hn hbad
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨hr_lo, hcr_lo, hsyr_lo, hcol_lo⟩, ⟨hr_hi, hcr_hi, hsyr_hi, hcol_hi⟩⟩
    apply hbad
    have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hd := hN₀ n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq, abs_lt] at hd
    have hlogf_lo : (α - η) * Real.log (n : ℝ) < Real.log (max 1 (f n)) := by
      have h1 : α - η < Real.log (max 1 (f n)) / Real.log (n : ℝ) := by linarith
      exact (lt_div_iff₀ hlogn_pos).mp h1
    have hlogf_hi : Real.log (max 1 (f n)) < (α + η) * Real.log (n : ℝ) := by
      have h1 : Real.log (max 1 (f n)) / Real.log (n : ℝ) < α + η := by linarith
      exact (div_lt_iff₀ hlogn_pos).mp h1
    have hmax_pos : 0 < max 1 (f n) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmax_gt1 : 1 < max 1 (f n) := by
      have : Real.log 1 < Real.log (max 1 (f n)) := by
        rw [Real.log_one]; exact lt_trans (mul_pos hlo0 hlogn_pos) hlogf_lo
      exact (Real.log_lt_log_iff zero_lt_one hmax_pos).mp this
    have hf_eq : max 1 (f n) = f n := max_eq_right (by
      by_contra hlt; push Not at hlt; rw [max_eq_left (le_of_lt hlt)] at hmax_gt1; linarith)
    rw [hf_eq] at hlogf_lo hlogf_hi hmax_pos
    have hf_lo : (n : ℝ) ^ (α - η) ≤ f n := by
      rw [← Real.log_rpow hn_pos] at hlogf_lo
      exact le_of_lt ((Real.log_lt_log_iff (Real.rpow_pos_of_pos hn_pos _) hmax_pos).mp hlogf_lo)
    have hf_hi : f n ≤ (n : ℝ) ^ (α + η) := by
      rw [← Real.log_rpow hn_pos] at hlogf_hi
      exact le_of_lt ((Real.log_lt_log_iff hmax_pos (Real.rpow_pos_of_pos hn_pos _)).mp hlogf_hi)
    have hrf : reachesLe (f n) (stripTwos n) := by
      rcases hr_lo with ⟨k, hk⟩; exact ⟨k, le_trans hk hf_lo⟩
    have hcrf : collatzReachesLe (f n) n := by
      rcases hcr_lo with ⟨k, hk⟩; exact ⟨k, le_trans hk hf_lo⟩
    have hsyr_mono_hi : firstPassageTime (f n) (stripTwos n) ≤
        firstPassageTime ((n : ℝ) ^ (α - η)) (stripTwos n) :=
      firstPassageTime_anti hf_lo hr_lo
    have hsyr_mono_lo : firstPassageTime ((n : ℝ) ^ (α + η)) (stripTwos n) ≤
        firstPassageTime (f n) (stripTwos n) :=
      firstPassageTime_anti hf_hi hrf
    have hcol_mono_hi : collatzFirstPassageTime (f n) n ≤
        collatzFirstPassageTime ((n : ℝ) ^ (α - η)) n :=
      collatzFirstPassageTime_anti hf_lo hcr_lo
    have hcol_mono_lo : collatzFirstPassageTime ((n : ℝ) ^ (α + η)) n ≤
        collatzFirstPassageTime (f n) n :=
      collatzFirstPassageTime_anti hf_hi hcrf
    have hη_bound : 3 * η / Real.log (4 / 3 : ℝ) < δ / 2 := by
      have h1 : η ≤ δ * Real.log (4 / 3 : ℝ) / 8 := min_le_right _ _
      rw [div_lt_iff₀ h43_pos]; linarith
    have hsyr_lo' := (abs_lt.mp hsyr_lo).2
    have hsyr_hi' := (abs_lt.mp hsyr_hi).1
    have hcol_lo' := (abs_lt.mp hcol_lo).2
    have hcol_hi' := (abs_lt.mp hcol_hi).1
    have hdiv_syr_hi : (firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) ≤
        (firstPassageTime ((n : ℝ) ^ (α - η)) (stripTwos n) : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hsyr_mono_hi) (le_of_lt hlogn_pos)
    have hdiv_syr_lo : (firstPassageTime ((n : ℝ) ^ (α + η)) (stripTwos n) : ℝ) / Real.log (n : ℝ) ≤
        (firstPassageTime (f n) (stripTwos n) : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hsyr_mono_lo) (le_of_lt hlogn_pos)
    have hdiv_col_hi : (collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) ≤
        (collatzFirstPassageTime ((n : ℝ) ^ (α - η)) n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcol_mono_hi) (le_of_lt hlogn_pos)
    have hdiv_col_lo : (collatzFirstPassageTime ((n : ℝ) ^ (α + η)) n : ℝ) / Real.log (n : ℝ) ≤
        (collatzFirstPassageTime (f n) n : ℝ) / Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hcol_mono_lo) (le_of_lt hlogn_pos)
    have hrew1 : (1 - (α - η)) / Real.log (4 / 3 : ℝ) =
        (1 - α) / Real.log (4 / 3 : ℝ) + η / Real.log (4 / 3 : ℝ) := by ring
    have hrew2 : (1 - (α + η)) / Real.log (4 / 3 : ℝ) =
        (1 - α) / Real.log (4 / 3 : ℝ) - η / Real.log (4 / 3 : ℝ) := by ring
    have hrew3 : 3 * (1 - (α - η)) / Real.log (4 / 3 : ℝ) =
        3 * (1 - α) / Real.log (4 / 3 : ℝ) + 3 * η / Real.log (4 / 3 : ℝ) := by ring
    have hrew4 : 3 * (1 - (α + η)) / Real.log (4 / 3 : ℝ) =
        3 * (1 - α) / Real.log (4 / 3 : ℝ) - 3 * η / Real.log (4 / 3 : ℝ) := by ring
    have hη1 : η / Real.log (4 / 3 : ℝ) < δ / 2 := by
      have hpos : 0 < η / Real.log (4 / 3 : ℝ) := by positivity
      have h3eq : 3 * η / Real.log (4 / 3 : ℝ) = 3 * (η / Real.log (4 / 3 : ℝ)) := by ring
      linarith only [hη_bound, hpos, h3eq]
    refine ⟨hrf, hcrf, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  linarith

end TrajectoryAndHittingTimes

end
