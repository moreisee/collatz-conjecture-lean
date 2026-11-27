module

public import Collatz.Terras
public import Collatz.StoppingTimeEquality
public import Collatz.StoppingTimePowerSaving
public import Collatz.StoppingTimeSpectrum
public import Collatz.CollatzLargeAndModerateDeviations

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Exact All-Order Moments, Exponential MGF Phase Transition, Empirical Convergence, and Certified Quantitative Brackets for the Terras Stopping Time

Building on `Collatz.Terras`, `Collatz.StoppingTimeEquality`, `Collatz.StoppingTimePowerSaving`,
`Collatz.StoppingTimeSpectrum`, and `Collatz.CollatzLargeAndModerateDeviations`, this module
establishes the complete unconditional moment and exponential moment-generating-function theory
for the Terras stopping time using purely finite sums and order-theoretic `sSup`:

1. **§1 Exact All-Order Moments & Exact Variance (`terrasMoment p`, `terrasVar`)**:
   - Finite truncated moments `terrasMomentTrunc p M := ∑ k ∈ Finset.range M, (k : ℝ)^p * terrasDensity k`
     and exact moments `terrasMoment p := sSup (Set.range (terrasMomentTrunc p))`.
   - Unconditional finiteness `terrasMomentTrunc_bddAbove` and convergence `tendsto_terrasMomentTrunc`
     for EVERY order `p : ℕ`.
   - Normalization `terrasMoment_zero : terrasMoment 0 = 1`.
   - Exact finite Abel summation identities for first and second moments, yielding
     `terrasMoment_one_eq_sum_tail` (`∑ k ∈ Finset.range M, terrasTailDensity k → terrasMoment 1`)
     and `terrasMoment_two_eq_sum_tail`
     (`∑ k ∈ Finset.range M, (2 * k + 1) * terrasTailDensity k → terrasMoment 2`).
   - Exact variance `terrasVar := terrasMoment 2 - (terrasMoment 1)^2` and strict positivity
     `terrasVar_pos : 0 < terrasVar`.
2. **§2 Exact Exponential MGF Phase Transition at `t_c = binRate (Real.log 2 / Real.log 3)`**:
   - Truncated MGF `terrasMGFTrunc t M := ∑ k ∈ Finset.range M, Real.exp (t * k) * terrasDensity k`
     and exact MGF `terrasMGF t := sSup (Set.range (terrasMGFTrunc t))`.
   - Sharp positive critical exponent bounds `0 < binRate (Real.log 2 / Real.log 3)` and
     `binRate (Real.log 2 / Real.log 3) < (1 / 10) * Real.log 2`.
   - Subcritical convergence `tendsto_terrasMGFTrunc_of_lt` for ALL `t < binRate (Real.log 2 / Real.log 3)`.
   - Supercritical divergence `terrasMGFTrunc_tendsto_atTop_of_gt` for ALL `t > binRate (Real.log 2 / Real.log 3)`.
   - Master phase-transition dichotomy `terrasMGF_phase_transition`.
3. **§3 Empirical `[1, X]` Moment & MGF Convergence (Both `coeffStoppingTime` and `stoppingTime`)**:
   - Capped stopping times `cappedCoeffStop K n` and `cappedRealStop K n` along the sub-Terras
     horizon `capHorizon c X := Nat.floor (c * (Real.log X / Real.log 2))` (`0 < c < 1 / 2`).
   - All-order empirical moment convergence (`→ terrasMoment p`), empirical mean convergence
     (`→ terrasMoment 1`), and empirical variance convergence (`→ terrasVar`) for BOTH
     `coeffStoppingTime` and the real stopping time `stoppingTime`.
   - Exact empirical MGF phase transition on `[1, X]`: convergence to `terrasMGF t` for ALL
     `t < binRate (Real.log 2 / Real.log 3)` and divergence to `+∞` for ALL
     `t > binRate (Real.log 2 / Real.log 3)`, for BOTH `coeffStoppingTime` and `stoppingTime`.
4. **§4 Certified Pure-Kernel Quantitative Brackets for `E[σ]` & `Var(σ)`**:
   - Exact rational evaluation of `terrasCumDensity 26`, `terrasTailDensity 26`,
     `terrasMomentTrunc 1 27`, and `terrasMomentTrunc 2 27` from `StoppingTimeSpectrum.oeis_A076227_table`.
   - Combined with `one_sub_terrasCumDensity_le` (`rhoHalf < 483 / 500`), proves pure-kernel
     two-sided brackets `3258 / 1000 < terrasMoment 1 < 517 / 100`,
     `3311 / 100 < terrasMoment 2 < 387`, and `2249 / 100 < terrasVar < 376`.
5. **§5 Master Summary Theorem (`terras_stoppingTime_moments_master`)**.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Exact All-Order Moments & Exact Variance of the Terras Stopping Time
-/

section TerrasMoments

/-- Elementary power-times-exponential domination: for all `p : ℕ` and `x ≥ 0`,
`x ^ p ≤ (p : ℝ) ^ p * Real.exp x`. -/
private theorem pow_le_pow_mul_exp {x : ℝ} (hx : 0 ≤ x) (p : ℕ) :
    x ^ p ≤ ((p : ℝ) ^ p) * Real.exp x := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp only [pow_zero, Nat.cast_zero, one_mul]
    exact Real.one_le_exp hx
  · have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have hdiv_nn : 0 ≤ x / (p : ℝ) := div_nonneg hx hpR.le
    have hstep : x / (p : ℝ) ≤ Real.exp (x / (p : ℝ)) := by
      linarith only [Real.add_one_le_exp (x / (p : ℝ))]
    have hpow : (x / (p : ℝ)) ^ p ≤ (Real.exp (x / (p : ℝ))) ^ p :=
      pow_le_pow_left₀ hdiv_nn hstep p
    rw [div_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hpR.ne'] at hpow
    exact (div_le_iff₀ (pow_pos hpR p)).mp hpow |>.trans_eq (mul_comm _ _)

/-- Elementary geometric domination: for `0 < r < q` and any `p : ℕ`, there exists `C ≥ 0`
such that `k ^ p * r ^ k ≤ C * q ^ k` for every `k : ℕ`. -/
private theorem pow_mul_pow_le_const_mul_pow {r q : ℝ} (hr0 : 0 < r) (hrq : r < q) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ((k : ℝ) ^ p) * r ^ k ≤ C * q ^ k := by
  have hq0 : 0 < q := lt_trans hr0 hrq
  have hrat_pos : 0 < q / r := div_pos hq0 hr0
  have hrat_gt1 : 1 < q / r := (one_lt_div hr0).mpr hrq
  set α : ℝ := Real.log (q / r)
  have hα_pos : 0 < α := Real.log_pos hrat_gt1
  refine ⟨((p : ℝ) / α) ^ p, by positivity, fun k => ?_⟩
  have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hdom : (α * (k : ℝ)) ^ p ≤ ((p : ℝ) ^ p) * Real.exp (α * (k : ℝ)) :=
    pow_le_pow_mul_exp (mul_nonneg hα_pos.le hk_nn) p
  have hexp_eq : Real.exp (α * (k : ℝ)) = (q / r) ^ k := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log hrat_pos]
  rw [mul_pow, hexp_eq] at hdom
  have hαp_pos : 0 < α ^ p := pow_pos hα_pos p
  have hkp : ((k : ℝ) ^ p) ≤ ((p : ℝ) / α) ^ p * (q / r) ^ k := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hαp_pos]
    linarith only [hdom]
  have hrk_nn : 0 ≤ r ^ k := pow_nonneg hr0.le k
  calc ((k : ℝ) ^ p) * r ^ k
      ≤ (((p : ℝ) / α) ^ p * (q / r) ^ k) * r ^ k :=
        mul_le_mul_of_nonneg_right hkp hrk_nn
    _ = ((p : ℝ) / α) ^ p * ((q / r) ^ k * r ^ k) := mul_assoc _ _ _
    _ = ((p : ℝ) / α) ^ p * q ^ k := by
        rw [← mul_pow, div_mul_cancel₀ _ hr0.ne']

/-- Finite geometric sum upper bound: for `0 ≤ q < 1` and any `M : ℕ`,
`∑ k ∈ Finset.range M, q ^ k ≤ 1 / (1 - q)`. -/
private theorem sum_range_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hid : (1 - q) * ∑ k ∈ Finset.range M, q ^ k = 1 - q ^ M := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [le_div_iff₀ h1q, mul_comm, hid]
  linarith only [pow_nonneg hq0 M]

/-- Elementary limit `k ^ p * r ^ k → 0` for `0 ≤ r < 1` and any `p : ℕ`. -/
private theorem tendsto_pow_mul_geom_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (p : ℕ) :
    Filter.Tendsto (fun k : ℕ => ((k : ℝ) ^ p) * r ^ k) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    rw [zero_pow (by omega), mul_zero]
  · set q : ℝ := (1 + r) / 2
    have hrq : r < q := by dsimp only [q]; linarith only [hr1]
    have hq0 : 0 ≤ q := by dsimp only [q]; linarith only [hr_pos]
    have hq1 : q < 1 := by dsimp only [q]; linarith only [hr1]
    obtain ⟨C, _, hC⟩ := pow_mul_pow_le_const_mul_pow hr_pos hrq p
    have hhi : Filter.Tendsto (fun k : ℕ => C * q ^ k) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun k => mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p) (pow_nonneg hr_pos.le k))
      hC

/-- Exact truncated `p`-th moment of the Terras stopping time over `k < M`:
`terrasMomentTrunc p M = ∑ k ∈ Finset.range M, (k : ℝ)^p * terrasDensity k`. -/
noncomputable def terrasMomentTrunc (p M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, ((k : ℝ) ^ p) * terrasDensity k

/-- Exact `p`-th moment of the Terras stopping time, defined order-theoretically as
`terrasMoment p = sSup (Set.range (terrasMomentTrunc p))`. -/
noncomputable def terrasMoment (p : ℕ) : ℝ :=
  sSup (Set.range (terrasMomentTrunc p))

theorem terrasMomentTrunc_zero (p : ℕ) : terrasMomentTrunc p 0 = 0 := by
  simp [terrasMomentTrunc]

theorem terrasMomentTrunc_succ (p M : ℕ) :
    terrasMomentTrunc p (M + 1) = terrasMomentTrunc p M + ((M : ℝ) ^ p) * terrasDensity M := by
  simp [terrasMomentTrunc, Finset.sum_range_succ]

theorem terrasMomentTrunc_nonneg (p M : ℕ) : 0 ≤ terrasMomentTrunc p M :=
  Finset.sum_nonneg fun k _ =>
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) p) (terrasDensity_nonneg k)

theorem terrasMomentTrunc_mono (p : ℕ) : Monotone (terrasMomentTrunc p) := by
  refine monotone_nat_of_le_succ fun M => ?_
  rw [terrasMomentTrunc_succ]
  have hnn : 0 ≤ ((M : ℝ) ^ p) * terrasDensity M :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg M) p) (terrasDensity_nonneg M)
  linarith only [hnn]

theorem terrasMomentTrunc_zero_eq_cum (M : ℕ) :
    terrasMomentTrunc 0 (M + 1) = terrasCumDensity M := by
  unfold terrasMomentTrunc terrasCumDensity
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul, terrasDensity_zero, zero_add]

/-- **Unconditional Finiteness of All Moments**: for EVERY `p : ℕ`, the truncated moments
`terrasMomentTrunc p M` are uniformly bounded above. -/
theorem terrasMomentTrunc_bddAbove (p : ℕ) : BddAbove (Set.range (terrasMomentTrunc p)) := by
  set q : ℝ := (1 + rhoHalf) / 2
  have hrq : rhoHalf < q := by dsimp only [q]; linarith only [rhoHalf_lt_one]
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith only [rhoHalf_pos]
  have hq1 : q < 1 := by dsimp only [q]; linarith only [rhoHalf_lt_one]
  obtain ⟨C, hC0, hC⟩ := pow_mul_pow_le_const_mul_pow rhoHalf_pos hrq p
  refine ⟨C * (1 / (1 - q)), ?_⟩
  rintro _ ⟨M, rfl⟩
  calc terrasMomentTrunc p M
      = ∑ k ∈ Finset.range M, ((k : ℝ) ^ p) * terrasDensity k := rfl
    _ ≤ ∑ k ∈ Finset.range M, ((k : ℝ) ^ p) * rhoHalf ^ k :=
        Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (terrasDensity_le_rhoHalf_pow k)
            (pow_nonneg (Nat.cast_nonneg k) p)
    _ ≤ ∑ k ∈ Finset.range M, C * q ^ k := Finset.sum_le_sum fun k _ => hC k
    _ = C * ∑ k ∈ Finset.range M, q ^ k := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (1 / (1 - q)) := mul_le_mul_of_nonneg_left (sum_range_geom_le hq0 hq1 M) hC0

/-- **Unconditional Convergence of All-Order Truncated Moments**: for EVERY `p : ℕ`,
`terrasMomentTrunc p M → terrasMoment p` as `M → ∞`. -/
theorem tendsto_terrasMomentTrunc (p : ℕ) :
    Filter.Tendsto (terrasMomentTrunc p) Filter.atTop (nhds (terrasMoment p)) := by
  have h := tendsto_atTop_ciSup (terrasMomentTrunc_mono p) (terrasMomentTrunc_bddAbove p)
  simpa only [terrasMoment, iSup] using h

theorem terrasMomentTrunc_le_terrasMoment (p M : ℕ) :
    terrasMomentTrunc p M ≤ terrasMoment p :=
  le_csSup (terrasMomentTrunc_bddAbove p) (Set.mem_range_self M)

theorem terrasMoment_nonneg (p : ℕ) : 0 ≤ terrasMoment p :=
  le_trans (terrasMomentTrunc_nonneg p 0) (terrasMomentTrunc_le_terrasMoment p 0)

/-- **Exact Normalization**: the `0`-th Terras stopping-time moment equals `1`. -/
theorem terrasMoment_zero : terrasMoment 0 = 1 := by
  have h1 : Filter.Tendsto (fun M : ℕ => terrasMomentTrunc 0 (M + 1)) Filter.atTop
      (nhds (terrasMoment 0)) :=
    (tendsto_terrasMomentTrunc 0).comp (Filter.tendsto_add_atTop_nat 1)
  have h2 : Filter.Tendsto (fun M : ℕ => terrasMomentTrunc 0 (M + 1)) Filter.atTop (nhds 1) :=
    tendsto_terrasCumDensity_one.congr fun M => (terrasMomentTrunc_zero_eq_cum M).symm
  exact tendsto_nhds_unique h1 h2

/-! ### Exact Survival-Tail Identities & Finite Abel Summation -/

theorem terrasTailDensity_zero : terrasTailDensity 0 = 1 := by
  unfold terrasTailDensity terrasCumDensity
  simp

theorem terrasTailDensity_nonneg (K : ℕ) : 0 ≤ terrasTailDensity K :=
  (one_sub_terrasCumDensity_le K).1

theorem terrasTailDensity_le_rhoHalf_pow (K : ℕ) : terrasTailDensity K ≤ rhoHalf ^ K :=
  (one_sub_terrasCumDensity_le K).2

theorem terrasCumDensity_succ (k : ℕ) :
    terrasCumDensity (k + 1) = terrasCumDensity k + terrasDensity (k + 1) := by
  unfold terrasCumDensity
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

theorem terrasTailDensity_succ (k : ℕ) :
    terrasTailDensity (k + 1) = terrasTailDensity k - terrasDensity (k + 1) := by
  unfold terrasTailDensity
  rw [terrasCumDensity_succ]
  ring

theorem terrasDensity_succ_eq_sub_tail (k : ℕ) :
    terrasDensity (k + 1) = terrasTailDensity k - terrasTailDensity (k + 1) := by
  linarith only [terrasTailDensity_succ k]

theorem terrasTailDensity_antitone : Antitone terrasTailDensity := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [terrasTailDensity_succ]
  linarith only [terrasDensity_nonneg (k + 1)]

theorem terrasDensity_le_terrasTailDensity_pred {k : ℕ} (hk : 1 ≤ k) :
    terrasDensity k ≤ terrasTailDensity (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  linarith only [terrasTailDensity_succ m, terrasTailDensity_nonneg (m + 1)]

/-- Every survival tail `terrasTailDensity K` is strictly positive, because the Beatty spectrum
is unbounded and every Beatty index carries positive Terras density. -/
theorem terrasTailDensity_pos (K : ℕ) : 0 < terrasTailDensity K := by
  let b := beatty32 (K + 1)
  have hKb : K < b := lt_trans (Nat.lt_succ_self K) (o_lt_beatty32 (K + 1))
  have hle_tail : terrasDensity b ≤ terrasTailDensity K := by
    have h1 : terrasDensity b = terrasTailDensity (b - 1) - terrasTailDensity b := by
      have hb1 : 1 ≤ b := beatty32_pos (K + 1)
      have hsub := terrasDensity_succ_eq_sub_tail (b - 1)
      rwa [Nat.sub_add_cancel hb1] at hsub
    have hanti : terrasTailDensity (b - 1) ≤ terrasTailDensity K :=
      terrasTailDensity_antitone (by omega)
    linarith only [h1, hanti, terrasTailDensity_nonneg b]
  exact lt_of_lt_of_le (terrasDensity_pos_of_isBeatty32 (K + 1)) hle_tail

/-- **Exact Finite Abel Summation Identity (Order 1)**: for every `M : ℕ`,
`∑ k ∈ Finset.range M, terrasTailDensity k = terrasMomentTrunc 1 (M + 1) + M * terrasTailDensity M`. -/
theorem sum_range_terrasTailDensity_eq (M : ℕ) :
    ∑ k ∈ Finset.range M, terrasTailDensity k =
      terrasMomentTrunc 1 (M + 1) + (M : ℝ) * terrasTailDensity M := by
  induction M with
  | zero =>
    simp [terrasMomentTrunc, terrasDensity_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, terrasMomentTrunc_succ 1 (M + 1), terrasDensity_succ_eq_sub_tail]
    push_cast
    ring

/-- **Exact Tail-Sum Formula for the First Moment `E[σ]`**:
`∑ k ∈ Finset.range M, terrasTailDensity k → terrasMoment 1` as `M → ∞`. -/
theorem terrasMoment_one_eq_sum_tail :
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, terrasTailDensity k)
      Filter.atTop (nhds (terrasMoment 1)) := by
  have hm1 : Filter.Tendsto (fun M : ℕ => terrasMomentTrunc 1 (M + 1))
      Filter.atTop (nhds (terrasMoment 1)) :=
    (tendsto_terrasMomentTrunc 1).comp (Filter.tendsto_add_atTop_nat 1)
  have hrem : Filter.Tendsto (fun M : ℕ => (M : ℝ) * terrasTailDensity M)
      Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ (1 : ℕ)) * rhoHalf ^ M)
        Filter.atTop (nhds 0) :=
      tendsto_pow_mul_geom_zero rhoHalf_pos.le rhoHalf_lt_one 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun M => mul_nonneg (Nat.cast_nonneg M) (terrasTailDensity_nonneg M)) (fun M => ?_)
    simpa only [pow_one] using
      mul_le_mul_of_nonneg_left (terrasTailDensity_le_rhoHalf_pow M) (Nat.cast_nonneg M)
  have hsum := hm1.add hrem
  rw [add_zero] at hsum
  exact hsum.congr fun M => (sum_range_terrasTailDensity_eq M).symm

/-- **Exact Finite Abel Summation Identity (Order 2)**: for every `M : ℕ`,
`∑ k ∈ Finset.range M, (2 * k + 1) * terrasTailDensity k = terrasMomentTrunc 2 (M + 1) + M^2 * terrasTailDensity M`. -/
theorem sum_range_two_mul_add_one_terrasTailDensity_eq (M : ℕ) :
    ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 1) * terrasTailDensity k =
      terrasMomentTrunc 2 (M + 1) + ((M : ℝ) ^ 2) * terrasTailDensity M := by
  induction M with
  | zero =>
    simp [terrasMomentTrunc, terrasDensity_zero]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, terrasMomentTrunc_succ 2 (M + 1), terrasDensity_succ_eq_sub_tail]
    push_cast
    ring

/-- **Exact Tail-Sum Formula for the Second Moment `E[σ²]`**:
`∑ k ∈ Finset.range M, (2 * k + 1) * terrasTailDensity k → terrasMoment 2` as `M → ∞`. -/
theorem terrasMoment_two_eq_sum_tail :
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 1) * terrasTailDensity k)
      Filter.atTop (nhds (terrasMoment 2)) := by
  have hm2 : Filter.Tendsto (fun M : ℕ => terrasMomentTrunc 2 (M + 1))
      Filter.atTop (nhds (terrasMoment 2)) :=
    (tendsto_terrasMomentTrunc 2).comp (Filter.tendsto_add_atTop_nat 1)
  have hrem : Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ 2) * terrasTailDensity M)
      Filter.atTop (nhds 0) := by
    have hhi : Filter.Tendsto (fun M : ℕ => ((M : ℝ) ^ (2 : ℕ)) * rhoHalf ^ M)
        Filter.atTop (nhds 0) :=
      tendsto_pow_mul_geom_zero rhoHalf_pos.le rhoHalf_lt_one 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
      (fun M => mul_nonneg (sq_nonneg (M : ℝ)) (terrasTailDensity_nonneg M))
      (fun M => mul_le_mul_of_nonneg_left (terrasTailDensity_le_rhoHalf_pow M) (sq_nonneg (M : ℝ)))
  have hsum := hm2.add hrem
  rw [add_zero] at hsum
  exact hsum.congr fun M => (sum_range_two_mul_add_one_terrasTailDensity_eq M).symm

/-- Exact variance of the Terras stopping time: `Var(σ) = E[σ²] - E[σ]²`. -/
noncomputable def terrasVar : ℝ :=
  terrasMoment 2 - (terrasMoment 1) ^ 2

/-- Centered-square limit formula for the exact variance:
`∑ k ∈ Finset.range M, (k - E[σ])^2 * terrasDensity k → terrasVar` as `M → ∞`. -/
theorem tendsto_centered_sq_terrasVar :
    Filter.Tendsto
      (fun M : ℕ => ∑ k ∈ Finset.range M, ((k : ℝ) - terrasMoment 1) ^ 2 * terrasDensity k)
      Filter.atTop (nhds terrasVar) := by
  set μ : ℝ := terrasMoment 1
  have hrew : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((k : ℝ) - μ) ^ 2 * terrasDensity k =
        terrasMomentTrunc 2 M - 2 * μ * terrasMomentTrunc 1 M + μ ^ 2 * terrasMomentTrunc 0 M := by
    intro M
    unfold terrasMomentTrunc
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hlim : Filter.Tendsto
      (fun M : ℕ =>
        terrasMomentTrunc 2 M - 2 * μ * terrasMomentTrunc 1 M + μ ^ 2 * terrasMomentTrunc 0 M)
      Filter.atTop
      (nhds (terrasMoment 2 - 2 * μ * terrasMoment 1 + μ ^ 2 * terrasMoment 0)) :=
    ((tendsto_terrasMomentTrunc 2).sub
      (tendsto_const_nhds.mul (tendsto_terrasMomentTrunc 1))).add
      (tendsto_const_nhds.mul (tendsto_terrasMomentTrunc 0))
  have hval : terrasMoment 2 - 2 * μ * terrasMoment 1 + μ ^ 2 * terrasMoment 0 = terrasVar := by
    rw [terrasMoment_zero]
    dsimp only [terrasVar, μ]
    ring
  rw [hval] at hlim
  exact hlim.congr fun M => (hrew M).symm

/-- **Strict Positivity of the Terras Stopping-Time Variance**: `0 < terrasVar`
(in fact `1 / 6 ≤ terrasVar` already from the first two fibers `k = 1, 2`). -/
theorem terrasVar_pos : 0 < terrasVar := by
  set μ : ℝ := terrasMoment 1
  have hge : ∀ M : ℕ, 3 ≤ M →
      (1 / 6 : ℝ) ≤ ∑ k ∈ Finset.range M, ((k : ℝ) - μ) ^ 2 * terrasDensity k := by
    intro M hM
    have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.range M := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hk ⊢
      omega
    have hsum_le :
        ∑ k ∈ ({1, 2} : Finset ℕ), ((k : ℝ) - μ) ^ 2 * terrasDensity k ≤
        ∑ k ∈ Finset.range M, ((k : ℝ) - μ) ^ 2 * terrasDensity k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
        mul_nonneg (sq_nonneg _) (terrasDensity_nonneg k)
    have h12 : ∑ k ∈ ({1, 2} : Finset ℕ), ((k : ℝ) - μ) ^ 2 * terrasDensity k =
        (1 - μ) ^ 2 * (1 / 2 : ℝ) + (2 - μ) ^ 2 * (1 / 4 : ℝ) := by
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      simp only [Nat.cast_one, Nat.cast_ofNat, terrasDensity_one, terrasDensity_two]
    have hquad : (1 / 6 : ℝ) ≤ (1 - μ) ^ 2 * (1 / 2 : ℝ) + (2 - μ) ^ 2 * (1 / 4 : ℝ) := by
      have hsq : 0 ≤ (3 / 4 : ℝ) * (μ - 4 / 3 : ℝ) ^ 2 := by positivity
      linarith only [hsq]
    linarith only [hquad, h12, hsum_le]
  have hsixth : (1 / 6 : ℝ) ≤ terrasVar :=
    ge_of_tendsto tendsto_centered_sq_terrasVar
      (Filter.eventually_atTop.mpr ⟨3, hge⟩)
  linarith only [hsixth]

end TerrasMoments

/-!
## §2. Exact Exponential MGF Phase Transition at `t_c = binRate (Real.log 2 / Real.log 3)`
-/

section TerrasMGFPhaseTransition

/-- Truncated exponential moment generating function of the Terras stopping time over `k < M`:
`terrasMGFTrunc t M = ∑ k ∈ Finset.range M, Real.exp (t * k) * terrasDensity k`. -/
noncomputable def terrasMGFTrunc (t : ℝ) (M : ℕ) : ℝ :=
  ∑ k ∈ Finset.range M, Real.exp (t * (k : ℝ)) * terrasDensity k

/-- Exact exponential MGF of the Terras stopping time, defined order-theoretically as
`terrasMGF t = sSup (Set.range (terrasMGFTrunc t))`. -/
noncomputable def terrasMGF (t : ℝ) : ℝ :=
  sSup (Set.range (terrasMGFTrunc t))

theorem terrasMGFTrunc_zero (t : ℝ) : terrasMGFTrunc t 0 = 0 := by
  simp [terrasMGFTrunc]

theorem terrasMGFTrunc_succ (t : ℝ) (M : ℕ) :
    terrasMGFTrunc t (M + 1) = terrasMGFTrunc t M + Real.exp (t * (M : ℝ)) * terrasDensity M := by
  simp [terrasMGFTrunc, Finset.sum_range_succ]

theorem terrasMGFTrunc_nonneg (t : ℝ) (M : ℕ) : 0 ≤ terrasMGFTrunc t M :=
  Finset.sum_nonneg fun k _ => mul_nonneg (Real.exp_pos _).le (terrasDensity_nonneg k)

theorem terrasMGFTrunc_mono (t : ℝ) : Monotone (terrasMGFTrunc t) := by
  refine monotone_nat_of_le_succ fun M => ?_
  rw [terrasMGFTrunc_succ]
  have hnn : 0 ≤ Real.exp (t * (M : ℝ)) * terrasDensity M :=
    mul_nonneg (Real.exp_pos _).le (terrasDensity_nonneg M)
  linarith only [hnn]

theorem terrasMGF_zero : terrasMGF 0 = 1 := by
  have heq : terrasMGFTrunc 0 = terrasMomentTrunc 0 := by
    funext M
    simp [terrasMGFTrunc, terrasMomentTrunc]
  rw [terrasMGF, heq]
  exact terrasMoment_zero

/-- Sharp elementary rational bracket `1 / 2 < Real.log 2 / Real.log 3 < 2 / 3`. -/
theorem log2_div_log3_bounds :
    (1 / 2 : ℝ) < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 2 / 3 := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  constructor
  · rw [div_lt_div_iff₀ (by norm_num) hlog3_pos, one_mul,
      show Real.log 2 * 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [div_lt_div_iff₀ hlog3_pos (by norm_num),
      show Real.log 2 * 3 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num; ring,
      show 2 * Real.log 3 = Real.log ((3 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Strict positivity of the critical Terras MGF exponent `t_c = binRate (Real.log 2 / Real.log 3)`. -/
theorem binRate_log2_div_log3_pos : 0 < binRate (Real.log 2 / Real.log 3) := by
  have hb := log2_div_log3_bounds
  rw [← binRate_half]
  exact binRate_strictMonoOn ⟨le_rfl, by norm_num⟩ ⟨hb.1.le, by linarith only [hb.2]⟩ hb.1

/-- **Sharp Upper Bound on the Critical Exponent**:
`binRate (Real.log 2 / Real.log 3) < (1 / 10) * Real.log 2` (proved directly from
`log 2 / log 3 < 2 / 3` and `2 ^ 47 < 3 ^ 30`). This guarantees `c * t / log 2 < 1 / 20` for
ALL `t < t_c` and ALL `0 < c < 1 / 2`, matching the `X^{19/20}` Garner–Lagarias error exponent! -/
theorem binRate_log2_div_log3_lt_tenth_log2 :
    binRate (Real.log 2 / Real.log 3) < (1 / 10 : ℝ) * Real.log 2 := by
  have hb := log2_div_log3_bounds
  have hlt1 : binRate (Real.log 2 / Real.log 3) < binRate (2 / 3 : ℝ) :=
    binRate_strictMonoOn ⟨hb.1.le, by linarith only [hb.2]⟩ ⟨by norm_num, by norm_num⟩ hb.2
  have hval : binRate (2 / 3 : ℝ) = (5 / 3 : ℝ) * Real.log 2 - Real.log 3 := by
    unfold binRate
    have h1 : ¬ ((2 / 3 : ℝ) ≤ 0) := by norm_num
    have h2 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
    simp only [h1, h2, ↓reduceIte]
    rw [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num),
      one_div, Real.log_inv]
    ring
  have hpow47 : (47 : ℝ) * Real.log 2 < (30 : ℝ) * Real.log 3 := by
    rw [show (47 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (47 : ℕ)) by rw [Real.log_pow]; norm_num,
      show (30 : ℝ) * Real.log 3 = Real.log ((3 : ℝ) ^ (30 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by positivity) (by norm_num)
  linarith only [hlt1, hval, hpow47]

theorem binRate_log2_div_log3_lt_log2 :
    binRate (Real.log 2 / Real.log 3) < Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith only [binRate_log2_div_log3_lt_tenth_log2, hlog2]

/-- Subcritical exponential tail decay: for EVERY `t < binRate (Real.log 2 / Real.log 3)`,
there exist `δ > 0` and `K₀ ≥ 1` such that `terrasTailDensity k ≤ Real.exp (-(t + δ) * k)` for
all `k ≥ K₀`. -/
theorem eventually_terrasTailDensity_le_exp_of_lt {t : ℝ}
    (ht : t < binRate (Real.log 2 / Real.log 3)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      terrasTailDensity k ≤ Real.exp (-(t + δ) * (k : ℝ)) := by
  set t_c : ℝ := binRate (Real.log 2 / Real.log 3)
  set δ : ℝ := (t_c - t) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [ht]
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp terras_stoppingTime_tail_ldp δ hδ
  refine ⟨δ, hδ, max N₀ 1, le_max_right _ _, fun k hk => ?_⟩
  have hkN : N₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hdist := hN₀ k hkN
  rw [Real.dist_eq, abs_lt] at hdist
  have hlog_lt : (1 / (k : ℝ)) * Real.log (terrasTailDensity k) < -(t + δ) := by
    have hupper : (1 / (k : ℝ)) * Real.log (terrasTailDensity k) < -t_c + δ := by
      linarith only [hdist.2]
    have heq : -t_c + δ = -(t + δ) := by dsimp only [δ]; ring
    linarith only [hupper, heq]
  have hlog_mul : Real.log (terrasTailDensity k) < -(t + δ) * (k : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hlog_lt hk_pos
    rw [← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at hmul
    linarith only [hmul]
  have hpos := terrasTailDensity_pos k
  rw [← Real.exp_log hpos]
  exact (Real.exp_lt_exp.mpr hlog_mul).le

/-- Subcritical exponential-weighted tail vanishes: for EVERY
`t < binRate (Real.log 2 / Real.log 3)`, `Real.exp (t * K) * terrasTailDensity K → 0` as `K → ∞`. -/
theorem tendsto_exp_mul_terrasTailDensity_zero {t : ℝ}
    (ht : t < binRate (Real.log 2 / Real.log 3)) :
    Filter.Tendsto (fun K : ℕ => Real.exp (t * (K : ℝ)) * terrasTailDensity K)
      Filter.atTop (nhds 0) := by
  obtain ⟨δ, hδ, K₀, _, hbd⟩ := eventually_terrasTailDensity_le_exp_of_lt ht
  have hr0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hδ])
  have hhi : Filter.Tendsto (fun K : ℕ => (Real.exp (-δ)) ^ K) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · exact Filter.Eventually.of_forall fun K =>
      mul_nonneg (Real.exp_pos _).le (terrasTailDensity_nonneg K)
  · filter_upwards [Filter.eventually_ge_atTop K₀] with K hK
    calc Real.exp (t * (K : ℝ)) * terrasTailDensity K
        ≤ Real.exp (t * (K : ℝ)) * Real.exp (-(t + δ) * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbd K hK) (Real.exp_pos _).le
      _ = Real.exp (t * (K : ℝ) + -(t + δ) * (K : ℝ)) := (Real.exp_add _ _).symm
      _ = Real.exp ((K : ℝ) * (-δ)) := by congr 1; ring
      _ = (Real.exp (-δ)) ^ K := Real.exp_nat_mul (-δ) K

/-- **Subcritical Boundedness of the Exponential MGF**: for EVERY
`t < binRate (Real.log 2 / Real.log 3)`, `terrasMGFTrunc t` is bounded above. -/
theorem terrasMGFTrunc_bddAbove_of_lt {t : ℝ}
    (ht : t < binRate (Real.log 2 / Real.log 3)) :
    BddAbove (Set.range (terrasMGFTrunc t)) := by
  obtain ⟨δ, hδ, K₀, hK₀1, hbd⟩ := eventually_terrasTailDensity_le_exp_of_lt ht
  set r : ℝ := Real.exp (-δ)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hδ])
  set C : ℝ := Real.exp (t + δ)
  have hC0 : 0 ≤ C := (Real.exp_pos _).le
  refine ⟨terrasMGFTrunc t (K₀ + 1) + C * (1 / (1 - r)), ?_⟩
  rintro _ ⟨M, rfl⟩
  by_cases hM : M ≤ K₀ + 1
  · have hmono := terrasMGFTrunc_mono t hM
    have hnn : 0 ≤ C * (1 / (1 - r)) :=
      mul_nonneg hC0 (div_nonneg zero_le_one (sub_pos.mpr hr1).le)
    linarith only [hmono, hnn]
  · push Not at hM
    have hsplit : Finset.range M = Finset.range (K₀ + 1) ∪ Finset.Ico (K₀ + 1) M := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range (K₀ + 1)) (Finset.Ico (K₀ + 1) M) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
      omega
    have hsum_split : terrasMGFTrunc t M =
        terrasMGFTrunc t (K₀ + 1) +
        ∑ k ∈ Finset.Ico (K₀ + 1) M, Real.exp (t * (k : ℝ)) * terrasDensity k := by
      unfold terrasMGFTrunc
      rw [hsplit, Finset.sum_union hdisj]
    rw [hsum_split]
    have htail :
        ∑ k ∈ Finset.Ico (K₀ + 1) M, Real.exp (t * (k : ℝ)) * terrasDensity k ≤
          C * (1 / (1 - r)) := by
      have hterm : ∀ k ∈ Finset.Ico (K₀ + 1) M,
          Real.exp (t * (k : ℝ)) * terrasDensity k ≤ C * r ^ k := by
        intro k hk
        have hkK : K₀ + 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk1 : 1 ≤ k := by omega
        have hk_pred : K₀ ≤ k - 1 := by omega
        have hdk : terrasDensity k ≤ Real.exp (-(t + δ) * ((k - 1 : ℕ) : ℝ)) :=
          le_trans (terrasDensity_le_terrasTailDensity_pred hk1) (hbd (k - 1) hk_pred)
        have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        rw [hcast] at hdk
        calc Real.exp (t * (k : ℝ)) * terrasDensity k
            ≤ Real.exp (t * (k : ℝ)) * Real.exp (-(t + δ) * ((k : ℝ) - 1)) :=
              mul_le_mul_of_nonneg_left hdk (Real.exp_pos _).le
          _ = Real.exp (t * (k : ℝ) + -(t + δ) * ((k : ℝ) - 1)) := (Real.exp_add _ _).symm
          _ = Real.exp ((t + δ) + (k : ℝ) * (-δ)) := by congr 1; ring
          _ = Real.exp (t + δ) * Real.exp ((k : ℝ) * (-δ)) := Real.exp_add _ _
          _ = C * r ^ k := by rw [Real.exp_nat_mul]
      calc ∑ k ∈ Finset.Ico (K₀ + 1) M, Real.exp (t * (k : ℝ)) * terrasDensity k
          ≤ ∑ k ∈ Finset.Ico (K₀ + 1) M, C * r ^ k := Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.range M, C * r ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
              (fun k _ _ => mul_nonneg hC0 (pow_nonneg hr0 k))
        _ = C * ∑ k ∈ Finset.range M, r ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ C * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (sum_range_geom_le hr0 hr1 M) hC0
    linarith only [htail]

/-- **Subcritical Convergence of the Exponential MGF**: for EVERY
`t < binRate (Real.log 2 / Real.log 3)`, `terrasMGFTrunc t M → terrasMGF t` as `M → ∞`. -/
theorem tendsto_terrasMGFTrunc_of_lt {t : ℝ}
    (ht : t < binRate (Real.log 2 / Real.log 3)) :
    Filter.Tendsto (terrasMGFTrunc t) Filter.atTop (nhds (terrasMGF t)) := by
  have h := tendsto_atTop_ciSup (terrasMGFTrunc_mono t) (terrasMGFTrunc_bddAbove_of_lt ht)
  simpa only [terrasMGF, iSup] using h

theorem terrasMGFTrunc_le_terrasMGF_of_lt {t : ℝ}
    (ht : t < binRate (Real.log 2 / Real.log 3)) (M : ℕ) :
    terrasMGFTrunc t M ≤ terrasMGF t :=
  le_csSup (terrasMGFTrunc_bddAbove_of_lt ht) (Set.mem_range_self M)

/-- Supercritical single-fiber blow-up: for EVERY `t > binRate (Real.log 2 / Real.log 3)` and
EVERY threshold `B : ℝ`, there exists a Beatty stopping-time index `beatty32 o` whose single
MGF term `Real.exp (t * beatty32 o) * terrasDensity (beatty32 o)` strictly exceeds `B`. -/
theorem exists_beatty32_exp_mul_terrasDensity_gt {t : ℝ}
    (ht : binRate (Real.log 2 / Real.log 3) < t) (B : ℝ) :
    ∃ o : ℕ, B < Real.exp (t * (beatty32 o : ℝ)) * terrasDensity (beatty32 o) := by
  set t_c : ℝ := binRate (Real.log 2 / Real.log 3)
  set δ : ℝ := (t - t_c) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith only [ht]
  obtain ⟨O₀, hO₀⟩ := Metric.tendsto_atTop.mp terras_fiber_ldp_rate δ hδ
  obtain ⟨O₁, hO₁⟩ := exists_nat_gt ((max B 0) / δ)
  let o : ℕ := max O₀ O₁
  refine ⟨o, ?_⟩
  have ho0 : O₀ ≤ o := le_max_left _ _
  have ho1 : O₁ ≤ o := le_max_right _ _
  have hdist := hO₀ o ho0
  rw [Real.dist_eq, abs_lt] at hdist
  have hbo_pos : (0 : ℝ) < (beatty32 o : ℝ) := Nat.cast_pos.mpr (beatty32_pos o)
  have hlog_gt : -(t_c + δ) < (1 / (beatty32 o : ℝ)) * Real.log (terrasDensity (beatty32 o)) := by
    linarith only [hdist.1]
  have hlog_mul : -(t_c + δ) * (beatty32 o : ℝ) < Real.log (terrasDensity (beatty32 o)) := by
    have hmul := mul_lt_mul_of_pos_left hlog_gt hbo_pos
    rw [← mul_assoc, mul_one_div_cancel hbo_pos.ne', one_mul] at hmul
    linarith only [hmul]
  have hd_pos := terrasDensity_pos_of_isBeatty32 o
  have hd_gt : Real.exp (-(t_c + δ) * (beatty32 o : ℝ)) < terrasDensity (beatty32 o) := by
    rw [← Real.exp_log hd_pos]
    exact Real.exp_lt_exp.mpr hlog_mul
  have hterm_gt : Real.exp (δ * (beatty32 o : ℝ)) <
      Real.exp (t * (beatty32 o : ℝ)) * terrasDensity (beatty32 o) := by
    calc Real.exp (δ * (beatty32 o : ℝ))
        = Real.exp (t * (beatty32 o : ℝ) + -(t_c + δ) * (beatty32 o : ℝ)) := by
            congr 1; dsimp only [δ]; ring
      _ = Real.exp (t * (beatty32 o : ℝ)) * Real.exp (-(t_c + δ) * (beatty32 o : ℝ)) :=
            Real.exp_add _ _
      _ < Real.exp (t * (beatty32 o : ℝ)) * terrasDensity (beatty32 o) :=
            mul_lt_mul_of_pos_left hd_gt (Real.exp_pos _)
  have hbo_gt : (O₁ : ℝ) < (beatty32 o : ℝ) := by
    have : O₁ < beatty32 o := lt_of_le_of_lt ho1 (o_lt_beatty32 o)
    exact_mod_cast this
  have hB_lt : B < δ * (beatty32 o : ℝ) := by
    have h1 : max B 0 < δ * (O₁ : ℝ) := by
      have := (div_lt_iff₀ hδ).mp hO₁
      linarith only [this]
    have h2 : δ * (O₁ : ℝ) < δ * (beatty32 o : ℝ) := mul_lt_mul_of_pos_left hbo_gt hδ
    linarith only [le_max_left B 0, h1, h2]
  have hexp_ge : δ * (beatty32 o : ℝ) + 1 ≤ Real.exp (δ * (beatty32 o : ℝ)) :=
    Real.add_one_le_exp _
  linarith only [hB_lt, hexp_ge, hterm_gt]

/-- **Supercritical Divergence of the Exponential MGF**: for EVERY
`t > binRate (Real.log 2 / Real.log 3)`, `terrasMGFTrunc t M → +∞` as `M → ∞`. -/
theorem terrasMGFTrunc_tendsto_atTop_of_gt {t : ℝ}
    (ht : binRate (Real.log 2 / Real.log 3) < t) :
    Filter.Tendsto (terrasMGFTrunc t) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨o, ho⟩ := exists_beatty32_exp_mul_terrasDensity_gt ht B
  refine ⟨beatty32 o + 1, fun M hM => ?_⟩
  have hmem : beatty32 o ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hsingle : Real.exp (t * (beatty32 o : ℝ)) * terrasDensity (beatty32 o) ≤
      terrasMGFTrunc t M :=
    Finset.single_le_sum
      (f := fun k : ℕ => Real.exp (t * (k : ℝ)) * terrasDensity k)
      (fun k _ => mul_nonneg (Real.exp_pos _).le (terrasDensity_nonneg k)) hmem
  exact le_trans ho.le hsingle

theorem not_bddAbove_terrasMGFTrunc_of_gt {t : ℝ}
    (ht : binRate (Real.log 2 / Real.log 3) < t) :
    ¬ BddAbove (Set.range (terrasMGFTrunc t)) := by
  rintro ⟨B, hB⟩
  obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp (terrasMGFTrunc_tendsto_atTop_of_gt ht) (B + 1)
  have h1 : B + 1 ≤ terrasMGFTrunc t M := hM M le_rfl
  have h2 : terrasMGFTrunc t M ≤ B := hB (Set.mem_range_self M)
  linarith only [h1, h2]

/-- **Master Exponential MGF Phase-Transition Dichotomy**:
the critical threshold `t_c = binRate (Real.log 2 / Real.log 3) > 0` sharply separates finite
exponential moments (`t < t_c`, where `terrasMGFTrunc t` is bounded and converges to `terrasMGF t`)
from exponential-moment blow-up (`t > t_c`, where `terrasMGFTrunc t → +∞` and is unbounded). -/
theorem terrasMGF_phase_transition :
    (0 < binRate (Real.log 2 / Real.log 3)) ∧
    (∀ t : ℝ, t < binRate (Real.log 2 / Real.log 3) →
      BddAbove (Set.range (terrasMGFTrunc t)) ∧
      Filter.Tendsto (terrasMGFTrunc t) Filter.atTop (nhds (terrasMGF t))) ∧
    (∀ t : ℝ, binRate (Real.log 2 / Real.log 3) < t →
      ¬ BddAbove (Set.range (terrasMGFTrunc t)) ∧
      Filter.Tendsto (terrasMGFTrunc t) Filter.atTop Filter.atTop) :=
  ⟨binRate_log2_div_log3_pos,
   fun _ ht => ⟨terrasMGFTrunc_bddAbove_of_lt ht, tendsto_terrasMGFTrunc_of_lt ht⟩,
   fun _ ht => ⟨not_bddAbove_terrasMGFTrunc_of_gt ht, terrasMGFTrunc_tendsto_atTop_of_gt ht⟩⟩

end TerrasMGFPhaseTransition

/-!
## §3. Empirical `[1, X]` Moment, Variance, and MGF Convergence (`coeffStoppingTime` & `stoppingTime`)
-/

section EmpiricalMomentsAndMGF

/-- Sub-Terras logarithmic horizon `K(X) = ⌊c · log₂ X⌋₊`. -/
noncomputable def capHorizon (c : ℝ) (X : ℕ) : ℕ :=
  Nat.floor (c * (Real.log (X : ℝ) / Real.log 2))

/-- Capped coefficient stopping time `min(σ_c(n), K)` (taking value `K` if infinite). -/
noncomputable def cappedCoeffStop (K n : ℕ) : ℕ :=
  if HasFiniteCoeffStoppingTime n then min (coeffStoppingTime n) K else K

/-- Capped real stopping time `min(σ(n), K)` (taking value `K` if infinite). -/
noncomputable def cappedRealStop (K n : ℕ) : ℕ :=
  if HasFiniteStoppingTime n then min (stoppingTime n) K else K

/-- Empirical `p`-th moment of the capped coefficient stopping time on `[1, X]`. -/
noncomputable def empiricalCoeffMoment (p K X : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 X, ((cappedCoeffStop K n : ℝ) ^ p)) / (X : ℝ)

/-- Empirical `p`-th moment of the capped real stopping time on `[1, X]`. -/
noncomputable def empiricalRealMoment (p K X : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 X, ((cappedRealStop K n : ℝ) ^ p)) / (X : ℝ)

/-- Empirical variance of the capped coefficient stopping time on `[1, X]`. -/
noncomputable def empiricalCoeffVar (K X : ℕ) : ℝ :=
  empiricalCoeffMoment 2 K X - (empiricalCoeffMoment 1 K X) ^ 2

/-- Empirical variance of the capped real stopping time on `[1, X]`. -/
noncomputable def empiricalRealVar (K X : ℕ) : ℝ :=
  empiricalRealMoment 2 K X - (empiricalRealMoment 1 K X) ^ 2

/-- Empirical exponential MGF of the capped coefficient stopping time on `[1, X]`. -/
noncomputable def empiricalCoeffMGF (t : ℝ) (K X : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 X, Real.exp (t * (cappedCoeffStop K n : ℝ))) / (X : ℝ)

/-- Empirical exponential MGF of the capped real stopping time on `[1, X]`. -/
noncomputable def empiricalRealMGF (t : ℝ) (K X : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 X, Real.exp (t * (cappedRealStop K n : ℝ))) / (X : ℝ)

theorem cappedCoeffStop_le (K n : ℕ) : cappedCoeffStop K n ≤ K := by
  unfold cappedCoeffStop
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem cappedRealStop_le (K n : ℕ) : cappedRealStop K n ≤ K := by
  unfold cappedRealStop
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

theorem cappedRealStop_eq_cappedCoeffStop {K n : ℕ}
    (hr : HasFiniteStoppingTime n) (hc : HasFiniteCoeffStoppingTime n)
    (heq : stoppingTime n = coeffStoppingTime n) :
    cappedRealStop K n = cappedCoeffStop K n := by
  unfold cappedRealStop cappedCoeffStop
  simp only [hr, hc, ↓reduceIte, heq]

/-- Sample-variance algebraic identity for `empiricalCoeffVar` on `[1, X]` (`X ≥ 1`). -/
theorem empiricalCoeffVar_eq_centered_sq (K : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    empiricalCoeffVar K X =
      (∑ n ∈ Finset.Icc 1 X,
        ((cappedCoeffStop K n : ℝ) - empiricalCoeffMoment 1 K X) ^ 2) / (X : ℝ) := by
  set μ : ℝ := empiricalCoeffMoment 1 K X
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hcard : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by simp
  have hsum1 : ∑ n ∈ Finset.Icc 1 X, (cappedCoeffStop K n : ℝ) = μ * (X : ℝ) := by
    have h := (div_eq_iff hX_pos.ne').mp (show (∑ n ∈ Finset.Icc 1 X, ((cappedCoeffStop K n : ℝ) ^ (1 : ℕ))) / (X : ℝ) = μ from rfl)
    simpa only [pow_one] using h
  have hexp :
      ∑ n ∈ Finset.Icc 1 X, ((cappedCoeffStop K n : ℝ) - μ) ^ 2 =
        (∑ n ∈ Finset.Icc 1 X, (cappedCoeffStop K n : ℝ) ^ 2) -
        2 * μ * (∑ n ∈ Finset.Icc 1 X, (cappedCoeffStop K n : ℝ)) +
        μ ^ 2 * (X : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 X,
        ((cappedCoeffStop K n : ℝ) - μ) ^ 2 =
          (cappedCoeffStop K n : ℝ) ^ 2 - 2 * μ * (cappedCoeffStop K n : ℝ) + μ ^ 2 := by
      intro n _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm (X : ℝ)]
  rw [hexp, hsum1]
  change empiricalCoeffMoment 2 K X - μ ^ 2 = _
  unfold empiricalCoeffMoment
  field_simp [hX_pos.ne']
  ring

/-- Sample-variance algebraic identity for `empiricalRealVar` on `[1, X]` (`X ≥ 1`). -/
theorem empiricalRealVar_eq_centered_sq (K : ℕ) {X : ℕ} (hX : 1 ≤ X) :
    empiricalRealVar K X =
      (∑ n ∈ Finset.Icc 1 X,
        ((cappedRealStop K n : ℝ) - empiricalRealMoment 1 K X) ^ 2) / (X : ℝ) := by
  set μ : ℝ := empiricalRealMoment 1 K X
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hcard : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by simp
  have hsum1 : ∑ n ∈ Finset.Icc 1 X, (cappedRealStop K n : ℝ) = μ * (X : ℝ) := by
    have h := (div_eq_iff hX_pos.ne').mp (show (∑ n ∈ Finset.Icc 1 X, ((cappedRealStop K n : ℝ) ^ (1 : ℕ))) / (X : ℝ) = μ from rfl)
    simpa only [pow_one] using h
  have hexp :
      ∑ n ∈ Finset.Icc 1 X, ((cappedRealStop K n : ℝ) - μ) ^ 2 =
        (∑ n ∈ Finset.Icc 1 X, (cappedRealStop K n : ℝ) ^ 2) -
        2 * μ * (∑ n ∈ Finset.Icc 1 X, (cappedRealStop K n : ℝ)) +
        μ ^ 2 * (X : ℝ) := by
    have h1 : ∀ n ∈ Finset.Icc 1 X,
        ((cappedRealStop K n : ℝ) - μ) ^ 2 =
          (cappedRealStop K n : ℝ) ^ 2 - 2 * μ * (cappedRealStop K n : ℝ) + μ ^ 2 := by
      intro n _; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard, mul_comm (X : ℝ)]
  rw [hexp, hsum1]
  change empiricalRealMoment 2 K X - μ ^ 2 = _
  unfold empiricalRealMoment
  field_simp [hX_pos.ne']
  ring

/-! ### Growth & Decay Helpers for `capHorizon c X` -/

theorem tendsto_capHorizon_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (capHorizon c) Filter.atTop Filter.atTop := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Filter.tendsto_atTop_atTop]
  intro M
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp ((M : ℝ) * Real.log 2 / c))
  refine ⟨max N₀ 1, fun X hX => ?_⟩
  have hXN : N₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX_gt : Real.exp ((M : ℝ) * Real.log 2 / c) < (X : ℝ) :=
    lt_of_lt_of_le hN₀ (Nat.cast_le.mpr hXN)
  have hlog_gt : (M : ℝ) * Real.log 2 / c < Real.log (X : ℝ) := by
    have h := Real.log_lt_log (Real.exp_pos _) hX_gt
    rwa [Real.log_exp] at h
  have hge : (M : ℝ) ≤ c * (Real.log (X : ℝ) / Real.log 2) := by
    have h1 : (M : ℝ) * Real.log 2 < c * Real.log (X : ℝ) := by
      have := (div_lt_iff₀ hc).mp hlog_gt
      linarith only [this]
    have h2 : (M : ℝ) < c * (Real.log (X : ℝ) / Real.log 2) := by
      rw [mul_div_assoc', lt_div_iff₀ hlog2]
      linarith only [h1]
    exact h2.le
  exact Nat.le_floor hge

theorem capHorizon_le_real {c : ℝ} (hc : 0 < c) {X : ℕ} (hX : 1 ≤ X) :
    (capHorizon c X : ℝ) ≤ c * (Real.log (X : ℝ) / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  exact Nat.floor_le (mul_nonneg hc.le (div_nonneg hlogX hlog2.le))

theorem two_pow_capHorizon_le {c : ℝ} (hc : 0 < c) {X : ℕ} (hX : 1 ≤ X) :
    (2 : ℝ) ^ (capHorizon c X) ≤ (X : ℝ) ^ c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hle := capHorizon_le_real hc hX
  have hmul : (capHorizon c X : ℝ) * Real.log 2 ≤ c * Real.log (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hle hlog2.le
    rwa [mul_div_assoc', div_mul_cancel₀ _ hlog2.ne'] at h
  calc (2 : ℝ) ^ (capHorizon c X)
      = Real.exp ((capHorizon c X : ℝ) * Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    _ ≤ Real.exp (c * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
    _ = (X : ℝ) ^ c := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]

theorem exp_mul_capHorizon_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) {X : ℕ} (hX : 1 ≤ X) :
    Real.exp (t * (capHorizon c X : ℝ)) ≤ (X : ℝ) ^ (c * t / Real.log 2) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hle := capHorizon_le_real hc hX
  have hmul : t * (capHorizon c X : ℝ) ≤ (c * t / Real.log 2) * Real.log (X : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hle ht
    have hrew : t * (c * (Real.log (X : ℝ) / Real.log 2)) =
        (c * t / Real.log 2) * Real.log (X : ℝ) := by ring
    rwa [hrew] at h
  calc Real.exp (t * (capHorizon c X : ℝ))
      ≤ Real.exp ((c * t / Real.log 2) * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hmul
    _ = (X : ℝ) ^ (c * t / Real.log 2) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]

private theorem tendsto_rpow_neg_zero {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-α)) Filter.atTop (nhds 0) := by
  have htop : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ α) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp ((max B 0) / α))
    refine ⟨max N₀ 1, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_gt : Real.exp ((max B 0) / α) < (X : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hX))
    have hlog_gt : (max B 0) / α < Real.log (X : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos _) hX_gt
      rwa [Real.log_exp] at h
    have hmul : max B 0 < Real.log (X : ℝ) * α := by
      have := (div_lt_iff₀ hα).mp hlog_gt
      linarith only [this]
    rw [Real.rpow_def_of_pos hX_pos]
    have hexp_ge := Real.add_one_le_exp (Real.log (X : ℝ) * α)
    linarith only [le_max_left B 0, hmul, hexp_ge]
  have hinv := tendsto_inv_atTop_zero.comp htop
  refine hinv.congr fun X => ?_
  simp only [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg X)]

private theorem tendsto_capHorizon_pow_mul_rpow_neg_zero {c α : ℝ}
    (hc : 0 < c) (hα : 0 < α) (p : ℕ) :
    Filter.Tendsto (fun X : ℕ => ((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-α))
      Filter.atTop (nhds 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set β : ℝ := α / (2 * ((p + 1 : ℕ) : ℝ))
  have hβ : 0 < β := by dsimp only [β]; positivity
  set C : ℝ := (c / (Real.log 2 * β)) ^ p
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hhi : Filter.Tendsto (fun X : ℕ => C * (X : ℝ) ^ (-(α / 2))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_zero (half_pos hα))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · exact Filter.Eventually.of_forall fun X =>
      mul_nonneg (pow_nonneg (Nat.cast_nonneg _) p) (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    have hlog_le : Real.log (X : ℝ) ≤ (X : ℝ) ^ β / β := by
      have h1 : Real.log ((X : ℝ) ^ β) ≤ (X : ℝ) ^ β - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos β)
      rw [Real.log_rpow hX_pos] at h1
      rw [le_div_iff₀ hβ]
      linarith only [h1]
    have hK_le : (capHorizon c X : ℝ) ≤ (c / (Real.log 2 * β)) * (X : ℝ) ^ β := by
      have h1 := capHorizon_le_real hc hX1
      have h2 : c * (Real.log (X : ℝ) / Real.log 2) ≤ c * (((X : ℝ) ^ β / β) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog_le hlog2.le) hc.le
      have hrew : c * (((X : ℝ) ^ β / β) / Real.log 2) =
          (c / (Real.log 2 * β)) * (X : ℝ) ^ β := by ring
      linarith only [h1, h2, hrew]
    have hKp : (capHorizon c X : ℝ) ^ p ≤ C * (X : ℝ) ^ ((p : ℝ) * β) := by
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le p
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ β) p, ← Real.rpow_mul hX_pos.le,
        mul_comm β (p : ℝ)] at hpow
      exact hpow
    have hexp_le : (p : ℝ) * β + -α ≤ -(α / 2) := by
      have hp_lt : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
      have hpb : (p : ℝ) * β ≤ α / 2 := by
        dsimp only [β]
        have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
        have hrew : (p : ℝ) * (α / (2 * ((p + 1 : ℕ) : ℝ))) =
            (α / 2) * ((p : ℝ) / ((p + 1 : ℕ) : ℝ)) := by ring
        rw [hrew]
        have hdiv_le : (p : ℝ) / ((p + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hp1_pos).mpr hp_lt
        nlinarith only [hdiv_le, hα]
      linarith only [hpb]
    calc ((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-α)
        ≤ (C * (X : ℝ) ^ ((p : ℝ) * β)) * (X : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_right hKp (Real.rpow_nonneg hX_pos.le _)
      _ = C * ((X : ℝ) ^ ((p : ℝ) * β) * (X : ℝ) ^ (-α)) := mul_assoc _ _ _
      _ = C * (X : ℝ) ^ ((p : ℝ) * β + -α) := by rw [← Real.rpow_add hX_pos]
      _ ≤ C * (X : ℝ) ^ (-(α / 2)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX_ge1 hexp_le) hC

/-! ### Unified Observable Error Bounds (Coeff vs Limiting Distribution, & Real vs Coeff) -/

/-- Helper: `∑ k ∈ Finset.Icc 1 K, ((2 ^ k + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ K` for all `K ≥ 1`. -/
private theorem sum_Icc_two_pow_add_one_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, ((2 ^ k + 1 : ℕ) : ℝ) ≤ 3 * (2 : ℝ) ^ K := by
  have h1 : ∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), pow_succ]
      linarith only [ih]
  have h2 : ∑ _k ∈ Finset.Icc 1 K, (1 : ℝ) ≤ (2 : ℝ) ^ K := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hK_le : K + 1 - 1 ≤ 2 ^ K := by
      have := Nat.lt_two_pow_self (n := K)
      omega
    exact_mod_cast hK_le
  have hrew : ∑ k ∈ Finset.Icc 1 K, ((2 ^ k + 1 : ℕ) : ℝ) =
      (∑ k ∈ Finset.Icc 1 K, (2 : ℝ) ^ k) + (∑ _k ∈ Finset.Icc 1 K, (1 : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; rfl
  linarith only [hrew, h1, h2]

/-- **Unified Empirical-vs-Terras Observable Error Bound (Coefficient Stopping Time)**:
for any observable `f : ℕ → ℝ` satisfying `0 ≤ f k ≤ B` on `k ≤ K`, and any `X ≥ 1`,
`|(1 / X) ∑_{n=1}^X f (cappedCoeffStop K n) - ∑_{k ≤ K} f k * terrasDensity k| ≤ B / X + 6 * B * 2^K / X + B * terrasTailDensity K`. -/
private theorem empirical_coeff_observable_error_le
    (f : ℕ → ℝ) (B : ℝ) (K X : ℕ) (hX : 1 ≤ X) (hB : 0 ≤ B)
    (hf : ∀ k, k ≤ K → 0 ≤ f k ∧ f k ≤ B) :
    |(∑ n ∈ Finset.Icc 1 X, f (cappedCoeffStop K n)) / (X : ℝ) -
     ∑ k ∈ Finset.range (K + 1), f k * terrasDensity k| ≤
      B / (X : ℝ) + 6 * B * (2 : ℝ) ^ K / (X : ℝ) + B * terrasTailDensity K := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  let S : ℕ → Finset ℕ := fun k =>
    (Finset.Icc 2 X).filter (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k)
  let R : Finset ℕ :=
    (Finset.Icc 2 X).filter (fun n => ¬ (HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ K))
  have hIcc1 : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 X := by simp
  have hpart2 : Finset.Icc 2 X = ((Finset.Icc 1 K).biUnion S) ∪ R := by
    ext n
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, S, R, Finset.mem_filter]
    constructor
    · intro hn
      by_cases h : HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ K
      · left
        exact ⟨coeffStoppingTime n, ⟨coeffStoppingTime_pos h.1, h.2⟩, hn, h.1, rfl⟩
      · right; exact ⟨hn, h⟩
    · rintro (⟨_, _, hn, _, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hdisj_SR : Disjoint ((Finset.Icc 1 K).biUnion S) R := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_Icc, S, R, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨k, ⟨_, hkK⟩, _, hc, heq⟩
    exact h2.2 ⟨hc, heq ▸ hkK⟩
  have hdisj_S : Set.PairwiseDisjoint (↑(Finset.Icc 1 K) : Set ℕ) S := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [S, Finset.mem_filter] at h1 h2
    exact hne (h1.2.2.symm.trans h2.2.2)
  have hsum_Sk : ∀ k ∈ Finset.Icc 1 K,
      ∑ n ∈ S k, f (cappedCoeffStop K n) = ((S k).card : ℝ) * f k := by
    intro k hk
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hconst : ∀ n ∈ S k, f (cappedCoeffStop K n) = f k := by
      intro n hn
      rcases (Finset.mem_filter.mp hn).2 with ⟨hc, heq⟩
      unfold cappedCoeffStop
      simp only [hc, ↓reduceIte, heq, min_eq_left hkK]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsum_R : ∑ n ∈ R, f (cappedCoeffStop K n) = (R.card : ℝ) * f K := by
    have hconst : ∀ n ∈ R, f (cappedCoeffStop K n) = f K := by
      intro n hn
      have hnot := (Finset.mem_filter.mp hn).2
      unfold cappedCoeffStop
      split_ifs with hc
      · have hgt : K < coeffStoppingTime n := by
          by_contra hle; push Not at hle; exact hnot ⟨hc, hle⟩
        rw [min_eq_right hgt.le]
      · rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsum_decomp :
      (∑ n ∈ Finset.Icc 1 X, f (cappedCoeffStop K n)) / (X : ℝ) =
        f (cappedCoeffStop K 1) / (X : ℝ) +
        (∑ k ∈ Finset.Icc 1 K, f k * (((S k).card : ℝ) / (X : ℝ))) +
        f K * ((R.card : ℝ) / (X : ℝ)) := by
    rw [hIcc1, Finset.sum_insert h1_not_mem, hpart2, Finset.sum_union hdisj_SR,
      Finset.sum_biUnion hdisj_S, Finset.sum_congr rfl hsum_Sk, hsum_R]
    rw [add_div, add_div, ← add_assoc, Finset.sum_div]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · ring
  have hrange_eq : ∑ k ∈ Finset.range (K + 1), f k * terrasDensity k =
      ∑ k ∈ Finset.Icc 1 K, f k * terrasDensity k := by
    have hsplit : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), terrasDensity_zero, mul_zero, zero_add]
  have hcard_eq : (Finset.Icc 2 X).card = (∑ k ∈ Finset.Icc 1 K, (S k).card) + R.card := by
    rw [hpart2, Finset.card_union_of_disjoint hdisj_SR, Finset.card_biUnion hdisj_S]
  have hR_le : (R.card : ℝ) / (X : ℝ) ≤
      terrasTailDensity K + 3 * (2 : ℝ) ^ K / (X : ℝ) := by
    have hcard_le : (Finset.Icc 2 X).card ≤ X := by
      simp only [Nat.card_Icc]; omega
    have hsum_le1 : (∑ k ∈ Finset.Icc 1 K, ((S k).card : ℝ) / (X : ℝ)) + (R.card : ℝ) / (X : ℝ) ≤ 1 := by
      rw [← Finset.sum_div, ← add_div, div_le_one hX_pos]
      have hcast : (∑ k ∈ Finset.Icc 1 K, ((S k).card : ℝ)) + (R.card : ℝ) =
          ((Finset.Icc 2 X).card : ℝ) := by
        rw [hcard_eq]; push_cast; rfl
      rw [hcast]
      exact_mod_cast hcard_le
    have hdiff_sum :
        terrasCumDensity K - ∑ k ∈ Finset.Icc 1 K, ((S k).card : ℝ) / (X : ℝ) ≤
          3 * (2 : ℝ) ^ K / (X : ℝ) := by
      unfold terrasCumDensity
      rw [← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.Icc 1 K, (terrasDensity k - ((S k).card : ℝ) / (X : ℝ))
          ≤ ∑ k ∈ Finset.Icc 1 K, |((S k).card : ℝ) / (X : ℝ) - terrasDensity k| := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h := neg_le_abs (((S k).card : ℝ) / (X : ℝ) - terrasDensity k)
            linarith only [h]
        _ ≤ ∑ k ∈ Finset.Icc 1 K, ((2 ^ k + 1 : ℕ) : ℝ) / (X : ℝ) :=
            Finset.sum_le_sum fun k _ => coeffStoppingTime_density_error_le k X hX
        _ = (∑ k ∈ Finset.Icc 1 K, ((2 ^ k + 1 : ℕ) : ℝ)) / (X : ℝ) := (Finset.sum_div _ _ _).symm
        _ ≤ 3 * (2 : ℝ) ^ K / (X : ℝ) :=
            div_le_div_of_nonneg_right (sum_Icc_two_pow_add_one_le K) hX_pos.le
    unfold terrasTailDensity
    linarith only [hsum_le1, hdiff_sum]
  have hmid_err :
      |∑ k ∈ Finset.Icc 1 K, f k * (((S k).card : ℝ) / (X : ℝ)) -
       ∑ k ∈ Finset.Icc 1 K, f k * terrasDensity k| ≤
      3 * B * (2 : ℝ) ^ K / (X : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.Icc 1 K, (f k * (((S k).card : ℝ) / (X : ℝ)) - f k * terrasDensity k)|
        ≤ ∑ k ∈ Finset.Icc 1 K, |f k * (((S k).card : ℝ) / (X : ℝ)) - f k * terrasDensity k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 K, B * (((2 ^ k + 1 : ℕ) : ℝ) / (X : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
          have hfk := hf k hkK
          rw [← mul_sub, abs_mul, abs_of_nonneg hfk.1]
          exact mul_le_mul hfk.2 (coeffStoppingTime_density_error_le k X hX) (abs_nonneg _) hB
      _ = B * ((∑ k ∈ Finset.Icc 1 K, ((2 ^ k + 1 : ℕ) : ℝ)) / (X : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_div]
      _ ≤ B * (3 * (2 : ℝ) ^ K / (X : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (sum_Icc_two_pow_add_one_le K) hX_pos.le) hB
      _ = 3 * B * (2 : ℝ) ^ K / (X : ℝ) := by ring
  have hf1_bounds := hf (cappedCoeffStop K 1) (cappedCoeffStop_le K 1)
  have hfK_bounds := hf K le_rfl
  have hterm1 : |f (cappedCoeffStop K 1) / (X : ℝ)| ≤ B / (X : ℝ) := by
    rw [abs_of_nonneg (div_nonneg hf1_bounds.1 hX_pos.le)]
    exact div_le_div_of_nonneg_right hf1_bounds.2 hX_pos.le
  have htermR : |f K * ((R.card : ℝ) / (X : ℝ))| ≤
      B * terrasTailDensity K + 3 * B * (2 : ℝ) ^ K / (X : ℝ) := by
    have hnn : 0 ≤ f K * ((R.card : ℝ) / (X : ℝ)) :=
      mul_nonneg hfK_bounds.1 (div_nonneg (Nat.cast_nonneg _) hX_pos.le)
    rw [abs_of_nonneg hnn]
    calc f K * ((R.card : ℝ) / (X : ℝ))
        ≤ B * (terrasTailDensity K + 3 * (2 : ℝ) ^ K / (X : ℝ)) :=
          mul_le_mul hfK_bounds.2 hR_le (div_nonneg (Nat.cast_nonneg _) hX_pos.le) hB
      _ = B * terrasTailDensity K + 3 * B * (2 : ℝ) ^ K / (X : ℝ) := by ring
  rw [hsum_decomp, hrange_eq]
  have hrew :
      f (cappedCoeffStop K 1) / (X : ℝ) +
        (∑ k ∈ Finset.Icc 1 K, f k * (((S k).card : ℝ) / (X : ℝ))) +
        f K * ((R.card : ℝ) / (X : ℝ)) -
        ∑ k ∈ Finset.Icc 1 K, f k * terrasDensity k =
      f (cappedCoeffStop K 1) / (X : ℝ) +
        ((∑ k ∈ Finset.Icc 1 K, f k * (((S k).card : ℝ) / (X : ℝ)) -
          ∑ k ∈ Finset.Icc 1 K, f k * terrasDensity k) +
         f K * ((R.card : ℝ) / (X : ℝ))) := by ring
  rw [hrew]
  have htri1 := abs_add_le (f (cappedCoeffStop K 1) / (X : ℝ))
    ((∑ k ∈ Finset.Icc 1 K, f k * (((S k).card : ℝ) / (X : ℝ)) -
      ∑ k ∈ Finset.Icc 1 K, f k * terrasDensity k) +
     f K * ((R.card : ℝ) / (X : ℝ)))
  have htri2 := abs_add_le
    (∑ k ∈ Finset.Icc 1 K, f k * (((S k).card : ℝ) / (X : ℝ)) -
      ∑ k ∈ Finset.Icc 1 K, f k * terrasDensity k)
    (f K * ((R.card : ℝ) / (X : ℝ)))
  have h6 : 3 * B * (2 : ℝ) ^ K / (X : ℝ) + 3 * B * (2 : ℝ) ^ K / (X : ℝ) =
      6 * B * (2 : ℝ) ^ K / (X : ℝ) := by ring
  linarith only [htri1, htri2, hterm1, hmid_err, htermR, h6]

/-- **Unified Real-vs-Coefficient Empirical Observable Comparison Bound**:
for any observable `f : ℕ → ℝ` bounded in absolute value by `B` on `k ≤ K`, and any `X ≥ 2`,
the difference between the empirical average on `cappedRealStop K` and `cappedCoeffStop K`
over `[1, X]` is at most `(2 * B) * (1 + #bad(X)) / X`, where `#bad(X) ≤ C * X^(19/20)`. -/
private theorem empirical_real_sub_coeff_observable_abs_le
    (f : ℕ → ℝ) (B : ℝ) (K X : ℕ) (hX : 2 ≤ X)
    (hf : ∀ k, k ≤ K → |f k| ≤ B) :
    |(∑ n ∈ Finset.Icc 1 X, f (cappedRealStop K n)) / (X : ℝ) -
     (∑ n ∈ Finset.Icc 1 X, f (cappedCoeffStop K n)) / (X : ℝ)| ≤
      (2 * B) * (1 + (((Finset.Icc 2 X).filter
        (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n))).card : ℝ)) / (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  let bad : Finset ℕ := (Finset.Icc 2 X).filter
    (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
      stoppingTime n = coeffStoppingTime n))
  rw [← sub_div, abs_div, abs_of_pos hX_pos, ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ?_ hX_pos.le
  have hIcc1 : Finset.Icc 1 X = insert 1 (Finset.Icc 2 X) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h1_not_mem : (1 : ℕ) ∉ Finset.Icc 2 X := by simp
  have hterm_le : ∀ n : ℕ, |f (cappedRealStop K n) - f (cappedCoeffStop K n)| ≤ 2 * B := by
    intro n
    have h1 := hf (cappedRealStop K n) (cappedRealStop_le K n)
    have h2 := hf (cappedCoeffStop K n) (cappedCoeffStop_le K n)
    have htri := abs_sub (f (cappedRealStop K n)) (f (cappedCoeffStop K n))
    linarith only [htri, h1, h2]
  have hsum_bad :
      ∑ n ∈ Finset.Icc 2 X, |f (cappedRealStop K n) - f (cappedCoeffStop K n)| ≤
        (bad.card : ℝ) * (2 * B) := by
    have hzero : ∀ n ∈ Finset.Icc 2 X, n ∉ bad →
        |f (cappedRealStop K n) - f (cappedCoeffStop K n)| = 0 := by
      intro n hn hnb
      have hgood : HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
          stoppingTime n = coeffStoppingTime n := by
        by_contra hnot
        exact hnb (Finset.mem_filter.mpr ⟨hn, hnot⟩)
      rw [cappedRealStop_eq_cappedCoeffStop hgood.1 hgood.2.1 hgood.2.2, sub_self, abs_zero]
    rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
    calc ∑ n ∈ bad, |f (cappedRealStop K n) - f (cappedCoeffStop K n)|
        ≤ ∑ _n ∈ bad, (2 * B) := Finset.sum_le_sum fun n _ => hterm_le n
      _ = (bad.card : ℝ) * (2 * B) := by rw [Finset.sum_const, nsmul_eq_mul]
  calc |∑ n ∈ Finset.Icc 1 X, (f (cappedRealStop K n) - f (cappedCoeffStop K n))|
      ≤ ∑ n ∈ Finset.Icc 1 X, |f (cappedRealStop K n) - f (cappedCoeffStop K n)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = |f (cappedRealStop K 1) - f (cappedCoeffStop K 1)| +
        ∑ n ∈ Finset.Icc 2 X, |f (cappedRealStop K n) - f (cappedCoeffStop K n)| := by
        rw [hIcc1, Finset.sum_insert h1_not_mem]
    _ ≤ 2 * B + (bad.card : ℝ) * (2 * B) := by linarith only [hterm_le 1, hsum_bad]
    _ = (2 * B) * (1 + (bad.card : ℝ)) := by ring

/-! ### Empirical Moment & Variance Convergence on `[1, X]` -/

/-- **Empirical All-Order Moment Convergence (Coefficient Stopping Time)**:
for EVERY order `p : ℕ` and EVERY `0 < c < 1 / 2`, the empirical `p`-th moment of the capped
coefficient stopping time `min(σ_c(n), ⌊c log₂ X⌋₊)` over `[1, X]` converges unconditionally
to `terrasMoment p`. -/
theorem empirical_coeffStoppingTime_moment_tendsto (p : ℕ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto (fun X : ℕ => empiricalCoeffMoment p (capHorizon c X) X)
      Filter.atTop (nhds (terrasMoment p)) := by
  have hK_top : Filter.Tendsto (capHorizon c) Filter.atTop Filter.atTop :=
    tendsto_capHorizon_atTop hc0
  have hmain : Filter.Tendsto (fun X : ℕ => terrasMomentTrunc p (capHorizon c X + 1))
      Filter.atTop (nhds (terrasMoment p)) :=
    (tendsto_terrasMomentTrunc p).comp ((Filter.tendsto_add_atTop_nat 1).comp hK_top)
  have herr_zero : Filter.Tendsto
      (fun X : ℕ =>
        |empiricalCoeffMoment p (capHorizon c X) X - terrasMomentTrunc p (capHorizon c X + 1)|)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℕ => ((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-(1 : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_capHorizon_pow_mul_rpow_neg_zero hc0 one_pos p
    have h1c : 0 < 1 - c := by linarith only [hc1]
    have h2 : Filter.Tendsto (fun X : ℕ => 6 * (((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-(1 - c))))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_capHorizon_pow_mul_rpow_neg_zero hc0 h1c p)
    have h3 : Filter.Tendsto
        (fun X : ℕ => ((capHorizon c X : ℝ) ^ p) * rhoHalf ^ (capHorizon c X))
        Filter.atTop (nhds 0) :=
      (tendsto_pow_mul_geom_zero rhoHalf_pos.le rhoHalf_lt_one p).comp hK_top
    have hhi : Filter.Tendsto
        (fun X : ℕ =>
          ((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-(1 : ℝ)) +
          6 * (((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-(1 - c))) +
          ((capHorizon c X : ℝ) ^ p) * rhoHalf ^ (capHorizon c X))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using (h1.add h2).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    set K := capHorizon c X
    have hbd := empirical_coeff_observable_error_le (fun k : ℕ => (k : ℝ) ^ p)
      ((K : ℝ) ^ p) K X hX1 (by positivity)
      (fun k hk => ⟨by positivity, pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) p⟩)
    have hterm1 : (K : ℝ) ^ p / (X : ℝ) = ((K : ℝ) ^ p) * (X : ℝ) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hX_pos.le, Real.rpow_one, div_eq_mul_inv]
    have hterm2 : 6 * (K : ℝ) ^ p * (2 : ℝ) ^ K / (X : ℝ) ≤
        6 * (((K : ℝ) ^ p) * (X : ℝ) ^ (-(1 - c))) := by
      have h2K := two_pow_capHorizon_le hc0 hX1
      have hrpow : (X : ℝ) ^ c / (X : ℝ) = (X : ℝ) ^ (-(1 - c)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (X : ℝ), ← Real.rpow_add hX_pos]
        congr 1; ring
      calc 6 * (K : ℝ) ^ p * (2 : ℝ) ^ K / (X : ℝ)
          ≤ 6 * (K : ℝ) ^ p * (X : ℝ) ^ c / (X : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2K (by positivity)) hX_pos.le
        _ = 6 * ((K : ℝ) ^ p * ((X : ℝ) ^ c / (X : ℝ))) := by ring
        _ = 6 * (((K : ℝ) ^ p) * (X : ℝ) ^ (-(1 - c))) := by rw [hrpow]
    have hterm3 : (K : ℝ) ^ p * terrasTailDensity K ≤ (K : ℝ) ^ p * rhoHalf ^ K :=
      mul_le_mul_of_nonneg_left (terrasTailDensity_le_rhoHalf_pow K) (by positivity)
    exact le_trans hbd (by linarith only [hterm1, hterm2, hterm3])
  rw [Metric.tendsto_atTop] at herr_zero hmain ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := herr_zero (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hmain (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun X hX => ?_⟩
  have h1 := hN₁ X (le_trans (le_max_left _ _) hX)
  have h2 := hN₂ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_abs] at h1
  rw [Real.dist_eq] at h2 ⊢
  have htri := abs_add_le
    (empiricalCoeffMoment p (capHorizon c X) X - terrasMomentTrunc p (capHorizon c X + 1))
    (terrasMomentTrunc p (capHorizon c X + 1) - terrasMoment p)
  have hrew : empiricalCoeffMoment p (capHorizon c X) X - terrasMoment p =
      (empiricalCoeffMoment p (capHorizon c X) X - terrasMomentTrunc p (capHorizon c X + 1)) +
      (terrasMomentTrunc p (capHorizon c X + 1) - terrasMoment p) := by ring
  rw [hrew]
  linarith only [htri, h1, h2]

/-- **Empirical All-Order Moment Convergence (Real Stopping Time `stoppingTime`)**:
for EVERY order `p : ℕ` and EVERY `0 < c < 1 / 2`, the empirical `p`-th moment of the capped
real stopping time `min(σ(n), ⌊c log₂ X⌋₊)` over `[1, X]` converges unconditionally
to `terrasMoment p`. -/
theorem empirical_stoppingTime_moment_tendsto (p : ℕ) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto (fun X : ℕ => empiricalRealMoment p (capHorizon c X) X)
      Filter.atTop (nhds (terrasMoment p)) := by
  obtain ⟨C, hC0, hCbd⟩ := card_stoppingTime_ne_or_infinite_le
  have hcoeff := empirical_coeffStoppingTime_moment_tendsto p hc0 hc1
  have hdiff_zero : Filter.Tendsto
      (fun X : ℕ =>
        |empiricalRealMoment p (capHorizon c X) X - empiricalCoeffMoment p (capHorizon c X) X|)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun X : ℕ => 2 * (((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-(1 : ℝ))))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_capHorizon_pow_mul_rpow_neg_zero hc0 one_pos p)
    have h2 : Filter.Tendsto
        (fun X : ℕ => (2 * C) * (((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-((1 : ℝ) / 20))))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_capHorizon_pow_mul_rpow_neg_zero hc0 (by norm_num) p)
    have hhi : Filter.Tendsto
        (fun X : ℕ =>
          2 * (((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-(1 : ℝ))) +
          (2 * C) * (((capHorizon c X : ℝ) ^ p) * (X : ℝ) ^ (-((1 : ℝ) / 20))))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with X hX2
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    set K := capHorizon c X
    have hbd := empirical_real_sub_coeff_observable_abs_le (fun k : ℕ => (k : ℝ) ^ p)
      ((K : ℝ) ^ p) K X hX2
      (fun k hk => by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) p)
    have hbad := hCbd X hX2
    have hstep1 :
        (2 * (K : ℝ) ^ p) * (1 + (((Finset.Icc 2 X).filter
          (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
            stoppingTime n = coeffStoppingTime n))).card : ℝ)) / (X : ℝ) ≤
        (2 * (K : ℝ) ^ p) * (1 + C * (X : ℝ) ^ ((19 : ℝ) / 20)) / (X : ℝ) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [hbad]) (by positivity)) hX_pos.le
    have hrew :
        (2 * (K : ℝ) ^ p) * (1 + C * (X : ℝ) ^ ((19 : ℝ) / 20)) / (X : ℝ) =
        2 * (((K : ℝ) ^ p) * (X : ℝ) ^ (-(1 : ℝ))) +
        (2 * C) * (((K : ℝ) ^ p) * (X : ℝ) ^ (-((1 : ℝ) / 20))) := by
      have hr1 : (1 : ℝ) / (X : ℝ) = (X : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg hX_pos.le, Real.rpow_one, one_div]
      have hr2 : (X : ℝ) ^ ((19 : ℝ) / 20) / (X : ℝ) = (X : ℝ) ^ (-((1 : ℝ) / 20)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (X : ℝ), ← Real.rpow_add hX_pos]
        congr 1; norm_num
      calc (2 * (K : ℝ) ^ p) * (1 + C * (X : ℝ) ^ ((19 : ℝ) / 20)) / (X : ℝ)
          = 2 * ((K : ℝ) ^ p * ((1 : ℝ) / (X : ℝ))) +
            (2 * C) * ((K : ℝ) ^ p * ((X : ℝ) ^ ((19 : ℝ) / 20) / (X : ℝ))) := by ring
        _ = 2 * (((K : ℝ) ^ p) * (X : ℝ) ^ (-(1 : ℝ))) +
            (2 * C) * (((K : ℝ) ^ p) * (X : ℝ) ^ (-((1 : ℝ) / 20))) := by rw [hr1, hr2]
    exact le_trans hbd (hstep1.trans_eq hrew)
  rw [Metric.tendsto_atTop] at hdiff_zero hcoeff ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hdiff_zero (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hcoeff (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun X hX => ?_⟩
  have h1 := hN₁ X (le_trans (le_max_left _ _) hX)
  have h2 := hN₂ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_abs] at h1
  rw [Real.dist_eq] at h2 ⊢
  have htri := abs_add_le
    (empiricalRealMoment p (capHorizon c X) X - empiricalCoeffMoment p (capHorizon c X) X)
    (empiricalCoeffMoment p (capHorizon c X) X - terrasMoment p)
  have hrew : empiricalRealMoment p (capHorizon c X) X - terrasMoment p =
      (empiricalRealMoment p (capHorizon c X) X - empiricalCoeffMoment p (capHorizon c X) X) +
      (empiricalCoeffMoment p (capHorizon c X) X - terrasMoment p) := by ring
  rw [hrew]
  linarith only [htri, h1, h2]

theorem empirical_coeffStoppingTime_mean_tendsto {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto (fun X : ℕ => empiricalCoeffMoment 1 (capHorizon c X) X)
      Filter.atTop (nhds (terrasMoment 1)) :=
  empirical_coeffStoppingTime_moment_tendsto 1 hc0 hc1

theorem empirical_stoppingTime_mean_tendsto {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto (fun X : ℕ => empiricalRealMoment 1 (capHorizon c X) X)
      Filter.atTop (nhds (terrasMoment 1)) :=
  empirical_stoppingTime_moment_tendsto 1 hc0 hc1

theorem empirical_coeffStoppingTime_var_tendsto {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto (fun X : ℕ => empiricalCoeffVar (capHorizon c X) X)
      Filter.atTop (nhds terrasVar) :=
  (empirical_coeffStoppingTime_moment_tendsto 2 hc0 hc1).sub
    ((empirical_coeffStoppingTime_moment_tendsto 1 hc0 hc1).pow 2)

theorem empirical_stoppingTime_var_tendsto {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto (fun X : ℕ => empiricalRealVar (capHorizon c X) X)
      Filter.atTop (nhds terrasVar) :=
  (empirical_stoppingTime_moment_tendsto 2 hc0 hc1).sub
    ((empirical_stoppingTime_moment_tendsto 1 hc0 hc1).pow 2)

/-! ### Empirical `[1, X]` Exponential MGF Phase Transition (`coeffStoppingTime` & `stoppingTime`) -/

/-- **Subcritical Empirical MGF Convergence (Coefficient Stopping Time)**:
for EVERY `t < binRate (Real.log 2 / Real.log 3)` and EVERY `0 < c < 1 / 2`,
`empiricalCoeffMGF t (capHorizon c X) X → terrasMGF t` as `X → ∞`. -/
theorem empirical_coeffStoppingTime_mgf_converges_of_lt {t c : ℝ}
    (ht : t < binRate (Real.log 2 / Real.log 3)) (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto (fun X : ℕ => empiricalCoeffMGF t (capHorizon c X) X)
      Filter.atTop (nhds (terrasMGF t)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_top : Filter.Tendsto (capHorizon c) Filter.atTop Filter.atTop :=
    tendsto_capHorizon_atTop hc0
  have hmain : Filter.Tendsto (fun X : ℕ => terrasMGFTrunc t (capHorizon c X + 1))
      Filter.atTop (nhds (terrasMGF t)) :=
    (tendsto_terrasMGFTrunc_of_lt ht).comp ((Filter.tendsto_add_atTop_nat 1).comp hK_top)
  set tpos : ℝ := max t 0
  have htpos_nn : 0 ≤ tpos := le_max_right t 0
  have htpos_lt : tpos < binRate (Real.log 2 / Real.log 3) :=
    max_lt ht binRate_log2_div_log3_pos
  have htpos_lt_tenth : tpos < (1 / 10 : ℝ) * Real.log 2 :=
    lt_trans htpos_lt binRate_log2_div_log3_lt_tenth_log2
  set γ : ℝ := c * tpos / Real.log 2
  have hγ_lt : γ < (1 : ℝ) / 20 := by
    dsimp only [γ]
    rw [div_lt_iff₀ hlog2]
    nlinarith only [hc0, hc1, htpos_nn, htpos_lt_tenth, hlog2]
  have h1γ : 0 < 1 - γ := by linarith only [hγ_lt]
  have h1cγ : 0 < 1 - (c + γ) := by linarith only [hc1, hγ_lt]
  have herr_zero : Filter.Tendsto
      (fun X : ℕ =>
        |empiricalCoeffMGF t (capHorizon c X) X - terrasMGFTrunc t (capHorizon c X + 1)|)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1 - γ))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_zero h1γ
    have h2 : Filter.Tendsto (fun X : ℕ => 6 * (X : ℝ) ^ (-(1 - (c + γ)))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_zero h1cγ)
    have h3 : Filter.Tendsto
        (fun X : ℕ => Real.exp (tpos * (capHorizon c X : ℝ)) * terrasTailDensity (capHorizon c X))
        Filter.atTop (nhds 0) :=
      (tendsto_exp_mul_terrasTailDensity_zero htpos_lt).comp hK_top
    have hhi : Filter.Tendsto
        (fun X : ℕ =>
          (X : ℝ) ^ (-(1 - γ)) + 6 * (X : ℝ) ^ (-(1 - (c + γ))) +
          Real.exp (tpos * (capHorizon c X : ℝ)) * terrasTailDensity (capHorizon c X))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using (h1.add h2).add h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    set K := capHorizon c X
    set B : ℝ := Real.exp (tpos * (K : ℝ))
    have hf_bd : ∀ k, k ≤ K → 0 ≤ Real.exp (t * (k : ℝ)) ∧ Real.exp (t * (k : ℝ)) ≤ B := by
      intro k hk
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr ?_⟩
      have hkR : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
      have h1 : t * (k : ℝ) ≤ tpos * (k : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left t 0) (Nat.cast_nonneg k)
      have h2 : tpos * (k : ℝ) ≤ tpos * (K : ℝ) :=
        mul_le_mul_of_nonneg_left hkR htpos_nn
      exact le_trans h1 h2
    have hbd := empirical_coeff_observable_error_le
      (fun k : ℕ => Real.exp (t * (k : ℝ))) B K X hX1 (Real.exp_pos _).le hf_bd
    have hB_le : B ≤ (X : ℝ) ^ γ := exp_mul_capHorizon_le hc0 htpos_nn hX1
    have h2K_le : (2 : ℝ) ^ K ≤ (X : ℝ) ^ c := two_pow_capHorizon_le hc0 hX1
    have hterm1 : B / (X : ℝ) ≤ (X : ℝ) ^ (-(1 - γ)) := by
      calc B / (X : ℝ)
          ≤ (X : ℝ) ^ γ / (X : ℝ) := div_le_div_of_nonneg_right hB_le hX_pos.le
        _ = (X : ℝ) ^ (-(1 - γ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (X : ℝ), ← Real.rpow_add hX_pos]
            congr 1; ring
    have hterm2 : 6 * B * (2 : ℝ) ^ K / (X : ℝ) ≤ 6 * (X : ℝ) ^ (-(1 - (c + γ))) := by
      have hprod : B * (2 : ℝ) ^ K ≤ (X : ℝ) ^ γ * (X : ℝ) ^ c :=
        mul_le_mul hB_le h2K_le (by positivity) (Real.rpow_nonneg hX_pos.le _)
      calc 6 * B * (2 : ℝ) ^ K / (X : ℝ)
          = 6 * (B * (2 : ℝ) ^ K) / (X : ℝ) := by ring
        _ ≤ 6 * ((X : ℝ) ^ γ * (X : ℝ) ^ c) / (X : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) hX_pos.le
        _ = 6 * (((X : ℝ) ^ γ * (X : ℝ) ^ c) * (X : ℝ) ^ (-(1 : ℝ))) := by
            rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
        _ = 6 * (X : ℝ) ^ (-(1 - (c + γ))) := by
            rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
            congr 2; ring
    exact le_trans hbd (by linarith only [hterm1, hterm2])
  rw [Metric.tendsto_atTop] at herr_zero hmain ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := herr_zero (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hmain (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun X hX => ?_⟩
  have h1 := hN₁ X (le_trans (le_max_left _ _) hX)
  have h2 := hN₂ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_abs] at h1
  rw [Real.dist_eq] at h2 ⊢
  have htri := abs_add_le
    (empiricalCoeffMGF t (capHorizon c X) X - terrasMGFTrunc t (capHorizon c X + 1))
    (terrasMGFTrunc t (capHorizon c X + 1) - terrasMGF t)
  have hrew : empiricalCoeffMGF t (capHorizon c X) X - terrasMGF t =
      (empiricalCoeffMGF t (capHorizon c X) X - terrasMGFTrunc t (capHorizon c X + 1)) +
      (terrasMGFTrunc t (capHorizon c X + 1) - terrasMGF t) := by ring
  rw [hrew]
  linarith only [htri, h1, h2]

/-- **Subcritical Empirical MGF Convergence (Real Stopping Time `stoppingTime`)**:
for EVERY `t < binRate (Real.log 2 / Real.log 3)` and EVERY `0 < c < 1 / 2`,
`empiricalRealMGF t (capHorizon c X) X → terrasMGF t` as `X → ∞`.
Crucially uses `binRate (Real.log 2 / Real.log 3) < (1 / 10) * Real.log 2` so that
`exp(t · K(X)) · X^{19/20} / X ≤ X^{c t / log 2 - 1/20} → 0` across the ENTIRE subcritical regime! -/
theorem empirical_stoppingTime_mgf_converges_of_lt {t c : ℝ}
    (ht : t < binRate (Real.log 2 / Real.log 3)) (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Filter.Tendsto (fun X : ℕ => empiricalRealMGF t (capHorizon c X) X)
      Filter.atTop (nhds (terrasMGF t)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨C, hC0, hCbd⟩ := card_stoppingTime_ne_or_infinite_le
  have hcoeff := empirical_coeffStoppingTime_mgf_converges_of_lt ht hc0 hc1
  set tpos : ℝ := max t 0
  have htpos_nn : 0 ≤ tpos := le_max_right t 0
  have htpos_lt : tpos < binRate (Real.log 2 / Real.log 3) :=
    max_lt ht binRate_log2_div_log3_pos
  have htpos_lt_tenth : tpos < (1 / 10 : ℝ) * Real.log 2 :=
    lt_trans htpos_lt binRate_log2_div_log3_lt_tenth_log2
  set γ : ℝ := c * tpos / Real.log 2
  have hγ_lt : γ < (1 : ℝ) / 20 := by
    dsimp only [γ]
    rw [div_lt_iff₀ hlog2]
    nlinarith only [hc0, hc1, htpos_nn, htpos_lt_tenth, hlog2]
  have h1γ : 0 < 1 - γ := by linarith only [hγ_lt]
  have hη : 0 < (1 : ℝ) / 20 - γ := by linarith only [hγ_lt]
  have hdiff_zero : Filter.Tendsto
      (fun X : ℕ =>
        |empiricalRealMGF t (capHorizon c X) X - empiricalCoeffMGF t (capHorizon c X) X|)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun X : ℕ => 2 * (X : ℝ) ^ (-(1 - γ))) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_zero h1γ)
    have h2 : Filter.Tendsto (fun X : ℕ => (2 * C) * (X : ℝ) ^ (-((1 : ℝ) / 20 - γ)))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_rpow_neg_zero hη)
    have hhi : Filter.Tendsto
        (fun X : ℕ => 2 * (X : ℝ) ^ (-(1 - γ)) + (2 * C) * (X : ℝ) ^ (-((1 : ℝ) / 20 - γ)))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with X hX2
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
    set K := capHorizon c X
    set B : ℝ := Real.exp (tpos * (K : ℝ))
    have hf_bd : ∀ k, k ≤ K → |Real.exp (t * (k : ℝ))| ≤ B := by
      intro k hk
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have hkR : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
      have h1 := mul_le_mul_of_nonneg_right (le_max_left t 0) (Nat.cast_nonneg k)
      have h2 := mul_le_mul_of_nonneg_left hkR htpos_nn
      exact le_trans h1 h2
    have hbd := empirical_real_sub_coeff_observable_abs_le
      (fun k : ℕ => Real.exp (t * (k : ℝ))) B K X hX2 hf_bd
    have hB_le : B ≤ (X : ℝ) ^ γ := exp_mul_capHorizon_le hc0 htpos_nn (by omega)
    have hbad := hCbd X hX2
    have hstep1 :
        (2 * B) * (1 + (((Finset.Icc 2 X).filter
          (fun n => ¬ (HasFiniteStoppingTime n ∧ HasFiniteCoeffStoppingTime n ∧
            stoppingTime n = coeffStoppingTime n))).card : ℝ)) / (X : ℝ) ≤
        (2 * (X : ℝ) ^ γ) * (1 + C * (X : ℝ) ^ ((19 : ℝ) / 20)) / (X : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hX_pos.le
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hB_le (by norm_num))
        (by linarith only [hbad])
        (by positivity)
        (by positivity)
    have hrew :
        (2 * (X : ℝ) ^ γ) * (1 + C * (X : ℝ) ^ ((19 : ℝ) / 20)) / (X : ℝ) =
        2 * (X : ℝ) ^ (-(1 - γ)) + (2 * C) * (X : ℝ) ^ (-((1 : ℝ) / 20 - γ)) := by
      have hr1 : (X : ℝ) ^ γ / (X : ℝ) = (X : ℝ) ^ (-(1 - γ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (X : ℝ), ← Real.rpow_add hX_pos]
        congr 1; ring
      have hr2 : (X : ℝ) ^ γ * (X : ℝ) ^ ((19 : ℝ) / 20) / (X : ℝ) =
          (X : ℝ) ^ (-((1 : ℝ) / 20 - γ)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one (X : ℝ), ← Real.rpow_add hX_pos,
          ← Real.rpow_add hX_pos]
        congr 1; ring
      calc (2 * (X : ℝ) ^ γ) * (1 + C * (X : ℝ) ^ ((19 : ℝ) / 20)) / (X : ℝ)
          = 2 * ((X : ℝ) ^ γ / (X : ℝ)) +
            (2 * C) * ((X : ℝ) ^ γ * (X : ℝ) ^ ((19 : ℝ) / 20) / (X : ℝ)) := by ring
        _ = 2 * (X : ℝ) ^ (-(1 - γ)) + (2 * C) * (X : ℝ) ^ (-((1 : ℝ) / 20 - γ)) := by
            rw [hr1, hr2]
    exact le_trans hbd (hstep1.trans_eq hrew)
  rw [Metric.tendsto_atTop] at hdiff_zero hcoeff ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hdiff_zero (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := hcoeff (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun X hX => ?_⟩
  have h1 := hN₁ X (le_trans (le_max_left _ _) hX)
  have h2 := hN₂ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_abs] at h1
  rw [Real.dist_eq] at h2 ⊢
  have htri := abs_add_le
    (empiricalRealMGF t (capHorizon c X) X - empiricalCoeffMGF t (capHorizon c X) X)
    (empiricalCoeffMGF t (capHorizon c X) X - terrasMGF t)
  have hrew : empiricalRealMGF t (capHorizon c X) X - terrasMGF t =
      (empiricalRealMGF t (capHorizon c X) X - empiricalCoeffMGF t (capHorizon c X) X) +
      (empiricalCoeffMGF t (capHorizon c X) X - terrasMGF t) := by ring
  rw [hrew]
  linarith only [htri, h1, h2]

/-- **Supercritical Empirical MGF Divergence (Coefficient Stopping Time)**:
for EVERY `t > binRate (Real.log 2 / Real.log 3)` and EVERY `c > 0`,
`empiricalCoeffMGF t (capHorizon c X) X → +∞` as `X → ∞`. -/
theorem empirical_coeffStoppingTime_mgf_diverges_of_gt {t c : ℝ}
    (ht : binRate (Real.log 2 / Real.log 3) < t) (hc0 : 0 < c) :
    Filter.Tendsto (fun X : ℕ => empiricalCoeffMGF t (capHorizon c X) X)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨o, ho⟩ := exists_beatty32_exp_mul_terrasDensity_gt ht (B + 1)
  set k₀ : ℕ := beatty32 o
  have hK_top := Filter.tendsto_atTop_atTop.mp (tendsto_capHorizon_atTop hc0) k₀
  obtain ⟨N₁, hN₁⟩ := hK_top
  have hdens_lim : Filter.Tendsto
      (fun X : ℕ =>
        (((Finset.Icc 2 X).filter
          (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k₀)).card : ℝ) / (X : ℝ))
      Filter.atTop (nhds (terrasDensity k₀)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (((2 ^ k₀ + 1 : ℕ) : ℝ) / ε)
    refine ⟨max N 1, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    have herr := coeffStoppingTime_density_error_le k₀ X hX1
    rw [Real.dist_eq]
    have hlt : ((2 ^ k₀ + 1 : ℕ) : ℝ) / (X : ℝ) < ε := by
      rw [div_lt_iff₀ hX_pos]
      have h1 : ((2 ^ k₀ + 1 : ℕ) : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have h2 : (N : ℝ) ≤ (X : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left _ _) hX)
      nlinarith only [h1, h2, hε]
    exact lt_of_le_of_lt herr hlt
  have hmul_lim : Filter.Tendsto
      (fun X : ℕ =>
        Real.exp (t * (k₀ : ℝ)) *
          ((((Finset.Icc 2 X).filter
            (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k₀)).card : ℝ) / (X : ℝ)))
      Filter.atTop (nhds (Real.exp (t * (k₀ : ℝ)) * terrasDensity k₀)) :=
    tendsto_const_nhds.mul hdens_lim
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hmul_lim (1 : ℝ) one_pos
  refine ⟨max (max N₁ N₂) 1, fun X hX => ?_⟩
  have hXN1 : N₁ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hXN2 : N₂ ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hkK : k₀ ≤ capHorizon c X := hN₁ X hXN1
  let Sk := (Finset.Icc 2 X).filter
    (fun n => HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n = k₀)
  have hsub : Sk ⊆ Finset.Icc 1 X := by
    intro n hn
    simp only [Sk, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨by omega, hn.1.2⟩
  have hlower : Real.exp (t * (k₀ : ℝ)) * ((Sk.card : ℝ) / (X : ℝ)) ≤
      empiricalCoeffMGF t (capHorizon c X) X := by
    unfold empiricalCoeffMGF
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hX_pos.le
    have hconst : ∑ n ∈ Sk, Real.exp (t * (cappedCoeffStop (capHorizon c X) n : ℝ)) =
        Real.exp (t * (k₀ : ℝ)) * (Sk.card : ℝ) := by
      have hterm : ∀ n ∈ Sk,
          Real.exp (t * (cappedCoeffStop (capHorizon c X) n : ℝ)) = Real.exp (t * (k₀ : ℝ)) := by
        intro n hn
        rcases (Finset.mem_filter.mp hn).2 with ⟨hc, heq⟩
        unfold cappedCoeffStop
        simp only [hc, ↓reduceIte, heq, min_eq_left hkK]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hconst]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  have hdist := hN₂ X hXN2
  rw [Real.dist_eq, abs_lt] at hdist
  linarith only [ho, hdist.1, hlower]

/-- **Supercritical Empirical MGF Divergence (Real Stopping Time `stoppingTime`)**:
for EVERY `t > binRate (Real.log 2 / Real.log 3)` and EVERY `c > 0`,
`empiricalRealMGF t (capHorizon c X) X → +∞` as `X → ∞`. -/
theorem empirical_stoppingTime_mgf_diverges_of_gt {t c : ℝ}
    (ht : binRate (Real.log 2 / Real.log 3) < t) (hc0 : 0 < c) :
    Filter.Tendsto (fun X : ℕ => empiricalRealMGF t (capHorizon c X) X)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨o, ho⟩ := exists_beatty32_exp_mul_terrasDensity_gt ht (B + 1)
  set k₀ : ℕ := beatty32 o
  obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp (tendsto_capHorizon_atTop hc0) k₀
  have hmul_lim : Filter.Tendsto
      (fun X : ℕ =>
        Real.exp (t * (k₀ : ℝ)) *
          ((((Finset.Icc 2 X).filter
            (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = k₀)).card : ℝ) / (X : ℝ)))
      Filter.atTop (nhds (Real.exp (t * (k₀ : ℝ)) * terrasDensity k₀)) :=
    tendsto_const_nhds.mul (tendsto_real_stoppingTime_density k₀)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hmul_lim (1 : ℝ) one_pos
  refine ⟨max (max N₁ N₂) 1, fun X hX => ?_⟩
  have hXN1 : N₁ ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hXN2 : N₂ ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hkK : k₀ ≤ capHorizon c X := hN₁ X hXN1
  let Sk := (Finset.Icc 2 X).filter
    (fun n => HasFiniteStoppingTime n ∧ stoppingTime n = k₀)
  have hsub : Sk ⊆ Finset.Icc 1 X := by
    intro n hn
    simp only [Sk, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨by omega, hn.1.2⟩
  have hlower : Real.exp (t * (k₀ : ℝ)) * ((Sk.card : ℝ) / (X : ℝ)) ≤
      empiricalRealMGF t (capHorizon c X) X := by
    unfold empiricalRealMGF
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ hX_pos.le
    have hconst : ∑ n ∈ Sk, Real.exp (t * (cappedRealStop (capHorizon c X) n : ℝ)) =
        Real.exp (t * (k₀ : ℝ)) * (Sk.card : ℝ) := by
      have hterm : ∀ n ∈ Sk,
          Real.exp (t * (cappedRealStop (capHorizon c X) n : ℝ)) = Real.exp (t * (k₀ : ℝ)) := by
        intro n hn
        rcases (Finset.mem_filter.mp hn).2 with ⟨hr, heq⟩
        unfold cappedRealStop
        simp only [hr, ↓reduceIte, heq, min_eq_left hkK]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [← hconst]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
  have hdist := hN₂ X hXN2
  rw [Real.dist_eq, abs_lt] at hdist
  linarith only [ho, hdist.1, hlower]

/-- **Master Empirical `[1, X]` MGF Phase-Transition Dichotomy** for BOTH `coeffStoppingTime`
and `stoppingTime` at every horizon `K(X) = ⌊c · log₂ X⌋₊` (`0 < c < 1 / 2`). -/
theorem empirical_stoppingTime_mgf_phase_transition {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    (∀ t : ℝ, t < binRate (Real.log 2 / Real.log 3) →
      Filter.Tendsto (fun X : ℕ => empiricalCoeffMGF t (capHorizon c X) X)
        Filter.atTop (nhds (terrasMGF t)) ∧
      Filter.Tendsto (fun X : ℕ => empiricalRealMGF t (capHorizon c X) X)
        Filter.atTop (nhds (terrasMGF t))) ∧
    (∀ t : ℝ, binRate (Real.log 2 / Real.log 3) < t →
      Filter.Tendsto (fun X : ℕ => empiricalCoeffMGF t (capHorizon c X) X)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun X : ℕ => empiricalRealMGF t (capHorizon c X) X)
        Filter.atTop Filter.atTop) :=
  ⟨fun _ ht =>
    ⟨empirical_coeffStoppingTime_mgf_converges_of_lt ht hc0 hc1,
     empirical_stoppingTime_mgf_converges_of_lt ht hc0 hc1⟩,
   fun _ ht =>
    ⟨empirical_coeffStoppingTime_mgf_diverges_of_gt ht hc0,
     empirical_stoppingTime_mgf_diverges_of_gt ht hc0⟩⟩

end EmpiricalMomentsAndMGF

/-!
## §4. Certified Pure-Kernel Quantitative Brackets for `E[σ]`, `E[σ²]`, and `Var(σ)`
-/

section CertifiedQuantitativeBrackets

private theorem beatty32_eq_of_bounds {o L : ℕ}
    (hle : 2 ^ L ≤ 3 ^ o) (hlt : 3 ^ o < 2 ^ (L + 1)) : beatty32 o = L + 1 := by
  unfold beatty32
  rw [(Nat.log_eq_iff (by norm_num)).mpr ⟨hle, hlt⟩]

private theorem not_isBeatty32_of_between {o k : ℕ}
    (h1 : beatty32 o < k) (h2 : k < beatty32 (o + 1)) : ¬ isBeatty32 k := by
  rintro ⟨m, rfl⟩
  by_cases hmo : m ≤ o
  · have := beatty32_strictMono.monotone hmo; omega
  · have := beatty32_strictMono.monotone (by omega : o + 1 ≤ m); omega

private theorem terrasDensity_eq_zero_of_between {o k : ℕ}
    (h1 : beatty32 o < k) (h2 : k < beatty32 (o + 1)) : terrasDensity k = 0 :=
  terrasDensity_eq_zero_of_not_isBeatty32 (not_isBeatty32_of_between h1 h2)

/-- Exact Terras density values for EVERY `k ≤ 26`, certified purely in-kernel from
`StoppingTimeSpectrum.oeis_A076227_table` and the Beatty gap criterion. -/
theorem terrasDensity_exact_le_26 :
    terrasDensity 0 = 0 ∧
    terrasDensity 1 = 1 / 2 ∧
    terrasDensity 2 = 1 / 4 ∧
    terrasDensity 3 = 0 ∧
    terrasDensity 4 = 1 / 16 ∧
    terrasDensity 5 = 2 / 32 ∧
    terrasDensity 6 = 0 ∧
    terrasDensity 7 = 3 / 128 ∧
    terrasDensity 8 = 7 / 256 ∧
    terrasDensity 9 = 0 ∧
    terrasDensity 10 = 12 / 1024 ∧
    terrasDensity 11 = 0 ∧
    terrasDensity 12 = 30 / 4096 ∧
    terrasDensity 13 = 85 / 8192 ∧
    terrasDensity 14 = 0 ∧
    terrasDensity 15 = 173 / 32768 ∧
    terrasDensity 16 = 476 / 65536 ∧
    terrasDensity 17 = 0 ∧
    terrasDensity 18 = 961 / 262144 ∧
    terrasDensity 19 = 0 ∧
    terrasDensity 20 = 2652 / 1048576 ∧
    terrasDensity 21 = 8045 / 2097152 ∧
    terrasDensity 22 = 0 ∧
    terrasDensity 23 = 17637 / 8388608 ∧
    terrasDensity 24 = 51033 / 16777216 ∧
    terrasDensity 25 = 0 ∧
    terrasDensity 26 = 108950 / 67108864 := by
  have htab := oeis_A076227_table
  have hb1 : beatty32 1 = 2 := beatty32_one
  have hb2 : beatty32 2 = 4 := beatty32_eq_of_bounds (o := 2) (L := 3) (by norm_num) (by norm_num)
  have hb3 : beatty32 3 = 5 := beatty32_eq_of_bounds (o := 3) (L := 4) (by norm_num) (by norm_num)
  have hb4 : beatty32 4 = 7 := beatty32_eq_of_bounds (o := 4) (L := 6) (by norm_num) (by norm_num)
  have hb5 : beatty32 5 = 8 := beatty32_eq_of_bounds (o := 5) (L := 7) (by norm_num) (by norm_num)
  have hb6 : beatty32 6 = 10 := beatty32_eq_of_bounds (o := 6) (L := 9) (by norm_num) (by norm_num)
  have hb7 : beatty32 7 = 12 := beatty32_eq_of_bounds (o := 7) (L := 11) (by norm_num) (by norm_num)
  have hb8 : beatty32 8 = 13 := beatty32_eq_of_bounds (o := 8) (L := 12) (by norm_num) (by norm_num)
  have hb9 : beatty32 9 = 15 := beatty32_eq_of_bounds (o := 9) (L := 14) (by norm_num) (by norm_num)
  have hb10 : beatty32 10 = 16 := beatty32_eq_of_bounds (o := 10) (L := 15) (by norm_num) (by norm_num)
  have hb11 : beatty32 11 = 18 := beatty32_eq_of_bounds (o := 11) (L := 17) (by norm_num) (by norm_num)
  have hb12 : beatty32 12 = 20 := beatty32_eq_of_bounds (o := 12) (L := 19) (by norm_num) (by norm_num)
  have hb13 : beatty32 13 = 21 := beatty32_eq_of_bounds (o := 13) (L := 20) (by norm_num) (by norm_num)
  have hb14 : beatty32 14 = 23 := beatty32_eq_of_bounds (o := 14) (L := 22) (by norm_num) (by norm_num)
  have hb15 : beatty32 15 = 24 := beatty32_eq_of_bounds (o := 15) (L := 23) (by norm_num) (by norm_num)
  have hb16 : beatty32 16 = 26 := beatty32_eq_of_bounds (o := 16) (L := 25) (by norm_num) (by norm_num)
  rcases htab with ⟨c1, c2, c4, c5, c7, c8, c10, c12, c13, c15, c16, c18, c20, c21, c23, c24, c26⟩
  refine ⟨terrasDensity_zero, terrasDensity_one, terrasDensity_two, terrasDensity_three,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold terrasDensity; rw [c4]; norm_num
  · unfold terrasDensity; rw [c5]; norm_num
  · exact terrasDensity_eq_zero_of_between (o := 3) (by norm_num [hb3]) (by norm_num [hb4])
  · unfold terrasDensity; rw [c7]; norm_num
  · unfold terrasDensity; rw [c8]; norm_num
  · exact terrasDensity_eq_zero_of_between (o := 5) (by norm_num [hb5]) (by norm_num [hb6])
  · unfold terrasDensity; rw [c10]; norm_num
  · exact terrasDensity_eq_zero_of_between (o := 6) (by norm_num [hb6]) (by norm_num [hb7])
  · unfold terrasDensity; rw [c12]; norm_num
  · unfold terrasDensity; rw [c13]; norm_num
  · exact terrasDensity_eq_zero_of_between (o := 8) (by norm_num [hb8]) (by norm_num [hb9])
  · unfold terrasDensity; rw [c15]; norm_num
  · unfold terrasDensity; rw [c16]; norm_num
  · exact terrasDensity_eq_zero_of_between (o := 10) (by norm_num [hb10]) (by norm_num [hb11])
  · unfold terrasDensity; rw [c18]; norm_num
  · exact terrasDensity_eq_zero_of_between (o := 11) (by norm_num [hb11]) (by norm_num [hb12])
  · unfold terrasDensity; rw [c20]; norm_num
  · unfold terrasDensity; rw [c21]; norm_num
  · exact terrasDensity_eq_zero_of_between (o := 13) (by norm_num [hb13]) (by norm_num [hb14])
  · unfold terrasDensity; rw [c23]; norm_num
  · unfold terrasDensity; rw [c24]; norm_num
  · exact terrasDensity_eq_zero_of_between (o := 15) (by norm_num [hb15]) (by norm_num [hb16])
  · unfold terrasDensity; rw [c26]; norm_num

private theorem sum_range_27_eq (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range 27, g k =
      g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 +
      g 10 + g 11 + g 12 + g 13 + g 14 + g 15 + g 16 + g 17 + g 18 + g 19 +
      g 20 + g 21 + g 22 + g 23 + g 24 + g 25 + g 26 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]

/-- Exact cumulative Terras distribution through `k = 26`:
`terrasCumDensity 26 = 33035745 / 33554432 ≈ 0.984542`. -/
theorem terrasCumDensity_26_eq :
    terrasCumDensity 26 = 33035745 / 33554432 := by
  rw [← terrasMomentTrunc_zero_eq_cum 26]
  unfold terrasMomentTrunc
  rw [sum_range_27_eq]
  rcases terrasDensity_exact_le_26 with
    ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
     d20, d21, d22, d23, d24, d25, d26⟩
  simp only [pow_zero, one_mul, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
    d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]
  norm_num

/-- Exact Terras survival tail at `k = 26`:
`terrasTailDensity 26 = 518687 / 33554432 ≈ 0.015458`. -/
theorem terrasTailDensity_26_eq :
    terrasTailDensity 26 = 518687 / 33554432 := by
  unfold terrasTailDensity
  rw [terrasCumDensity_26_eq]
  norm_num

/-- Exact truncated first moment through `k = 26`:
`terrasMomentTrunc 1 27 = 47670485 / 16777216 ≈ 2.841382`. -/
theorem terrasMomentTrunc_1_27_eq :
    terrasMomentTrunc 1 27 = 47670485 / 16777216 := by
  unfold terrasMomentTrunc
  rw [sum_range_27_eq]
  rcases terrasDensity_exact_le_26 with
    ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
     d20, d21, d22, d23, d24, d25, d26⟩
  simp only [pow_one, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
    d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]
  norm_num

/-- Exact truncated second moment through `k = 26`:
`terrasMomentTrunc 2 27 = 45804411 / 2097152 ≈ 21.841245`. -/
theorem terrasMomentTrunc_2_27_eq :
    terrasMomentTrunc 2 27 = 45804411 / 2097152 := by
  unfold terrasMomentTrunc
  rw [sum_range_27_eq]
  rcases terrasDensity_exact_le_26 with
    ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
     d20, d21, d22, d23, d24, d25, d26⟩
  simp only [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14,
    d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]
  norm_num

/-! ### Explicit Rational Upper Bound on `rhoHalf` and Telescoping Geometric Tail Bounds -/

/-- Certified pure-kernel upper bound `rhoHalf = (1 + √3) / (2√2) < 483 / 500 = 0.966`. -/
theorem rhoHalf_lt_483_div_500 : rhoHalf < (483 : ℝ) / 500 := by
  have hsqrt3 : Real.sqrt 3 < (17321 : ℝ) / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt2 : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  unfold rhoHalf
  rw [div_lt_iff₀ (by positivity)]
  nlinarith only [hsqrt3, hsqrt2]

/-- Certified fast-kernel bound `(483 / 500) ^ 120 < 16 / 1000`, proved via `120 = 5 · 4 · 6`. -/
private theorem pow_483_div_500_120_lt : ((483 : ℝ) / 500) ^ (120 : ℕ) < (16 : ℝ) / 1000 := by
  have h1 : ((483 : ℝ) / 500) ^ (5 : ℕ) < (8413 : ℝ) / 10000 := by norm_num
  have h2 : ((8413 : ℝ) / 10000) ^ (4 : ℕ) < (501 : ℝ) / 1000 := by norm_num
  have h3 : ((501 : ℝ) / 1000) ^ (6 : ℕ) < (16 : ℝ) / 1000 := by norm_num
  have h12 : (((483 : ℝ) / 500) ^ (5 : ℕ)) ^ (4 : ℕ) < (501 : ℝ) / 1000 :=
    lt_trans (pow_lt_pow_left₀ h1 (by positivity) (by decide)) h2
  have h123 : ((((483 : ℝ) / 500) ^ (5 : ℕ)) ^ (4 : ℕ)) ^ (6 : ℕ) < (16 : ℝ) / 1000 :=
    lt_trans (pow_lt_pow_left₀ h12 (by positivity) (by decide)) h3
  have hpow' : ((((483 : ℝ) / 500) ^ (5 : ℕ)) ^ (4 : ℕ)) ^ (6 : ℕ) = ((483 : ℝ) / 500) ^ (120 : ℕ) := by
    rw [← pow_mul, ← pow_mul]
  rwa [← hpow']

private theorem sum_Ico_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Ico K N, r ^ k ≤ r ^ K / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hid : ∑ k ∈ Finset.Ico K N, r ^ k = (r ^ K - r ^ N) / (1 - r) := by
    induction N, hKN using Nat.le_induction with
    | base => simp
    | succ N hKN ih =>
      rw [Finset.sum_Ico_succ_top hKN, ih, pow_succ]
      field_simp [h1r.ne']
      ring
  rw [hid]
  exact div_le_div_of_nonneg_right (by linarith only [pow_nonneg hr0 N]) h1r.le

private theorem sum_Ico_two_mul_add_one_eq {A B : ℕ} (hAB : A ≤ B) :
    ∑ k ∈ Finset.Ico A B, (2 * (k : ℝ) + 1) = (B : ℝ) ^ 2 - (A : ℝ) ^ 2 := by
  induction B, hAB using Nat.le_induction with
  | base => simp
  | succ B hAB ih =>
    rw [Finset.sum_Ico_succ_top hAB, ih]
    push_cast
    ring

private theorem sum_Ico_two_mul_add_one_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {K N : ℕ} (hKN : K ≤ N) :
    ∑ k ∈ Finset.Ico K N, (2 * (k : ℝ) + 1) * r ^ k ≤
      ((2 * (K : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2) * r ^ K := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let F : ℕ → ℝ := fun n =>
    ((2 * (n : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2) * r ^ n
  have htel : ∀ n : ℕ, F n - F (n + 1) = (2 * (n : ℝ) + 1) * r ^ n := by
    intro n
    dsimp only [F]
    rw [pow_succ]
    push_cast
    field_simp [h1r.ne']
    ring
  have hid : ∑ k ∈ Finset.Ico K N, (2 * (k : ℝ) + 1) * r ^ k = F K - F N := by
    induction N, hKN using Nat.le_induction with
    | base => simp
    | succ N hKN ih =>
      rw [Finset.sum_Ico_succ_top hKN, ih, ← htel N]
      ring
  have hFN_nn : 0 ≤ F N := by
    dsimp only [F]
    have h1 : 0 ≤ (2 * (N : ℝ) + 1) / (1 - r) := div_nonneg (by positivity) h1r.le
    have h2 : 0 ≤ 2 * r / (1 - r) ^ 2 := div_nonneg (by linarith only [hr0]) (sq_nonneg _)
    exact mul_nonneg (add_nonneg h1 h2) (pow_nonneg hr0 N)
  rw [hid]
  linarith only [hFN_nn]

private theorem range_split_three {A B N : ℕ} (hAB : A ≤ B) (hBN : B ≤ N) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, g k =
      (∑ k ∈ Finset.range A, g k) +
      (∑ k ∈ Finset.Ico A B, g k) +
      (∑ k ∈ Finset.Ico B N, g k) := by
  have h1 : Finset.range B = Finset.range A ∪ Finset.Ico A B := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd1 : Disjoint (Finset.range A) (Finset.Ico A B) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  have h2 : Finset.range N = Finset.range B ∪ Finset.Ico B N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd2 : Disjoint (Finset.range B) (Finset.Ico B N) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
  rw [h2, Finset.sum_union hd2, h1, Finset.sum_union hd1]

/-! ### Certified Quantitative Brackets for `E[σ]`, `E[σ²]`, and `Var(σ)` -/

/-- Exact certified rational lower bound on `E[σ] = terrasMoment 1`:
`109345519 / 33554432 ≤ terrasMoment 1` (`≈ 3.2587504`). -/
theorem terrasMoment_one_ge_exact :
    (109345519 : ℝ) / 33554432 ≤ terrasMoment 1 := by
  have hmono : Monotone (fun M : ℕ => ∑ k ∈ Finset.range M, terrasTailDensity k) := by
    refine monotone_nat_of_le_succ fun M => ?_
    rw [Finset.sum_range_succ]
    linarith only [terrasTailDensity_nonneg M]
  have hle : ∑ k ∈ Finset.range 27, terrasTailDensity k ≤ terrasMoment 1 :=
    ge_of_tendsto terrasMoment_one_eq_sum_tail
      (Filter.eventually_atTop.mpr ⟨27, fun M hM => hmono hM⟩)
  have hval : ∑ k ∈ Finset.range 27, terrasTailDensity k = (109345519 : ℝ) / 33554432 := by
    rw [Finset.sum_range_succ, sum_range_terrasTailDensity_eq 26,
      terrasMomentTrunc_1_27_eq, terrasTailDensity_26_eq]
    norm_num
  linarith only [hle, hval]

/-- **Certified Two-Sided Pure-Kernel Bracket for `E[σ] = terrasMoment 1`**:
`3258 / 1000 < terrasMoment 1 < 517 / 100` (in particular `3.258 < E[σ] < 5.17`,
straddling the true value `E[σ] ≈ 3.49265`). -/
theorem terrasMoment_one_bracket :
    (3258 : ℝ) / 1000 < terrasMoment 1 ∧ terrasMoment 1 < (517 : ℝ) / 100 := by
  constructor
  · have hlo := terrasMoment_one_ge_exact
    linarith only [hlo]
  · set r : ℝ := (483 : ℝ) / 500
    have hr0 : 0 ≤ r := by dsimp only [r]; norm_num
    have hr1 : r < 1 := by dsimp only [r]; norm_num
    have hub_const :
        terrasMomentTrunc 1 27 + 120 * terrasTailDensity 26 + ((16 : ℝ) / 1000) / (1 - r) <
          (517 : ℝ) / 100 := by
      rw [terrasMomentTrunc_1_27_eq, terrasTailDensity_26_eq]
      dsimp only [r]
      norm_num
    have hle_ev : ∀ N : ℕ, 120 ≤ N →
        ∑ k ∈ Finset.range N, terrasTailDensity k ≤
          terrasMomentTrunc 1 27 + 120 * terrasTailDensity 26 + ((16 : ℝ) / 1000) / (1 - r) := by
      intro N hN
      rw [range_split_three (A := 26) (B := 120) (by decide) hN]
      have hA : ∑ k ∈ Finset.range 26, terrasTailDensity k =
          terrasMomentTrunc 1 27 + 26 * terrasTailDensity 26 := by
        simpa using sum_range_terrasTailDensity_eq 26
      have hB : ∑ k ∈ Finset.Ico 26 120, terrasTailDensity k ≤ 94 * terrasTailDensity 26 := by
        calc ∑ k ∈ Finset.Ico 26 120, terrasTailDensity k
            ≤ ∑ _k ∈ Finset.Ico 26 120, terrasTailDensity 26 :=
              Finset.sum_le_sum fun k hk => terrasTailDensity_antitone (Finset.mem_Ico.mp hk).1
          _ = 94 * terrasTailDensity 26 := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; norm_num
      have hC : ∑ k ∈ Finset.Ico 120 N, terrasTailDensity k ≤ ((16 : ℝ) / 1000) / (1 - r) := by
        calc ∑ k ∈ Finset.Ico 120 N, terrasTailDensity k
            ≤ ∑ k ∈ Finset.Ico 120 N, r ^ k := by
              refine Finset.sum_le_sum fun k _ => ?_
              exact le_trans (terrasTailDensity_le_rhoHalf_pow k)
                (pow_le_pow_left₀ rhoHalf_pos.le rhoHalf_lt_483_div_500.le k)
          _ ≤ r ^ 120 / (1 - r) := sum_Ico_geom_le hr0 hr1 hN
          _ ≤ ((16 : ℝ) / 1000) / (1 - r) :=
              div_le_div_of_nonneg_right pow_483_div_500_120_lt.le (sub_pos.mpr hr1).le
      linarith only [hA, hB, hC]
    have hlim_le : terrasMoment 1 ≤
        terrasMomentTrunc 1 27 + 120 * terrasTailDensity 26 + ((16 : ℝ) / 1000) / (1 - r) :=
      le_of_tendsto terrasMoment_one_eq_sum_tail (Filter.eventually_atTop.mpr ⟨120, hle_ev⟩)
    linarith only [hlim_le, hub_const]

/-- Exact certified rational lower bound on `E[σ²] = terrasMoment 2`:
`1110993399 / 33554432 ≤ terrasMoment 2` (`≈ 33.110183`). -/
theorem terrasMoment_two_ge_exact :
    (1110993399 : ℝ) / 33554432 ≤ terrasMoment 2 := by
  have hmono : Monotone (fun M : ℕ =>
      ∑ k ∈ Finset.range M, (2 * (k : ℝ) + 1) * terrasTailDensity k) := by
    refine monotone_nat_of_le_succ fun M => ?_
    rw [Finset.sum_range_succ]
    have hnn : 0 ≤ (2 * (M : ℝ) + 1) * terrasTailDensity M :=
      mul_nonneg (by positivity) (terrasTailDensity_nonneg M)
    linarith only [hnn]
  have hle : ∑ k ∈ Finset.range 27, (2 * (k : ℝ) + 1) * terrasTailDensity k ≤ terrasMoment 2 :=
    ge_of_tendsto terrasMoment_two_eq_sum_tail
      (Filter.eventually_atTop.mpr ⟨27, fun M hM => hmono hM⟩)
  have hval : ∑ k ∈ Finset.range 27, (2 * (k : ℝ) + 1) * terrasTailDensity k =
      (1110993399 : ℝ) / 33554432 := by
    rw [Finset.sum_range_succ, sum_range_two_mul_add_one_terrasTailDensity_eq 26,
      terrasMomentTrunc_2_27_eq, terrasTailDensity_26_eq]
    norm_num
  linarith only [hle, hval]

/-- **Certified Two-Sided Pure-Kernel Bracket for `E[σ²] = terrasMoment 2`**:
`3311 / 100 < terrasMoment 2 < 387` (straddling the true value `E[σ²] ≈ 54.21`). -/
theorem terrasMoment_two_bracket :
    (3311 : ℝ) / 100 < terrasMoment 2 ∧ terrasMoment 2 < (387 : ℝ) := by
  constructor
  · have hlo := terrasMoment_two_ge_exact
    linarith only [hlo]
  · set r : ℝ := (483 : ℝ) / 500
    have hr0 : 0 ≤ r := by dsimp only [r]; norm_num
    have hr1 : r < 1 := by dsimp only [r]; norm_num
    set tailUB : ℝ := ((2 * (120 : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2) * ((16 : ℝ) / 1000)
    have hub_const :
        terrasMomentTrunc 2 27 + (120 : ℝ) ^ 2 * terrasTailDensity 26 + tailUB < 387 := by
      dsimp only [tailUB, r]
      rw [terrasMomentTrunc_2_27_eq, terrasTailDensity_26_eq]
      norm_num
    have hle_ev : ∀ N : ℕ, 120 ≤ N →
        ∑ k ∈ Finset.range N, (2 * (k : ℝ) + 1) * terrasTailDensity k ≤
          terrasMomentTrunc 2 27 + (120 : ℝ) ^ 2 * terrasTailDensity 26 + tailUB := by
      intro N hN
      rw [range_split_three (A := 26) (B := 120) (by decide) hN]
      have hA : ∑ k ∈ Finset.range 26, (2 * (k : ℝ) + 1) * terrasTailDensity k =
          terrasMomentTrunc 2 27 + (26 : ℝ) ^ 2 * terrasTailDensity 26 := by
        simpa using sum_range_two_mul_add_one_terrasTailDensity_eq 26
      have hB : ∑ k ∈ Finset.Ico (26 : ℕ) 120, (2 * (k : ℝ) + 1) * terrasTailDensity k ≤
          ((120 : ℝ) ^ 2 - (26 : ℝ) ^ 2) * terrasTailDensity 26 := by
        calc ∑ k ∈ Finset.Ico (26 : ℕ) 120, (2 * (k : ℝ) + 1) * terrasTailDensity k
            ≤ ∑ k ∈ Finset.Ico (26 : ℕ) 120, (2 * (k : ℝ) + 1) * terrasTailDensity 26 :=
              Finset.sum_le_sum fun k hk =>
                mul_le_mul_of_nonneg_left
                  (terrasTailDensity_antitone (Finset.mem_Ico.mp hk).1) (by positivity)
          _ = (∑ k ∈ Finset.Ico (26 : ℕ) 120, (2 * (k : ℝ) + 1)) * terrasTailDensity 26 :=
              (Finset.sum_mul _ _ _).symm
          _ = ((120 : ℝ) ^ 2 - (26 : ℝ) ^ 2) * terrasTailDensity 26 := by
              rw [sum_Ico_two_mul_add_one_eq (by decide : 26 ≤ 120)]
              norm_num
      have hC : ∑ k ∈ Finset.Ico 120 N, (2 * (k : ℝ) + 1) * terrasTailDensity k ≤ tailUB := by
        have hcoef_nn : 0 ≤ (2 * (120 : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2 := by
          have h1r : 0 < 1 - r := sub_pos.mpr hr1
          exact add_nonneg (div_nonneg (by positivity) h1r.le)
            (div_nonneg (by linarith only [hr0]) (sq_nonneg _))
        calc ∑ k ∈ Finset.Ico 120 N, (2 * (k : ℝ) + 1) * terrasTailDensity k
            ≤ ∑ k ∈ Finset.Ico 120 N, (2 * (k : ℝ) + 1) * r ^ k := by
              refine Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left
                  (le_trans (terrasTailDensity_le_rhoHalf_pow k)
                    (pow_le_pow_left₀ rhoHalf_pos.le rhoHalf_lt_483_div_500.le k))
                  (by positivity)
          _ ≤ ((2 * (120 : ℝ) + 1) / (1 - r) + 2 * r / (1 - r) ^ 2) * r ^ 120 := by
              simpa using sum_Ico_two_mul_add_one_geom_le hr0 hr1 hN
          _ ≤ tailUB := mul_le_mul_of_nonneg_left pow_483_div_500_120_lt.le hcoef_nn
      linarith only [hA, hB, hC]
    have hlim_le : terrasMoment 2 ≤
        terrasMomentTrunc 2 27 + (120 : ℝ) ^ 2 * terrasTailDensity 26 + tailUB :=
      le_of_tendsto terrasMoment_two_eq_sum_tail (Filter.eventually_atTop.mpr ⟨120, hle_ev⟩)
    linarith only [hlim_le, hub_const]

/-- **Certified Two-Sided Pure-Kernel Bracket for `Var(σ) = terrasVar`**:
`2249 / 100 < terrasVar < 377` (straddling the true value `Var(σ) ≈ 42.012`).
The sharp lower bound `Var(σ) ≥ Var(min(σ, 27)) > 22.49` follows from `E[σ] < 5.17 < 27`
and the truncated-square monotonicity `(k - E[σ])^2 ≥ (27 - E[σ])^2` for all `k ≥ 27`. -/
theorem terrasVar_bracket :
    (2249 : ℝ) / 100 < terrasVar ∧ terrasVar < (377 : ℝ) := by
  have hm1 := terrasMoment_one_bracket
  have hm2 := terrasMoment_two_bracket
  constructor
  · set μ : ℝ := terrasMoment 1
    have hμ_lt27 : μ < 27 := by linarith only [hm1.2]
    have hge : ∀ M : ℕ, 27 ≤ M →
        (∑ k ∈ Finset.range 27, ((k : ℝ) - μ) ^ 2 * terrasDensity k) +
          (27 - μ) ^ 2 * (terrasCumDensity (M - 1) - terrasCumDensity 26) ≤
        ∑ k ∈ Finset.range M, ((k : ℝ) - μ) ^ 2 * terrasDensity k := by
      intro M hM
      have hsplit : Finset.range M = Finset.range 27 ∪ Finset.Ico 27 M := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 27) (Finset.Ico 27 M) := by
        rw [Finset.disjoint_left]
        intro k h1 h2; simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail_ge :
          (27 - μ) ^ 2 * (terrasCumDensity (M - 1) - terrasCumDensity 26) ≤
          ∑ k ∈ Finset.Ico 27 M, ((k : ℝ) - μ) ^ 2 * terrasDensity k := by
        have hIco_sum : ∑ k ∈ Finset.Ico 27 M, terrasDensity k =
            terrasCumDensity (M - 1) - terrasCumDensity 26 := by
          have h1 : terrasCumDensity (M - 1) = terrasMomentTrunc 0 M := by
            have := terrasMomentTrunc_zero_eq_cum (M - 1)
            rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at this
            exact this.symm
          have h2 : terrasCumDensity 26 = terrasMomentTrunc 0 27 :=
            (terrasMomentTrunc_zero_eq_cum 26).symm
          rw [h1, h2]
          unfold terrasMomentTrunc
          rw [hsplit, Finset.sum_union hdisj]
          simp only [pow_zero, one_mul, add_sub_cancel_left]
        rw [← hIco_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk27 : (27 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hk).1
        have hsq : (27 - μ) ^ 2 ≤ ((k : ℝ) - μ) ^ 2 := by
          nlinarith only [hk27, hμ_lt27]
        exact mul_le_mul_of_nonneg_right hsq (terrasDensity_nonneg k)
      linarith only [htail_ge]
    have hcum_lim : Filter.Tendsto (fun M : ℕ => terrasCumDensity (M - 1))
        Filter.atTop (nhds 1) := by
      have hsub : Filter.Tendsto (fun M : ℕ => M - 1) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro B
        exact ⟨B + 1, fun M hM => by omega⟩
      exact tendsto_terrasCumDensity_one.comp hsub
    have hlhs_lim : Filter.Tendsto
        (fun M : ℕ =>
          (∑ k ∈ Finset.range 27, ((k : ℝ) - μ) ^ 2 * terrasDensity k) +
          (27 - μ) ^ 2 * (terrasCumDensity (M - 1) - terrasCumDensity 26))
        Filter.atTop
        (nhds ((∑ k ∈ Finset.range 27, ((k : ℝ) - μ) ^ 2 * terrasDensity k) +
          (27 - μ) ^ 2 * terrasTailDensity 26)) := by
      unfold terrasTailDensity
      exact tendsto_const_nhds.add
        (tendsto_const_nhds.mul (hcum_lim.sub tendsto_const_nhds))
    have hvar_ge :
        (∑ k ∈ Finset.range 27, ((k : ℝ) - μ) ^ 2 * terrasDensity k) +
          (27 - μ) ^ 2 * terrasTailDensity 26 ≤ terrasVar :=
      le_of_tendsto_of_tendsto hlhs_lim tendsto_centered_sq_terrasVar
        (Filter.eventually_atTop.mpr ⟨27, hge⟩)
    have hexp27 :
        ∑ k ∈ Finset.range 27, ((k : ℝ) - μ) ^ 2 * terrasDensity k =
          terrasMomentTrunc 2 27 - 2 * μ * terrasMomentTrunc 1 27 +
          μ ^ 2 * terrasCumDensity 26 := by
      have h0 : terrasCumDensity 26 = terrasMomentTrunc 0 27 :=
        (terrasMomentTrunc_zero_eq_cum 26).symm
      rw [h0]
      unfold terrasMomentTrunc
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    set m1_lb : ℝ := terrasMomentTrunc 1 27 + 27 * terrasTailDensity 26
    set m2_lb : ℝ := terrasMomentTrunc 2 27 + (27 : ℝ) ^ 2 * terrasTailDensity 26
    have hquad_eq :
        (∑ k ∈ Finset.range 27, ((k : ℝ) - μ) ^ 2 * terrasDensity k) +
          (27 - μ) ^ 2 * terrasTailDensity 26 =
        (μ - m1_lb) ^ 2 + (m2_lb - m1_lb ^ 2) := by
      rw [hexp27]
      have hsum1 : terrasCumDensity 26 + terrasTailDensity 26 = 1 := by
        unfold terrasTailDensity; ring
      dsimp only [m1_lb, m2_lb]
      calc terrasMomentTrunc 2 27 - 2 * μ * terrasMomentTrunc 1 27 +
              μ ^ 2 * terrasCumDensity 26 + (27 - μ) ^ 2 * terrasTailDensity 26
          = (terrasMomentTrunc 2 27 + (27 : ℝ) ^ 2 * terrasTailDensity 26) -
            2 * μ * (terrasMomentTrunc 1 27 + 27 * terrasTailDensity 26) +
            μ ^ 2 * (terrasCumDensity 26 + terrasTailDensity 26) := by ring
        _ = (terrasMomentTrunc 2 27 + (27 : ℝ) ^ 2 * terrasTailDensity 26) -
            2 * μ * (terrasMomentTrunc 1 27 + 27 * terrasTailDensity 26) + μ ^ 2 * 1 := by
            rw [hsum1]
        _ = (μ - (terrasMomentTrunc 1 27 + 27 * terrasTailDensity 26)) ^ 2 +
            ((terrasMomentTrunc 2 27 + (27 : ℝ) ^ 2 * terrasTailDensity 26) -
              (terrasMomentTrunc 1 27 + 27 * terrasTailDensity 26) ^ 2) := by ring
    have hnum_lb : (2249 : ℝ) / 100 < m2_lb - m1_lb ^ 2 := by
      dsimp only [m1_lb, m2_lb]
      rw [terrasMomentTrunc_1_27_eq, terrasMomentTrunc_2_27_eq, terrasTailDensity_26_eq]
      norm_num
    have hsq_nn : 0 ≤ (μ - m1_lb) ^ 2 := sq_nonneg _
    linarith only [hvar_ge, hquad_eq, hnum_lb, hsq_nn]
  · unfold terrasVar
    have h1sq : ((3258 : ℝ) / 1000) ^ 2 < (terrasMoment 1) ^ 2 :=
      pow_lt_pow_left₀ hm1.1 (by norm_num) (by decide)
    have hnum : (387 : ℝ) - ((3258 : ℝ) / 1000) ^ 2 < 377 := by norm_num
    linarith only [hm2.2, h1sq, hnum]

end CertifiedQuantitativeBrackets

/-!
## §5. Master Summary Theorem (`terras_stoppingTime_moments_master`)
-/

section MasterTheorem

/-- **Master Theorem (`terras_stoppingTime_moments_master`)**:
unconditional complete moment, variance, exponential MGF phase-transition, empirical `[1, X]`
convergence, and certified pure-kernel quantitative bracket theorem for the Terras stopping time. -/
theorem terras_stoppingTime_moments_master :
    -- 1. Exact all-order moments, normalization, tail-sum formula, and positive variance:
    (∀ p : ℕ, BddAbove (Set.range (terrasMomentTrunc p)) ∧
      Filter.Tendsto (terrasMomentTrunc p) Filter.atTop (nhds (terrasMoment p))) ∧
    terrasMoment 0 = 1 ∧
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, terrasTailDensity k)
      Filter.atTop (nhds (terrasMoment 1)) ∧
    0 < terrasVar ∧
    -- 2. Exact exponential MGF phase transition at `t_c = binRate (Real.log 2 / Real.log 3)`:
    (0 < binRate (Real.log 2 / Real.log 3) ∧
      (∀ t : ℝ, t < binRate (Real.log 2 / Real.log 3) →
        BddAbove (Set.range (terrasMGFTrunc t)) ∧
        Filter.Tendsto (terrasMGFTrunc t) Filter.atTop (nhds (terrasMGF t))) ∧
      (∀ t : ℝ, binRate (Real.log 2 / Real.log 3) < t →
        ¬ BddAbove (Set.range (terrasMGFTrunc t)) ∧
        Filter.Tendsto (terrasMGFTrunc t) Filter.atTop Filter.atTop)) ∧
    -- 3. Empirical `[1, X]` moment, variance, and MGF phase-transition convergence for BOTH
    --    `coeffStoppingTime` and the real stopping time `stoppingTime` (`0 < c < 1 / 2`):
    (∀ c : ℝ, 0 < c → c < 1 / 2 →
      (∀ p : ℕ,
        Filter.Tendsto (fun X : ℕ => empiricalCoeffMoment p (capHorizon c X) X)
          Filter.atTop (nhds (terrasMoment p)) ∧
        Filter.Tendsto (fun X : ℕ => empiricalRealMoment p (capHorizon c X) X)
          Filter.atTop (nhds (terrasMoment p))) ∧
      Filter.Tendsto (fun X : ℕ => empiricalCoeffVar (capHorizon c X) X)
        Filter.atTop (nhds terrasVar) ∧
      Filter.Tendsto (fun X : ℕ => empiricalRealVar (capHorizon c X) X)
        Filter.atTop (nhds terrasVar) ∧
      (∀ t : ℝ, t < binRate (Real.log 2 / Real.log 3) →
        Filter.Tendsto (fun X : ℕ => empiricalCoeffMGF t (capHorizon c X) X)
          Filter.atTop (nhds (terrasMGF t)) ∧
        Filter.Tendsto (fun X : ℕ => empiricalRealMGF t (capHorizon c X) X)
          Filter.atTop (nhds (terrasMGF t))) ∧
      (∀ t : ℝ, binRate (Real.log 2 / Real.log 3) < t →
        Filter.Tendsto (fun X : ℕ => empiricalCoeffMGF t (capHorizon c X) X)
          Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun X : ℕ => empiricalRealMGF t (capHorizon c X) X)
          Filter.atTop Filter.atTop)) ∧
    -- 4. Certified pure-kernel quantitative two-sided brackets for `E[σ]`, `E[σ²]`, and `Var(σ)`:
    (((3258 : ℝ) / 1000 < terrasMoment 1 ∧ terrasMoment 1 < (517 : ℝ) / 100) ∧
     ((3311 : ℝ) / 100 < terrasMoment 2 ∧ terrasMoment 2 < (387 : ℝ)) ∧
     ((2249 : ℝ) / 100 < terrasVar ∧ terrasVar < (377 : ℝ))) :=
  ⟨fun p => ⟨terrasMomentTrunc_bddAbove p, tendsto_terrasMomentTrunc p⟩,
   terrasMoment_zero,
   terrasMoment_one_eq_sum_tail,
   terrasVar_pos,
   terrasMGF_phase_transition,
   fun _ hc0 hc1 =>
     ⟨fun p =>
        ⟨empirical_coeffStoppingTime_moment_tendsto p hc0 hc1,
         empirical_stoppingTime_moment_tendsto p hc0 hc1⟩,
      empirical_coeffStoppingTime_var_tendsto hc0 hc1,
      empirical_stoppingTime_var_tendsto hc0 hc1,
      fun _ ht =>
        ⟨empirical_coeffStoppingTime_mgf_converges_of_lt ht hc0 hc1,
         empirical_stoppingTime_mgf_converges_of_lt ht hc0 hc1⟩,
      fun _ ht =>
        ⟨empirical_coeffStoppingTime_mgf_diverges_of_gt ht hc0,
         empirical_stoppingTime_mgf_diverges_of_gt ht hc0⟩⟩,
   ⟨terrasMoment_one_bracket, terrasMoment_two_bracket, terrasVar_bracket⟩⟩

end MasterTheorem

end
