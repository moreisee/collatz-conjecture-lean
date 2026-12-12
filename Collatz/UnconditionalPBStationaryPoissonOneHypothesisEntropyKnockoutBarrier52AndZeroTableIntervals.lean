module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Collatz.UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
public import Collatz.UniversalAllQPhaseLawWaveletL2HilbertSchmidtSupercontractionAndKLDobrushinBridge
public import Collatz.FormalBarrier49BretagnolleHuberTriangularWaveletAnnihilationAndZeroLyapunovBridge
public import Collatz.WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich
public import Collatz.WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

/-!
# Phase 25 Pillar 3 — Batch 33 (`100%` Pure Theory, ZERO Finite Tables!): Unconditional `P_B`
# Stationary & Exact Poisson Potential, One-Hypothesis Pure-Entropy Global Descent Knockout,
# Pillar 1 ↔ Pillar 3 `3`-Step Bloch Bridge (`γ ∈ [0, 94/100]`), Formal Barrier `#52`
# (All-`L^q` `q ∈ (1, ∞]` Positivity Obstruction), & First Unconditional Zero-Table
# Continuous-Interval Exponential `L^q` Blowup (`∀ γ ∈ [0, 7/10]`)

This module (`100%` pure theory, ZERO finite tables, ZERO measure theory, ZERO `ℂ`) closes
Phase 25 Wave 9 Pillar 3 Targets A & B and formalizes Report `[MG3]`:

1. **`§1` (Universal Finite-State Geometric-Contraction Stationary Distribution & Exact
   Neumann-Series Poisson Potential Engine)**:
   For ANY nonempty finite state space `S : Finset ℕ`, ANY row-stochastic kernel `K` on `S`, and
   ANY `m ≥ 1` with `dobrushinTV S (markovPow S K m) < 1` (automatic from `0 < markovPow S K m u w`):
   - Existence & uniqueness of the stationary probability distribution `π` via pure real `tsum`,
   - Quantitative geometric ergodicity `finTV S (markovPush S (markovPow S K n) ν) π ≤ θ^(n/m) finTV S ν π`,
   - Strict positivity `∀ w ∈ S, 0 < π w` whenever `0 < markovPow S K m u w`,
   - Exact Neumann-series Poisson potential `ψ u := ∑' n, ∑ w ∈ S, markovPow S K n u w * h w` solving
     `ψ u - ∑ w ∈ S, K u w * ψ w = h u` for EVERY `π`-centered `h`, unique up to additive constant!

2. **`§2` (Exact Excursion Renewal Factorization `I - P_B = (I - D_B)(I - M_B)` & Unconditional
   Strictly Positive Unique `π_B` + Exact Poisson Potential `φ` for `P_B` on `U_3(L)`, `∀ L ≥ 2, ∀ γ`)**:
   Applies `§1` to Stage 639's strictly positive `L`-step excursion kernel `fullMBKer γ L`, lifts
   `piTildeB` to `π_B` via the exact doubling-orbit occupation resolvent `excursionKerB γ L`, proves
   strict positivity & uniqueness of `π_B`, and solves `(I - P_B) φ = f` EXACTLY via `(I - D_B)(I - M_B)`!

3. **`§3` (THE ONE-HYPOTHESIS ZERO-TABLE GLOBAL DESCENT KNOCKOUT & Pillar 1 ↔ Pillar 3 Bridges)**:
   - Strips Stage 639 to ONE SINGLE HYPOTHESIS:
     `∀ γ ∈ [0, 1), (∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH) → kappaQ k q p → +∞` (ZERO `π_B`/`φ` hypotheses,
     ZERO `S_max`, ZERO Foster–Lyapunov, ZERO finite tables!);
   - Wires `L^2` boundedness (`l2NormSqZ`), `L^∞` boundedness, wavelet-shell summability (`zShellL2`),
     and asymptotic shell contraction directly into the one-hypothesis knockout;
   - Reconciles Stage 638's `perronZP3` / `shellL2P3` point-for-point with `perronZ γ L` / `l2NormSqZ γ L`,
     and proves the exact `1`-line Bloch algebraic factorization
     `bloch_R(q, c) < 1 ⇔ 3 c q^3 < q + q^2 + q^3 + q^4 + q^5 - 1 - q^6`, wiring Stage 638's `3`-step
     Bloch correlation criterion directly to `kappaQ → +∞` across ALL `γ ∈ [0, 94/100]` (`c ≤ 0`, `+0.10`
     above KL `0.84`!), `γ ∈ [0, 9/10]` (`c ≤ 1/10`), and `γ ∈ [0, 17/20]` (`c ≤ 1/5`, `402×` above `[MG3]`'s `c_14`)!

4. **`§4` (`[MG3]` FORMAL BARRIER `#52` — Unified All-`L^q` [`q ∈ (1, ∞]`] Zero-Table Positivity
   Obstruction & FIRST UNCONDITIONAL Continuous-Interval Zero-Table `kappaQ → +∞` on `∀ γ ∈ [0, 7/10]`)**:
   - Proves strict pointwise `M_q > AM` (`∀ q > 1`) & `max > AM` (`q = ∞`) expansion
     `perronZ γ L u < phiPowerMean q γ L (perronZ γ L) u` and `< phiMaxMean γ L (perronZ γ L) u` at
     EVERY `L ≥ 2`, EVERY `γ : ℝ`, EVERY `u ∈ U_3(L)`, with uniform margin `ε > 0`, exponential growth
     `(1 + ε)^n`, universal Collatz–Wielandt No-Go (`1 < λ`), and universal `L^r`-norm No-Go (`1 < C`);
   - Proves exact closed-form `L = 2` `perronZ γ 2` formulas, exact `A_1 / G_1 = A_2 / G_2`, exact `9/23`
     linear stationary jump-rate bound `π_B(2) pActB(2) + π_B(8) pActB(8) ≤ 9/23`, and the FIRST `100%`
     unconditional, zero-table, zero-hypothesis continuous-interval exponential `L^q` blowup `∀ γ ∈ [0, 7/10]`!

5. **`§5`**: Grand Capstone Master Theorem unifying `§§1–4`.
-/

namespace UnconditionalPBStationaryPoissonOneHypothesisEntropyKnockoutBarrier52AndZeroTableIntervals

open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
open GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
open ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
open UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL
open UniversalAllQPhaseLawWaveletL2HilbertSchmidtSupercontractionAndKLDobrushinBridge
open FormalBarrier49BretagnolleHuberTriangularWaveletAnnihilationAndZeroLyapunovBridge

/-! ============================================================================================
    §0. Public Definitions
    ============================================================================================ -/

/-- Exact `P_B` doubling-orbit excursion occupation kernel `(I - D_B)^{-1}_{u, v}` on `U_3(L)`:
expected visits to `v` starting from `u` before the next active jump. -/
noncomputable def excursionKerB (γ : ℝ) (L u v : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
  (1 / (1 - orbB P)) * ∑ t ∈ Finset.range P, if (dbl3 L)^[t] u = v then orbB t else 0

/-- Exact `P_B` doubling-orbit excursion operator `((I - D_B)^{-1} f)(u)` on `U_3(L)`. -/
noncomputable def excursionOpB (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
  (1 / (1 - orbB P)) * ∑ t ∈ Finset.range P, orbB t * f ((dbl3 L)^[t] u)

/-- Normalized second moment `‖perronZ γ L‖_2^2 = (1 / |U_3(L)|) ∑_{u ∈ U_3(L)} (perronZ γ L u)^2`. -/
noncomputable def l2NormSqZ (γ : ℝ) (L : ℕ) : ℝ :=
  (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, (perronZ γ L u) ^ 2

/-- Level-`L` `U_3`-normalized wavelet shell `L^2` energy `‖perronZ γ L - perronZ γ (L - 1) ∘ mod 3^{L-1}‖_2^2`. -/
noncomputable def zShellL2 (γ : ℝ) (L : ℕ) : ℝ :=
  (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, (perronZ γ L u - perronZ γ (L - 1) (u % 3 ^ (L - 1))) ^ 2

/-- Three-point `L^q` power mean `M_q(a, b, c) = ((a^q + b^q + c^q) / 3)^{1 / q}` for `a, b, c ≥ 0, q > 0`. -/
noncomputable def powerMean3 (q a b c : ℝ) : ℝ :=
  ((a ^ q + b ^ q + c ^ q) / 3) ^ (1 / q)

/-- Exact `[MG3]` all-`L^q` nonlinear Perron-resolvent operator `Φ_L^{(q)}` on `U_3(L)`:
replaces the arithmetic `3`-fiber average `(1/3)(f_0 + f_1 + f_2)` in `(I - p_0 D_L)^{-1} (3 p A_L)`
by the `L^q` power mean `powerMean3 q f_0 f_1 f_2`. -/
noncomputable def phiPowerMean (q γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  (1 / (1 - p0 ^ P)) * ∑ t ∈ Finset.range P,
    p0 ^ t *
      (if ((dbl3 L)^[t] u) % 9 = 2 ∨ ((dbl3 L)^[t] u) % 9 = 8 then
        (3 * (1 - p0)) *
          powerMean3 q (f (oddLift3 L ((dbl3 L)^[t] u) 0))
            (f (oddLift3 L ((dbl3 L)^[t] u) 1))
            (f (oddLift3 L ((dbl3 L)^[t] u) 2))
      else 0)

/-- Exact `[MG3]` `L^∞` (`q = ∞`) nonlinear max-fiber Perron-resolvent operator `Φ_L^{(∞)}` on `U_3(L)`. -/
noncomputable def phiMaxMean (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  (1 / (1 - p0 ^ P)) * ∑ t ∈ Finset.range P,
    p0 ^ t *
      (if ((dbl3 L)^[t] u) % 9 = 2 ∨ ((dbl3 L)^[t] u) % 9 = 8 then
        (3 * (1 - p0)) *
          max (f (oddLift3 L ((dbl3 L)^[t] u) 0))
            (max (f (oddLift3 L ((dbl3 L)^[t] u) 1)) (f (oddLift3 L ((dbl3 L)^[t] u) 2)))
      else 0)

/-! ============================================================================================
    §1. Universal Finite-State Geometric-Contraction Stationary Distribution & Exact
        Neumann-Series Poisson Potential Engine
    ============================================================================================ -/

private lemma markovPow_nonneg_b33 {S : Finset ℕ} {K : ℕ → ℕ → ℝ}
    (hnn : ∀ u ∈ S, ∀ w ∈ S, 0 ≤ K u w) :
    ∀ (n : ℕ), ∀ u ∈ S, ∀ w ∈ S, 0 ≤ markovPow S K n u w := by
  intro n
  induction n with
  | zero =>
    intro u _ w _
    simp only [markovPow]
    split_ifs <;> norm_num
  | succ k ih =>
    intro u hu w hw
    simp only [markovPow]
    exact Finset.sum_nonneg fun x hx => mul_nonneg (ih u hu x hx) (hnn x hx w hw)

private lemma markovPow_row_sum_b33 {S : Finset ℕ} {K : ℕ → ℕ → ℝ}
    (hrow : ∀ u ∈ S, ∑ w ∈ S, K u w = 1) :
    ∀ (n : ℕ), ∀ u ∈ S, ∑ w ∈ S, markovPow S K n u w = 1 := by
  intro n
  induction n with
  | zero =>
    intro u hu
    simp only [markovPow]
    rw [Finset.sum_eq_single u]
    · simp
    · intro w _ hwu; simp [Ne.symm hwu]
    · intro hnu; exact absurd hu hnu
  | succ k ih =>
    intro u hu
    simp only [markovPow]
    rw [Finset.sum_comm]
    have h1 : ∀ x ∈ S, ∑ w ∈ S, markovPow S K k u x * K x w = markovPow S K k u x :=
      fun x hx => by rw [← Finset.mul_sum, hrow x hx, mul_one]
    rw [Finset.sum_congr rfl h1, ih u hu]

private lemma markovPow_add_b33 {S : Finset ℕ} (K : ℕ → ℕ → ℝ) (a b : ℕ) :
    ∀ u ∈ S, ∀ w ∈ S,
      markovPow S K (a + b) u w = ∑ x ∈ S, markovPow S K a u x * markovPow S K b x w := by
  induction b with
  | zero =>
    intro u _ w hw
    simp only [add_zero, markovPow]
    rw [Finset.sum_eq_single w]
    · simp
    · intro x _ hxw; simp [hxw]
    · intro hnw; exact absurd hw hnw
  | succ k ih =>
    intro u hu w hw
    have heq : a + (k + 1) = (a + k) + 1 := by omega
    rw [heq]
    simp only [markovPow]
    have h1 : ∑ y ∈ S, markovPow S K (a + k) u y * K y w =
        ∑ y ∈ S, (∑ x ∈ S, markovPow S K a u x * markovPow S K k x y) * K y w :=
      Finset.sum_congr rfl fun y hy => by rw [ih u hu y hy]
    rw [h1]
    have h2 : ∑ y ∈ S, (∑ x ∈ S, markovPow S K a u x * markovPow S K k x y) * K y w =
        ∑ y ∈ S, ∑ x ∈ S, markovPow S K a u x * (markovPow S K k x y * K y w) :=
      Finset.sum_congr rfl fun y _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]

private lemma markovPush_markovPow_zero_b33 {S : Finset ℕ} (K : ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    {w : ℕ} (hw : w ∈ S) :
    markovPush S (markovPow S K 0) μ w = μ w := by
  unfold markovPush
  simp only [markovPow]
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ huw; simp [huw]
  · intro hnw; exact absurd hw hnw

private lemma markovPush_markovPow_one_b33 {S : Finset ℕ} (K : ℕ → ℕ → ℝ) (μ : ℕ → ℝ)
    (w : ℕ) :
    markovPush S (markovPow S K 1) μ w = markovPush S K μ w := by
  unfold markovPush
  refine Finset.sum_congr rfl fun u hu => ?_
  have h1 : markovPow S K 1 u w = K u w := by
    simp only [markovPow]
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hxu; simp [Ne.symm hxu]
    · intro hnu; exact absurd hu hnu
  rw [h1]

private lemma markovPush_markovPow_add_b33 {S : Finset ℕ} (K : ℕ → ℕ → ℝ) (a b : ℕ) (μ : ℕ → ℝ)
    {w : ℕ} (hw : w ∈ S) :
    markovPush S (markovPow S K (a + b)) μ w =
      markovPush S (markovPow S K b) (markovPush S (markovPow S K a) μ) w := by
  unfold markovPush
  have h1 : ∑ u ∈ S, μ u * markovPow S K (a + b) u w =
      ∑ u ∈ S, ∑ x ∈ S, (μ u * markovPow S K a u x) * markovPow S K b x w :=
    Finset.sum_congr rfl fun u hu => by
      rw [markovPow_add_b33 K a b u hu w hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul]

private lemma markovPush_sum_eq_b33 {S : Finset ℕ} {K : ℕ → ℕ → ℝ}
    (hrow : ∀ u ∈ S, ∑ w ∈ S, K u w = 1) (μ : ℕ → ℝ) :
    ∑ w ∈ S, markovPush S K μ w = ∑ u ∈ S, μ u := by
  unfold markovPush
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u hu => by rw [← Finset.mul_sum, hrow u hu, mul_one]

private lemma markovPush_stat_pow_b33 {S : Finset ℕ} {K : ℕ → ℕ → ℝ} {π : ℕ → ℝ}
    (hstat : ∀ w ∈ S, markovPush S K π w = π w) :
    ∀ (n : ℕ), ∀ w ∈ S, markovPush S (markovPow S K n) π w = π w := by
  intro n
  induction n with
  | zero => intro w hw; exact markovPush_markovPow_zero_b33 K π hw
  | succ k ih =>
    intro w hw
    rw [markovPush_markovPow_add_b33 K k 1 π hw, markovPush_markovPow_one_b33 K _ w]
    have hcongr : markovPush S K (markovPush S (markovPow S K k) π) w = markovPush S K π w := by
      change ∑ x ∈ S, markovPush S (markovPow S K k) π x * K x w = ∑ x ∈ S, π x * K x w
      exact Finset.sum_congr rfl fun x hx => by rw [ih x hx]
    rw [hcongr, hstat w hw]

private lemma finTV_nonneg_b33 (S : Finset ℕ) (P Q : ℕ → ℝ) : 0 ≤ finTV S P Q := by
  unfold finTV
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma finTV_le_one_b33 {S : Finset ℕ} {P Q : ℕ → ℝ}
    (hPnn : ∀ i ∈ S, 0 ≤ P i) (hPsum : ∑ i ∈ S, P i = 1)
    (hQnn : ∀ i ∈ S, 0 ≤ Q i) (hQsum : ∑ i ∈ S, Q i = 1) :
    finTV S P Q ≤ 1 := by
  unfold finTV
  have h1 : ∑ i ∈ S, |P i - Q i| ≤ ∑ i ∈ S, (P i + Q i) :=
    Finset.sum_le_sum fun i hi => by
      calc |P i - Q i| ≤ |P i| + |Q i| := abs_sub _ _
        _ = P i + Q i := by rw [abs_of_nonneg (hPnn i hi), abs_of_nonneg (hQnn i hi)]
  rw [Finset.sum_add_distrib, hPsum, hQsum] at h1
  linarith

private lemma dobrushinTV_nonneg_b33 {S : Finset ℕ} (hSne : S.Nonempty) (K : ℕ → ℕ → ℝ) :
    0 ≤ dobrushinTV S K := by
  obtain ⟨u0, hu0⟩ := hSne
  have hne2 : (S ×ˢ S).Nonempty := ⟨(u0, u0), Finset.mem_product.2 ⟨hu0, hu0⟩⟩
  unfold dobrushinTV
  simp only [hne2, ↓reduceDIte]
  exact le_trans (finTV_nonneg_b33 S (K u0) (K u0))
    (Finset.le_sup' (s := S ×ˢ S) (f := fun p : ℕ × ℕ => finTV S (K p.1) (K p.2))
      (b := (u0, u0)) (Finset.mem_product.2 ⟨hu0, hu0⟩))

private lemma dobrushinTV_le_one_b33 {S : Finset ℕ} (hSne : S.Nonempty) {K : ℕ → ℕ → ℝ}
    (hnn : ∀ u ∈ S, ∀ w ∈ S, 0 ≤ K u w) (hrow : ∀ u ∈ S, ∑ w ∈ S, K u w = 1) :
    dobrushinTV S K ≤ 1 := by
  obtain ⟨u0, hu0⟩ := hSne
  have hne2 : (S ×ˢ S).Nonempty := ⟨(u0, u0), Finset.mem_product.2 ⟨hu0, hu0⟩⟩
  unfold dobrushinTV
  simp only [hne2, ↓reduceDIte]
  refine Finset.sup'_le hne2 _ fun p hp => ?_
  have hp' := Finset.mem_product.1 hp
  exact finTV_le_one_b33 (hnn p.1 hp'.1) (hrow p.1 hp'.1) (hnn p.2 hp'.2) (hrow p.2 hp'.2)

private lemma doeblinConst_pos_of_pos_b33 {S : Finset ℕ} (hSne : S.Nonempty) {K : ℕ → ℕ → ℝ}
    (hpos : ∀ u ∈ S, ∀ w ∈ S, 0 < K u w) :
    0 < doeblinConst S K := by
  unfold doeblinConst
  refine Finset.sum_pos (fun w hw => ?_) hSne
  simp only [hSne, ↓reduceDIte]
  exact (Finset.lt_inf'_iff hSne).2 fun u hu => hpos u hu w hw

private lemma finTV_markovPush_pow_geom_b33 {S : Finset ℕ} (hSne : S.Nonempty) {K : ℕ → ℕ → ℝ}
    (hnn : ∀ u ∈ S, ∀ w ∈ S, 0 ≤ K u w) (hrow : ∀ u ∈ S, ∑ w ∈ S, K u w = 1)
    {m : ℕ} (_hm : 1 ≤ m) (μ ν : ℕ → ℝ) (hsum : ∑ u ∈ S, μ u = ∑ u ∈ S, ν u) (n : ℕ) :
    finTV S (markovPush S (markovPow S K n) μ) (markovPush S (markovPow S K n) ν) ≤
      (dobrushinTV S (markovPow S K m)) ^ (n / m) * finTV S μ ν := by
  have hdob_thm := (universal_finite_state_pinsker_kl_data_processing_dobrushin_and_jensen_kl_overlap
    S hSne).2.2.1.1
  set θ := dobrushinTV S (markovPow S K m)
  have hθ_nn : 0 ≤ θ := dobrushinTV_nonneg_b33 hSne (markovPow S K m)
  have hpush_m : ∀ (a b : ℕ → ℝ), ∑ u ∈ S, a u = ∑ u ∈ S, b u →
      finTV S (markovPush S (markovPow S K m) a) (markovPush S (markovPow S K m) b) ≤
        θ * finTV S a b := fun a b hab =>
    (hdob_thm (markovPow S K m) (markovPow_row_sum_b33 hrow m)).2 a b hab
  have hpush_r : ∀ (r : ℕ) (a b : ℕ → ℝ), ∑ u ∈ S, a u = ∑ u ∈ S, b u →
      finTV S (markovPush S (markovPow S K r) a) (markovPush S (markovPow S K r) b) ≤
        finTV S a b := fun r a b hab => by
    have h1 := (hdob_thm (markovPow S K r) (markovPow_row_sum_b33 hrow r)).2 a b hab
    have hle1 := dobrushinTV_le_one_b33 hSne (markovPow_nonneg_b33 hnn r) (markovPow_row_sum_b33 hrow r)
    exact le_trans h1 (by nlinarith [finTV_nonneg_b33 S a b])
  have hpush_qm : ∀ (q : ℕ) (a b : ℕ → ℝ), ∑ u ∈ S, a u = ∑ u ∈ S, b u →
      finTV S (markovPush S (markovPow S K (q * m)) a) (markovPush S (markovPow S K (q * m)) b) ≤
        θ ^ q * finTV S a b := by
    intro q
    induction q with
    | zero =>
      intro a b _
      simp only [zero_mul, pow_zero, one_mul]
      have hcongr : finTV S (markovPush S (markovPow S K 0) a) (markovPush S (markovPow S K 0) b) =
          finTV S a b := by
        unfold finTV; congr 1
        exact Finset.sum_congr rfl fun w hw => by
          rw [markovPush_markovPow_zero_b33 K a hw, markovPush_markovPow_zero_b33 K b hw]
      rw [hcongr]
    | succ q' ih =>
      intro a b hab
      have heq : (q' + 1) * m = q' * m + m := by ring
      rw [heq]
      have hcongr : finTV S (markovPush S (markovPow S K (q' * m + m)) a)
            (markovPush S (markovPow S K (q' * m + m)) b) =
          finTV S (markovPush S (markovPow S K m) (markovPush S (markovPow S K (q' * m)) a))
            (markovPush S (markovPow S K m) (markovPush S (markovPow S K (q' * m)) b)) := by
        unfold finTV; congr 1
        exact Finset.sum_congr rfl fun w hw => by
          rw [markovPush_markovPow_add_b33 K (q' * m) m a hw,
            markovPush_markovPow_add_b33 K (q' * m) m b hw]
      rw [hcongr]
      have hsum_q : ∑ u ∈ S, markovPush S (markovPow S K (q' * m)) a u =
          ∑ u ∈ S, markovPush S (markovPow S K (q' * m)) b u := by
        rw [markovPush_sum_eq_b33 (markovPow_row_sum_b33 hrow (q' * m)),
          markovPush_sum_eq_b33 (markovPow_row_sum_b33 hrow (q' * m)), hab]
      have h1 := hpush_m _ _ hsum_q
      have h2 := ih a b hab
      have h3 := mul_le_mul_of_nonneg_left h2 hθ_nn
      rw [pow_succ']
      linarith
  have hdiv : n = (n / m) * m + n % m := by
    have := Nat.div_add_mod n m; linarith
  conv_lhs => rw [hdiv]
  have hcongr : finTV S (markovPush S (markovPow S K ((n / m) * m + n % m)) μ)
        (markovPush S (markovPow S K ((n / m) * m + n % m)) ν) =
      finTV S (markovPush S (markovPow S K (n % m)) (markovPush S (markovPow S K ((n / m) * m)) μ))
        (markovPush S (markovPow S K (n % m)) (markovPush S (markovPow S K ((n / m) * m)) ν)) := by
    unfold finTV; congr 1
    exact Finset.sum_congr rfl fun w hw => by
      rw [markovPush_markovPow_add_b33 K ((n / m) * m) (n % m) μ hw,
        markovPush_markovPow_add_b33 K ((n / m) * m) (n % m) ν hw]
  rw [hcongr]
  have hsum_q : ∑ u ∈ S, markovPush S (markovPow S K ((n / m) * m)) μ u =
      ∑ u ∈ S, markovPush S (markovPow S K ((n / m) * m)) ν u := by
    rw [markovPush_sum_eq_b33 (markovPow_row_sum_b33 hrow _),
      markovPush_sum_eq_b33 (markovPow_row_sum_b33 hrow _), hsum]
  exact le_trans (hpush_r (n % m) _ _ hsum_q) (hpush_qm (n / m) μ ν hsum)

private lemma tendsto_finset_sum_b33 {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun N => ∑ i ∈ s, f i N) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 : (fun N => ∑ i ∈ insert x s, f i N) = fun N => f x N + ∑ i ∈ s, f i N := by
      funext N; exact Finset.sum_insert hx
    rw [h1, Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma summable_geom_div_b33 {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {m : ℕ} (hm : 1 ≤ m) :
    Summable (fun n : ℕ => θ ^ (n / m)) := by
  refine summable_of_sum_range_le (c := (m : ℝ) / (1 - θ)) (fun n => pow_nonneg hθ0 _) ?_
  intro N
  have hle_Nm : N ≤ N * m := Nat.le_mul_of_pos_right N (by omega)
  have hsub : ∑ n ∈ Finset.range N, θ ^ (n / m) ≤ ∑ n ∈ Finset.range (N * m), θ ^ (n / m) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_Nm) (fun _ _ _ => pow_nonneg hθ0 _)
  have hblock : ∀ k : ℕ, ∑ n ∈ Finset.range (k * m), θ ^ (n / m) =
      (m : ℝ) * ∑ q ∈ Finset.range k, θ ^ q := by
    intro k
    induction k with
    | zero => simp
    | succ r ih =>
      have hsplit : Finset.range ((r + 1) * m) =
          Finset.range (r * m) ∪ Finset.Ico (r * m) ((r + 1) * m) := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have : r * m ≤ (r + 1) * m := Nat.mul_le_mul_right m (by omega)
        omega
      have hdisj : Disjoint (Finset.range (r * m)) (Finset.Ico (r * m) ((r + 1) * m)) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => by
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ]
      have hconst : ∀ n ∈ Finset.Ico (r * m) ((r + 1) * m), θ ^ (n / m) = θ ^ r := by
        intro n hn
        simp only [Finset.mem_Ico] at hn
        have hdiv : n / m = r := by
          have h1 : r ≤ n / m := (Nat.le_div_iff_mul_le (by omega)).2 hn.1
          have h2 : n / m < r + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 hn.2
          omega
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hsub_m : (r + 1) * m - r * m = m := by
        have : (r + 1) * m = r * m + m := by ring
        omega
      rw [hsub_m]; ring
  have hgeom : ∑ q ∈ Finset.range N, θ ^ q ≤ 1 / (1 - θ) := by
    have h1 := geom_sum_eq (ne_of_lt hθ1) N
    have hden : 0 < 1 - θ := sub_pos.2 hθ1
    rw [h1]
    have h2 : (θ ^ N - 1) / (θ - 1) = (1 - θ ^ N) / (1 - θ) := by
      have hne1 : θ - 1 ≠ 0 := ne_of_lt (by linarith)
      have hne2 : 1 - θ ≠ 0 := ne_of_gt hden
      field_simp [hne1, hne2]; ring
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ0 N]) (le_of_lt hden)
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
  calc ∑ n ∈ Finset.range N, θ ^ (n / m)
      ≤ ∑ n ∈ Finset.range (N * m), θ ^ (n / m) := hsub
    _ = (m : ℝ) * ∑ q ∈ Finset.range N, θ ^ q := hblock N
    _ ≤ (m : ℝ) * (1 / (1 - θ)) := mul_le_mul_of_nonneg_left hgeom hm_nn
    _ = (m : ℝ) / (1 - θ) := by ring

private lemma abs_sub_le_two_finTV_b33 {S : Finset ℕ} (P Q : ℕ → ℝ) {w : ℕ} (hw : w ∈ S) :
    |P w - Q w| ≤ 2 * finTV S P Q := by
  unfold finTV
  have h1 := Finset.single_le_sum (f := fun i => |P i - Q i|) (fun _ _ => abs_nonneg _) hw
  linarith

private lemma abs_sum_mul_le_two_finTV_b33 {S : Finset ℕ} (P Q h : ℕ → ℝ) {M : ℝ}
    (hM : ∀ w ∈ S, |h w| ≤ M) :
    |∑ w ∈ S, (P w - Q w) * h w| ≤ 2 * M * finTV S P Q := by
  have h1 : |∑ w ∈ S, (P w - Q w) * h w| ≤ ∑ w ∈ S, |(P w - Q w) * h w| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ w ∈ S, |(P w - Q w) * h w| ≤ ∑ w ∈ S, |P w - Q w| * M :=
    Finset.sum_le_sum fun w hw => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM w hw) (abs_nonneg _)
  rw [← Finset.sum_mul] at h2
  unfold finTV
  linarith

/-- **`§1` (Universal Finite-State Geometric-Contraction Stationary Distribution & Exact
Neumann-Series Poisson Potential Engine)**:
For ANY nonempty finite state space `S : Finset ℕ`, ANY row-stochastic Markov kernel `K` on `S`,
and ANY `m ≥ 1`:
1. Strict `m`-step positivity `∀ u ∈ S, ∀ w ∈ S, 0 < markovPow S K m u w` immediately implies
   `0 < doeblinConst S (markovPow S K m)` and `dobrushinTV S (markovPow S K m) < 1`;
2. Whenever `dobrushinTV S (markovPow S K m) < 1`:
   - There exists a **UNIQUE** stationary probability distribution `π` on `S` (`∀ w ∈ S, 0 ≤ π w`,
     `∑ w ∈ S, π w = 1`, `∀ w ∈ S, markovPush S K π w = π w`),
   - **Quantitative geometric ergodicity**: for EVERY probability distribution `ν` on `S` and EVERY `n`,
     `finTV S (markovPush S (markovPow S K n) ν) π ≤ (dobrushinTV S (markovPow S K m)) ^ (n / m) * finTV S ν π`,
   - **Strict positivity**: if `∀ u ∈ S, ∀ w ∈ S, 0 < markovPow S K m u w`, then `∀ w ∈ S, 0 < π w`,
   - **Exact Neumann-series Poisson potential**: for EVERY `h : ℕ → ℝ` with `∑ u ∈ S, π u * h u = 0`,
     there exists `ψ : ℕ → ℝ` solving `∀ u ∈ S, ψ u - ∑ w ∈ S, K u w * ψ w = h u`, unique up to
     an additive constant on `S`! -/
theorem universal_finite_state_geometric_ergodicity_stationary_and_poisson_potential
    (S : Finset ℕ) (hSne : S.Nonempty) (K : ℕ → ℕ → ℝ)
    (hnn : ∀ u ∈ S, ∀ w ∈ S, 0 ≤ K u w) (hrow : ∀ u ∈ S, ∑ w ∈ S, K u w = 1)
    (m : ℕ) (hm : 1 ≤ m) :
    ((∀ u ∈ S, ∀ w ∈ S, 0 < markovPow S K m u w) →
      0 < doeblinConst S (markovPow S K m) ∧ dobrushinTV S (markovPow S K m) < 1) ∧
    (dobrushinTV S (markovPow S K m) < 1 →
      ∃ π : ℕ → ℝ,
        (∀ w ∈ S, 0 ≤ π w) ∧
        (∑ w ∈ S, π w = 1) ∧
        (∀ w ∈ S, markovPush S K π w = π w) ∧
        (∀ π' : ℕ → ℝ, (∀ w ∈ S, 0 ≤ π' w) → ∑ w ∈ S, π' w = 1 →
          (∀ w ∈ S, markovPush S K π' w = π' w) → ∀ w ∈ S, π' w = π w) ∧
        (∀ ν : ℕ → ℝ, ∑ u ∈ S, ν u = 1 → ∀ n : ℕ,
          finTV S (markovPush S (markovPow S K n) ν) π ≤
            (dobrushinTV S (markovPow S K m)) ^ (n / m) * finTV S ν π) ∧
        ((∀ u ∈ S, ∀ w ∈ S, 0 < markovPow S K m u w) → ∀ w ∈ S, 0 < π w) ∧
        (∀ h : ℕ → ℝ, ∑ u ∈ S, π u * h u = 0 →
          ∃ ψ : ℕ → ℝ,
            (∀ u ∈ S, ψ u - ∑ w ∈ S, K u w * ψ w = h u) ∧
            (∀ ψ' : ℕ → ℝ, (∀ u ∈ S, ψ' u - ∑ w ∈ S, K u w * ψ' w = h u) →
              ∃ c : ℝ, ∀ u ∈ S, ψ' u - ψ u = c))) := by
  have hdob_thm := (universal_finite_state_pinsker_kl_data_processing_dobrushin_and_jensen_kl_overlap
    S hSne).2.2.1.1
  constructor
  · intro hpos
    have hdoeb := doeblinConst_pos_of_pos_b33 hSne hpos
    have hle := (hdob_thm (markovPow S K m) (markovPow_row_sum_b33 hrow m)).1
    exact ⟨hdoeb, by linarith⟩
  · intro hθ1
    set θ := dobrushinTV S (markovPow S K m)
    have hθ0 : 0 ≤ θ := dobrushinTV_nonneg_b33 hSne (markovPow S K m)
    obtain ⟨u0, hu0⟩ := id hSne
    let μ : ℕ → ℕ → ℝ := fun n w => markovPow S K n u0 w
    have hμ_nn : ∀ n : ℕ, ∀ w ∈ S, 0 ≤ μ n w := fun n w hw => markovPow_nonneg_b33 hnn n u0 hu0 w hw
    have hμ_sum : ∀ n : ℕ, ∑ w ∈ S, μ n w = 1 := fun n => markovPow_row_sum_b33 hrow n u0 hu0
    have hμ_step : ∀ n : ℕ, ∀ w ∈ S, μ (n + 1) w = markovPush S K (μ n) w := fun n w _ => rfl
    have hμ_diff : ∀ n : ℕ, ∀ w ∈ S, |μ (n + 1) w - μ n w| ≤ 2 * θ ^ (n / m) := by
      intro n w hw
      let δ0 : ℕ → ℝ := fun x => if x = u0 then 1 else 0
      have hδ0_nn : ∀ x ∈ S, 0 ≤ δ0 x := fun x _ => by dsimp only [δ0]; split_ifs <;> norm_num
      have hδ0_sum : ∑ x ∈ S, δ0 x = 1 := by
        dsimp only [δ0]; rw [Finset.sum_eq_single u0]; · simp
        · intro x _ hxu; simp [hxu]
        · intro hnu; exact absurd hu0 hnu
      have hμn_eq : ∀ y ∈ S, μ n y = markovPush S (markovPow S K n) δ0 y := by
        intro y _
        unfold markovPush; dsimp only [μ, δ0]
        rw [Finset.sum_eq_single u0]
        · simp
        · intro x _ hxu; simp [hxu]
        · intro hnu; exact absurd hu0 hnu
      have hμn1_eq : ∀ y ∈ S, μ (n + 1) y = markovPush S (markovPow S K n) (K u0) y := by
        intro y hy
        dsimp only [μ]
        rw [show n + 1 = 1 + n by omega, markovPow_add_b33 K 1 n u0 hu0 y hy]
        unfold markovPush
        refine Finset.sum_congr rfl fun x hx => ?_
        have h1 : markovPow S K 1 u0 x = K u0 x := by
          simp only [markovPow]
          rw [Finset.sum_eq_single u0]
          · simp
          · intro z _ hzu; simp [Ne.symm hzu]
          · intro hnu; exact absurd hu0 hnu
        rw [h1]
      have htv_eq : finTV S (μ (n + 1)) (μ n) =
          finTV S (markovPush S (markovPow S K n) (K u0)) (markovPush S (markovPow S K n) δ0) := by
        unfold finTV; congr 1
        exact Finset.sum_congr rfl fun y hy => by rw [hμn1_eq y hy, hμn_eq y hy]
      have htv_le : finTV S (μ (n + 1)) (μ n) ≤ θ ^ (n / m) := by
        rw [htv_eq]
        have h1 := finTV_markovPush_pow_geom_b33 hSne hnn hrow hm (K u0) δ0
          (by rw [hrow u0 hu0, hδ0_sum]) n
        have h2 : finTV S (K u0) δ0 ≤ 1 := finTV_le_one_b33 (hnn u0 hu0) (hrow u0 hu0) hδ0_nn hδ0_sum
        exact le_trans h1 (by nlinarith [pow_nonneg hθ0 (n / m)])
      exact le_trans (abs_sub_le_two_finTV_b33 (μ (n + 1)) (μ n) hw) (by linarith)
    have hsum_geom : Summable (fun n : ℕ => 2 * θ ^ (n / m)) :=
      (summable_geom_div_b33 hθ0 hθ1 hm).mul_left 2
    have hsumm : ∀ w ∈ S, Summable (fun n : ℕ => μ (n + 1) w - μ n w) := fun w hw =>
      Summable.of_norm_bounded hsum_geom fun n => by
        rw [Real.norm_eq_abs]; exact hμ_diff n w hw
    let π : ℕ → ℝ := fun w => μ 0 w + ∑' n : ℕ, (μ (n + 1) w - μ n w)
    have htend : ∀ w ∈ S, Filter.Tendsto (fun N : ℕ => μ N w) Filter.atTop (nhds (π w)) := by
      intro w hw
      have hpart : ∀ N : ℕ, μ 0 w + ∑ n ∈ Finset.range N, (μ (n + 1) w - μ n w) = μ N w := by
        intro N; induction N with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ]; linarith
      have h1 := (hsumm w hw).hasSum.tendsto_sum_nat.const_add (μ 0 w)
      exact h1.congr hpart
    have hπ_nn : ∀ w ∈ S, 0 ≤ π w := fun w hw =>
      ge_of_tendsto (htend w hw) (Filter.Eventually.of_forall fun N => hμ_nn N w hw)
    have hπ_sum : ∑ w ∈ S, π w = 1 := by
      have h1 : Filter.Tendsto (fun N : ℕ => ∑ w ∈ S, μ N w) Filter.atTop (nhds (∑ w ∈ S, π w)) :=
        tendsto_finset_sum_b33 S fun w hw => htend w hw
      have h2 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
      have h1' : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds (∑ w ∈ S, π w)) :=
        h1.congr fun N => hμ_sum N
      exact tendsto_nhds_unique h1' h2
    have hπ_stat : ∀ w ∈ S, markovPush S K π w = π w := by
      intro w hw
      have hlhs : Filter.Tendsto (fun N : ℕ => μ (N + 1) w) Filter.atTop (nhds (π w)) :=
        (Filter.tendsto_add_atTop_iff_nat 1).2 (htend w hw)
      have hrhs : Filter.Tendsto (fun N : ℕ => ∑ u ∈ S, μ N u * K u w) Filter.atTop
          (nhds (markovPush S K π w)) := by
        unfold markovPush
        exact tendsto_finset_sum_b33 S fun u hu => (htend u hu).mul_const (K u w)
      have hrhs' : Filter.Tendsto (fun N : ℕ => μ (N + 1) w) Filter.atTop (nhds (markovPush S K π w)) :=
        hrhs.congr fun N => (hμ_step N w hw).symm
      exact tendsto_nhds_unique hrhs' hlhs
    have hgeom_erg : ∀ ν : ℕ → ℝ, ∑ u ∈ S, ν u = 1 → ∀ n : ℕ,
        finTV S (markovPush S (markovPow S K n) ν) π ≤ θ ^ (n / m) * finTV S ν π := by
      intro ν hν_sum n
      have hcongr : finTV S (markovPush S (markovPow S K n) ν) π =
          finTV S (markovPush S (markovPow S K n) ν) (markovPush S (markovPow S K n) π) := by
        unfold finTV; congr 1
        exact Finset.sum_congr rfl fun w hw => by rw [markovPush_stat_pow_b33 hπ_stat n w hw]
      rw [hcongr]
      exact finTV_markovPush_pow_geom_b33 hSne hnn hrow hm ν π (by rw [hν_sum, hπ_sum]) n
    have huniq : ∀ π' : ℕ → ℝ, (∀ w ∈ S, 0 ≤ π' w) → ∑ w ∈ S, π' w = 1 →
        (∀ w ∈ S, markovPush S K π' w = π' w) → ∀ w ∈ S, π' w = π w := by
      intro π' _ hπ'_sum hπ'_stat
      have hle_pow : ∀ q : ℕ, finTV S π' π ≤ θ ^ q * finTV S π' π := by
        intro q
        have h1 := hgeom_erg π' hπ'_sum (q * m)
        have hcongr : finTV S (markovPush S (markovPow S K (q * m)) π') π = finTV S π' π := by
          unfold finTV; congr 1
          exact Finset.sum_congr rfl fun w hw => by rw [markovPush_stat_pow_b33 hπ'_stat (q * m) w hw]
        rw [hcongr, Nat.mul_div_cancel q (by omega)] at h1
        exact h1
      have hlim : Filter.Tendsto (fun q : ℕ => θ ^ q * finTV S π' π) Filter.atTop (nhds (0 * finTV S π' π)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const _
      rw [zero_mul] at hlim
      have htv0 : finTV S π' π ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hle_pow)
      have htv_eq0 : finTV S π' π = 0 := le_antisymm htv0 (finTV_nonneg_b33 S π' π)
      intro w hw
      have h1 := abs_sub_le_two_finTV_b33 π' π hw
      rw [htv_eq0, mul_zero] at h1
      exact sub_eq_zero.1 (abs_le.1 h1 |> fun ⟨ha, hb⟩ => by linarith)
    have hstrict_pos : (∀ u ∈ S, ∀ w ∈ S, 0 < markovPow S K m u w) → ∀ w ∈ S, 0 < π w := by
      intro hpos w hw
      have hstat_m := markovPush_stat_pow_b33 hπ_stat m w hw
      rw [← hstat_m]
      unfold markovPush
      set c := S.inf' hSne fun u => markovPow S K m u w
      have hc_pos : 0 < c := (Finset.lt_inf'_iff hSne).2 fun u hu => hpos u hu w hw
      have hge : c ≤ ∑ u ∈ S, π u * markovPow S K m u w := by
        have h1 : ∑ u ∈ S, π u * c ≤ ∑ u ∈ S, π u * markovPow S K m u w :=
          Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left (Finset.inf'_le _ hu) (hπ_nn u hu)
        rw [← Finset.sum_mul, hπ_sum, one_mul] at h1
        exact h1
      exact lt_of_lt_of_le hc_pos hge
    have hpoisson : ∀ h : ℕ → ℝ, ∑ u ∈ S, π u * h u = 0 →
        ∃ ψ : ℕ → ℝ,
          (∀ u ∈ S, ψ u - ∑ w ∈ S, K u w * ψ w = h u) ∧
          (∀ ψ' : ℕ → ℝ, (∀ u ∈ S, ψ' u - ∑ w ∈ S, K u w * ψ' w = h u) →
            ∃ c : ℝ, ∀ u ∈ S, ψ' u - ψ u = c) := by
      intro h hmean
      set M := S.sup' hSne fun w => |h w|
      have hM_ge : ∀ w ∈ S, |h w| ≤ M := fun w hw => Finset.le_sup' (fun w => |h w|) hw
      have hM_nn : 0 ≤ M := le_trans (abs_nonneg (h u0)) (hM_ge u0 hu0)
      have hterm_bd : ∀ u ∈ S, ∀ n : ℕ, |∑ w ∈ S, markovPow S K n u w * h w| ≤ 2 * M * θ ^ (n / m) := by
        intro u hu n
        have hsub : ∑ w ∈ S, markovPow S K n u w * h w = ∑ w ∈ S, (markovPow S K n u w - π w) * h w := by
          simp only [sub_mul, Finset.sum_sub_distrib, hmean, sub_zero]
        rw [hsub]
        have h1 := abs_sum_mul_le_two_finTV_b33 (markovPow S K n u) π h hM_ge
        let δu : ℕ → ℝ := fun x => if x = u then 1 else 0
        have hδu_nn : ∀ x ∈ S, 0 ≤ δu x := fun x _ => by dsimp only [δu]; split_ifs <;> norm_num
        have hδu_sum : ∑ x ∈ S, δu x = 1 := by
          dsimp only [δu]; rw [Finset.sum_eq_single u]; · simp
          · intro x _ hxu; simp [hxu]
          · intro hnu; exact absurd hu hnu
        have hrow_eq : ∀ y ∈ S, markovPow S K n u y = markovPush S (markovPow S K n) δu y := by
          intro y _
          unfold markovPush; dsimp only [δu]
          rw [Finset.sum_eq_single u]; · simp
          · intro x _ hxu; simp [hxu]
          · intro hnu; exact absurd hu hnu
        have htv_eq : finTV S (markovPow S K n u) π = finTV S (markovPush S (markovPow S K n) δu) π := by
          unfold finTV; congr 1
          exact Finset.sum_congr rfl fun y hy => by rw [hrow_eq y hy]
        have h2 := hgeom_erg δu hδu_sum n
        have h3 : finTV S δu π ≤ 1 := finTV_le_one_b33 hδu_nn hδu_sum hπ_nn hπ_sum
        rw [← htv_eq] at h2
        have htv_le : finTV S (markovPow S K n u) π ≤ θ ^ (n / m) :=
          le_trans h2 (by nlinarith [pow_nonneg hθ0 (n / m)])
        exact le_trans h1 (by nlinarith)
      have hsumm_u : ∀ u ∈ S, Summable (fun n : ℕ => ∑ w ∈ S, markovPow S K n u w * h w) := fun u hu =>
        Summable.of_norm_bounded ((summable_geom_div_b33 hθ0 hθ1 hm).mul_left (2 * M)) fun n => by
          rw [Real.norm_eq_abs]; exact hterm_bd u hu n
      let ψ : ℕ → ℝ := fun u => ∑' n : ℕ, ∑ w ∈ S, markovPow S K n u w * h w
      have hsol : ∀ u ∈ S, ψ u - ∑ w ∈ S, K u w * ψ w = h u := by
        intro u hu
        dsimp only [ψ]
        rw [(hsumm_u u hu).tsum_eq_zero_add]
        have h0 : ∑ w ∈ S, markovPow S K 0 u w * h w = h u := by
          simp only [markovPow]
          rw [Finset.sum_eq_single u]; · simp
          · intro w _ hwu; simp [Ne.symm hwu]
          · intro hnu; exact absurd hu hnu
        have htail : ∑' n : ℕ, ∑ w ∈ S, markovPow S K (n + 1) u w * h w =
            ∑ x ∈ S, K u x * ∑' n : ℕ, ∑ w ∈ S, markovPow S K n x w * h w := by
          have hrew : ∀ n : ℕ, ∑ w ∈ S, markovPow S K (n + 1) u w * h w =
              ∑ x ∈ S, K u x * (∑ w ∈ S, markovPow S K n x w * h w) := by
            intro n
            have hstep : ∀ w ∈ S, markovPow S K (n + 1) u w * h w =
                ∑ x ∈ S, K u x * (markovPow S K n x w * h w) := fun w hw => by
              rw [show n + 1 = 1 + n by omega, markovPow_add_b33 K 1 n u hu w hw, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x hx => ?_
              have h1 : markovPow S K 1 u x = K u x := by
                simp only [markovPow]
                rw [Finset.sum_eq_single u]; · simp
                · intro z _ hzu; simp [Ne.symm hzu]
                · intro hnu; exact absurd hu hnu
              rw [h1]; ring
            rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]
          simp_rw [hrew]
          rw [Summable.tsum_finsetSum fun x hx => (hsumm_u x hx).mul_left (K u x)]
          exact Finset.sum_congr rfl fun x _ => tsum_mul_left
        rw [h0, htail]; ring
      have huniq_ψ : ∀ ψ' : ℕ → ℝ, (∀ u ∈ S, ψ' u - ∑ w ∈ S, K u w * ψ' w = h u) →
          ∃ c : ℝ, ∀ u ∈ S, ψ' u - ψ u = c := by
        intro ψ' hsol'
        let δ : ℕ → ℝ := fun u => ψ' u - ψ u
        have hharm : ∀ u ∈ S, δ u = ∑ w ∈ S, K u w * δ w := fun u hu => by
          have h1 := hsol u hu
          have h2 := hsol' u hu
          dsimp only [δ]
          have h3 : ∑ w ∈ S, K u w * (ψ' w - ψ w) = (∑ w ∈ S, K u w * ψ' w) - ∑ w ∈ S, K u w * ψ w := by
            simp only [mul_sub, Finset.sum_sub_distrib]
          rw [h3]; linarith
        have hharm_pow : ∀ n : ℕ, ∀ u ∈ S, δ u = ∑ w ∈ S, markovPow S K n u w * δ w := by
          intro n
          induction n with
          | zero =>
            intro u hu
            simp only [markovPow]
            rw [Finset.sum_eq_single u]; · simp
            · intro w _ hwu; simp [Ne.symm hwu]
            · intro hnu; exact absurd hu hnu
          | succ k ih =>
            intro u hu
            rw [ih u hu]
            have h1 : ∑ x ∈ S, markovPow S K k u x * δ x =
                ∑ x ∈ S, markovPow S K k u x * ∑ w ∈ S, K x w * δ w :=
              Finset.sum_congr rfl fun x hx => by rw [hharm x hx]
            rw [h1]
            have h2 : ∑ x ∈ S, markovPow S K k u x * ∑ w ∈ S, K x w * δ w =
                ∑ x ∈ S, ∑ w ∈ S, (markovPow S K k u x * K x w) * δ w :=
              Finset.sum_congr rfl fun x _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
            rw [h2, Finset.sum_comm]
            simp only [markovPow]
            exact Finset.sum_congr rfl fun w _ => by rw [← Finset.sum_mul]
        refine ⟨∑ w ∈ S, π w * δ w, fun u hu => ?_⟩
        set Mδ := S.sup' hSne fun w => |δ w|
        have hMδ_ge : ∀ w ∈ S, |δ w| ≤ Mδ := fun w hw => Finset.le_sup' (fun w => |δ w|) hw
        have hMδ_nn : 0 ≤ Mδ := le_trans (abs_nonneg (δ u0)) (hMδ_ge u0 hu0)
        have hbd : ∀ q : ℕ, |δ u - ∑ w ∈ S, π w * δ w| ≤ 2 * Mδ * θ ^ q := by
          intro q
          rw [hharm_pow (q * m) u hu]
          have hsub : (∑ w ∈ S, markovPow S K (q * m) u w * δ w) - ∑ w ∈ S, π w * δ w =
              ∑ w ∈ S, (markovPow S K (q * m) u w - π w) * δ w := by
            simp only [sub_mul, Finset.sum_sub_distrib]
          rw [hsub]
          have h1 := abs_sum_mul_le_two_finTV_b33 (markovPow S K (q * m) u) π δ hMδ_ge
          let δu : ℕ → ℝ := fun x => if x = u then 1 else 0
          have hδu_nn : ∀ x ∈ S, 0 ≤ δu x := fun x _ => by dsimp only [δu]; split_ifs <;> norm_num
          have hδu_sum : ∑ x ∈ S, δu x = 1 := by
            dsimp only [δu]; rw [Finset.sum_eq_single u]; · simp
            · intro x _ hxu; simp [hxu]
            · intro hnu; exact absurd hu hnu
          have hrow_eq : ∀ y ∈ S, markovPow S K (q * m) u y = markovPush S (markovPow S K (q * m)) δu y := by
            intro y _; unfold markovPush; dsimp only [δu]
            rw [Finset.sum_eq_single u]; · simp
            · intro x _ hxu; simp [hxu]
            · intro hnu; exact absurd hu hnu
          have htv_eq : finTV S (markovPow S K (q * m) u) π =
              finTV S (markovPush S (markovPow S K (q * m)) δu) π := by
            unfold finTV; congr 1
            exact Finset.sum_congr rfl fun y hy => by rw [hrow_eq y hy]
          have h2 := hgeom_erg δu hδu_sum (q * m)
          rw [← htv_eq, Nat.mul_div_cancel q (by omega)] at h2
          have h3 : finTV S δu π ≤ 1 := finTV_le_one_b33 hδu_nn hδu_sum hπ_nn hπ_sum
          have htv_le : finTV S (markovPow S K (q * m) u) π ≤ θ ^ q :=
            le_trans h2 (by nlinarith [pow_nonneg hθ0 q])
          exact le_trans h1 (by nlinarith)
        have hlim : Filter.Tendsto (fun q : ℕ => 2 * Mδ * θ ^ q) Filter.atTop (nhds (2 * Mδ * 0)) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).const_mul (2 * Mδ)
        rw [mul_zero] at hlim
        have hle0 : |δ u - ∑ w ∈ S, π w * δ w| ≤ 0 :=
          ge_of_tendsto hlim (Filter.Eventually.of_forall hbd)
        exact sub_eq_zero.1 (abs_le.1 hle0 |> fun ⟨ha, hb⟩ => by linarith)
      exact ⟨ψ, hsol, huniq_ψ⟩
    exact ⟨π, hπ_nn, hπ_sum, hπ_stat, huniq, hgeom_erg, hstrict_pos, hpoisson⟩

/-! ============================================================================================
    §2. Exact Excursion Renewal Factorization `I - P_B = (I - D_B)(I - M_B)` & Unconditional
        Strictly Positive Unique `π_B` + Exact Poisson Potential `φ` for `P_B` (`∀ L ≥ 2, ∀ γ`)
    ============================================================================================ -/

private lemma pow_three_pos_b33 (n : ℕ) : 0 < 3 ^ n := Nat.pow_pos (by norm_num)

private lemma pow_three_succ_pred_b33 {L : ℕ} (hL : 1 ≤ L) : 3 ^ L = 3 * 3 ^ (L - 1) := by
  have h1 : L = (L - 1) + 1 := by omega
  conv_lhs => rw [h1, pow_succ]
  ring

private lemma pow_three_odd_b33 (n : ℕ) : 3 ^ n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma mem_U3_iff_b33 {L u : ℕ} : u ∈ U3 L ↔ u < 3 ^ L ∧ u % 3 ≠ 0 := by
  unfold U3 Um; simp

private lemma mem_Act3_iff_b33 {L u : ℕ} : u ∈ Act3 L ↔ u < 3 ^ L ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  unfold Act3
  simp only [Finset.mem_filter, mem_U3_iff_b33]
  constructor
  · rintro ⟨⟨hlt, _⟩, h9⟩; exact ⟨hlt, h9⟩
  · rintro ⟨hlt, h9⟩; exact ⟨⟨hlt, by omega⟩, h9⟩

private lemma U3_nonempty_b33 {L : ℕ} (hL : 1 ≤ L) : (U3 L).Nonempty :=
  ⟨1, mem_U3_iff_b33.2 ⟨by
    calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ L := Nat.pow_le_pow_right (by norm_num) hL, by decide⟩⟩

private lemma mem_U3_dbl3_b33 {L u : ℕ} (hL : 1 ≤ L) (hu : u ∈ U3 L) : dbl3 L u ∈ U3 L := by
  rw [mem_U3_iff_b33] at hu ⊢
  unfold dbl3
  refine ⟨Nat.mod_lt _ (pow_three_pos_b33 L), ?_⟩
  have h3d : 3 ∣ 3 ^ L := ⟨3 ^ (L - 1), pow_three_succ_pred_b33 hL⟩
  rw [Nat.mod_mod_of_dvd _ h3d]; omega

private lemma mem_U3_half3_b33 {L u : ℕ} (hL : 1 ≤ L) (hu : u ∈ U3 L) : half3 L u ∈ U3 L := by
  rw [mem_U3_iff_b33] at hu ⊢
  unfold half3 halfModOdd
  have h3d : 3 ∣ 3 ^ L := ⟨3 ^ (L - 1), pow_three_succ_pred_b33 hL⟩
  have hodd := pow_three_odd_b33 L
  split_ifs with h
  · exact ⟨by omega, by omega⟩
  · obtain ⟨c, hc⟩ := h3d
    refine ⟨by omega, ?_⟩
    have : 2 * ((u + 3 ^ L) / 2) = u + 3 ^ L := by omega
    omega

private lemma dbl3_half3_b33 {L u : ℕ} (hu : u < 3 ^ L) : dbl3 L (half3 L u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b33 L
  split_ifs with h
  · have : 2 * (u / 2) = u := by omega
    rw [this, Nat.mod_eq_of_lt hu]
  · have : 2 * ((u + 3 ^ L) / 2) = u + 3 ^ L := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma half3_dbl3_b33 {L u : ℕ} (hu : u < 3 ^ L) : half3 L (dbl3 L u) = u := by
  unfold half3 halfModOdd dbl3
  have hodd := pow_three_odd_b33 L
  by_cases hlt : 2 * u < 3 ^ L
  · rw [Nat.mod_eq_of_lt hlt]
    have hev : (2 * u) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte]; omega
  · have hmod : (2 * u) % 3 ^ L = 2 * u - 3 ^ L := by
      have h1 : 2 * u = (2 * u - 3 ^ L) + 3 ^ L := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hno : ¬ ((2 * u - 3 ^ L) % 2 = 0) := by omega
    simp only [hno, ↓reduceIte]; omega

private lemma dbl3_iterate_mem_U3_b33 {L : ℕ} (hL : 1 ≤ L) {u : ℕ} (hu : u ∈ U3 L) (t : ℕ) :
    (dbl3 L)^[t] u ∈ U3 L := by
  induction t with
  | zero => exact hu
  | succ k ih => rw [Function.iterate_succ_apply']; exact mem_U3_dbl3_b33 hL ih

private lemma dbl3_iterate_eq_b33 {L u : ℕ} (hu : u < 3 ^ L) (t : ℕ) :
    (dbl3 L)^[t] u = (2 ^ t * u) % 3 ^ L := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt hu]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold dbl3
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ']
    congr 1; ring

private lemma two_pow_totient_mod_three_pow_b33 : ∀ L : ℕ, 1 ≤ L → 2 ^ (2 * 3 ^ (L - 1)) % 3 ^ L = 1 := by
  intro L hL
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ r =>
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      set M := 3 ^ (r + 1)
      set P := 2 * 3 ^ r
      have hM_pos : 0 < M := pow_three_pos_b33 (r + 1)
      have hq : 2 ^ P = M * (2 ^ P / M) + 1 := by
        have := Nat.div_add_mod (2 ^ P) M; rw [hih] at this; exact this.symm
      have hexp : 2 * 3 ^ (r + 1) = P * 3 := by
        dsimp only [P]; rw [pow_succ]; ring
      rw [hexp, pow_mul, hq]
      have hcube : (M * (2 ^ P / M) + 1) ^ 3 =
          3 * M * ((2 ^ P / M) + M * (2 ^ P / M) ^ 2) + M ^ 3 * (2 ^ P / M) ^ 3 + 1 := by ring
      have h3M : 3 ^ (r + 2) = 3 * M := by dsimp only [M]; rw [pow_succ]; ring
      have hM3 : 3 * M ∣ M ^ 3 := by
        have h3d : 3 ∣ M := ⟨3 ^ r, pow_three_succ_pred_b33 (by omega)⟩
        obtain ⟨c, hc⟩ := h3d
        exact ⟨c * M, by rw [hc]; ring⟩
      obtain ⟨d, hd⟩ := hM3
      rw [hcube, h3M, hd]
      have hfac : 3 * M * (2 ^ P / M + M * (2 ^ P / M) ^ 2) + 3 * M * d * (2 ^ P / M) ^ 3 + 1 =
          1 + (3 * M) * ((2 ^ P / M + M * (2 ^ P / M) ^ 2) + d * (2 ^ P / M) ^ 3) := by ring
      rw [hfac, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma dbl3_iterate_period_b33 {L : ℕ} (hL : 1 ≤ L) {u : ℕ} (hu : u ∈ U3 L) :
    (dbl3 L)^[2 * 3 ^ (L - 1)] u = u := by
  have hlt := (mem_U3_iff_b33.1 hu).1
  rw [dbl3_iterate_eq_b33 hlt, Nat.mul_mod, two_pow_totient_mod_three_pow_b33 L hL, one_mul,
    Nat.mod_mod, Nat.mod_eq_of_lt hlt]

private lemma dbl3_hits_Act3_b33 {L : ℕ} (hL : 2 ≤ L) {w : ℕ} (hw : w ∈ U3 L) :
    ∃ t ≤ 3, (dbl3 L)^[t] w ∈ Act3 L := by
  have hdvd9 : 9 ∣ 3 ^ L := by
    have h1 : L = 2 + (L - 2) := by omega
    rw [h1, pow_add]; norm_num
  have hmod9 : ∀ t : ℕ, ((dbl3 L)^[t] w) % 9 = (2 ^ t * w) % 9 := fun t => by
    rw [dbl3_iterate_eq_b33 (mem_U3_iff_b33.1 hw).1 t, Nat.mod_mod_of_dvd _ hdvd9]
  have hw3 := (mem_U3_iff_b33.1 hw).2
  have hcases : w % 9 = 1 ∨ w % 9 = 2 ∨ w % 9 = 4 ∨ w % 9 = 5 ∨ w % 9 = 7 ∨ w % 9 = 8 := by omega
  rcases hcases with h1 | h2 | h4 | h5 | h7 | h8
  · refine ⟨1, by omega, mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 (dbl3_iterate_mem_U3_b33 (by omega) hw 1)).1, ?_⟩⟩
    left; rw [hmod9 1]; omega
  · refine ⟨0, by omega, mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hw).1, Or.inl h2⟩⟩
  · refine ⟨1, by omega, mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 (dbl3_iterate_mem_U3_b33 (by omega) hw 1)).1, ?_⟩⟩
    right; rw [hmod9 1]; omega
  · refine ⟨2, by omega, mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 (dbl3_iterate_mem_U3_b33 (by omega) hw 2)).1, ?_⟩⟩
    left; rw [hmod9 2]; omega
  · refine ⟨3, by omega, mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 (dbl3_iterate_mem_U3_b33 (by omega) hw 3)).1, ?_⟩⟩
    left; rw [hmod9 3]; omega
  · refine ⟨0, by omega, mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hw).1, Or.inr h8⟩⟩

private lemma h3_pos_b33 (γ : ℝ) : 0 < h3 γ := by
  unfold h3 hGen; positivity

private lemma p0_pos_b33 (γ : ℝ) : 0 < (2 : ℝ) ^ (-γ) / h3 γ :=
  div_pos (by positivity) (h3_pos_b33 γ)

private lemma p0_lt_one_b33 (γ : ℝ) : (2 : ℝ) ^ (-γ) / h3 γ < 1 := by
  rw [div_lt_one (h3_pos_b33 γ)]
  unfold h3 hGen
  have : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ / 3 := by positivity
  norm_num; linarith

private lemma one_sub_p0_eq_b33 (γ : ℝ) :
    1 - (2 : ℝ) ^ (-γ) / h3 γ = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
  have hh : h3 γ ≠ 0 := ne_of_gt (h3_pos_b33 γ)
  have hdef : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
  field_simp [hh]; linarith

private lemma perronZ_pos_b33 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < perronZ γ L u :=
  universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.1
    L γ hL u hu

private lemma oddBase3_mem_U3_b33 {L : ℕ} (hL : 2 ≤ L) {u : ℕ} (hu : u ∈ Act3 L) :
    oddBase3 L u ∈ U3 (L - 1) := by
  have hu' := mem_Act3_iff_b33.1 hu
  unfold oddBase3
  rw [mem_U3_iff_b33]
  refine ⟨Nat.mod_lt _ (pow_three_pos_b33 (L - 1)), ?_⟩
  have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b33 (by omega)⟩
  rw [Nat.mod_mod_of_dvd _ h3d]; omega

private lemma oddLift3_mem_U3_b33 {L : ℕ} (hL : 2 ≤ L) {u : ℕ} (hu : u ∈ Act3 L) {r : ℕ} (hr : r < 3) :
    oddLift3 L u r ∈ U3 L := by
  have hob := mem_U3_iff_b33.1 (oddBase3_mem_U3_b33 hL hu)
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 (by omega)
  have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b33 (by omega)⟩
  unfold oddLift3
  rw [mem_U3_iff_b33]
  refine ⟨by nlinarith, ?_⟩
  obtain ⟨c, hc⟩ := h3d
  rw [hc, show oddBase3 L u + r * (3 * c) = oddBase3 L u + 3 * (r * c) by ring,
    Nat.add_mul_mod_self_left]
  exact hob.2

private lemma three_mul_add_one_mod_b33 {L : ℕ} (hL : 1 ≤ L) (w : ℕ) :
    (3 * w + 1) % 3 ^ L = 3 * (w % 3 ^ (L - 1)) + 1 := by
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 hL
  have hdiv := Nat.div_add_mod w (3 ^ (L - 1))
  have hlt := Nat.mod_lt w (pow_three_pos_b33 (L - 1))
  have h1 : 3 * w + 1 = (3 * (w % 3 ^ (L - 1)) + 1) + 3 ^ L * (w / 3 ^ (L - 1)) := by
    rw [h3L]; nlinarith
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma parentAct3_mem_Act3_b33 {L : ℕ} (hL : 2 ≤ L) {w : ℕ} (hw : w ∈ U3 L) :
    parentAct3 L w ∈ Act3 L := by
  have hw' := mem_U3_iff_b33.1 hw
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 (by omega)
  have hdvd9 : 9 ∣ 3 ^ L := by
    have h1 : L = 2 + (L - 2) := by omega
    rw [h1, pow_add]; norm_num
  have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b33 (by omega)⟩
  have hwm3 : (w % 3 ^ (L - 1)) % 3 = w % 3 := Nat.mod_mod_of_dvd w h3d
  have hwm_lt : w % 3 ^ (L - 1) < 3 ^ (L - 1) := Nat.mod_lt w (pow_three_pos_b33 _)
  unfold parentAct3
  rw [three_mul_add_one_mod_b33 (by omega) w]
  unfold half3 halfModOdd
  have h1lt : 3 * (w % 3 ^ (L - 1)) + 1 < 3 ^ L := by omega
  have hodd := pow_three_odd_b33 L
  rw [mem_Act3_iff_b33]
  split_ifs with hev
  · refine ⟨by omega, ?_⟩
    have h2 : 2 * ((3 * (w % 3 ^ (L - 1)) + 1) / 2) = 3 * (w % 3 ^ (L - 1)) + 1 := by omega
    omega
  · refine ⟨by omega, ?_⟩
    have h2 : 2 * ((3 * (w % 3 ^ (L - 1)) + 1 + 3 ^ L) / 2) = 3 * (w % 3 ^ (L - 1)) + 1 + 3 ^ L := by omega
    obtain ⟨c, hc⟩ := hdvd9
    omega

private lemma parentAct3_oddLift3_b33 {L : ℕ} (hL : 2 ≤ L) {u : ℕ} (hu : u ∈ Act3 L)
    {r : ℕ} (_hr : r < 3) : parentAct3 L (oddLift3 L u r) = u := by
  have hu' := mem_Act3_iff_b33.1 hu
  have hob_lt : oddBase3 L u < 3 ^ (L - 1) := (mem_U3_iff_b33.1 (oddBase3_mem_U3_b33 hL hu)).1
  have hmod : oddLift3 L u r % 3 ^ (L - 1) = oddBase3 L u := by
    unfold oddLift3; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hob_lt]
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 (by omega)
  have h3ob : 3 * oddBase3 L u + 1 = dbl3 L u := by
    unfold oddBase3 dbl3
    have h2u_mod : (2 * u - 1) % 3 = 0 := by omega
    have hdiv3 : 3 * ((2 * u - 1) / 3) = 2 * u - 1 := by omega
    by_cases hlt : 2 * u < 3 ^ L
    · have hlt1 : (2 * u - 1) / 3 < 3 ^ (L - 1) := by omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt]; omega
    · have hsub : (2 * u - 1) / 3 = (2 * u - 3 ^ L - 1) / 3 + 3 ^ (L - 1) := by omega
      have hlt2 : (2 * u - 3 ^ L - 1) / 3 < 3 ^ (L - 1) := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have hmod2u : (2 * u) % 3 ^ L = 2 * u - 3 ^ L := by
        have h1 : 2 * u = (2 * u - 3 ^ L) + 3 ^ L := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod2u]; omega
  unfold parentAct3
  rw [three_mul_add_one_mod_b33 (by omega), hmod, h3ob, half3_dbl3_b33 hu'.1]

private lemma oddBase3_parentAct3_b33 {L : ℕ} (hL : 2 ≤ L) {v : ℕ} (hv : v ∈ U3 (L - 1)) :
    oddBase3 L (parentAct3 L v) = v := by
  have hv' := mem_U3_iff_b33.1 hv
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 (by omega)
  have hv_ltL : v < 3 ^ L := by omega
  have hv_L : v ∈ U3 L := mem_U3_iff_b33.2 ⟨hv_ltL, hv'.2⟩
  have hpa := parentAct3_mem_Act3_b33 hL hv_L
  have hpa' := mem_Act3_iff_b33.1 hpa
  have h1lt : 3 * v + 1 < 3 ^ L := by omega
  have hdbl_pa : dbl3 L (parentAct3 L v) = 3 * v + 1 := by
    unfold parentAct3
    rw [Nat.mod_eq_of_lt h1lt, dbl3_half3_b33 h1lt]
  have h2u : 2 * parentAct3 L v = 3 * v + 1 ∨ 2 * parentAct3 L v = 3 * v + 1 + 3 ^ L := by
    unfold dbl3 at hdbl_pa
    by_cases hlt : 2 * parentAct3 L v < 3 ^ L
    · left; rw [Nat.mod_eq_of_lt hlt] at hdbl_pa; exact hdbl_pa
    · right
      have hmod : (2 * parentAct3 L v) % 3 ^ L = 2 * parentAct3 L v - 3 ^ L := by
        have h1 : 2 * parentAct3 L v = (2 * parentAct3 L v - 3 ^ L) + 3 ^ L := by omega
        conv_lhs => rw [h1]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hdbl_pa; omega
  unfold oddBase3
  rcases h2u with h | h
  · rw [h, show 3 * v + 1 - 1 = 3 * v by omega, Nat.mul_div_right v (by norm_num), Nat.mod_eq_of_lt hv'.1]
  · rw [h, show 3 * v + 1 + 3 ^ L - 1 = 3 * (v + 3 ^ (L - 1)) by omega,
      Nat.mul_div_right _ (by norm_num), Nat.add_mod_right, Nat.mod_eq_of_lt hv'.1]

private lemma sum_U3_by_parentAct3_b33 {L : ℕ} (hL : 2 ≤ L) (g : ℕ → ℝ) :
    ∑ w ∈ U3 L, g w =
      ∑ u ∈ Act3 L, (g (oddLift3 L u 0) + g (oddLift3 L u 1) + g (oddLift3 L u 2)) := by
  have hmaps : ∀ w ∈ U3 L, parentAct3 L w ∈ Act3 L := fun w hw => parentAct3_mem_Act3_b33 hL hw
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hfib : (U3 L).filter (fun w => parentAct3 L w = u) =
      ({oddLift3 L u 0, oddLift3 L u 1, oddLift3 L u 2} : Finset ℕ) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hpa⟩
      have hw' := mem_U3_iff_b33.1 hw
      have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 (by omega)
      have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b33 (by omega)⟩
      have hwm_U : w % 3 ^ (L - 1) ∈ U3 (L - 1) :=
        mem_U3_iff_b33.2 ⟨Nat.mod_lt _ (pow_three_pos_b33 _), by rw [Nat.mod_mod_of_dvd w h3d]; exact hw'.2⟩
      have hob_eq : oddBase3 L u = w % 3 ^ (L - 1) := by
        have hpa_mod : parentAct3 L (w % 3 ^ (L - 1)) = parentAct3 L w := by
          unfold parentAct3
          rw [three_mul_add_one_mod_b33 (by omega), three_mul_add_one_mod_b33 (by omega), Nat.mod_mod]
        rw [← hpa, ← hpa_mod, oddBase3_parentAct3_b33 hL hwm_U]
      have hq : w / 3 ^ (L - 1) < 3 := by
        have h1 : 3 ^ (L - 1) * (w / 3 ^ (L - 1)) ≤ w := Nat.mul_div_le w _
        nlinarith
      have hdecomp : w = oddLift3 L u (w / 3 ^ (L - 1)) := by
        unfold oddLift3; rw [hob_eq]; have := Nat.div_add_mod w (3 ^ (L - 1)); linarith
      generalize w / 3 ^ (L - 1) = q at hq hdecomp
      have hc : q = 0 ∨ q = 1 ∨ q = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · left; exact hdecomp
      · right; left; exact hdecomp
      · right; right; exact hdecomp
    · rintro (rfl | rfl | rfl)
      · exact ⟨oddLift3_mem_U3_b33 hL hu (r := 0) (by norm_num), parentAct3_oddLift3_b33 hL hu (by norm_num)⟩
      · exact ⟨oddLift3_mem_U3_b33 hL hu (r := 1) (by norm_num), parentAct3_oddLift3_b33 hL hu (by norm_num)⟩
      · exact ⟨oddLift3_mem_U3_b33 hL hu (r := 2) (by norm_num), parentAct3_oddLift3_b33 hL hu (by norm_num)⟩
  rw [hfib]
  have hpos := pow_three_pos_b33 (L - 1)
  have h01 : oddLift3 L u 0 ∉ ({oddLift3 L u 1, oddLift3 L u 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, oddLift3]; omega
  have h12 : oddLift3 L u 1 ∉ ({oddLift3 L u 2} : Finset ℕ) := by
    simp only [Finset.mem_singleton, oddLift3]; omega
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]; ring

private lemma pDblB_bounds_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < pDblB γ L u ∧ pDblB γ L u ≤ 1 ∧ pDblB γ L u + pActB γ L u = 1 ∧
    (u ∈ Act3 L → 0 < pActB γ L u ∧ pDblB γ L u < 1) ∧
    (¬ (u % 9 = 2 ∨ u % 9 = 8) → pActB γ L u = 0 ∧ pDblB γ L u = 1) := by
  have ha_pos : 0 < pbDoubleWeight L γ (perronZ γ L) u :=
    mul_pos (by positivity) (perronZ_pos_b33 (by omega) γ (mem_U3_dbl3_b33 (by omega) hu))
  have hb_nn : 0 ≤ pbActWeight L γ (perronZ γ L) u := by
    unfold pbActWeight
    split_ifs with hact
    · have huA : u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hu).1, hact⟩
      have hz0 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL huA (r := 0) (by norm_num))
      have hz1 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL huA (r := 1) (by norm_num))
      have hz2 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL huA (r := 2) (by norm_num))
      have hgm : 0 < geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
          (perronZ γ L (oddLift3 L u 2)) := by unfold geomMean3; positivity
      exact le_of_lt (mul_pos (by positivity) hgm)
    · exact le_rfl
  have hbel_eq : bellmanOp L γ geomMean3 (perronZ γ L) u =
      pbDoubleWeight L γ (perronZ γ L) u + pbActWeight L γ (perronZ γ L) u := by
    unfold bellmanOp pbDoubleWeight pbActWeight; split_ifs <;> ring
  have hbel_pos : 0 < bellmanOp L γ geomMean3 (perronZ γ L) u := by linarith
  have hpD_pos : 0 < pDblB γ L u := div_pos ha_pos hbel_pos
  have hpD_le1 : pDblB γ L u ≤ 1 := (div_le_one hbel_pos).2 (by linarith)
  have hsum1 : pDblB γ L u + pActB γ L u = 1 := by
    unfold pDblB pActB
    rw [← add_div, ← hbel_eq, div_self (ne_of_gt hbel_pos)]
  refine ⟨hpD_pos, hpD_le1, hsum1, ?_, ?_⟩
  · intro huA
    have hact := (mem_Act3_iff_b33.1 huA).2
    have hb_pos : 0 < pbActWeight L γ (perronZ γ L) u := by
      unfold pbActWeight; simp only [hact, ↓reduceIte]
      have hz0 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL huA (r := 0) (by norm_num))
      have hz1 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL huA (r := 1) (by norm_num))
      have hz2 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL huA (r := 2) (by norm_num))
      have hgm : 0 < geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
          (perronZ γ L (oddLift3 L u 2)) := by unfold geomMean3; positivity
      exact mul_pos (by positivity) hgm
    have hpA : 0 < pActB γ L u := div_pos hb_pos hbel_pos
    exact ⟨hpA, by linarith⟩
  · intro hinact
    have hb0 : pbActWeight L γ (perronZ γ L) u = 0 := by unfold pbActWeight; simp only [hinact, ↓reduceIte]
    have hpA0 : pActB γ L u = 0 := by unfold pActB; rw [hb0, zero_div]
    exact ⟨hpA0, by linarith⟩

private lemma orbProdB_lt_one_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < (∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] u)) ∧
    (∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] u)) < 1 := by
  set P := 2 * 3 ^ (L - 1)
  have hpos : 0 < ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] u) :=
    Finset.prod_pos fun r _ => (pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu r)).1
  obtain ⟨t, ht3, htA⟩ := dbl3_hits_Act3_b33 hL hu
  have htP : t < P := by
    have : 3 ≤ 3 ^ (L - 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have ht_lt1 : pDblB γ L ((dbl3 L)^[t] u) < 1 :=
    ((pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu t)).2.2.2.1 htA).2
  have hsplit := Finset.mul_prod_erase (Finset.range P) (fun r => pDblB γ L ((dbl3 L)^[r] u))
    (Finset.mem_range.2 htP)
  have hrest_le : ∏ r ∈ (Finset.range P).erase t, pDblB γ L ((dbl3 L)^[r] u) ≤ 1 := by
    have hgen : ∀ s : Finset ℕ,
        (∀ r ∈ s, 0 ≤ pDblB γ L ((dbl3 L)^[r] u) ∧ pDblB γ L ((dbl3 L)^[r] u) ≤ 1) →
        ∏ r ∈ s, pDblB γ L ((dbl3 L)^[r] u) ≤ 1 := by
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s' ha ih =>
        intro h; rw [Finset.prod_insert ha]
        have h1 := h a (Finset.mem_insert_self a s')
        have h2 := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
        have h3 : 0 ≤ ∏ r ∈ s', pDblB γ L ((dbl3 L)^[r] u) :=
          Finset.prod_nonneg fun r hr => (h r (Finset.mem_insert_of_mem hr)).1
        nlinarith
    exact hgen _ fun r _ =>
      ⟨le_of_lt (pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu r)).1,
       (pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu r)).2.1⟩
  have hrest_pos : 0 < ∏ r ∈ (Finset.range P).erase t, pDblB γ L ((dbl3 L)^[r] u) :=
    Finset.prod_pos fun r _ => (pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu r)).1
  refine ⟨hpos, ?_⟩
  rw [← hsplit]
  nlinarith

private lemma orbProdB_dbl3_inv_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {v : ℕ} (hv : v ∈ U3 L) :
    (∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] (dbl3 L v))) =
    (∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] v)) := by
  set P := 2 * 3 ^ (L - 1)
  have h1 : ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] (dbl3 L v)) =
      ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r + 1] v) :=
    Finset.prod_congr rfl fun r _ => by rw [Function.iterate_succ_apply]
  rw [h1]
  have hmul1 : pDblB γ L v * ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r + 1] v) =
      ∏ r ∈ Finset.range (P + 1), pDblB γ L ((dbl3 L)^[r] v) := by
    rw [Finset.prod_range_succ', Function.iterate_zero_apply, mul_comm]
  have hmul2 : (∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] v)) * pDblB γ L v =
      ∏ r ∈ Finset.range (P + 1), pDblB γ L ((dbl3 L)^[r] v) := by
    rw [Finset.prod_range_succ, dbl3_iterate_period_b33 (by omega) hv]
  have hpv : pDblB γ L v ≠ 0 := ne_of_gt (pDblB_bounds_b33 hL γ hv).1
  exact mul_left_cancel₀ hpv (by linarith)

private lemma fullMBKer_eq_excursionKerB_b33 (γ : ℝ) (L u w : ℕ) :
    fullMBKer γ L u w = excursionKerB γ L u (parentAct3 L w) * (pActB γ L (parentAct3 L w) / 3) := by
  unfold fullMBKer excursionKerB
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
  rw [mul_assoc]; congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [h]
  · simp

private lemma excursionKerB_nonneg_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u v : ℕ} (hu : u ∈ U3 L) :
    0 ≤ excursionKerB γ L u v := by
  unfold excursionKerB
  dsimp only
  have hden : 0 < 1 - ∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] u) :=
    sub_pos.2 (orbProdB_lt_one_b33 hL γ hu).2
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  split_ifs
  · exact le_of_lt (Finset.prod_pos fun r _ => (pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu r)).1)
  · exact le_rfl

private lemma excursionKerB_diag_pos_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < excursionKerB γ L u u := by
  unfold excursionKerB
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  have hP_pos : 0 < P := by positivity
  have hden : 0 < 1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] u) :=
    sub_pos.2 (orbProdB_lt_one_b33 hL γ hu).2
  refine mul_pos (by positivity) ?_
  have h0 : 0 ∈ Finset.range P := Finset.mem_range.2 hP_pos
  have hle := Finset.single_le_sum
    (f := fun t => if (dbl3 L)^[t] u = u then ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u) else 0)
    (fun t _ => by
      split_ifs
      · exact le_of_lt (Finset.prod_pos fun r _ => (pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu r)).1)
      · exact le_rfl) h0
  simp only [Function.iterate_zero_apply, ↓reduceIte, Finset.range_zero, Finset.prod_empty] at hle
  linarith

private lemma excursionOpB_eq_sum_ker_b33 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) (f : ℕ → ℝ)
    {u : ℕ} (hu : u ∈ U3 L) :
    excursionOpB γ L f u = ∑ v ∈ U3 L, excursionKerB γ L u v * f v := by
  unfold excursionOpB excursionKerB
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
  have h1 : ∀ v ∈ U3 L,
      (1 / (1 - orbB P) * ∑ t ∈ Finset.range P, if (dbl3 L)^[t] u = v then orbB t else 0) * f v =
      (1 / (1 - orbB P)) * ∑ t ∈ Finset.range P, if (dbl3 L)^[t] u = v then orbB t * f v else 0 := by
    intro v _
    rw [mul_assoc, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmem := dbl3_iterate_mem_U3_b33 hL hu t
  rw [Finset.sum_eq_single ((dbl3 L)^[t] u)]
  · simp [orbB]
  · intro v _ hvu; simp [Ne.symm hvu]
  · intro hnu; exact absurd hmem hnu

private lemma excursionKerB_step_left_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ)
    {u v : ℕ} (hu : u ∈ U3 L) (hv : v ∈ U3 L) :
    excursionKerB γ L u (half3 L v) * pDblB γ L (half3 L v) =
      excursionKerB γ L u v - (if u = v then 1 else 0) := by
  unfold excursionKerB
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
  have hden_ne : 1 - orbB P ≠ 0 := ne_of_gt (sub_pos.2 (orbProdB_lt_one_b33 hL γ hu).2)
  have hP_pos : 0 < P := by positivity
  have hterm : ∀ t ∈ Finset.range P,
      (if (dbl3 L)^[t] u = half3 L v then orbB t else 0) * pDblB γ L (half3 L v) =
      if (dbl3 L)^[t + 1] u = v then orbB (t + 1) else 0 := by
    intro t _
    have hxt := dbl3_iterate_mem_U3_b33 (by omega) hu t
    have hiff : (dbl3 L)^[t] u = half3 L v ↔ (dbl3 L)^[t + 1] u = v := by
      rw [Function.iterate_succ_apply']
      constructor
      · intro h; rw [h, dbl3_half3_b33 (mem_U3_iff_b33.1 hv).1]
      · intro h; rw [← h, half3_dbl3_b33 (mem_U3_iff_b33.1 hxt).1]
    by_cases h1 : (dbl3 L)^[t] u = half3 L v
    · have h2 : (dbl3 L)^[t + 1] u = v := hiff.1 h1
      simp only [h1, h2, ↓reduceIte]
      rw [← h1]; unfold orbB; rw [Finset.prod_range_succ]
    · have h2 : ¬ (dbl3 L)^[t + 1] u = v := fun h => h1 (hiff.2 h)
      simp only [h1, h2, ↓reduceIte, zero_mul]
  have hshift : ∑ t ∈ Finset.range P, (if (dbl3 L)^[t + 1] u = v then orbB (t + 1) else 0) =
      (∑ t ∈ Finset.range P, if (dbl3 L)^[t] u = v then orbB t else 0) -
        (if u = v then 1 - orbB P else 0) := by
    have hper : (dbl3 L)^[P] u = u := dbl3_iterate_period_b33 (by omega) hu
    have h1 := Finset.sum_range_succ'
      (fun t => if (dbl3 L)^[t] u = v then orbB t else 0) P
    have h2 := Finset.sum_range_succ
      (fun t => if (dbl3 L)^[t] u = v then orbB t else 0) P
    simp only [Function.iterate_zero_apply, hper] at h1 h2
    have horb0 : orbB 0 = 1 := by simp [orbB]
    rw [horb0] at h1
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte] at h1 h2 ⊢; linarith
    · simp only [huv, ↓reduceIte] at h1 h2 ⊢; linarith
  rw [mul_assoc, Finset.sum_mul, Finset.sum_congr rfl hterm, hshift, mul_sub]
  congr 1
  split_ifs
  · rw [one_div_mul_cancel hden_ne]
  · simp

private lemma excursionOpB_step_right_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ)
    {u : ℕ} (hu : u ∈ U3 L) :
    excursionOpB γ L f u - pDblB γ L u * excursionOpB γ L f (dbl3 L u) = f u := by
  unfold excursionOpB
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
  have hinv := orbProdB_dbl3_inv_b33 hL γ hu
  have hden_ne : 1 - orbB P ≠ 0 := ne_of_gt (sub_pos.2 (orbProdB_lt_one_b33 hL γ hu).2)
  rw [hinv]
  have hprod_shift : ∀ t : ℕ,
      pDblB γ L u * (∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] (dbl3 L u))) = orbB (t + 1) := by
    intro t
    unfold orbB
    rw [Finset.prod_range_succ', Function.iterate_zero_apply, mul_comm (∏ _ ∈ _, _)]
    exact congrArg (pDblB γ L u * ·)
      (Finset.prod_congr rfl fun r _ => by rw [Function.iterate_succ_apply])
  have h2 : pDblB γ L u * ((1 / (1 - orbB P)) *
        ∑ t ∈ Finset.range P, (∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] (dbl3 L u))) *
          f ((dbl3 L)^[t] (dbl3 L u))) =
      (1 / (1 - orbB P)) * ∑ t ∈ Finset.range P, orbB (t + 1) * f ((dbl3 L)^[t + 1] u) := by
    rw [← mul_assoc, mul_comm (pDblB γ L u), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← mul_assoc, hprod_shift t, Function.iterate_succ_apply]
  rw [h2, ← mul_sub]
  have htele : (∑ t ∈ Finset.range P, orbB t * f ((dbl3 L)^[t] u)) -
      (∑ t ∈ Finset.range P, orbB (t + 1) * f ((dbl3 L)^[t + 1] u)) = (1 - orbB P) * f u := by
    have hper : (dbl3 L)^[P] u = u := dbl3_iterate_period_b33 (by omega) hu
    have h1 := Finset.sum_range_succ' (fun t => orbB t * f ((dbl3 L)^[t] u)) P
    have h2' := Finset.sum_range_succ (fun t => orbB t * f ((dbl3 L)^[t] u)) P
    have horb0 : orbB 0 = 1 := by simp [orbB]
    simp only [Function.iterate_zero_apply, horb0, one_mul, hper] at h1 h2'
    linarith
  rw [htele, ← mul_assoc, one_div_mul_cancel hden_ne, one_mul]

private lemma fullMBKer_apply_eq_excursionOpB_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (ψ : ℕ → ℝ)
    {u : ℕ} (hu : u ∈ U3 L) :
    ∑ w ∈ U3 L, fullMBKer γ L u w * ψ w =
      excursionOpB γ L (fun x => pActB γ L x *
        ((ψ (oddLift3 L x 0) + ψ (oddLift3 L x 1) + ψ (oddLift3 L x 2)) / 3)) u := by
  rw [sum_U3_by_parentAct3_b33 hL]
  have hact_sum : ∑ x ∈ Act3 L,
        (fullMBKer γ L u (oddLift3 L x 0) * ψ (oddLift3 L x 0) +
         fullMBKer γ L u (oddLift3 L x 1) * ψ (oddLift3 L x 1) +
         fullMBKer γ L u (oddLift3 L x 2) * ψ (oddLift3 L x 2)) =
      ∑ x ∈ Act3 L, excursionKerB γ L u x *
        (pActB γ L x * ((ψ (oddLift3 L x 0) + ψ (oddLift3 L x 1) + ψ (oddLift3 L x 2)) / 3)) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [fullMBKer_eq_excursionKerB_b33, fullMBKer_eq_excursionKerB_b33, fullMBKer_eq_excursionKerB_b33,
      parentAct3_oddLift3_b33 hL hx (by norm_num), parentAct3_oddLift3_b33 hL hx (by norm_num),
      parentAct3_oddLift3_b33 hL hx (by norm_num)]
    ring
  rw [hact_sum, excursionOpB_eq_sum_ker_b33 (by omega) γ _ hu]
  have hsub : Act3 L = (U3 L).filter (fun x => x % 9 = 2 ∨ x % 9 = 8) := rfl
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x hx => ?_
  split_ifs with hact
  · rfl
  · have hp0 := ((pDblB_bounds_b33 hL γ hx).2.2.2.2 hact).1
    rw [hp0, zero_mul, mul_zero]

private lemma fullMBKer_strict_pos_pow_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    (∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 ≤ fullMBKer γ L u w) ∧
    (∀ u ∈ U3 L, ∑ w ∈ U3 L, fullMBKer γ L u w = 1) ∧
    (∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 < markovPow (U3 L) (fullMBKer γ L) L u w) := by
  have hnn : ∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 ≤ fullMBKer γ L u w := by
    intro u hu w hw
    rw [fullMBKer_eq_excursionKerB_b33]
    have hpaA := parentAct3_mem_Act3_b33 hL hw
    have hpA := ((pDblB_bounds_b33 hL γ (Finset.mem_filter.1 hpaA).1).2.2.2.1 hpaA).1
    exact mul_nonneg (excursionKerB_nonneg_b33 hL γ hu) (by linarith)
  have hrow : ∀ u ∈ U3 L, ∑ w ∈ U3 L, fullMBKer γ L u w = 1 := by
    intro u hu
    have h1 := fullMBKer_apply_eq_excursionOpB_b33 hL γ (fun _ => 1) hu
    simp only [mul_one] at h1
    rw [h1]
    have h2 : (fun x => pActB γ L x * ((1 + 1 + 1 : ℝ) / 3)) = fun x => pActB γ L x := by
      funext x; ring
    rw [h2]
    unfold excursionOpB
    dsimp only
    set P := 2 * 3 ^ (L - 1)
    set orbB : ℕ → ℝ := fun n => ∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)
    have hden_ne : 1 - orbB P ≠ 0 := ne_of_gt (sub_pos.2 (orbProdB_lt_one_b33 hL γ hu).2)
    have hpt : ∀ t ∈ Finset.range P, orbB t * pActB γ L ((dbl3 L)^[t] u) = orbB t - orbB (t + 1) := by
      intro t _
      have hxt := dbl3_iterate_mem_U3_b33 (by omega) hu t
      have hpa : pActB γ L ((dbl3 L)^[t] u) = 1 - pDblB γ L ((dbl3 L)^[t] u) := by
        linarith [(pDblB_bounds_b33 hL γ hxt).2.2.1]
      rw [hpa]; unfold orbB; rw [Finset.prod_range_succ]; ring
    rw [Finset.sum_congr rfl hpt]
    have htele : ∀ n : ℕ, ∑ t ∈ Finset.range n, (orbB t - orbB (t + 1)) = 1 - orbB n := by
      intro n; induction n with
      | zero => simp [orbB]
      | succ k ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele P, one_div_mul_cancel hden_ne]
  -- Support inclusion `0 < fullMZKer γ L u w → 0 < fullMBKer γ L u w` via Stage 639's `finKL ≤ klPathFull`?
  -- Even simpler: prove directly from `fullMZKer` definition!
  have hsupp_imp : ∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 < fullMZKer γ L u w → 0 < fullMBKer γ L u w := by
    intro u hu w hw hpos
    rw [fullMBKer_eq_excursionKerB_b33]
    have hpaA := parentAct3_mem_Act3_b33 hL hw
    have hpA := ((pDblB_bounds_b33 hL γ (Finset.mem_filter.1 hpaA).1).2.2.2.1 hpaA).1
    refine mul_pos ?_ (by linarith)
    unfold excursionKerB
    dsimp only
    set P := 2 * 3 ^ (L - 1)
    have hdenB : 0 < 1 - ∏ r ∈ Finset.range P, pDblB γ L ((dbl3 L)^[r] u) :=
      sub_pos.2 (orbProdB_lt_one_b33 hL γ hu).2
    refine mul_pos (by positivity) ?_
    -- Show `∃ t < P, (dbl3 L)^[t] u = parentAct3 L w` from `0 < fullMZKer γ L u w`!
    have hex : ∃ t < P, (dbl3 L)^[t] u = parentAct3 L w := by
      by_contra hnone
      have hzero : fullMZKer γ L u w = 0 := by
        unfold fullMZKer fullMZ fullR0
        dsimp only
        have hsum0 : ∑ t ∈ Finset.range P,
            ((2 : ℝ) ^ (-γ) / h3 γ) ^ t *
              fullA γ L (fun w_1 => perronZ γ L w_1 * (if w_1 = w then (1 : ℝ) else 0)) ((dbl3 L)^[t] u) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          have hne : (dbl3 L)^[t] u ≠ parentAct3 L w := fun h => hnone ⟨t, Finset.mem_range.1 ht, h⟩
          have hxtU := dbl3_iterate_mem_U3_b33 (by omega) hu t
          unfold fullA
          split_ifs with hact9
          · have hxtA : (dbl3 L)^[t] u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hxtU).1, hact9⟩
            have hne_r : ∀ r < 3, oddLift3 L ((dbl3 L)^[t] u) r ≠ w := fun r hr heq => by
              have h1 := parentAct3_oddLift3_b33 hL hxtA hr
              rw [heq] at h1; exact hne h1.symm
            simp [hne_r 0 (by norm_num), hne_r 1 (by norm_num), hne_r 2 (by norm_num)]
          · simp
        rw [hsum0, mul_zero, zero_div]
      rw [hzero] at hpos; exact lt_irrefl _ hpos
    obtain ⟨t, ht, hteq⟩ := hex
    have hprod_pos : 0 < ∏ r ∈ Finset.range t, pDblB γ L ((dbl3 L)^[r] u) :=
      Finset.prod_pos fun r _ => (pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu r)).1
    have hle := Finset.single_le_sum
      (f := fun k => if (dbl3 L)^[k] u = parentAct3 L w then ∏ r ∈ Finset.range k, pDblB γ L ((dbl3 L)^[r] u) else 0)
      (fun k _ => by
        split_ifs
        · exact le_of_lt (Finset.prod_pos fun r _ => (pDblB_bounds_b33 hL γ (dbl3_iterate_mem_U3_b33 (by omega) hu r)).1)
        · exact le_rfl)
      (Finset.mem_range.2 ht)
    simp only [hteq, ↓reduceIte] at hle
    exact lt_of_lt_of_le hprod_pos hle
  have hMZ_nn : ∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 ≤ fullMZKer γ L u w :=
    (exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler.1
      L γ (fun _ => 0) hL).2.1
  have hpow_imp : ∀ n : ℕ, ∀ u ∈ U3 L, ∀ w ∈ U3 L,
      0 < markovPow (U3 L) (fullMZKer γ L) n u w → 0 < markovPow (U3 L) (fullMBKer γ L) n u w := by
    intro n
    induction n with
    | zero => intro u _ w _ h; simpa [markovPow] using h
    | succ k ih =>
      intro u hu w hw hpos
      simp only [markovPow] at hpos ⊢
      have hex : ∃ x ∈ U3 L, 0 < markovPow (U3 L) (fullMZKer γ L) k u x * fullMZKer γ L x w := by
        by_contra hnone
        have hle : ∀ x ∈ U3 L, markovPow (U3 L) (fullMZKer γ L) k u x * fullMZKer γ L x w ≤ 0 :=
          fun x hx => le_of_not_gt fun h => hnone ⟨x, hx, h⟩
        linarith [Finset.sum_nonpos hle]
      obtain ⟨x, hx, hxpos⟩ := hex
      have h1 : 0 < markovPow (U3 L) (fullMZKer γ L) k u x := by
        rcases lt_or_eq_of_le (markovPow_nonneg_b33 hMZ_nn k u hu x hx) with h | h
        · exact h
        · rw [← h, zero_mul] at hxpos; exact absurd hxpos (lt_irrefl _)
      have h2 : 0 < fullMZKer γ L x w := by
        rcases lt_or_eq_of_le (hMZ_nn x hx w hw) with h | h
        · exact h
        · rw [← h, mul_zero] at hxpos; exact absurd hxpos (lt_irrefl _)
      have hterm := mul_pos (ih u hu x hx h1) (hsupp_imp x hx w hw h2)
      have hle := Finset.single_le_sum
        (f := fun c => markovPow (U3 L) (fullMBKer γ L) k u c * fullMBKer γ L c w)
        (fun c hc => mul_nonneg (markovPow_nonneg_b33 hnn k u hu c hc) (hnn c hc w hw)) hx
      exact lt_of_lt_of_le hterm hle
  have hpow_pos : ∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 < markovPow (U3 L) (fullMBKer γ L) L u w := by
    intro u hu w hw
    have hrank := (exact_cylinder_intertwining_triangular_wavelet_annihilation_and_rank_one_perfect_sampler.2.2.2
      L γ (fun _ => 0) hL).2.1 u hu w hw
    have hpi_pos : 0 < piZ γ L w := by
      unfold piZ
      have hcard : (0 : ℝ) < ((U3 L).card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 (U3_nonempty_b33 (by omega : 1 ≤ L))
      exact div_pos (perronZ_pos_b33 (by omega) γ hw) hcard
    exact hpow_imp L u hu w hw (by rw [hrank]; exact hpi_pos)
  exact ⟨hnn, hrow, hpow_pos⟩

private lemma pbKernelOp_eq_pDblB_pActB_b33 {L : ℕ} (_hL : 2 ≤ L) (γ : ℝ) (ψ : ℕ → ℝ)
    {u : ℕ} (_hu : u ∈ U3 L) :
    pbKernelOp L γ (perronZ γ L) ψ u =
      pDblB γ L u * ψ (dbl3 L u) +
        pActB γ L u * ((ψ (oddLift3 L u 0) + ψ (oddLift3 L u 1) + ψ (oddLift3 L u 2)) / 3) := by
  have hbel_eq : bellmanOp L γ geomMean3 (perronZ γ L) u =
      pbDoubleWeight L γ (perronZ γ L) u + pbActWeight L γ (perronZ γ L) u := by
    unfold bellmanOp pbDoubleWeight pbActWeight; split_ifs <;> ring
  unfold pbKernelOp pDblB pActB
  dsimp only
  rw [← hbel_eq]
  split_ifs with hact
  · rfl
  · have hb0 : pbActWeight L γ (perronZ γ L) u = 0 := by unfold pbActWeight; simp only [hact, ↓reduceIte]
    rw [hb0, zero_div, zero_mul, add_zero]

/-- **`§2` (Exact Excursion Renewal Factorization `I - P_B = (I - D_B)(I - M_B)` & Unconditional
Strictly Positive Unique `π_B` + Exact Poisson Potential `φ` for `P_B` on `U_3(L)`, `∀ L ≥ 2, ∀ γ`)**:
For EVERY `L ≥ 2` and EVERY `γ : ℝ` (100% unconditional, ZERO finite tables!):
1. `fullMBKer γ L` is row-stochastic on `U_3(L)` with strictly positive `L`-step transition kernel
   `∀ u, w ∈ U_3(L), 0 < markovPow (U3 L) (fullMBKer γ L) L u w` and `dobrushinTV < 1`;
2. Exact excursion operator identities:
   - `excursionOpB γ L f u = ∑ v ∈ U_3(L), excursionKerB γ L u v * f v`,
   - `excursionKerB γ L u (half3 L v) * pDblB γ L (half3 L v) = excursionKerB γ L u v - 1_{u = v}`,
   - `excursionOpB γ L f u - pDblB γ L u * excursionOpB γ L f (dbl3 L u) = f u`,
   - `(I - D_B)(M_B ψ) = A_B ψ`;
3. **Unconditional Strictly Positive Unique Stationary Distribution `π_B` for `pbKernelTrans γ L`**:
   `∃ πB : ℕ → ℝ, (∀ u ∈ U_3(L), 0 < πB u) ∧ (∑ u ∈ U_3(L), πB u = 1) ∧ (∀ v ∈ U_3(L), pbKernelTrans γ L πB v = πB v)`,
   and `πB` is UNIQUE among all probability distributions stationary for `pbKernelTrans γ L`;
4. **Unconditional Exact Poisson Potential `φ` for `pbKernelOp L γ (perronZ γ L)`**:
   For EVERY `π_B`-centered `f` (`∑ u ∈ U_3(L), πB u * f u = 0`), there exists `φ : ℕ → ℝ` solving
   `∀ u ∈ U_3(L), φ u - pbKernelOp L γ (perronZ γ L) φ u = f u` (EXACT equality!), unique up to
   an additive constant on `U_3(L)` — specializing immediately to `f u = ⟨π_B, d_B⟩ - d_B(u)`! -/
theorem unconditional_pb_excursion_factorization_strictly_positive_stationary_and_exact_poisson
    (L : ℕ) (hL : 2 ≤ L) (γ : ℝ) :
    ((∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 ≤ fullMBKer γ L u w) ∧
      (∀ u ∈ U3 L, ∑ w ∈ U3 L, fullMBKer γ L u w = 1) ∧
      (∀ u ∈ U3 L, ∀ w ∈ U3 L, 0 < markovPow (U3 L) (fullMBKer γ L) L u w) ∧
      dobrushinTV (U3 L) (markovPow (U3 L) (fullMBKer γ L) L) < 1) ∧
    ((∀ f : ℕ → ℝ, ∀ u ∈ U3 L, excursionOpB γ L f u = ∑ v ∈ U3 L, excursionKerB γ L u v * f v) ∧
      (∀ u ∈ U3 L, ∀ v ∈ U3 L,
        excursionKerB γ L u (half3 L v) * pDblB γ L (half3 L v) =
          excursionKerB γ L u v - (if u = v then 1 else 0)) ∧
      (∀ f : ℕ → ℝ, ∀ u ∈ U3 L,
        excursionOpB γ L f u - pDblB γ L u * excursionOpB γ L f (dbl3 L u) = f u) ∧
      (∀ ψ : ℕ → ℝ, ∀ u ∈ U3 L,
        (∑ w ∈ U3 L, fullMBKer γ L u w * ψ w) -
          pDblB γ L u * (∑ w ∈ U3 L, fullMBKer γ L (dbl3 L u) w * ψ w) =
          pActB γ L u * ((ψ (oddLift3 L u 0) + ψ (oddLift3 L u 1) + ψ (oddLift3 L u 2)) / 3))) ∧
    (∃ πB : ℕ → ℝ,
      (∀ u ∈ U3 L, 0 < πB u) ∧
      (∑ u ∈ U3 L, πB u = 1) ∧
      (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) ∧
      (∀ πB' : ℕ → ℝ, (∀ u ∈ U3 L, 0 ≤ πB' u) → ∑ u ∈ U3 L, πB' u = 1 →
        (∀ v ∈ U3 L, pbKernelTrans γ L πB' v = πB' v) → ∀ u ∈ U3 L, πB' u = πB u) ∧
      (∀ f : ℕ → ℝ, ∑ u ∈ U3 L, πB u * f u = 0 →
        ∃ φ : ℕ → ℝ,
          (∀ u ∈ U3 L, φ u - pbKernelOp L γ (perronZ γ L) φ u = f u) ∧
          (∀ φ' : ℕ → ℝ, (∀ u ∈ U3 L, φ' u - pbKernelOp L γ (perronZ γ L) φ' u = f u) →
            ∃ c : ℝ, ∀ u ∈ U3 L, φ' u - φ u = c)) ∧
      (∃ φ : ℕ → ℝ, ∀ u ∈ U3 L,
        φ u - pbKernelOp L γ (perronZ γ L) φ u =
          (∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w) - pbDefect L γ (perronZ γ L) u)) := by
  have hne := U3_nonempty_b33 (by omega : 1 ≤ L)
  have hMB := fullMBKer_strict_pos_pow_b33 hL γ
  have hth1 := universal_finite_state_geometric_ergodicity_stationary_and_poisson_potential
    (U3 L) hne (fullMBKer γ L) hMB.1 hMB.2.1 L (by omega)
  have hdob_lt1 : dobrushinTV (U3 L) (markovPow (U3 L) (fullMBKer γ L) L) < 1 := (hth1.1 hMB.2.2).2
  have hMB_fact : ∀ ψ : ℕ → ℝ, ∀ u ∈ U3 L,
      (∑ w ∈ U3 L, fullMBKer γ L u w * ψ w) -
        pDblB γ L u * (∑ w ∈ U3 L, fullMBKer γ L (dbl3 L u) w * ψ w) =
        pActB γ L u * ((ψ (oddLift3 L u 0) + ψ (oddLift3 L u 1) + ψ (oddLift3 L u 2)) / 3) := by
    intro ψ u hu
    rw [fullMBKer_apply_eq_excursionOpB_b33 hL γ ψ hu,
      fullMBKer_apply_eq_excursionOpB_b33 hL γ ψ (mem_U3_dbl3_b33 (by omega) hu),
      excursionOpB_step_right_b33 hL γ _ hu]
  refine ⟨⟨hMB.1, hMB.2.1, hMB.2.2, hdob_lt1⟩,
    ⟨fun f u hu => excursionOpB_eq_sum_ker_b33 (by omega) γ f hu,
     fun u hu v hv => excursionKerB_step_left_b33 hL γ hu hv,
     fun f u hu => excursionOpB_step_right_b33 hL γ f hu, hMB_fact⟩, ?_⟩
  -- Apply §1 to `fullMBKer γ L` to obtain unique strictly positive `piTildeB` + Poisson solver!
  obtain ⟨piT, hpiT_nn, hpiT_sum, hpiT_stat, hpiT_uniq, _, hpiT_pos_fn, hpiT_pois⟩ := hth1.2 hdob_lt1
  have hpiT_pos : ∀ w ∈ U3 L, 0 < piT w := hpiT_pos_fn hMB.2.2
  -- Lift `piT` to unnormalized occupation measure `ρ v := ∑ u ∈ U3 L, piT u * excursionKerB γ L u v`!
  let ρ : ℕ → ℝ := fun v => ∑ u ∈ U3 L, piT u * excursionKerB γ L u v
  have hρ_pos : ∀ v ∈ U3 L, 0 < ρ v := by
    intro v hv
    dsimp only [ρ]
    have hdiag : 0 < piT v * excursionKerB γ L v v :=
      mul_pos (hpiT_pos v hv) (excursionKerB_diag_pos_b33 hL γ hv)
    have hle := Finset.single_le_sum (f := fun u => piT u * excursionKerB γ L u v)
      (fun u hu => mul_nonneg (hpiT_nn u hu) (excursionKerB_nonneg_b33 hL γ hu)) hv
    exact lt_of_lt_of_le hdiag hle
  have hZρ_pos : 0 < ∑ v ∈ U3 L, ρ v := Finset.sum_pos hρ_pos hne
  have hρ_stat : ∀ v ∈ U3 L, pbKernelTrans γ L ρ v = ρ v := by
    intro v hv
    unfold pbKernelTrans
    have hterm1 : ρ (half3 L v) * pDblB γ L (half3 L v) = ρ v - piT v := by
      dsimp only [ρ]
      rw [Finset.sum_mul]
      have hpt : ∀ u ∈ U3 L,
          piT u * excursionKerB γ L u (half3 L v) * pDblB γ L (half3 L v) =
          piT u * excursionKerB γ L u v - (if u = v then piT u else 0) := fun u hu => by
        rw [mul_assoc, excursionKerB_step_left_b33 hL γ hu hv, mul_sub]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single v]; · simp
      · intro u _ huv; simp [huv]
      · intro hnv; exact absurd hv hnv
    have hterm2 : ρ (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3) = piT v := by
      dsimp only [ρ]
      rw [Finset.sum_mul]
      have hpt : ∀ u ∈ U3 L,
          piT u * excursionKerB γ L u (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3) =
          piT u * fullMBKer γ L u v := fun u _ => by
        rw [mul_assoc, ← fullMBKer_eq_excursionKerB_b33]
      rw [Finset.sum_congr rfl hpt]
      exact hpiT_stat v hv
    rw [hterm1, hterm2]; ring
  set Zρ := ∑ v ∈ U3 L, ρ v
  let πB : ℕ → ℝ := fun v => ρ v / Zρ
  have hπB_pos : ∀ u ∈ U3 L, 0 < πB u := fun u hu => div_pos (hρ_pos u hu) hZρ_pos
  have hπB_sum : ∑ u ∈ U3 L, πB u = 1 := by
    dsimp only [πB]; rw [← Finset.sum_div, div_self (ne_of_gt hZρ_pos)]
  have hπB_stat : ∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v := by
    intro v hv
    unfold pbKernelTrans
    dsimp only [πB]
    have h1 := hρ_stat v hv
    unfold pbKernelTrans at h1
    have h2 : ρ (half3 L v) / Zρ * pDblB γ L (half3 L v) +
        ρ (parentAct3 L v) / Zρ * (pActB γ L (parentAct3 L v) / 3) =
        (ρ (half3 L v) * pDblB γ L (half3 L v) +
          ρ (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3)) / Zρ := by ring
    rw [h2, h1]
  -- Exact uniqueness of `πB` via excursion resolvent identity!
  have hπB_uniq : ∀ πB' : ℕ → ℝ, (∀ u ∈ U3 L, 0 ≤ πB' u) → ∑ u ∈ U3 L, πB' u = 1 →
      (∀ v ∈ U3 L, pbKernelTrans γ L πB' v = πB' v) → ∀ u ∈ U3 L, πB' u = πB u := by
    intro πB' hnn' hsum' hstat'
    -- Define `ν v := πB' (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3)` (total mass `ZB' > 0`!).
    let ν : ℕ → ℝ := fun v => πB' (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3)
    have hν_eq : ∀ v ∈ U3 L, ν v = πB' v - πB' (half3 L v) * pDblB γ L (half3 L v) := fun v hv => by
      have h := hstat' v hv; unfold pbKernelTrans at h; dsimp only [ν]; linarith
    -- Prove `∑ u ∈ U3 L, ν u * excursionKerB γ L u v = πB' v` for every `v ∈ U3 L`!
    have hrecon : ∀ v ∈ U3 L, ∑ u ∈ U3 L, ν u * excursionKerB γ L u v = πB' v := by
      intro v hv
      have h1 : ∀ u ∈ U3 L, ν u * excursionKerB γ L u v =
          πB' u * excursionKerB γ L u v - πB' (half3 L u) * pDblB γ L (half3 L u) * excursionKerB γ L u v :=
        fun u hu => by rw [hν_eq u hu]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
      -- Reindex the second sum via bijection `half3 L : U3 L → U3 L` (`x = half3 L u`, `u = dbl3 L x`)!
      have hbij : ∑ u ∈ U3 L, πB' (half3 L u) * pDblB γ L (half3 L u) * excursionKerB γ L u v =
          ∑ x ∈ U3 L, πB' x * (pDblB γ L x * excursionKerB γ L (dbl3 L x) v) := by
        refine Finset.sum_bij (fun u _ => half3 L u) ?_ ?_ ?_ ?_
        · intro u hu; exact mem_U3_half3_b33 (by omega) hu
        · intro a ha b hb hab
          have := congrArg (dbl3 L) hab
          rwa [dbl3_half3_b33 (mem_U3_iff_b33.1 ha).1, dbl3_half3_b33 (mem_U3_iff_b33.1 hb).1] at this
        · intro x hx
          exact ⟨dbl3 L x, mem_U3_dbl3_b33 (by omega) hx, half3_dbl3_b33 (mem_U3_iff_b33.1 hx).1⟩
        · intro u hu
          rw [dbl3_half3_b33 (mem_U3_iff_b33.1 hu).1]; ring
      rw [hbij, ← Finset.sum_sub_distrib]
      have hpt : ∀ x ∈ U3 L,
          πB' x * excursionKerB γ L x v - πB' x * (pDblB γ L x * excursionKerB γ L (dbl3 L x) v) =
          if x = v then πB' x else 0 := by
        intro x hx
        have hstep := excursionOpB_step_right_b33 hL γ (fun y => if y = v then (1 : ℝ) else 0) hx
        have h_eq1 : excursionOpB γ L (fun y => if y = v then (1 : ℝ) else 0) x = excursionKerB γ L x v := by
          rw [excursionOpB_eq_sum_ker_b33 (by omega) γ _ hx, Finset.sum_eq_single v]
          · simp
          · intro y _ hyv; simp [hyv]
          · intro hnv; exact absurd hv hnv
        have h_eq2 : excursionOpB γ L (fun y => if y = v then (1 : ℝ) else 0) (dbl3 L x) =
            excursionKerB γ L (dbl3 L x) v := by
          rw [excursionOpB_eq_sum_ker_b33 (by omega) γ _ (mem_U3_dbl3_b33 (by omega) hx), Finset.sum_eq_single v]
          · simp
          · intro y _ hyv; simp [hyv]
          · intro hnv; exact absurd hv hnv
        rw [h_eq1, h_eq2] at hstep
        have hfac : πB' x * excursionKerB γ L x v - πB' x * (pDblB γ L x * excursionKerB γ L (dbl3 L x) v) =
            πB' x * (excursionKerB γ L x v - pDblB γ L x * excursionKerB γ L (dbl3 L x) v) := by ring
        rw [hfac, hstep]; split_ifs <;> ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_eq_single v]
      · simp
      · intro x _ hxv; simp [hxv]
      · intro hnv; exact absurd hv hnv
    -- From `hrecon`, `ZB' := ∑ u ∈ U3 L, ν u > 0` (else `ν = 0` everywhere, forcing `πB' = 0`, contradicting `∑ πB' = 1`)!
    have hν_nn : ∀ u ∈ U3 L, 0 ≤ ν u := fun u hu => by
      dsimp only [ν]
      have hpaA := parentAct3_mem_Act3_b33 hL hu
      have hpA := ((pDblB_bounds_b33 hL γ (Finset.mem_filter.1 hpaA).1).2.2.2.1 hpaA).1
      exact mul_nonneg (hnn' _ (Finset.mem_filter.1 hpaA).1) (by linarith)
    set ZB' := ∑ u ∈ U3 L, ν u
    have hZB'_pos : 0 < ZB' := by
      rcases lt_or_eq_of_le (Finset.sum_nonneg hν_nn) with hpos | hzero
      · exact hpos
      · exfalso
        have hν0 : ∀ u ∈ U3 L, ν u = 0 := fun u hu =>
          (Finset.sum_eq_zero_iff_of_nonneg hν_nn).1 hzero.symm u hu
        have hπ0 : ∀ v ∈ U3 L, πB' v = 0 := fun v hv => by
          rw [← hrecon v hv]
          exact Finset.sum_eq_zero fun u hu => by rw [hν0 u hu, zero_mul]
        have h1 : ∑ v ∈ U3 L, πB' v = 0 := Finset.sum_eq_zero hπ0
        linarith
    -- Then `piT' u := ν u / ZB'` is stationary for `fullMBKer γ L`!
    let piT' : ℕ → ℝ := fun u => ν u / ZB'
    have hpiT'_nn : ∀ u ∈ U3 L, 0 ≤ piT' u := fun u hu => div_nonneg (hν_nn u hu) (le_of_lt hZB'_pos)
    have hpiT'_sum : ∑ u ∈ U3 L, piT' u = 1 := by
      dsimp only [piT']; rw [← Finset.sum_div, div_self (ne_of_gt hZB'_pos)]
    have hpiT'_stat : ∀ w ∈ U3 L, markovPush (U3 L) (fullMBKer γ L) piT' w = piT' w := by
      intro w hw
      unfold markovPush; dsimp only [piT']
      have h1 : ∑ u ∈ U3 L, ν u / ZB' * fullMBKer γ L u w =
          (∑ u ∈ U3 L, ν u * excursionKerB γ L u (parentAct3 L w)) *
            (pActB γ L (parentAct3 L w) / 3) / ZB' := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [fullMBKer_eq_excursionKerB_b33]; ring
      rw [h1, hrecon _ (Finset.mem_filter.1 (parentAct3_mem_Act3_b33 hL hw)).1]
    have hpiT'_eq : ∀ u ∈ U3 L, piT' u = piT u := hpiT_uniq piT' hpiT'_nn hpiT'_sum hpiT'_stat
    have hπ'_eq_ρ : ∀ v ∈ U3 L, πB' v = ZB' * ρ v := fun v hv => by
      rw [← hrecon v hv]; dsimp only [ρ]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' := hpiT'_eq u hu; dsimp only [piT'] at hu'
      have hνu : ν u = ZB' * piT u := by rw [← hu', mul_div_cancel₀ _ (ne_of_gt hZB'_pos)]
      rw [hνu]; ring
    have hZB'_eq : ZB' * Zρ = 1 := by
      have h1 : ∑ v ∈ U3 L, πB' v = ZB' * ∑ v ∈ U3 L, ρ v := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hπ'_eq_ρ
      linarith
    intro u hu
    rw [hπ'_eq_ρ u hu]; dsimp only [πB]
    have hZρ_ne : Zρ ≠ 0 := ne_of_gt hZρ_pos
    field_simp [hZρ_ne]; linear_combination ρ u * hZB'_eq
  -- Exact Poisson potential for `pbKernelOp L γ (perronZ γ L)` via `(I - P_B) = (I - D_B)(I - M_B)`!
  have hπB_pois : ∀ f : ℕ → ℝ, ∑ u ∈ U3 L, πB u * f u = 0 →
      ∃ φ : ℕ → ℝ,
        (∀ u ∈ U3 L, φ u - pbKernelOp L γ (perronZ γ L) φ u = f u) ∧
        (∀ φ' : ℕ → ℝ, (∀ u ∈ U3 L, φ' u - pbKernelOp L γ (perronZ γ L) φ' u = f u) →
          ∃ c : ℝ, ∀ u ∈ U3 L, φ' u - φ u = c) := by
    intro f hf_mean
    let hf : ℕ → ℝ := excursionOpB γ L f
    have hhf_mean : ∑ u ∈ U3 L, piT u * hf u = 0 := by
      have h1 : ∑ u ∈ U3 L, piT u * hf u = ∑ u ∈ U3 L, ∑ v ∈ U3 L, (piT u * excursionKerB γ L u v) * f v :=
        Finset.sum_congr rfl fun u hu => by
          dsimp only [hf]; rw [excursionOpB_eq_sum_ker_b33 (by omega) γ f hu, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      rw [h1, Finset.sum_comm]
      have h2 : ∑ v ∈ U3 L, ∑ u ∈ U3 L, piT u * excursionKerB γ L u v * f v =
          Zρ * ∑ v ∈ U3 L, πB v * f v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul]; dsimp only [πB, ρ]
        field_simp [ne_of_gt hZρ_pos]
      rw [h2, hf_mean, mul_zero]
    obtain ⟨φ, hφ_MB, hφ_MB_uniq⟩ := hpiT_pois hf hhf_mean
    have hφ_PB : ∀ u ∈ U3 L, φ u - pbKernelOp L γ (perronZ γ L) φ u = f u := by
      intro u hu
      have h1 := hφ_MB u hu
      have h2 := hφ_MB (dbl3 L u) (mem_U3_dbl3_b33 (by omega) hu)
      have hstep := excursionOpB_step_right_b33 hL γ f hu
      have hfact := hMB_fact φ u hu
      rw [pbKernelOp_eq_pDblB_pActB_b33 hL γ φ hu]
      dsimp only [hf] at h1 h2
      linear_combination h1 - pDblB γ L u * h2 + hstep + hfact
    have hφ_PB_uniq : ∀ φ' : ℕ → ℝ, (∀ u ∈ U3 L, φ' u - pbKernelOp L γ (perronZ γ L) φ' u = f u) →
        ∃ c : ℝ, ∀ u ∈ U3 L, φ' u - φ u = c := by
      intro φ' hφ'_PB
      -- Show `φ'` ALSO solves `φ' u - ∑ w ∈ U3 L, fullMBKer γ L u w * φ' w = hf u`!
      have hφ'_MB : ∀ u ∈ U3 L, φ' u - ∑ w ∈ U3 L, fullMBKer γ L u w * φ' w = hf u := by
        intro u hu
        let g : ℕ → ℝ := fun x => (φ' x - ∑ w ∈ U3 L, fullMBKer γ L x w * φ' w) - hf x
        have hg_step : ∀ x ∈ U3 L, g x = pDblB γ L x * g (dbl3 L x) := fun x hx => by
          have h1 := hφ'_PB x hx
          rw [pbKernelOp_eq_pDblB_pActB_b33 hL γ φ' hx] at h1
          have hfact := hMB_fact φ' x hx
          have hstep := excursionOpB_step_right_b33 hL γ f hx
          dsimp only [g, hf]
          linear_combination h1 - hfact - hstep
        have hg_iter : ∀ n : ℕ, g u = (∏ r ∈ Finset.range n, pDblB γ L ((dbl3 L)^[r] u)) * g ((dbl3 L)^[n] u) := by
          intro n; induction n with
          | zero => simp
          | succ k ih =>
            rw [ih, Finset.prod_range_succ, Function.iterate_succ_apply',
              hg_step _ (dbl3_iterate_mem_U3_b33 (by omega) hu k)]
            ring
        have hP := hg_iter (2 * 3 ^ (L - 1))
        rw [dbl3_iterate_period_b33 (by omega) hu] at hP
        have hden_ne : 1 - ∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] u) ≠ 0 :=
          ne_of_gt (sub_pos.2 (orbProdB_lt_one_b33 hL γ hu).2)
        have hg0 : g u = 0 := by
          have hmul : (1 - ∏ r ∈ Finset.range (2 * 3 ^ (L - 1)), pDblB γ L ((dbl3 L)^[r] u)) * g u = 0 := by
            linarith
          exact (mul_eq_zero.1 hmul).resolve_left hden_ne
        dsimp only [g] at hg0; linarith
      exact hφ_MB_uniq φ' hφ'_MB
    exact ⟨φ, hφ_PB, hφ_PB_uniq⟩
  -- Specialize to `f u := dbar - pbDefect L γ (perronZ γ L) u`!
  have hdef_pois : ∃ φ : ℕ → ℝ, ∀ u ∈ U3 L,
      φ u - pbKernelOp L γ (perronZ γ L) φ u =
        (∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w) - pbDefect L γ (perronZ γ L) u := by
    set dbar := ∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w
    have hmean : ∑ u ∈ U3 L, πB u * (dbar - pbDefect L γ (perronZ γ L) u) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπB_sum, one_mul]
      exact sub_self dbar
    obtain ⟨φ, hφ, _⟩ := hπB_pois (fun u => dbar - pbDefect L γ (perronZ γ L) u) hmean
    exact ⟨φ, hφ⟩
  exact ⟨πB, hπB_pos, hπB_sum, hπB_stat, hπB_uniq, hπB_pois, hdef_pois⟩

/-! ============================================================================================
    §3. THE ONE-HYPOTHESIS ZERO-TABLE GLOBAL DESCENT KNOCKOUT (Stripping Stage 639 to Literally
        ONE Hypothesis `∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH`!) + `L^2` / `L^∞` / Wavelet-Shell /
        Pillar 1 ↔ Pillar 3 Stage 638 `3`-Step Bloch (`γ ∈ [0, 94/100]`) Bridges
    ============================================================================================ -/

private lemma card_U3_eq_b33 {L : ℕ} (hL : 1 ≤ L) : (U3 L).card = 2 * 3 ^ (L - 1) := by
  have hsplit : (Finset.range (3 ^ L)).card =
      (U3 L).card + ((Finset.range (3 ^ L)).filter (fun x => x % 3 = 0)).card := by
    unfold U3 Um
    have hdisj : Disjoint ((Finset.range (3 ^ L)).filter (fun x => x % 3 ≠ 0))
        ((Finset.range (3 ^ L)).filter (fun x => x % 3 = 0)) :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => h1 h2
    have hunion : (Finset.range (3 ^ L)).filter (fun x => x % 3 ≠ 0) ∪
        (Finset.range (3 ^ L)).filter (fun x => x % 3 = 0) = Finset.range (3 ^ L) := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hmul3 : ((Finset.range (3 ^ L)).filter (fun x => x % 3 = 0)).card = 3 ^ (L - 1) := by
    have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 hL
    have hbij : (Finset.range (3 ^ (L - 1))).image (fun k => 3 * k) =
        (Finset.range (3 ^ L)).filter (fun x => x % 3 = 0) := by
      ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨by omega, by omega⟩
      · rintro ⟨hx, h0⟩; exact ⟨x / 3, by omega, by omega⟩
    rw [← hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 hL
  rw [Finset.card_range, hmul3] at hsplit
  omega

private lemma perronZ_sum_U3_b33 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    ∑ u ∈ U3 L, perronZ γ L u = ((U3 L).card : ℝ) := by
  by_cases h1 : L = 1
  · subst h1
    have hU1 : U3 1 = ({1, 2} : Finset ℕ) := by decide
    rw [hU1, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton,
      Finset.card_insert_of_notMem (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.card_singleton]
    simp only [perronZ, show (1 : ℕ) % 3 = 1 by decide, show ¬ ((2 : ℕ) % 3 = 1) by decide, ↓reduceIte]
    have hden : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b33 γ))
    field_simp [hden]; ring
  · have h2 : 2 ≤ L := by omega
    have hmean := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ h2).2.1
    have hcard_pos : (0 : ℝ) < ((U3 L).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 (U3_nonempty_b33 hL)
    have hcard_ne : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
    field_simp [hcard_ne] at hmean
    linarith

private lemma perronZ_coarseProj_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {v : ℕ} (hv : v ∈ U3 (L - 1)) :
    (perronZ γ L v + perronZ γ L (v + 3 ^ (L - 1)) + perronZ γ L (v + 2 * 3 ^ (L - 1))) / 3 =
      perronZ γ (L - 1) v := by
  have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).2.2.1 v hv
  unfold coarseProj at h1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add] at h1
  simp only [zero_mul, one_mul, add_zero, Nat.mod_eq_of_lt (mem_U3_iff_b33.1 hv).1] at h1
  linarith

private lemma perronZ_eigen_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    perronZ γ L u - ((2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ L (dbl3 L u) =
      if u % 9 = 2 ∨ u % 9 = 8 then
        (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 1) (oddBase3 L u)
      else 0 := by
  have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).1 u hu
  unfold Aunif3 at h1
  have hh := ne_of_gt (h3_pos_b33 γ)
  split_ifs at h1 ⊢ with hact
  · have huA : u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hu).1, hact⟩
    have hobU := oddBase3_mem_U3_b33 hL huA
    have hsum3 : (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, perronZ γ L (oddLift3 L u j) =
        perronZ γ (L - 1) (oddBase3 L u) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      unfold oddLift3
      simp only [zero_mul, one_mul, add_zero]
      linarith [perronZ_coarseProj_b33 hL γ hobU]
    rw [hsum3] at h1
    field_simp [hh]; linarith
  · field_simp [hh]; linarith

private lemma shannonH_le_l2NormSqZ_sub_one_b33 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    shannonH γ L ≤ l2NormSqZ γ L - 1 := by
  unfold shannonH l2NormSqZ
  have hcard_pos : (0 : ℝ) < ((U3 L).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (U3_nonempty_b33 hL)
  have hcard_ne : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hpt : ∀ u ∈ U3 L, perronZ γ L u * Real.log (perronZ γ L u) ≤
      (perronZ γ L u) ^ 2 - perronZ γ L u := fun u hu => by
    have hz := perronZ_pos_b33 hL γ hu
    have hlog := Real.log_le_sub_one_of_pos hz
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hz)
    linarith [show perronZ γ L u * (perronZ γ L u - 1) = (perronZ γ L u) ^ 2 - perronZ γ L u by ring]
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_sub_distrib, perronZ_sum_U3_b33 hL γ] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / ((U3 L).card : ℝ) by positivity)
  have hrew : (1 / ((U3 L).card : ℝ)) * ((∑ u ∈ U3 L, (perronZ γ L u) ^ 2) - ((U3 L).card : ℝ)) =
      (1 / ((U3 L).card : ℝ)) * (∑ u ∈ U3 L, (perronZ γ L u) ^ 2) - 1 := by
    field_simp [hcard_ne]
  linarith

private lemma shannonH_le_log_sup_b33 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {CM : ℝ} (_hCM : 0 < CM)
    (hbd : ∀ u ∈ U3 L, perronZ γ L u ≤ CM) :
    shannonH γ L ≤ Real.log CM := by
  unfold shannonH
  have hcard_pos : (0 : ℝ) < ((U3 L).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (U3_nonempty_b33 hL)
  have hcard_ne : ((U3 L).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hpt : ∀ u ∈ U3 L, perronZ γ L u * Real.log (perronZ γ L u) ≤ perronZ γ L u * Real.log CM :=
    fun u hu => mul_le_mul_of_nonneg_left
      (Real.log_le_log (perronZ_pos_b33 hL γ hu) (hbd u hu))
      (le_of_lt (perronZ_pos_b33 hL γ hu))
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.sum_mul, perronZ_sum_U3_b33 hL γ] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / ((U3 L).card : ℝ) by positivity)
  have hrew : (1 / ((U3 L).card : ℝ)) * (((U3 L).card : ℝ) * Real.log CM) = Real.log CM := by
    field_simp [hcard_ne]
  linarith

private lemma l2NormSqZ_step_pythagoras_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    l2NormSqZ γ L = l2NormSqZ γ (L - 1) + zShellL2 γ L := by
  unfold l2NormSqZ zShellL2
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b33 (by omega)
  have hcardL : ((U3 L).card : ℝ) = 3 * ((U3 (L - 1)).card : ℝ) := by
    rw [card_U3_eq_b33 (by omega), card_U3_eq_b33 (by omega)]
    have hsub : L - 1 = (L - 1 - 1) + 1 := by omega
    conv_lhs => rw [hsub, pow_succ]
    push_cast; ring
  have hcard_pos : (0 : ℝ) < ((U3 (L - 1)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 (U3_nonempty_b33 (by omega))
  have hcard_ne : ((U3 (L - 1)).card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  -- Group `U3 L` into 3-fibers over `U3 (L - 1)` via `u ↦ u % 3 ^ (L - 1)`!
  have hmaps : ∀ u ∈ U3 L, u % 3 ^ (L - 1) ∈ U3 (L - 1) := by
    intro u hu
    rw [mem_U3_iff_b33] at hu ⊢
    have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b33 (by omega)⟩
    exact ⟨Nat.mod_lt _ (pow_three_pos_b33 _), by rw [Nat.mod_mod_of_dvd u h3d]; exact hu.2⟩
  have hfib_sum : ∀ f : ℕ → ℝ, ∑ u ∈ U3 L, f u =
      ∑ v ∈ U3 (L - 1), (f v + f (v + 3 ^ (L - 1)) + f (v + 2 * 3 ^ (L - 1))) := by
    intro f
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := mem_U3_iff_b33.1 hv
    have h3d : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), pow_three_succ_pred_b33 (by omega)⟩
    have hset : (U3 L).filter (fun u => u % 3 ^ (L - 1) = v) =
        ({v, v + 3 ^ (L - 1), v + 2 * 3 ^ (L - 1)} : Finset ℕ) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hmod⟩
        have hu' := mem_U3_iff_b33.1 hu
        have hq : u / 3 ^ (L - 1) < 3 := by
          have h1 : 3 ^ (L - 1) * (u / 3 ^ (L - 1)) ≤ u := Nat.mul_div_le u _
          nlinarith
        have hdec : u = v + (u / 3 ^ (L - 1)) * 3 ^ (L - 1) := by
          have := Nat.div_add_mod u (3 ^ (L - 1)); rw [hmod] at this; linarith
        generalize u / 3 ^ (L - 1) = q at hq hdec
        have hc : q = 0 ∨ q = 1 ∨ q = 2 := by omega
        rcases hc with rfl | rfl | rfl
        · left; omega
        · right; left; omega
        · right; right; omega
      · have hmem_r : ∀ r < 3, v + r * 3 ^ (L - 1) ∈ U3 L ∧ (v + r * 3 ^ (L - 1)) % 3 ^ (L - 1) = v := by
          intro r hr
          obtain ⟨c, hc⟩ := h3d
          have hm3 : (v + r * 3 ^ (L - 1)) % 3 = v % 3 := by
            rw [hc, show v + r * (3 * c) = v + 3 * (r * c) by ring, Nat.add_mul_mod_self_left]
          exact ⟨mem_U3_iff_b33.2 ⟨by nlinarith, by rw [hm3]; exact hv'.2⟩,
            by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv'.1]⟩
        rintro (rfl | rfl | rfl)
        · simpa using hmem_r 0 (by norm_num)
        · simpa using hmem_r 1 (by norm_num)
        · exact hmem_r 2 (by norm_num)
    rw [hset]
    have hpos := pow_three_pos_b33 (L - 1)
    have h01 : v ∉ ({v + 3 ^ (L - 1), v + 2 * 3 ^ (L - 1)} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have h12 : v + 3 ^ (L - 1) ∉ ({v + 2 * 3 ^ (L - 1)} : Finset ℕ) := by
      simp only [Finset.mem_singleton]; omega
    rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]; ring
  have hsum_eq : ∑ u ∈ U3 L, (perronZ γ L u) ^ 2 =
      3 * (∑ v ∈ U3 (L - 1), (perronZ γ (L - 1) v) ^ 2) +
        ∑ u ∈ U3 L, (perronZ γ L u - perronZ γ (L - 1) (u % 3 ^ (L - 1))) ^ 2 := by
    rw [hfib_sum (fun u => (perronZ γ L u) ^ 2),
      hfib_sum (fun u => (perronZ γ L u - perronZ γ (L - 1) (u % 3 ^ (L - 1))) ^ 2),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv' := mem_U3_iff_b33.1 hv
    have hm0 : v % 3 ^ (L - 1) = v := Nat.mod_eq_of_lt hv'.1
    have hm1 : (v + 3 ^ (L - 1)) % 3 ^ (L - 1) = v := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hv'.1]
    have hm2 : (v + 2 * 3 ^ (L - 1)) % 3 ^ (L - 1) = v := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv'.1]
    rw [hm0, hm1, hm2]
    have hcp := perronZ_coarseProj_b33 hL γ hv
    linear_combination 6 * perronZ γ (L - 1) v * hcp
  rw [hsum_eq, hcardL]
  field_simp [hcard_ne]

private lemma l2NormSqZ_pythagoras_sum_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    l2NormSqZ γ L = l2NormSqZ γ 1 + ∑ m ∈ Finset.Icc (2 : ℕ) L, zShellL2 γ m := by
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        have h1 : Finset.Icc (2 : ℕ) 2 = ({2} : Finset ℕ) := by decide
        rw [h1, Finset.sum_singleton]
        exact l2NormSqZ_step_pythagoras_b33 (by omega) γ
      | succ s =>
        have hsp : Finset.Icc (2 : ℕ) (s + 3) = insert (s + 3) (Finset.Icc (2 : ℕ) (s + 2)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hih := ih (by omega)
        have hstep := l2NormSqZ_step_pythagoras_b33 (L := s + 3) (by omega) γ
        simp only [show s + 3 - 1 = s + 2 by omega] at hstep
        change l2NormSqZ γ (s + 3) = l2NormSqZ γ 1 + ∑ m ∈ Finset.Icc (2 : ℕ) (s + 3), zShellL2 γ m
        change l2NormSqZ γ (s + 2) = l2NormSqZ γ 1 + ∑ m ∈ Finset.Icc (2 : ℕ) (s + 2), zShellL2 γ m at hih
        rw [hsp, Finset.sum_insert (by simp)]
        linarith

/-! #### Exact Pillar 1 ↔ Pillar 3 `L^2` Reconciliation (Stage 633 + Stage 638 ↔ `perronZ γ L`) -/

private lemma w29_eq_w30_t4Map3_b33 (N : ℕ) (x : ZMod (3 ^ N)) :
    WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.t4Map3 N x =
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.t4Map3 N x := rfl

private lemma w29_eq_w30_hP3_b33 (v_min : ℕ) (p : ℝ) :
    ∀ (N : ℕ) (x : ZMod (3 ^ N)),
      WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.hP3 v_min p N x =
        WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.hP3 v_min p N x := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    change WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.liftEP3 v_min p k
        (WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.resolventP3 (1 - p) k
          (WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.hP3 v_min p k)) x =
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.liftEP3 v_min p k
        (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.resolventP3 (1 - p) k
          (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.hP3 v_min p k)) x
    have hfun : WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.hP3 v_min p k =
        WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.hP3 v_min p k :=
      funext ih
    rw [hfun]
    rfl

private lemma w29_eq_w30_shellL2P3_b33 (v_min : ℕ) (p : ℝ) (k : ℕ) :
    WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.shellL2P3 v_min p k =
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 v_min p k := by
  unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.shellL2P3
    WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3
    WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.deltaYP3
    WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [w29_eq_w30_hP3_b33, w29_eq_w30_hP3_b33]
  rfl

private lemma hValQ_three_eq_h3_b33 (γ : ℝ) :
    WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.hValQ 3 γ = h3 γ := by
  unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.hValQ h3 hGen
  norm_num

private lemma pWeightQ_three_eq_one_sub_p0_b33 (γ : ℝ) :
    WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.pWeightQ 3 γ =
      1 - (2 : ℝ) ^ (-γ) / h3 γ := by
  unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.pWeightQ
  rw [hValQ_three_eq_h3_b33, one_sub_p0_eq_b33]
  norm_num; ring

private lemma zmod_val_natCast_lt_b33 {M u : ℕ} (hM : 0 < M) (hu : u < M) :
    ((u : ZMod M)).val = u := by
  have : NeZero M := ⟨ne_of_gt hM⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu]

private lemma perronZP3_eq_perronZ_b33 (γ : ℝ) :
    ∀ (L : ℕ), 1 ≤ L → ∀ u ∈ U3 L,
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3
          (1 - (2 : ℝ) ^ (-γ) / h3 γ) L (u : ZMod (3 ^ L)) =
        perronZ γ L u := by
  have hrec := WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation
  set p := 1 - (2 : ℝ) ^ (-γ) / h3 γ
  have hp_eq : WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.pWeightQ 3 γ = p :=
    pWeightQ_three_eq_one_sub_p0_b33 γ
  have hp0 : 0 < p := sub_pos.2 (p0_lt_one_b33 γ)
  have hp1 : p < 1 := by dsimp only [p]; linarith [p0_pos_b33 γ]
  intro L hL
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      intro u hu
      have hu' := mem_U3_iff_b33.1 hu
      have h12 : u = 1 ∨ u = 2 := by norm_num at hu'; omega
      have hbase := hrec.2.2.1 p hp0 hp1
      have hsame : ∀ x : ZMod (3 ^ 1),
          WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3 p 1 x =
          WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3 p 1 x := fun x => by
        unfold WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3
          WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3
        rw [w29_eq_w30_hP3_b33]
      have hh := ne_of_gt (h3_pos_b33 γ)
      have hden1 : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b33 γ))
      have hden2 : 2 - p ≠ 0 := by linarith
      rcases h12 with rfl | rfl
      · rw [hsame, Nat.cast_one, hbase.1]
        simp only [perronZ, show (1 : ℕ) % 3 = 1 by decide, ↓reduceIte]
        have hden3 : 2 - p = ((2 : ℝ) ^ (-γ) + h3 γ) / h3 γ := by
          dsimp only [p]; field_simp [hh]; ring
        have h1mp : 1 - p = (2 : ℝ) ^ (-γ) / h3 γ := by dsimp only [p]; ring
        rw [hden3, h1mp]; field_simp [hh, hden1]
      · rw [hsame, show ((2 : ℕ) : ZMod (3 ^ 1)) = (2 : ZMod (3 ^ 1)) by norm_num, hbase.2.1]
        simp only [perronZ, show ¬ ((2 : ℕ) % 3 = 1) by decide, ↓reduceIte]
        have hden3 : 2 - p = ((2 : ℝ) ^ (-γ) + h3 γ) / h3 γ := by
          dsimp only [p]; field_simp [hh]; ring
        rw [hden3]; field_simp [hh, hden1]
    | succ M =>
      have hih := ih (by omega)
      -- Both `perronZP3` and `perronZ` satisfy the identical unique linear equation `(I - p0 D_{M+2}) g = b` on `U3 (M+2)`!
      set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
      let δ : ℕ → ℝ := fun u =>
        WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3 p (M + 2) (u : ZMod (3 ^ (M + 2))) -
          perronZ γ (M + 2) u
      have hδ_step : ∀ u ∈ U3 (M + 2), δ u = p0 * δ (dbl3 (M + 2) u) := by
        intro u hu
        have hu' := mem_U3_iff_b33.1 hu
        have : NeZero (3 ^ (M + 2)) := ⟨ne_of_gt (pow_three_pos_b33 (M + 2))⟩
        have huz : (u : ZMod (3 ^ (M + 2))) ∈
            WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.activeUnitSet3 (M + 2) := by
          unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.activeUnitSet3
            WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.unitSetQ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [zmod_val_natCast_lt_b33 (pow_three_pos_b33 (M + 2)) hu'.1]
          exact hu'.2
        have heig1 := hrec.2.2.2.2.1 γ M (u : ZMod (3 ^ (M + 2))) huz
        rw [hValQ_three_eq_h3_b33, hp_eq] at heig1
        have hsame : ∀ x : ZMod (3 ^ (M + 2)),
            WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3 p (M + 2) x =
            WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3 p (M + 2) x := fun x => by
          unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3
            WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3
          rw [w29_eq_w30_hP3_b33]
        have hdbl_cast : ((dbl3 (M + 2) u : ℕ) : ZMod (3 ^ (M + 2))) = (2 : ZMod (3 ^ (M + 2))) * (u : ZMod (3 ^ (M + 2))) := by
          unfold dbl3; rw [ZMod.natCast_mod, Nat.cast_mul]; norm_num
        have hval_u : ((u : ZMod (3 ^ (M + 2)))).val = u := zmod_val_natCast_lt_b33 (pow_three_pos_b33 (M + 2)) hu'.1
        have havg_eq : ∀ x : ZMod (3 ^ (M + 1)),
            WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.avgFiber3 (M + 1)
              (WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3 p (M + 2)) x =
            WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3 p (M + 1) x := by
          intro x
          have hm := (hrec.2.1 1 p hp0 hp1 (M + 1)).1 x
          unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.avgFiber3 at hm ⊢
          unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3
          rw [← Finset.mul_sum]; linarith
        have heig2 := perronZ_eigen_b33 (by omega : 2 ≤ M + 2) γ hu
        rw [hval_u, ← hdbl_cast, havg_eq] at heig1
        have hh := ne_of_gt (h3_pos_b33 γ)
        dsimp only [δ]
        rw [← hsame (u : ZMod (3 ^ (M + 2))), ← hsame (dbl3 (M + 2) u : ZMod (3 ^ (M + 2)))]
        split_ifs at heig1 heig2 with hact
        · have huA : u ∈ Act3 (M + 2) := mem_Act3_iff_b33.2 ⟨hu'.1, hact⟩
          have hobU := oddBase3_mem_U3_b33 (by omega : 2 ≤ M + 2) huA
          have hsub_L : M + 2 - 1 = M + 1 := by omega
          have hob_cast : ((((dbl3 (M + 2) u : ℕ) : ZMod (3 ^ (M + 2))) - 1).val / 3 : ℕ) =
              ((oddBase3 (M + 2) u : ℕ) : ZMod (3 ^ (M + 1))) := by
            rw [hdbl_cast]
            have h3L : 3 ^ (M + 2) = 3 * 3 ^ (M + 1) := by rw [pow_succ]; ring
            have h2u_ne : 2 * u ≥ 1 := by omega
            have hval_sub : ((2 : ZMod (3 ^ (M + 2))) * (u : ZMod (3 ^ (M + 2))) - 1).val = (2 * u - 1) % 3 ^ (M + 2) := by
              have h1 : (2 : ZMod (3 ^ (M + 2))) * (u : ZMod (3 ^ (M + 2))) - 1 = (((2 * u - 1 : ℕ) : ZMod (3 ^ (M + 2)))) := by
                rw [Nat.cast_sub h2u_ne, Nat.cast_mul]; norm_num
              rw [h1, ZMod.val_natCast]
            rw [hval_sub]
            unfold oddBase3
            rw [hsub_L, ZMod.natCast_mod]
            have hdiv_mod : ((2 * u - 1) % 3 ^ (M + 2)) / 3 % 3 ^ (M + 1) = ((2 * u - 1) / 3) % 3 ^ (M + 1) := by
              have h1 : (2 * u - 1) % (3 * 3 ^ (M + 1)) / 3 = ((2 * u - 1) / 3) % 3 ^ (M + 1) := by
                set N := 3 ^ (M + 1)
                have hN : 0 < N := pow_three_pos_b33 (M + 1)
                have hdiv := Nat.div_add_mod (2 * u - 1) (3 * N)
                have hlt := Nat.mod_lt (2 * u - 1) (by positivity : 0 < 3 * N)
                have hq_eq : (2 * u - 1) / 3 = N * ((2 * u - 1) / (3 * N)) + ((2 * u - 1) % (3 * N)) / 3 := by
                  have hmul_assoc : 3 * (N * ((2 * u - 1) / (3 * N))) = 3 * N * ((2 * u - 1) / (3 * N)) := by ring
                  have hrew : 2 * u - 1 = ((2 * u - 1) % (3 * N)) + 3 * (N * ((2 * u - 1) / (3 * N))) := by
                    rw [hmul_assoc, add_comm, hdiv]
                  conv_lhs => rw [hrew]
                  rw [Nat.add_mul_div_left _ _ (by norm_num), add_comm]
                have hr_lt : ((2 * u - 1) % (3 * N)) / 3 < N := Nat.div_lt_of_lt_mul hlt
                rw [hq_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr_lt]
              rw [h3L, h1, Nat.mod_eq_of_lt (Nat.mod_lt _ (pow_three_pos_b33 _))]
            rw [← ZMod.natCast_mod, hdiv_mod, ZMod.natCast_mod]
          rw [hob_cast] at heig1
          have hih_ob : WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3
                p (M + 1) ((oddBase3 (M + 2) u : ℕ) : ZMod (3 ^ (M + 1))) =
              perronZ γ (M + 1) (oddBase3 (M + 2) u) := by
            have h := hih (oddBase3 (M + 2) u) (by rwa [hsub_L] at hobU)
            unfold WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3 at h
            unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3
            rwa [w29_eq_w30_hP3_b33]
          rw [hih_ob] at heig1
          rw [hsub_L] at heig2
          have heig1' : WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3 p (M + 2) (u : ZMod (3 ^ (M + 2))) -
              p0 * WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3 p (M + 2) (dbl3 (M + 2) u : ZMod (3 ^ (M + 2))) =
              (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (M + 1) (oddBase3 (M + 2) u) := by
            dsimp only [p0]; field_simp [hh]; linarith
          linarith
        · have heig1' : WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3 p (M + 2) (u : ZMod (3 ^ (M + 2))) -
              p0 * WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.perronZP3 p (M + 2) (dbl3 (M + 2) u : ZMod (3 ^ (M + 2))) = 0 := by
            dsimp only [p0]; field_simp [hh]; linarith
          linarith
      intro u hu
      have hiter : ∀ n : ℕ, δ u = p0 ^ n * δ ((dbl3 (M + 2))^[n] u) := by
        intro n; induction n with
        | zero => simp
        | succ r ihr =>
          rw [ihr, pow_succ, Function.iterate_succ_apply',
            hδ_step _ (dbl3_iterate_mem_U3_b33 (by omega) hu r)]; ring
      have hP := hiter (2 * 3 ^ (M + 2 - 1))
      rw [dbl3_iterate_period_b33 (by omega) hu] at hP
      have hden_ne : 1 - p0 ^ (2 * 3 ^ (M + 2 - 1)) ≠ 0 :=
        ne_of_gt (sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b33 γ)) (p0_lt_one_b33 γ) (by positivity)))
      have hδ0 : δ u = 0 := (mul_eq_zero.1 (show (1 - p0 ^ (2 * 3 ^ (M + 2 - 1))) * δ u = 0 by linarith)).resolve_left hden_ne
      exact sub_eq_zero.1 hδ0

private lemma l2NormSqZ_eq_two_thirds_shellL2P3_sum_b33 (γ : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    l2NormSqZ γ L = (2 / 3 : ℝ) * (1 + ∑ k ∈ Finset.range L,
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3
        1 (1 - (2 : ℝ) ^ (-γ) / h3 γ) k) := by
  set p := 1 - (2 : ℝ) ^ (-γ) / h3 γ
  have hp0 : 0 < p := sub_pos.2 (p0_lt_one_b33 γ)
  have hp1 : p < 1 := by dsimp only [p]; linarith [p0_pos_b33 γ]
  have hanova := (WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.exact_p_deformed_syracuse_martingale_perron_and_ma1_reconciliation.2.1
    1 p hp0 hp1 L).2.2
  have hsum_shells : ∑ k ∈ Finset.range L,
        WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.shellL2P3 1 p k =
      ∑ k ∈ Finset.range L,
        WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k :=
    Finset.sum_congr rfl fun k _ => w29_eq_w30_shellL2P3_b33 1 p k
  rw [hsum_shells] at hanova
  -- Show `(3 ^ L)⁻¹ * ∑ x : ZMod (3^L), hP3 1 p L x ^ 2 = (3 / 2) * l2NormSqZ γ L`!
  have hmul3_zero : ∀ x : ZMod (3 ^ L), x.val % 3 = 0 →
      WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.hP3 1 p L x = 0 := by
    intro x hx0
    cases L with
    | zero => omega
    | succ r =>
      change WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.liftEP3 1 p r _ x = 0
      unfold WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.liftEP3
      simp only [hx0, ↓reduceIte]
  have hsum_split : ∑ x : ZMod (3 ^ L),
        (WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.hP3 1 p L x) ^ 2 =
      (9 / 4 : ℝ) * ∑ u ∈ U3 L, (perronZ γ L u) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod (3 ^ L) => x.val % 3 ≠ 0)]
    have hzero : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ L) => ¬ x.val % 3 ≠ 0),
        (WallOnePDeformedT4ResolventAllQPhaseLawPerronReconciliationAndAllGammaSandwich.hP3 1 p L x) ^ 2 = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hx0 : x.val % 3 = 0 := by have := (Finset.mem_filter.1 hx).2; omega
        rw [hmul3_zero x hx0]; ring
    rw [hzero, add_zero, Finset.mul_sum]
    have : NeZero (3 ^ L) := ⟨ne_of_gt (pow_three_pos_b33 L)⟩
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_U3_iff_b33]
      exact ⟨x.val_lt, (Finset.mem_filter.1 hx).2⟩
    · intro a _ b _ hab; exact ZMod.val_injective (3 ^ L) hab
    · intro u hu
      have hu' := mem_U3_iff_b33.1 hu
      refine ⟨(u : ZMod (3 ^ L)), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        zmod_val_natCast_lt_b33 (pow_three_pos_b33 L) hu'.1⟩
      rw [zmod_val_natCast_lt_b33 (pow_three_pos_b33 L) hu'.1]; exact hu'.2
    · intro x hx
      have hxU : x.val ∈ U3 L := mem_U3_iff_b33.2 ⟨x.val_lt, (Finset.mem_filter.1 hx).2⟩
      have hpeq := perronZP3_eq_perronZ_b33 γ L hL x.val hxU
      rw [ZMod.natCast_zmod_val] at hpeq
      unfold WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3 at hpeq
      rw [← w29_eq_w30_hP3_b33] at hpeq
      rw [← hpeq]; ring
  rw [hsum_split] at hanova
  unfold l2NormSqZ
  have hcard : ((U3 L).card : ℝ) = (2 / 3 : ℝ) * (3 ^ L : ℝ) := by
    rw [card_U3_eq_b33 hL]
    have h3L : (3 ^ L : ℝ) = 3 * (3 ^ (L - 1) : ℝ) := by
      exact_mod_cast pow_three_succ_pred_b33 hL
    rw [h3L]; push_cast; ring
  have h3pos : (3 ^ L : ℝ) ≠ 0 := by positivity
  rw [hcard]
  have hrel : (1 / ((2 / 3 : ℝ) * (3 ^ L : ℝ))) * ∑ u ∈ U3 L, (perronZ γ L u) ^ 2 =
      (2 / 3 : ℝ) * ((3 ^ L : ℝ)⁻¹ * ((9 / 4 : ℝ) * ∑ u ∈ U3 L, (perronZ γ L u) ^ 2)) := by
    field_simp [h3pos]; ring
  rw [hrel, hanova]

/-! #### Exact `1`-Line Bloch Contraction Algebraic Factorization (`[MG3]` + Stage 638) -/

private lemma q_eq_inv_one_add_three_rpow_b33 (γ : ℝ) :
    (2 : ℝ) ^ (-γ) / h3 γ = 1 / (1 + (3 : ℝ) ^ (γ - 1)) := by
  have hh := ne_of_gt (h3_pos_b33 γ)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := by positivity
  have h2ne : (2 : ℝ) ^ (-γ) ≠ 0 := ne_of_gt h2pos
  have h3pow : ((3 : ℝ) / 2) ^ γ / 3 = (2 : ℝ) ^ (-γ) * (3 : ℝ) ^ (γ - 1) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
      Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    ring
  have hdef : h3 γ = (2 : ℝ) ^ (-γ) * (1 + (3 : ℝ) ^ (γ - 1)) := by
    have h1 : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
    rw [h1, h3pow]; ring
  have hden : 1 + (3 : ℝ) ^ (γ - 1) ≠ 0 := ne_of_gt (by positivity)
  rw [hdef]; field_simp [h2ne, hden]

private lemma bloch_factor_algebraic_eq_b33 {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
      ((1 + q ^ 4) * (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) + (1 + 2 * c * q ^ 5 + q ^ 10)) =
    3 * (1 + q ^ 6 + 2 * c * q ^ 3) / ((1 + q) ^ 2 * (1 + q ^ 2 + q ^ 4)) := by
  have h1q : 1 - q ≠ 0 := ne_of_gt (by linarith)
  have h1q6 : 1 - q ^ 6 ≠ 0 := ne_of_gt (sub_pos.2 (pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)))
  have h1pq : 1 + q ≠ 0 := ne_of_gt (by linarith)
  have hcyc : 1 + q ^ 2 + q ^ 4 ≠ 0 := ne_of_gt (by positivity)
  have hfac : 1 - q ^ 6 = (1 - q) * (1 + q) * (1 + q ^ 2 + q ^ 4) := by ring
  rw [hfac]
  field_simp [h1q, h1pq, hcyc]; ring

private lemma bloch_factor_lt_one_iff_b33 {q c : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    (3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
      ((1 + q ^ 4) * (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) + (1 + 2 * c * q ^ 5 + q ^ 10)) < 1 ↔
    3 * c * q ^ 3 < q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 - 1 - q ^ 6 := by
  rw [bloch_factor_algebraic_eq_b33 hq0 hq1]
  have hden : 0 < (1 + q) ^ 2 * (1 + q ^ 2 + q ^ 4) := by positivity
  rw [div_lt_one hden]
  have hid : (1 + q) ^ 2 * (1 + q ^ 2 + q ^ 4) - 3 * (1 + q ^ 6 + 2 * c * q ^ 3) =
      2 * ((q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 - 1 - q ^ 6) - 3 * c * q ^ 3) := by ring
  constructor <;> intro h <;> linarith

private lemma bloch_poly_pos_of_lower_b33 {q c q0 : ℝ} (hq0_ge : 1 / 2 ≤ q0) (hq_ge : q0 ≤ q)
    (hq_le : q ≤ 3 / 4) (_hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 3)
    (h0 : 3 * c * q0 ^ 3 < q0 + q0 ^ 2 + q0 ^ 3 + q0 ^ 4 + q0 ^ 5 - 1 - q0 ^ 6) :
    3 * c * q ^ 3 < q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 - 1 - q ^ 6 := by
  let g : ℝ → ℝ := fun x => x + x ^ 2 + (1 - 3 * c) * x ^ 3 + x ^ 4 + x ^ 5 - 1 - x ^ 6
  have hderiv : ∀ x : ℝ, HasDerivAt g
      (1 + 2 * x + 3 * (1 - 3 * c) * x ^ 2 + 4 * x ^ 3 + 5 * x ^ 4 - 6 * x ^ 5) x := by
    intro x
    have h1 := hasDerivAt_id x
    have h2 := hasDerivAt_pow 2 x
    have h3 := (hasDerivAt_pow 3 x).const_mul (1 - 3 * c)
    have h4 := hasDerivAt_pow 4 x
    have h5 := hasDerivAt_pow 5 x
    have h6 := hasDerivAt_pow 6 x
    have htot := (((((h1.add h2).add h3).add h4).add h5).sub (hasDerivAt_const x (1 : ℝ))).sub h6
    have hfun : ((((((id + fun y : ℝ => y ^ 2) + fun y => (1 - 3 * c) * y ^ 3) + fun y => y ^ 4) +
        fun y => y ^ 5) - fun _ => (1 : ℝ)) - fun y => y ^ 6) = g := by
      funext y; simp only [Pi.add_apply, Pi.sub_apply, id_eq, g]
    rw [hfun] at htot
    convert htot using 1
    push_cast; ring
  have hd_pos : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 3 / 4 →
      0 < 1 + 2 * x + 3 * (1 - 3 * c) * x ^ 2 + 4 * x ^ 3 + 5 * x ^ 4 - 6 * x ^ 5 := by
    intro x hx1 hx2
    have hx5 : x ^ 5 ≤ (3 / 4 : ℝ) ^ 5 := pow_le_pow_left₀ (by linarith) hx2 5
    have hx2_nn : 0 ≤ 3 * (1 - 3 * c) * x ^ 2 := mul_nonneg (by linarith) (sq_nonneg x)
    have hx3_nn : 0 ≤ x ^ 3 := pow_nonneg (by linarith) 3
    have hx4_nn : 0 ≤ x ^ 4 := pow_nonneg (by linarith) 4
    norm_num at hx5
    linarith
  have hg_ge : g q0 ≤ g q := by
    rcases eq_or_lt_of_le hq_ge with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn g (Set.Icc q0 q) := fun x _ => (hderiv x).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g
        (fun x => 1 + 2 * x + 3 * (1 - 3 * c) * x ^ 2 + 4 * x ^ 3 + 5 * x ^ 4 - 6 * x ^ 5)
        hlt hcont (fun x _ => hderiv x)
      rw [eq_div_iff (by linarith)] at hslope
      have hpos := hd_pos ξ (by linarith [hξ.1]) (by linarith [hξ.2])
      have hmul : 0 < (1 + 2 * ξ + 3 * (1 - 3 * c) * ξ ^ 2 + 4 * ξ ^ 3 + 5 * ξ ^ 4 - 6 * ξ ^ 5) * (q - q0) :=
        mul_pos hpos (by linarith)
      linarith
  have hg0 : 0 < g q0 := by dsimp only [g]; linarith
  have hgq : 0 < g q := lt_of_lt_of_le hg0 hg_ge
  dsimp only [g] at hgq; linarith

private lemma rpow_three_neg_frac_lt_b33 {a b : ℕ} (hb : 0 < b) {num den : ℕ}
    (hnum : 0 < num) (hden : 0 < den) (hpow : den ^ b < num ^ b * 3 ^ a) :
    (3 : ℝ) ^ (-((a : ℝ) / (b : ℝ))) < (num : ℝ) / (den : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hnum_pos : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), inv_eq_one_div,
    div_lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _) hden_pos, one_mul]
  -- Goal: `(den : ℝ) < (num : ℝ) * 3 ^ (a / b)` ⇔ `den ^ b < num ^ b * 3 ^ a`!
  have hlt_r : ((den : ℝ)) ^ b < ((num : ℝ) * (3 : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ b := by
    rw [mul_pow, ← Real.rpow_natCast ((3 : ℝ) ^ ((a : ℝ) / (b : ℝ))) b,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), div_mul_cancel₀ _ (ne_of_gt hb_pos),
      Real.rpow_natCast]
    exact_mod_cast hpow
  by_contra hge
  have hle : ((num : ℝ) * (3 : ℝ) ^ ((a : ℝ) / (b : ℝ))) ^ b ≤ ((den : ℝ)) ^ b :=
    pow_le_pow_left₀ (by positivity) (not_lt.1 hge) b
  linarith

private lemma q_ge_lower_on_interval_b33 {γ γmax q0 : ℝ} (hγ : γ ≤ γmax)
    (h3lt : (3 : ℝ) ^ (γmax - 1) < (1 - q0) / q0) (hq0 : 0 < q0) :
    q0 < (2 : ℝ) ^ (-γ) / h3 γ := by
  rw [q_eq_inv_one_add_three_rpow_b33]
  have hmono : (3 : ℝ) ^ (γ - 1) ≤ (3 : ℝ) ^ (γmax - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hlt : (3 : ℝ) ^ (γ - 1) < (1 - q0) / q0 := lt_of_le_of_lt hmono h3lt
  have hden : 0 < 1 + (3 : ℝ) ^ (γ - 1) := by positivity
  rw [lt_div_iff₀ hden]
  have hmul := (lt_div_iff₀ hq0).1 hlt
  linarith

/-- **`§3` (THE ONE-HYPOTHESIS PURE-ENTROPY ZERO-TABLE GLOBAL DESCENT KNOCKOUT — Stripping
Stage 639 to Literally ONE Hypothesis `∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH`! — + `L^2` / `L^∞` /
Wavelet-Shell / Pillar 1 ↔ Pillar 3 Stage 638 `3`-Step Bloch Bridges)**:
1. **ONE-HYPOTHESIS PURE-ENTROPY ZERO-TABLE KNOCKOUT (`∀ γ ∈ [0, 1)`)**:
   Bounded Shannon entropy `∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH` ALONE (ZERO `π_B`/`φ` hypotheses,
   ZERO `S_max`, ZERO `L * fwdKL → 0`, ZERO Foster–Lyapunov, ZERO finite tables!) unconditionally
   forces Stage 618's exponential `L^q` blowup `kappaQ k q p → +∞`!
2. **Direct `L^2`, `L^∞`, and Wavelet-Shell Bridges into the One-Hypothesis Knockout**:
   - Exact Pythagorean shell identity `l2NormSqZ γ L = l2NormSqZ γ 1 + ∑_{m=2}^L zShellL2 γ m`;
   - Universal bounds `shannonH γ L ≤ l2NormSqZ γ L - 1` and `perronZ ≤ CM ⇒ shannonH ≤ log CM`;
   - `L^2`-boundedness, `L^∞`-boundedness, wavelet-shell summability, AND asymptotic shell
     contraction (`∃ ρ < 1, ∃ L₀, ∀ m ≥ L₀, zShellL2 γ (m + 1) ≤ ρ * zShellL2 γ m`) EACH
     unconditionally force `kappaQ k q p → +∞`!
3. **EXACT Pillar 1 ↔ Pillar 3 `L^2` Reconciliation & `[MG3]` / Stage 638 `3`-Step Bloch Zero-Table
   Knockout (`∀ γ ∈ [0, 94/100]`, `+0.10` ABOVE KL `0.84`!)**:
   - Pointwise identity `WallOneT4...perronZP3 (1 - 2^(-γ)/h3 γ) L (u : ZMod (3^L)) = perronZ γ L u`
     and exact ANOVA identity `l2NormSqZ γ L = (2 / 3) * (1 + ∑_{k < L} shellL2P3 1 p k)`;
   - Exact `1`-line Bloch factorization
     `bloch_R(q, c) < 1 ⇔ 3 c q^3 < q + q^2 + q^3 + q^4 + q^5 - 1 - q^6`;
   - For EVERY `γ ∈ [0, 94/100]` (`c ≤ 0`), EVERY `γ ∈ [0, 9/10]` (`c ≤ 1/10`, `52×` above `[MG3]`'s `c_14`),
     and EVERY `γ ∈ [0, 17/20]` (`c ≤ 1/5`, `402×` above `[MG3]`'s `c_14`), Stage 638's `3`-step Bloch
     `T_4`-correlation bound ALONE unconditionally forces `l2NormSqZ γ L ≤ C2`, `shannonH γ L ≤ CH`,
     AND `kappaQ k q p → +∞`! -/
theorem one_hypothesis_pure_entropy_zero_table_knockout_and_l2_wavelet_bloch_bridges :
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      (∃ CH : ℝ, ∀ L : ℕ, 2 ≤ L → shannonH γ L ≤ CH) →
      ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) ∧
    ((∀ (L : ℕ) (γ : ℝ), 1 ≤ L → shannonH γ L ≤ l2NormSqZ γ L - 1) ∧
      (∀ (L : ℕ) (γ CM : ℝ), 1 ≤ L → 0 < CM → (∀ u ∈ U3 L, perronZ γ L u ≤ CM) →
        shannonH γ L ≤ Real.log CM) ∧
      (∀ (L : ℕ) (γ : ℝ), 2 ≤ L →
        l2NormSqZ γ L = l2NormSqZ γ 1 + ∑ m ∈ Finset.Icc (2 : ℕ) L, zShellL2 γ m) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
        ((∃ C2 : ℝ, ∀ L : ℕ, 2 ≤ L → l2NormSqZ γ L ≤ C2) ∨
         (∃ CM : ℝ, 0 < CM ∧ ∀ L : ℕ, 2 ≤ L → ∀ u ∈ U3 L, perronZ γ L u ≤ CM) ∨
         (∃ CW : ℝ, ∀ L : ℕ, 2 ≤ L → ∑ m ∈ Finset.Icc (2 : ℕ) L, zShellL2 γ m ≤ CW) ∨
         (∃ ρ : ℝ, ρ < 1 ∧ ∃ L0 : ℕ, 2 ≤ L0 ∧ ∀ m : ℕ, L0 ≤ m → zShellL2 γ (m + 1) ≤ ρ * zShellL2 γ m)) →
        ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    ((∀ (γ : ℝ) (L : ℕ), 1 ≤ L →
        (∀ u ∈ U3 L,
          WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.perronZP3
              (1 - (2 : ℝ) ^ (-γ) / h3 γ) L (u : ZMod (3 ^ L)) = perronZ γ L u) ∧
        l2NormSqZ γ L = (2 / 3 : ℝ) * (1 + ∑ k ∈ Finset.range L,
          WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3
            1 (1 - (2 : ℝ) ^ (-γ) / h3 γ) k)) ∧
      (∀ (q c : ℝ), 0 < q → q < 1 →
        ((3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
          ((1 + q ^ 4) * (q ^ 2 + 2 * c * q ^ 3 + q ^ 4) + (1 + 2 * c * q ^ 5 + q ^ 10)) < 1 ↔
        3 * c * q ^ 3 < q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 - 1 - q ^ 6)) ∧
      (∀ (γ c : ℝ), 0 ≤ γ →
        ((γ ≤ 94 / 100 ∧ c ≤ 0) ∨ (γ ≤ 9 / 10 ∧ c ≤ 1 / 10) ∨ (γ ≤ 17 / 20 ∧ c ≤ 1 / 5)) →
        (∃ k0 : ℕ, 1 ≤ k0 ∧ ∀ k : ℕ, k0 ≤ k →
          let p := 1 - (2 : ℝ) ^ (-γ) / h3 γ
          let f := WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3 1 p k
          let S1 := WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.stratumSet3 (k + 1) 1
          let S2 := WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.stratumSet3 (k + 1) 2
          ∑ x ∈ S1, f x * f (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.t4Map3 (k + 1) x) ≤
            c * Real.sqrt (∑ x ∈ S1, f x ^ 2) * Real.sqrt (∑ x ∈ S2, f x ^ 2) ∧
          ∑ x ∈ S2, f x * f (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.t4Iter3 (k + 1) 2 x) ≤
            c * Real.sqrt (∑ x ∈ S1, f x ^ 2) * Real.sqrt (∑ x ∈ S2, f x ^ 2)) →
        (∃ C2 : ℝ, ∀ L : ℕ, 2 ≤ L → l2NormSqZ γ L ≤ C2) ∧
        (∃ CH : ℝ, ∀ L : ℕ, 2 ≤ L → shannonH γ L ≤ CH) ∧
        (∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p))) := by
  have hone : ∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      (∃ CH : ℝ, ∀ L : ℕ, 2 ≤ L → shannonH γ L ≤ CH) →
      ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p := by
    intro γ hγ0 hγ1 hH
    refine zero_lyapunov_Smax_wavelet_bounds_bretagnolle_huber_overlap_and_entropy_knockout_bridge.2.2.2.2
      γ hγ0 hγ1 hH ?_
    intro L hL
    obtain ⟨πB, hpos, hsum, hstat, _, _, ⟨φ, hφ⟩⟩ :=
      (unconditional_pb_excursion_factorization_strictly_positive_stationary_and_exact_poisson L hL γ).2.2
    exact ⟨πB, φ, fun u hu => le_of_lt (hpos u hu), hsum, hstat, fun u hu => le_of_eq (hφ u hu)⟩
  refine ⟨hone, ⟨fun L γ hL => shannonH_le_l2NormSqZ_sub_one_b33 hL γ,
      fun L γ CM hL hCM hbd => shannonH_le_log_sup_b33 hL γ hCM hbd,
      fun L γ hL => l2NormSqZ_pythagoras_sum_b33 hL γ, ?_⟩,
    ⟨fun γ L hL => ⟨fun u hu => perronZP3_eq_perronZ_b33 γ L hL u hu,
        l2NormSqZ_eq_two_thirds_shellL2P3_sum_b33 γ hL⟩,
     fun q c hq0 hq1 => bloch_factor_lt_one_iff_b33 hq0 hq1, ?_⟩⟩
  · -- Part 2d: `L^2` / `L^∞` / wavelet-shell summability / contraction → `shannonH ≤ CH` → `kappaQ → +∞`!
    intro γ hγ0 hγ1 hor
    apply hone γ hγ0 hγ1
    rcases hor with ⟨C2, hC2⟩ | ⟨CM, hCM, hbd⟩ | ⟨CW, hCW⟩ | ⟨ρ, hρ1, L0, hL0, hcontr⟩
    · exact ⟨C2 - 1, fun L hL => le_trans (shannonH_le_l2NormSqZ_sub_one_b33 (by omega) γ) (by linarith [hC2 L hL])⟩
    · exact ⟨Real.log CM, fun L hL => shannonH_le_log_sup_b33 (by omega) γ hCM (hbd L hL)⟩
    · refine ⟨l2NormSqZ γ 1 + CW - 1, fun L hL => ?_⟩
      have h1 := shannonH_le_l2NormSqZ_sub_one_b33 (L := L) (by omega) γ
      rw [l2NormSqZ_pythagoras_sum_b33 hL γ] at h1
      linarith [hCW L hL]
    · -- Geometric tail bound on `zShellL2 γ m` (`m ≥ L0`)!
      have hsh_nn : ∀ m : ℕ, 0 ≤ zShellL2 γ m := fun m => by
        unfold zShellL2
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      set ρ' := max ρ 0
      have hρ'0 : 0 ≤ ρ' := le_max_right _ _
      have hρ'1 : ρ' < 1 := max_lt hρ1 zero_lt_one
      have hgeom_step : ∀ m : ℕ, L0 ≤ m → zShellL2 γ (m + 1) ≤ ρ' * zShellL2 γ m := fun m hm =>
        le_trans (hcontr m hm) (mul_le_mul_of_nonneg_right (le_max_left _ _) (hsh_nn m))
      have hgeom_pow : ∀ d : ℕ, zShellL2 γ (L0 + d) ≤ ρ' ^ d * zShellL2 γ L0 := by
        intro d; induction d with
        | zero => simp
        | succ s ih =>
          have h1 := hgeom_step (L0 + s) (by omega)
          have h2 := mul_le_mul_of_nonneg_left ih hρ'0
          have hadd : L0 + (s + 1) = L0 + s + 1 := by omega
          rw [hadd, pow_succ']; linarith
      set B0 := ∑ m ∈ Finset.Icc (2 : ℕ) L0, zShellL2 γ m
      set Btail := zShellL2 γ L0 / (1 - ρ')
      refine ⟨l2NormSqZ γ 1 + (B0 + Btail) - 1, fun L hL => ?_⟩
      have hsum_le : ∑ m ∈ Finset.Icc (2 : ℕ) L, zShellL2 γ m ≤ B0 + Btail := by
        by_cases hle : L ≤ L0
        · have hsub : Finset.Icc (2 : ℕ) L ⊆ Finset.Icc (2 : ℕ) L0 :=
            fun x hx => Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hx).1, le_trans (Finset.mem_Icc.1 hx).2 hle⟩
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hsh_nn x)
          have hBtail_nn : 0 ≤ Btail := div_nonneg (hsh_nn L0) (by linarith)
          linarith
        · have hsplit : Finset.Icc (2 : ℕ) L = Finset.Icc (2 : ℕ) L0 ∪ Finset.Icc (L0 + 1) L := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc (2 : ℕ) L0) (Finset.Icc (L0 + 1) L) :=
            Finset.disjoint_left.2 fun x hx1 hx2 => by simp only [Finset.mem_Icc] at hx1 hx2; omega
          rw [hsplit, Finset.sum_union hdisj]
          have htail : ∑ m ∈ Finset.Icc (L0 + 1) L, zShellL2 γ m ≤ Btail := by
            have hbij : ∑ m ∈ Finset.Icc (L0 + 1) L, zShellL2 γ m =
                ∑ d ∈ Finset.range (L - L0), zShellL2 γ (L0 + (d + 1)) := by
              refine Finset.sum_bij (fun m _ => m - (L0 + 1)) ?_ ?_ ?_ ?_
              · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
              · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
              · intro d hd; simp only [Finset.mem_range] at hd
                refine ⟨L0 + (d + 1), Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
              · intro m hm; simp only [Finset.mem_Icc] at hm; congr 1; omega
            rw [hbij]
            have h1 : ∑ d ∈ Finset.range (L - L0), zShellL2 γ (L0 + (d + 1)) ≤
                ∑ d ∈ Finset.range (L - L0), ρ' ^ d * zShellL2 γ L0 :=
              Finset.sum_le_sum fun d _ => by
                have hle_d := hgeom_pow (d + 1)
                have hρ_le : ρ' ^ (d + 1) ≤ ρ' ^ d := by
                  rw [pow_succ]; nlinarith [pow_nonneg hρ'0 d]
                exact le_trans hle_d (mul_le_mul_of_nonneg_right hρ_le (hsh_nn L0))
            rw [← Finset.sum_mul] at h1
            have hgeom : ∑ d ∈ Finset.range (L - L0), ρ' ^ d ≤ 1 / (1 - ρ') := by
              have hgs := geom_sum_eq (ne_of_lt hρ'1) (L - L0)
              have hden : 0 < 1 - ρ' := sub_pos.2 hρ'1
              rw [hgs]
              have hrew : (ρ' ^ (L - L0) - 1) / (ρ' - 1) = (1 - ρ' ^ (L - L0)) / (1 - ρ') := by
                field_simp [ne_of_lt (by linarith : ρ' - 1 < 0), ne_of_gt hden]; ring
              rw [hrew]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ'0 (L - L0)]) (le_of_lt hden)
            have h2 := mul_le_mul_of_nonneg_right hgeom (hsh_nn L0)
            have h3 : (1 / (1 - ρ')) * zShellL2 γ L0 = Btail := by unfold Btail; ring
            linarith
          linarith
      have h1 := shannonH_le_l2NormSqZ_sub_one_b33 (L := L) (by omega) γ
      rw [l2NormSqZ_pythagoras_sum_b33 hL γ] at h1
      linarith
  · -- Part 3c: Stage 638 `3`-step Bloch correlation → `l2NormSqZ ≤ C2` → `shannonH ≤ CH` → `kappaQ → +∞`!
    intro γ c hγ0 hcase ⟨k0, hk0, hcorr⟩
    set q := (2 : ℝ) ^ (-γ) / h3 γ
    set p := 1 - q
    have hq0 : 0 < q := p0_pos_b33 γ
    have hq1 : q < 1 := p0_lt_one_b33 γ
    have hp0 : 0 < p := sub_pos.2 hq1
    have hp1 : p < 1 := by dsimp only [p]; linarith
    have hq_le34 : q ≤ 3 / 4 := by
      dsimp only [q]
      rw [q_eq_inv_one_add_three_rpow_b33]
      have h3ge : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (γ - 1) := by
        calc (1 / 3 : ℝ) = (3 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
          _ ≤ (3 : ℝ) ^ (γ - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hden : 0 < 1 + (3 : ℝ) ^ (γ - 1) := by positivity
      rw [div_le_iff₀ hden]; linarith
    have hγ1 : γ < 1 := by
      rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    -- Establish `bloch_factor(q, c) < 1` via exact algebraic factorization!
    set c' := max c 0
    have hc'0 : 0 ≤ c' := le_max_right _ _
    have hbloch_lt1 :
        (3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
          ((1 + q ^ 4) * (q ^ 2 + 2 * c' * q ^ 3 + q ^ 4) + (1 + 2 * c' * q ^ 5 + q ^ 10)) < 1 := by
      rw [bloch_factor_lt_one_iff_b33 hq0 hq1]
      rcases hcase with ⟨hγ, hc⟩ | ⟨hγ, hc⟩ | ⟨hγ, hc⟩
      · have hc' : c' = 0 := max_eq_right hc
        rw [hc']
        have h3lt : (3 : ℝ) ^ ((94 / 100 : ℝ) - 1) < (1 - 516 / 1000) / (516 / 1000) := by
          have h1 := rpow_three_neg_frac_lt_b33 (a := 3) (b := 50) (by norm_num)
            (num := 121) (den := 129) (by norm_num) (by norm_num) (by norm_num)
          convert h1 using 1 <;> norm_num
        have hq_gt : 516 / 1000 < q := q_ge_lower_on_interval_b33 hγ h3lt (by norm_num)
        exact bloch_poly_pos_of_lower_b33 (q0 := 516 / 1000) (by norm_num) (le_of_lt hq_gt) hq_le34
          le_rfl (by norm_num) (by norm_num)
      · have hc'_le : c' ≤ 1 / 10 := max_le hc (by norm_num)
        have h3lt : (3 : ℝ) ^ ((9 / 10 : ℝ) - 1) < (1 - 10 / 19) / (10 / 19) := by
          have h1 := rpow_three_neg_frac_lt_b33 (a := 1) (b := 10) (by norm_num)
            (num := 9) (den := 10) (by norm_num) (by norm_num) (by norm_num)
          convert h1 using 1 <;> norm_num
        have hq_gt : 10 / 19 < q := q_ge_lower_on_interval_b33 hγ h3lt (by norm_num)
        exact bloch_poly_pos_of_lower_b33 (q0 := 10 / 19) (by norm_num) (le_of_lt hq_gt) hq_le34
          hc'0 (by linarith) (by nlinarith)
      · have hc'_le : c' ≤ 1 / 5 := max_le hc (by norm_num)
        have h3lt : (3 : ℝ) ^ ((17 / 20 : ℝ) - 1) < (1 - 27 / 50) / (27 / 50) := by
          have h1 := rpow_three_neg_frac_lt_b33 (a := 3) (b := 20) (by norm_num)
            (num := 23) (den := 27) (by norm_num) (by norm_num) (by norm_num)
          convert h1 using 1 <;> norm_num
        have hq_gt : 27 / 50 < q := q_ge_lower_on_interval_b33 hγ h3lt (by norm_num)
        exact bloch_poly_pos_of_lower_b33 (q0 := 27 / 50) (by norm_num) (le_of_lt hq_gt) hq_le34
          hc'0 (by linarith) (by nlinarith)
    -- Apply Stage 638 `3`-step Bloch theorem at `c'` for all `k ≥ k0`!
    set ρ := (3 * (1 - q) ^ 2 / (1 - q ^ 6) ^ 2) *
      ((1 + q ^ 4) * (q ^ 2 + 2 * c' * q ^ 3 + q ^ 4) + (1 + 2 * c' * q ^ 5 + q ^ 10))
    have hρ0 : 0 ≤ ρ := by
      dsimp only [ρ]
      have h1q6 : 0 < 1 - q ^ 6 := sub_pos.2 (pow_lt_one₀ (le_of_lt hq0) hq1 (by decide))
      positivity
    have hstep : ∀ k : ℕ, k0 ≤ k →
        WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p (k + 1) ≤
          ρ * WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k := by
      intro k hk
      have hck := hcorr k hk
      have hsq_nn : 0 ≤ Real.sqrt (∑ x ∈ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.stratumSet3 (k + 1) 1,
          WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3 1 p k x ^ 2) *
          Real.sqrt (∑ x ∈ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.stratumSet3 (k + 1) 2,
            WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3 1 p k x ^ 2) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hcc' : c ≤ c' := le_max_left _ _
      have hmul_le :
          c * Real.sqrt (∑ x ∈ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.stratumSet3 (k + 1) 1,
              WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3 1 p k x ^ 2) *
            Real.sqrt (∑ x ∈ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.stratumSet3 (k + 1) 2,
              WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3 1 p k x ^ 2) ≤
          c' * Real.sqrt (∑ x ∈ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.stratumSet3 (k + 1) 1,
              WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3 1 p k x ^ 2) *
            Real.sqrt (∑ x ∈ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.stratumSet3 (k + 1) 2,
              WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.deltaYP3 1 p k x ^ 2) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right hcc' hsq_nn
      have hc1' := le_trans hck.1 hmul_le
      have hc2' := le_trans hck.2 hmul_le
      have hbloch := WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.exact_mod_nine_dead_zone_sharpening_and_bloch_correlation_law.1
        1 (by decide) p hp0 hp1 k (by omega) c' hc1' hc2'
      have h1mp : 1 - p = q := by dsimp only [p]; ring
      rw [h1mp] at hbloch
      exact hbloch
    -- Sum geometric series for `shellL2P3 1 p k` (`∀ L ≥ 2`) to get `l2NormSqZ γ L ≤ C2`!
    have hsh_nn : ∀ k : ℕ, 0 ≤ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k := by
      intro k
      unfold WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hpow : ∀ d : ℕ,
        WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p (k0 + d) ≤
          ρ ^ d * WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k0 := by
      intro d; induction d with
      | zero => simp
      | succ s ih =>
        have h1 := hstep (k0 + s) (by omega)
        have h2 := mul_le_mul_of_nonneg_left ih hρ0
        have hadd : k0 + (s + 1) = k0 + s + 1 := by omega
        rw [hadd, pow_succ']; linarith
    set S0 := ∑ k ∈ Finset.range k0,
      WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k
    set Stail := WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k0 / (1 - ρ)
    set C2 := (2 / 3 : ℝ) * (1 + S0 + Stail)
    have hL2_bd : ∀ L : ℕ, 2 ≤ L → l2NormSqZ γ L ≤ C2 := by
      intro L hL
      rw [l2NormSqZ_eq_two_thirds_shellL2P3_sum_b33 γ (by omega)]
      have hsum_le : ∑ k ∈ Finset.range L,
            WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k ≤ S0 + Stail := by
        by_cases hle : L ≤ k0
        · have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) (fun k _ _ => hsh_nn k)
          have hSt_nn : 0 ≤ Stail := div_nonneg (hsh_nn k0) (by linarith)
          linarith
        · have hsp : Finset.range L = Finset.range k0 ∪ Finset.Ico k0 L := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range k0) (Finset.Ico k0 L) :=
            Finset.disjoint_left.2 fun x hx1 hx2 => by simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
          rw [hsp, Finset.sum_union hdisj]
          have htail : ∑ k ∈ Finset.Ico k0 L,
                WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k ≤ Stail := by
            have hbij : ∑ k ∈ Finset.Ico k0 L,
                  WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k =
                ∑ d ∈ Finset.range (L - k0),
                  WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p (k0 + d) := by
              refine Finset.sum_bij (fun k _ => k - k0) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
              · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
              · intro d hd; simp only [Finset.mem_range] at hd
                refine ⟨k0 + d, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; simp only [Finset.mem_Ico] at hk; congr 1; omega
            rw [hbij]
            have h1 : ∑ d ∈ Finset.range (L - k0),
                  WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p (k0 + d) ≤
                (∑ d ∈ Finset.range (L - k0), ρ ^ d) *
                  WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k0 := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun d _ => hpow d
            have hgeom : ∑ d ∈ Finset.range (L - k0), ρ ^ d ≤ 1 / (1 - ρ) := by
              have hgs := geom_sum_eq (ne_of_lt hbloch_lt1) (L - k0)
              have hden : 0 < 1 - ρ := sub_pos.2 hbloch_lt1
              rw [hgs]
              have hrew : (ρ ^ (L - k0) - 1) / (ρ - 1) = (1 - ρ ^ (L - k0)) / (1 - ρ) := by
                field_simp [ne_of_lt (by linarith : ρ - 1 < 0), ne_of_gt hden]; ring
              rw [hrew]
              exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hρ0 (L - k0)]) (le_of_lt hden)
            have h2 := mul_le_mul_of_nonneg_right hgeom (hsh_nn k0)
            have h3 : (1 / (1 - ρ)) *
                WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.shellL2P3 1 p k0 = Stail := by
              unfold Stail; ring
            linarith
          linarith
      dsimp only [C2]; linarith
    have hH_bd : ∃ CH : ℝ, ∀ L : ℕ, 2 ≤ L → shannonH γ L ≤ CH :=
      ⟨C2 - 1, fun L hL => le_trans (shannonH_le_l2NormSqZ_sub_one_b33 (by omega) γ) (by linarith [hL2_bd L hL])⟩
    exact ⟨⟨C2, hL2_bd⟩, hH_bd, hone γ hγ0 hγ1 hH_bd⟩


/-! ============================================================================================
    §4. `[MG3]` FORMAL BARRIER `#52` (Unified All-`L^q` [`q ∈ (1, ∞]`] Zero-Table Positivity
        Obstruction on `U_3(L)`, `∀ L ≥ 2, ∀ γ : ℝ`) & FIRST UNCONDITIONAL CONTINUOUS-INTERVAL
        ZERO-TABLE EXPONENTIAL `L^q` BLOWUP (`∀ γ ∈ [0, 7/10]`, ZERO TABLES, ZERO HYPOTHESES!)
    ============================================================================================ -/

/-! #### Part 4A: `[MG3]` Formal Barrier `#52` (`∀ q ∈ (1, ∞], ∀ L ≥ 2, ∀ γ : ℝ`) -/

private lemma powerMean3_nonneg_b33 {q a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ powerMean3 q a b c := by
  unfold powerMean3
  exact Real.rpow_nonneg (div_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg ha q)
    (Real.rpow_nonneg hb q)) (Real.rpow_nonneg hc q)) (by norm_num)) _

private lemma powerMean3_mono_b33 {q a1 b1 c1 a2 b2 c2 : ℝ} (hq : 0 < q)
    (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (hc1 : 0 ≤ c1)
    (ha : a1 ≤ a2) (hb : b1 ≤ b2) (hc : c1 ≤ c2) :
    powerMean3 q a1 b1 c1 ≤ powerMean3 q a2 b2 c2 := by
  unfold powerMean3
  refine Real.rpow_le_rpow (div_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg ha1 q)
      (Real.rpow_nonneg hb1 q)) (Real.rpow_nonneg hc1 q)) (by norm_num)) ?_ (by positivity)
  have h1 := Real.rpow_le_rpow ha1 ha (le_of_lt hq)
  have h2 := Real.rpow_le_rpow hb1 hb (le_of_lt hq)
  have h3 := Real.rpow_le_rpow hc1 hc (le_of_lt hq)
  linarith

private lemma powerMean3_scale_b33 {q s a b c : ℝ} (hq : 0 < q) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    powerMean3 q (s * a) (s * b) (s * c) = s * powerMean3 q a b c := by
  unfold powerMean3
  rw [Real.mul_rpow hs ha, Real.mul_rpow hs hb, Real.mul_rpow hs hc]
  have hfac : (s ^ q * a ^ q + s ^ q * b ^ q + s ^ q * c ^ q) / 3 =
      s ^ q * ((a ^ q + b ^ q + c ^ q) / 3) := by ring
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg hs q)
    (div_nonneg (add_nonneg (add_nonneg (Real.rpow_nonneg ha q) (Real.rpow_nonneg hb q))
      (Real.rpow_nonneg hc q)) (by norm_num)),
    ← Real.rpow_mul hs, mul_one_div_cancel (ne_of_gt hq), Real.rpow_one]

private lemma powerMean3_ge_arithMean3_b33 {q a b c : ℝ} (hq : 1 < q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    arithMean3 a b c ≤ powerMean3 q a b c := by
  have hconv := convexOn_rpow (le_of_lt hq)
  have hbc_mem : (b + c) / 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have h1 : ((b + c) / 2) ^ q ≤ (b ^ q + c ^ q) / 2 := by
    have h := hconv.2 (show b ∈ Set.Ici (0 : ℝ) by simp; linarith)
      (show c ∈ Set.Ici (0 : ℝ) by simp; linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simp only [smul_eq_mul] at h
    have hL : (1 / 2 : ℝ) * b + (1 / 2 : ℝ) * c = (b + c) / 2 := by ring
    have hR : (1 / 2 : ℝ) * b ^ q + (1 / 2 : ℝ) * c ^ q = (b ^ q + c ^ q) / 2 := by ring
    rw [hL, hR] at h; exact h
  have h2 : ((a + b + c) / 3) ^ q ≤ (a ^ q + b ^ q + c ^ q) / 3 := by
    have h := hconv.2 (show a ∈ Set.Ici (0 : ℝ) by simp; linarith) hbc_mem
      (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
    simp only [smul_eq_mul] at h
    have hL : (1 / 3 : ℝ) * a + (2 / 3 : ℝ) * ((b + c) / 2) = (a + b + c) / 3 := by ring
    rw [hL] at h
    linarith
  have hA_pos : 0 < (a + b + c) / 3 := by linarith
  have h3 := Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hA_pos q)) h2 (show (0 : ℝ) ≤ 1 / q by positivity)
  rw [← Real.rpow_mul (le_of_lt hA_pos), mul_one_div_cancel (by linarith), Real.rpow_one] at h3
  exact h3

private lemma powerMean3_gt_arithMean3_b33 {q a b c : ℝ} (hq : 1 < q)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hnc : ¬ (a = b ∧ b = c)) :
    arithMean3 a b c < powerMean3 q a b c := by
  have hsconv := strictConvexOn_rpow hq
  have hconv := convexOn_rpow (le_of_lt hq)
  have hbc_mem : (b + c) / 2 ∈ Set.Ici (0 : ℝ) := by simp only [Set.mem_Ici]; linarith
  have hstrict_q : ((a + b + c) / 3) ^ q < (a ^ q + b ^ q + c ^ q) / 3 := by
    by_cases hbc : b = c
    · have hab : a ≠ (b + c) / 2 := by intro heq; apply hnc; exact ⟨by linarith, hbc⟩
      have h := hsconv.2 (show a ∈ Set.Ici (0 : ℝ) by simp; linarith) hbc_mem hab
        (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (0 : ℝ) < 2 / 3)
        (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
      simp only [smul_eq_mul] at h
      have hL : (1 / 3 : ℝ) * a + (2 / 3 : ℝ) * ((b + c) / 2) = (a + b + c) / 3 := by ring
      have hbc_eq : (b + c) / 2 = b := by linarith
      rw [hL, hbc_eq] at h
      rw [← hbc] at h ⊢
      linarith
    · have h1 := hsconv.2 (show b ∈ Set.Ici (0 : ℝ) by simp; linarith)
        (show c ∈ Set.Ici (0 : ℝ) by simp; linarith) hbc
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
      simp only [smul_eq_mul] at h1
      have hL1 : (1 / 2 : ℝ) * b + (1 / 2 : ℝ) * c = (b + c) / 2 := by ring
      have hR1 : (1 / 2 : ℝ) * b ^ q + (1 / 2 : ℝ) * c ^ q = (b ^ q + c ^ q) / 2 := by ring
      rw [hL1, hR1] at h1
      have h2 := hconv.2 (show a ∈ Set.Ici (0 : ℝ) by simp; linarith) hbc_mem
        (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)
        (by norm_num : (1 / 3 : ℝ) + 2 / 3 = 1)
      simp only [smul_eq_mul] at h2
      have hL2 : (1 / 3 : ℝ) * a + (2 / 3 : ℝ) * ((b + c) / 2) = (a + b + c) / 3 := by ring
      rw [hL2] at h2
      linarith
  have hA_pos : 0 < (a + b + c) / 3 := by linarith
  have h3 := Real.rpow_lt_rpow (le_of_lt (Real.rpow_pos_of_pos hA_pos q)) hstrict_q (show (0 : ℝ) < 1 / q by positivity)
  rw [← Real.rpow_mul (le_of_lt hA_pos), mul_one_div_cancel (by linarith), Real.rpow_one] at h3
  exact h3

private lemma max3_ge_arithMean3_b33 (a b c : ℝ) :
    arithMean3 a b c ≤ max a (max b c) := by
  unfold arithMean3
  have ha : a ≤ max a (max b c) := le_max_left _ _
  have hb : b ≤ max a (max b c) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : c ≤ max a (max b c) := le_trans (le_max_right _ _) (le_max_right _ _)
  linarith

private lemma max3_gt_arithMean3_b33 {a b c : ℝ} (hnc : ¬ (a = b ∧ b = c)) :
    arithMean3 a b c < max a (max b c) := by
  unfold arithMean3
  have ha : a ≤ max a (max b c) := le_max_left _ _
  have hb : b ≤ max a (max b c) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : c ≤ max a (max b c) := le_trans (le_max_right _ _) (le_max_right _ _)
  by_contra hle
  have hsum : a + b + c = 3 * max a (max b c) := by linarith
  have hae : a = max a (max b c) := by linarith
  have hbe : b = max a (max b c) := by linarith
  have hce : c = max a (max b c) := by linarith
  exact hnc ⟨by linarith, by linarith⟩

private lemma dbl3_iterate_zmod_val_b33 {L : ℕ} (_hL : 1 ≤ L) {u : ℕ} (hu : u < 3 ^ L) :
    ∀ t : ℕ, (dbl3 L)^[t] u = ((2 : ZMod (3 ^ L)) ^ t * (u : ZMod (3 ^ L))).val := by
  have : NeZero (3 ^ L) := ⟨ne_of_gt (pow_three_pos_b33 L)⟩
  intro t
  induction t with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, one_mul]
    exact (zmod_val_natCast_lt_b33 (pow_three_pos_b33 L) hu).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    unfold dbl3
    have hcast : ((2 * ((2 : ZMod (3 ^ L)) ^ n * (u : ZMod (3 ^ L))).val : ℕ) : ZMod (3 ^ L)) =
        (2 : ZMod (3 ^ L)) * ((2 : ZMod (3 ^ L)) ^ n * (u : ZMod (3 ^ L))) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]; norm_num
    rw [← hcast, ZMod.val_natCast]

private lemma dbl3_transitive_U3_b33 {L : ℕ} (hL : 1 ≤ L) {u v : ℕ} (hu : u ∈ U3 L) (hv : v ∈ U3 L) :
    ∃ t : ℕ, t < 2 * 3 ^ (L - 1) ∧ (dbl3 L)^[t] u = v := by
  have : NeZero (3 ^ L) := ⟨ne_of_gt (pow_three_pos_b33 L)⟩
  have hu' := mem_U3_iff_b33.1 hu
  have hv' := mem_U3_iff_b33.1 hv
  have huz : (u : ZMod (3 ^ L)) ∈ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.unitSet3 L := by
    unfold WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.unitSet3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [zmod_val_natCast_lt_b33 (pow_three_pos_b33 L) hu'.1]; exact hu'.2
  have hvz : (v : ZMod (3 ^ L)) ∈ WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.unitSet3 L := by
    unfold WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.unitSet3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [zmod_val_natCast_lt_b33 (pow_three_pos_b33 L) hv'.1]; exact hv'.2
  obtain ⟨t, ht, hteq⟩ :=
    (WallOneT4FullCycleBlochModNineDeadZoneSharpeningAndRMSBarrierFifty.exact_t4_full_cycle_lte_fiber_shift_and_unit_doubling_transitivity.2.2.2.2
      L hL).2.2.1 (u : ZMod (3 ^ L)) huz (v : ZMod (3 ^ L)) hvz
  refine ⟨t, ht, ?_⟩
  rw [dbl3_iterate_zmod_val_b33 hL hu'.1 t, hteq, zmod_val_natCast_lt_b33 (pow_three_pos_b33 L) hv'.1]

private lemma perronZ_nonconst_some_fiber_b33 (γ : ℝ) :
    ∀ (L : ℕ), 2 ≤ L → ∃ u ∈ Act3 L,
      ¬ (perronZ γ L (oddLift3 L u 0) = perronZ γ L (oddLift3 L u 1) ∧
         perronZ γ L (oddLift3 L u 1) = perronZ γ L (oddLift3 L u 2)) := by
  intro L hL
  induction L with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        -- Base case `L = 2`: `u = 2 ∈ Act3 2` has `oddLift3 2 2 0 = 1`, `oddLift3 2 2 2 = 7`,
        -- and `z_2(7) = p_0 * z_2(5) = p_0^2 * z_2(1) < z_2(1)`!
        refine ⟨2, mem_Act3_iff_b33.2 ⟨by norm_num, Or.inl (by norm_num)⟩, ?_⟩
        intro ⟨h01, h12⟩
        have h02 : perronZ γ 2 (oddLift3 2 2 0) = perronZ γ 2 (oddLift3 2 2 2) := h01.trans h12
        have hl0 : oddLift3 2 2 0 = 1 := by decide
        have hl2 : oddLift3 2 2 2 = 7 := by decide
        rw [hl0, hl2] at h02
        have he7 := perronZ_eigen_b33 (L := 2) (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩ : 7 ∈ U3 2)
        have he5 := perronZ_eigen_b33 (L := 2) (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩ : 5 ∈ U3 2)
        have hd7 : dbl3 2 7 = 5 := by decide
        have hd5 : dbl3 2 5 = 1 := by decide
        have hna7 : ¬ ((7 : ℕ) % 9 = 2 ∨ (7 : ℕ) % 9 = 8) := by decide
        have hna5 : ¬ ((5 : ℕ) % 9 = 2 ∨ (5 : ℕ) % 9 = 8) := by decide
        simp only [hd7, hna7, ↓reduceIte] at he7
        simp only [hd5, hna5, ↓reduceIte] at he5
        set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
        have hp0_pos : 0 < p0 := p0_pos_b33 γ
        have hp0_lt1 : p0 < 1 := p0_lt_one_b33 γ
        have hz1_pos : 0 < perronZ γ 2 1 := perronZ_pos_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
        have hz7_eq : perronZ γ 2 7 = p0 ^ 2 * perronZ γ 2 1 := by
          have h1 : perronZ γ 2 7 = p0 * perronZ γ 2 5 := by linarith
          have h2 : perronZ γ 2 5 = p0 * perronZ γ 2 1 := by linarith
          rw [h1, h2]; ring
        have hp2_lt1 : p0 ^ 2 < 1 := pow_lt_one₀ (le_of_lt hp0_pos) hp0_lt1 (by decide)
        nlinarith
      | succ r =>
        -- Inductive step `L = r + 3`, `L - 1 = r + 2 ≥ 2`!
        set Lp := r + 2
        have hLp : 2 ≤ Lp := by omega
        obtain ⟨u0, hu0A, hu0_nc⟩ := ih hLp
        by_contra hall
        have hconst_fib : ∀ u ∈ Act3 (Lp + 1),
            perronZ γ (Lp + 1) (oddLift3 (Lp + 1) u 0) = perronZ γ (Lp + 1) (oddLift3 (Lp + 1) u 1) ∧
            perronZ γ (Lp + 1) (oddLift3 (Lp + 1) u 1) = perronZ γ (Lp + 1) (oddLift3 (Lp + 1) u 2) := by
          intro u hu
          by_contra hnc; exact hall ⟨u, hu, hnc⟩
        -- Deduce `perronZ γ (Lp + 1) w = perronZ γ Lp (w % 3 ^ Lp)` for EVERY `w ∈ U3 (Lp + 1)`!
        have hflat : ∀ w ∈ U3 (Lp + 1), perronZ γ (Lp + 1) w = perronZ γ Lp (w % 3 ^ Lp) := by
          intro w hw
          have hpaA := parentAct3_mem_Act3_b33 (L := Lp + 1) (by omega) hw
          have hfc := hconst_fib (parentAct3 (Lp + 1) w) hpaA
          have h3dLp : 3 ∣ 3 ^ Lp := ⟨3 ^ (Lp - 1), pow_three_succ_pred_b33 (by omega)⟩
          have hobU : w % 3 ^ Lp ∈ U3 Lp :=
            mem_U3_iff_b33.2 ⟨Nat.mod_lt w (pow_three_pos_b33 Lp),
              by rw [Nat.mod_mod_of_dvd w h3dLp]; exact (mem_U3_iff_b33.1 hw).2⟩
          have hob : oddBase3 (Lp + 1) (parentAct3 (Lp + 1) w) = w % 3 ^ Lp := by
            have hpa_mod : parentAct3 (Lp + 1) (w % 3 ^ Lp) = parentAct3 (Lp + 1) w := by
              unfold parentAct3
              rw [three_mul_add_one_mod_b33 (by omega), three_mul_add_one_mod_b33 (by omega)]
              simp only [show Lp + 1 - 1 = Lp by omega, Nat.mod_mod]
            rw [← hpa_mod]
            exact oddBase3_parentAct3_b33 (L := Lp + 1) (by omega) (by simpa [show Lp + 1 - 1 = Lp by omega] using hobU)
          have hcp := perronZ_coarseProj_b33 (L := Lp + 1) (by omega) γ hobU
          simp only [show Lp + 1 - 1 = Lp by omega] at hcp
          have hl0 : oddLift3 (Lp + 1) (parentAct3 (Lp + 1) w) 0 = w % 3 ^ Lp := by
            unfold oddLift3; simp [hob]
          have hl1 : oddLift3 (Lp + 1) (parentAct3 (Lp + 1) w) 1 = w % 3 ^ Lp + 3 ^ Lp := by
            unfold oddLift3; simp [hob]
          have hl2 : oddLift3 (Lp + 1) (parentAct3 (Lp + 1) w) 2 = w % 3 ^ Lp + 2 * 3 ^ Lp := by
            unfold oddLift3; simp [hob]
          rw [hl0, hl1, hl2] at hfc
          have hw_lt : w < 3 ^ Lp * 3 := by
            have hlt := (mem_U3_iff_b33.1 hw).1
            rw [pow_succ] at hlt; exact hlt
          have hdiv_lt : w / 3 ^ Lp < 3 := Nat.div_lt_of_lt_mul hw_lt
          have hdecomp : w = w % 3 ^ Lp + (w / 3 ^ Lp) * 3 ^ Lp := by
            have := Nat.div_add_mod w (3 ^ Lp); nlinarith
          generalize w / 3 ^ Lp = qk at hdiv_lt hdecomp
          have hcases : qk = 0 ∨ qk = 1 ∨ qk = 2 := by omega
          rcases hcases with rfl | rfl | rfl
          · have hweq : w = w % 3 ^ Lp := by simpa using hdecomp
            conv_lhs => rw [hweq]
            linarith [hfc.1, hfc.2, hcp]
          · have hweq : w = w % 3 ^ Lp + 3 ^ Lp := by simpa using hdecomp
            conv_lhs => rw [hweq]
            linarith [hfc.1, hfc.2, hcp]
          · conv_lhs => rw [hdecomp]
            linarith [hfc.1, hfc.2, hcp]
        -- Now evaluate `perronZ_eigen_b33` at `u_j := u0 + j * 3 ^ Lp` (`j = 0, 1, 2`)!
        have hu0' := mem_Act3_iff_b33.1 hu0A
        have h9_dvd : 9 ∣ 3 ^ Lp := by
          obtain ⟨d, hd⟩ : ∃ d, Lp = d + 2 := ⟨r, by omega⟩
          rw [hd, pow_add]; exact ⟨3 ^ d, by ring⟩
        have h3_dvd : 3 ∣ 3 ^ Lp := dvd_trans (by decide : 3 ∣ 9) h9_dvd
        have huj_mem : ∀ j < 3, u0 + j * 3 ^ Lp ∈ U3 (Lp + 1) ∧
            ((u0 + j * 3 ^ Lp) % 9 = 2 ∨ (u0 + j * 3 ^ Lp) % 9 = 8) := by
          intro j hj
          have h3Lp : 3 ^ (Lp + 1) = 3 * 3 ^ Lp := by rw [pow_succ']
          have hmod9 : (u0 + j * 3 ^ Lp) % 9 = u0 % 9 := by
            obtain ⟨c, hc⟩ := h9_dvd
            rw [hc, show j * (9 * c) = 9 * (j * c) by ring, Nat.add_mul_mod_self_left]
          have hmod3 : (u0 + j * 3 ^ Lp) % 3 = u0 % 3 := by
            obtain ⟨c, hc⟩ := h3_dvd
            rw [hc, show j * (3 * c) = 3 * (j * c) by ring, Nat.add_mul_mod_self_left]
          have hu0_m3 : u0 % 3 ≠ 0 := by omega
          exact ⟨mem_U3_iff_b33.2 ⟨by rw [h3Lp]; nlinarith [hu0'.1], by rw [hmod3]; exact hu0_m3⟩,
            by rw [hmod9]; exact hu0'.2⟩
        -- For every `j < 3`, the LHS of `perronZ_eigen_b33` at `u0 + j * 3 ^ Lp` is independent of `j`!
        have hlhs_eq : ∀ j < 3,
            perronZ γ (Lp + 1) (u0 + j * 3 ^ Lp) -
              ((2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ (Lp + 1) (dbl3 (Lp + 1) (u0 + j * 3 ^ Lp)) =
            perronZ γ Lp u0 - ((2 : ℝ) ^ (-γ) / h3 γ) * perronZ γ Lp ((2 * u0) % 3 ^ Lp) := by
          intro j hj
          have hmem := (huj_mem j hj).1
          rw [hflat _ hmem, hflat _ (mem_U3_dbl3_b33 (by omega) hmem)]
          have hm1 : (u0 + j * 3 ^ Lp) % 3 ^ Lp = u0 := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu0'.1]
          have hm2 : dbl3 (Lp + 1) (u0 + j * 3 ^ Lp) % 3 ^ Lp = (2 * u0) % 3 ^ Lp := by
            unfold dbl3
            have hdvd : 3 ^ Lp ∣ 3 ^ (Lp + 1) := ⟨3, by rw [pow_succ]⟩
            rw [Nat.mod_mod_of_dvd _ hdvd,
              show 2 * (u0 + j * 3 ^ Lp) = 2 * u0 + (2 * j) * 3 ^ Lp by ring,
              Nat.add_mul_mod_self_right]
          rw [hm1, hm2]
        -- Therefore `perronZ γ Lp (oddBase3 (Lp + 1) (u0 + j * 3 ^ Lp))` is equal for `j = 0, 1, 2`!
        have hob_eq : ∀ j < 3,
            perronZ γ Lp (oddBase3 (Lp + 1) (u0 + j * 3 ^ Lp)) =
              perronZ γ Lp (oddBase3 (Lp + 1) u0) := by
          intro j hj
          have hej := perronZ_eigen_b33 (L := Lp + 1) (by omega) γ (huj_mem j hj).1
          have he0 := perronZ_eigen_b33 (L := Lp + 1) (by omega) γ (huj_mem 0 (by norm_num)).1
          simp only [(huj_mem j hj).2, ↓reduceIte, show Lp + 1 - 1 = Lp by omega] at hej
          simp only [zero_mul, add_zero, show Lp + 1 - 1 = Lp by omega] at he0
          have he0_ite : (if u0 % 9 = 2 ∨ u0 % 9 = 8 then
              (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ Lp (oddBase3 (Lp + 1) u0) else 0) =
              (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ Lp (oddBase3 (Lp + 1) u0) := by
            simp only [hu0'.2, ↓reduceIte]
          rw [he0_ite] at he0
          have hl := (hlhs_eq j hj).trans (hlhs_eq 0 (by norm_num)).symm
          simp only [zero_mul, add_zero] at hl
          have hcoeff_ne : ((3 : ℝ) / 2) ^ γ / h3 γ ≠ 0 := ne_of_gt (div_pos (by positivity) (h3_pos_b33 γ))
          have hmul_eq : (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ Lp (oddBase3 (Lp + 1) (u0 + j * 3 ^ Lp)) =
              (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ Lp (oddBase3 (Lp + 1) u0) := by linarith
          exact mul_left_cancel₀ hcoeff_ne hmul_eq
        -- Show `{oddBase3 (Lp + 1) (u0 + j * 3 ^ Lp) | j = 0, 1, 2}` hits ALL THREE `oddLift3 Lp u0 0, 1, 2`!
        have h3Lp_eq : 3 ^ Lp = 3 * 3 ^ (Lp - 1) := pow_three_succ_pred_b33 (by omega)
        have h2u_div : ∀ j : ℕ, (2 * (u0 + j * 3 ^ Lp) - 1) / 3 = (2 * u0 - 1) / 3 + 2 * j * 3 ^ (Lp - 1) := by
          intro j
          have hu0_pos : 1 ≤ u0 := by omega
          have h2eq : 2 * (u0 + j * (3 * 3 ^ (Lp - 1))) = 2 * u0 + 3 * (2 * j * 3 ^ (Lp - 1)) := by ring
          have h1 : 2 * (u0 + j * 3 ^ Lp) - 1 = (2 * u0 - 1) + 3 * (2 * j * 3 ^ (Lp - 1)) := by
            rw [h3Lp_eq, h2eq, Nat.sub_add_comm (by omega)]
          rw [h1, Nat.add_mul_div_left _ _ (by norm_num)]
        have h0_lt : (2 * u0 - 1) / 3 < 2 * 3 ^ (Lp - 1) := by
          have : 2 * u0 - 1 < 2 * (3 * 3 ^ (Lp - 1)) := by rw [← h3Lp_eq]; omega
          omega
        set q0 := (2 * u0 - 1) / 3
        set b0 := oddBase3 Lp u0
        have hb0_def : b0 = q0 % 3 ^ (Lp - 1) := rfl
        have hb0_lt : b0 < 3 ^ (Lp - 1) := Nat.mod_lt _ (pow_three_pos_b33 _)
        have hq0_cases : q0 = b0 ∨ q0 = b0 + 3 ^ (Lp - 1) := by
          have hd : 3 ^ (Lp - 1) * (q0 / 3 ^ (Lp - 1)) + b0 = q0 := by
            have := Nat.div_add_mod q0 (3 ^ (Lp - 1)); rwa [← hb0_def] at this
          have hdiv : q0 / 3 ^ (Lp - 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
          generalize q0 / 3 ^ (Lp - 1) = d0 at hd hdiv
          rcases (show d0 = 0 ∨ d0 = 1 by omega) with rfl | rfl
          · left; nlinarith
          · right; nlinarith
        have hl0_eq : oddLift3 Lp u0 0 = b0 := by unfold oddLift3; simp [b0]
        have hl1_eq : oddLift3 Lp u0 1 = b0 + 3 ^ (Lp - 1) := by unfold oddLift3; simp [b0]
        have hl2_eq : oddLift3 Lp u0 2 = b0 + 2 * 3 ^ (Lp - 1) := by unfold oddLift3; simp [b0]
        have he1 := hob_eq 1 (by norm_num)
        have he2 := hob_eq 2 (by norm_num)
        unfold oddBase3 at he1 he2
        rw [h2u_div 1] at he1
        rw [h2u_div 2] at he2
        simp only [show Lp + 1 - 1 = Lp by omega, mul_one] at he1 he2
        rcases hq0_cases with hq0 | hq0
        · -- `q0 = b0`: `j = 0 → b0`, `j = 1 → b0 + 2*3^(Lp-1)`, `j = 2 → b0 + 3^(Lp-1)`!
          have hm0 : q0 % 3 ^ Lp = b0 := by rw [hq0, Nat.mod_eq_of_lt (by rw [h3Lp_eq]; omega)]
          have hm1 : (q0 + 2 * 3 ^ (Lp - 1)) % 3 ^ Lp = b0 + 2 * 3 ^ (Lp - 1) := by
            rw [hq0, Nat.mod_eq_of_lt (by rw [h3Lp_eq]; omega)]
          have hm2 : (q0 + 2 * 2 * 3 ^ (Lp - 1)) % 3 ^ Lp = b0 + 3 ^ (Lp - 1) := by
            rw [hq0, show b0 + 2 * 2 * 3 ^ (Lp - 1) = (b0 + 3 ^ (Lp - 1)) + 3 ^ Lp by rw [h3Lp_eq]; ring,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [h3Lp_eq]; omega)]
          change perronZ γ Lp ((q0 + 2 * 3 ^ (Lp - 1)) % 3 ^ Lp) = perronZ γ Lp (q0 % 3 ^ Lp) at he1
          change perronZ γ Lp ((q0 + 2 * 2 * 3 ^ (Lp - 1)) % 3 ^ Lp) = perronZ γ Lp (q0 % 3 ^ Lp) at he2
          rw [hm0, hm1] at he1; rw [hm0, hm2] at he2
          exact hu0_nc ⟨by rw [hl0_eq, hl1_eq]; linarith, by rw [hl1_eq, hl2_eq]; linarith⟩
        · -- `q0 = b0 + 3^(Lp-1)`: `j = 0 → b0 + 3^(Lp-1)`, `j = 1 → b0`, `j = 2 → b0 + 2*3^(Lp-1)`!
          have hm0 : q0 % 3 ^ Lp = b0 + 3 ^ (Lp - 1) := by rw [hq0, Nat.mod_eq_of_lt (by rw [h3Lp_eq]; omega)]
          have hm1 : (q0 + 2 * 3 ^ (Lp - 1)) % 3 ^ Lp = b0 := by
            rw [hq0, show b0 + 3 ^ (Lp - 1) + 2 * 3 ^ (Lp - 1) = b0 + 3 ^ Lp by rw [h3Lp_eq]; ring,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [h3Lp_eq]; omega)]
          have hm2 : (q0 + 2 * 2 * 3 ^ (Lp - 1)) % 3 ^ Lp = b0 + 2 * 3 ^ (Lp - 1) := by
            rw [hq0, show b0 + 3 ^ (Lp - 1) + 2 * 2 * 3 ^ (Lp - 1) = (b0 + 2 * 3 ^ (Lp - 1)) + 3 ^ Lp by rw [h3Lp_eq]; ring,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by rw [h3Lp_eq]; omega)]
          change perronZ γ Lp ((q0 + 2 * 3 ^ (Lp - 1)) % 3 ^ Lp) = perronZ γ Lp (q0 % 3 ^ Lp) at he1
          change perronZ γ Lp ((q0 + 2 * 2 * 3 ^ (Lp - 1)) % 3 ^ Lp) = perronZ γ Lp (q0 % 3 ^ Lp) at he2
          rw [hm0, hm1] at he1; rw [hm0, hm2] at he2
          exact hu0_nc ⟨by rw [hl0_eq, hl1_eq]; linarith, by rw [hl1_eq, hl2_eq]; linarith⟩

private lemma perronZ_eq_phiArith_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    let P := 2 * 3 ^ (L - 1)
    let p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
    perronZ γ L u =
      (1 / (1 - p0 ^ P)) * ∑ t ∈ Finset.range P,
        p0 ^ t *
          (if ((dbl3 L)^[t] u) % 9 = 2 ∨ ((dbl3 L)^[t] u) % 9 = 8 then
            (3 * (1 - p0)) *
              arithMean3 (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 0))
                (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 1))
                (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 2))
          else 0) := by
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hden_ne : 1 - p0 ^ P ≠ 0 :=
    ne_of_gt (sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b33 γ)) (p0_lt_one_b33 γ) (by positivity)))
  have hterm : ∀ t ∈ Finset.range P,
      p0 ^ t * (if ((dbl3 L)^[t] u) % 9 = 2 ∨ ((dbl3 L)^[t] u) % 9 = 8 then
          (3 * (1 - p0)) *
            arithMean3 (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 0))
              (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 1))
              (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 2))
        else 0) =
      p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) - p0 ^ (t + 1) * perronZ γ L ((dbl3 L)^[t + 1] u) := by
    intro t _
    have hxt := dbl3_iterate_mem_U3_b33 (by omega) hu t
    have heig := perronZ_eigen_b33 hL γ hxt
    rw [Function.iterate_succ_apply']
    have hcoeff : 3 * (1 - p0) = ((3 : ℝ) / 2) ^ γ / h3 γ := by
      dsimp only [p0]; rw [one_sub_p0_eq_b33]; ring
    split_ifs at heig ⊢ with hact
    · have hxtA : (dbl3 L)^[t] u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hxt).1, hact⟩
      have hobU := oddBase3_mem_U3_b33 hL hxtA
      have harith : arithMean3 (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 0))
          (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 1))
          (perronZ γ L (oddLift3 L ((dbl3 L)^[t] u) 2)) = perronZ γ (L - 1) (oddBase3 L ((dbl3 L)^[t] u)) := by
        unfold arithMean3 oddLift3
        simp only [zero_mul, one_mul, add_zero]
        exact perronZ_coarseProj_b33 hL γ hobU
      rw [harith, hcoeff]
      have heig' : (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ (L - 1) (oddBase3 L ((dbl3 L)^[t] u)) =
          perronZ γ L ((dbl3 L)^[t] u) - p0 * perronZ γ L (dbl3 L ((dbl3 L)^[t] u)) := heig.symm
      rw [heig', pow_succ]; ring
    · have heig' : perronZ γ L ((dbl3 L)^[t] u) - p0 * perronZ γ L (dbl3 L ((dbl3 L)^[t] u)) = 0 := heig
      rw [mul_zero, pow_succ]
      linear_combination -(p0 ^ t) * heig'
  rw [Finset.sum_congr rfl hterm]
  have htele : ∀ n : ℕ, ∑ t ∈ Finset.range n,
      (p0 ^ t * perronZ γ L ((dbl3 L)^[t] u) - p0 ^ (t + 1) * perronZ γ L ((dbl3 L)^[t + 1] u)) =
      perronZ γ L u - p0 ^ n * perronZ γ L ((dbl3 L)^[n] u) := by
    intro n; induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htele P, dbl3_iterate_period_b33 (by omega) hu]
  have hfac : perronZ γ L u - p0 ^ P * perronZ γ L u = (1 - p0 ^ P) * perronZ γ L u := by ring
  rw [hfac, ← mul_assoc, one_div_mul_cancel hden_ne, one_mul]

private lemma phiPowerMean_mono_b33 {q γ : ℝ} (hq : 0 < q) {L : ℕ} (hL : 2 ≤ L) {f g : ℕ → ℝ}
    (hf : ∀ u ∈ U3 L, 0 ≤ f u) (hfg : ∀ u ∈ U3 L, f u ≤ g u) {u : ℕ} (hu : u ∈ U3 L) :
    phiPowerMean q γ L f u ≤ phiPowerMean q γ L g u := by
  unfold phiPowerMean
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hden : 0 < 1 - p0 ^ P := sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b33 γ)) (p0_lt_one_b33 γ) (by positivity))
  have hp0 : 0 ≤ p0 := le_of_lt (p0_pos_b33 γ)
  have h1mp0 : 0 ≤ 3 * (1 - p0) := by linarith [p0_lt_one_b33 γ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 t)
  split_ifs with hact
  · have hxtU := dbl3_iterate_mem_U3_b33 (by omega) hu t
    have hxtA : (dbl3 L)^[t] u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hxtU).1, hact⟩
    have hm0 := oddLift3_mem_U3_b33 hL hxtA (r := 0) (by norm_num)
    have hm1 := oddLift3_mem_U3_b33 hL hxtA (r := 1) (by norm_num)
    have hm2 := oddLift3_mem_U3_b33 hL hxtA (r := 2) (by norm_num)
    exact mul_le_mul_of_nonneg_left
      (powerMean3_mono_b33 hq (hf _ hm0) (hf _ hm1) (hf _ hm2) (hfg _ hm0) (hfg _ hm1) (hfg _ hm2)) h1mp0
  · exact le_rfl

private lemma phiPowerMean_scale_b33 {q s γ : ℝ} (hq : 0 < q) (hs : 0 ≤ s) {L : ℕ} (hL : 2 ≤ L)
    {f : ℕ → ℝ} (hf : ∀ u ∈ U3 L, 0 ≤ f u) {u : ℕ} (hu : u ∈ U3 L) :
    phiPowerMean q γ L (fun x => s * f x) u = s * phiPowerMean q γ L f u := by
  unfold phiPowerMean
  dsimp only
  rw [← mul_assoc, mul_comm s (1 / _), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with hact
  · have hxtU := dbl3_iterate_mem_U3_b33 (by omega) hu t
    have hxtA : (dbl3 L)^[t] u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hxtU).1, hact⟩
    have hm0 := oddLift3_mem_U3_b33 hL hxtA (r := 0) (by norm_num)
    have hm1 := oddLift3_mem_U3_b33 hL hxtA (r := 1) (by norm_num)
    have hm2 := oddLift3_mem_U3_b33 hL hxtA (r := 2) (by norm_num)
    rw [powerMean3_scale_b33 hq hs (hf _ hm0) (hf _ hm1) (hf _ hm2)]; ring
  · ring

private lemma phiPowerMean_nonneg_b33 {q γ : ℝ} {L : ℕ} (hL : 2 ≤ L) {f : ℕ → ℝ}
    (hf : ∀ u ∈ U3 L, 0 ≤ f u) {u : ℕ} (hu : u ∈ U3 L) :
    0 ≤ phiPowerMean q γ L f u := by
  unfold phiPowerMean
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hden : 0 < 1 - p0 ^ P := sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b33 γ)) (p0_lt_one_b33 γ) (by positivity))
  have hp0 : 0 ≤ p0 := le_of_lt (p0_pos_b33 γ)
  have h1mp0 : 0 ≤ 3 * (1 - p0) := by linarith [p0_lt_one_b33 γ]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => mul_nonneg (pow_nonneg hp0 t) ?_)
  split_ifs with hact
  · have hxtU := dbl3_iterate_mem_U3_b33 (by omega) hu t
    have hxtA : (dbl3 L)^[t] u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hxtU).1, hact⟩
    exact mul_nonneg h1mp0 (powerMean3_nonneg_b33 (hf _ (oddLift3_mem_U3_b33 hL hxtA (r := 0) (by norm_num)))
      (hf _ (oddLift3_mem_U3_b33 hL hxtA (r := 1) (by norm_num)))
      (hf _ (oddLift3_mem_U3_b33 hL hxtA (r := 2) (by norm_num))))
  · exact le_rfl

private lemma phiMaxMean_mono_b33 {γ : ℝ} {L : ℕ} (hL : 2 ≤ L) {f g : ℕ → ℝ}
    (hfg : ∀ u ∈ U3 L, f u ≤ g u) {u : ℕ} (hu : u ∈ U3 L) :
    phiMaxMean γ L f u ≤ phiMaxMean γ L g u := by
  unfold phiMaxMean
  dsimp only
  set P := 2 * 3 ^ (L - 1)
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hden : 0 < 1 - p0 ^ P := sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b33 γ)) (p0_lt_one_b33 γ) (by positivity))
  have hp0 : 0 ≤ p0 := le_of_lt (p0_pos_b33 γ)
  have h1mp0 : 0 ≤ 3 * (1 - p0) := by linarith [p0_lt_one_b33 γ]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 t)
  split_ifs with hact
  · have hxtU := dbl3_iterate_mem_U3_b33 (by omega) hu t
    have hxtA : (dbl3 L)^[t] u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hxtU).1, hact⟩
    have hm0 := oddLift3_mem_U3_b33 hL hxtA (r := 0) (by norm_num)
    have hm1 := oddLift3_mem_U3_b33 hL hxtA (r := 1) (by norm_num)
    have hm2 := oddLift3_mem_U3_b33 hL hxtA (r := 2) (by norm_num)
    exact mul_le_mul_of_nonneg_left (max_le_max (hfg _ hm0) (max_le_max (hfg _ hm1) (hfg _ hm2))) h1mp0
  · exact le_rfl

private lemma phiMaxMean_scale_b33 {s γ : ℝ} (hs : 0 ≤ s) {L : ℕ} (f : ℕ → ℝ) (u : ℕ) :
    phiMaxMean γ L (fun x => s * f x) u = s * phiMaxMean γ L f u := by
  unfold phiMaxMean
  dsimp only
  rw [← mul_assoc, mul_comm s (1 / _), mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · rw [← mul_max_of_nonneg _ _ hs, ← mul_max_of_nonneg _ _ hs]; ring
  · ring

/-! #### Part 4B: Exact `L = 2` Closed-Form Perron Vector, `9/23` Linear Stationary Bound, &
    Unconditional Zero-Table Continuous-Interval Exponential `L^q` Blowup (`∀ γ ∈ [0, 7/10]`) -/

private lemma perronZ_level2_closed_form_b33 (γ : ℝ) :
    let q : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
    let r : ℝ := 1 - q + q ^ 2 - q ^ 3 + q ^ 4
    let D : ℝ := 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5
    perronZ γ 2 2 = 6 * q / D ∧
    perronZ γ 2 1 = 6 * q ^ 2 / D ∧
    perronZ γ 2 5 = 6 * q ^ 3 / D ∧
    perronZ γ 2 7 = 6 * q ^ 4 / D ∧
    perronZ γ 2 8 = 6 * r / D ∧
    perronZ γ 2 4 = 6 * q * r / D := by
  dsimp only
  set q : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  set r : ℝ := 1 - q + q ^ 2 - q ^ 3 + q ^ 4
  set D : ℝ := 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5
  have hq0 : 0 < q := p0_pos_b33 γ
  have hq1 : q < 1 := p0_lt_one_b33 γ
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have h1q6_ne : 1 - q ^ 6 ≠ 0 := ne_of_gt (sub_pos.2 (pow_lt_one₀ (le_of_lt hq0) hq1 (by decide)))
  -- Obtain exact level-1 values `perronZ γ 1 1 = 2 * q / (1 + q)` and `perronZ γ 1 2 = 2 / (1 + q)`!
  have hh := ne_of_gt (h3_pos_b33 γ)
  have h1pq_ne : 1 + q ≠ 0 := ne_of_gt (by linarith)
  have h2h_ne : (2 : ℝ) ^ (-γ) + h3 γ ≠ 0 := ne_of_gt (add_pos (by positivity) (h3_pos_b33 γ))
  have hz1_1 : perronZ γ 1 1 = 2 * q / (1 + q) := by
    simp only [perronZ, show (1 : ℕ) % 3 = 1 by decide, ↓reduceIte]
    have h1pq_eq : 1 + q = ((2 : ℝ) ^ (-γ) + h3 γ) / h3 γ := by dsimp only [q]; field_simp [hh]; ring
    rw [h1pq_eq]; dsimp only [q]; field_simp [hh, h2h_ne]
  have hz1_2 : perronZ γ 1 2 = 2 / (1 + q) := by
    simp only [perronZ, show ¬ ((2 : ℕ) % 3 = 1) by decide, ↓reduceIte]
    have h1pq_eq : 1 + q = ((2 : ℝ) ^ (-γ) + h3 γ) / h3 γ := by dsimp only [q]; field_simp [hh]; ring
    rw [h1pq_eq]; field_simp [hh, h2h_ne]
  -- Write the 6 exact linear eigen-equations `perronZ_eigen_b33` on `U3 2 = {1, 2, 4, 5, 7, 8}`!
  have hcoeff : ((3 : ℝ) / 2) ^ γ / h3 γ = 3 * (1 - q) := by
    dsimp only [q]; rw [one_sub_p0_eq_b33]; ring
  have he1 := perronZ_eigen_b33 (L := 2) (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩ : 1 ∈ U3 2)
  have he2 := perronZ_eigen_b33 (L := 2) (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩ : 2 ∈ U3 2)
  have he4 := perronZ_eigen_b33 (L := 2) (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩ : 4 ∈ U3 2)
  have he5 := perronZ_eigen_b33 (L := 2) (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩ : 5 ∈ U3 2)
  have he7 := perronZ_eigen_b33 (L := 2) (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩ : 7 ∈ U3 2)
  have he8 := perronZ_eigen_b33 (L := 2) (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩ : 8 ∈ U3 2)
  have hd1 : dbl3 2 1 = 2 := by decide
  have hd2 : dbl3 2 2 = 4 := by decide
  have hd4 : dbl3 2 4 = 8 := by decide
  have hd8 : dbl3 2 8 = 7 := by decide
  have hd7 : dbl3 2 7 = 5 := by decide
  have hd5 : dbl3 2 5 = 1 := by decide
  have hob2 : oddBase3 2 2 = 1 := by decide
  have hob8 : oddBase3 2 8 = 2 := by decide
  simp only [hd1, show ¬ ((1 : ℕ) % 9 = 2 ∨ (1 : ℕ) % 9 = 8) by decide, ↓reduceIte] at he1
  rw [hd2, hob2] at he2
  simp only [show 2 - 1 = 1 by norm_num, true_or, ↓reduceIte] at he2
  have he2' : perronZ γ 2 2 - q * perronZ γ 2 4 = (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ 1 1 := he2
  simp only [hd4, show ¬ ((4 : ℕ) % 9 = 2 ∨ (4 : ℕ) % 9 = 8) by decide, ↓reduceIte] at he4
  simp only [hd5, show ¬ ((5 : ℕ) % 9 = 2 ∨ (5 : ℕ) % 9 = 8) by decide, ↓reduceIte] at he5
  simp only [hd7, show ¬ ((7 : ℕ) % 9 = 2 ∨ (7 : ℕ) % 9 = 8) by decide, ↓reduceIte] at he7
  rw [hd8, hob8] at he8
  simp only [show 2 - 1 = 1 by norm_num, or_true, ↓reduceIte] at he8
  have he8' : perronZ γ 2 8 - q * perronZ γ 2 7 = (((3 : ℝ) / 2) ^ γ / h3 γ) * perronZ γ 1 2 := he8
  change perronZ γ 2 1 - q * perronZ γ 2 2 = 0 at he1
  change perronZ γ 2 4 - q * perronZ γ 2 8 = 0 at he4
  change perronZ γ 2 5 - q * perronZ γ 2 1 = 0 at he5
  change perronZ γ 2 7 - q * perronZ γ 2 5 = 0 at he7
  rw [hcoeff, hz1_1] at he2'
  rw [hcoeff, hz1_2] at he8'
  -- Eliminate around the 6-cycle `2 → 4 → 8 → 7 → 5 → 1 → 2`!
  have h1q6_fac : (1 - q ^ 6) = (1 - q) * D := by dsimp only [D]; ring
  have hfac_r : 1 + q ^ 5 = (1 + q) * r := by dsimp only [r]; ring
  have hz2 : perronZ γ 2 2 = 6 * q / D := by
    have hcyc : (1 - q ^ 6) * perronZ γ 2 2 =
        3 * (1 - q) * (2 * q / (1 + q)) + q ^ 2 * (3 * (1 - q) * (2 / (1 + q))) := by
      linear_combination he2' + q * he4 + q ^ 2 * he8' + q ^ 3 * he7 + q ^ 4 * he5 + q ^ 5 * he1
    have hmul : (1 - q ^ 6) * perronZ γ 2 2 = (1 - q ^ 6) * (6 * q / D) := by
      rw [hcyc, h1q6_fac]
      field_simp [hD_ne, h1pq_ne]; ring
    exact mul_left_cancel₀ h1q6_ne hmul
  have hz1 : perronZ γ 2 1 = 6 * q ^ 2 / D := by rw [show perronZ γ 2 1 = q * perronZ γ 2 2 by linarith, hz2]; ring
  have hz5 : perronZ γ 2 5 = 6 * q ^ 3 / D := by rw [show perronZ γ 2 5 = q * perronZ γ 2 1 by linarith, hz1]; ring
  have hz7 : perronZ γ 2 7 = 6 * q ^ 4 / D := by rw [show perronZ γ 2 7 = q * perronZ γ 2 5 by linarith, hz5]; ring
  have hz8 : perronZ γ 2 8 = 6 * r / D := by
    have h1 : perronZ γ 2 8 = q * perronZ γ 2 7 + 3 * (1 - q) * (2 / (1 + q)) := by linarith
    rw [h1, hz7]
    field_simp [hD_ne, h1pq_ne]
    dsimp only [D, r]; ring
  have hz4 : perronZ γ 2 4 = 6 * q * r / D := by rw [show perronZ γ 2 4 = q * perronZ γ 2 8 by linarith, hz8]; ring
  exact ⟨hz2, hz1, hz5, hz7, hz8, hz4⟩

private lemma pbDefect_le_pActB_mul_AG_sub_one_b33 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ Act3 L) :
    let A := arithMean3 (perronZ γ L (oddLift3 L u 0))
      (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2))
    let G := geomMean3 (perronZ γ L (oddLift3 L u 0))
      (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2))
    pbDefect L γ (perronZ γ L) u ≤ pActB γ L u * (A / G - 1) := by
  dsimp only
  set A := arithMean3 (perronZ γ L (oddLift3 L u 0))
    (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2))
  set G := geomMean3 (perronZ γ L (oddLift3 L u 0))
    (perronZ γ L (oddLift3 L u 1)) (perronZ γ L (oddLift3 L u 2))
  have hu' := mem_Act3_iff_b33.1 hu
  have huU : u ∈ U3 L := (Finset.mem_filter.1 hu).1
  have hz0 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hu (r := 0) (by norm_num))
  have hz1 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hu (r := 1) (by norm_num))
  have hz2 := perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hu (r := 2) (by norm_num))
  have hG_pos : 0 < G := by
    dsimp only [G, geomMean3]; exact Real.rpow_pos_of_pos (mul_pos (mul_pos hz0 hz1) hz2) _
  have hG_ne : G ≠ 0 := ne_of_gt hG_pos
  have hbel_pos : 0 < bellmanOp L γ geomMean3 (perronZ γ L) u := by
    unfold bellmanOp; simp only [hu'.2, ↓reduceIte]
    exact add_pos (mul_pos (by positivity) (perronZ_pos_b33 (by omega) γ (mem_U3_dbl3_b33 (by omega) huU)))
      (mul_pos (by positivity) hG_pos)
  have hbel_ne : bellmanOp L γ geomMean3 (perronZ γ L) u ≠ 0 := ne_of_gt hbel_pos
  have heig : h3 γ * perronZ γ L u =
      (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) + ((3 : ℝ) / 2) ^ γ * A := by
    have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).1 u huU
    unfold Aunif3 at h1
    simp only [hu'.2, ↓reduceIte] at h1
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add] at h1
    have hAeq : (1 / 3 : ℝ) * (perronZ γ L (oddLift3 L u 0) + perronZ γ L (oddLift3 L u 1) +
        perronZ γ L (oddLift3 L u 2)) = A := by dsimp only [A, arithMean3]; ring
    rw [hAeq] at h1
    linarith
  have hbel_eq : bellmanOp L γ geomMean3 (perronZ γ L) u =
      (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) + ((3 : ℝ) / 2) ^ γ * G := by
    unfold bellmanOp; simp only [hu'.2, ↓reduceIte]; rfl
  have hpActB_eq : pActB γ L u =
      ((3 : ℝ) / 2) ^ γ * G / bellmanOp L γ geomMean3 (perronZ γ L) u := by
    unfold pActB pbActWeight; simp only [hu'.2, ↓reduceIte]; rfl
  have hratio : h3 γ * perronZ γ L u / bellmanOp L γ geomMean3 (perronZ γ L) u =
      1 + pActB γ L u * (A / G - 1) := by
    rw [hpActB_eq, heig, hbel_eq]
    have hden_ne : (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) + ((3 : ℝ) / 2) ^ γ * G ≠ 0 := by
      rw [← hbel_eq]; exact hbel_ne
    field_simp [hden_ne, hG_ne]; ring
  have hz_pos := perronZ_pos_b33 (by omega) γ huU
  have hdef_eq : pbDefect L γ (perronZ γ L) u =
      Real.log (h3 γ * perronZ γ L u / bellmanOp L γ geomMean3 (perronZ γ L) u) := by
    unfold pbDefect
    rw [← Real.log_div (ne_of_gt (h3_pos_b33 γ)) (ne_of_gt (div_pos hbel_pos hz_pos))]
    congr 1; field_simp [ne_of_gt hz_pos, hbel_ne]
  rw [hdef_eq]
  have hpos : 0 < h3 γ * perronZ γ L u / bellmanOp L γ geomMean3 (perronZ γ L) u :=
    div_pos (mul_pos (h3_pos_b33 γ) hz_pos) hbel_pos
  have hlog := Real.log_le_sub_one_of_pos hpos
  rw [hratio] at hlog ⊢
  linarith

private lemma level2_poly_qr_ge_one_third_b33 {q : ℝ} (hq : 29 / 50 ≤ q) :
    (1 / 3 : ℝ) ≤ q * (1 - q + q ^ 2 - q ^ 3 + q ^ 4) := by
  set t := q - 29 / 50
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hq_eq : q = 29 / 50 + t := by dsimp only [t]; ring
  have hid : q * (1 - q + q ^ 2 - q ^ 3 + q ^ 4) - 1 / 3 =
      (54233797 / 937500000 : ℝ) + (793221 / 1250000 : ℝ) * t + (16818 / 25000 : ℝ) * t ^ 2 +
        (511 / 250 : ℝ) * t ^ 3 + (19 / 10 : ℝ) * t ^ 4 + t ^ 5 := by
    rw [hq_eq]; ring
  have hnn : 0 ≤ (54233797 / 937500000 : ℝ) + (793221 / 1250000 : ℝ) * t + (16818 / 25000 : ℝ) * t ^ 2 +
      (511 / 250 : ℝ) * t ^ 3 + (19 / 10 : ℝ) * t ^ 4 + t ^ 5 := by positivity
  linarith

private lemma level2_poly_AG_cube_lt_b33 {q : ℝ} (hq_lo : 29 / 50 ≤ q) (hq_hi : q ≤ 3 / 4) :
    (1 + q ^ 2 + q ^ 4) ^ 3 < (57 / 50 : ℝ) ^ 3 * (27 * q ^ 4 * (1 - q + q ^ 2 - q ^ 3 + q ^ 4)) := by
  set t := q - 29 / 50
  have ht0 : 0 ≤ t := by dsimp only [t]; linarith
  have ht1 : t ≤ 17 / 100 := by dsimp only [t]; linarith
  have hq_eq : q = 29 / 50 + t := by dsimp only [t]; ring
  have hid : (57 / 50 : ℝ) ^ 3 * (27 * q ^ 4 * (1 - q + q ^ 2 - q ^ 3 + q ^ 4)) - (1 + q ^ 2 + q ^ 4) ^ 3 =
      (1763846892569389509 / 244140625000000000000 : ℝ) +
      (5195708424950567769 / 610351562500000000 : ℝ) * t +
      (1108112848670975067 / 48828125000000000 : ℝ) * t ^ 2 +
      (366880127366097 / 12207031250000 : ℝ) * t ^ 3 +
      (393582505898061 / 7812500000000 : ℝ) * t ^ 4 +
      (18878934924243 / 195312500000 : ℝ) * t ^ 5 +
      t ^ 6 * ((164832300037 / 1953125000 : ℝ) -
        (348252477 / 78125000 : ℝ) * t -
        (84286209 / 1250000 : ℝ) * t ^ 2 -
        (377029 / 6250 : ℝ) * t ^ 3 -
        (31503 / 1250 : ℝ) * t ^ 4 -
        (174 / 25 : ℝ) * t ^ 5 - t ^ 6) := by
    rw [hq_eq]; ring
  have ht2 : t ^ 2 ≤ (17 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ ht0 ht1 2
  have ht3 : t ^ 3 ≤ (17 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ ht0 ht1 3
  have ht4 : t ^ 4 ≤ (17 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ ht0 ht1 4
  have ht5 : t ^ 5 ≤ (17 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ ht0 ht1 5
  have ht6 : t ^ 6 ≤ (17 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ ht0 ht1 6
  have htail_nn : 0 ≤ (164832300037 / 1953125000 : ℝ) -
      (348252477 / 78125000 : ℝ) * t - (84286209 / 1250000 : ℝ) * t ^ 2 -
      (377029 / 6250 : ℝ) * t ^ 3 - (31503 / 1250 : ℝ) * t ^ 4 -
      (174 / 25 : ℝ) * t ^ 5 - t ^ 6 := by
    norm_num at ht2 ht3 ht4 ht5 ht6
    linarith
  have hlow_pos : 0 < (1763846892569389509 / 244140625000000000000 : ℝ) +
      (5195708424950567769 / 610351562500000000 : ℝ) * t +
      (1108112848670975067 / 48828125000000000 : ℝ) * t ^ 2 +
      (366880127366097 / 12207031250000 : ℝ) * t ^ 3 +
      (393582505898061 / 7812500000000 : ℝ) * t ^ 4 +
      (18878934924243 / 195312500000 : ℝ) * t ^ 5 := by positivity
  have hprod_nn : 0 ≤ t ^ 6 * ((164832300037 / 1953125000 : ℝ) -
      (348252477 / 78125000 : ℝ) * t - (84286209 / 1250000 : ℝ) * t ^ 2 -
      (377029 / 6250 : ℝ) * t ^ 3 - (31503 / 1250 : ℝ) * t ^ 4 -
      (174 / 25 : ℝ) * t ^ 5 - t ^ 6) := mul_nonneg (pow_nonneg ht0 6) htail_nn
  linarith

private lemma h3_antitone_on_unit_b33 {γ1 γ2 : ℝ} (h12 : γ1 ≤ γ2) (h2 : γ2 ≤ 1) :
    h3 γ2 ≤ h3 γ1 := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  · have hderiv : ∀ x : ℝ, HasDerivAt h3
        (-(Real.log 2) * (2 : ℝ) ^ (-x) + (Real.log ((3 : ℝ) / 2) / 3) * ((3 : ℝ) / 2) ^ x) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => (2 : ℝ) ^ (-y)) (-(Real.log 2) * (2 : ℝ) ^ (-x)) x := by
        have ha := (hasDerivAt_id x).neg
        have hc := HasDerivAt.comp x
          (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) (-x)).hasDerivAt ha
        have hval : (2 : ℝ) ^ (-x) * Real.log 2 * -1 = -(Real.log 2) * (2 : ℝ) ^ (-x) := by ring
        rw [hval] at hc; exact hc
      have h2 : HasDerivAt (fun y : ℝ => ((3 : ℝ) / 2) ^ y / 3)
          ((Real.log ((3 : ℝ) / 2) / 3) * ((3 : ℝ) / 2) ^ x) x := by
        have hc := (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 3 / 2) x).hasDerivAt.div_const 3
        have hval : ((3 : ℝ) / 2) ^ x * Real.log ((3 : ℝ) / 2) / 3 =
            (Real.log ((3 : ℝ) / 2) / 3) * ((3 : ℝ) / 2) ^ x := by ring
        rw [hval] at hc; exact hc
      have htot := h1.add h2
      have hfun : ((fun y : ℝ => (2 : ℝ) ^ (-y)) + (fun y : ℝ => ((3 : ℝ) / 2) ^ y / 3)) = h3 := by
        funext y; simp only [Pi.add_apply]; unfold h3 hGen; norm_num
      rwa [hfun] at htot
    have hcont : ContinuousOn h3 (Set.Icc γ1 γ2) := fun x _ => (hderiv x).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope h3
      (fun x => -(Real.log 2) * (2 : ℝ) ^ (-x) + (Real.log ((3 : ℝ) / 2) / 3) * ((3 : ℝ) / 2) ^ x)
      hlt hcont (fun x _ => hderiv x)
    rw [eq_div_iff (by linarith)] at hslope
    -- Show `h3'(ξ) ≤ 0` for `ξ ≤ 1` since `3 ^ ξ ≤ 3` and `log (3 / 2) < log 2`!
    have hξ1 : ξ ≤ 1 := by linarith [hξ.2]
    have h3le : (3 : ℝ) ^ ξ ≤ 3 := by
      calc (3 : ℝ) ^ ξ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hξ1
        _ = 3 := Real.rpow_one 3
    have hlog_le : Real.log ((3 : ℝ) / 2) ≤ Real.log 2 :=
      Real.log_le_log (by norm_num) (by norm_num)
    have hlog_nn : 0 ≤ Real.log ((3 : ℝ) / 2) := Real.log_nonneg (by norm_num)
    have hpow_rew : ((3 : ℝ) / 2) ^ ξ / 3 = (2 : ℝ) ^ (-ξ) * ((3 : ℝ) ^ ξ / 3) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num)]; ring
    have hd_nonpos : -(Real.log 2) * (2 : ℝ) ^ (-ξ) + (Real.log ((3 : ℝ) / 2) / 3) * ((3 : ℝ) / 2) ^ ξ ≤ 0 := by
      have h1 : (Real.log ((3 : ℝ) / 2) / 3) * ((3 : ℝ) / 2) ^ ξ =
          (2 : ℝ) ^ (-ξ) * (Real.log ((3 : ℝ) / 2) * ((3 : ℝ) ^ ξ / 3)) := by
        linear_combination Real.log ((3 : ℝ) / 2) * hpow_rew
      rw [h1]
      have h2 : Real.log ((3 : ℝ) / 2) * ((3 : ℝ) ^ ξ / 3) ≤ Real.log 2 := by
        calc Real.log ((3 : ℝ) / 2) * ((3 : ℝ) ^ ξ / 3)
            ≤ Real.log ((3 : ℝ) / 2) * 1 := mul_le_mul_of_nonneg_left (by linarith) hlog_nn
          _ = Real.log ((3 : ℝ) / 2) := mul_one _
          _ ≤ Real.log 2 := hlog_le
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-ξ)]
    have hmul : (-(Real.log 2) * (2 : ℝ) ^ (-ξ) + (Real.log ((3 : ℝ) / 2) / 3) * ((3 : ℝ) / 2) ^ ξ) *
        (γ2 - γ1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd_nonpos (by linarith)
    linarith

private lemma h3_seven_tenths_gt_b33 : (6349 / 6000 : ℝ) < h3 (7 / 10) := by
  have hdef : h3 (7 / 10) = (2 : ℝ) ^ (-(7 / 10 : ℝ)) + ((3 : ℝ) / 2) ^ (7 / 10 : ℝ) / 3 := by
    unfold h3 hGen; norm_num
  rw [hdef]
  have h1 : (1231 / 2000 : ℝ) < (2 : ℝ) ^ (-(7 / 10 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_eq_one_div,
      div_lt_div_iff₀ (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _), one_mul]
    have hpow : ((1231 : ℝ) * (2 : ℝ) ^ ((7 : ℝ) / 10)) ^ 10 < (2000 : ℝ) ^ 10 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((7 : ℝ) / 10)) 10,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    by_contra hge
    have hle := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2000) (not_lt.1 hge) 10
    linarith
  have h2 : (166 / 125 : ℝ) < ((3 : ℝ) / 2) ^ (7 / 10 : ℝ) := by
    have hpow : (166 / 125 : ℝ) ^ 10 < (((3 : ℝ) / 2) ^ ((7 : ℝ) / 10)) ^ 10 := by
      rw [← Real.rpow_natCast (((3 : ℝ) / 2) ^ ((7 : ℝ) / 10)) 10,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      norm_num
    by_contra hge
    have hle := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((3 : ℝ) / 2) ^ ((7 : ℝ) / 10)) (not_lt.1 hge) 10
    linarith
  linarith

private lemma level2_stationary_9_23_bound_b33 (γ : ℝ) {πB : ℕ → ℝ}
    (hnn : ∀ u ∈ U3 2, 0 ≤ πB u) (hsum : ∑ u ∈ U3 2, πB u = 1)
    (hstat : ∀ v ∈ U3 2, pbKernelTrans γ 2 πB v = πB v) (hp2_le : pActB γ 2 2 ≤ 2 / 3) :
    πB 2 * pActB γ 2 2 + πB 8 * pActB γ 2 8 ≤ 9 / 23 := by
  have hU2 : U3 2 = ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by decide
  rw [hU2, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5, 7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5, 7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 8} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)),
    Finset.sum_singleton] at hsum
  set a2 := πB 2 * (pActB γ 2 2 / 3)
  set a8 := πB 8 * (pActB γ 2 8 / 3)
  -- Unpack the 6 exact stationarity equations `pbKernelTrans γ 2 πB v = πB v`!
  have hs1 := hstat 1 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
  have hs2 := hstat 2 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
  have hs4 := hstat 4 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
  have hs5 := hstat 5 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
  have hs7 := hstat 7 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
  have hs8 := hstat 8 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
  unfold pbKernelTrans at hs1 hs2 hs4 hs5 hs7 hs8
  have hh1 : half3 2 1 = 5 := by decide
  have hh2 : half3 2 2 = 1 := by decide
  have hh4 : half3 2 4 = 2 := by decide
  have hh5 : half3 2 5 = 7 := by decide
  have hh7 : half3 2 7 = 8 := by decide
  have hh8 : half3 2 8 = 4 := by decide
  have hp1 : parentAct3 2 1 = 2 := by decide
  have hp2 : parentAct3 2 2 = 8 := by decide
  have hp4 : parentAct3 2 4 = 2 := by decide
  have hp5 : parentAct3 2 5 = 8 := by decide
  have hp7 : parentAct3 2 7 = 2 := by decide
  have hp8 : parentAct3 2 8 = 8 := by decide
  rw [hh1, hp1] at hs1; rw [hh2, hp2] at hs2; rw [hh4, hp4] at hs4
  rw [hh5, hp5] at hs5; rw [hh7, hp7] at hs7; rw [hh8, hp8] at hs8
  -- For inactive states `{1, 4, 5, 7}`, `pDblB γ 2 u = 1`; for active states `{2, 8}`, `pDblB = 1 - pActB`!
  have hd1 : pDblB γ 2 1 = 1 :=
    ((pDblB_bounds_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)).2.2.2.2 (by decide)).2
  have hd4 : pDblB γ 2 4 = 1 :=
    ((pDblB_bounds_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)).2.2.2.2 (by decide)).2
  have hd5 : pDblB γ 2 5 = 1 :=
    ((pDblB_bounds_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)).2.2.2.2 (by decide)).2
  have hd7 : pDblB γ 2 7 = 1 :=
    ((pDblB_bounds_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)).2.2.2.2 (by decide)).2
  have hd2 : pDblB γ 2 2 + pActB γ 2 2 = 1 :=
    (pDblB_bounds_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)).2.2.1
  have hd8_pos : 0 < pDblB γ 2 8 :=
    (pDblB_bounds_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)).1
  rw [hd5, mul_one] at hs1
  rw [hd1, mul_one] at hs2
  rw [hd7, mul_one] at hs5
  rw [hd4, mul_one] at hs8
  have hpi2_nn : 0 ≤ πB 2 := hnn 2 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
  have hpi8_nn : 0 ≤ πB 8 := hnn 8 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)
  -- Express all 6 states in terms of `πB 7, a2, a8`: `a2` cancels identically in `∑ πB = 1`!
  have heq5 : πB 5 = πB 7 + a8 := by dsimp only [a8]; linarith
  have heq1 : πB 1 = πB 7 + a2 + a8 := by dsimp only [a2]; linarith
  have heq2 : πB 2 = πB 7 + a2 + 2 * a8 := by dsimp only [a8]; linarith
  have heq4 : πB 4 = πB 7 - a2 + 2 * a8 := by
    have h4 : πB 4 = πB 2 - 2 * a2 := by
      have h2' : πB 2 * pDblB γ 2 2 = πB 2 - 3 * a2 := by dsimp only [a2]; linear_combination πB 2 * hd2
      dsimp only [a2] at hs4 ⊢; linarith
    linarith
  have heq8 : πB 8 = πB 7 - a2 + 3 * a8 := by dsimp only [a8]; linarith
  have hident : 6 * πB 7 + 9 * a8 = 1 := by linarith
  -- Inequality 1: `a2 ≤ πB 7` (from `πB 7 = πB 8 * pDblB γ 2 8 + a2`!)
  have ha2_le_pi7 : a2 ≤ πB 7 := by
    have hprod_nn : 0 ≤ πB 8 * pDblB γ 2 8 := mul_nonneg hpi8_nn (le_of_lt hd8_pos)
    dsimp only [a2] at hs7 ⊢; linarith
  -- Inequality 2: `7 * a2 ≤ 2 * πB 7 + 4 * a8` (from `a2 ≤ (2 / 9) * πB 2` via `pActB γ 2 2 ≤ 2 / 3`!)
  have ha2_le_lin : 7 * a2 ≤ 2 * πB 7 + 4 * a8 := by
    have h1 : 9 * a2 ≤ 2 * πB 2 := by dsimp only [a2]; nlinarith
    linarith
  -- Combine `48 * a2 ≤ 48 * πB 7` + `21 * a2 ≤ 6 * πB 7 + 12 * a8` + `69 * a8` = `9 * (6 * πB 7 + 9 * a8) = 9`!
  have hcomb : 69 * (a2 + a8) ≤ 9 := by linarith
  have htot : πB 2 * pActB γ 2 2 + πB 8 * pActB γ 2 8 = 3 * (a2 + a8) := by dsimp only [a2, a8]; ring
  linarith

/-- **`§4` (`[MG3]` FORMAL BARRIER `#52` — Unified All-`L^q` [`∀ q ∈ (1, ∞]`] Zero-Table Positivity
Obstruction on `U_3(L)`, `∀ L ≥ 2, ∀ γ : ℝ` — & FIRST UNCONDITIONAL CONTINUOUS-INTERVAL ZERO-TABLE
EXPONENTIAL `L^q` BLOWUP ON `∀ γ ∈ [0, 7/10]`, ZERO TABLES, ZERO HYPOTHESES!)**:
1. **Formal Barrier `#52` (Finite `q ∈ (1, ∞)`)**:
   For EVERY `L ≥ 2`, EVERY `γ : ℝ`, and EVERY `q > 1`:
   - Strict pointwise expansion EVERYWHERE: `∀ u ∈ U_3(L), perronZ γ L u < phiPowerMean q γ L (perronZ γ L) u`;
   - Uniform spectral gap `∃ ε > 0` with `(1 + ε)^n * perronZ γ L u ≤ (phiPowerMean q γ L)^[n] (perronZ γ L) u`;
   - **Universal Collatz–Wielandt No-Go**: EVERY positive sub-eigenpair `(y, λ)` of `Φ_L^{(q)}` satisfies
     `1 + ε ≤ λ` (strictly `1 < λ`!);
   - **Universal `L^r`-Norm No-Go (`∀ r ≥ 1`)**: EVERY operator `L^r`-norm bound `‖Φ_L^{(q)} f‖_r ≤ C ‖f‖_r`
     on nonnegative `f` satisfies `1 + ε ≤ C` (strictly `1 < C`!).
2. **Formal Barrier `#52` (`q = ∞`)**:
   Identical strict pointwise expansion, `(1 + ε_∞)^n` exponential growth, universal Collatz–Wielandt
   No-Go (`1 < λ`), and universal `L^r`-norm No-Go (`1 < C`) for `phiMaxMean γ L` (`∀ L ≥ 2, ∀ γ : ℝ`)!
3. **FIRST UNCONDITIONAL CONTINUOUS-INTERVAL ZERO-TABLE EXPONENTIAL `L^q` BLOWUP (`∀ γ ∈ [0, 7/10]`)**:
   - Exact closed-form `L = 2` `perronZ γ 2` formulas (`∀ γ : ℝ`);
   - Exact `9/23` stationary jump-rate bound `π_B(2) pActB(2) + π_B(8) pActB(8) ≤ 9/23` on `γ ∈ [0, 7/10]`;
   - **100% UNCONDITIONAL, ZERO-TABLE, ZERO-HYPOTHESIS EXPONENTIAL `L^q` BLOWUP**:
     `∀ γ ∈ [0, 7/10], ∃ s > 0, ∃ C > 0, ∃ r > 1, ∀ k ≥ 2, ∀ q > 1, ∀ p, KLFeasible3 k γ p → C^{-(q-1)} (r^{q-1})^{k-2} ≤ kappaQ k q p`! -/
theorem formal_barrier_52_all_Lq_positivity_obstruction_and_unconditional_zero_table_interval :
    (∀ (L : ℕ), 2 ≤ L → ∀ (γ q : ℝ), 1 < q →
      (∀ u ∈ U3 L, perronZ γ L u < phiPowerMean q γ L (perronZ γ L) u) ∧
      (∃ ε : ℝ, 0 < ε ∧
        (∀ (n : ℕ), ∀ u ∈ U3 L, (1 + ε) ^ n * perronZ γ L u ≤ (phiPowerMean q γ L)^[n] (perronZ γ L) u) ∧
        (∀ (y : ℕ → ℝ) (lam : ℝ), (∀ u ∈ U3 L, 0 < y u) →
          (∀ u ∈ U3 L, phiPowerMean q γ L y u ≤ lam * y u) → 1 + ε ≤ lam ∧ 1 < lam) ∧
        (∀ (r C : ℝ), 1 ≤ r →
          (∀ f : ℕ → ℝ, (∀ u ∈ U3 L, 0 ≤ f u) →
            (∑ u ∈ U3 L, (phiPowerMean q γ L f u) ^ r) ^ (1 / r) ≤
              C * (∑ u ∈ U3 L, (f u) ^ r) ^ (1 / r)) →
          1 + ε ≤ C ∧ 1 < C))) ∧
    (∀ (L : ℕ), 2 ≤ L → ∀ (γ : ℝ),
      (∀ u ∈ U3 L, perronZ γ L u < phiMaxMean γ L (perronZ γ L) u) ∧
      (∃ ε : ℝ, 0 < ε ∧
        (∀ (n : ℕ), ∀ u ∈ U3 L, (1 + ε) ^ n * perronZ γ L u ≤ (phiMaxMean γ L)^[n] (perronZ γ L) u) ∧
        (∀ (y : ℕ → ℝ) (lam : ℝ), (∀ u ∈ U3 L, 0 < y u) →
          (∀ u ∈ U3 L, phiMaxMean γ L y u ≤ lam * y u) → 1 + ε ≤ lam ∧ 1 < lam) ∧
        (∀ (r C : ℝ), 1 ≤ r →
          (∀ f : ℕ → ℝ, (∀ u ∈ U3 L, 0 ≤ f u) →
            (∑ u ∈ U3 L, (phiMaxMean γ L f u) ^ r) ^ (1 / r) ≤
              C * (∑ u ∈ U3 L, (f u) ^ r) ^ (1 / r)) →
          1 + ε ≤ C ∧ 1 < C))) ∧
    ((∀ γ : ℝ,
        let q : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
        let r : ℝ := 1 - q + q ^ 2 - q ^ 3 + q ^ 4
        let D : ℝ := 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5
        perronZ γ 2 2 = 6 * q / D ∧ perronZ γ 2 1 = 6 * q ^ 2 / D ∧
        perronZ γ 2 5 = 6 * q ^ 3 / D ∧ perronZ γ 2 7 = 6 * q ^ 4 / D ∧
        perronZ γ 2 8 = 6 * r / D ∧ perronZ γ 2 4 = 6 * q * r / D) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ ≤ 7 / 10 →
        ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          (∀ k : ℕ, 2 ≤ k →
            (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - 2)) ∧
          (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 2 ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 2) ≤ kappaQ k q p))) := by
  refine ⟨?_, ?_, ⟨fun γ => perronZ_level2_closed_form_b33 γ, ?_⟩⟩
  · -- Part 1: Barrier `#52` for finite `q > 1`
    intro L hL γ q hq
    have hq_pos : 0 < q := by linarith
    have hne := U3_nonempty_b33 (by omega : 1 ≤ L)
    obtain ⟨v0, hv0A, hv0_nc⟩ := perronZ_nonconst_some_fiber_b33 γ L hL
    have hv0U : v0 ∈ U3 L := (Finset.mem_filter.1 hv0A).1
    have hstrict : ∀ u ∈ U3 L, perronZ γ L u < phiPowerMean q γ L (perronZ γ L) u := by
      intro u hu
      rw [perronZ_eq_phiArith_b33 hL γ hu]
      unfold phiPowerMean; dsimp only
      set P := 2 * 3 ^ (L - 1)
      set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
      have hden : 0 < 1 - p0 ^ P := sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b33 γ)) (p0_lt_one_b33 γ) (by positivity))
      have hp0 : 0 < p0 := p0_pos_b33 γ
      have h1mp0 : 0 < 3 * (1 - p0) := by linarith [p0_lt_one_b33 γ]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      obtain ⟨t0, ht0, ht0_eq⟩ := dbl3_transitive_U3_b33 (by omega) hu hv0U
      refine Finset.sum_lt_sum (fun t _ => ?_) ⟨t0, Finset.mem_range.2 ht0, ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hp0) t)
        split_ifs with hact
        · have hxtU := dbl3_iterate_mem_U3_b33 (by omega) hu t
          have hxtA : (dbl3 L)^[t] u ∈ Act3 L := mem_Act3_iff_b33.2 ⟨(mem_U3_iff_b33.1 hxtU).1, hact⟩
          exact mul_le_mul_of_nonneg_left (powerMean3_ge_arithMean3_b33 hq
            (perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hxtA (r := 0) (by norm_num)))
            (perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hxtA (r := 1) (by norm_num)))
            (perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hxtA (r := 2) (by norm_num)))) (le_of_lt h1mp0)
        · exact le_rfl
      · rw [ht0_eq]
        have hv0_act : v0 % 9 = 2 ∨ v0 % 9 = 8 := (mem_Act3_iff_b33.1 hv0A).2
        simp only [hv0_act, ↓reduceIte]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (powerMean3_gt_arithMean3_b33 hq
          (perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hv0A (r := 0) (by norm_num)))
          (perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hv0A (r := 1) (by norm_num)))
          (perronZ_pos_b33 (by omega) γ (oddLift3_mem_U3_b33 hL hv0A (r := 2) (by norm_num))) hv0_nc) h1mp0)
          (pow_pos hp0 t0)
    -- Extract uniform margin `ε > 0` on finite nonempty `U3 L`!
    set S_eps := (U3 L).image (fun u => (phiPowerMean q γ L (perronZ γ L) u - perronZ γ L u) / perronZ γ L u)
    have hS_ne : S_eps.Nonempty := hne.image _
    set ε := S_eps.min' hS_ne
    have hε_pos : 0 < ε := by
      have hmem := Finset.min'_mem S_eps hS_ne
      rcases Finset.mem_image.1 hmem with ⟨u, hu, heq⟩
      dsimp only [ε]; rw [← heq]
      exact div_pos (sub_pos.2 (hstrict u hu)) (perronZ_pos_b33 (by omega) γ hu)
    have hstep1 : ∀ u ∈ U3 L, (1 + ε) * perronZ γ L u ≤ phiPowerMean q γ L (perronZ γ L) u := by
      intro u hu
      have hle : ε ≤ (phiPowerMean q γ L (perronZ γ L) u - perronZ γ L u) / perronZ γ L u :=
        Finset.min'_le S_eps _ (Finset.mem_image.2 ⟨u, hu, rfl⟩)
      have hz := perronZ_pos_b33 (by omega) γ hu
      have hmul := (le_div_iff₀ hz).1 hle
      linarith
    have hiter : ∀ (n : ℕ), ∀ u ∈ U3 L,
        (1 + ε) ^ n * perronZ γ L u ≤ (phiPowerMean q γ L)^[n] (perronZ γ L) u := by
      intro n; induction n with
      | zero => intro u _; simp
      | succ k ih =>
        intro u hu
        rw [Function.iterate_succ_apply']
        have hpos_z : ∀ x ∈ U3 L, 0 ≤ (1 + ε) ^ k * perronZ γ L x := fun x hx =>
          mul_nonneg (pow_nonneg (by linarith) k) (le_of_lt (perronZ_pos_b33 (by omega) γ hx))
        have hmono := phiPowerMean_mono_b33 (γ := γ) hq_pos hL hpos_z ih hu
        have hsc := phiPowerMean_scale_b33 (s := (1 + ε) ^ k) (γ := γ) hq_pos
          (pow_nonneg (show 0 ≤ 1 + ε by linarith) k) hL
          (fun x hx => le_of_lt (perronZ_pos_b33 (by omega) γ hx)) hu
        have h1 := mul_le_mul_of_nonneg_left (hstep1 u hu) (pow_nonneg (show 0 ≤ 1 + ε by linarith) k)
        rw [pow_succ']
        linarith only [hmono, hsc, h1]
    have hcw : ∀ (y : ℕ → ℝ) (lam : ℝ), (∀ u ∈ U3 L, 0 < y u) →
        (∀ u ∈ U3 L, phiPowerMean q γ L y u ≤ lam * y u) → 1 + ε ≤ lam ∧ 1 < lam := by
      intro y lam hy hsub
      set S_rat := (U3 L).image (fun u => y u / perronZ γ L u)
      have hSr_ne : S_rat.Nonempty := hne.image _
      set m := S_rat.min' hSr_ne
      obtain ⟨u0, hu0, hm_eq⟩ := Finset.mem_image.1 (Finset.min'_mem S_rat hSr_ne)
      have hm_pos : 0 < m := by dsimp only [m]; rw [← hm_eq]; exact div_pos (hy u0 hu0) (perronZ_pos_b33 (by omega) γ hu0)
      have hle_all : ∀ u ∈ U3 L, m * perronZ γ L u ≤ y u := fun u hu =>
        (le_div_iff₀ (perronZ_pos_b33 (by omega) γ hu)).1
          (Finset.min'_le S_rat _ (Finset.mem_image.2 ⟨u, hu, rfl⟩))
      have hm_eq0 : y u0 = m * perronZ γ L u0 := by
        have h := hm_eq; rw [div_eq_iff (ne_of_gt (perronZ_pos_b33 (by omega) γ hu0))] at h; linarith
      have h1 := phiPowerMean_mono_b33 (γ := γ) hq_pos hL
        (fun x hx => mul_nonneg (le_of_lt hm_pos) (le_of_lt (perronZ_pos_b33 (by omega) γ hx))) hle_all hu0
      rw [phiPowerMean_scale_b33 hq_pos (le_of_lt hm_pos) hL
        (fun x hx => le_of_lt (perronZ_pos_b33 (by omega) γ hx)) hu0] at h1
      change m * phiPowerMean q γ L (perronZ γ L) u0 ≤ phiPowerMean q γ L y u0 at h1
      have h2 := hsub u0 hu0
      have h3 := mul_le_mul_of_nonneg_left (hstep1 u0 hu0) (le_of_lt hm_pos)
      rw [mul_left_comm] at h3
      have hmz_pos : 0 < m * perronZ γ L u0 := mul_pos hm_pos (perronZ_pos_b33 (by omega) γ hu0)
      have hle_lam : (1 + ε) * (m * perronZ γ L u0) ≤ lam * (m * perronZ γ L u0) := by
        rw [← hm_eq0] at h3 ⊢; exact le_trans h3 (le_trans h1 h2)
      have hres : 1 + ε ≤ lam := le_of_mul_le_mul_right hle_lam hmz_pos
      exact ⟨hres, by linarith⟩
    have hnorm : ∀ (r C : ℝ), 1 ≤ r →
        (∀ f : ℕ → ℝ, (∀ u ∈ U3 L, 0 ≤ f u) →
          (∑ u ∈ U3 L, (phiPowerMean q γ L f u) ^ r) ^ (1 / r) ≤
            C * (∑ u ∈ U3 L, (f u) ^ r) ^ (1 / r)) →
        1 + ε ≤ C ∧ 1 < C := by
      intro r C hr hbd
      have hr_pos : 0 < r := by linarith
      have hfz := hbd (perronZ γ L) (fun u hu => le_of_lt (perronZ_pos_b33 (by omega) γ hu))
      have hsum_pos : 0 < ∑ u ∈ U3 L, (perronZ γ L u) ^ r :=
        Finset.sum_pos (fun u hu => Real.rpow_pos_of_pos (perronZ_pos_b33 (by omega) γ hu) r) hne
      have hnorm_pos : 0 < (∑ u ∈ U3 L, (perronZ γ L u) ^ r) ^ (1 / r) :=
        Real.rpow_pos_of_pos hsum_pos _
      have hpt : ∀ u ∈ U3 L, (1 + ε) ^ r * (perronZ γ L u) ^ r ≤
          (phiPowerMean q γ L (perronZ γ L) u) ^ r := fun u hu => by
        rw [← Real.mul_rpow (by linarith) (le_of_lt (perronZ_pos_b33 (by omega) γ hu))]
        exact Real.rpow_le_rpow (by positivity [perronZ_pos_b33 (by omega) γ hu]) (hstep1 u hu) (le_of_lt hr_pos)
      have hsum_le : (1 + ε) ^ r * ∑ u ∈ U3 L, (perronZ γ L u) ^ r ≤
          ∑ u ∈ U3 L, (phiPowerMean q γ L (perronZ γ L) u) ^ r := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      have hpow_le := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (by linarith) r) (le_of_lt hsum_pos)) hsum_le (by positivity : (0 : ℝ) ≤ 1 / r)
      rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) r) (le_of_lt hsum_pos),
        ← Real.rpow_mul (by linarith), mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one] at hpow_le
      have hres : 1 + ε ≤ C := le_of_mul_le_mul_right (le_trans hpow_le hfz) hnorm_pos
      exact ⟨hres, by linarith⟩
    exact ⟨hstrict, ⟨ε, hε_pos, hiter, hcw, hnorm⟩⟩
  · -- Part 2: Barrier `#52` for `q = ∞` (`phiMaxMean`)
    intro L hL γ
    have hne := U3_nonempty_b33 (by omega : 1 ≤ L)
    obtain ⟨v0, hv0A, hv0_nc⟩ := perronZ_nonconst_some_fiber_b33 γ L hL
    have hv0U : v0 ∈ U3 L := (Finset.mem_filter.1 hv0A).1
    have hstrict : ∀ u ∈ U3 L, perronZ γ L u < phiMaxMean γ L (perronZ γ L) u := by
      intro u hu
      rw [perronZ_eq_phiArith_b33 hL γ hu]
      unfold phiMaxMean; dsimp only
      set P := 2 * 3 ^ (L - 1)
      set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
      have hden : 0 < 1 - p0 ^ P := sub_pos.2 (pow_lt_one₀ (le_of_lt (p0_pos_b33 γ)) (p0_lt_one_b33 γ) (by positivity))
      have hp0 : 0 < p0 := p0_pos_b33 γ
      have h1mp0 : 0 < 3 * (1 - p0) := by linarith [p0_lt_one_b33 γ]
      refine mul_lt_mul_of_pos_left ?_ (by positivity)
      obtain ⟨t0, ht0, ht0_eq⟩ := dbl3_transitive_U3_b33 (by omega) hu hv0U
      refine Finset.sum_lt_sum (fun t _ => ?_) ⟨t0, Finset.mem_range.2 ht0, ?_⟩
      · refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hp0) t)
        split_ifs
        · exact mul_le_mul_of_nonneg_left (max3_ge_arithMean3_b33 _ _ _) (le_of_lt h1mp0)
        · exact le_rfl
      · rw [ht0_eq]
        have hv0_act : v0 % 9 = 2 ∨ v0 % 9 = 8 := (mem_Act3_iff_b33.1 hv0A).2
        simp only [hv0_act, ↓reduceIte]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (max3_gt_arithMean3_b33 hv0_nc) h1mp0)
          (pow_pos hp0 t0)
    set S_eps := (U3 L).image (fun u => (phiMaxMean γ L (perronZ γ L) u - perronZ γ L u) / perronZ γ L u)
    have hS_ne : S_eps.Nonempty := hne.image _
    set ε := S_eps.min' hS_ne
    have hε_pos : 0 < ε := by
      rcases Finset.mem_image.1 (Finset.min'_mem S_eps hS_ne) with ⟨u, hu, heq⟩
      dsimp only [ε]; rw [← heq]
      exact div_pos (sub_pos.2 (hstrict u hu)) (perronZ_pos_b33 (by omega) γ hu)
    have hstep1 : ∀ u ∈ U3 L, (1 + ε) * perronZ γ L u ≤ phiMaxMean γ L (perronZ γ L) u := by
      intro u hu
      have hle : ε ≤ (phiMaxMean γ L (perronZ γ L) u - perronZ γ L u) / perronZ γ L u :=
        Finset.min'_le S_eps _ (Finset.mem_image.2 ⟨u, hu, rfl⟩)
      have hmul := (le_div_iff₀ (perronZ_pos_b33 (by omega) γ hu)).1 hle
      linarith
    have hiter : ∀ (n : ℕ), ∀ u ∈ U3 L,
        (1 + ε) ^ n * perronZ γ L u ≤ (phiMaxMean γ L)^[n] (perronZ γ L) u := by
      intro n; induction n with
      | zero => intro u _; simp
      | succ k ih =>
        intro u hu
        rw [Function.iterate_succ_apply']
        have hmono := phiMaxMean_mono_b33 (γ := γ) hL ih hu
        have hsc := phiMaxMean_scale_b33 (s := (1 + ε) ^ k) (γ := γ) (L := L) (pow_nonneg (show 0 ≤ 1 + ε by linarith) k) (perronZ γ L) u
        have h1 := mul_le_mul_of_nonneg_left (hstep1 u hu) (pow_nonneg (show 0 ≤ 1 + ε by linarith) k)
        rw [pow_succ']
        linarith only [hmono, hsc, h1]
    have hcw : ∀ (y : ℕ → ℝ) (lam : ℝ), (∀ u ∈ U3 L, 0 < y u) →
        (∀ u ∈ U3 L, phiMaxMean γ L y u ≤ lam * y u) → 1 + ε ≤ lam ∧ 1 < lam := by
      intro y lam hy hsub
      set S_rat := (U3 L).image (fun u => y u / perronZ γ L u)
      have hSr_ne : S_rat.Nonempty := hne.image _
      set m := S_rat.min' hSr_ne
      obtain ⟨u0, hu0, hm_eq⟩ := Finset.mem_image.1 (Finset.min'_mem S_rat hSr_ne)
      have hm_pos : 0 < m := by dsimp only [m]; rw [← hm_eq]; exact div_pos (hy u0 hu0) (perronZ_pos_b33 (by omega) γ hu0)
      have hle_all : ∀ u ∈ U3 L, m * perronZ γ L u ≤ y u := fun u hu =>
        (le_div_iff₀ (perronZ_pos_b33 (by omega) γ hu)).1
          (Finset.min'_le S_rat _ (Finset.mem_image.2 ⟨u, hu, rfl⟩))
      have hm_eq0 : y u0 = m * perronZ γ L u0 := by
        have h := hm_eq; rw [div_eq_iff (ne_of_gt (perronZ_pos_b33 (by omega) γ hu0))] at h; linarith
      have h1 := phiMaxMean_mono_b33 (γ := γ) hL hle_all hu0
      rw [phiMaxMean_scale_b33 (le_of_lt hm_pos) (perronZ γ L) u0] at h1
      change m * phiMaxMean γ L (perronZ γ L) u0 ≤ phiMaxMean γ L y u0 at h1
      have h2 := hsub u0 hu0
      have h3 := mul_le_mul_of_nonneg_left (hstep1 u0 hu0) (le_of_lt hm_pos)
      rw [mul_left_comm] at h3
      have hmz_pos : 0 < m * perronZ γ L u0 := mul_pos hm_pos (perronZ_pos_b33 (by omega) γ hu0)
      have hle_lam : (1 + ε) * (m * perronZ γ L u0) ≤ lam * (m * perronZ γ L u0) := by
        rw [← hm_eq0] at h3 ⊢; exact le_trans h3 (le_trans h1 h2)
      have hres : 1 + ε ≤ lam := le_of_mul_le_mul_right hle_lam hmz_pos
      exact ⟨hres, by linarith⟩
    have hnorm : ∀ (r C : ℝ), 1 ≤ r →
        (∀ f : ℕ → ℝ, (∀ u ∈ U3 L, 0 ≤ f u) →
          (∑ u ∈ U3 L, (phiMaxMean γ L f u) ^ r) ^ (1 / r) ≤
            C * (∑ u ∈ U3 L, (f u) ^ r) ^ (1 / r)) →
        1 + ε ≤ C ∧ 1 < C := by
      intro r C hr hbd
      have hr_pos : 0 < r := by linarith
      have hfz := hbd (perronZ γ L) (fun u hu => le_of_lt (perronZ_pos_b33 (by omega) γ hu))
      have hsum_pos : 0 < ∑ u ∈ U3 L, (perronZ γ L u) ^ r :=
        Finset.sum_pos (fun u hu => Real.rpow_pos_of_pos (perronZ_pos_b33 (by omega) γ hu) r) hne
      have hnorm_pos : 0 < (∑ u ∈ U3 L, (perronZ γ L u) ^ r) ^ (1 / r) :=
        Real.rpow_pos_of_pos hsum_pos _
      have hpt : ∀ u ∈ U3 L, (1 + ε) ^ r * (perronZ γ L u) ^ r ≤
          (phiMaxMean γ L (perronZ γ L) u) ^ r := fun u hu => by
        rw [← Real.mul_rpow (by linarith) (le_of_lt (perronZ_pos_b33 (by omega) γ hu))]
        exact Real.rpow_le_rpow (by positivity [perronZ_pos_b33 (by omega) γ hu]) (hstep1 u hu) (le_of_lt hr_pos)
      have hsum_le : (1 + ε) ^ r * ∑ u ∈ U3 L, (perronZ γ L u) ^ r ≤
          ∑ u ∈ U3 L, (phiMaxMean γ L (perronZ γ L) u) ^ r := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
      have hpow_le := Real.rpow_le_rpow
        (mul_nonneg (Real.rpow_nonneg (by linarith) r) (le_of_lt hsum_pos)) hsum_le (by positivity : (0 : ℝ) ≤ 1 / r)
      rw [Real.mul_rpow (Real.rpow_nonneg (by linarith) r) (le_of_lt hsum_pos),
        ← Real.rpow_mul (by linarith), mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one] at hpow_le
      have hres : 1 + ε ≤ C := le_of_mul_le_mul_right (le_trans hpow_le hfz) hnorm_pos
      exact ⟨hres, by linarith⟩
    exact ⟨hstrict, ⟨ε, hε_pos, hiter, hcw, hnorm⟩⟩
  · -- Part 3b: FIRST UNCONDITIONAL ZERO-TABLE CONTINUOUS-INTERVAL `kappaQ → +∞` (`∀ γ ∈ [0, 7/10]`)!
    intro γ hγ0 hγ7
    set q : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
    set r : ℝ := 1 - q + q ^ 2 - q ^ 3 + q ^ 4
    set D : ℝ := 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5
    have hq0 : 0 < q := p0_pos_b33 γ
    have hq1 : q < 1 := p0_lt_one_b33 γ
    have hD_pos : 0 < D := by dsimp only [D]; positivity
    have hr_pos : 0 < r := by
      dsimp only [r]
      have h1 : 1 - q > 0 := by linarith
      have h2 : q ^ 2 * (1 - q) > 0 := mul_pos (sq_pos_of_pos hq0) h1
      have h3 : q ^ 4 > 0 := by positivity
      linarith
    -- Range `q ∈ (29/50, 3/4]` for `γ ∈ [0, 7/10]`!
    have hq_lo : 29 / 50 < q := by
      have h3lt : (3 : ℝ) ^ ((7 / 10 : ℝ) - 1) < (1 - 29 / 50) / (29 / 50) := by
        have h1 := rpow_three_neg_frac_lt_b33 (a := 3) (b := 10) (by norm_num)
          (num := 21) (den := 29) (by norm_num) (by norm_num) (by norm_num)
        convert h1 using 1 <;> norm_num
      exact q_ge_lower_on_interval_b33 hγ7 h3lt (by norm_num)
    have hq_hi : q ≤ 3 / 4 := by
      dsimp only [q]
      rw [q_eq_inv_one_add_three_rpow_b33]
      have h3ge : (1 / 3 : ℝ) ≤ (3 : ℝ) ^ (γ - 1) := by
        calc (1 / 3 : ℝ) = (3 : ℝ) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
          _ ≤ (3 : ℝ) ^ (γ - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hden : 0 < 1 + (3 : ℝ) ^ (γ - 1) := by positivity
      rw [div_le_iff₀ hden]; linarith
    -- Exact closed-form `L = 2` values!
    obtain ⟨hz2, hz1, hz5, hz7, hz8, hz4⟩ := perronZ_level2_closed_form_b33 γ
    -- Bound `A / G < 57 / 50` at BOTH active states `u = 2` (`{1, 4, 7}`) and `u = 8` (`{2, 5, 8}`)!
    have hAG_common : (1 + q ^ 2 + q ^ 4) / (3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3)) < 57 / 50 := by
      have hden_pos : 0 < 3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3) :=
        mul_pos (by norm_num) (Real.rpow_pos_of_pos (mul_pos (pow_pos hq0 4) hr_pos) _)
      rw [div_lt_iff₀ hden_pos]
      have hcube := level2_poly_AG_cube_lt_b33 (le_of_lt hq_lo) hq_hi
      have hrhs_cube : ((57 / 50 : ℝ) * (3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3))) ^ 3 =
          (57 / 50 : ℝ) ^ 3 * (27 * q ^ 4 * r) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q ^ 4 * r) ^ ((1 : ℝ) / 3)) 3,
          ← Real.rpow_mul (le_of_lt (mul_pos (pow_pos hq0 4) hr_pos))]
        norm_num; ring
      by_contra hge
      have hle := pow_le_pow_left₀ (by positivity) (not_lt.1 hge) 3
      rw [hrhs_cube] at hle
      linarith
    have hAG_at2 :
        arithMean3 (perronZ γ 2 (oddLift3 2 2 0)) (perronZ γ 2 (oddLift3 2 2 1)) (perronZ γ 2 (oddLift3 2 2 2)) /
        geomMean3 (perronZ γ 2 (oddLift3 2 2 0)) (perronZ γ 2 (oddLift3 2 2 1)) (perronZ γ 2 (oddLift3 2 2 2)) =
        (1 + q ^ 2 + q ^ 4) / (3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3)) := by
      have hl0 : oddLift3 2 2 0 = 1 := by decide
      have hl1 : oddLift3 2 2 1 = 4 := by decide
      have hl2 : oddLift3 2 2 2 = 7 := by decide
      rw [hl0, hl1, hl2, hz1, hz4, hz7]
      unfold arithMean3 geomMean3
      have hnum : (6 * q ^ 2 / D + 6 * q * r / D + 6 * q ^ 4 / D) / 3 =
          (6 * q / D) * ((1 + q ^ 2 + q ^ 4) / 3) := by
        dsimp only [r]; field_simp [ne_of_gt hD_pos]; ring
      have hprod : 6 * q ^ 2 / D * (6 * q * r / D) * (6 * q ^ 4 / D) =
          (6 * q / D) ^ 3 * (q ^ 4 * r) := by field_simp [ne_of_gt hD_pos]
      rw [hnum, hprod, Real.mul_rpow (by positivity) (le_of_lt (mul_pos (pow_pos hq0 4) hr_pos)),
        ← Real.rpow_natCast (6 * q / D) 3, ← Real.rpow_mul (by positivity)]
      norm_num
      have h6q_ne : 6 * q / D ≠ 0 := ne_of_gt (by positivity)
      have hden_ne : (q ^ 4 * r) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (mul_pos (pow_pos hq0 4) hr_pos) _)
      field_simp [h6q_ne, hden_ne]
    have hAG_at8 :
        arithMean3 (perronZ γ 2 (oddLift3 2 8 0)) (perronZ γ 2 (oddLift3 2 8 1)) (perronZ γ 2 (oddLift3 2 8 2)) /
        geomMean3 (perronZ γ 2 (oddLift3 2 8 0)) (perronZ γ 2 (oddLift3 2 8 1)) (perronZ γ 2 (oddLift3 2 8 2)) =
        (1 + q ^ 2 + q ^ 4) / (3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3)) := by
      have hl0 : oddLift3 2 8 0 = 2 := by decide
      have hl1 : oddLift3 2 8 1 = 5 := by decide
      have hl2 : oddLift3 2 8 2 = 8 := by decide
      rw [hl0, hl1, hl2, hz2, hz5, hz8]
      unfold arithMean3 geomMean3
      have hnum : (6 * q / D + 6 * q ^ 3 / D + 6 * r / D) / 3 =
          (6 / D) * ((1 + q ^ 2 + q ^ 4) / 3) := by
        dsimp only [r]; field_simp [ne_of_gt hD_pos]; ring
      have hprod : 6 * q / D * (6 * q ^ 3 / D) * (6 * r / D) =
          (6 / D) ^ 3 * (q ^ 4 * r) := by field_simp [ne_of_gt hD_pos]
      rw [hnum, hprod, Real.mul_rpow (by positivity) (le_of_lt (mul_pos (pow_pos hq0 4) hr_pos)),
        ← Real.rpow_natCast (6 / D) 3, ← Real.rpow_mul (by positivity)]
      norm_num
      have h6_ne : 6 / D ≠ 0 := ne_of_gt (by positivity)
      have hden_ne : (q ^ 4 * r) ^ ((1 : ℝ) / 3) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (mul_pos (pow_pos hq0 4) hr_pos) _)
      field_simp [h6_ne, hden_ne]
    -- Show `pActB γ 2 2 ≤ 2 / 3` using `bellmanOp geomMean3 ≤ h3 γ * z 2` and `q * r ≥ 1 / 3`!
    have hpActB2_le : pActB γ 2 2 ≤ 2 / 3 := by
      have hu2A : 2 ∈ Act3 2 := mem_Act3_iff_b33.2 ⟨by norm_num, Or.inl (by norm_num)⟩
      have hu2U : 2 ∈ U3 2 := (Finset.mem_filter.1 hu2A).1
      have hbel_le : bellmanOp 2 γ geomMean3 (perronZ γ 2) 2 ≤ h3 γ * perronZ γ 2 2 := by
        have hdef_nn := (exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.1 (by omega : 2 ≤ 2) γ
          (fun u hu => perronZ_pos_b33 (by omega) γ hu)
          (fun u hu => by
            unfold bellmanOp arithMean3
            have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 2 γ (by omega)).1 u hu
            unfold Aunif3 at h1
            split_ifs at h1 ⊢
            · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_zero, zero_add] at h1
              linarith
            · linarith)).1 2 hu2U
        have hbel_pos : 0 < bellmanOp 2 γ geomMean3 (perronZ γ 2) 2 := by
          have h1 := (pDblB_bounds_b33 (by omega) γ hu2U).1
          unfold pDblB pbDoubleWeight at h1
          exact (div_pos_iff.1 h1).elim (fun h => h.2) (fun h => by
            have : 0 < (2 : ℝ) ^ (-γ) * perronZ γ 2 (dbl3 2 2) :=
              mul_pos (by positivity) (perronZ_pos_b33 (by omega) γ (mem_U3_dbl3_b33 (by omega) hu2U))
            linarith)
        have hz2_pos := perronZ_pos_b33 (by omega) γ hu2U
        have hdef_eq : pbDefect 2 γ (perronZ γ 2) 2 =
            Real.log (h3 γ * perronZ γ 2 2 / bellmanOp 2 γ geomMean3 (perronZ γ 2) 2) := by
          unfold pbDefect
          rw [← Real.log_div (ne_of_gt (h3_pos_b33 γ)) (ne_of_gt (div_pos hbel_pos hz2_pos))]
          congr 1; field_simp [ne_of_gt hz2_pos, ne_of_gt hbel_pos]
        rw [hdef_eq] at hdef_nn
        have h1 : 1 ≤ h3 γ * perronZ γ 2 2 / bellmanOp 2 γ geomMean3 (perronZ γ 2) 2 := by
          by_contra hlt
          have hlog_neg := Real.log_neg (div_pos (mul_pos (h3_pos_b33 γ) hz2_pos) hbel_pos) (not_le.1 hlt)
          linarith
        exact (one_le_div hbel_pos).1 h1
      have hdbl_ge : q * r ≤ pDblB γ 2 2 := by
        unfold pDblB pbDoubleWeight
        have hd2 : dbl3 2 2 = 4 := by decide
        rw [hd2]
        have hnum : (2 : ℝ) ^ (-γ) * perronZ γ 2 4 = (q * r) * (h3 γ * perronZ γ 2 2) := by
          have hD_ne : D ≠ 0 := ne_of_gt hD_pos
          have hh := ne_of_gt (h3_pos_b33 γ)
          change (2 : ℝ) ^ (-γ) * perronZ γ 2 4 = (q * r) * (h3 γ * perronZ γ 2 2)
          rw [show perronZ γ 2 4 = 6 * q * r / D from hz4, show perronZ γ 2 2 = 6 * q / D from hz2]
          have h2q : (2 : ℝ) ^ (-γ) = q * h3 γ := by dsimp only [q]; field_simp [hh]
          rw [h2q]; field_simp [hD_ne]
        have hbel_pos : 0 < bellmanOp 2 γ geomMean3 (perronZ γ 2) 2 := by
          have h1 := (pDblB_bounds_b33 (by omega) γ hu2U).1
          unfold pDblB pbDoubleWeight at h1
          exact (div_pos_iff.1 h1).elim (fun h => h.2) (fun h => by
            have : 0 < (2 : ℝ) ^ (-γ) * perronZ γ 2 (dbl3 2 2) :=
              mul_pos (by positivity) (perronZ_pos_b33 (by omega) γ (mem_U3_dbl3_b33 (by omega) hu2U))
            linarith)
        rw [hnum, le_div_iff₀ hbel_pos]
        exact mul_le_mul_of_nonneg_left hbel_le (mul_nonneg (le_of_lt hq0) (le_of_lt hr_pos))
      have hsum1 := (pDblB_bounds_b33 (by omega) γ hu2U).2.2.1
      have hqr := level2_poly_qr_ge_one_third_b33 (le_of_lt hq_lo)
      linarith
    -- Obtain unconditional `(πB, φ)` at `L = 2` from `§2`!
    obtain ⟨πB, hπB_pos, hπB_sum, hπB_stat, _, _, ⟨φ, hφ⟩⟩ :=
      (unconditional_pb_excursion_factorization_strictly_positive_stationary_and_exact_poisson 2 (by omega) γ).2.2
    set dbar := ∑ w ∈ U3 2, πB w * pbDefect 2 γ (perronZ γ 2) w
    -- Bound `dbar ≤ 63 / 1150`!
    have hdbar_le : dbar ≤ 63 / 1150 := by
      have hU2 : U3 2 = ({1, 2, 4, 5, 7, 8} : Finset ℕ) := by decide
      have heig_bell : ∀ u ∈ U3 2, bellmanOp 2 γ arithMean3 (perronZ γ 2) u = h3 γ * perronZ γ 2 u := by
        intro u hu
        unfold bellmanOp arithMean3
        have h1 := (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 2 γ (by omega)).1 u hu
        unfold Aunif3 at h1
        split_ifs at h1 ⊢
        · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_zero, zero_add] at h1
          linarith
        · linarith
      have hdef0 := (exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.1 (by omega : 2 ≤ 2) γ
        (fun u hu => perronZ_pos_b33 (by omega) γ hu) heig_bell).2.1
      have hd1 : pbDefect 2 γ (perronZ γ 2) 1 = 0 := hdef0 1 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩) (by decide)
      have hd4 : pbDefect 2 γ (perronZ γ 2) 4 = 0 := hdef0 4 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩) (by decide)
      have hd5 : pbDefect 2 γ (perronZ γ 2) 5 = 0 := hdef0 5 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩) (by decide)
      have hd7 : pbDefect 2 γ (perronZ γ 2) 7 = 0 := hdef0 7 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩) (by decide)
      have hdbar_eq : dbar = πB 2 * pbDefect 2 γ (perronZ γ 2) 2 + πB 8 * pbDefect 2 γ (perronZ γ 2) 8 := by
        dsimp only [dbar]
        rw [hU2, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5, 7, 8} : Finset ℕ)),
          Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5, 7, 8} : Finset ℕ)),
          Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5, 7, 8} : Finset ℕ)),
          Finset.sum_insert (by decide : (5 : ℕ) ∉ ({7, 8} : Finset ℕ)),
          Finset.sum_insert (by decide : (7 : ℕ) ∉ ({8} : Finset ℕ)),
          Finset.sum_singleton, hd1, hd4, hd5, hd7, mul_zero, mul_zero, mul_zero, mul_zero]
        ring
      have hd2 := pbDefect_le_pActB_mul_AG_sub_one_b33 (L := 2) (by omega) γ
        (mem_Act3_iff_b33.2 ⟨by norm_num, Or.inl (by norm_num)⟩ : 2 ∈ Act3 2)
      have hd8 := pbDefect_le_pActB_mul_AG_sub_one_b33 (L := 2) (by omega) γ
        (mem_Act3_iff_b33.2 ⟨by norm_num, Or.inr (by norm_num)⟩ : 8 ∈ Act3 2)
      dsimp only at hd2 hd8
      rw [hAG_at2] at hd2
      rw [hAG_at8] at hd8
      have hpi2_nn : 0 ≤ πB 2 := le_of_lt (hπB_pos 2 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩))
      have hpi8_nn : 0 ≤ πB 8 := le_of_lt (hπB_pos 8 (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩))
      have hp2_nn : 0 ≤ pActB γ 2 2 :=
        le_of_lt ((pDblB_bounds_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)).2.2.2.1
          (mem_Act3_iff_b33.2 ⟨by norm_num, Or.inl (by norm_num)⟩)).1
      have hp8_nn : 0 ≤ pActB γ 2 8 :=
        le_of_lt ((pDblB_bounds_b33 (by omega) γ (mem_U3_iff_b33.2 ⟨by norm_num, by norm_num⟩)).2.2.2.1
          (mem_Act3_iff_b33.2 ⟨by norm_num, Or.inr (by norm_num)⟩)).1
      have h923 := level2_stationary_9_23_bound_b33 γ (fun u hu => le_of_lt (hπB_pos u hu)) hπB_sum hπB_stat hpActB2_le
      have hprod2 : πB 2 * pbDefect 2 γ (perronZ γ 2) 2 ≤ πB 2 * pActB γ 2 2 * (7 / 50 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hd2 hpi2_nn
        have h2 : pActB γ 2 2 * ((1 + q ^ 2 + q ^ 4) / (3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3)) - 1) ≤
            pActB γ 2 2 * (7 / 50 : ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hAG_common]) hp2_nn
        have h3 : πB 2 * (pActB γ 2 2 * ((1 + q ^ 2 + q ^ 4) / (3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3)) - 1)) ≤
            πB 2 * pActB γ 2 2 * (7 / 50 : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hpi2_nn
        exact le_trans h1 h3
      have hprod8 : πB 8 * pbDefect 2 γ (perronZ γ 2) 8 ≤ πB 8 * pActB γ 2 8 * (7 / 50 : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hd8 hpi8_nn
        have h2 : pActB γ 2 8 * ((1 + q ^ 2 + q ^ 4) / (3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3)) - 1) ≤
            pActB γ 2 8 * (7 / 50 : ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hAG_common]) hp8_nn
        have h3 : πB 8 * (pActB γ 2 8 * ((1 + q ^ 2 + q ^ 4) / (3 * (q ^ 4 * r) ^ ((1 : ℝ) / 3)) - 1)) ≤
            πB 8 * pActB γ 2 8 * (7 / 50 : ℝ) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hpi8_nn
        exact le_trans h1 h3
      rw [hdbar_eq]
      linarith only [hprod2, hprod8, h923]
    -- Certify `1 < h3 γ * Real.exp (-dbar)` via `1 - dbar ≤ exp(-dbar)` + `h3 γ ≥ h3 (7/10) > 6349/6000`!
    have hlam : 1 < h3 γ * Real.exp (-dbar) := by
      have hh3_gt : (6349 / 6000 : ℝ) < h3 γ :=
        lt_of_lt_of_le h3_seven_tenths_gt_b33 (h3_antitone_on_unit_b33 hγ7 (by norm_num))
      have hexp : 1 - dbar ≤ Real.exp (-dbar) := by linarith only [Real.add_one_le_exp (-dbar)]
      have h1md : (1087 / 1150 : ℝ) ≤ 1 - dbar := by linarith only [hdbar_le]
      have hprod : (1 : ℝ) < (6349 / 6000 : ℝ) * (1087 / 1150 : ℝ) := by norm_num
      have hstep : (6349 / 6000 : ℝ) * (1087 / 1150 : ℝ) < h3 γ * Real.exp (-dbar) := by
        have h1 : (6349 / 6000 : ℝ) * (1087 / 1150 : ℝ) < h3 γ * (1087 / 1150 : ℝ) :=
          mul_lt_mul_of_pos_right hh3_gt (by norm_num)
        have h2 : h3 γ * (1087 / 1150 : ℝ) ≤ h3 γ * Real.exp (-dbar) :=
          mul_le_mul_of_nonneg_left (le_trans h1md hexp) (le_of_lt (h3_pos_b33 γ))
        exact lt_of_lt_of_le h1 h2
      exact lt_trans hprod hstep
    exact exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2 (L := 2) (by omega) γ dbar
      (fun u hu => perronZ_pos_b33 (by omega) γ hu) (fun u hu => le_of_eq (hφ u hu)) hlam

/-! ============================================================================================
    §5. Grand Capstone Master Theorem Unifying §§1–4
    ============================================================================================ -/

/-- **Batch 33 Grand Capstone Master Theorem (`100%` Pure Theory, ZERO Finite Tables!)**:
Unifies in one theorem:
1. **`§1`**: Universal finite-state geometric-contraction stationary distribution & exact Neumann-series
   Poisson potential engine (`∀` nonempty finite `S`, row-stochastic `K`, `dobrushinTV (K^m) < 1`);
2. **`§2`**: Exact excursion renewal factorization `I - P_B = (I - D_B)(I - M_B)` & **UNCONDITIONAL**
   strictly positive unique `π_B` + exact unique-up-to-constant Poisson potential `φ` for `P_B` on
   `U_3(L)` (`∀ L ≥ 2, ∀ γ : ℝ`);
3. **`§3`**: **THE ONE-HYPOTHESIS PURE-ENTROPY ZERO-TABLE GLOBAL DESCENT KNOCKOUT**
   (`∀ γ ∈ [0, 1), (∃ CH, ∀ L ≥ 2, shannonH γ L ≤ CH) → kappaQ k q p → +∞`), `L^2` / `L^∞` /
   wavelet-shell bridges, exact Pillar 1 ↔ Pillar 3 `L^2` reconciliation, & exact `1`-line Bloch
   factorization wiring Stage 638's `3`-step Bloch bound to `kappaQ → +∞` on `γ ∈ [0, 94/100]`;
4. **`§4`**: **`[MG3]` FORMAL BARRIER `#52`** (unified all-`L^q` `q ∈ (1, ∞]` zero-table positivity
   obstruction on `U_3(L)`, `∀ L ≥ 2, ∀ γ : ℝ`) AND the **FIRST `100%` UNCONDITIONAL CONTINUOUS-INTERVAL
   ZERO-TABLE EXPONENTIAL `L^q` BLOWUP (`∀ γ ∈ [0, 7/10]`, ZERO TABLES, ZERO HYPOTHESES!)**. -/
theorem unconditional_pb_stationary_poisson_one_hypothesis_knockout_barrier52_and_zero_table_interval_master :
    (∀ (S : Finset ℕ), S.Nonempty → ∀ (K : ℕ → ℕ → ℝ),
      (∀ u ∈ S, ∀ w ∈ S, 0 ≤ K u w) →
      (∀ u ∈ S, ∑ w ∈ S, K u w = 1) →
      ∀ (m : ℕ), 1 ≤ m →
      dobrushinTV S (markovPow S K m) < 1 →
      ∃ π : ℕ → ℝ,
        (∀ w ∈ S, 0 ≤ π w) ∧ (∑ w ∈ S, π w = 1) ∧
        (∀ w ∈ S, markovPush S K π w = π w) ∧
        (∀ h : ℕ → ℝ, ∑ w ∈ S, π w * h w = 0 →
          ∃ ψ : ℕ → ℝ, ∀ u ∈ S, ψ u - ∑ w ∈ S, K u w * ψ w = h u)) ∧
    (∀ (L : ℕ), 2 ≤ L → ∀ (γ : ℝ),
      ∃ πB : ℕ → ℝ,
        (∀ u ∈ U3 L, 0 < πB u) ∧ (∑ u ∈ U3 L, πB u = 1) ∧
        (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) ∧
        (∃ φ : ℕ → ℝ, ∀ u ∈ U3 L,
          φ u - pbKernelOp L γ (perronZ γ L) φ u =
            (∑ w ∈ U3 L, πB w * pbDefect L γ (perronZ γ L) w) - pbDefect L γ (perronZ γ L) u)) ∧
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      (∃ CH : ℝ, ∀ L : ℕ, 2 ≤ L → shannonH γ L ≤ CH) →
      ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) ∧
    ((∀ (L : ℕ), 2 ≤ L → ∀ (γ q : ℝ), 1 < q →
        (∀ u ∈ U3 L, perronZ γ L u < phiPowerMean q γ L (perronZ γ L) u) ∧
        (∀ u ∈ U3 L, perronZ γ L u < phiMaxMean γ L (perronZ γ L) u)) ∧
      (∀ γ : ℝ, 0 ≤ γ → γ ≤ 7 / 10 →
        ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 2 ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 2) ≤ kappaQ k q p)) := by
  refine ⟨?_, ?_, one_hypothesis_pure_entropy_zero_table_knockout_and_l2_wavelet_bloch_bridges.1, ?_⟩
  · intro S hS K hnn hrow m hm hdob
    obtain ⟨π, hπ_nn, hπ_sum, hπ_stat, _, _, _, hpois⟩ :=
      (universal_finite_state_geometric_ergodicity_stationary_and_poisson_potential S hS K hnn hrow m hm).2 hdob
    exact ⟨π, hπ_nn, hπ_sum, hπ_stat, fun h hh => let ⟨ψ, hψ, _⟩ := hpois h hh; ⟨ψ, hψ⟩⟩
  · intro L hL γ
    obtain ⟨πB, hpos, hsum, hstat, _, _, hdef⟩ :=
      (unconditional_pb_excursion_factorization_strictly_positive_stationary_and_exact_poisson L hL γ).2.2
    exact ⟨πB, hpos, hsum, hstat, hdef⟩
  · refine ⟨fun L hL γ q hq =>
      ⟨(formal_barrier_52_all_Lq_positivity_obstruction_and_unconditional_zero_table_interval.1 L hL γ q hq).1,
       (formal_barrier_52_all_Lq_positivity_obstruction_and_unconditional_zero_table_interval.2.1 L hL γ).1⟩,
      fun γ hγ0 hγ7 => ?_⟩
    obtain ⟨s, hs, C, hC, r, hr, _, hkq⟩ :=
      formal_barrier_52_all_Lq_positivity_obstruction_and_unconditional_zero_table_interval.2.2.2 γ hγ0 hγ7
    exact ⟨s, hs, C, hC, r, hr, hkq⟩

end UnconditionalPBStationaryPoissonOneHypothesisEntropyKnockoutBarrier52AndZeroTableIntervals

end
