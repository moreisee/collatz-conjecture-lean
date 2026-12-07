module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 (Batch 30 — `[LT3]` + `[LU3]` + `[LV3]` + `[LW3]` + `[LX3]` `μ_z`):
# Universal All-`γ` Harnack Fiber Monotonicity, Exact Telescoping Shannon-Entropy Master Sum
# & Zero-Table Lemma (A) Knockout Bridge, Formal Barriers `#44` & `#45`, `2`-Line Pinsker
# Residual Bound, Exact `2`-Term `W_{L-1}` Poisson Decomposition, & Time-Reversal `Q_L = A_0 + A_1`
# Factorization with Unconditional `‖A_0‖_∞ < 0.937`, `K_L`, and `L`-Step Rank-`1` Coalescence

This 100% pure-theory, ZERO-TABLE module builds directly on spliced Stages 594, 599, 610, and 618
to formalize the complete Pillar 3 analytic infrastructure of Reports `LT`, `LU`, `LV`, and `LW`:

1. **`§1` (`[LT3A]` — Unconditional All-`γ` Harnack Fiber Monotonicity & `[2/7, 11/7]` Envelope)**:
   - Proves strict positivity `0 < perronZ γ L u` (`∀ L ≥ 1, ∀ γ : ℝ, ∀ u ∈ U_3(L)`).
   - Proves via the discrete resolvent minimum principle that for EVERY `γ : ℝ` and EVERY `L ≥ 3`,
     `0 < harnackMin γ 2 ≤ harnackMin γ (L - 1) ≤ harnackMin γ L ≤ 1 ≤ harnackMax γ L ≤ harnackMax γ (L - 1)`.
   - Proves the exact closed-form `L = 2` fiber ratios for ALL `γ : ℝ`, establishing the universal
     `[2/7, 11/7]` envelope for EVERY `γ ≤ 1` and EVERY `L ≥ 2`, with exact rational attainment
     `harnackMin 1 2 = 2 / 7` and `harnackMax 1 2 = 11 / 7` at `γ = 1`.

2. **`§2` (`[LT3B]` + `[LU3A]` — Exact `z_L`-Cancelled `χ²` Domination, Telescoping Harnack-Shannon
   Master Sum, & End-to-End Zero-Table Conditional Knockout Bridge)**:
   - Proves `⟨π_z, d_B^{(L)}⟩ ≤ ((3/2)^γ / (3 h_3(γ))) · revKL γ L ≤ ((3/2)^γ / (3 h_3(γ))) · E[(Δ_L z)^2 / z_L]`.
   - Proves `-log t + t - 1 ≤ (1/c)(t log t - t + 1)` (`∀ 0 < c ≤ 1, t ≥ c`), yielding
     `revKL γ L ≤ (1 / harnackMin γ L) · fwdKL γ L ≤ (1 / harnackMin γ 2) · fwdKL γ L`,
     exact telescoping `fwdKL γ L = shannonH γ L - shannonH γ (L - 1)`, `shannonH γ N ≤ log(l2SqU3 N z_N)`,
     and the **Harnack-Shannon Master Sum** `∑_{L=2}^N ⟨π_z, d_B^{(L)}⟩ ≤ C(γ) · shannonH γ N ≤ C(γ) · log ‖z_N‖_2^2`.
   - Connects directly to Stage 618's Zero-Error Doob-`h` Bridge: sublinear entropy `H(z_N) = o(N)`
     (in particular Tao Prop 1.17 poly-`L^2` `‖z_N‖_2^2 ≤ C N^α`) + Lemma (B) unconditionally forces
     exponential `kappaQ k q p → +∞` for ALL `γ < 1, q > 1` with ZERO finite tables!

3. **`§3` (`[LU3B]` — Formal Barrier `#44` & `2`-Line Pinsker `1`-Step Residual Bound)**:
   - **Formal Barrier `#44`**: Proves exact Ruelle dual tilt excess
     `⟨π_z, ruelleDualGz⟩ = log(h_3(γ)) + ((3/2)^γ / (3 h_3(γ))) · fwdKL γ L ≥ log(h_3(γ))`
     (strictly `>` at `L = 2, γ = 1`).
   - Proves exact `3`-point Pinsker `(1/2) ∑ |q_j - 1/3| ≤ √(KL(q ‖ unif) / 2)`, the pointwise
     Pinsker residual bound, AND the closed-form global bound
     `res_1 ≤ ((3/2)^γ / (3 h_3(γ))) · (fwdKL / harnackMin γ 2 + √(fwdKL / 2))`.

4. **`§4` (`[LV3]` — Exact `2`-Term `W_{L-1}` Poisson Decomposition & Formal Barrier `#45`)**:
   - Proves `-⟨δ_L, φ⟩ = T_fib + T_coarse` for EVERY `φ : ℕ → ℝ` (and `dbar - ⟨π_z, d_B⟩ = T_fib + T_coarse`
     for every `P_B`-Poisson solution), plus the quantitative `‖Δ_L φ‖_∞, ‖φ‖_∞` bound on `|T_fib + T_coarse|`.
   - **Formal Barrier `#45`**: Proves exact `W_{L-1}` active-branch annihilation
     `pbKernelOp L γ (perronZ γ L) f u = pDblB γ L u * f (dbl3 L u)` for every `f ∈ W_{L-1}`,
     with `pDblB γ L u = 1` on every inactive state (including `(3^L - 1) / 2`).

5. **`§5` (`[LW3]` + `[LX3]` `μ_z` — Exact Time-Reversal `Q_L = A_0 + A_1` Factorization,
   Unconditional Harnack Contraction `‖A_0‖_∞ < 937/1000`, `K_L := (I - A_0)^{-1} A_1`,
   Exact Left Eigenvector `μ_z = π_z · p_{act, B}`, Non-Circular `K_L^m` Bound, & Exact `L`-Step
   Rank-`1` Coalescence of `R_0`)**.
-/

@[expose] public section

namespace UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL

open scoped BigOperators
open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
open GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths
open ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths

/-! ============================================================================================
    §0. Public Definitions & Compact Private `U_3(L)` Arithmetic Helpers
    ============================================================================================ -/

/-- Fiber ratio `t_L(u) := z_L(u) / z_{L-1}(u mod 3^{L-1})` of the `3`-adic Perron vector `perronZ`. -/
noncomputable def fiberRatio (γ : ℝ) (L u : ℕ) : ℝ :=
  perronZ γ L u / perronZ γ (L - 1) (u % 3 ^ (L - 1))

/-- Exact level-`L` Harnack minimum fiber ratio `t_min(L, γ) = min_{u ∈ U_3(L)} fiberRatio γ L u`. -/
noncomputable def harnackMin (γ : ℝ) (L : ℕ) : ℝ :=
  if h : (U3 L).Nonempty then (U3 L).inf' h (fiberRatio γ L) else 0

/-- Exact level-`L` Harnack maximum fiber ratio `t_max(L, γ) = max_{u ∈ U_3(L)} fiberRatio γ L u`. -/
noncomputable def harnackMax (γ : ℝ) (L : ℕ) : ℝ :=
  if h : (U3 L).Nonempty then (U3 L).sup' h (fiberRatio γ L) else 0

/-- Normalized Perron probability distribution `π_z(u) := z_L(u) / |U_3(L)|` on `U_3(L)`. -/
noncomputable def piZ (γ : ℝ) (L u : ℕ) : ℝ :=
  perronZ γ L u / ((U3 L).card : ℝ)

/-- Shannon entropy `H(z_L) := (1 / |U_3(L)|) ∑_{u ∈ U_3(L)} z_L(u) log z_L(u)`. -/
noncomputable def shannonH (γ : ℝ) (L : ℕ) : ℝ :=
  (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, perronZ γ L u * Real.log (perronZ γ L u)

/-- Fiber forward-KL increment `D_L := (1 / |U_3(L)|) ∑_{u ∈ U_3(L)} z_L(u) log(z_L(u) / z_{L-1}(u mod 3^{L-1}))`. -/
noncomputable def fwdKL (γ : ℝ) (L : ℕ) : ℝ :=
  (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, perronZ γ L u * Real.log (fiberRatio γ L u)

/-- Fiber reverse-KL divergence `R_L := E_{U_3(L-1)}[z_{L-1}(v) log(AM_3 / GM_3)]`. -/
noncomputable def revKL (γ : ℝ) (L : ℕ) : ℝ :=
  (1 / ((U3 (L - 1)).card : ℝ)) * ∑ v ∈ U3 (L - 1),
    perronZ γ (L - 1) v *
      Real.log (perronZ γ (L - 1) v /
        geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                  (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                  (perronZ γ L (v + 2 * 3 ^ (L - 1))))

/-- Tilted Perron doubling transition probability `p_{dbl, T}(u) := 2^{-γ} z_L(2u) / (h_3(γ) z_L(u))`. -/
noncomputable def pDblT (γ : ℝ) (L u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) / (h3 γ * perronZ γ L u)

/-- Tilted Perron active transition probability `p_{act, T}(u) := 1_{Act}(u) (3/2)^γ AM_3 / (h_3(γ) z_L(u))`. -/
noncomputable def pActT (γ : ℝ) (L u : ℕ) : ℝ :=
  if u % 9 = 2 ∨ u % 9 = 8 then
    ((3 : ℝ) / 2) ^ γ *
      arithMean3 (perronZ γ L (oddLift3 L u 0))
                 (perronZ γ L (oddLift3 L u 1))
                 (perronZ γ L (oddLift3 L u 2)) /
      (h3 γ * perronZ γ L u)
  else 0

/-- `P_B` doubling branch probability `p_{dbl, B}(u) := a_B(u) / (a_B(u) + b_B(u))`. -/
noncomputable def pDblB (γ : ℝ) (L u : ℕ) : ℝ :=
  pbDoubleWeight L γ (perronZ γ L) u / bellmanOp L γ geomMean3 (perronZ γ L) u

/-- `P_B` active branch probability `p_{act, B}(u) := b_B(u) / (a_B(u) + b_B(u))`. -/
noncomputable def pActB (γ : ℝ) (L u : ℕ) : ℝ :=
  pbActWeight L γ (perronZ γ L) u / bellmanOp L γ geomMean3 (perronZ γ L) u

/-- Ruelle dual functional `G_z(u)` of the tilted `P_z` policy (Formal Barrier `#44`). -/
noncomputable def ruelleDualGz (γ : ℝ) (L u : ℕ) : ℝ :=
  pDblT γ L u * Real.log ((2 : ℝ) ^ (-γ) / pDblT γ L u) +
    if u % 9 = 2 ∨ u % 9 = 8 then
      pActT γ L u * Real.log (((3 : ℝ) / 2) ^ γ / pActT γ L u)
    else 0

/-- Adjoint Markov pushforward `(P_B^T μ)(v)` on `U_3(L)`. -/
noncomputable def pbKernelTrans (γ : ℝ) (L : ℕ) (μ : ℕ → ℝ) (v : ℕ) : ℝ :=
  μ (half3 L v) * pDblB γ L (half3 L v) +
    μ (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3)

/-- Time-reversal doubling operator `(A_0 f)(v) := p_0 · exp(d_B(2^{-1} v)) · f(2^{-1} v)`. -/
noncomputable def opA0Q (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (v : ℕ) : ℝ :=
  ((2 : ℝ) ^ (-γ) / h3 γ) *
    Real.exp (pbDefect L γ (perronZ γ L) (half3 L v)) * f (half3 L v)

/-- Time-reversal active operator `(A_1 f)(v) := (1 - p_0) · (GM(v)/z_L(v)) · exp(d_B(u_2(v))) · f(u_2(v))`. -/
noncomputable def opA1Q (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (v : ℕ) : ℝ :=
  (((3 : ℝ) / 2) ^ γ / (3 * h3 γ)) *
    (geomMean3 (perronZ γ L (v % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)))
               (perronZ γ L (v % 3 ^ (L - 1) + 1 * 3 ^ (L - 1)))
               (perronZ γ L (v % 3 ^ (L - 1) + 2 * 3 ^ (L - 1))) / perronZ γ L v) *
    Real.exp (pbDefect L γ (perronZ γ L) (parentAct3 L v)) * f (parentAct3 L v)

/-- Exact time-reversal Radon–Nikodym operator `Q_L = A_0 + A_1` on `U_3(L)`. -/
noncomputable def opQL (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (v : ℕ) : ℝ :=
  opA0Q γ L f v + opA1Q γ L f v

/-- Exact finite-sum resolvent operator `K_L := (I - A_0)^{-1} A_1` on `U_3(L)`. -/
noncomputable def opKL (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (v : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let c0 : ℕ → ℝ := fun w => ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L w))
  let orbProd : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, c0 ((half3 L)^[j] v)
  (1 / (1 - orbProd P)) * ∑ n ∈ Finset.range P, orbProd n * opA1Q γ L f ((half3 L)^[n] v)

/-- Unperturbed coalescing IFS operator `R_0 := (I - P_0)^{-1} P_1` on `U_3(L)`. -/
noncomputable def opR0 (γ : ℝ) (L : ℕ) (f : ℕ → ℝ) (v : ℕ) : ℝ :=
  let P := 2 * 3 ^ (L - 1)
  let p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  ((1 - p0) / (1 - p0 ^ P)) * ∑ n ∈ Finset.range P, p0 ^ n * f (parentAct3 L ((half3 L)^[n] v))

/-! ### Private Arithmetic, Fiber, & Algebra Helpers -/

private lemma pow_three_pos_b30 (k : ℕ) : 0 < 3 ^ k := by positivity

private lemma pow_three_odd_b30 (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow_three_succ_pred_b30 {k : ℕ} (hk : 1 ≤ k) : 3 ^ k = 3 * 3 ^ (k - 1) := by
  have h : k = 1 + (k - 1) := by omega
  conv_lhs => rw [h, pow_add]
  norm_num

private lemma three_dvd_pow_three_b30 {k : ℕ} (hk : 1 ≤ k) : 3 ∣ 3 ^ k :=
  ⟨3 ^ (k - 1), pow_three_succ_pred_b30 hk⟩

private lemma nine_dvd_pow_three_b30 {k : ℕ} (hk : 2 ≤ k) : 9 ∣ 3 ^ k := by
  refine ⟨3 ^ (k - 2), ?_⟩
  have h : k = 2 + (k - 2) := by omega
  conv_lhs => rw [h, pow_add]
  norm_num

private lemma pow_three_dvd_b30 {a b : ℕ} (hab : a ≤ b) : 3 ^ a ∣ 3 ^ b := by
  refine ⟨3 ^ (b - a), ?_⟩
  rw [← pow_add, Nat.add_sub_of_le hab]

private lemma mem_U3_iff_b30 {k u : ℕ} : u ∈ U3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 := by
  simp [U3, Um]

private lemma mem_Act3_iff_b30 {k u : ℕ} :
    u ∈ Act3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  simp [Act3, U3, Um, and_assoc]

private lemma U3_nonempty_b30 {k : ℕ} (hk : 1 ≤ k) : (U3 k).Nonempty := by
  refine ⟨1, mem_U3_iff_b30.2 ⟨?_, by decide⟩⟩
  calc (1 : ℕ) < 3 ^ 1 := by norm_num
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk

private lemma half3_lt_b30 {k u : ℕ} (hu : u < 3 ^ k) : half3 k u < 3 ^ k := by
  unfold half3 halfModOdd
  have hodd := pow_three_odd_b30 k
  split_ifs <;> omega

private lemma dbl3_half3_b30 {k u : ℕ} (hu : u < 3 ^ k) : dbl3 k (half3 k u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b30 k
  split_ifs with he
  · have h1 : 2 * (u / 2) = u := by omega
    rw [h1, Nat.mod_eq_of_lt hu]
  · have h1 : 2 * ((u + 3 ^ k) / 2) = u + 3 ^ k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma half3_dbl3_b30 {k u : ℕ} (hu : u < 3 ^ k) : half3 k (dbl3 k u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b30 k
  by_cases hlt : 2 * u < 3 ^ k
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega
  · have hlt2 : 2 * u - 3 ^ k < 3 ^ k := by omega
    have hmod : (2 * u) % 3 ^ k = 2 * u - 3 ^ k := by
      have h1 : 2 * u = (2 * u - 3 ^ k) + 3 ^ k := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    split_ifs <;> omega

private lemma mem_U3_dbl3_b30 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) : dbl3 k u ∈ U3 k := by
  rw [mem_U3_iff_b30] at hu ⊢
  unfold dbl3
  refine ⟨Nat.mod_lt _ (pow_three_pos_b30 k), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b30 hk)]
  omega

private lemma mem_U3_half3_b30 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) : half3 k u ∈ U3 k := by
  rw [mem_U3_iff_b30] at hu ⊢
  refine ⟨half3_lt_b30 hu.1, ?_⟩
  intro hz
  have h1 := dbl3_half3_b30 hu.1
  have h2 : (2 * half3 k u) % 3 = u % 3 := by
    calc (2 * half3 k u) % 3
        = (dbl3 k (half3 k u)) % 3 := (Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b30 hk)).symm
      _ = u % 3 := by rw [h1]
  have h3 : (2 * half3 k u) % 3 = 0 := by omega
  exact hu.2 (h2.symm.trans h3)

private lemma mem_U3_mod_pred_b30 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ U3 k) :
    u % 3 ^ (k - 1) ∈ U3 (k - 1) := by
  rw [mem_U3_iff_b30] at hu ⊢
  refine ⟨Nat.mod_lt _ (pow_three_pos_b30 _), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b30 (by omega))]
  exact hu.2

private lemma mem_U3_fiber_lift_b30 {k v : ℕ} (j : ℕ) (hk : 2 ≤ k)
    (hv : v ∈ U3 (k - 1)) (hj : j < 3) : v + j * 3 ^ (k - 1) ∈ U3 k := by
  rw [mem_U3_iff_b30] at hv ⊢
  have h3k := pow_three_succ_pred_b30 (by omega : 1 ≤ k)
  have h3d := three_dvd_pow_three_b30 (by omega : 1 ≤ k - 1)
  refine ⟨by rw [h3k]; nlinarith [hv.1], ?_⟩
  rcases h3d with ⟨q, hq⟩
  rw [hq, show v + j * (3 * q) = v + 3 * (j * q) by ring, Nat.add_mul_mod_self_left]
  exact hv.2

private lemma oddBase3_mem_U3_b30 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    oddBase3 k u ∈ U3 (k - 1) := by
  have hu' := mem_Act3_iff_b30.1 hu
  rw [mem_U3_iff_b30]
  unfold oddBase3
  refine ⟨Nat.mod_lt _ (pow_three_pos_b30 _), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b30 (by omega))]
  omega

private lemma mem_U3_oddLift3_b30 {k u : ℕ} (j : ℕ) (hk : 2 ≤ k)
    (hu : u ∈ Act3 k) (hj : j < 3) : oddLift3 k u j ∈ U3 k :=
  mem_U3_fiber_lift_b30 j hk (oddBase3_mem_U3_b30 hk hu) hj

private lemma card_U3_b30 {k : ℕ} (hk : 1 ≤ k) : (U3 k).card = 2 * 3 ^ (k - 1) := by
  have h3k := pow_three_succ_pred_b30 hk
  have hpart : (U3 k).card + ((Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 ≠ 0)).card = 3 ^ k := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (3 ^ k))
      (p := fun u => u % 3 ≠ 0)
    simpa [U3, Um, Finset.card_range] using h
  have hmul3 : ((Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 ≠ 0)).card = 3 ^ (k - 1) := by
    rw [← Finset.card_range (3 ^ (k - 1))]
    refine Finset.card_bij (fun u _ => u / 3) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu
      rw [Finset.mem_range]; omega
    · intro u1 hu1 u2 hu2 heq
      simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu1 hu2
      omega
    · intro q hq
      rw [Finset.mem_range] at hq
      refine ⟨3 * q, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range, not_not]
      exact ⟨by omega, by omega⟩
  omega

private lemma card_U3_pos_b30 {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < ((U3 k).card : ℝ) := by
  rw [card_U3_b30 hk]; positivity

private lemma card_U3_succ_b30 {k : ℕ} (hk : 2 ≤ k) :
    ((U3 k).card : ℝ) = 3 * ((U3 (k - 1)).card : ℝ) := by
  rw [card_U3_b30 (by omega), card_U3_b30 (by omega)]
  have h := pow_three_succ_pred_b30 (by omega : 1 ≤ k - 1)
  rw [h]; push_cast; ring

private lemma sum_U3_dbl3_b30 {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, f (dbl3 k u) = ∑ v ∈ U3 k, f v := by
  refine Finset.sum_bij (fun u _ => dbl3 k u) ?_ ?_ ?_ ?_
  · intro u hu; exact mem_U3_dbl3_b30 hk hu
  · intro u1 hu1 u2 hu2 h
    have h1 := half3_dbl3_b30 (mem_U3_iff_b30.1 hu1).1
    have h2 := half3_dbl3_b30 (mem_U3_iff_b30.1 hu2).1
    rw [h] at h1; exact h1.symm.trans h2
  · intro v hv
    exact ⟨half3 k v, mem_U3_half3_b30 hk hv, dbl3_half3_b30 (mem_U3_iff_b30.1 hv).1⟩
  · intro _ _; rfl

private lemma sum_U3_half3_b30 {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ v ∈ U3 k, f (half3 k v) = ∑ u ∈ U3 k, f u := by
  have h := sum_U3_dbl3_b30 hk (fun u => f (half3 k u))
  have hcongr : ∑ u ∈ U3 k, f (half3 k (dbl3 k u)) = ∑ u ∈ U3 k, f u :=
    Finset.sum_congr rfl fun u hu => by rw [half3_dbl3_b30 (mem_U3_iff_b30.1 hu).1]
  linarith

private lemma sum_U3_fiber_b30 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, f u = ∑ v ∈ U3 (k - 1), ∑ j ∈ Finset.range 3, f (v + j * 3 ^ (k - 1)) := by
  have h3k := pow_three_succ_pred_b30 (by omega : 1 ≤ k)
  have h3d := three_dvd_pow_three_b30 (by omega : 1 ≤ k - 1)
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun u _ => (u % 3 ^ (k - 1), u / 3 ^ (k - 1))) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_U3_iff_b30] at hu
    rw [Finset.mem_product, mem_U3_iff_b30, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt _ (pow_three_pos_b30 _), ?_⟩, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ h3d]; exact hu.2
    · exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3k]; exact hu.1)
  · intro u1 _ u2 _ h
    simp only [Prod.mk.injEq] at h
    have h1 := Nat.mod_add_div u1 (3 ^ (k - 1))
    have h2 := Nat.mod_add_div u2 (3 ^ (k - 1))
    rw [← h1, ← h2, h.1, h.2]
  · rintro ⟨v, j⟩ hvj
    rw [Finset.mem_product, Finset.mem_range] at hvj
    refine ⟨v + j * 3 ^ (k - 1), mem_U3_fiber_lift_b30 j hk hvj.1 hvj.2, ?_⟩
    have hvlt := (mem_U3_iff_b30.1 hvj.1).1
    simp only [Prod.mk.injEq]
    refine ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt], ?_⟩
    rw [Nat.add_mul_div_right _ _ (pow_three_pos_b30 _), Nat.div_eq_of_lt hvlt, zero_add]
  · intro u _
    dsimp only
    have h := Nat.mod_add_div u (3 ^ (k - 1))
    rw [show u / 3 ^ (k - 1) * 3 ^ (k - 1) = 3 ^ (k - 1) * (u / 3 ^ (k - 1)) by ring, h]

private lemma parentAct3_mem_Act3_b30 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    parentAct3 k v ∈ Act3 k := by
  have hv' := mem_U3_iff_b30.1 hv
  have h9k := nine_dvd_pow_three_b30 hk
  have h3k := three_dvd_pow_three_b30 (by omega : 1 ≤ k)
  unfold parentAct3
  have hlt : (3 * v + 1) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (pow_three_pos_b30 k)
  have h2p : (2 * half3 k ((3 * v + 1) % 3 ^ k)) % 3 ^ k = (3 * v + 1) % 3 ^ k :=
    dbl3_half3_b30 hlt
  have hmod9 : (2 * half3 k ((3 * v + 1) % 3 ^ k)) % 9 = (3 * v + 1) % 9 := by
    calc (2 * half3 k ((3 * v + 1) % 3 ^ k)) % 9
        = ((2 * half3 k ((3 * v + 1) % 3 ^ k)) % 3 ^ k) % 9 := (Nat.mod_mod_of_dvd _ h9k).symm
      _ = ((3 * v + 1) % 3 ^ k) % 9 := by rw [h2p]
      _ = (3 * v + 1) % 9 := Nat.mod_mod_of_dvd _ h9k
  have hmod3 : (2 * half3 k ((3 * v + 1) % 3 ^ k)) % 3 = 1 := by
    calc (2 * half3 k ((3 * v + 1) % 3 ^ k)) % 3
        = ((2 * half3 k ((3 * v + 1) % 3 ^ k)) % 3 ^ k) % 3 := (Nat.mod_mod_of_dvd _ h3k).symm
      _ = ((3 * v + 1) % 3 ^ k) % 3 := by rw [h2p]
      _ = (3 * v + 1) % 3 := Nat.mod_mod_of_dvd _ h3k
      _ = 1 := by omega
  rw [mem_Act3_iff_b30]
  refine ⟨half3_lt_b30 hlt, by omega, ?_⟩
  have hv3 : v % 3 = 1 ∨ v % 3 = 2 := by omega
  rcases hv3 with hv1 | hv2 <;> omega

private lemma parentAct3_oddBase3_b30 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    parentAct3 k (oddBase3 k u) = u := by
  have hu' := mem_Act3_iff_b30.1 hu
  have h3k := pow_three_succ_pred_b30 (by omega : 1 ≤ k)
  unfold parentAct3 oddBase3
  have h3div : 3 * ((2 * u - 1) / 3) = 2 * u - 1 := by omega
  have hmod : (3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) + 1) % 3 ^ k = (2 * u) % 3 ^ k := by
    have hq := Nat.div_add_mod ((2 * u - 1) / 3) (3 ^ (k - 1))
    have h1 : 3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) + 1 +
        3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1)) = 2 * u := by
      have hmul : 3 * (3 ^ (k - 1) * (((2 * u - 1) / 3) / 3 ^ (k - 1)) +
          ((2 * u - 1) / 3) % 3 ^ (k - 1)) = 2 * u - 1 := by
        rw [hq]; exact h3div
      have h2 : 3 * (3 ^ (k - 1) * (((2 * u - 1) / 3) / 3 ^ (k - 1))) =
          3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1)) := by rw [h3k]; ring
      omega
    calc (3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) + 1) % 3 ^ k
        = (3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) + 1 +
            3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1))) % 3 ^ k := by
          rw [Nat.add_mul_mod_self_left]
      _ = (2 * u) % 3 ^ k := by rw [h1]
  rw [hmod]
  exact half3_dbl3_b30 hu'.1

private lemma oddBase3_parentAct3_b30 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    oddBase3 k (parentAct3 k v) = v % 3 ^ (k - 1) := by
  have h3k := pow_three_succ_pred_b30 (by omega : 1 ≤ k)
  have hp_act := parentAct3_mem_Act3_b30 hk hv
  have hp' := mem_Act3_iff_b30.1 hp_act
  have h2p : (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k :=
    dbl3_half3_b30 (Nat.mod_lt _ (pow_three_pos_b30 k))
  have h3div : 3 * ((2 * parentAct3 k v - 1) / 3) = 2 * parentAct3 k v - 1 := by omega
  have hr_pos : 1 ≤ (3 * v + 1) % 3 ^ k := by
    have hmod3 : ((3 * v + 1) % 3 ^ k) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b30 (by omega))]; omega
    omega
  have hcongr : (2 * parentAct3 k v - 1) % 3 ^ k = (3 * v) % 3 ^ k := by
    have hq1 := Nat.div_add_mod (2 * parentAct3 k v) (3 ^ k)
    have hq2 := Nat.div_add_mod (3 * v + 1) (3 ^ k)
    have h1 : (2 * parentAct3 k v - 1) % 3 ^ k = (2 * parentAct3 k v) % 3 ^ k - 1 := by
      have heq : 2 * parentAct3 k v - 1 =
          3 ^ k * (2 * parentAct3 k v / 3 ^ k) + ((2 * parentAct3 k v) % 3 ^ k - 1) := by omega
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : (3 * v) % 3 ^ k = (3 * v + 1) % 3 ^ k - 1 := by
      have heq : 3 * v = 3 ^ k * ((3 * v + 1) / 3 ^ k) + ((3 * v + 1) % 3 ^ k - 1) := by omega
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, h2p]
  unfold oddBase3
  have hdiv : ((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1) =
      ((2 * parentAct3 k v - 1) % (3 * 3 ^ (k - 1))) / 3 := by
    have hq := Nat.div_add_mod ((2 * parentAct3 k v - 1) / 3) (3 ^ (k - 1))
    have hrew : 2 * parentAct3 k v - 1 =
        (3 * 3 ^ (k - 1)) * (((2 * parentAct3 k v - 1) / 3) / 3 ^ (k - 1)) +
        3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) := by linarith [hq, h3div]
    have hlt : 3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) < 3 * 3 ^ (k - 1) := by
      have := Nat.mod_lt ((2 * parentAct3 k v - 1) / 3) (pow_three_pos_b30 (k - 1))
      omega
    have hmod_eq : (2 * parentAct3 k v - 1) % (3 * 3 ^ (k - 1)) =
        3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) := by
      conv_lhs => rw [hrew]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod_eq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv, ← h3k, hcongr, h3k, Nat.mul_mod_mul_left]
  omega

private lemma parentAct3_eq_of_mod_b30 {k v w : ℕ} (hk : 2 ≤ k)
    (hmod : v % 3 ^ (k - 1) = w % 3 ^ (k - 1)) : parentAct3 k v = parentAct3 k w := by
  have h3k := pow_three_succ_pred_b30 (by omega : 1 ≤ k)
  unfold parentAct3
  congr 1
  have h1 : (3 * v) % 3 ^ k = (3 * w) % 3 ^ k := by
    rw [h3k, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]
  rw [Nat.add_mod, h1, ← Nat.add_mod]

private lemma parentAct3_oddLift3_b30 {k u j : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    parentAct3 k (oddLift3 k u j) = u := by
  unfold oddLift3
  have hob_lt : oddBase3 k u < 3 ^ (k - 1) := Nat.mod_lt _ (pow_three_pos_b30 _)
  have heq : parentAct3 k (oddBase3 k u + j * 3 ^ (k - 1)) = parentAct3 k (oddBase3 k u) :=
    parentAct3_eq_of_mod_b30 hk (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hob_lt])
  rw [heq]
  exact parentAct3_oddBase3_b30 hk hu

private lemma sum_Act3_oddBase3_b30 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ Act3 k, f (oddBase3 k u) = ∑ w ∈ U3 (k - 1), f w := by
  have h3k := pow_three_succ_pred_b30 (by omega : 1 ≤ k)
  refine Finset.sum_bij (fun u _ => oddBase3 k u) ?_ ?_ ?_ ?_
  · intro u hu; exact oddBase3_mem_U3_b30 hk hu
  · intro u1 hu1 u2 hu2 heq
    have h := congrArg (parentAct3 k) heq
    rwa [parentAct3_oddBase3_b30 hk hu1, parentAct3_oddBase3_b30 hk hu2] at h
  · intro w hw
    have hwU : w ∈ U3 k := by
      rw [mem_U3_iff_b30] at hw ⊢
      refine ⟨by rw [h3k]; linarith [hw.1, pow_three_pos_b30 (k - 1)], hw.2⟩
    refine ⟨parentAct3 k w, parentAct3_mem_Act3_b30 hk hwU, ?_⟩
    rw [oddBase3_parentAct3_b30 hk hwU, Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hw).1]
  · intro _ _; rfl

private lemma sum_U3_by_parentAct3_b30 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ v ∈ U3 k, f v = ∑ u ∈ Act3 k, ∑ j ∈ Finset.range 3, f (oddLift3 k u j) := by
  rw [sum_U3_fiber_b30 hk f, ← sum_Act3_oddBase3_b30 hk (fun w => ∑ j ∈ Finset.range 3, f (w + j * 3 ^ (k - 1)))]
  rfl

private lemma h3_pos_b30 (γ : ℝ) : 0 < h3 γ := by
  unfold h3 hGen
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
  norm_num; linarith

private lemma h3_gt_two_neg_b30 (γ : ℝ) : (2 : ℝ) ^ (-γ) < h3 γ := by
  unfold h3 hGen
  have h2 : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
  norm_num; linarith

private lemma h3_sub_two_neg_b30 (γ : ℝ) : h3 γ - (2 : ℝ) ^ (-γ) = ((3 : ℝ) / 2) ^ γ / 3 := by
  unfold h3 hGen; norm_num

private lemma one_sub_p0_b30 (γ : ℝ) :
    1 - (2 : ℝ) ^ (-γ) / h3 γ = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
  have hh := ne_of_gt (h3_pos_b30 γ)
  have hsub := h3_sub_two_neg_b30 γ
  field_simp [hh]; linarith

private lemma p0_pos_lt_one_b30 (γ : ℝ) :
    0 < (2 : ℝ) ^ (-γ) / h3 γ ∧ (2 : ℝ) ^ (-γ) / h3 γ < 1 :=
  ⟨div_pos (Real.rpow_pos_of_pos (by norm_num) _) (h3_pos_b30 γ),
   (div_lt_one (h3_pos_b30 γ)).2 (h3_gt_two_neg_b30 γ)⟩

private lemma p0_bounds_unit_b30 {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-γ) / h3 γ ∧ (2 : ℝ) ^ (-γ) / h3 γ ≤ 3 / 4 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have hhpos := h3_pos_b30 γ
  have h32 : ((3 : ℝ) / 2) ^ γ = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h3_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ γ := by
    calc (1 : ℝ) = (3 : ℝ) ^ (0 : ℝ) := by simp
      _ ≤ (3 : ℝ) ^ γ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ0
  have h3_le3 : (3 : ℝ) ^ γ ≤ 3 := by
    calc (3 : ℝ) ^ γ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
      _ = 3 := Real.rpow_one 3
  have hh_eq : h3 γ = (2 : ℝ) ^ (-γ) * (1 + (3 : ℝ) ^ γ / 3) := by
    unfold h3 hGen; norm_num; rw [h32]; ring
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hhpos, hh_eq]; nlinarith
  · rw [div_le_div_iff₀ hhpos (by norm_num), hh_eq]; nlinarith

private lemma p0_ge_half_of_le_one_b30 {γ : ℝ} (hγ1 : γ ≤ 1) :
    (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-γ) / h3 γ := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have hhpos := h3_pos_b30 γ
  have h32 : ((3 : ℝ) / 2) ^ γ = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h3_le3 : (3 : ℝ) ^ γ ≤ 3 := by
    calc (3 : ℝ) ^ γ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ1
      _ = 3 := Real.rpow_one 3
  have hh_eq : h3 γ = (2 : ℝ) ^ (-γ) * (1 + (3 : ℝ) ^ γ / 3) := by
    unfold h3 hGen; norm_num; rw [h32]; ring
  rw [div_le_div_iff₀ (by norm_num) hhpos, hh_eq]; nlinarith

/-- Discrete resolvent minimum principle on `U_3(L)`:
if `h_3(γ) g(u) - 2^{-γ} g(dbl3 L u) ≥ 0` on `U_3(L)`, then `g ≥ 0` everywhere on `U_3(L)`. -/
private lemma resolvent_min_principle_b30 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {g : ℕ → ℝ}
    (hg : ∀ u ∈ U3 L, 0 ≤ h3 γ * g u - (2 : ℝ) ^ (-γ) * g (dbl3 L u)) :
    ∀ u ∈ U3 L, 0 ≤ g u := by
  obtain ⟨u0, hu0, hmin⟩ := Finset.exists_min_image (U3 L) g (U3_nonempty_b30 hL)
  have hle : g u0 ≤ g (dbl3 L u0) := hmin (dbl3 L u0) (mem_U3_dbl3_b30 hL hu0)
  have hstep := hg u0 hu0
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have hgap : 0 < h3 γ - (2 : ℝ) ^ (-γ) := sub_pos.2 (h3_gt_two_neg_b30 γ)
  have hu0_nn : 0 ≤ g u0 := by nlinarith
  intro u hu
  linarith [hmin u hu]

private lemma resolvent_homog_zero_b30 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {d : ℕ → ℝ}
    (hd : ∀ u ∈ U3 L, h3 γ * d u - (2 : ℝ) ^ (-γ) * d (dbl3 L u) = 0) :
    ∀ u ∈ U3 L, d u = 0 := by
  have hpos := resolvent_min_principle_b30 hL γ (g := d) (fun u hu => by linarith [hd u hu])
  have hneg := resolvent_min_principle_b30 hL γ (g := fun u => -d u) (fun u hu => by linarith [hd u hu])
  intro u hu
  linarith [hpos u hu, hneg u hu]

private lemma geomMean3_le_arithMean3_b30 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    geomMean3 a b c ≤ arithMean3 a b c := by
  set x := a ^ ((1 : ℝ) / 3)
  set y := b ^ ((1 : ℝ) / 3)
  set z := c ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hy : 0 < y := Real.rpow_pos_of_pos hb _
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  have hx3 : x ^ 3 = a := by dsimp only [x]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha)]; norm_num
  have hy3 : y ^ 3 = b := by dsimp only [y]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]; norm_num
  have hz3 : z ^ 3 = c := by dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc)]; norm_num
  have hgm : geomMean3 a b c = x * y * z := by
    unfold geomMean3; dsimp only [x, y, z]
    rw [Real.mul_rpow (mul_nonneg (le_of_lt ha) (le_of_lt hb)) (le_of_lt hc),
      Real.mul_rpow (le_of_lt ha) (le_of_lt hb)]
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
  unfold arithMean3; rw [hgm, ← hx3, ← hy3, ← hz3]; linarith

/-! ============================================================================================
    §1. `[LT3A]` Unconditional All-`γ` Harnack Fiber Monotonicity & `[2/7, 11/7]` Envelope
    ============================================================================================ -/

private lemma perronZ_nonneg_b30 (γ : ℝ) : ∀ L : ℕ, 1 ≤ L → ∀ u ∈ U3 L, 0 ≤ perronZ γ L u := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ m ih =>
    intro _ u hu
    cases m with
    | zero =>
      unfold perronZ
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
      have hhpos := h3_pos_b30 γ
      split_ifs <;> positivity
    | succ r =>
      change 0 ≤ liftOpR (r + 2) γ (perronZ γ (r + 1)) u
      unfold liftOpR
      dsimp only
      have hr := p0_pos_lt_one_b30 γ
      have hPpos : 0 < 2 * 3 ^ (r + 2 - 1) := by positivity
      have hrP : ((2 : ℝ) ^ (-γ) / h3 γ) ^ (2 * 3 ^ (r + 2 - 1)) < 1 :=
        pow_lt_one₀ (le_of_lt hr.1) hr.2 (by omega)
      have hpref : 0 ≤ ((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ (2 * 3 ^ (r + 2 - 1)))) :=
        div_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (le_of_lt (h3_pos_b30 γ)) (by linarith))
      refine mul_nonneg hpref (Finset.sum_nonneg fun n _ => mul_nonneg (pow_nonneg (le_of_lt hr.1) _) ?_)
      split_ifs with hact
      · have hwA : (2 ^ n * u) % 3 ^ (r + 2) ∈ Act3 (r + 2) := by
          rw [mem_Act3_iff_b30]
          exact ⟨Nat.mod_lt _ (pow_three_pos_b30 _), by omega, hact⟩
        have hob := oddBase3_mem_U3_b30 (by omega : 2 ≤ r + 2) hwA
        rw [show r + 2 - 1 = r + 1 by omega] at hob
        exact ih (by omega) _ hob
      · exact le_rfl

private lemma perronZ_pos_b30 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < perronZ γ L u := by
  by_cases hL1 : L = 1
  · subst hL1
    unfold perronZ
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    have hhpos := h3_pos_b30 γ
    split_ifs <;> positivity
  · have hL2 : 2 ≤ L := by omega
    have hnn := perronZ_nonneg_b30 γ L hL
    have hunif := grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL2
    have hdic := five_line_zero_table_conditional_analytic_knockout.2.2 L γ (perronZ γ L) hL2 hnn hunif.1
    rcases lt_or_eq_of_le (hnn u hu) with hpos | hzero
    · exact hpos
    · exfalso
      have hall0 := hdic ⟨u, hu, hzero.symm⟩
      have hmean := hunif.2.1
      rw [Finset.sum_eq_zero hall0, mul_zero] at hmean
      norm_num at hmean

private lemma perronZ_Aunif3_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    Aunif3 L γ (perronZ γ L) u = h3 γ * perronZ γ L u :=
  (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).1 u hu

private lemma perronZ_bellmanArith_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    bellmanOp L γ arithMean3 (perronZ γ L) u = h3 γ * perronZ γ L u := by
  have h := perronZ_Aunif3_b30 hL γ hu
  unfold bellmanOp arithMean3
  unfold Aunif3 at h
  rw [← h]
  congr 1
  split_ifs
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]; ring
  · rfl

private lemma perronZ_mean_one_b30 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, perronZ γ L u = 1 := by
  by_cases hL1 : L = 1
  · subst hL1
    have hU1 : U3 1 = {1, 2} := by decide
    rw [hU1]
    simp only [Finset.card_insert_of_notMem (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.card_singleton, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
      Finset.sum_singleton]
    unfold perronZ
    have hsum : (0 : ℝ) < (2 : ℝ) ^ (-γ) + h3 γ :=
      add_pos (Real.rpow_pos_of_pos (by norm_num) _) (h3_pos_b30 γ)
    norm_num
    field_simp [ne_of_gt hsum]
  · exact (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ (by omega)).2.1

private lemma perronZ_coarseProj_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {v : ℕ} (hv : v ∈ U3 (L - 1)) :
    coarseProj L (perronZ γ L) v = perronZ γ (L - 1) v :=
  (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.1 L γ hL).2.2.1 v hv

private lemma perronZ_arithMean_eq_pred_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ Act3 L) :
    arithMean3 (perronZ γ L (oddLift3 L u 0))
               (perronZ γ L (oddLift3 L u 1))
               (perronZ γ L (oddLift3 L u 2)) = perronZ γ (L - 1) (oddBase3 L u) := by
  have hob := oddBase3_mem_U3_b30 hL hu
  have hc := perronZ_coarseProj_b30 hL γ hob
  unfold coarseProj at hc
  rw [Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hob).1, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hc
  unfold arithMean3 oddLift3
  linarith

private lemma perronZ_telescope_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    h3 γ * perronZ γ L u - (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) =
      if u % 9 = 2 ∨ u % 9 = 8 then
        ((3 : ℝ) / 2) ^ γ * perronZ γ (L - 1) (oddBase3 L u)
      else 0 := by
  have h := perronZ_bellmanArith_b30 hL γ hu
  unfold bellmanOp at h
  by_cases hact : u % 9 = 2 ∨ u % 9 = 8
  · simp only [hact, ↓reduceIte] at h ⊢
    have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
    rw [perronZ_arithMean_eq_pred_b30 hL γ huA] at h
    linarith
  · simp only [hact, ↓reduceIte, add_zero] at h ⊢
    linarith

private lemma oddBase3_mod_pred_b30 {L u : ℕ} (hL : 3 ≤ L) (hu : u ∈ Act3 L) :
    oddBase3 L u % 3 ^ (L - 2) = oddBase3 (L - 1) (u % 3 ^ (L - 1)) := by
  have hu' := mem_Act3_iff_b30.1 hu
  have h9 := nine_dvd_pow_three_b30 (by omega : 2 ≤ L - 1)
  have h3pred := pow_three_succ_pred_b30 (by omega : 1 ≤ L - 1)
  have hsub : L - 1 - 1 = L - 2 := by omega
  set v := u % 3 ^ (L - 1)
  set q := u / 3 ^ (L - 1)
  have huv : u = v + q * 3 ^ (L - 1) := by
    have := Nat.mod_add_div u (3 ^ (L - 1))
    rw [mul_comm] at this; exact this.symm
  have hv9 : v % 9 = u % 9 := Nat.mod_mod_of_dvd u h9
  have h2v_ge : 1 ≤ 2 * v := by omega
  have h3div_v : 3 * ((2 * v - 1) / 3) = 2 * v - 1 := by omega
  have hdiv_eq : (2 * u - 1) / 3 = (2 * v - 1) / 3 + 2 * q * 3 ^ (L - 2) := by
    have hmul : 2 * u - 1 = (2 * v - 1) + 3 * (2 * q * 3 ^ (L - 2)) := by
      have h1 : 3 ^ (L - 1) = 3 * 3 ^ (L - 2) := by rw [← hsub]; exact h3pred
      have h2 : 2 * (q * 3 ^ (L - 1)) = 3 * (2 * q * 3 ^ (L - 2)) := by rw [h1]; ring
      omega
    omega
  unfold oddBase3
  rw [hsub, Nat.mod_mod_of_dvd _ (pow_three_dvd_b30 (by omega : L - 2 ≤ L - 1)), hdiv_eq,
    show 2 * q * 3 ^ (L - 2) = (2 * q) * 3 ^ (L - 2) by ring, Nat.add_mul_mod_self_right]

private lemma harnackMin_spec_b30 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    (∀ u ∈ U3 L, harnackMin γ L ≤ fiberRatio γ L u) ∧
    (∃ u ∈ U3 L, harnackMin γ L = fiberRatio γ L u) := by
  have hne := U3_nonempty_b30 hL
  unfold harnackMin
  simp only [hne, ↓reduceDIte]
  refine ⟨fun u hu => Finset.inf'_le _ hu, ?_⟩
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf' hne (fiberRatio γ L)
  exact ⟨u, hu, heq⟩

private lemma harnackMax_spec_b30 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    (∀ u ∈ U3 L, fiberRatio γ L u ≤ harnackMax γ L) ∧
    (∃ u ∈ U3 L, harnackMax γ L = fiberRatio γ L u) := by
  have hne := U3_nonempty_b30 hL
  unfold harnackMax
  simp only [hne, ↓reduceDIte]
  refine ⟨fun u hu => Finset.le_sup' _ hu, ?_⟩
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_sup' hne (fiberRatio γ L)
  exact ⟨u, hu, heq⟩

private lemma harnack_pos_and_unit_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    0 < harnackMin γ L ∧ harnackMin γ L ≤ 1 ∧ 1 ≤ harnackMax γ L := by
  have hmin := harnackMin_spec_b30 (by omega : 1 ≤ L) γ
  have hmax := harnackMax_spec_b30 (by omega : 1 ≤ L) γ
  obtain ⟨u0, hu0, hu0_eq⟩ := hmin.2
  have hpos : 0 < harnackMin γ L := by
    rw [hu0_eq]; unfold fiberRatio
    exact div_pos (perronZ_pos_b30 (by omega) γ hu0)
      (perronZ_pos_b30 (by omega) γ (mem_U3_mod_pred_b30 hL hu0))
  -- Fiber average of fiberRatio on v = 1 ∈ U3 (L - 1) equals 1
  obtain ⟨v, hv⟩ := U3_nonempty_b30 (by omega : 1 ≤ L - 1)
  have hzv_pos := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hv
  have havg1 : (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, fiberRatio γ L (v + j * 3 ^ (L - 1)) = 1 := by
    have hterms : ∀ j ∈ Finset.range 3,
        fiberRatio γ L (v + j * 3 ^ (L - 1)) = perronZ γ L (v + j * 3 ^ (L - 1)) / perronZ γ (L - 1) v := by
      intro j _
      unfold fiberRatio
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hv).1]
    rw [Finset.sum_congr rfl hterms, ← Finset.sum_div]
    have hc := perronZ_coarseProj_b30 hL γ hv
    unfold coarseProj at hc
    rw [Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hv).1] at hc
    calc (1 / 3 : ℝ) * ((∑ j ∈ Finset.range 3, perronZ γ L (v + j * 3 ^ (L - 1))) / perronZ γ (L - 1) v)
        = ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, perronZ γ L (v + j * 3 ^ (L - 1))) / perronZ γ (L - 1) v := by ring
      _ = perronZ γ (L - 1) v / perronZ γ (L - 1) v := by rw [hc]
      _ = 1 := div_self (ne_of_gt hzv_pos)
  have hmin_le : harnackMin γ L ≤ 1 := by
    have hsum : ∑ j ∈ Finset.range 3, harnackMin γ L ≤
        ∑ j ∈ Finset.range 3, fiberRatio γ L (v + j * 3 ^ (L - 1)) :=
      Finset.sum_le_sum fun j hj => hmin.1 _ (mem_U3_fiber_lift_b30 j hL hv (Finset.mem_range.1 hj))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    norm_num at hsum; linarith
  have hmax_ge : 1 ≤ harnackMax γ L := by
    have hsum : ∑ j ∈ Finset.range 3, fiberRatio γ L (v + j * 3 ^ (L - 1)) ≤
        ∑ j ∈ Finset.range 3, harnackMax γ L :=
      Finset.sum_le_sum fun j hj => hmax.1 _ (mem_U3_fiber_lift_b30 j hL hv (Finset.mem_range.1 hj))
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    norm_num at hsum; linarith
  exact ⟨hpos, hmin_le, hmax_ge⟩

/-- **Unconditional All-`γ : ℝ`, All-`L ≥ 3` Harnack Fiber Monotonicity**:
`harnackMin γ (L - 1) ≤ harnackMin γ L` AND `harnackMax γ L ≤ harnackMax γ (L - 1)`! -/
private lemma harnack_monotone_step_b30 {L : ℕ} (hL : 3 ≤ L) (γ : ℝ) :
    harnackMin γ (L - 1) ≤ harnackMin γ L ∧ harnackMax γ L ≤ harnackMax γ (L - 1) := by
  have h9 := nine_dvd_pow_three_b30 (by omega : 2 ≤ L - 1)
  have hmod_dbl : ∀ u ∈ U3 L, dbl3 L u % 3 ^ (L - 1) = dbl3 (L - 1) (u % 3 ^ (L - 1)) := by
    intro u _
    unfold dbl3
    rw [Nat.mod_mod_of_dvd _ (pow_three_dvd_b30 (by omega : L - 1 ≤ L))]
    rw [Nat.mul_mod, Nat.mul_mod 2 (u % 3 ^ (L - 1)), Nat.mod_mod]
  have htel_diff : ∀ (c : ℝ) (u : ℕ), u ∈ U3 L →
      h3 γ * (perronZ γ L u - c * perronZ γ (L - 1) (u % 3 ^ (L - 1))) -
      (2 : ℝ) ^ (-γ) * (perronZ γ L (dbl3 L u) - c * perronZ γ (L - 1) (dbl3 L u % 3 ^ (L - 1))) =
      if u % 9 = 2 ∨ u % 9 = 8 then
        ((3 : ℝ) / 2) ^ γ *
          (perronZ γ (L - 1) (oddBase3 L u) -
            c * perronZ γ (L - 2) (oddBase3 L u % 3 ^ (L - 2)))
      else 0 := by
    intro c u hu
    have h1 := perronZ_telescope_b30 (by omega : 2 ≤ L) γ hu
    have hu_p := mem_U3_mod_pred_b30 (by omega : 2 ≤ L) hu
    have h2 := perronZ_telescope_b30 (by omega : 2 ≤ L - 1) γ hu_p
    rw [show L - 1 - 1 = L - 2 by omega] at h2
    rw [hmod_dbl u hu]
    have hmod9 : (u % 3 ^ (L - 1)) % 9 = u % 9 := Nat.mod_mod_of_dvd u h9
    rw [hmod9] at h2
    have hlin : h3 γ * (perronZ γ L u - c * perronZ γ (L - 1) (u % 3 ^ (L - 1))) -
        (2 : ℝ) ^ (-γ) * (perronZ γ L (dbl3 L u) - c * perronZ γ (L - 1) (dbl3 (L - 1) (u % 3 ^ (L - 1)))) =
        (h3 γ * perronZ γ L u - (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u)) -
        c * (h3 γ * perronZ γ (L - 1) (u % 3 ^ (L - 1)) -
          (2 : ℝ) ^ (-γ) * perronZ γ (L - 1) (dbl3 (L - 1) (u % 3 ^ (L - 1)))) := by ring
    rw [hlin, h1, h2]
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · simp only [hact, ↓reduceIte]
      have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
      rw [oddBase3_mod_pred_b30 hL huA]; ring
    · simp only [hact, ↓reduceIte]; ring
  constructor
  · -- Lower bound: g(u) := z_L(u) - c * z_{L-1}(u mod 3^{L-1}) ≥ 0 with c = harnackMin γ (L - 1)
    set c := harnackMin γ (L - 1)
    have hmin_p := (harnackMin_spec_b30 (by omega : 1 ≤ L - 1) γ).1
    have hge : ∀ u ∈ U3 L, 0 ≤ perronZ γ L u - c * perronZ γ (L - 1) (u % 3 ^ (L - 1)) := by
      refine resolvent_min_principle_b30 (by omega) γ fun u hu => ?_
      rw [htel_diff c u hu]
      split_ifs with hact
      · have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
        have hob := oddBase3_mem_U3_b30 (by omega : 2 ≤ L) huA
        have hr := hmin_p (oddBase3 L u) hob
        unfold fiberRatio at hr
        rw [show L - 1 - 1 = L - 2 by omega] at hr
        have hden := perronZ_pos_b30 (by omega : 1 ≤ L - 2) γ
          (by have := mem_U3_mod_pred_b30 (by omega : 2 ≤ L - 1) hob; rwa [show L - 1 - 1 = L - 2 by omega] at this)
        have hdiff_nn : 0 ≤ perronZ γ (L - 1) (oddBase3 L u) -
            c * perronZ γ (L - 2) (oddBase3 L u % 3 ^ (L - 2)) := by
          have := (le_div_iff₀ hden).1 hr; linarith
        exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) hdiff_nn
      · exact le_rfl
    obtain ⟨u0, hu0, hu0_eq⟩ := (harnackMin_spec_b30 (by omega : 1 ≤ L) γ).2
    rw [hu0_eq]; unfold fiberRatio
    have hden := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ (mem_U3_mod_pred_b30 (by omega) hu0)
    rw [le_div_iff₀ hden]; linarith [hge u0 hu0]
  · -- Upper bound: g(u) := C * z_{L-1}(u mod 3^{L-1}) - z_L(u) ≥ 0 with C = harnackMax γ (L - 1)
    set C := harnackMax γ (L - 1)
    have hmax_p := (harnackMax_spec_b30 (by omega : 1 ≤ L - 1) γ).1
    have hge : ∀ u ∈ U3 L, 0 ≤ C * perronZ γ (L - 1) (u % 3 ^ (L - 1)) - perronZ γ L u := by
      refine resolvent_min_principle_b30 (by omega) γ fun u hu => ?_
      have hneg := htel_diff C u hu
      have hrew : h3 γ * (C * perronZ γ (L - 1) (u % 3 ^ (L - 1)) - perronZ γ L u) -
          (2 : ℝ) ^ (-γ) * (C * perronZ γ (L - 1) (dbl3 L u % 3 ^ (L - 1)) - perronZ γ L (dbl3 L u)) =
          -(h3 γ * (perronZ γ L u - C * perronZ γ (L - 1) (u % 3 ^ (L - 1))) -
          (2 : ℝ) ^ (-γ) * (perronZ γ L (dbl3 L u) - C * perronZ γ (L - 1) (dbl3 L u % 3 ^ (L - 1)))) := by ring
      rw [hrew, hneg]
      split_ifs with hact
      · have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
        have hob := oddBase3_mem_U3_b30 (by omega : 2 ≤ L) huA
        have hr := hmax_p (oddBase3 L u) hob
        unfold fiberRatio at hr
        rw [show L - 1 - 1 = L - 2 by omega] at hr
        have hden := perronZ_pos_b30 (by omega : 1 ≤ L - 2) γ
          (by have := mem_U3_mod_pred_b30 (by omega : 2 ≤ L - 1) hob; rwa [show L - 1 - 1 = L - 2 by omega] at this)
        have hdiff_nn : 0 ≤ C * perronZ γ (L - 2) (oddBase3 L u % 3 ^ (L - 2)) -
            perronZ γ (L - 1) (oddBase3 L u) := by
          have := (div_le_iff₀ hden).1 hr; linarith
        have hmul_nn := mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) γ) hdiff_nn
        linarith
      · norm_num
    obtain ⟨u0, hu0, hu0_eq⟩ := (harnackMax_spec_b30 (by omega : 1 ≤ L) γ).2
    rw [hu0_eq]; unfold fiberRatio
    have hden := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ (mem_U3_mod_pred_b30 (by omega) hu0)
    rw [div_le_iff₀ hden]; linarith [hge u0 hu0]

private lemma harnack_ge_level2_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    harnackMin γ 2 ≤ harnackMin γ L ∧ harnackMax γ L ≤ harnackMax γ 2 := by
  induction L with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm; exact ⟨le_rfl, le_rfl⟩
    · have hm2 : 2 ≤ m := by omega
      have hprev := ih hm2
      have hstep := harnack_monotone_step_b30 (L := m + 1) (by omega) γ
      rw [show m + 1 - 1 = m by omega] at hstep
      exact ⟨le_trans hprev.1 hstep.1, le_trans hstep.2 hprev.2⟩

/-- Exact closed-form `L = 2` fiber ratios for EVERY real `γ : ℝ`! -/
private lemma fiberRatio_level2_exact_b30 (γ : ℝ) :
    let r := (2 : ℝ) ^ (-γ) / h3 γ
    let D := 1 + r ^ 2 + r ^ 4
    fiberRatio γ 2 1 = 3 * r / D ∧
    fiberRatio γ 2 2 = 3 * r / D ∧
    fiberRatio γ 2 4 = 3 * (1 - r + r ^ 2 - r ^ 3 + r ^ 4) / D ∧
    fiberRatio γ 2 5 = 3 * r ^ 3 / D ∧
    fiberRatio γ 2 7 = 3 * r ^ 3 / D ∧
    fiberRatio γ 2 8 = 3 * (1 - r + r ^ 2 - r ^ 3 + r ^ 4) / D := by
  dsimp only
  set r := (2 : ℝ) ^ (-γ) / h3 γ
  set D := 1 + r ^ 2 + r ^ 4
  have hr := p0_pos_lt_one_b30 γ
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hh_pos := h3_pos_b30 γ
  have h2_eq : (2 : ℝ) ^ (-γ) = r * h3 γ := by dsimp only [r]; field_simp [ne_of_gt hh_pos]
  have h32_eq : ((3 : ℝ) / 2) ^ γ = 3 * (1 - r) * h3 γ := by
    have := h3_sub_two_neg_b30 γ; linarith
  have hz1_1 : perronZ γ 1 1 = 2 * r / (1 + r) := by
    unfold perronZ; simp only [show (1 : ℕ) % 3 = 1 from rfl, ↓reduceIte]
    rw [h2_eq, show r * h3 γ + h3 γ = (1 + r) * h3 γ by ring]
    field_simp [ne_of_gt hh_pos, ne_of_gt (by linarith [hr.1] : 0 < 1 + r)]
  have hz1_2 : perronZ γ 1 2 = 2 / (1 + r) := by
    unfold perronZ; simp only [show ¬ ((2 : ℕ) % 3 = 1) by omega, ↓reduceIte]
    rw [h2_eq, show r * h3 γ + h3 γ = (1 + r) * h3 γ by ring]
    field_simp [ne_of_gt hh_pos, ne_of_gt (by linarith [hr.1] : 0 < 1 + r)]
  -- Define candidate z* on U_3(2)
  let tA : ℝ := 3 * r / D
  let tB : ℝ := 3 * r ^ 3 / D
  let tC : ℝ := 3 * (1 - r + r ^ 2 - r ^ 3 + r ^ 4) / D
  let zStar : ℕ → ℝ := fun u =>
    if u = 1 then tA * perronZ γ 1 1
    else if u = 2 then tA * perronZ γ 1 2
    else if u = 4 then tC * perronZ γ 1 1
    else if u = 5 then tB * perronZ γ 1 2
    else if u = 7 then tB * perronZ γ 1 1
    else if u = 8 then tC * perronZ γ 1 2
    else 0
  have hd : ∀ u ∈ U3 2,
      h3 γ * (perronZ γ 2 u - zStar u) -
        (2 : ℝ) ^ (-γ) * (perronZ γ 2 (dbl3 2 u) - zStar (dbl3 2 u)) = 0 := by
    intro u hu
    have htel := perronZ_telescope_b30 (by omega : 2 ≤ 2) γ hu
    have hu_cases : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8 := by
      have := mem_U3_iff_b30.1 hu; omega
    have h1r : 0 < 1 + r := by linarith [hr.1]
    rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hdbl : dbl3 2 1 = 2 := by decide
      rw [hdbl] at htel ⊢
      simp only [show ¬ ((1 : ℕ) % 9 = 2 ∨ (1 : ℕ) % 9 = 8) by omega, ↓reduceIte] at htel
      have hlin : h3 γ * (perronZ γ 2 1 - zStar 1) - (2 : ℝ) ^ (-γ) * (perronZ γ 2 2 - zStar 2) =
          (h3 γ * perronZ γ 2 1 - (2 : ℝ) ^ (-γ) * perronZ γ 2 2) -
          (h3 γ * zStar 1 - (2 : ℝ) ^ (-γ) * zStar 2) := by ring
      rw [hlin, htel]; dsimp only [zStar, tA, tB, tC]; norm_num
      rw [hz1_1, hz1_2, h2_eq]; ring
    · have hdbl : dbl3 2 2 = 4 := by decide
      have hob : oddBase3 2 2 = 1 := by decide
      rw [hdbl] at htel ⊢; rw [hob] at htel
      have hlin : h3 γ * (perronZ γ 2 2 - zStar 2) - (2 : ℝ) ^ (-γ) * (perronZ γ 2 4 - zStar 4) =
          (h3 γ * perronZ γ 2 2 - (2 : ℝ) ^ (-γ) * perronZ γ 2 4) -
          (h3 γ * zStar 2 - (2 : ℝ) ^ (-γ) * zStar 4) := by ring
      rw [hlin, htel]; dsimp only [zStar, tA, tB, tC]; norm_num
      rw [hz1_1, hz1_2, h2_eq, h32_eq]
      dsimp only [D]; field_simp [ne_of_gt hD_pos, ne_of_gt h1r]; ring
    · have hdbl : dbl3 2 4 = 8 := by decide
      rw [hdbl] at htel ⊢
      simp only [show ¬ ((4 : ℕ) % 9 = 2 ∨ (4 : ℕ) % 9 = 8) by omega, ↓reduceIte] at htel
      have hlin : h3 γ * (perronZ γ 2 4 - zStar 4) - (2 : ℝ) ^ (-γ) * (perronZ γ 2 8 - zStar 8) =
          (h3 γ * perronZ γ 2 4 - (2 : ℝ) ^ (-γ) * perronZ γ 2 8) -
          (h3 γ * zStar 4 - (2 : ℝ) ^ (-γ) * zStar 8) := by ring
      rw [hlin, htel]; dsimp only [zStar, tA, tB, tC]; norm_num
      rw [hz1_1, hz1_2, h2_eq]; ring
    · have hdbl : dbl3 2 5 = 1 := by decide
      rw [hdbl] at htel ⊢
      simp only [show ¬ ((5 : ℕ) % 9 = 2 ∨ (5 : ℕ) % 9 = 8) by omega, ↓reduceIte] at htel
      have hlin : h3 γ * (perronZ γ 2 5 - zStar 5) - (2 : ℝ) ^ (-γ) * (perronZ γ 2 1 - zStar 1) =
          (h3 γ * perronZ γ 2 5 - (2 : ℝ) ^ (-γ) * perronZ γ 2 1) -
          (h3 γ * zStar 5 - (2 : ℝ) ^ (-γ) * zStar 1) := by ring
      rw [hlin, htel]; dsimp only [zStar, tA, tB, tC]; norm_num
      rw [hz1_1, hz1_2, h2_eq]; ring
    · have hdbl : dbl3 2 7 = 5 := by decide
      rw [hdbl] at htel ⊢
      simp only [show ¬ ((7 : ℕ) % 9 = 2 ∨ (7 : ℕ) % 9 = 8) by omega, ↓reduceIte] at htel
      have hlin : h3 γ * (perronZ γ 2 7 - zStar 7) - (2 : ℝ) ^ (-γ) * (perronZ γ 2 5 - zStar 5) =
          (h3 γ * perronZ γ 2 7 - (2 : ℝ) ^ (-γ) * perronZ γ 2 5) -
          (h3 γ * zStar 7 - (2 : ℝ) ^ (-γ) * zStar 5) := by ring
      rw [hlin, htel]; dsimp only [zStar, tA, tB, tC]; norm_num
      rw [hz1_1, hz1_2, h2_eq]; ring
    · have hdbl : dbl3 2 8 = 7 := by decide
      have hob : oddBase3 2 8 = 2 := by decide
      rw [hdbl] at htel ⊢; rw [hob] at htel
      have hlin : h3 γ * (perronZ γ 2 8 - zStar 8) - (2 : ℝ) ^ (-γ) * (perronZ γ 2 7 - zStar 7) =
          (h3 γ * perronZ γ 2 8 - (2 : ℝ) ^ (-γ) * perronZ γ 2 7) -
          (h3 γ * zStar 8 - (2 : ℝ) ^ (-γ) * zStar 7) := by ring
      rw [hlin, htel]; dsimp only [zStar, tA, tB, tC]; norm_num
      rw [hz1_1, hz1_2, h2_eq, h32_eq]
      dsimp only [D]; field_simp [ne_of_gt hD_pos, ne_of_gt h1r]; ring
  have heq := resolvent_homog_zero_b30 (by omega : 1 ≤ 2) γ hd
  have h1p := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ 1) γ (by rw [mem_U3_iff_b30]; norm_num : (1 : ℕ) ∈ U3 1))
  have h2p := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ 1) γ (by rw [mem_U3_iff_b30]; norm_num : (2 : ℕ) ∈ U3 1))
  have hz_eq : ∀ u ∈ U3 2, perronZ γ 2 u = zStar u := fun u hu => sub_eq_zero.1 (heq u hu)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fiberRatio; rw [hz_eq 1 (by rw [mem_U3_iff_b30]; norm_num)]; dsimp only [zStar, tA]; norm_num; field_simp [h1p]
  · unfold fiberRatio; rw [hz_eq 2 (by rw [mem_U3_iff_b30]; norm_num)]; dsimp only [zStar, tA]; norm_num; field_simp [h2p]
  · unfold fiberRatio; rw [hz_eq 4 (by rw [mem_U3_iff_b30]; norm_num)]; dsimp only [zStar, tC]; norm_num; field_simp [h1p]
  · unfold fiberRatio; rw [hz_eq 5 (by rw [mem_U3_iff_b30]; norm_num)]; dsimp only [zStar, tB]; norm_num; field_simp [h2p]
  · unfold fiberRatio; rw [hz_eq 7 (by rw [mem_U3_iff_b30]; norm_num)]; dsimp only [zStar, tB]; norm_num; field_simp [h1p]
  · unfold fiberRatio; rw [hz_eq 8 (by rw [mem_U3_iff_b30]; norm_num)]; dsimp only [zStar, tC]; norm_num; field_simp [h2p]

private lemma harnack_envelope_le_one_b30 {γ : ℝ} (hγ1 : γ ≤ 1) :
    (2 / 7 : ℝ) ≤ harnackMin γ 2 ∧ harnackMax γ 2 ≤ 11 / 7 := by
  set r := (2 : ℝ) ^ (-γ) / h3 γ
  set D := 1 + r ^ 2 + r ^ 4
  have hr_lo : (1 / 2 : ℝ) ≤ r := p0_ge_half_of_le_one_b30 hγ1
  have hr_hi : r < 1 := (p0_pos_lt_one_b30 γ).2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hex := fiberRatio_level2_exact_b30 γ
  have htB_lo : (2 / 7 : ℝ) ≤ 3 * r ^ 3 / D := by
    rw [div_le_div_iff₀ (by norm_num) hD_pos]
    have hfac : 7 * (3 * r ^ 3) - 2 * D = (2 * r - 1) * (2 + 4 * r + 9 * r ^ 2 + r ^ 2 * (1 - r)) := by
      dsimp only [D]; ring
    have hpos : 0 ≤ (2 * r - 1) * (2 + 4 * r + 9 * r ^ 2 + r ^ 2 * (1 - r)) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg r])
    linarith
  have htA_lo : (2 / 7 : ℝ) ≤ 3 * r / D := by
    have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
    exact le_trans htB_lo (div_le_div_of_nonneg_right (by linarith) (le_of_lt hD_pos))
  have htC_lo : (2 / 7 : ℝ) ≤ 3 * (1 - r + r ^ 2 - r ^ 3 + r ^ 4) / D := by
    rw [div_le_div_iff₀ (by norm_num) hD_pos]
    have hsos : 7 * (3 * (1 - r + r ^ 2 - r ^ 3 + r ^ 4)) - 2 * D =
        (21 / 2 : ℝ) * (r - 1) ^ 2 + (21 / 2 : ℝ) * r ^ 2 * (r - 1) ^ 2 +
        (17 / 2 : ℝ) * (r ^ 2 - 1) ^ 2 + 15 * r ^ 2 := by
      dsimp only [D]; ring
    have hpos : 0 ≤ (21 / 2 : ℝ) * (r - 1) ^ 2 + (21 / 2 : ℝ) * r ^ 2 * (r - 1) ^ 2 +
        (17 / 2 : ℝ) * (r ^ 2 - 1) ^ 2 + 15 * r ^ 2 := by positivity
    linarith
  have htA_hi : 3 * r / D ≤ 11 / 7 := by
    rw [div_le_div_iff₀ hD_pos (by norm_num)]
    have hsos : 11 * D - 7 * (3 * r) = 11 * r ^ 4 + 11 * (r - 1) ^ 2 + r := by
      dsimp only [D]; ring
    have hpos : 0 ≤ 11 * r ^ 4 + 11 * (r - 1) ^ 2 + r := by
      nlinarith [sq_nonneg (r ^ 2), sq_nonneg (r - 1)]
    linarith
  have htB_hi : 3 * r ^ 3 / D ≤ 11 / 7 := by
    have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r]
    exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hD_pos)) htA_hi
  have htC_hi : 3 * (1 - r + r ^ 2 - r ^ 3 + r ^ 4) / D ≤ 11 / 7 := by
    rw [div_le_div_iff₀ hD_pos (by norm_num)]
    have hfac : 11 * D - 7 * (3 * (1 - r + r ^ 2 - r ^ 3 + r ^ 4)) =
        (2 * r - 1) * (5 * r ^ 2 * (1 - r) + 3 * r ^ 2 + (10 - r)) := by
      dsimp only [D]; ring
    have hpos : 0 ≤ (2 * r - 1) * (5 * r ^ 2 * (1 - r) + 3 * r ^ 2 + (10 - r)) :=
      mul_nonneg (by linarith) (by nlinarith [sq_nonneg r])
    linarith
  have hall : ∀ u ∈ U3 2, (2 / 7 : ℝ) ≤ fiberRatio γ 2 u ∧ fiberRatio γ 2 u ≤ 11 / 7 := by
    intro u hu
    have hu_cases : u = 1 ∨ u = 2 ∨ u = 4 ∨ u = 5 ∨ u = 7 ∨ u = 8 := by
      have := mem_U3_iff_b30.1 hu; omega
    rcases hu_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hex.1]; exact ⟨htA_lo, htA_hi⟩
    · rw [hex.2.1]; exact ⟨htA_lo, htA_hi⟩
    · rw [hex.2.2.1]; exact ⟨htC_lo, htC_hi⟩
    · rw [hex.2.2.2.1]; exact ⟨htB_lo, htB_hi⟩
    · rw [hex.2.2.2.2.1]; exact ⟨htB_lo, htB_hi⟩
    · rw [hex.2.2.2.2.2]; exact ⟨htC_lo, htC_hi⟩
  obtain ⟨u1, hu1, hu1_eq⟩ := (harnackMin_spec_b30 (by omega : 1 ≤ 2) γ).2
  obtain ⟨u2, hu2, hu2_eq⟩ := (harnackMax_spec_b30 (by omega : 1 ≤ 2) γ).2
  exact ⟨by rw [hu1_eq]; exact (hall u1 hu1).1, by rw [hu2_eq]; exact (hall u2 hu2).2⟩

/-- **Theorem 1 (`[LT3A]` — Universal All-`γ` Harnack Fiber Monotonicity & Exact `[2/7, 11/7]` Envelope)**:
1. **Strict Positivity (`∀ L ≥ 1, ∀ γ : ℝ, ∀ u ∈ U_3(L)`)**: `0 < perronZ γ L u`.
2. **Unconditional All-`γ` Harnack Fiber Monotonicity (`∀ L ≥ 3, ∀ γ : ℝ`)**:
   `0 < harnackMin γ 2 ≤ harnackMin γ (L - 1) ≤ harnackMin γ L ≤ 1 ≤ harnackMax γ L ≤ harnackMax γ (L - 1) ≤ harnackMax γ 2`.
3. **Universal All-`γ ≤ 1`, All-`L ≥ 2` Exact `[2/7, 11/7]` Envelope**:
   `∀ γ ≤ 1, ∀ L ≥ 2, ∀ u ∈ U_3(L), 2 / 7 ≤ fiberRatio γ L u ≤ 11 / 7`.
4. **Exact Rational `L = 2, γ = 1` Values & Attainment**:
   `perronZ 1 2` takes exact values `(16/21, 32/21, 22/21, 8/21, 4/21, 44/21)` on `(1, 2, 4, 5, 7, 8)`,
   with `harnackMin 1 2 = 2 / 7` and `harnackMax 1 2 = 11 / 7`. -/
theorem universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope :
    (∀ (L : ℕ) (γ : ℝ), 1 ≤ L → ∀ u ∈ U3 L, 0 < perronZ γ L u) ∧
    (∀ (L : ℕ) (γ : ℝ), 3 ≤ L →
      0 < harnackMin γ 2 ∧
      harnackMin γ 2 ≤ harnackMin γ (L - 1) ∧
      harnackMin γ (L - 1) ≤ harnackMin γ L ∧
      harnackMin γ L ≤ 1 ∧
      1 ≤ harnackMax γ L ∧
      harnackMax γ L ≤ harnackMax γ (L - 1) ∧
      harnackMax γ (L - 1) ≤ harnackMax γ 2) ∧
    (∀ (γ : ℝ) (L : ℕ), γ ≤ 1 → 2 ≤ L → ∀ u ∈ U3 L,
      (2 / 7 : ℝ) ≤ fiberRatio γ L u ∧ fiberRatio γ L u ≤ 11 / 7) ∧
    (perronZ 1 2 1 = 16 / 21 ∧ perronZ 1 2 2 = 32 / 21 ∧ perronZ 1 2 4 = 22 / 21 ∧
      perronZ 1 2 5 = 8 / 21 ∧ perronZ 1 2 7 = 4 / 21 ∧ perronZ 1 2 8 = 44 / 21 ∧
      harnackMin 1 2 = 2 / 7 ∧ harnackMax 1 2 = 11 / 7) := by
  refine ⟨fun L γ hL _ hu => perronZ_pos_b30 hL γ hu, ?_, ?_, ?_⟩
  · intro L γ hL
    have h2 := harnack_pos_and_unit_b30 (by omega : 2 ≤ 2) γ
    have hL_u := harnack_pos_and_unit_b30 (by omega : 2 ≤ L) γ
    have hstep := harnack_monotone_step_b30 hL γ
    have hge := harnack_ge_level2_b30 (by omega : 2 ≤ L - 1) γ
    exact ⟨h2.1, hge.1, hstep.1, hL_u.2.1, hL_u.2.2, hstep.2, hge.2⟩
  · intro γ L hγ1 hL u hu
    have henv := harnack_envelope_le_one_b30 hγ1
    have hge := harnack_ge_level2_b30 hL γ
    have hmin := (harnackMin_spec_b30 (by omega : 1 ≤ L) γ).1 u hu
    have hmax := (harnackMax_spec_b30 (by omega : 1 ≤ L) γ).1 u hu
    exact ⟨le_trans henv.1 (le_trans hge.1 hmin), le_trans hmax (le_trans hge.2 henv.2)⟩
  · have hh3_1 : h3 1 = 1 := by unfold h3 hGen; norm_num
    have hr1 : (2 : ℝ) ^ (-(1 : ℝ)) / h3 1 = 1 / 2 := by rw [hh3_1]; norm_num
    have hz1_1 : perronZ 1 1 1 = 2 / 3 := by unfold perronZ; rw [hh3_1]; norm_num
    have hz1_2 : perronZ 1 1 2 = 4 / 3 := by unfold perronZ; rw [hh3_1]; norm_num
    have hex := fiberRatio_level2_exact_b30 1
    dsimp only at hex
    rw [hr1] at hex
    have hval : ∀ (u : ℕ) (v : ℝ), fiberRatio 1 2 u = v →
        perronZ 1 2 u = v * perronZ 1 1 (u % 3) := by
      intro u v hv
      unfold fiberRatio at hv
      have hne : perronZ 1 1 (u % 3) ≠ 0 := by
        have : u % 3 = 1 ∨ u % 3 = 2 ∨ u % 3 = 0 := by omega
        rcases this with h | h | h
        · rw [h, hz1_1]; norm_num
        · rw [h, hz1_2]; norm_num
        · unfold perronZ; rw [hh3_1, h]; norm_num
      have := (div_eq_iff hne).1 (by simpa using hv)
      exact this
    have hz2_1 : perronZ 1 2 1 = 16 / 21 := by
      have := hval 1 _ hex.1; rw [show (1 : ℕ) % 3 = 1 from rfl, hz1_1] at this; linarith
    have hz2_2 : perronZ 1 2 2 = 32 / 21 := by
      have := hval 2 _ hex.2.1; rw [show (2 : ℕ) % 3 = 2 from rfl, hz1_2] at this; linarith
    have hz2_4 : perronZ 1 2 4 = 22 / 21 := by
      have := hval 4 _ hex.2.2.1; rw [show (4 : ℕ) % 3 = 1 from rfl, hz1_1] at this; linarith
    have hz2_5 : perronZ 1 2 5 = 8 / 21 := by
      have := hval 5 _ hex.2.2.2.1; rw [show (5 : ℕ) % 3 = 2 from rfl, hz1_2] at this; linarith
    have hz2_7 : perronZ 1 2 7 = 4 / 21 := by
      have := hval 7 _ hex.2.2.2.2.1; rw [show (7 : ℕ) % 3 = 1 from rfl, hz1_1] at this; linarith
    have hz2_8 : perronZ 1 2 8 = 44 / 21 := by
      have := hval 8 _ hex.2.2.2.2.2; rw [show (8 : ℕ) % 3 = 2 from rfl, hz1_2] at this; linarith
    have henv := harnack_envelope_le_one_b30 (le_refl (1 : ℝ))
    have hmin_le : harnackMin 1 2 ≤ 2 / 7 := by
      have h5 := (harnackMin_spec_b30 (by omega : 1 ≤ 2) 1).1 5 (by rw [mem_U3_iff_b30]; norm_num)
      rw [hex.2.2.2.1] at h5; linarith
    have hmax_ge : 11 / 7 ≤ harnackMax 1 2 := by
      have h8 := (harnackMax_spec_b30 (by omega : 1 ≤ 2) 1).1 8 (by rw [mem_U3_iff_b30]; norm_num)
      rw [hex.2.2.2.2.2] at h8; linarith
    exact ⟨hz2_1, hz2_2, hz2_4, hz2_5, hz2_7, hz2_8,
      le_antisymm hmin_le henv.1, le_antisymm henv.2 hmax_ge⟩

/-! ============================================================================================
    §2. `[LT3B]` + `[LU3A]` Exact `z_L`-Cancelled `χ²` Domination, Reverse-vs-Forward KL,
        Telescoping Harnack-Shannon Master Sum, & Zero-Table Lemma (A) Knockout Bridge
    ============================================================================================ -/

/-- Elementary `3`-line calculus lemma: for ALL `0 < c ≤ 1` and `t ≥ c`,
`-log t + t - 1 ≤ (1 / c) * (t * log t - t + 1)`! -/
private lemma rev_kl_le_fwd_kl_scalar_b30 {c t : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (ht : c ≤ t) :
    -Real.log t + t - 1 ≤ (1 / c) * (t * Real.log t - t + 1) := by
  have ht0 : 0 < t := lt_of_lt_of_le hc0 ht
  -- Equivalent to g(t) := (t + c) * log t - (1 + c) * (t - 1) ≥ 0
  let g : ℝ → ℝ := fun x => (x + c) * Real.log x - (1 + c) * (x - 1)
  have hderiv : ∀ x : ℝ, 0 < x → HasDerivAt g (Real.log x + c / x - c) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => y + c) 1 x := (hasDerivAt_id x).add_const c
    have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx)
    have h3 : HasDerivAt (fun y : ℝ => (y + c) * Real.log y) (1 * Real.log x + (x + c) * x⁻¹) x :=
      h1.mul h2
    have h4 : HasDerivAt (fun y : ℝ => (1 + c) * (y - 1)) ((1 + c) * 1) x :=
      ((hasDerivAt_id x).sub_const 1).const_mul (1 + c)
    have h5 := h3.sub h4
    have heq : 1 * Real.log x + (x + c) * x⁻¹ - (1 + c) * 1 = Real.log x + c / x - c := by
      field_simp [ne_of_gt hx]; ring
    rwa [heq] at h5
  have hg1 : g 1 = 0 := by dsimp only [g]; simp
  have hg_nn : 0 ≤ g t := by
    by_cases hle1 : t ≤ 1
    · -- Antitone on [c, 1] since g'(x) = log x + c/x - c ≤ (x - 1) + c(1/x - 1) = (x - 1)(1 - c/x) ≤ 0
      have hanti : AntitoneOn g (Set.Icc c 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc c 1) ?_ ?_ ?_
        · intro x hx
          exact (hderiv x (lt_of_lt_of_le hc0 hx.1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x (lt_trans hc0 hx.1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx0 : 0 < x := lt_trans hc0 hx.1
          rw [(hderiv x hx0).deriv]
          have hlog := Real.log_le_sub_one_of_pos hx0
          have hcx : c / x ≤ 1 := (div_le_one hx0).2 (le_of_lt hx.1)
          have hmul : (x - 1) * (1 - c / x) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.2]) (by linarith)
          have hident : (x - 1) + c / x - c = (x - 1) * (1 - c / x) := by
            field_simp [ne_of_gt hx0]; ring
          linarith
      have := hanti ⟨ht, hle1⟩ ⟨hc1, le_rfl⟩ hle1
      linarith
    · -- Monotone on [1, ∞) since g'(x) = log x - c(1 - 1/x) ≥ (1 - c)(1 - 1/x) ≥ 0
      have hge1 : 1 ≤ t := le_of_not_ge hle1
      have hmono : MonotoneOn g (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · intro x hx
          exact (hderiv x (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          exact (hderiv x (lt_trans (by norm_num) hx)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ici] at hx
          have hx0 : 0 < x := lt_trans (by norm_num) hx
          rw [(hderiv x hx0).deriv]
          have hinv_log : 1 - 1 / x ≤ Real.log x := by
            have := Real.log_le_sub_one_of_pos (inv_pos.2 hx0)
            rw [Real.log_inv] at this
            linarith [show x⁻¹ = 1 / x from one_div x |>.symm]
          have h1x_nn : 0 ≤ 1 - 1 / x := by
            rw [sub_nonneg, div_le_one hx0]; exact le_of_lt hx
          have hrew : 1 - 1 / x + c / x - c = (1 - c) * (1 - 1 / x) := by
            field_simp [ne_of_gt hx0]; ring
          have hnn : 0 ≤ (1 - c) * (1 - 1 / x) := mul_nonneg (by linarith) h1x_nn
          linarith
      have := hmono (le_refl (1 : ℝ)) hge1 hge1
      linarith
  rw [one_div_mul_eq_div, le_div_iff₀ hc0]
  dsimp only [g] at hg_nn
  linarith

private lemma fwdKL_eq_sub_shannonH_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    fwdKL γ L = shannonH γ L - shannonH γ (L - 1) := by
  unfold fwdKL shannonH fiberRatio
  have hterms : ∀ u ∈ U3 L,
      perronZ γ L u * Real.log (perronZ γ L u / perronZ γ (L - 1) (u % 3 ^ (L - 1))) =
      perronZ γ L u * Real.log (perronZ γ L u) -
        perronZ γ L u * Real.log (perronZ γ (L - 1) (u % 3 ^ (L - 1))) := by
    intro u hu
    rw [Real.log_div (ne_of_gt (perronZ_pos_b30 (by omega) γ hu))
      (ne_of_gt (perronZ_pos_b30 (by omega) γ (mem_U3_mod_pred_b30 hL hu)))]
    ring
  rw [Finset.sum_congr rfl hterms, Finset.sum_sub_distrib, mul_sub]
  congr 1
  rw [sum_U3_fiber_b30 hL, card_U3_succ_b30 hL]
  have hfib : ∀ v ∈ U3 (L - 1),
      ∑ j ∈ Finset.range 3,
        perronZ γ L (v + j * 3 ^ (L - 1)) *
          Real.log (perronZ γ (L - 1) ((v + j * 3 ^ (L - 1)) % 3 ^ (L - 1))) =
      3 * (perronZ γ (L - 1) v * Real.log (perronZ γ (L - 1) v)) := by
    intro v hv
    have hvlt := (mem_U3_iff_b30.1 hv).1
    have hmod : ∀ j ∈ Finset.range 3,
        perronZ γ L (v + j * 3 ^ (L - 1)) *
          Real.log (perronZ γ (L - 1) ((v + j * 3 ^ (L - 1)) % 3 ^ (L - 1))) =
        perronZ γ L (v + j * 3 ^ (L - 1)) * Real.log (perronZ γ (L - 1) v) := by
      intro j _
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    rw [Finset.sum_congr rfl hmod, ← Finset.sum_mul]
    have hc := perronZ_coarseProj_b30 hL γ hv
    unfold coarseProj at hc
    rw [Nat.mod_eq_of_lt hvlt] at hc
    have hsum3 : ∑ j ∈ Finset.range 3, perronZ γ L (v + j * 3 ^ (L - 1)) = 3 * perronZ γ (L - 1) v := by
      linarith
    rw [hsum3]; ring
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  have hcard := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ L - 1))
  field_simp [hcard]

private lemma shannonH_nonneg_b30 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) : 0 ≤ shannonH γ L := by
  unfold shannonH
  have hterm : ∀ u ∈ U3 L, perronZ γ L u - 1 ≤ perronZ γ L u * Real.log (perronZ γ L u) := by
    intro u hu
    have hpos := perronZ_pos_b30 hL γ hu
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
    rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hpos), mul_one] at hmul
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have hmean := perronZ_mean_one_b30 hL γ
  have hcard_pos := card_U3_pos_b30 hL
  have hsum_eq : ∑ u ∈ U3 L, perronZ γ L u = ((U3 L).card : ℝ) := by
    field_simp [ne_of_gt hcard_pos] at hmean; linarith
  have hge0 : 0 ≤ ∑ u ∈ U3 L, perronZ γ L u * Real.log (perronZ γ L u) := by linarith
  exact mul_nonneg (by positivity) hge0

private lemma shannonH_le_log_l2Sq_b30 {L : ℕ} (hL : 1 ≤ L) (γ : ℝ) :
    shannonH γ L ≤ Real.log (l2SqU3 L (perronZ γ L)) := by
  have hcard_pos := card_U3_pos_b30 hL
  set M := l2SqU3 L (perronZ γ L)
  have hM_pos : 0 < M := by
    dsimp only [M]; unfold l2SqU3
    obtain ⟨u0, hu0⟩ := U3_nonempty_b30 hL
    have hsq_pos : 0 < (perronZ γ L u0) ^ 2 := sq_pos_of_pos (perronZ_pos_b30 hL γ hu0)
    have hle : (perronZ γ L u0) ^ 2 ≤ ∑ u ∈ U3 L, (perronZ γ L u) ^ 2 :=
      Finset.single_le_sum (fun u _ => sq_nonneg _) hu0
    exact mul_pos (by positivity) (lt_of_lt_of_le hsq_pos hle)
  have hterm : ∀ u ∈ U3 L,
      perronZ γ L u * (Real.log (perronZ γ L u) - Real.log M) ≤
        (perronZ γ L u) ^ 2 / M - perronZ γ L u := by
    intro u hu
    have hpos := perronZ_pos_b30 hL γ hu
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hM_pos)
    rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hM_pos)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
    have hr : perronZ γ L u * (perronZ γ L u / M - 1) = (perronZ γ L u) ^ 2 / M - perronZ γ L u := by ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hlhs : ∑ u ∈ U3 L, perronZ γ L u * (Real.log (perronZ γ L u) - Real.log M) =
      (∑ u ∈ U3 L, perronZ γ L u * Real.log (perronZ γ L u)) -
        Real.log M * (∑ u ∈ U3 L, perronZ γ L u) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm]
  have hrhs : ∑ u ∈ U3 L, ((perronZ γ L u) ^ 2 / M - perronZ γ L u) =
      (∑ u ∈ U3 L, (perronZ γ L u) ^ 2) / M - ∑ u ∈ U3 L, perronZ γ L u := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hlhs, hrhs] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((U3 L).card : ℝ))
  have hmean := perronZ_mean_one_b30 hL γ
  have hM_def : (1 / ((U3 L).card : ℝ)) * ((∑ u ∈ U3 L, (perronZ γ L u) ^ 2) / M) = 1 := by
    have : (1 / ((U3 L).card : ℝ)) * ((∑ u ∈ U3 L, (perronZ γ L u) ^ 2) / M) = M / M := by
      dsimp only [M]; unfold l2SqU3; ring
    rw [this, div_self (ne_of_gt hM_pos)]
  unfold shannonH
  have h1 : (1 / ((U3 L).card : ℝ)) *
      ((∑ u ∈ U3 L, perronZ γ L u * Real.log (perronZ γ L u)) -
        Real.log M * ∑ u ∈ U3 L, perronZ γ L u) =
      (1 / ((U3 L).card : ℝ)) * (∑ u ∈ U3 L, perronZ γ L u * Real.log (perronZ γ L u)) -
        Real.log M * ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, perronZ γ L u) := by ring
  have h2 : (1 / ((U3 L).card : ℝ)) *
      ((∑ u ∈ U3 L, (perronZ γ L u) ^ 2) / M - ∑ u ∈ U3 L, perronZ γ L u) =
      (1 / ((U3 L).card : ℝ)) * ((∑ u ∈ U3 L, (perronZ γ L u) ^ 2) / M) -
        ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, perronZ γ L u) := by ring
  rw [h1, h2, hmean, hM_def] at hmul
  linarith

private lemma fwdKL_nonneg_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) : 0 ≤ fwdKL γ L := by
  unfold fwdKL
  rw [sum_U3_fiber_b30 hL]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v hv => ?_)
  have hzv := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hv
  have hvlt := (mem_U3_iff_b30.1 hv).1
  have hterm : ∀ j ∈ Finset.range 3,
      perronZ γ L (v + j * 3 ^ (L - 1)) - perronZ γ (L - 1) v ≤
        perronZ γ L (v + j * 3 ^ (L - 1)) * Real.log (fiberRatio γ L (v + j * 3 ^ (L - 1))) := by
    intro j hj
    have hmem := mem_U3_fiber_lift_b30 j hL hv (Finset.mem_range.1 hj)
    have hzu := perronZ_pos_b30 (by omega : 1 ≤ L) γ hmem
    have hrat_eq : fiberRatio γ L (v + j * 3 ^ (L - 1)) = perronZ γ L (v + j * 3 ^ (L - 1)) / perronZ γ (L - 1) v := by
      unfold fiberRatio; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    rw [hrat_eq]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hzv hzu)
    have hlog_neg : Real.log (perronZ γ (L - 1) v / perronZ γ L (v + j * 3 ^ (L - 1))) =
        -Real.log (perronZ γ L (v + j * 3 ^ (L - 1)) / perronZ γ (L - 1) v) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_neg] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hzu)
    have hr : perronZ γ L (v + j * 3 ^ (L - 1)) * (perronZ γ (L - 1) v / perronZ γ L (v + j * 3 ^ (L - 1)) - 1) =
        perronZ γ (L - 1) v - perronZ γ L (v + j * 3 ^ (L - 1)) := by
      field_simp [ne_of_gt hzu]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hc := perronZ_coarseProj_b30 hL γ hv
  unfold coarseProj at hc; rw [Nat.mod_eq_of_lt hvlt] at hc
  norm_num at hsum; linarith

private lemma piZ_defect_le_revKL_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤
      ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * revKL γ L := by
  have hz_pos : ∀ u ∈ U3 L, 0 < perronZ γ L u := fun _ hu => perronZ_pos_b30 (by omega) γ hu
  have heig : ∀ u ∈ U3 L, bellmanOp L γ arithMean3 (perronZ γ L) u = h3 γ * perronZ γ L u :=
    fun _ hu => perronZ_bellmanArith_b30 hL γ hu
  have hdef := exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.1 hL γ hz_pos heig
  have hsplit : ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u =
      ∑ u ∈ Act3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u := by
    have h1 := (Finset.sum_filter_add_sum_filter_not (s := U3 L)
      (p := fun u => u % 9 = 2 ∨ u % 9 = 8)
      (f := fun u => piZ γ L u * pbDefect L γ (perronZ γ L) u)).symm
    rw [h1]
    have h0 : ∑ u ∈ (U3 L).filter (fun u => ¬ (u % 9 = 2 ∨ u % 9 = 8)),
        piZ γ L u * pbDefect L γ (perronZ γ L) u = 0 :=
      Finset.sum_eq_zero fun u hu => by
        have hu' := Finset.mem_filter.1 hu
        rw [hdef.2.1 u hu'.1 hu'.2, mul_zero]
    rw [h0, add_zero]; rfl
  rw [hsplit]
  have hcard_pos := card_U3_pos_b30 (by omega : 1 ≤ L)
  have hh_pos := h3_pos_b30 γ
  have hterm : ∀ u ∈ Act3 L,
      piZ γ L u * pbDefect L γ (perronZ γ L) u ≤
      (((3 : ℝ) / 2) ^ γ / (h3 γ * ((U3 L).card : ℝ))) *
        (perronZ γ (L - 1) (oddBase3 L u) *
          Real.log (perronZ γ (L - 1) (oddBase3 L u) /
            geomMean3 (perronZ γ L (oddLift3 L u 0))
                      (perronZ γ L (oddLift3 L u 1))
                      (perronZ γ L (oddLift3 L u 2)))) := by
    intro u hu
    have hzu := hz_pos u (Finset.mem_filter.1 hu).1
    have hpi_nn : 0 ≤ piZ γ L u := div_nonneg (le_of_lt hzu) (le_of_lt hcard_pos)
    have hle := hdef.2.2 u hu
    dsimp only at hle
    rw [perronZ_arithMean_eq_pred_b30 hL γ hu] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hpi_nn
    have hcancel : piZ γ L u *
        ((((3 : ℝ) / 2) ^ γ * perronZ γ (L - 1) (oddBase3 L u)) / (h3 γ * perronZ γ L u) *
          Real.log (perronZ γ (L - 1) (oddBase3 L u) /
            geomMean3 (perronZ γ L (oddLift3 L u 0))
                      (perronZ γ L (oddLift3 L u 1))
                      (perronZ γ L (oddLift3 L u 2)))) =
        (((3 : ℝ) / 2) ^ γ / (h3 γ * ((U3 L).card : ℝ))) *
          (perronZ γ (L - 1) (oddBase3 L u) *
            Real.log (perronZ γ (L - 1) (oddBase3 L u) /
              geomMean3 (perronZ γ L (oddLift3 L u 0))
                        (perronZ γ L (oddLift3 L u 1))
                        (perronZ γ L (oddLift3 L u 2)))) := by
      unfold piZ
      field_simp [ne_of_gt hzu, ne_of_gt hh_pos, ne_of_gt hcard_pos]
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  have hbij :
      ∑ u ∈ Act3 L, perronZ γ (L - 1) (oddBase3 L u) *
        Real.log (perronZ γ (L - 1) (oddBase3 L u) /
          geomMean3 (perronZ γ L (oddLift3 L u 0))
                    (perronZ γ L (oddLift3 L u 1))
                    (perronZ γ L (oddLift3 L u 2))) =
      ∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
        Real.log (perronZ γ (L - 1) v /
          geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 2 * 3 ^ (L - 1)))) :=
    sum_Act3_oddBase3_b30 hL (fun v =>
      perronZ γ (L - 1) v *
        Real.log (perronZ γ (L - 1) v /
          geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 2 * 3 ^ (L - 1)))))
  rw [hbij] at hsum
  unfold revKL
  rw [card_U3_succ_b30 hL] at hsum
  have hrew : ((3 : ℝ) / 2) ^ γ / (h3 γ * (3 * ((U3 (L - 1)).card : ℝ))) *
      (∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
        Real.log (perronZ γ (L - 1) v /
          geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 2 * 3 ^ (L - 1))))) =
      ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) *
        ((1 / ((U3 (L - 1)).card : ℝ)) *
          ∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
            Real.log (perronZ γ (L - 1) v /
              geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                        (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                        (perronZ γ L (v + 2 * 3 ^ (L - 1))))) := by ring
  linarith

private lemma log_am_div_gm_eq_avg_neg_log_b30 {a b c m : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m) :
    Real.log (m / geomMean3 a b c) =
      (1 / 3 : ℝ) * (-Real.log (a / m) + -Real.log (b / m) + -Real.log (c / m)) := by
  unfold geomMean3
  have hprod_pos : 0 < a * b * c := mul_pos (mul_pos ha hb) hc
  have hgm_pos : 0 < (a * b * c) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hprod_pos _
  rw [Real.log_div (ne_of_gt hm) (ne_of_gt hgm_pos),
    Real.log_rpow hprod_pos, Real.log_mul (ne_of_gt (mul_pos ha hb)) (ne_of_gt hc),
    Real.log_mul (ne_of_gt ha) (ne_of_gt hb),
    Real.log_div (ne_of_gt ha) (ne_of_gt hm),
    Real.log_div (ne_of_gt hb) (ne_of_gt hm),
    Real.log_div (ne_of_gt hc) (ne_of_gt hm)]
  ring

private lemma revKL_le_chi2_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    revKL γ L ≤ (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, (shellZ γ L u) ^ 2 / perronZ γ L u := by
  unfold revKL
  rw [sum_U3_fiber_b30 hL, card_U3_succ_b30 hL]
  have hfib : ∀ v ∈ U3 (L - 1),
      perronZ γ (L - 1) v *
        Real.log (perronZ γ (L - 1) v /
          geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 2 * 3 ^ (L - 1)))) ≤
      (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
        (shellZ γ L (v + j * 3 ^ (L - 1))) ^ 2 / perronZ γ L (v + j * 3 ^ (L - 1)) := by
    intro v hv
    have hzv := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hv
    have hvlt := (mem_U3_iff_b30.1 hv).1
    have hz0 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 0 hL hv (by omega))
    have hz1 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 1 hL hv (by omega))
    have hz2 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 2 hL hv (by omega))
    rw [log_am_div_gm_eq_avg_neg_log_b30 hz0 hz1 hz2 hzv]
    have hsum3 : perronZ γ L (v + 0 * 3 ^ (L - 1)) + perronZ γ L (v + 1 * 3 ^ (L - 1)) +
        perronZ γ L (v + 2 * 3 ^ (L - 1)) = 3 * perronZ γ (L - 1) v := by
      have hc := perronZ_coarseProj_b30 hL γ hv
      unfold coarseProj at hc
      rw [Nat.mod_eq_of_lt hvlt, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hc
      linarith
    have hneg_log : ∀ x : ℝ, 0 < x → -Real.log (x / perronZ γ (L - 1) v) ≤ perronZ γ (L - 1) v / x - 1 := by
      intro x hx
      have h1 := Real.log_le_sub_one_of_pos (div_pos hzv hx)
      have h2 : Real.log (perronZ γ (L - 1) v / x) = -Real.log (x / perronZ γ (L - 1) v) := by
        rw [← Real.log_inv, inv_div]
      linarith
    have h0 := hneg_log _ hz0
    have h1 := hneg_log _ hz1
    have h2 := hneg_log _ hz2
    have hsh : ∀ j : ℕ, shellZ γ L (v + j * 3 ^ (L - 1)) =
        perronZ γ L (v + j * 3 ^ (L - 1)) - perronZ γ (L - 1) v := by
      intro j; unfold shellZ
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, hsh 0, hsh 1, hsh 2]
    have hident : ∀ x : ℝ, 0 < x →
        perronZ γ (L - 1) v * (perronZ γ (L - 1) v / x - 1) + (x - perronZ γ (L - 1) v) =
          (x - perronZ γ (L - 1) v) ^ 2 / x := by
      intro x hx; field_simp [ne_of_gt hx]; ring
    have hi0 := hident _ hz0
    have hi1 := hident _ hz1
    have hi2 := hident _ hz2
    have hcomb : perronZ γ (L - 1) v * ((1 / 3 : ℝ) *
        (-Real.log (perronZ γ L (v + 0 * 3 ^ (L - 1)) / perronZ γ (L - 1) v) +
         -Real.log (perronZ γ L (v + 1 * 3 ^ (L - 1)) / perronZ γ (L - 1) v) +
         -Real.log (perronZ γ L (v + 2 * 3 ^ (L - 1)) / perronZ γ (L - 1) v))) ≤
        (1 / 3 : ℝ) *
        (perronZ γ (L - 1) v * (perronZ γ (L - 1) v / perronZ γ L (v + 0 * 3 ^ (L - 1)) - 1) +
         perronZ γ (L - 1) v * (perronZ γ (L - 1) v / perronZ γ L (v + 1 * 3 ^ (L - 1)) - 1) +
         perronZ γ (L - 1) v * (perronZ γ (L - 1) v / perronZ γ L (v + 2 * 3 ^ (L - 1)) - 1)) := by
      nlinarith
    linarith
  have hsum := Finset.sum_le_sum hfib
  rw [← Finset.mul_sum] at hsum
  have hcard_pos := card_U3_pos_b30 (by omega : 1 ≤ L - 1)
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((U3 (L - 1)).card : ℝ))
  have hrew : (1 / ((U3 (L - 1)).card : ℝ)) *
      ((1 / 3 : ℝ) * ∑ v ∈ U3 (L - 1), ∑ j ∈ Finset.range 3,
        (shellZ γ L (v + j * 3 ^ (L - 1))) ^ 2 / perronZ γ L (v + j * 3 ^ (L - 1))) =
      (1 / (3 * ((U3 (L - 1)).card : ℝ))) * ∑ v ∈ U3 (L - 1), ∑ j ∈ Finset.range 3,
        (shellZ γ L (v + j * 3 ^ (L - 1))) ^ 2 / perronZ γ L (v + j * 3 ^ (L - 1)) := by ring
  linarith

private lemma revKL_le_inv_harnack_fwdKL_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    revKL γ L ≤ (1 / harnackMin γ L) * fwdKL γ L := by
  have hu_h := harnack_pos_and_unit_b30 hL γ
  have hmin_spec := (harnackMin_spec_b30 (by omega : 1 ≤ L) γ).1
  unfold revKL fwdKL
  rw [sum_U3_fiber_b30 hL, card_U3_succ_b30 hL]
  have hfib : ∀ v ∈ U3 (L - 1),
      perronZ γ (L - 1) v *
        Real.log (perronZ γ (L - 1) v /
          geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                    (perronZ γ L (v + 2 * 3 ^ (L - 1)))) ≤
      (1 / (3 * harnackMin γ L)) * ∑ j ∈ Finset.range 3,
        perronZ γ L (v + j * 3 ^ (L - 1)) * Real.log (fiberRatio γ L (v + j * 3 ^ (L - 1))) := by
    intro v hv
    have hzv := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hv
    have hvlt := (mem_U3_iff_b30.1 hv).1
    have hz0 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 0 hL hv (by omega))
    have hz1 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 1 hL hv (by omega))
    have hz2 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 2 hL hv (by omega))
    rw [log_am_div_gm_eq_avg_neg_log_b30 hz0 hz1 hz2 hzv]
    set t0 := fiberRatio γ L (v + 0 * 3 ^ (L - 1))
    set t1 := fiberRatio γ L (v + 1 * 3 ^ (L - 1))
    set t2 := fiberRatio γ L (v + 2 * 3 ^ (L - 1))
    have ht_eq : ∀ j : ℕ, fiberRatio γ L (v + j * 3 ^ (L - 1)) =
        perronZ γ L (v + j * 3 ^ (L - 1)) / perronZ γ (L - 1) v := by
      intro j; unfold fiberRatio
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    have ht0_eq : t0 = perronZ γ L (v + 0 * 3 ^ (L - 1)) / perronZ γ (L - 1) v := ht_eq 0
    have ht1_eq : t1 = perronZ γ L (v + 1 * 3 ^ (L - 1)) / perronZ γ (L - 1) v := ht_eq 1
    have ht2_eq : t2 = perronZ γ L (v + 2 * 3 ^ (L - 1)) / perronZ γ (L - 1) v := ht_eq 2
    have hsum_t : t0 + t1 + t2 = 3 := by
      have hc := perronZ_coarseProj_b30 hL γ hv
      unfold coarseProj at hc
      rw [Nat.mod_eq_of_lt hvlt, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hc
      rw [ht0_eq, ht1_eq, ht2_eq]
      field_simp [ne_of_gt hzv]; linarith
    have hs0 := rev_kl_le_fwd_kl_scalar_b30 hu_h.1 hu_h.2.1
      (hmin_spec _ (mem_U3_fiber_lift_b30 0 hL hv (by omega)))
    have hs1 := rev_kl_le_fwd_kl_scalar_b30 hu_h.1 hu_h.2.1
      (hmin_spec _ (mem_U3_fiber_lift_b30 1 hL hv (by omega)))
    have hs2 := rev_kl_le_fwd_kl_scalar_b30 hu_h.1 hu_h.2.1
      (hmin_spec _ (mem_U3_fiber_lift_b30 2 hL hv (by omega)))
    have hsum_ineq : -Real.log t0 + -Real.log t1 + -Real.log t2 ≤
        (1 / harnackMin γ L) * (t0 * Real.log t0 + t1 * Real.log t1 + t2 * Real.log t2) := by
      have hadd : (-Real.log t0 + t0 - 1) + (-Real.log t1 + t1 - 1) + (-Real.log t2 + t2 - 1) ≤
          (1 / harnackMin γ L) * ((t0 * Real.log t0 - t0 + 1) + (t1 * Real.log t1 - t1 + 1) +
            (t2 * Real.log t2 - t2 + 1)) := by linarith
      have hl : (-Real.log t0 + t0 - 1) + (-Real.log t1 + t1 - 1) + (-Real.log t2 + t2 - 1) =
          -Real.log t0 + -Real.log t1 + -Real.log t2 := by linarith
      have hr : (t0 * Real.log t0 - t0 + 1) + (t1 * Real.log t1 - t1 + 1) +
          (t2 * Real.log t2 - t2 + 1) =
          t0 * Real.log t0 + t1 * Real.log t1 + t2 * Real.log t2 := by linarith
      rw [hl, hr] at hadd; exact hadd
    have hmul := mul_le_mul_of_nonneg_left hsum_ineq (by positivity : 0 ≤ perronZ γ (L - 1) v * (1 / 3 : ℝ))
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hz_t : ∀ j : ℕ, perronZ γ L (v + j * 3 ^ (L - 1)) =
        perronZ γ (L - 1) v * fiberRatio γ L (v + j * 3 ^ (L - 1)) := by
      intro j; rw [ht_eq j]; field_simp [ne_of_gt hzv]
    rw [← ht0_eq, ← ht1_eq, ← ht2_eq]
    have hrhs_eq : (1 / (3 * harnackMin γ L)) *
        (perronZ γ L (v + 0 * 3 ^ (L - 1)) * Real.log t0 +
         perronZ γ L (v + 1 * 3 ^ (L - 1)) * Real.log t1 +
         perronZ γ L (v + 2 * 3 ^ (L - 1)) * Real.log t2) =
        perronZ γ (L - 1) v * (1 / 3 : ℝ) *
        ((1 / harnackMin γ L) * (t0 * Real.log t0 + t1 * Real.log t1 + t2 * Real.log t2)) := by
      rw [hz_t 0, hz_t 1, hz_t 2]
      dsimp only [t0, t1, t2]; ring
    linarith
  have hsum := Finset.sum_le_sum hfib
  rw [← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((U3 (L - 1)).card : ℝ))
  have hrew : (1 / ((U3 (L - 1)).card : ℝ)) *
      ((1 / (3 * harnackMin γ L)) * ∑ v ∈ U3 (L - 1), ∑ j ∈ Finset.range 3,
        perronZ γ L (v + j * 3 ^ (L - 1)) * Real.log (fiberRatio γ L (v + j * 3 ^ (L - 1)))) =
      (1 / harnackMin γ L) *
        ((1 / (3 * ((U3 (L - 1)).card : ℝ))) * ∑ v ∈ U3 (L - 1), ∑ j ∈ Finset.range 3,
          perronZ γ L (v + j * 3 ^ (L - 1)) * Real.log (fiberRatio γ L (v + j * 3 ^ (L - 1)))) := by ring
  linarith

private lemma telescoping_fwdKL_sum_b30 {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) (γ : ℝ) :
    ∑ L ∈ Finset.Icc M N, fwdKL γ L = shannonH γ N - shannonH γ (M - 1) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hMk : M ≤ k
    · have hIcc : Finset.Icc M (k + 1) = insert (k + 1) (Finset.Icc M k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        ih hMk, fwdKL_eq_sub_shannonH_b30 (by omega) γ, show k + 1 - 1 = k by omega]
      ring
    · have hMeq : M = k + 1 := by omega
      subst hMeq
      rw [Finset.Icc_self, Finset.sum_singleton, fwdKL_eq_sub_shannonH_b30 hM γ]

private lemma master_sum_Icc_b30 {M N : ℕ} (hM : 2 ≤ M) (hMN : M ≤ N) (γ : ℝ) :
    ∑ L ∈ Finset.Icc M N, (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) ≤
      ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * shannonH γ N := by
  have hmin2_pos := (harnack_pos_and_unit_b30 (by omega : 2 ≤ 2) γ).1
  have hpref_nn : 0 ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [h3_pos_b30 γ])
  have hterm : ∀ L ∈ Finset.Icc M N,
      ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * fwdKL γ L := by
    intro L hL
    have hL2 : 2 ≤ L := le_trans hM (Finset.mem_Icc.1 hL).1
    have h1 := piZ_defect_le_revKL_b30 hL2 γ
    have h2 := revKL_le_inv_harnack_fwdKL_b30 hL2 γ
    have hmin_ge := (harnack_ge_level2_b30 hL2 γ).1
    have hinv_le : 1 / harnackMin γ L ≤ 1 / harnackMin γ 2 :=
      one_div_le_one_div_of_le hmin2_pos hmin_ge
    have h3' := mul_le_mul_of_nonneg_right hinv_le (fwdKL_nonneg_b30 hL2 γ)
    have h4 := mul_le_mul_of_nonneg_left (le_trans h2 h3') hpref_nn
    have hrew : ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * (1 / harnackMin γ 2 * fwdKL γ L) =
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * fwdKL γ L := by ring
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, telescoping_fwdKL_sum_b30 hM hMN γ] at hsum
  have hHM_nn := shannonH_nonneg_b30 (by omega : 1 ≤ M - 1) γ
  have hfac_nn : 0 ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (by linarith [h3_pos_b30 γ]) (le_of_lt hmin2_pos))
  nlinarith

private lemma log_le_linear_b30 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x := by
  linarith [Real.log_le_sub_one_of_pos hx]

private lemma h3_gt_one_of_lt_one_b30 {γ : ℝ} (hγ1 : γ < 1) : 1 < h3 γ := by
  have h1 : (1 : ℝ) + (1 - γ) * Real.log 2 ≤ Real.exp ((1 - γ) * Real.log 2) := by
    linarith [Real.add_one_le_exp ((1 - γ) * Real.log 2)]
  have h2 : (1 : ℝ) + (-(1 - γ) * Real.log (3 / 2)) ≤ Real.exp (-(1 - γ) * Real.log (3 / 2)) := by
    linarith [Real.add_one_le_exp (-(1 - γ) * Real.log (3 / 2))]
  have he1 : (2 : ℝ) ^ (-γ) = (1 / 2 : ℝ) * Real.exp ((1 - γ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * (-γ) = -Real.log 2 + (1 - γ) * Real.log 2 := by ring
    rw [this, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num)]; ring
  have he2 : ((3 : ℝ) / 2) ^ γ / 3 = (1 / 2 : ℝ) * Real.exp (-(1 - γ) * Real.log (3 / 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have : Real.log (3 / 2) * γ = Real.log (3 / 2) + (-(1 - γ) * Real.log (3 / 2)) := by ring
    rw [this, Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hlog_pos : 0 < Real.log 2 - Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  have hgap : 0 < (1 - γ) * (Real.log 2 - Real.log (3 / 2)) := mul_pos (by linarith) hlog_pos
  unfold h3 hGen; norm_num
  rw [he1, he2]
  linarith

/-- **Theorem 2 (`[LT3B]` + `[LU3A]` — Exact `z_L`-Cancelled `χ²` Domination, Telescoping
Harnack-Shannon Master Sum, & End-to-End Zero-Table Conditional Knockout Bridge)**:
1. **Exact `z_L`-Cancelled `χ²` Domination (`∀ L ≥ 2, ∀ γ : ℝ`)**:
   `⟨π_z, d_B^{(L)}⟩ ≤ ((3/2)^γ / (3 h_3(γ))) · revKL γ L ≤ ((3/2)^γ / (3 h_3(γ))) · E_{U_3(L)}[(Δ_L z)^2 / z_L]`.
2. **Exact Reverse-vs-Forward KL Comparison & Telescoping (`∀ L ≥ 2, ∀ γ : ℝ`)**:
   `0 ≤ fwdKL γ L`, `fwdKL γ L = shannonH γ L - shannonH γ (L - 1)`,
   `revKL γ L ≤ (1 / harnackMin γ L) · fwdKL γ L ≤ (1 / harnackMin γ 2) · fwdKL γ L`.
3. **Exact Telescoping Harnack-Shannon Master Sum (`∀ N ≥ 2, ∀ γ : ℝ`)**:
   `0 ≤ shannonH γ N ≤ log(l2SqU3 N (perronZ γ N))` and
   `∑_{L=2}^N ⟨π_z, d_B^{(L)}⟩ ≤ ((3/2)^γ / (3 h_3(γ) harnackMin γ 2)) · shannonH γ N ≤ ... · log ‖z_N‖_2^2`.
4. **Quantitative Window Pigeonhole (`∀ 2 ≤ M ≤ N, ∀ γ : ℝ`)**:
   `∃ L ∈ [M, N], ⟨π_z^{(L)}, d_B^{(L)}⟩ ≤ ((3/2)^γ / (3 h_3(γ) harnackMin γ 2)) · shannonH γ N / (N - M + 1)`.
5. **End-to-End Zero-Table Conditional Analytic Knockout via Stage 618 (`∀ γ < 1`)**:
   - Poly-`L^2` (Tao Prop 1.17: `l2SqU3 N (perronZ γ N) ≤ C · N^α`) implies sublinear entropy `shannonH γ N = o(N)`.
   - ANY sublinear entropy `shannonH γ N = o(N)` + Lemma (B) (`⟨π_B, d_B⟩ ≤ C_B · ⟨π_z, d_B⟩`)
     unconditionally forces exponential `kappaQ k q p → +∞` for ALL `q > 1` with ZERO finite tables! -/
theorem exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge :
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L →
      ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * revKL γ L ∧
      revKL γ L ≤ (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, (shellZ γ L u) ^ 2 / perronZ γ L u) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L →
      0 ≤ fwdKL γ L ∧
      fwdKL γ L = shannonH γ L - shannonH γ (L - 1) ∧
      revKL γ L ≤ (1 / harnackMin γ L) * fwdKL γ L ∧
      revKL γ L ≤ (1 / harnackMin γ 2) * fwdKL γ L) ∧
    (∀ (N : ℕ) (γ : ℝ), 2 ≤ N →
      0 ≤ shannonH γ N ∧
      shannonH γ N ≤ Real.log (l2SqU3 N (perronZ γ N)) ∧
      ∑ L ∈ Finset.Icc 2 N, (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) ≤
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * shannonH γ N ∧
      ∑ L ∈ Finset.Icc 2 N, (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) ≤
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * Real.log (l2SqU3 N (perronZ γ N))) ∧
    (∀ (M N : ℕ) (γ : ℝ), 2 ≤ M → M ≤ N →
      ∃ L ∈ Finset.Icc M N,
        ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤
          ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * shannonH γ N / ((N - M + 1 : ℕ) : ℝ)) ∧
    (∀ (γ : ℝ),
      ((∃ C : ℝ, 0 < C ∧ ∃ α : ℝ, 0 ≤ α ∧ ∀ N : ℕ, 2 ≤ N → l2SqU3 N (perronZ γ N) ≤ C * (N : ℝ) ^ α) →
        ∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → shannonH γ N ≤ δ * (N : ℝ)) ∧
      (γ < 1 →
        (∀ δ : ℝ, 0 < δ → ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → shannonH γ N ≤ δ * (N : ℝ)) →
        (∃ CB : ℝ, 0 ≤ CB ∧ ∀ L : ℕ, 2 ≤ L →
          ∃ dbar : ℝ, ∃ φ : ℕ → ℝ,
            (∀ u ∈ U3 L, φ u - pbKernelOp L γ (perronZ γ L) φ u ≤
              dbar - pbDefect L γ (perronZ γ L) u) ∧
            dbar ≤ CB * ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) →
        ∃ L : ℕ, 2 ≤ L ∧ ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) := by
  have hpig : ∀ (M N : ℕ) (γ : ℝ), 2 ≤ M → M ≤ N →
      ∃ L ∈ Finset.Icc M N,
        ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤
          ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * shannonH γ N / ((N - M + 1 : ℕ) : ℝ) := by
    intro M N γ hM hMN
    have hne : (Finset.Icc M N).Nonempty := ⟨M, Finset.mem_Icc.2 ⟨le_rfl, hMN⟩⟩
    obtain ⟨L0, hL0, hmin⟩ := Finset.exists_min_image (Finset.Icc M N)
      (fun L => ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) hne
    refine ⟨L0, hL0, ?_⟩
    have hcard : (Finset.Icc M N).card = N - M + 1 := by simp [Nat.card_Icc]; omega
    have hcard_pos : (0 : ℝ) < ((N - M + 1 : ℕ) : ℝ) := by positivity
    have hsum_ge : ((N - M + 1 : ℕ) : ℝ) * (∑ u ∈ U3 L0, piZ γ L0 u * pbDefect L0 γ (perronZ γ L0) u) ≤
        ∑ L ∈ Finset.Icc M N, (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) := by
      have h1 : ∑ _L ∈ Finset.Icc M N, (∑ u ∈ U3 L0, piZ γ L0 u * pbDefect L0 γ (perronZ γ L0) u) ≤
          ∑ L ∈ Finset.Icc M N, (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) :=
        Finset.sum_le_sum fun L hL => hmin L hL
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
      exact h1
    rw [le_div_iff₀ hcard_pos]
    have hms := master_sum_Icc_b30 hM hMN γ
    linarith
  refine ⟨fun L γ hL => ⟨piZ_defect_le_revKL_b30 hL γ, revKL_le_chi2_b30 hL γ⟩, ?_, ?_, hpig, ?_⟩
  · intro L γ hL
    have hmin2_pos := (harnack_pos_and_unit_b30 (by omega : 2 ≤ 2) γ).1
    have hrev := revKL_le_inv_harnack_fwdKL_b30 hL γ
    have hinv_le : 1 / harnackMin γ L ≤ 1 / harnackMin γ 2 :=
      one_div_le_one_div_of_le hmin2_pos (harnack_ge_level2_b30 hL γ).1
    exact ⟨fwdKL_nonneg_b30 hL γ, fwdKL_eq_sub_shannonH_b30 hL γ, hrev,
      le_trans hrev (mul_le_mul_of_nonneg_right hinv_le (fwdKL_nonneg_b30 hL γ))⟩
  · intro N γ hN
    have hms := master_sum_Icc_b30 (by omega : 2 ≤ 2) hN γ
    have hH_le := shannonH_le_log_l2Sq_b30 (by omega : 1 ≤ N) γ
    have hmin2_pos := (harnack_pos_and_unit_b30 (by omega : 2 ≤ 2) γ).1
    have hfac_nn : 0 ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) :=
      div_nonneg (Real.rpow_nonneg (by norm_num) _) (mul_nonneg (by linarith [h3_pos_b30 γ]) (le_of_lt hmin2_pos))
    exact ⟨shannonH_nonneg_b30 (by omega : 1 ≤ N) γ, hH_le, hms,
      le_trans hms (mul_le_mul_of_nonneg_left hH_le hfac_nn)⟩
  · intro γ
    refine ⟨?_, ?_⟩
    · rintro ⟨C, hC, α, hα, hpoly⟩ δ hδ
      -- For N ≥ 2: shannonH γ N ≤ log(C * N^α) = log C + α * log N.
      -- Using log N = 2 * log(√N) ≤ 2 * √N, choose N0 large enough!
      have hα1 : 0 < α + 1 := by linarith
      obtain ⟨K1, hK1⟩ := exists_nat_gt ((max (Real.log C) 0) / (δ / 2))
      obtain ⟨K2, hK2⟩ := exists_nat_gt ((4 * α / δ) ^ 2)
      refine ⟨max (max 2 K1) (K2 + 1), le_trans (le_max_left 2 K1) (le_max_left _ _), fun N hN => ?_⟩
      have hN2 : 2 ≤ N := le_trans (le_trans (le_max_left 2 K1) (le_max_left _ _)) hN
      have hNK1 : K1 ≤ N := le_trans (le_trans (le_max_right 2 K1) (le_max_left _ _)) hN
      have hNK2 : K2 + 1 ≤ N := le_trans (le_max_right _ _) hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hL2_pos : 0 < l2SqU3 N (perronZ γ N) := by
        unfold l2SqU3
        obtain ⟨u0, hu0⟩ := U3_nonempty_b30 (by omega : 1 ≤ N)
        have h1 : 0 < (perronZ γ N u0) ^ 2 := sq_pos_of_pos (perronZ_pos_b30 (by omega) γ hu0)
        have h2 : (perronZ γ N u0) ^ 2 ≤ ∑ u ∈ U3 N, (perronZ γ N u) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) hu0
        exact mul_pos (div_pos one_pos (card_U3_pos_b30 (by omega))) (lt_of_lt_of_le h1 h2)
      have hH_le : shannonH γ N ≤ Real.log C + α * Real.log (N : ℝ) := by
        calc shannonH γ N ≤ Real.log (l2SqU3 N (perronZ γ N)) := shannonH_le_log_l2Sq_b30 (by omega) γ
          _ ≤ Real.log (C * (N : ℝ) ^ α) := Real.log_le_log hL2_pos (hpoly N hN2)
          _ = Real.log C + Real.log ((N : ℝ) ^ α) := Real.log_mul (ne_of_gt hC) (ne_of_gt (Real.rpow_pos_of_pos hN_pos _))
          _ = Real.log C + α * Real.log (N : ℝ) := by rw [Real.log_rpow hN_pos]
      have hlogC_le : Real.log C ≤ (δ / 2) * (N : ℝ) := by
        have hK1_le : (max (Real.log C) 0) / (δ / 2) < (N : ℝ) :=
          lt_of_lt_of_le hK1 (Nat.cast_le.2 hNK1)
        have := (div_lt_iff₀ (by linarith : 0 < δ / 2)).1 hK1_le
        linarith [le_max_left (Real.log C) 0]
      have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
        have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_pos
        have hsq : Real.log (N : ℝ) = 2 * Real.log (Real.sqrt (N : ℝ)) := by
          conv_lhs => rw [← Real.sq_sqrt (le_of_lt hN_pos), Real.log_pow]
          norm_num
        rw [hsq]; linarith [log_le_linear_b30 hs_pos]
      have hsqrt_le : 2 * α * Real.sqrt (N : ℝ) ≤ (δ / 2) * (N : ℝ) := by
        have hs_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hN_pos
        have hlt : (4 * α / δ) ^ 2 < (N : ℝ) := by
          have : (K2 : ℝ) < (N : ℝ) := Nat.cast_lt.2 (by omega)
          linarith
        have h4a_nn : 0 ≤ 4 * α / δ := div_nonneg (by linarith) (le_of_lt hδ)
        have hle_s : 4 * α / δ ≤ Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_sq h4a_nn]
          exact Real.sqrt_le_sqrt (le_of_lt hlt)
        have hmul := mul_le_mul_of_nonneg_right hle_s (le_of_lt hs_pos)
        rw [Real.mul_self_sqrt (le_of_lt hN_pos)] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ δ / 2)
        have hl : (δ / 2) * (4 * α / δ * Real.sqrt (N : ℝ)) = 2 * α * Real.sqrt (N : ℝ) := by
          field_simp [ne_of_gt hδ]; ring
        linarith
      nlinarith
    · intro hγ1 hsub ⟨CB, hCB_nn, hLemB⟩
      have hh3_gt1 : 1 < h3 γ := h3_gt_one_of_lt_one_b30 hγ1
      have hlog_pos : 0 < Real.log (h3 γ) := Real.log_pos hh3_gt1
      set K := ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2)
      have hmin2_pos := (harnack_pos_and_unit_b30 (by omega : 2 ≤ 2) γ).1
      have hK_pos : 0 < K :=
        div_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos (by linarith [h3_pos_b30 γ]) hmin2_pos)
      -- Choose δ > 0 so that 2 * (CB + 1) * K * δ < log(h3 γ)
      set δ := Real.log (h3 γ) / (4 * (CB + 1) * K)
      have hδ_pos : 0 < δ := div_pos hlog_pos (by positivity)
      obtain ⟨N0, hN0_ge2, hN0⟩ := hsub δ hδ_pos
      set N := max N0 4
      have hN_ge4 : 4 ≤ N := le_max_right N0 4
      have hN_geN0 : N0 ≤ N := le_max_left N0 4
      obtain ⟨L, hL_mem, hL_le⟩ := hpig 2 N γ (by omega) (by omega)
      have hL2 : 2 ≤ L := (Finset.mem_Icc.1 hL_mem).1
      have hH_le : shannonH γ N ≤ δ * (N : ℝ) := hN0 N hN_geN0
      have hN_div : (N : ℝ) / ((N - 2 + 1 : ℕ) : ℝ) ≤ 2 := by
        have hden : (0 : ℝ) < ((N - 2 + 1 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hden]
        have hnat : N ≤ 2 * (N - 2 + 1) := by omega
        exact_mod_cast hnat
      have havg_lt : CB * (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) < Real.log (h3 γ) := by
        have h1 : ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u ≤ 2 * K * δ := by
          have hden : (0 : ℝ) < ((N - 2 + 1 : ℕ) : ℝ) := by positivity
          calc ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u
              ≤ K * shannonH γ N / ((N - 2 + 1 : ℕ) : ℝ) := hL_le
            _ ≤ K * (δ * (N : ℝ)) / ((N - 2 + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_le (le_of_lt hK_pos)) (le_of_lt hden)
            _ = K * δ * ((N : ℝ) / ((N - 2 + 1 : ℕ) : ℝ)) := by ring
            _ ≤ K * δ * 2 := mul_le_mul_of_nonneg_left hN_div (by positivity)
            _ = 2 * K * δ := by ring
        have h2 : CB * (2 * K * δ) < Real.log (h3 γ) := by
          have hcancel : (CB + 1) * (2 * K * δ) = Real.log (h3 γ) / 2 := by
            dsimp only [δ]; field_simp [ne_of_gt (show 0 < CB + 1 by linarith), ne_of_gt hK_pos]; ring
          have hpos2 : 0 < 2 * K * δ := by positivity
          nlinarith
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hCB_nn) h2
      obtain ⟨dbar, φ, hpois, hdbar_le⟩ := hLemB L hL2
      have hdbar_lt : dbar < Real.log (h3 γ) := lt_of_le_of_lt hdbar_le havg_lt
      have hlam_gt1 : 1 < h3 γ * Real.exp (-dbar) := by
        have hexp : Real.exp (-Real.log (h3 γ)) < Real.exp (-dbar) :=
          Real.exp_lt_exp.2 (by linarith)
        rw [Real.exp_neg, Real.exp_log (h3_pos_b30 γ)] at hexp
        have hmul := mul_lt_mul_of_pos_left hexp (h3_pos_b30 γ)
        rwa [mul_inv_cancel₀ (ne_of_gt (h3_pos_b30 γ))] at hmul
      have hz_pos : ∀ u ∈ U3 L, 0 < perronZ γ L u := fun _ hu => perronZ_pos_b30 (by omega) γ hu
      obtain ⟨s, hs, C, hC, r, hr, _, hkap⟩ :=
        exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2 hL2 γ dbar hz_pos hpois hlam_gt1
      exact ⟨L, hL2, s, hs, C, hC, r, hr, hkap⟩

/-! ============================================================================================
    §3. `[LU3B]` Formal Barrier `#44` (Exact `P_z` Ruelle Tilt Excess) & `2`-Line Pinsker
        `1`-Step Residual Bound
    ============================================================================================ -/

private lemma pDblT_pActT_spec_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < pDblT γ L u ∧
    0 ≤ pActT γ L u ∧
    pDblT γ L u + pActT γ L u = 1 ∧
    ((u % 9 = 2 ∨ u % 9 = 8) → 0 < pActT γ L u) := by
  have hh := h3_pos_b30 γ
  have hzu := perronZ_pos_b30 (by omega : 1 ≤ L) γ hu
  have hzdbl := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_dbl3_b30 (by omega) hu)
  have hden := mul_pos hh hzu
  have hpD_pos : 0 < pDblT γ L u :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hzdbl) hden
  have heig := perronZ_bellmanArith_b30 hL γ hu
  unfold bellmanOp at heig
  refine ⟨hpD_pos, ?_, ?_, ?_⟩
  · unfold pActT
    split_ifs with hact
    · have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
      rw [perronZ_arithMean_eq_pred_b30 hL γ huA]
      exact le_of_lt (div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (perronZ_pos_b30 (by omega) γ (oddBase3_mem_U3_b30 hL huA))) hden)
    · exact le_rfl
  · unfold pDblT pActT
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · simp only [hact, ↓reduceIte] at heig ⊢
      rw [← add_div, heig, div_self (ne_of_gt hden)]
    · simp only [hact, ↓reduceIte, add_zero] at heig ⊢
      rw [heig, div_self (ne_of_gt hden)]
  · intro hact
    unfold pActT; simp only [hact, ↓reduceIte]
    have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
    rw [perronZ_arithMean_eq_pred_b30 hL γ huA]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (perronZ_pos_b30 (by omega) γ (oddBase3_mem_U3_b30 hL huA))) hden

private lemma pDblB_pActB_spec_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    0 < bellmanOp L γ geomMean3 (perronZ γ L) u ∧
    0 < pDblB γ L u ∧
    0 ≤ pActB γ L u ∧
    pDblB γ L u + pActB γ L u = 1 ∧
    pActB γ L u ≤ pActT γ L u := by
  have ha_pos : 0 < pbDoubleWeight L γ (perronZ γ L) u :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_dbl3_b30 (by omega) hu))
  have hsum_eq : pbDoubleWeight L γ (perronZ γ L) u + pbActWeight L γ (perronZ γ L) u =
      bellmanOp L γ geomMean3 (perronZ γ L) u := rfl
  have hb_nn : 0 ≤ pbActWeight L γ (perronZ γ L) u := by
    unfold pbActWeight
    split_ifs with hact
    · have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
      refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
      unfold geomMean3
      exact Real.rpow_nonneg (mul_nonneg (mul_nonneg
        (le_of_lt (perronZ_pos_b30 (by omega) γ (mem_U3_oddLift3_b30 0 hL huA (by omega))))
        (le_of_lt (perronZ_pos_b30 (by omega) γ (mem_U3_oddLift3_b30 1 hL huA (by omega)))))
        (le_of_lt (perronZ_pos_b30 (by omega) γ (mem_U3_oddLift3_b30 2 hL huA (by omega))))) _
    · exact le_rfl
  have htot_pos : 0 < bellmanOp L γ geomMean3 (perronZ γ L) u := by linarith
  refine ⟨htot_pos, div_pos ha_pos htot_pos, div_nonneg hb_nn (le_of_lt htot_pos), ?_, ?_⟩
  · unfold pDblB pActB; rw [← add_div, hsum_eq, div_self (ne_of_gt htot_pos)]
  · unfold pActB pActT pbActWeight
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · simp only [hact, ↓reduceIte]
      have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
      have h0 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 0 hL huA (by omega))
      have h1 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 1 hL huA (by omega))
      have h2 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 2 hL huA (by omega))
      have hgm_le : geomMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
          (perronZ γ L (oddLift3 L u 2)) ≤
          arithMean3 (perronZ γ L (oddLift3 L u 0)) (perronZ γ L (oddLift3 L u 1))
          (perronZ γ L (oddLift3 L u 2)) := geomMean3_le_arithMean3_b30 h0 h1 h2
      have hden2 : 0 < h3 γ * perronZ γ L u := mul_pos (h3_pos_b30 γ) (perronZ_pos_b30 (by omega) γ hu)
      rw [div_le_div_iff₀ htot_pos hden2]
      have heig := perronZ_bellmanArith_b30 hL γ hu
      unfold bellmanOp at heig
      simp only [hact, ↓reduceIte] at heig
      rw [← heig, ← hsum_eq]
      unfold pbDoubleWeight pbActWeight
      simp only [hact, ↓reduceIte]
      have hw32 : 0 ≤ ((3 : ℝ) / 2) ^ γ := Real.rpow_nonneg (by norm_num) _
      have hmul_gm := mul_le_mul_of_nonneg_left hgm_le hw32
      have ha_nn : 0 ≤ (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u) := le_of_lt ha_pos
      nlinarith
    · simp only [hact, ↓reduceIte, zero_div, le_rfl]

/-- **Formal Barrier `#44` Exact Identity**:
`∑_{u ∈ U_3(L)} π_z(u) G_z(u) = log(h_3(γ)) + ((3/2)^γ / (3 h_3(γ))) · fwdKL γ L`! -/
private lemma barrier44_exact_identity_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    ∑ u ∈ U3 L, piZ γ L u * ruelleDualGz γ L u =
      Real.log (h3 γ) + ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * fwdKL γ L := by
  have hh := h3_pos_b30 γ
  have hcard_pos := card_U3_pos_b30 (by omega : 1 ≤ L)
  have hpoint : ∀ u ∈ U3 L,
      ruelleDualGz γ L u =
        Real.log (h3 γ) + Real.log (perronZ γ L u) -
          pDblT γ L u * Real.log (perronZ γ L (dbl3 L u)) -
          if u % 9 = 2 ∨ u % 9 = 8 then
            pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u))
          else 0 := by
    intro u hu
    have hzu := perronZ_pos_b30 (by omega : 1 ≤ L) γ hu
    have hzdbl := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_dbl3_b30 (by omega) hu)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    have hspec := pDblT_pActT_spec_b30 hL γ hu
    have hlogD : Real.log ((2 : ℝ) ^ (-γ) / pDblT γ L u) =
        Real.log (h3 γ) + Real.log (perronZ γ L u) - Real.log (perronZ γ L (dbl3 L u)) := by
      have harg : (2 : ℝ) ^ (-γ) / pDblT γ L u = (h3 γ * perronZ γ L u) / perronZ γ L (dbl3 L u) := by
        unfold pDblT; field_simp [ne_of_gt h2pos, ne_of_gt hzdbl, ne_of_gt hh, ne_of_gt hzu]
      rw [harg, Real.log_div (ne_of_gt (mul_pos hh hzu)) (ne_of_gt hzdbl),
        Real.log_mul (ne_of_gt hh) (ne_of_gt hzu)]
    unfold ruelleDualGz
    rw [hlogD]
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · simp only [hact, ↓reduceIte]
      have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
      have hzam := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ (oddBase3_mem_U3_b30 hL huA)
      have h32pos : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
      have hlogA : Real.log (((3 : ℝ) / 2) ^ γ / pActT γ L u) =
          Real.log (h3 γ) + Real.log (perronZ γ L u) - Real.log (perronZ γ (L - 1) (oddBase3 L u)) := by
        have harg : ((3 : ℝ) / 2) ^ γ / pActT γ L u =
            (h3 γ * perronZ γ L u) / perronZ γ (L - 1) (oddBase3 L u) := by
          unfold pActT; simp only [hact, ↓reduceIte]
          rw [perronZ_arithMean_eq_pred_b30 hL γ huA]
          field_simp [ne_of_gt h32pos, ne_of_gt hzam, ne_of_gt hh, ne_of_gt hzu]
        rw [harg, Real.log_div (ne_of_gt (mul_pos hh hzu)) (ne_of_gt hzam),
          Real.log_mul (ne_of_gt hh) (ne_of_gt hzu)]
      rw [hlogA]
      have hsum1 := hspec.2.2.1
      calc pDblT γ L u * (Real.log (h3 γ) + Real.log (perronZ γ L u) - Real.log (perronZ γ L (dbl3 L u))) +
            pActT γ L u * (Real.log (h3 γ) + Real.log (perronZ γ L u) - Real.log (perronZ γ (L - 1) (oddBase3 L u)))
          = (pDblT γ L u + pActT γ L u) * (Real.log (h3 γ) + Real.log (perronZ γ L u)) -
            pDblT γ L u * Real.log (perronZ γ L (dbl3 L u)) -
            pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u)) := by ring
        _ = Real.log (h3 γ) + Real.log (perronZ γ L u) -
            pDblT γ L u * Real.log (perronZ γ L (dbl3 L u)) -
            pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u)) := by rw [hsum1, one_mul]
    · simp only [hact, ↓reduceIte, add_zero, sub_zero]
      have hp0 : pActT γ L u = 0 := by unfold pActT; simp only [hact, ↓reduceIte]
      have hpD1 : pDblT γ L u = 1 := by linarith [hspec.2.2.1]
      rw [hpD1]; ring
  rw [Finset.sum_congr rfl fun u hu => by rw [hpoint u hu]]
  have hsplit :
      ∑ u ∈ U3 L, piZ γ L u *
        (Real.log (h3 γ) + Real.log (perronZ γ L u) -
          pDblT γ L u * Real.log (perronZ γ L (dbl3 L u)) -
          if u % 9 = 2 ∨ u % 9 = 8 then
            pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u))
          else 0) =
      (∑ u ∈ U3 L, piZ γ L u) * Real.log (h3 γ) +
      (∑ u ∈ U3 L, piZ γ L u * Real.log (perronZ γ L u)) -
      (∑ u ∈ U3 L, piZ γ L u * pDblT γ L u * Real.log (perronZ γ L (dbl3 L u))) -
      (∑ u ∈ U3 L, if u % 9 = 2 ∨ u % 9 = 8 then
        piZ γ L u * pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u)) else 0) := by
    have hrew : ∀ u ∈ U3 L,
        piZ γ L u *
          (Real.log (h3 γ) + Real.log (perronZ γ L u) -
            pDblT γ L u * Real.log (perronZ γ L (dbl3 L u)) -
            if u % 9 = 2 ∨ u % 9 = 8 then
              pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u))
            else 0) =
        piZ γ L u * Real.log (h3 γ) +
        piZ γ L u * Real.log (perronZ γ L u) -
        piZ γ L u * pDblT γ L u * Real.log (perronZ γ L (dbl3 L u)) -
        (if u % 9 = 2 ∨ u % 9 = 8 then
          piZ γ L u * pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u)) else 0) := by
      intro u _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsplit]
  have hpi_sum : ∑ u ∈ U3 L, piZ γ L u = 1 := by
    unfold piZ; rw [← Finset.sum_div]
    have hmean := perronZ_mean_one_b30 (by omega : 1 ≤ L) γ
    field_simp [ne_of_gt hcard_pos] at hmean ⊢; linarith
  have hH_L : ∑ u ∈ U3 L, piZ γ L u * Real.log (perronZ γ L u) = shannonH γ L := by
    unfold piZ shannonH
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  have hDbl_sum : ∑ u ∈ U3 L, piZ γ L u * pDblT γ L u * Real.log (perronZ γ L (dbl3 L u)) =
      ((2 : ℝ) ^ (-γ) / h3 γ) * shannonH γ L := by
    have ht : ∀ u ∈ U3 L,
        piZ γ L u * pDblT γ L u * Real.log (perronZ γ L (dbl3 L u)) =
        (((2 : ℝ) ^ (-γ) / h3 γ) * (1 / ((U3 L).card : ℝ))) *
          (perronZ γ L (dbl3 L u) * Real.log (perronZ γ L (dbl3 L u))) := by
      intro u hu
      have hzu := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hu)
      unfold piZ pDblT
      field_simp [hzu, ne_of_gt hh, ne_of_gt hcard_pos]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
      sum_U3_dbl3_b30 (by omega : 1 ≤ L) (fun w => perronZ γ L w * Real.log (perronZ γ L w))]
    unfold shannonH; ring
  have hAct_sum : (∑ u ∈ U3 L, if u % 9 = 2 ∨ u % 9 = 8 then
        piZ γ L u * pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u)) else 0) =
      (((3 : ℝ) / 2) ^ γ / (3 * h3 γ)) * shannonH γ (L - 1) := by
    rw [← Finset.sum_filter]
    have hfilt : (U3 L).filter (fun u => u % 9 = 2 ∨ u % 9 = 8) = Act3 L := rfl
    rw [hfilt]
    have ht : ∀ u ∈ Act3 L,
        piZ γ L u * pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u)) =
        (((3 : ℝ) / 2) ^ γ / (h3 γ * ((U3 L).card : ℝ))) *
          (perronZ γ (L - 1) (oddBase3 L u) * Real.log (perronZ γ (L - 1) (oddBase3 L u))) := by
      intro u hu
      have hu' := Finset.mem_filter.1 hu
      have hzu := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hu'.1)
      unfold piZ pActT
      simp only [hu'.2, ↓reduceIte]
      rw [perronZ_arithMean_eq_pred_b30 hL γ hu]
      field_simp [hzu, ne_of_gt hh, ne_of_gt hcard_pos]
    rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
      sum_Act3_oddBase3_b30 hL (fun w => perronZ γ (L - 1) w * Real.log (perronZ γ (L - 1) w)),
      card_U3_succ_b30 hL]
    unfold shannonH; ring
  rw [hpi_sum, one_mul, hH_L, hDbl_sum, hAct_sum, fwdKL_eq_sub_shannonH_b30 hL γ]
  have h1p := one_sub_p0_b30 γ
  have hrew : Real.log (h3 γ) + shannonH γ L - (2 : ℝ) ^ (-γ) / h3 γ * shannonH γ L -
      ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * shannonH γ (L - 1) =
      Real.log (h3 γ) + (1 - (2 : ℝ) ^ (-γ) / h3 γ) * shannonH γ L -
      ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * shannonH γ (L - 1) := by ring
  rw [hrew, h1p]; ring

/-- Elementary Binary Pinsker inequality: for `p, r ∈ (0, 1)`,
`2 * (p - r)^2 ≤ p * log(p / r) + (1 - p) * log((1 - p) / (1 - r))`. -/
private lemma binary_pinsker_b30 {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    2 * (p - r) ^ 2 ≤ p * Real.log (p / r) + (1 - p) * Real.log ((1 - p) / (1 - r)) := by
  let f : ℝ → ℝ := fun x =>
    x * Real.log (x / r) + (1 - x) * Real.log ((1 - x) / (1 - r)) - 2 * (x - r) ^ 2
  let fp : ℝ → ℝ := fun x =>
    Real.log (x / r) - Real.log ((1 - x) / (1 - r)) - 4 * (x - r)
  have hf_deriv : ∀ x : ℝ, 0 < x → x < 1 → HasDerivAt f (fp x) x := by
    intro x hx0 hx1
    have hx1' : 0 < 1 - x := by linarith
    have hr1' : 0 < 1 - r := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => y * Real.log (y / r))
        (1 * Real.log (x / r) + x * ((1 / r) / (x / r))) x := by
      have hdiv : HasDerivAt (fun y : ℝ => y / r) (1 / r) x := (hasDerivAt_id x).div_const r
      exact (hasDerivAt_id x).mul (hdiv.log (ne_of_gt (div_pos hx0 hr0)))
    have hd2 : HasDerivAt (fun y : ℝ => (1 - y) * Real.log ((1 - y) / (1 - r)))
        ((-1) * Real.log ((1 - x) / (1 - r)) + (1 - x) * ((-1 / (1 - r)) / ((1 - x) / (1 - r)))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have hfun : (fun y : ℝ => 1 - y) = (fun _ : ℝ => (1 : ℝ)) - id := rfl
        rw [hfun]; convert h using 1; ring
      have hdiv : HasDerivAt (fun y : ℝ => (1 - y) / (1 - r)) (-1 / (1 - r)) x := hsub.div_const (1 - r)
      exact hsub.mul (hdiv.log (ne_of_gt (div_pos hx1' hr1')))
    have hd3 : HasDerivAt (fun y : ℝ => 2 * (y - r) ^ 2) (2 * (2 * (x - r) ^ 1 * 1)) x :=
      (((hasDerivAt_id x).sub_const r).pow 2).const_mul 2
    have hcomb := (hd1.add hd2).sub hd3
    have heq : 1 * Real.log (x / r) + x * ((1 / r) / (x / r)) +
        ((-1) * Real.log ((1 - x) / (1 - r)) + (1 - x) * ((-1 / (1 - r)) / ((1 - x) / (1 - r)))) -
        2 * (2 * (x - r) ^ 1 * 1) = fp x := by
      dsimp only [fp]; field_simp [ne_of_gt hx0, ne_of_gt hx1', ne_of_gt hr0, ne_of_gt hr1']; ring
    rwa [heq] at hcomb
  have hfp_deriv : ∀ x : ℝ, 0 < x → x < 1 → HasDerivAt fp (1 / x + 1 / (1 - x) - 4) x := by
    intro x hx0 hx1
    have hx1' : 0 < 1 - x := by linarith
    have hr1' : 0 < 1 - r := by linarith
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (y / r)) ((1 / r) / (x / r)) x := by
      have hdiv : HasDerivAt (fun y : ℝ => y / r) (1 / r) x := (hasDerivAt_id x).div_const r
      exact hdiv.log (ne_of_gt (div_pos hx0 hr0))
    have hd2 : HasDerivAt (fun y : ℝ => Real.log ((1 - y) / (1 - r)))
        ((-1 / (1 - r)) / ((1 - x) / (1 - r))) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have hfun : (fun y : ℝ => 1 - y) = (fun _ : ℝ => (1 : ℝ)) - id := rfl
        rw [hfun]; convert h using 1; ring
      exact (hsub.div_const (1 - r)).log (ne_of_gt (div_pos hx1' hr1'))
    have hd3 : HasDerivAt (fun y : ℝ => 4 * (y - r)) (4 * 1) x :=
      ((hasDerivAt_id x).sub_const r).const_mul 4
    have hcomb := (hd1.sub hd2).sub hd3
    have heq : (1 / r) / (x / r) - (-1 / (1 - r)) / ((1 - x) / (1 - r)) - 4 * 1 =
        1 / x + 1 / (1 - x) - 4 := by
      field_simp [ne_of_gt hx0, ne_of_gt hx1', ne_of_gt hr0, ne_of_gt hr1']; ring
    rwa [heq] at hcomb
  have hfp_mono : MonotoneOn fp (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · intro x hx; exact (hfp_deriv x hx.1 hx.2).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hfp_deriv x hx.1 hx.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hfp_deriv x hx.1 hx.2).deriv]
      have hx1' : 0 < 1 - x := by linarith [hx.2]
      have h1 : 1 / x + 1 / (1 - x) - 4 = (1 - 2 * x) ^ 2 / (x * (1 - x)) := by
        field_simp [ne_of_gt hx.1, ne_of_gt hx1']; ring
      rw [h1]; exact div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt hx.1) (le_of_lt hx1'))
  have hfr : f r = 0 := by
    dsimp only [f]
    rw [div_self (ne_of_gt hr0), div_self (ne_of_gt (show 0 < 1 - r by linarith))]
    simp
  have hfpr : fp r = 0 := by
    dsimp only [fp]
    rw [div_self (ne_of_gt hr0), div_self (ne_of_gt (show 0 < 1 - r by linarith))]
    simp
  have hf_nn : 0 ≤ f p := by
    by_cases hpr : p ≤ r
    · have hanti : AntitoneOn f (Set.Icc p r) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc p r) ?_ ?_ ?_
        · intro x hx
          exact (hf_deriv x (lt_of_lt_of_le hp0 hx.1) (lt_of_le_of_lt hx.2 hr1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hf_deriv x (lt_trans hp0 hx.1) (lt_trans hx.2 hr1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hf_deriv x (lt_trans hp0 hx.1) (lt_trans hx.2 hr1)).deriv]
          have := hfp_mono ⟨lt_trans hp0 hx.1, lt_trans hx.2 hr1⟩ ⟨hr0, hr1⟩ (le_of_lt hx.2)
          linarith
      linarith [hanti ⟨le_rfl, hpr⟩ ⟨hpr, le_rfl⟩ hpr]
    · have hrp : r ≤ p := le_of_not_ge hpr
      have hmono : MonotoneOn f (Set.Icc r p) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc r p) ?_ ?_ ?_
        · intro x hx
          exact (hf_deriv x (lt_of_lt_of_le hr0 hx.1) (lt_of_le_of_lt hx.2 hp1)).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          exact (hf_deriv x (lt_trans hr0 hx.1) (lt_trans hx.2 hp1)).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hf_deriv x (lt_trans hr0 hx.1) (lt_trans hx.2 hp1)).deriv]
          have := hfp_mono ⟨hr0, hr1⟩ ⟨lt_trans hr0 hx.1, lt_trans hx.2 hp1⟩ (le_of_lt hx.1)
          linarith
      linarith [hmono ⟨le_rfl, hrp⟩ ⟨hrp, le_rfl⟩ hrp]
  dsimp only [f] at hf_nn; linarith

/-- Elementary `3`-point Pinsker inequality: for `q0, q1, q2 > 0` with `q0 + q1 + q2 = 1`,
`(1/2) * (|q0 - 1/3| + |q1 - 1/3| + |q2 - 1/3|) ≤ √((q0 log(3 q0) + q1 log(3 q1) + q2 log(3 q2)) / 2)`! -/
private lemma three_point_pinsker_b30 {q0 q1 q2 : ℝ}
    (h0 : 0 < q0) (h1 : 0 < q1) (h2 : 0 < q2) (hsum : q0 + q1 + q2 = 1) :
    (1 / 2 : ℝ) * (|q0 - 1 / 3| + |q1 - 1 / 3| + |q2 - 1 / 3|) ≤
      Real.sqrt ((q0 * Real.log (3 * q0) + q1 * Real.log (3 * q1) + q2 * Real.log (3 * q2)) / 2) := by
  have hsingle : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c = 1 →
      2 * (a - 1 / 3) ^ 2 ≤ a * Real.log (3 * a) + b * Real.log (3 * b) + c * Real.log (3 * c) := by
    intro a b c ha hb hc habc
    have ha1 : a < 1 := by linarith
    have hs : 0 < b + c := by linarith
    -- 2-point log-sum inequality (0 calculus!): b log(3b) + c log(3c) ≥ (b+c) log((3/2)(b+c))
    have hlogsum : (b + c) * Real.log ((b + c) / (2 / 3 : ℝ)) ≤ b * Real.log (3 * b) + c * Real.log (3 * c) := by
      have hx1 : 0 < 2 * b / (b + c) := div_pos (by linarith) hs
      have hx2 : 0 < 2 * c / (b + c) := div_pos (by linarith) hs
      have hlb : ∀ x : ℝ, 0 < x → x - 1 ≤ x * Real.log x := by
        intro x hx
        have := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
        rw [Real.log_inv] at this
        have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hx)
        rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hx), mul_one] at hmul; linarith
      have hl1 := hlb _ hx1
      have hl2 := hlb _ hx2
      have hadd : 0 ≤ (2 * b / (b + c)) * Real.log (2 * b / (b + c)) +
          (2 * c / (b + c)) * Real.log (2 * c / (b + c)) := by
        have hsum2 : 2 * b / (b + c) + 2 * c / (b + c) = 2 := by
          field_simp [ne_of_gt hs]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hadd (by linarith : 0 ≤ (b + c) / 2)
      have hrew : (b + c) / 2 * ((2 * b / (b + c)) * Real.log (2 * b / (b + c)) +
          (2 * c / (b + c)) * Real.log (2 * c / (b + c))) =
          b * Real.log (3 * b) + c * Real.log (3 * c) - (b + c) * Real.log ((b + c) / (2 / 3 : ℝ)) := by
        have h3b : 2 * b / (b + c) = (3 * b) / ((b + c) / (2 / 3 : ℝ)) := by
          field_simp [ne_of_gt hs]
        have h3c : 2 * c / (b + c) = (3 * c) / ((b + c) / (2 / 3 : ℝ)) := by
          field_simp [ne_of_gt hs]
        have hlog1 : Real.log (2 * b / (b + c)) = Real.log (3 * b) - Real.log ((b + c) / (2 / 3 : ℝ)) := by
          rw [h3b, Real.log_div (by positivity) (by positivity)]
        have hlog2 : Real.log (2 * c / (b + c)) = Real.log (3 * c) - Real.log ((b + c) / (2 / 3 : ℝ)) := by
          rw [h3c, Real.log_div (by positivity) (by positivity)]
        rw [hlog1, hlog2]; field_simp [ne_of_gt hs]; ring
      linarith
    have hbin := binary_pinsker_b30 ha ha1 (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    have h1a : 1 - a = b + c := by linarith
    have h1r : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have ha3 : a / (1 / 3 : ℝ) = 3 * a := by ring
    rw [h1a, h1r, ha3] at hbin
    linarith
  -- TV identity: for x + y + z = 0, (1/2)(|x| + |y| + |z|) = max(|x|, max(|y|, |z|))
  have htv_le : (1 / 2 : ℝ) * (|q0 - 1 / 3| + |q1 - 1 / 3| + |q2 - 1 / 3|) ≤
      max (|q0 - 1 / 3|) (max (|q1 - 1 / 3|) (|q2 - 1 / 3|)) := by
    set x := q0 - 1 / 3; set y := q1 - 1 / 3; set z := q2 - 1 / 3
    have hxyz : x + y + z = 0 := by dsimp only [x, y, z]; linarith
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz
    · have : x = 0 ∧ y = 0 ∧ z = 0 := ⟨by linarith, by linarith, by linarith⟩
      rw [this.1, this.2.1, this.2.2]; simp
    · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonpos hz]
      exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg hz]
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hz]
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg hz]
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hz]
      exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hz]
      exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    · have : x = 0 ∧ y = 0 ∧ z = 0 := ⟨by linarith, by linarith, by linarith⟩
      rw [this.1, this.2.1, this.2.2]; simp
  set KL := q0 * Real.log (3 * q0) + q1 * Real.log (3 * q1) + q2 * Real.log (3 * q2)
  have hsq0 : (q0 - 1 / 3) ^ 2 ≤ KL / 2 := by
    have := hsingle q0 q1 q2 h0 h1 h2 hsum; linarith
  have hsq1 : (q1 - 1 / 3) ^ 2 ≤ KL / 2 := by
    have := hsingle q1 q0 q2 h1 h0 h2 (by linarith); linarith
  have hsq2 : (q2 - 1 / 3) ^ 2 ≤ KL / 2 := by
    have := hsingle q2 q0 q1 h2 h0 h1 (by linarith); linarith
  have habs_le : ∀ x : ℝ, x ^ 2 ≤ KL / 2 → |x| ≤ Real.sqrt (KL / 2) := by
    intro x hx
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hx
  exact le_trans htv_le (max_le (habs_le _ hsq0) (max_le (habs_le _ hsq1) (habs_le _ hsq2)))

/-- Exact `P_z`-stationarity identity: `piZ` is invariant under `P_z^T` on `U_3(L)` (`∀ L ≥ 2, ∀ γ`). -/
private lemma piZ_stationary_Pz_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {v : ℕ} (hv : v ∈ U3 L) :
    piZ γ L (half3 L v) * pDblT γ L (half3 L v) +
      piZ γ L (parentAct3 L v) * pActT γ L (parentAct3 L v) *
        (perronZ γ L v / (3 * perronZ γ (L - 1) (v % 3 ^ (L - 1)))) =
      piZ γ L v := by
  have hhv := mem_U3_half3_b30 (by omega : 1 ≤ L) hv
  have hpv := parentAct3_mem_Act3_b30 hL hv
  have hpvU := (Finset.mem_filter.1 hpv).1
  have hpvA := (Finset.mem_filter.1 hpv).2
  have hh := ne_of_gt (h3_pos_b30 γ)
  have hcard := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ L))
  have hzh := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hhv)
  have hzp := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hpvU)
  have hzm := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ (mem_U3_mod_pred_b30 hL hv))
  have hdbl_h : dbl3 L (half3 L v) = v := dbl3_half3_b30 (mem_U3_iff_b30.1 hv).1
  have hob_p : oddBase3 L (parentAct3 L v) = v % 3 ^ (L - 1) := oddBase3_parentAct3_b30 hL hv
  have ham_p : arithMean3 (perronZ γ L (oddLift3 L (parentAct3 L v) 0))
      (perronZ γ L (oddLift3 L (parentAct3 L v) 1))
      (perronZ γ L (oddLift3 L (parentAct3 L v) 2)) = perronZ γ (L - 1) (v % 3 ^ (L - 1)) := by
    rw [perronZ_arithMean_eq_pred_b30 hL γ hpv, hob_p]
  unfold piZ pDblT pActT
  simp only [hpvA, ↓reduceIte]
  rw [hdbl_h, ham_p]
  have hh3_id : (2 : ℝ) ^ (-γ) * 3 + ((3 : ℝ) / 2) ^ γ = h3 γ * 3 := by
    have := h3_sub_two_neg_b30 γ; linarith
  field_simp [hh, hcard, hzh, hzp, hzm]
  calc perronZ γ L v * ((2 : ℝ) ^ (-γ) * 3 + ((3 : ℝ) / 2) ^ γ)
      = perronZ γ L v * (h3 γ * 3) := by rw [hh3_id]
    _ = perronZ γ L v * h3 γ * 3 := by ring

private lemma pActT_sub_pActB_le_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ Act3 L) :
    pActT γ L u - pActB γ L u ≤
      pActT γ L u * Real.log (perronZ γ (L - 1) (oddBase3 L u) /
        geomMean3 (perronZ γ L (oddLift3 L u 0))
                  (perronZ γ L (oddLift3 L u 1))
                  (perronZ γ L (oddLift3 L u 2))) := by
  have huU := (Finset.mem_filter.1 hu).1
  have huA := (Finset.mem_filter.1 hu).2
  have ha_pos : 0 < pbDoubleWeight L γ (perronZ γ L) u :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_dbl3_b30 (by omega) huU))
  set AM := perronZ γ (L - 1) (oddBase3 L u)
  set GM := geomMean3 (perronZ γ L (oddLift3 L u 0))
                      (perronZ γ L (oddLift3 L u 1))
                      (perronZ γ L (oddLift3 L u 2))
  have hAM_pos : 0 < AM := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ (oddBase3_mem_U3_b30 hL hu)
  have hGM_pos : 0 < GM := by
    dsimp only [GM]; unfold geomMean3
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos
      (perronZ_pos_b30 (by omega) γ (mem_U3_oddLift3_b30 0 hL hu (by omega)))
      (perronZ_pos_b30 (by omega) γ (mem_U3_oddLift3_b30 1 hL hu (by omega))))
      (perronZ_pos_b30 (by omega) γ (mem_U3_oddLift3_b30 2 hL hu (by omega)))) _
  have hGM_le_AM : GM ≤ AM := by
    have h0 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 0 hL hu (by omega))
    have h1 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 1 hL hu (by omega))
    have h2 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 2 hL hu (by omega))
    have hle := geomMean3_le_arithMean3_b30 h0 h1 h2
    rwa [perronZ_arithMean_eq_pred_b30 hL γ hu] at hle
  set a := pbDoubleWeight L γ (perronZ γ L) u
  set bA := ((3 : ℝ) / 2) ^ γ * AM
  set bG := ((3 : ℝ) / 2) ^ γ * GM
  have hbA_pos : 0 < bA := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hAM_pos
  have hbG_pos : 0 < bG := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hGM_pos
  have heig : a + bA = h3 γ * perronZ γ L u := by
    have h := perronZ_bellmanArith_b30 hL γ huU
    unfold bellmanOp at h; simp only [huA, ↓reduceIte] at h
    rw [perronZ_arithMean_eq_pred_b30 hL γ hu] at h; exact h
  have htotB : a + bG = bellmanOp L γ geomMean3 (perronZ γ L) u := by
    unfold bellmanOp; simp only [huA, ↓reduceIte]; rfl
  have hpT_eq : pActT γ L u = bA / (a + bA) := by
    unfold pActT; simp only [huA, ↓reduceIte]
    rw [perronZ_arithMean_eq_pred_b30 hL γ hu, heig]
  have hpB_eq : pActB γ L u = bG / (a + bG) := by
    unfold pActB pbActWeight; simp only [huA, ↓reduceIte]; rw [htotB]
  have hdiff_le : pActT γ L u - pActB γ L u ≤ pActT γ L u * (1 - GM / AM) := by
    rw [hpT_eq, hpB_eq]
    have h1 : bA / (a + bA) - bG / (a + bG) = a * (bA - bG) / ((a + bA) * (a + bG)) := by
      field_simp [ne_of_gt (add_pos ha_pos hbA_pos), ne_of_gt (add_pos ha_pos hbG_pos)]; ring
    have h2 : bA / (a + bA) * (1 - GM / AM) = (bA - bG) / (a + bA) := by
      dsimp only [bA, bG]; field_simp [ne_of_gt hAM_pos, ne_of_gt (add_pos ha_pos hbA_pos)]
    rw [h1, h2]
    have hsub_nn : 0 ≤ bA - bG := by
      dsimp only [bA, bG]
      exact sub_nonneg.2 (mul_le_mul_of_nonneg_left hGM_le_AM (Real.rpow_nonneg (by norm_num) _))
    rw [div_le_div_iff₀ (mul_pos (add_pos ha_pos hbA_pos) (add_pos ha_pos hbG_pos)) (add_pos ha_pos hbA_pos)]
    have hgap_eq : (bA - bG) * ((a + bA) * (a + bG)) - a * (bA - bG) * (a + bA) =
        (bA - bG) * (a + bA) * bG := by ring
    have hgap_nn : 0 ≤ (bA - bG) * (a + bA) * bG :=
      mul_nonneg (mul_nonneg hsub_nn (le_of_lt (add_pos ha_pos hbA_pos))) (le_of_lt hbG_pos)
    linarith
  have h1m_le : 1 - GM / AM ≤ Real.log (AM / GM) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hGM_pos hAM_pos)
    have hlog_eq : Real.log (GM / AM) = -Real.log (AM / GM) := by rw [← Real.log_inv, inv_div]
    linarith
  have hpT_nn := (pDblT_pActT_spec_b30 hL γ huU).2.1
  exact le_trans hdiff_le (mul_le_mul_of_nonneg_left h1m_le hpT_nn)

private lemma sum_Act3_piZ_pActT_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    ∑ u ∈ Act3 L, piZ γ L u * pActT γ L u = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
  have hh := ne_of_gt (h3_pos_b30 γ)
  have hcard := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ L))
  have ht : ∀ u ∈ Act3 L,
      piZ γ L u * pActT γ L u =
        (((3 : ℝ) / 2) ^ γ / (h3 γ * ((U3 L).card : ℝ))) * perronZ γ (L - 1) (oddBase3 L u) := by
    intro u hu
    have hu' := Finset.mem_filter.1 hu
    have hzu := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hu'.1)
    unfold piZ pActT; simp only [hu'.2, ↓reduceIte]
    rw [perronZ_arithMean_eq_pred_b30 hL γ hu]
    field_simp [hzu, hh, hcard]
  rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, sum_Act3_oddBase3_b30 hL, card_U3_succ_b30 hL]
  have hmean := perronZ_mean_one_b30 (by omega : 1 ≤ L - 1) γ
  have hrew : ((3 : ℝ) / 2) ^ γ / (h3 γ * (3 * ((U3 (L - 1)).card : ℝ))) *
      ∑ w ∈ U3 (L - 1), perronZ γ (L - 1) w =
      ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * ((1 / ((U3 (L - 1)).card : ℝ)) *
      ∑ w ∈ U3 (L - 1), perronZ γ (L - 1) w) := by ring
  rw [hrew, hmean, mul_one]

private lemma sum_Act3_piZ_pActT_klFib_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    ∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
      ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
        fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) =
    ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * fwdKL γ L := by
  have hh := ne_of_gt (h3_pos_b30 γ)
  have hcard := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ L))
  have ht : ∀ u ∈ Act3 L,
      piZ γ L u * pActT γ L u *
        ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) =
      (((3 : ℝ) / 2) ^ γ / (3 * h3 γ * ((U3 L).card : ℝ))) *
        ∑ j ∈ Finset.range 3,
          perronZ γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)) := by
    intro u hu
    have hu' := Finset.mem_filter.1 hu
    have hzu := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hu'.1)
    have hob := oddBase3_mem_U3_b30 hL hu
    have hzm := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hob)
    have hob_lt := (mem_U3_iff_b30.1 hob).1
    have hmul_sum : perronZ γ (L - 1) (oddBase3 L u) *
        ∑ j ∈ Finset.range 3, fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)) =
        ∑ j ∈ Finset.range 3, perronZ γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hrat : fiberRatio γ L (oddLift3 L u j) =
          perronZ γ L (oddLift3 L u j) / perronZ γ (L - 1) (oddBase3 L u) := by
        unfold fiberRatio oddLift3
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hob_lt]
      have hmul_cancel : perronZ γ (L - 1) (oddBase3 L u) * fiberRatio γ L (oddLift3 L u j) =
          perronZ γ L (oddLift3 L u j) := by rw [hrat]; field_simp [hzm]
      rw [← mul_assoc, hmul_cancel]
    unfold piZ pActT; simp only [hu'.2, ↓reduceIte]
    rw [perronZ_arithMean_eq_pred_b30 hL γ hu]
    calc perronZ γ L u / ((U3 L).card : ℝ) *
          (((3 : ℝ) / 2) ^ γ * perronZ γ (L - 1) (oddBase3 L u) / (h3 γ * perronZ γ L u)) *
          ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
            fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)))
        = (((3 : ℝ) / 2) ^ γ / (3 * h3 γ * ((U3 L).card : ℝ))) *
          (perronZ γ (L - 1) (oddBase3 L u) * ∑ j ∈ Finset.range 3,
            fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) := by
          field_simp [hzu, hh, hcard]
      _ = _ := by rw [hmul_sum]
  rw [Finset.sum_congr rfl ht, ← Finset.mul_sum,
    ← sum_U3_by_parentAct3_b30 hL (fun w => perronZ γ L w * Real.log (fiberRatio γ L w))]
  unfold fwdKL; ring

private lemma cauchy_schwarz_weighted_sqrt_b30 {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hx : ∀ i ∈ s, 0 ≤ x i) :
    ∑ i ∈ s, w i * Real.sqrt (x i) ≤
      Real.sqrt (∑ i ∈ s, w i) * Real.sqrt (∑ i ∈ s, w i * x i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i * x i))
  have hlhs : ∑ i ∈ s, Real.sqrt (w i) * Real.sqrt (w i * x i) = ∑ i ∈ s, w i * Real.sqrt (x i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.sqrt_mul (hw i hi), ← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hrhs1 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
  have hrhs2 : ∑ i ∈ s, Real.sqrt (w i * x i) ^ 2 = ∑ i ∈ s, w i * x i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hx i hi))
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hnn : 0 ≤ ∑ i ∈ s, w i * Real.sqrt (x i) :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_mul (Finset.sum_nonneg hw), ← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt hcs

private lemma klFib_nonneg_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ Act3 L) :
    0 ≤ (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
      fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)) := by
  have hob := oddBase3_mem_U3_b30 hL hu
  have hob_lt := (mem_U3_iff_b30.1 hob).1
  have hzm := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hob
  have hsum_t : ∑ j ∈ Finset.range 3, fiberRatio γ L (oddLift3 L u j) = 3 := by
    have hterms : ∀ j ∈ Finset.range 3,
        fiberRatio γ L (oddLift3 L u j) = perronZ γ L (oddLift3 L u j) / perronZ γ (L - 1) (oddBase3 L u) := by
      intro j _; unfold fiberRatio oddLift3
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hob_lt]
    rw [Finset.sum_congr rfl hterms, ← Finset.sum_div]
    have hc := perronZ_coarseProj_b30 hL γ hob
    unfold coarseProj at hc; rw [Nat.mod_eq_of_lt hob_lt] at hc
    unfold oddLift3; field_simp [ne_of_gt hzm]; linarith
  have hle : ∑ j ∈ Finset.range 3, (fiberRatio γ L (oddLift3 L u j) - 1) ≤
      ∑ j ∈ Finset.range 3, fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hmem := mem_U3_oddLift3_b30 j hL hu (Finset.mem_range.1 hj)
    have ht_pos : 0 < fiberRatio γ L (oddLift3 L u j) := by
      unfold fiberRatio
      exact div_pos (perronZ_pos_b30 (by omega) γ hmem)
        (perronZ_pos_b30 (by omega) γ (mem_U3_mod_pred_b30 hL hmem))
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 ht_pos)
    rw [Real.log_inv] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt ht_pos)
    rw [mul_sub, mul_inv_cancel₀ (ne_of_gt ht_pos), mul_one] at hmul; linarith
  rw [Finset.sum_sub_distrib, hsum_t, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hle
  norm_num at hle; linarith

private lemma fiber_tv_pinsker_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ Act3 L) :
    (1 / 2 : ℝ) * ∑ j ∈ Finset.range 3, |fiberRatio γ L (oddLift3 L u j) / 3 - 1 / 3| ≤
      Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
        fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2) := by
  have hob := oddBase3_mem_U3_b30 hL hu
  have hob_lt := (mem_U3_iff_b30.1 hob).1
  have hzm := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hob
  set t0 := fiberRatio γ L (oddLift3 L u 0)
  set t1 := fiberRatio γ L (oddLift3 L u 1)
  set t2 := fiberRatio γ L (oddLift3 L u 2)
  have ht_pos : ∀ j < 3, 0 < fiberRatio γ L (oddLift3 L u j) := by
    intro j hj
    have hmem := mem_U3_oddLift3_b30 j hL hu hj
    unfold fiberRatio
    exact div_pos (perronZ_pos_b30 (by omega) γ hmem)
      (perronZ_pos_b30 (by omega) γ (mem_U3_mod_pred_b30 hL hmem))
  have hsum_t : t0 + t1 + t2 = 3 := by
    have hterms : ∀ j : ℕ, fiberRatio γ L (oddLift3 L u j) =
        perronZ γ L (oddLift3 L u j) / perronZ γ (L - 1) (oddBase3 L u) := by
      intro j; unfold fiberRatio oddLift3
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hob_lt]
    have hc := perronZ_coarseProj_b30 hL γ hob
    unfold coarseProj at hc
    rw [Nat.mod_eq_of_lt hob_lt, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at hc
    dsimp only [t0, t1, t2]
    rw [hterms 0, hterms 1, hterms 2]
    unfold oddLift3; field_simp [ne_of_gt hzm]; linarith
  have hpin := three_point_pinsker_b30 (q0 := t0 / 3) (q1 := t1 / 3) (q2 := t2 / 3)
    (by linarith [ht_pos 0 (by omega)]) (by linarith [ht_pos 1 (by omega)])
    (by linarith [ht_pos 2 (by omega)]) (by linarith)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hkl_eq : (t0 / 3 * Real.log (3 * (t0 / 3)) + t1 / 3 * Real.log (3 * (t1 / 3)) +
      t2 / 3 * Real.log (3 * (t2 / 3))) / 2 =
      ((1 / 3 : ℝ) * (t0 * Real.log t0 + t1 * Real.log t1 + t2 * Real.log t2)) / 2 := by
    have h0 : 3 * (t0 / 3) = t0 := by ring
    have h1 : 3 * (t1 / 3) = t1 := by ring
    have h2 : 3 * (t2 / 3) = t2 := by ring
    rw [h0, h1, h2]; ring
  rw [hkl_eq] at hpin
  exact hpin

/-- **Theorem 3 (`[LU3B]` — Formal Barrier `#44` & `2`-Line Pinsker `1`-Step Residual Bound)**:
1. **Formal Barrier `#44` (Exact `P_z` Ruelle Tilt Excess, `∀ L ≥ 2, ∀ γ : ℝ`)**:
   - `∑_{u ∈ U_3(L)} π_z(u) · ruelleDualGz γ L u = log(h_3(γ)) + ((3/2)^γ / (3 h_3(γ))) · fwdKL γ L`,
   - `log(h_3(γ)) ≤ ∑_{u ∈ U_3(L)} π_z(u) · ruelleDualGz γ L u` for ALL `L ≥ 2, γ : ℝ`,
   - STRICT separation at `L = 2, γ = 1`: `log(h_3(1)) < ∑_{u ∈ U_3(2)} π_z(u) · ruelleDualGz 1 2 u`!
2. **`2`-Line Pointwise & Closed-Form Global Pinsker `1`-Step Residual Bound (`∀ L ≥ 2, ∀ γ : ℝ`)**:
   - Pointwise Pinsker bound:
     `(1/2) ∑_{v ∈ U_3(L)} |pbKernelTrans γ L (piZ γ L) v - piZ γ L v| ≤ ∑_{u ∈ Act3 L} piZ γ L u · (|pActB γ L u - pActT γ L u| + pActT γ L u · √(klFib(u) / 2))`,
   - Closed-form global bound:
     `(1/2) ∑_{v ∈ U_3(L)} |pbKernelTrans γ L (piZ γ L) v - piZ γ L v| ≤ ((3/2)^γ / (3 h_3(γ))) · (fwdKL γ L / harnackMin γ 2 + √(fwdKL γ L / 2))`! -/
theorem formal_barrier_44_ruelle_tilt_excess_and_pinsker_one_step_residual_bound :
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L →
      ∑ u ∈ U3 L, piZ γ L u * ruelleDualGz γ L u =
        Real.log (h3 γ) + ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * fwdKL γ L ∧
      Real.log (h3 γ) ≤ ∑ u ∈ U3 L, piZ γ L u * ruelleDualGz γ L u) ∧
    (Real.log (h3 1) < ∑ u ∈ U3 2, piZ 1 2 u * ruelleDualGz 1 2 u) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L →
      let res1 := (1 / 2 : ℝ) * ∑ v ∈ U3 L, |pbKernelTrans γ L (piZ γ L) v - piZ γ L v|
      res1 ≤ ∑ u ∈ Act3 L, piZ γ L u *
        (|pActB γ L u - pActT γ L u| + pActT γ L u *
          Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
            fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)) ∧
      res1 ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) *
        (fwdKL γ L / harnackMin γ 2 + Real.sqrt (fwdKL γ L / 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L γ hL
    have hid := barrier44_exact_identity_b30 hL γ
    have hnn : 0 ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * fwdKL γ L :=
      mul_nonneg (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [h3_pos_b30 γ]))
        (fwdKL_nonneg_b30 hL γ)
    exact ⟨hid, by linarith⟩
  · -- Strict excess at L = 2, γ = 1: fwdKL 1 2 > 0 because z_2(5)/z_1(2) = 2/7 ≠ 1!
    rw [barrier44_exact_identity_b30 (by omega : 2 ≤ 2) 1]
    have hpref_pos : 0 < ((3 : ℝ) / 2) ^ (1 : ℝ) / (3 * h3 1) :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith [h3_pos_b30 1])
    have hD_pos : 0 < fwdKL 1 2 := by
      unfold fwdKL
      have hU2 : U3 2 = {1, 2, 4, 5, 7, 8} := by decide
      have hvals := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.2
      have h12 : ∀ u ∈ U3 2,
          perronZ 1 2 u - perronZ 1 1 (u % 3) ≤
            perronZ 1 2 u * Real.log (fiberRatio 1 2 u) := by
        intro u hu
        have hzu := perronZ_pos_b30 (by omega : 1 ≤ 2) 1 hu
        have hzv : 0 < perronZ 1 1 (u % 3) := by
          have := perronZ_pos_b30 (by omega : 1 ≤ 1) 1 (mem_U3_mod_pred_b30 (by omega) hu)
          simpa using this
        unfold fiberRatio
        rw [show 2 - 1 = 1 by omega, pow_one]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hzv hzu)
        have hlog_eq : Real.log (perronZ 1 1 (u % 3) / perronZ 1 2 u) =
            -Real.log (perronZ 1 2 u / perronZ 1 1 (u % 3)) := by
          rw [← Real.log_inv, inv_div]
        have hmul := mul_le_mul_of_nonneg_left (show -Real.log (perronZ 1 2 u / perronZ 1 1 (u % 3)) ≤
            perronZ 1 1 (u % 3) / perronZ 1 2 u - 1 by linarith) (le_of_lt hzu)
        have hr : perronZ 1 2 u * (perronZ 1 1 (u % 3) / perronZ 1 2 u - 1) =
            perronZ 1 1 (u % 3) - perronZ 1 2 u := by field_simp [ne_of_gt hzu]
        linarith
      -- Strictly greater at u = 5 since fiberRatio 1 2 5 = 2/7 < 1 ⇒ log(7/2) < 7/2 - 1!
      have h5_strict : perronZ 1 2 5 - perronZ 1 1 (5 % 3) <
          perronZ 1 2 5 * Real.log (fiberRatio 1 2 5) := by
        have hh3_1 : h3 1 = 1 := by unfold h3 hGen; norm_num
        have hz1_2 : perronZ 1 1 2 = 4 / 3 := by unfold perronZ; rw [hh3_1]; norm_num
        have hz5 : perronZ 1 2 5 = 8 / 21 := hvals.2.2.2.1
        have hrat5 : fiberRatio 1 2 5 = 2 / 7 := by
          unfold fiberRatio; rw [show 2 - 1 = 1 by omega, pow_one, show (5 : ℕ) % 3 = 2 from rfl, hz5, hz1_2]; norm_num
        rw [show (5 : ℕ) % 3 = 2 from rfl, hz5, hz1_2, hrat5]
        -- Need 8/21 - 4/3 < (8/21) * log(2/7) <=> -20/21 < (8/21) * log(2/7) <=> log(7/2) < 5/2
        -- Proof: exp(5/2) > 1 + 5/2 + (5/2)^2/2 = 1 + 2.5 + 3.125 = 6.625 > 7/2? Wait:
        -- Real.sum_le_exp_of_nonneg or simply (1 + 5/4)^2 = 81/16 > 7/2:
        have hexp1 : (9 / 4 : ℝ) ≤ Real.exp (5 / 4) := by linarith [Real.add_one_le_exp (5 / 4 : ℝ)]
        have hexp2 : (7 / 2 : ℝ) < Real.exp (5 / 2) := by
          calc (7 / 2 : ℝ) < (9 / 4 : ℝ) * (9 / 4 : ℝ) := by norm_num
            _ ≤ Real.exp (5 / 4) * Real.exp (5 / 4) := mul_le_mul hexp1 hexp1 (by norm_num) (le_of_lt (Real.exp_pos _))
            _ = Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
        have hlog72 : Real.log (7 / 2 : ℝ) < 5 / 2 := (Real.log_lt_iff_lt_exp (by norm_num)).2 hexp2
        have hlog27 : Real.log (2 / 7 : ℝ) = -Real.log (7 / 2 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        rw [hlog27]; linarith
      have hsum_strict : ∑ u ∈ U3 2, (perronZ 1 2 u - perronZ 1 1 (u % 3)) <
          ∑ u ∈ U3 2, perronZ 1 2 u * Real.log (fiberRatio 1 2 u) :=
        Finset.sum_lt_sum h12 ⟨5, by rw [mem_U3_iff_b30]; norm_num, h5_strict⟩
      have hsum0 : ∑ u ∈ U3 2, (perronZ 1 2 u - perronZ 1 1 (u % 3)) = 0 := by
        rw [Finset.sum_sub_distrib, sum_U3_fiber_b30 (by omega : 2 ≤ 2) (fun u => perronZ 1 1 (u % 3))]
        have hleft : ∑ u ∈ U3 2, perronZ 1 2 u = ((U3 2).card : ℝ) := by
          have := perronZ_mean_one_b30 (by omega : 1 ≤ 2) 1
          have hcp := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ 2))
          field_simp [hcp] at this; linarith
        have hright : ∑ v ∈ U3 1, ∑ j ∈ Finset.range 3, perronZ 1 1 ((v + j * 3 ^ 1) % 3) =
            3 * ∑ v ∈ U3 1, perronZ 1 1 v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvlt : v < 3 := by simpa using (mem_U3_iff_b30.1 hv).1
          have ht : ∀ j ∈ Finset.range 3, perronZ 1 1 ((v + j * 3 ^ 1) % 3) = perronZ 1 1 v := by
            intro j _; rw [pow_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
          rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        have hmean1 : ∑ v ∈ U3 1, perronZ 1 1 v = ((U3 1).card : ℝ) := by
          have := perronZ_mean_one_b30 (by omega : 1 ≤ 1) 1
          have hcp := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ 1))
          field_simp [hcp] at this; linarith
        rw [show 2 - 1 = 1 by omega, hleft, hright, hmean1, card_U3_succ_b30 (by omega : 2 ≤ 2)]
        rw [show 2 - 1 = 1 by omega]; ring
      exact mul_pos (by positivity) (by linarith)
    linarith [mul_pos hpref_pos hD_pos]
  · intro L γ hL
    dsimp only
    have hcard_pos := card_U3_pos_b30 (by omega : 1 ≤ L)
    -- Step 1: Rewrite pbKernelTrans (piZ) v - piZ v via P_z stationarity & apply triangle inequality
    have hpoint : ∀ v ∈ U3 L,
        |pbKernelTrans γ L (piZ γ L) v - piZ γ L v| ≤
          piZ γ L (half3 L v) * |pDblB γ L (half3 L v) - pDblT γ L (half3 L v)| +
          piZ γ L (parentAct3 L v) *
            (|pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)| / 3 +
             pActT γ L (parentAct3 L v) * |1 / 3 - fiberRatio γ L v / 3|) := by
      intro v hv
      have hstat := piZ_stationary_Pz_b30 hL γ hv
      have hpih_nn : 0 ≤ piZ γ L (half3 L v) :=
        div_nonneg (le_of_lt (perronZ_pos_b30 (by omega) γ (mem_U3_half3_b30 (by omega) hv))) (le_of_lt hcard_pos)
      have hpvU := (Finset.mem_filter.1 (parentAct3_mem_Act3_b30 hL hv)).1
      have hpip_nn : 0 ≤ piZ γ L (parentAct3 L v) :=
        div_nonneg (le_of_lt (perronZ_pos_b30 (by omega) γ hpvU)) (le_of_lt hcard_pos)
      have hpactT_nn := (pDblT_pActT_spec_b30 hL γ hpvU).2.1
      have hdiff : pbKernelTrans γ L (piZ γ L) v - piZ γ L v =
          piZ γ L (half3 L v) * (pDblB γ L (half3 L v) - pDblT γ L (half3 L v)) +
          piZ γ L (parentAct3 L v) *
            ((pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)) / 3 +
             pActT γ L (parentAct3 L v) * (1 / 3 - fiberRatio γ L v / 3)) := by
        unfold pbKernelTrans fiberRatio
        have hq : perronZ γ L v / (3 * perronZ γ (L - 1) (v % 3 ^ (L - 1))) =
            (perronZ γ L v / perronZ γ (L - 1) (v % 3 ^ (L - 1))) / 3 := by ring
        rw [← hstat, hq]; ring
      rw [hdiff]
      calc |piZ γ L (half3 L v) * (pDblB γ L (half3 L v) - pDblT γ L (half3 L v)) +
            piZ γ L (parentAct3 L v) *
              ((pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)) / 3 +
               pActT γ L (parentAct3 L v) * (1 / 3 - fiberRatio γ L v / 3))|
          ≤ |piZ γ L (half3 L v) * (pDblB γ L (half3 L v) - pDblT γ L (half3 L v))| +
            |piZ γ L (parentAct3 L v) *
              ((pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)) / 3 +
               pActT γ L (parentAct3 L v) * (1 / 3 - fiberRatio γ L v / 3))| := abs_add_le _ _
        _ = piZ γ L (half3 L v) * |pDblB γ L (half3 L v) - pDblT γ L (half3 L v)| +
            piZ γ L (parentAct3 L v) *
              |(pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)) / 3 +
               pActT γ L (parentAct3 L v) * (1 / 3 - fiberRatio γ L v / 3)| := by
            rw [abs_mul, abs_of_nonneg hpih_nn, abs_mul, abs_of_nonneg hpip_nn]
        _ ≤ _ := by
            gcongr
            calc |(pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)) / 3 +
                  pActT γ L (parentAct3 L v) * (1 / 3 - fiberRatio γ L v / 3)|
                ≤ |(pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)) / 3| +
                  |pActT γ L (parentAct3 L v) * (1 / 3 - fiberRatio γ L v / 3)| := abs_add_le _ _
              _ = |pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)| / 3 +
                  pActT γ L (parentAct3 L v) * |1 / 3 - fiberRatio γ L v / 3| := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_mul, abs_of_nonneg hpactT_nn]
    have hsum_res := Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib,
      sum_U3_half3_b30 (by omega : 1 ≤ L) (fun u => piZ γ L u * |pDblB γ L u - pDblT γ L u|)] at hsum_res
    -- First sum: |pDblB - pDblT| = |pActB - pActT| (0 off Act3 L)
    have hsum1 : ∑ u ∈ U3 L, piZ γ L u * |pDblB γ L u - pDblT γ L u| =
        ∑ u ∈ Act3 L, piZ γ L u * |pActB γ L u - pActT γ L u| := by
      have hsame : ∀ u ∈ U3 L, |pDblB γ L u - pDblT γ L u| = |pActB γ L u - pActT γ L u| := by
        intro u hu
        have h1 := (pDblT_pActT_spec_b30 hL γ hu).2.2.1
        have h2 := (pDblB_pActB_spec_b30 hL γ hu).2.2.2.1
        rw [show pDblB γ L u - pDblT γ L u = -(pActB γ L u - pActT γ L u) by linarith, abs_neg]
      rw [Finset.sum_congr rfl fun u hu => by rw [hsame u hu]]
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := U3 L)
        (p := fun u => u % 9 = 2 ∨ u % 9 = 8)
        (f := fun u => piZ γ L u * |pActB γ L u - pActT γ L u|)).symm
      rw [hsplit]
      have h0 : ∑ u ∈ (U3 L).filter (fun u => ¬ (u % 9 = 2 ∨ u % 9 = 8)),
          piZ γ L u * |pActB γ L u - pActT γ L u| = 0 :=
        Finset.sum_eq_zero fun u hu => by
          have hu' := Finset.mem_filter.1 hu
          have hB0 : pActB γ L u = 0 := by unfold pActB pbActWeight; simp only [hu'.2, ↓reduceIte, zero_div]
          have hT0 : pActT γ L u = 0 := by unfold pActT; simp only [hu'.2, ↓reduceIte]
          rw [hB0, hT0]; simp
      rw [h0, add_zero]; rfl
    -- Second sum grouped by u = parentAct3 L v ∈ Act3 L
    have hsum2 :
        ∑ v ∈ U3 L, piZ γ L (parentAct3 L v) *
          (|pActB γ L (parentAct3 L v) - pActT γ L (parentAct3 L v)| / 3 +
           pActT γ L (parentAct3 L v) * |1 / 3 - fiberRatio γ L v / 3|) =
        ∑ u ∈ Act3 L, piZ γ L u *
          (|pActB γ L u - pActT γ L u| +
           pActT γ L u * ∑ j ∈ Finset.range 3, |fiberRatio γ L (oddLift3 L u j) / 3 - 1 / 3|) := by
      rw [sum_U3_by_parentAct3_b30 hL]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hpa : ∀ j ∈ Finset.range 3, parentAct3 L (oddLift3 L u j) = u :=
        fun j _ => parentAct3_oddLift3_b30 hL hu
      have hrew : ∀ j ∈ Finset.range 3,
          piZ γ L (parentAct3 L (oddLift3 L u j)) *
            (|pActB γ L (parentAct3 L (oddLift3 L u j)) - pActT γ L (parentAct3 L (oddLift3 L u j))| / 3 +
             pActT γ L (parentAct3 L (oddLift3 L u j)) * |1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3|) =
          piZ γ L u * (|pActB γ L u - pActT γ L u| / 3) +
          (piZ γ L u * pActT γ L u) * |fiberRatio γ L (oddLift3 L u j) / 3 - 1 / 3| := by
        intro j hj
        rw [hpa j hj, abs_sub_comm (1 / 3 : ℝ)]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.mul_sum]; ring
    rw [hsum1, hsum2] at hsum_res
    -- Divide by 2 and apply 3-point Pinsker!
    have hpointwise :
        (1 / 2 : ℝ) * ∑ v ∈ U3 L, |pbKernelTrans γ L (piZ γ L) v - piZ γ L v| ≤
        ∑ u ∈ Act3 L, piZ γ L u *
          (|pActB γ L u - pActT γ L u| + pActT γ L u *
            Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)) := by
      have hcomb : (1 / 2 : ℝ) *
          ((∑ u ∈ Act3 L, piZ γ L u * |pActB γ L u - pActT γ L u|) +
           ∑ u ∈ Act3 L, piZ γ L u * (|pActB γ L u - pActT γ L u| +
             pActT γ L u * ∑ j ∈ Finset.range 3, |fiberRatio γ L (oddLift3 L u j) / 3 - 1 / 3|)) =
          ∑ u ∈ Act3 L, piZ γ L u * (|pActB γ L u - pActT γ L u| +
            pActT γ L u * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range 3, |fiberRatio γ L (oddLift3 L u j) / 3 - 1 / 3|)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      have hle1 : (1 / 2 : ℝ) * ∑ v ∈ U3 L, |pbKernelTrans γ L (piZ γ L) v - piZ γ L v| ≤
          ∑ u ∈ Act3 L, piZ γ L u * (|pActB γ L u - pActT γ L u| +
            pActT γ L u * ((1 / 2 : ℝ) * ∑ j ∈ Finset.range 3, |fiberRatio γ L (oddLift3 L u j) / 3 - 1 / 3|)) := by
        linarith
      refine le_trans hle1 (Finset.sum_le_sum fun u hu => ?_)
      have huU := (Finset.mem_filter.1 hu).1
      have hpi_nn : 0 ≤ piZ γ L u := div_nonneg (le_of_lt (perronZ_pos_b30 (by omega) γ huU)) (le_of_lt hcard_pos)
      have hpT_nn := (pDblT_pActT_spec_b30 hL γ huU).2.1
      have hpin := fiber_tv_pinsker_b30 hL γ hu
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpin hpT_nn)) hpi_nn
    refine ⟨hpointwise, ?_⟩
    -- Closed-form global bound via pActT - pActB ≤ pActT * log(AM/GM) + Cauchy–Schwarz!
    have hsplit_p :
        ∑ u ∈ Act3 L, piZ γ L u *
          (|pActB γ L u - pActT γ L u| + pActT γ L u *
            Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)) =
        (∑ u ∈ Act3 L, piZ γ L u * |pActB γ L u - pActT γ L u|) +
        (∑ u ∈ Act3 L, (piZ γ L u * pActT γ L u) *
          Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
            fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)) := by
      have hrew : ∀ u ∈ Act3 L,
          piZ γ L u *
            (|pActB γ L u - pActT γ L u| + pActT γ L u *
              Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
                fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)) =
          piZ γ L u * |pActB γ L u - pActT γ L u| +
          (piZ γ L u * pActT γ L u) *
            Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2) := by
        intro u _; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
    -- Bound part 1: ≤ ((3/2)^γ / (3 h3 γ)) * revKL ≤ ((3/2)^γ / (3 h3 γ)) * (fwdKL / harnackMin γ 2)
    have hpart1 : ∑ u ∈ Act3 L, piZ γ L u * |pActB γ L u - pActT γ L u| ≤
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * (fwdKL γ L / harnackMin γ 2) := by
      have hh := ne_of_gt (h3_pos_b30 γ)
      have hle_rev : ∑ u ∈ Act3 L, piZ γ L u * |pActB γ L u - pActT γ L u| ≤
          ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * revKL γ L := by
        have ht : ∀ u ∈ Act3 L,
            piZ γ L u * |pActB γ L u - pActT γ L u| ≤
            (((3 : ℝ) / 2) ^ γ / (h3 γ * ((U3 L).card : ℝ))) *
              (perronZ γ (L - 1) (oddBase3 L u) *
                Real.log (perronZ γ (L - 1) (oddBase3 L u) /
                  geomMean3 (perronZ γ L (oddLift3 L u 0))
                            (perronZ γ L (oddLift3 L u 1))
                            (perronZ γ L (oddLift3 L u 2)))) := by
          intro u hu
          have hu' := Finset.mem_filter.1 hu
          have hzu := perronZ_pos_b30 (by omega : 1 ≤ L) γ hu'.1
          have hpi_nn : 0 ≤ piZ γ L u := div_nonneg (le_of_lt hzu) (le_of_lt hcard_pos)
          have hleB := (pDblB_pActB_spec_b30 hL γ hu'.1).2.2.2.2
          rw [abs_of_nonpos (by linarith : pActB γ L u - pActT γ L u ≤ 0), neg_sub]
          have hstep := mul_le_mul_of_nonneg_left (pActT_sub_pActB_le_b30 hL γ hu) hpi_nn
          have hcancel : piZ γ L u * pActT γ L u =
              (((3 : ℝ) / 2) ^ γ / (h3 γ * ((U3 L).card : ℝ))) * perronZ γ (L - 1) (oddBase3 L u) := by
            unfold piZ pActT; simp only [hu'.2, ↓reduceIte]
            rw [perronZ_arithMean_eq_pred_b30 hL γ hu]
            field_simp [ne_of_gt hzu, hh, ne_of_gt hcard_pos]
          rw [← mul_assoc, hcancel, mul_assoc] at hstep; exact hstep
        have hsum := Finset.sum_le_sum ht
        rw [← Finset.mul_sum] at hsum
        have hbij :
            ∑ u ∈ Act3 L, perronZ γ (L - 1) (oddBase3 L u) *
              Real.log (perronZ γ (L - 1) (oddBase3 L u) /
                geomMean3 (perronZ γ L (oddLift3 L u 0))
                          (perronZ γ L (oddLift3 L u 1))
                          (perronZ γ L (oddLift3 L u 2))) =
            ∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
              Real.log (perronZ γ (L - 1) v /
                geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                          (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                          (perronZ γ L (v + 2 * 3 ^ (L - 1)))) :=
          sum_Act3_oddBase3_b30 hL (fun v =>
            perronZ γ (L - 1) v * Real.log (perronZ γ (L - 1) v /
              geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                        (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                        (perronZ γ L (v + 2 * 3 ^ (L - 1)))))
        rw [hbij, card_U3_succ_b30 hL] at hsum
        unfold revKL
        have hrew : ((3 : ℝ) / 2) ^ γ / (h3 γ * (3 * ((U3 (L - 1)).card : ℝ))) *
            (∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
              Real.log (perronZ γ (L - 1) v /
                geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                          (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                          (perronZ γ L (v + 2 * 3 ^ (L - 1))))) =
            ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) *
              ((1 / ((U3 (L - 1)).card : ℝ)) *
                ∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
                  Real.log (perronZ γ (L - 1) v /
                    geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                              (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                              (perronZ γ L (v + 2 * 3 ^ (L - 1))))) := by ring
        linarith
      have hmin2_pos := (harnack_pos_and_unit_b30 (by omega : 2 ≤ 2) γ).1
      have hrev_le : revKL γ L ≤ fwdKL γ L / harnackMin γ 2 := by
        have h1 := revKL_le_inv_harnack_fwdKL_b30 hL γ
        have h2 := one_div_le_one_div_of_le hmin2_pos (harnack_ge_level2_b30 hL γ).1
        have h3 := mul_le_mul_of_nonneg_right h2 (fwdKL_nonneg_b30 hL γ)
        have : 1 / harnackMin γ 2 * fwdKL γ L = fwdKL γ L / harnackMin γ 2 := by ring
        linarith
      exact le_trans hle_rev (mul_le_mul_of_nonneg_left hrev_le
        (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [h3_pos_b30 γ])))
    -- Bound part 2 via Cauchy–Schwarz!
    have hpart2 :
        ∑ u ∈ Act3 L, (piZ γ L u * pActT γ L u) *
          Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
            fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2) ≤
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * Real.sqrt (fwdKL γ L / 2) := by
      have hcs := cauchy_schwarz_weighted_sqrt_b30 (Act3 L)
        (fun u => piZ γ L u * pActT γ L u)
        (fun u => ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)
        (fun u hu => mul_nonneg
          (div_nonneg (le_of_lt (perronZ_pos_b30 (by omega) γ (Finset.mem_filter.1 hu).1)) (le_of_lt hcard_pos))
          (pDblT_pActT_spec_b30 hL γ (Finset.mem_filter.1 hu).1).2.1)
        (fun u hu => div_nonneg (klFib_nonneg_b30 hL γ hu) (by norm_num))
      have hsum_w := sum_Act3_piZ_pActT_b30 hL γ
      have hsum_wx :
          ∑ u ∈ Act3 L, (piZ γ L u * pActT γ L u) *
            (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2) =
          ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * (fwdKL γ L / 2) := by
        have hrew : ∀ u ∈ Act3 L,
            (piZ γ L u * pActT γ L u) *
              (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
                fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2) =
            (1 / 2 : ℝ) * (piZ γ L u * pActT γ L u *
              ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
                fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)))) := by
          intro u _; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_Act3_piZ_pActT_klFib_b30 hL γ]; ring
      rw [hsum_w, hsum_wx] at hcs
      have hpref_nn : 0 ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) :=
        div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [h3_pos_b30 γ])
      rw [Real.sqrt_mul hpref_nn, ← mul_assoc, Real.mul_self_sqrt hpref_nn] at hcs
      exact hcs
    calc (1 / 2 : ℝ) * ∑ v ∈ U3 L, |pbKernelTrans γ L (piZ γ L) v - piZ γ L v|
        ≤ _ := hpointwise
      _ = _ := hsplit_p
      _ ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * (fwdKL γ L / harnackMin γ 2) +
          ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * Real.sqrt (fwdKL γ L / 2) := add_le_add hpart1 hpart2
      _ = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * (fwdKL γ L / harnackMin γ 2 + Real.sqrt (fwdKL γ L / 2)) := by ring

/-! ============================================================================================
    §4. `[LV3]` Exact `2`-Term `W_{L-1}` Poisson Decomposition & Formal Barrier `#45`
    ============================================================================================ -/

private lemma pbKernel_adjoint_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (μ f : ℕ → ℝ) :
    ∑ u ∈ U3 L, μ u * pbKernelOp L γ (perronZ γ L) f u =
      ∑ v ∈ U3 L, pbKernelTrans γ L μ v * f v := by
  have hL_split :
      ∑ u ∈ U3 L, μ u * pbKernelOp L γ (perronZ γ L) f u =
      (∑ u ∈ U3 L, μ u * pDblB γ L u * f (dbl3 L u)) +
      (∑ u ∈ Act3 L, μ u * (pActB γ L u / 3) *
        (f (oddLift3 L u 0) + f (oddLift3 L u 1) + f (oddLift3 L u 2))) := by
    have hrew : ∀ u ∈ U3 L,
        μ u * pbKernelOp L γ (perronZ γ L) f u =
        μ u * pDblB γ L u * f (dbl3 L u) +
        if u % 9 = 2 ∨ u % 9 = 8 then
          μ u * (pActB γ L u / 3) *
            (f (oddLift3 L u 0) + f (oddLift3 L u 1) + f (oddLift3 L u 2))
        else 0 := by
      intro u _
      unfold pbKernelOp pDblB pActB
      have htot : pbDoubleWeight L γ (perronZ γ L) u + pbActWeight L γ (perronZ γ L) u =
          bellmanOp L γ geomMean3 (perronZ γ L) u := rfl
      dsimp only
      rw [htot]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.sum_filter]; rfl
  have hR_split :
      ∑ v ∈ U3 L, pbKernelTrans γ L μ v * f v =
      (∑ v ∈ U3 L, μ (half3 L v) * pDblB γ L (half3 L v) * f v) +
      (∑ v ∈ U3 L, μ (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3) * f v) := by
    have hrew : ∀ v ∈ U3 L,
        pbKernelTrans γ L μ v * f v =
        μ (half3 L v) * pDblB γ L (half3 L v) * f v +
        μ (parentAct3 L v) * (pActB γ L (parentAct3 L v) / 3) * f v := by
      intro v _; unfold pbKernelTrans; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib]
  rw [hL_split, hR_split]
  congr 1
  · have h := sum_U3_dbl3_b30 (by omega : 1 ≤ L)
      (fun v => μ (half3 L v) * pDblB γ L (half3 L v) * f v)
    rw [← h]
    exact Finset.sum_congr rfl fun u hu => by rw [half3_dbl3_b30 (mem_U3_iff_b30.1 hu).1]
  · rw [sum_U3_by_parentAct3_b30 hL]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      parentAct3_oddLift3_b30 hL hu, parentAct3_oddLift3_b30 hL hu, parentAct3_oddLift3_b30 hL hu]
    ring

private lemma two_term_wavelet_identity_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (φ : ℕ → ℝ) :
    -∑ v ∈ U3 L, (pbKernelTrans γ L (piZ γ L) v - piZ γ L v) * φ v =
      (-∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
        ∑ j ∈ Finset.range 3,
          (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
            (φ (oddLift3 L u j) - coarseProj L φ (oddLift3 L u j))) +
      (∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) *
        (coarseProj L φ (oddBase3 L u) - φ (dbl3 L u))) := by
  -- Step 1: Rewrite -(pbKernelTrans piZ v - piZ v) using piZ_stationary_Pz_b30
  have hrewrite :
      -∑ v ∈ U3 L, (pbKernelTrans γ L (piZ γ L) v - piZ γ L v) * φ v =
      (∑ v ∈ U3 L, piZ γ L (half3 L v) * (pDblT γ L (half3 L v) - pDblB γ L (half3 L v)) * φ v) +
      (∑ v ∈ U3 L, piZ γ L (parentAct3 L v) *
        (pActT γ L (parentAct3 L v) * (fiberRatio γ L v / 3) -
          pActB γ L (parentAct3 L v) / 3) * φ v) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hstat := piZ_stationary_Pz_b30 hL γ hv
    unfold pbKernelTrans fiberRatio
    have hq : perronZ γ L v / (3 * perronZ γ (L - 1) (v % 3 ^ (L - 1))) =
        (perronZ γ L v / perronZ γ (L - 1) (v % 3 ^ (L - 1))) / 3 := by ring
    rw [hq] at hstat
    rw [← hstat]; ring
  rw [hrewrite]
  -- Step 2: Reindex doubling sum via dbl3 L and restrict to Act3 L
  have hdbl_part :
      ∑ v ∈ U3 L, piZ γ L (half3 L v) * (pDblT γ L (half3 L v) - pDblB γ L (half3 L v)) * φ v =
      ∑ u ∈ Act3 L, piZ γ L u * (pActB γ L u - pActT γ L u) * φ (dbl3 L u) := by
    have h1 := (sum_U3_dbl3_b30 (by omega : 1 ≤ L)
      (fun v => piZ γ L (half3 L v) * (pDblT γ L (half3 L v) - pDblB γ L (half3 L v)) * φ v)).symm
    rw [h1]
    have h2 : ∀ u ∈ U3 L,
        piZ γ L (half3 L (dbl3 L u)) *
          (pDblT γ L (half3 L (dbl3 L u)) - pDblB γ L (half3 L (dbl3 L u))) * φ (dbl3 L u) =
        piZ γ L u * (pActB γ L u - pActT γ L u) * φ (dbl3 L u) := by
      intro u hu
      rw [half3_dbl3_b30 (mem_U3_iff_b30.1 hu).1]
      have hs1 := (pDblT_pActT_spec_b30 hL γ hu).2.2.1
      have hs2 := (pDblB_pActB_spec_b30 hL γ hu).2.2.2.1
      have : pDblT γ L u - pDblB γ L u = pActB γ L u - pActT γ L u := by linarith
      rw [this]
    rw [Finset.sum_congr rfl h2]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := U3 L)
      (p := fun u => u % 9 = 2 ∨ u % 9 = 8)
      (f := fun u => piZ γ L u * (pActB γ L u - pActT γ L u) * φ (dbl3 L u))).symm
    rw [hsplit]
    have h0 : ∑ u ∈ (U3 L).filter (fun u => ¬ (u % 9 = 2 ∨ u % 9 = 8)),
        piZ γ L u * (pActB γ L u - pActT γ L u) * φ (dbl3 L u) = 0 :=
      Finset.sum_eq_zero fun u hu => by
        have hu' := Finset.mem_filter.1 hu
        have hB0 : pActB γ L u = 0 := by unfold pActB pbActWeight; simp only [hu'.2, ↓reduceIte, zero_div]
        have hT0 : pActT γ L u = 0 := by unfold pActT; simp only [hu'.2, ↓reduceIte]
        rw [hB0, hT0]; ring
    rw [h0, add_zero]; rfl
  -- Step 3: Reindex active sum via oddLift3 L u j and split into coarse + wavelet!
  have hact_part :
      ∑ v ∈ U3 L, piZ γ L (parentAct3 L v) *
        (pActT γ L (parentAct3 L v) * (fiberRatio γ L v / 3) -
          pActB γ L (parentAct3 L v) / 3) * φ v =
      (-∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
        ∑ j ∈ Finset.range 3,
          (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
            (φ (oddLift3 L u j) - coarseProj L φ (oddLift3 L u j))) +
      (∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) * coarseProj L φ (oddBase3 L u)) := by
    rw [sum_U3_by_parentAct3_b30 hL, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hob := oddBase3_mem_U3_b30 hL hu
    have hob_lt := (mem_U3_iff_b30.1 hob).1
    have hzm := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hob
    have hsum_t : ∑ j ∈ Finset.range 3, fiberRatio γ L (oddLift3 L u j) = 3 := by
      have ht : ∀ j ∈ Finset.range 3,
          fiberRatio γ L (oddLift3 L u j) = perronZ γ L (oddLift3 L u j) / perronZ γ (L - 1) (oddBase3 L u) := by
        intro j _; unfold fiberRatio oddLift3
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hob_lt]
      rw [Finset.sum_congr rfl ht, ← Finset.sum_div]
      have hc := perronZ_coarseProj_b30 hL γ hob
      unfold coarseProj at hc; rw [Nat.mod_eq_of_lt hob_lt] at hc
      unfold oddLift3; field_simp [ne_of_gt hzm]; linarith
    have hcp_eq : ∀ j ∈ Finset.range 3, coarseProj L φ (oddLift3 L u j) = coarseProj L φ (oddBase3 L u) := by
      intro j _; unfold coarseProj oddLift3
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hob_lt]
    have hcp_def : coarseProj L φ (oddBase3 L u) =
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, φ (oddLift3 L u j) := by
      unfold coarseProj oddLift3; rw [Nat.mod_eq_of_lt hob_lt]
    have hzero_c :
        ∑ j ∈ Finset.range 3, (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
          coarseProj L φ (oddBase3 L u) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Finset.sum_div, hsum_t]; ring
    have hlhs_rew :
        ∑ j ∈ Finset.range 3, piZ γ L (parentAct3 L (oddLift3 L u j)) *
          (pActT γ L (parentAct3 L (oddLift3 L u j)) * (fiberRatio γ L (oddLift3 L u j) / 3) -
            pActB γ L (parentAct3 L (oddLift3 L u j)) / 3) * φ (oddLift3 L u j) =
        (-piZ γ L u * pActT γ L u *
          ∑ j ∈ Finset.range 3, (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) * φ (oddLift3 L u j)) +
        piZ γ L u * (pActT γ L u - pActB γ L u) * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, φ (oddLift3 L u j)) := by
      have hterm : ∀ j ∈ Finset.range 3,
          piZ γ L (parentAct3 L (oddLift3 L u j)) *
            (pActT γ L (parentAct3 L (oddLift3 L u j)) * (fiberRatio γ L (oddLift3 L u j) / 3) -
              pActB γ L (parentAct3 L (oddLift3 L u j)) / 3) * φ (oddLift3 L u j) =
          (-piZ γ L u * pActT γ L u) * ((1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) * φ (oddLift3 L u j)) +
          (piZ γ L u * (pActT γ L u - pActB γ L u) * (1 / 3 : ℝ)) * φ (oddLift3 L u j) := by
        intro j _; rw [parentAct3_oddLift3_b30 hL hu]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    have hwav_eq :
        ∑ j ∈ Finset.range 3, (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
          (φ (oddLift3 L u j) - coarseProj L φ (oddLift3 L u j)) =
        ∑ j ∈ Finset.range 3, (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) * φ (oddLift3 L u j) := by
      have h1 : ∀ j ∈ Finset.range 3,
          (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
            (φ (oddLift3 L u j) - coarseProj L φ (oddLift3 L u j)) =
          (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) * φ (oddLift3 L u j) -
          (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) * coarseProj L φ (oddBase3 L u) := by
        intro j hj; rw [hcp_eq j hj]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, hzero_c, sub_zero]
    rw [hlhs_rew, hwav_eq, hcp_def]; ring
  rw [hdbl_part, hact_part]
  have hcombine :
      (∑ u ∈ Act3 L, piZ γ L u * (pActB γ L u - pActT γ L u) * φ (dbl3 L u)) +
      ∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) * coarseProj L φ (oddBase3 L u) =
      ∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) *
        (coarseProj L φ (oddBase3 L u) - φ (dbl3 L u)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  linarith

/-- **Theorem 4 (`[LV3]` — Exact `2`-Term `W_{L-1}` Poisson Decomposition, Quantitative
`M_W / M_φ` Lemma (B) Bound, & Formal Barrier `#45`)**:
1. **Exact `2`-Term `W_{L-1}` Decomposition (`∀ L ≥ 2, ∀ γ : ℝ, ∀ φ : ℕ → ℝ`)**:
   `-⟨δ_L, φ⟩ = T_fib + T_coarse`, where `T_fib` depends ONLY on `Δ_L φ = φ - coarseProj L φ ∈ W_{L-1}`
   and `T_coarse` depends ONLY on `pActT - pActB` and `coarseProj L φ (oddBase3 L u) - φ (dbl3 L u)`.
2. **Exact Poisson Pairing (`∀ L ≥ 2, ∀ γ, dbar, φ`)**:
   If `∀ u ∈ U_3(L), φ u - pbKernelOp L γ (perronZ γ L) φ u = dbar - pbDefect L γ (perronZ γ L) u`,
   then `dbar - ∑_{u ∈ U_3(L)} piZ γ L u * pbDefect L γ (perronZ γ L) u = T_fib + T_coarse`!
3. **Quantitative `M_W / M_φ` Lemma (B) Bound (`∀ L ≥ 2, ∀ γ, φ, M_W ≥ 0, M_φ ≥ 0`)**:
   If `∀ u ∈ U_3(L), |φ u - coarseProj L φ u| ≤ M_W ∧ |φ u| ≤ M_φ`, then
   `|-⟨δ_L, φ⟩| ≤ M_W · ((3/2)^γ / (3 h_3(γ))) · √(2 · fwdKL γ L) + 2 M_φ · ((3/2)^γ / (3 h_3(γ) harnackMin γ 2)) · fwdKL γ L`!
4. **Formal Barrier `#45` (`W_{L-1}` Active-Branch Annihilation & Inactive `p_{dbl, B} ≡ 1`)**:
   For EVERY `L ≥ 2, γ : ℝ`, EVERY `f` with `∀ v ∈ U_3(L - 1), coarseProj L f v = 0`, and EVERY `u ∈ U_3(L)`,
   `pbKernelOp L γ (perronZ γ L) f u = pDblB γ L u * f (dbl3 L u)` IDENTICALLY;
   furthermore `pDblB γ L u = 1` on EVERY inactive `u ∈ U_3(L) \ Act3 L` (including `(3^L - 1) / 2`)! -/
theorem exact_two_term_wavelet_poisson_decomposition_and_formal_barrier_45 :
    (∀ (L : ℕ) (γ : ℝ) (φ : ℕ → ℝ), 2 ≤ L →
      -∑ v ∈ U3 L, (pbKernelTrans γ L (piZ γ L) v - piZ γ L v) * φ v =
        (-∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
          ∑ j ∈ Finset.range 3,
            (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
              (φ (oddLift3 L u j) - coarseProj L φ (oddLift3 L u j))) +
        (∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) *
          (coarseProj L φ (oddBase3 L u) - φ (dbl3 L u)))) ∧
    (∀ (L : ℕ) (γ dbar : ℝ) (φ : ℕ → ℝ), 2 ≤ L →
      (∀ u ∈ U3 L, φ u - pbKernelOp L γ (perronZ γ L) φ u =
        dbar - pbDefect L γ (perronZ γ L) u) →
      dbar - ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u =
        -∑ v ∈ U3 L, (pbKernelTrans γ L (piZ γ L) v - piZ γ L v) * φ v) ∧
    (∀ (L : ℕ) (γ MW Mφ : ℝ) (φ : ℕ → ℝ), 2 ≤ L → 0 ≤ MW → 0 ≤ Mφ →
      (∀ u ∈ U3 L, |φ u - coarseProj L φ u| ≤ MW ∧ |φ u| ≤ Mφ) →
      |-∑ v ∈ U3 L, (pbKernelTrans γ L (piZ γ L) v - piZ γ L v) * φ v| ≤
        MW * (((3 : ℝ) / 2) ^ γ / (3 * h3 γ)) * Real.sqrt (2 * fwdKL γ L) +
        2 * Mφ * (((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2)) * fwdKL γ L) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L →
      (∀ f : ℕ → ℝ, (∀ v ∈ U3 (L - 1), coarseProj L f v = 0) →
        ∀ u ∈ U3 L, pbKernelOp L γ (perronZ γ L) f u = pDblB γ L u * f (dbl3 L u)) ∧
      (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → pDblB γ L u = 1) ∧
      ((3 ^ L - 1) / 2 ∈ U3 L ∧ pDblB γ L ((3 ^ L - 1) / 2) = 1)) := by
  refine ⟨fun L γ φ hL => two_term_wavelet_identity_b30 hL γ φ, ?_, ?_, ?_⟩
  · intro L γ dbar φ hL hpois
    have hpair : ∑ u ∈ U3 L, piZ γ L u * (φ u - pbKernelOp L γ (perronZ γ L) φ u) =
        ∑ u ∈ U3 L, piZ γ L u * (dbar - pbDefect L γ (perronZ γ L) u) :=
      Finset.sum_congr rfl fun u hu => by rw [hpois u hu]
    have hpi_sum : ∑ u ∈ U3 L, piZ γ L u = 1 := by
      have hmean := perronZ_mean_one_b30 (by omega : 1 ≤ L) γ
      have hcp := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ L))
      unfold piZ; rw [← Finset.sum_div]; field_simp [hcp] at hmean ⊢; linarith
    have hrhs : ∑ u ∈ U3 L, piZ γ L u * (dbar - pbDefect L γ (perronZ γ L) u) =
        dbar - ∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u := by
      simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpi_sum, one_mul]
    have hlhs : ∑ u ∈ U3 L, piZ γ L u * (φ u - pbKernelOp L γ (perronZ γ L) φ u) =
        -∑ v ∈ U3 L, (pbKernelTrans γ L (piZ γ L) v - piZ γ L v) * φ v := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, pbKernel_adjoint_b30 hL γ (piZ γ L) φ, ← Finset.sum_neg_distrib]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    linarith
  · intro L γ MW Mφ φ hL hMW hMφ hbd
    rw [two_term_wavelet_identity_b30 hL γ φ]
    have hcard_pos := card_U3_pos_b30 (by omega : 1 ≤ L)
    -- Bound |T_fib| via fiber_tv_pinsker_b30 + Cauchy–Schwarz
    have hTfib_le :
        |-∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
          ∑ j ∈ Finset.range 3,
            (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
              (φ (oddLift3 L u j) - coarseProj L φ (oddLift3 L u j))| ≤
        MW * (((3 : ℝ) / 2) ^ γ / (3 * h3 γ)) * Real.sqrt (2 * fwdKL γ L) := by
      rw [abs_neg]
      have h1 : |∑ u ∈ Act3 L, piZ γ L u * pActT γ L u *
            ∑ j ∈ Finset.range 3,
              (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
                (φ (oddLift3 L u j) - coarseProj L φ (oddLift3 L u j))| ≤
          ∑ u ∈ Act3 L, (piZ γ L u * pActT γ L u) *
            (2 * MW * Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u hu => ?_)
        have huU := (Finset.mem_filter.1 hu).1
        have hw_nn : 0 ≤ piZ γ L u * pActT γ L u :=
          mul_nonneg (div_nonneg (le_of_lt (perronZ_pos_b30 (by omega) γ huU)) (le_of_lt hcard_pos))
            (pDblT_pActT_spec_b30 hL γ huU).2.1
        rw [abs_mul, abs_of_nonneg hw_nn]
        refine mul_le_mul_of_nonneg_left ?_ hw_nn
        have hinner : |∑ j ∈ Finset.range 3, (1 / 3 - fiberRatio γ L (oddLift3 L u j) / 3) *
              (φ (oddLift3 L u j) - coarseProj L φ (oddLift3 L u j))| ≤
            MW * ∑ j ∈ Finset.range 3, |fiberRatio γ L (oddLift3 L u j) / 3 - 1 / 3| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj => ?_
          rw [abs_mul, abs_sub_comm (1 / 3 : ℝ)]
          have hmem := mem_U3_oddLift3_b30 j hL hu (Finset.mem_range.1 hj)
          have := (hbd _ hmem).1
          nlinarith [abs_nonneg (fiberRatio γ L (oddLift3 L u j) / 3 - 1 / 3)]
        have hpin := fiber_tv_pinsker_b30 hL γ hu
        nlinarith
      have hcs := cauchy_schwarz_weighted_sqrt_b30 (Act3 L)
        (fun u => piZ γ L u * pActT γ L u)
        (fun u => ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
          fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)
        (fun u hu => mul_nonneg
          (div_nonneg (le_of_lt (perronZ_pos_b30 (by omega) γ (Finset.mem_filter.1 hu).1)) (le_of_lt hcard_pos))
          (pDblT_pActT_spec_b30 hL γ (Finset.mem_filter.1 hu).1).2.1)
        (fun u hu => div_nonneg (klFib_nonneg_b30 hL γ hu) (by norm_num))
      have hsum_w := sum_Act3_piZ_pActT_b30 hL γ
      have hsum_wx :
          ∑ u ∈ Act3 L, (piZ γ L u * pActT γ L u) *
            (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2) =
          ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * (fwdKL γ L / 2) := by
        have hrew : ∀ u ∈ Act3 L,
            (piZ γ L u * pActT γ L u) *
              (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
                fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2) =
            (1 / 2 : ℝ) * (piZ γ L u * pActT γ L u *
              ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
                fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j)))) := by
          intro u _; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, sum_Act3_piZ_pActT_klFib_b30 hL γ]; ring
      rw [hsum_w, hsum_wx] at hcs
      have hpref_nn : 0 ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) :=
        div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [h3_pos_b30 γ])
      rw [Real.sqrt_mul hpref_nn, ← mul_assoc, Real.mul_self_sqrt hpref_nn] at hcs
      have hpull :
          ∑ u ∈ Act3 L, (piZ γ L u * pActT γ L u) *
            (2 * MW * Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2)) =
          (2 * MW) * ∑ u ∈ Act3 L, (piZ γ L u * pActT γ L u) *
            Real.sqrt (((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3,
              fiberRatio γ L (oddLift3 L u j) * Real.log (fiberRatio γ L (oddLift3 L u j))) / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
      have hsq2 : 2 * Real.sqrt (fwdKL γ L / 2) = Real.sqrt (2 * fwdKL γ L) := by
        calc 2 * Real.sqrt (fwdKL γ L / 2)
            = Real.sqrt (2 ^ 2) * Real.sqrt (fwdKL γ L / 2) := by rw [Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (2 ^ 2 * (fwdKL γ L / 2)) := (Real.sqrt_mul (by norm_num) _).symm
          _ = Real.sqrt (2 * fwdKL γ L) := by congr 1; ring
      have hle2 := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ 2 * MW)
      have hrew2 : 2 * MW * (((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * Real.sqrt (fwdKL γ L / 2)) =
          MW * (((3 : ℝ) / 2) ^ γ / (3 * h3 γ)) * (2 * Real.sqrt (fwdKL γ L / 2)) := by ring
      rw [hrew2, hsq2] at hle2
      linarith
    -- Bound |T_coarse| via |coarseProj φ - φ(dbl)| ≤ 2 Mφ and ∑ piZ (pActT - pActB) ≤ ...
    have hTcrs_le :
        |∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) *
          (coarseProj L φ (oddBase3 L u) - φ (dbl3 L u))| ≤
        2 * Mφ * (((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2)) * fwdKL γ L := by
      have h1 : |∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) *
            (coarseProj L φ (oddBase3 L u) - φ (dbl3 L u))| ≤
          (2 * Mφ) * ∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        have huU := (Finset.mem_filter.1 hu).1
        have hpi_nn : 0 ≤ piZ γ L u := div_nonneg (le_of_lt (perronZ_pos_b30 (by omega) γ huU)) (le_of_lt hcard_pos)
        have hdiff_nn : 0 ≤ pActT γ L u - pActB γ L u :=
          sub_nonneg.2 (pDblB_pActB_spec_b30 hL γ huU).2.2.2.2
        rw [abs_mul, abs_of_nonneg (mul_nonneg hpi_nn hdiff_nn)]
        have hcp_le : |coarseProj L φ (oddBase3 L u)| ≤ Mφ := by
          unfold coarseProj
          have hob := oddBase3_mem_U3_b30 hL hu
          rw [Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hob).1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
          have hs : |∑ j ∈ Finset.range 3, φ (oddBase3 L u + j * 3 ^ (L - 1))| ≤ 3 * Mφ := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
            have hle3 : ∑ j ∈ Finset.range 3, |φ (oddBase3 L u + j * 3 ^ (L - 1))| ≤
                ∑ _j ∈ Finset.range 3, Mφ :=
              Finset.sum_le_sum fun j hj => (hbd _ (mem_U3_oddLift3_b30 j hL hu (Finset.mem_range.1 hj))).2
            simpa using hle3
          linarith
        have hdbl_le : |φ (dbl3 L u)| ≤ Mφ := (hbd _ (mem_U3_dbl3_b30 (by omega) huU)).2
        have hsub_le : |coarseProj L φ (oddBase3 L u) - φ (dbl3 L u)| ≤ 2 * Mφ :=
          le_trans (abs_sub _ _) (by linarith)
        nlinarith [mul_nonneg hpi_nn hdiff_nn]
      -- Reuse exact sum bound ∑_{Act3 L} piZ * (pActT - pActB) ≤ ((3/2)^γ / (3 h3)) * revKL ≤ ...
      have hh := ne_of_gt (h3_pos_b30 γ)
      have hle_rev : ∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) ≤
          ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * revKL γ L := by
        have ht : ∀ u ∈ Act3 L,
            piZ γ L u * (pActT γ L u - pActB γ L u) ≤
            (((3 : ℝ) / 2) ^ γ / (h3 γ * ((U3 L).card : ℝ))) *
              (perronZ γ (L - 1) (oddBase3 L u) *
                Real.log (perronZ γ (L - 1) (oddBase3 L u) /
                  geomMean3 (perronZ γ L (oddLift3 L u 0))
                            (perronZ γ L (oddLift3 L u 1))
                            (perronZ γ L (oddLift3 L u 2)))) := by
          intro u hu
          have hu' := Finset.mem_filter.1 hu
          have hzu := perronZ_pos_b30 (by omega : 1 ≤ L) γ hu'.1
          have hpi_nn : 0 ≤ piZ γ L u := div_nonneg (le_of_lt hzu) (le_of_lt hcard_pos)
          have hstep := mul_le_mul_of_nonneg_left (pActT_sub_pActB_le_b30 hL γ hu) hpi_nn
          have hcancel : piZ γ L u * pActT γ L u =
              (((3 : ℝ) / 2) ^ γ / (h3 γ * ((U3 L).card : ℝ))) * perronZ γ (L - 1) (oddBase3 L u) := by
            unfold piZ pActT; simp only [hu'.2, ↓reduceIte]
            rw [perronZ_arithMean_eq_pred_b30 hL γ hu]
            field_simp [ne_of_gt hzu, hh, ne_of_gt hcard_pos]
          rw [← mul_assoc, hcancel, mul_assoc] at hstep; exact hstep
        have hsum := Finset.sum_le_sum ht
        rw [← Finset.mul_sum] at hsum
        have hbij :
            ∑ u ∈ Act3 L, perronZ γ (L - 1) (oddBase3 L u) *
              Real.log (perronZ γ (L - 1) (oddBase3 L u) /
                geomMean3 (perronZ γ L (oddLift3 L u 0))
                          (perronZ γ L (oddLift3 L u 1))
                          (perronZ γ L (oddLift3 L u 2))) =
            ∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
              Real.log (perronZ γ (L - 1) v /
                geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                          (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                          (perronZ γ L (v + 2 * 3 ^ (L - 1)))) :=
          sum_Act3_oddBase3_b30 hL (fun v =>
            perronZ γ (L - 1) v * Real.log (perronZ γ (L - 1) v /
              geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                        (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                        (perronZ γ L (v + 2 * 3 ^ (L - 1)))))
        rw [hbij, card_U3_succ_b30 hL] at hsum
        unfold revKL
        have hrew : ((3 : ℝ) / 2) ^ γ / (h3 γ * (3 * ((U3 (L - 1)).card : ℝ))) *
            (∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
              Real.log (perronZ γ (L - 1) v /
                geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                          (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                          (perronZ γ L (v + 2 * 3 ^ (L - 1))))) =
            ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) *
              ((1 / ((U3 (L - 1)).card : ℝ)) *
                ∑ v ∈ U3 (L - 1), perronZ γ (L - 1) v *
                  Real.log (perronZ γ (L - 1) v /
                    geomMean3 (perronZ γ L (v + 0 * 3 ^ (L - 1)))
                              (perronZ γ L (v + 1 * 3 ^ (L - 1)))
                              (perronZ γ L (v + 2 * 3 ^ (L - 1))))) := by ring
        linarith
      have hmin2_pos := (harnack_pos_and_unit_b30 (by omega : 2 ≤ 2) γ).1
      have hrev_le : revKL γ L ≤ (1 / harnackMin γ 2) * fwdKL γ L :=
        le_trans (revKL_le_inv_harnack_fwdKL_b30 hL γ)
          (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hmin2_pos (harnack_ge_level2_b30 hL γ).1)
            (fwdKL_nonneg_b30 hL γ))
      have hle_fwd : ∑ u ∈ Act3 L, piZ γ L u * (pActT γ L u - pActB γ L u) ≤
          ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * fwdKL γ L := by
        have hpref_nn : 0 ≤ ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) :=
          div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith [h3_pos_b30 γ])
        have h2 := le_trans hle_rev (mul_le_mul_of_nonneg_left hrev_le hpref_nn)
        have hrew : ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * (1 / harnackMin γ 2 * fwdKL γ L) =
            ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * fwdKL γ L := by ring
        linarith
      have h3 := le_trans h1 (mul_le_mul_of_nonneg_left hle_fwd (by linarith : 0 ≤ 2 * Mφ))
      linarith
    exact le_trans (abs_add_le _ _) (add_le_add hTfib_le hTcrs_le)
  · intro L γ hL
    have hinact : ∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → pDblB γ L u = 1 := by
      intro u hu hnot
      have hB0 : pActB γ L u = 0 := by unfold pActB pbActWeight; simp only [hnot, ↓reduceIte, zero_div]
      linarith [(pDblB_pActB_spec_b30 hL γ hu).2.2.2.1]
    refine ⟨?_, hinact, ?_⟩
    · intro f hf u hu
      unfold pbKernelOp pDblB
      have htot : pbDoubleWeight L γ (perronZ γ L) u + pbActWeight L γ (perronZ γ L) u =
          bellmanOp L γ geomMean3 (perronZ γ L) u := rfl
      dsimp only
      rw [htot]
      split_ifs with hact
      · have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
        have hob := oddBase3_mem_U3_b30 hL huA
        have hc := hf (oddBase3 L u) hob
        unfold coarseProj at hc
        rw [Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hob).1, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one] at hc
        unfold oddLift3
        have hzero : (f (oddBase3 L u + 0 * 3 ^ (L - 1)) + f (oddBase3 L u + 1 * 3 ^ (L - 1)) +
            f (oddBase3 L u + 2 * 3 ^ (L - 1))) / 3 = 0 := by linarith
        rw [hzero, mul_zero, add_zero]
      · rw [add_zero]
    · have h9L := nine_dvd_pow_three_b30 hL
      have hodd := pow_three_odd_b30 L
      have h3L_ge9 : 9 ≤ 3 ^ L := Nat.le_of_dvd (pow_three_pos_b30 L) h9L
      have h2u1 : 2 * ((3 ^ L - 1) / 2) = 3 ^ L - 1 := by omega
      have hmod9 : ((3 ^ L - 1) / 2) % 9 = 4 := by
        rcases h9L with ⟨q, hq⟩
        have hq_odd : q % 2 = 1 := by omega
        have : (3 ^ L - 1) / 2 = 4 + 9 * (q / 2) := by omega
        rw [this, Nat.add_mul_mod_self_left]
      have hu1_U3 : (3 ^ L - 1) / 2 ∈ U3 L := by
        rw [mem_U3_iff_b30]
        refine ⟨by omega, ?_⟩
        have := Nat.mod_mod_of_dvd ((3 ^ L - 1) / 2) (by decide : 3 ∣ 9)
        omega
      exact ⟨hu1_U3, hinact _ hu1_U3 (by omega)⟩

/-! ============================================================================================
    §5. `[LW3]` + `[LX3]` `μ_z` — Exact Time-Reversal `Q_L = A_0 + A_1` Factorization,
        Unconditional Harnack Contraction `‖A_0‖_∞ < 937/1000`, `K_L := (I - A_0)^{-1} A_1`,
        Exact Left Eigenvector `μ_z = π_z · p_{act, B}`, Non-Circular `K_L^m` Bound,
        & Exact `L`-Step Rank-`1` Coalescence of Unperturbed `R_0`
    ============================================================================================ -/

/-- Pure-algebraic `4`-line `3`-variable product floor: for ANY `0 < a ≤ b` and ANY
`t0, t1, t2 ∈ [a, b]` with `t0 + t1 + t2 = 3`, `a * b * (3 - a - b) ≤ t0 * t1 * t2`! -/
private lemma prod_three_ge_corner_b30 {a b t0 t1 t2 : ℝ}
    (ha : 0 < a) (h0a : a ≤ t0) (h0b : t0 ≤ b)
    (h1a : a ≤ t1) (h1b : t1 ≤ b)
    (h2a : a ≤ t2) (h2b : t2 ≤ b) (hsum : t0 + t1 + t2 = 3) :
    a * b * (3 - a - b) ≤ t0 * t1 * t2 := by
  have ht1_nn : 0 ≤ t1 := by linarith
  have hb_nn : 0 ≤ b := by linarith
  by_cases hle : t0 + t2 ≤ a + b
  · have h1 : a * (t0 + t2 - a) ≤ t0 * t2 := by nlinarith
    have h2 : b * (3 - a - b) ≤ t1 * (t0 + t2 - a) := by
      have : t1 * (t0 + t2 - a) - b * (3 - a - b) = (b - t1) * (b - (t0 + t2 - a)) := by
        have ht1_eq : t1 = 3 - (t0 + t2) := by linarith
        rw [ht1_eq]; ring
      nlinarith
    have h3 : a * t1 * (t0 + t2 - a) ≤ t0 * t1 * t2 := by nlinarith
    nlinarith
  · have hge : a + b ≤ t0 + t2 := le_of_not_ge hle
    have h1 : b * (t0 + t2 - b) ≤ t0 * t2 := by nlinarith
    have h2 : a * (3 - a - b) ≤ t1 * (t0 + t2 - b) := by
      have : t1 * (t0 + t2 - b) - a * (3 - a - b) = (t1 - a) * ((t0 + t2 - b) - a) := by
        have ht1_eq : t1 = 3 - (t0 + t2) := by linarith
        rw [ht1_eq]; ring
      nlinarith
    have h3 : b * t1 * (t0 + t2 - b) ≤ t0 * t1 * t2 := by nlinarith
    nlinarith

private lemma exp_pbDefect_eq_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 L) :
    Real.exp (pbDefect L γ (perronZ γ L) u) =
      h3 γ * perronZ γ L u / bellmanOp L γ geomMean3 (perronZ γ L) u := by
  have hzu := perronZ_pos_b30 (by omega : 1 ≤ L) γ hu
  have hh := h3_pos_b30 γ
  have htot := (pDblB_pActB_spec_b30 hL γ hu).1
  unfold pbDefect
  rw [Real.exp_sub, Real.exp_log hh, Real.exp_log (div_pos htot hzu)]
  field_simp [ne_of_gt hzu, ne_of_gt htot]

private lemma exp_pbDefect_harnack_bounds_b30 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ1 : γ ≤ 1)
    {u : ℕ} (hu : u ∈ U3 L) :
    1 ≤ Real.exp (pbDefect L γ (perronZ γ L) u) ∧
    Real.exp (pbDefect L γ (perronZ γ L) u) ≤ (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
  have hz_pos : ∀ w ∈ U3 L, 0 < perronZ γ L w := fun _ hw => perronZ_pos_b30 (by omega) γ hw
  have heig : ∀ w ∈ U3 L, bellmanOp L γ arithMean3 (perronZ γ L) w = h3 γ * perronZ γ L w :=
    fun _ hw => perronZ_bellmanArith_b30 hL γ hw
  have hdef := exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.1 hL γ hz_pos heig
  have hge1 : 1 ≤ Real.exp (pbDefect L γ (perronZ γ L) u) := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (hdef.1 u hu)
  refine ⟨hge1, ?_⟩
  by_cases hact : u % 9 = 2 ∨ u % 9 = 8
  · have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
    have hob := oddBase3_mem_U3_b30 hL huA
    have hob_lt := (mem_U3_iff_b30.1 hob).1
    have hAM_pos := perronZ_pos_b30 (by omega : 1 ≤ L - 1) γ hob
    set AM := perronZ γ (L - 1) (oddBase3 L u)
    set GM := geomMean3 (perronZ γ L (oddLift3 L u 0))
                        (perronZ γ L (oddLift3 L u 1))
                        (perronZ γ L (oddLift3 L u 2))
    have h0 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 0 hL huA (by omega))
    have h1 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 1 hL huA (by omega))
    have h2 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_oddLift3_b30 2 hL huA (by omega))
    have hGM_pos : 0 < GM := by
      dsimp only [GM]; unfold geomMean3; exact Real.rpow_pos_of_pos (mul_pos (mul_pos h0 h1) h2) _
    have hGM_le_AM : GM ≤ AM := by
      have hle := geomMean3_le_arithMean3_b30 h0 h1 h2
      rwa [perronZ_arithMean_eq_pred_b30 hL γ huA] at hle
    -- exp(d_B(u)) = (a + b_AM) / (a + b_GM) ≤ AM / GM
    have hed_le : Real.exp (pbDefect L γ (perronZ γ L) u) ≤ AM / GM := by
      rw [exp_pbDefect_eq_b30 hL γ hu]
      have ha_pos : 0 < pbDoubleWeight L γ (perronZ γ L) u :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (perronZ_pos_b30 (by omega) γ (mem_U3_dbl3_b30 (by omega) hu))
      have heig_u : h3 γ * perronZ γ L u = pbDoubleWeight L γ (perronZ γ L) u + ((3 : ℝ) / 2) ^ γ * AM := by
        have h := perronZ_bellmanArith_b30 hL γ hu
        unfold bellmanOp at h; simp only [hact, ↓reduceIte] at h
        rw [perronZ_arithMean_eq_pred_b30 hL γ huA] at h
        unfold pbDoubleWeight; linarith
      have htot_u : bellmanOp L γ geomMean3 (perronZ γ L) u =
          pbDoubleWeight L γ (perronZ γ L) u + ((3 : ℝ) / 2) ^ γ * GM := by
        unfold bellmanOp; simp only [hact, ↓reduceIte]; rfl
      rw [heig_u, htot_u, div_le_div_iff₀
        (add_pos ha_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hGM_pos)) hGM_pos]
      nlinarith
    -- GM / AM = (t0 * t1 * t2)^{1/3} ≥ (176/343)^{1/3}
    have henv := universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.1 γ L hγ1 hL
    set t0 := fiberRatio γ L (oddLift3 L u 0)
    set t1 := fiberRatio γ L (oddLift3 L u 1)
    set t2 := fiberRatio γ L (oddLift3 L u 2)
    have ht_eq : ∀ j : ℕ, fiberRatio γ L (oddLift3 L u j) = perronZ γ L (oddLift3 L u j) / AM := by
      intro j; unfold fiberRatio oddLift3
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hob_lt]
    have hsum_t : t0 + t1 + t2 = 3 := by
      have hc := perronZ_coarseProj_b30 hL γ hob
      unfold coarseProj at hc
      rw [Nat.mod_eq_of_lt hob_lt, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hc
      dsimp only [t0, t1, t2]; rw [ht_eq 0, ht_eq 1, ht_eq 2]
      unfold oddLift3; field_simp [ne_of_gt hAM_pos]; linarith
    have hb0 := henv _ (mem_U3_oddLift3_b30 0 hL huA (by omega))
    have hb1 := henv _ (mem_U3_oddLift3_b30 1 hL huA (by omega))
    have hb2 := henv _ (mem_U3_oddLift3_b30 2 hL huA (by omega))
    have hprod_lb : (176 / 343 : ℝ) ≤ t0 * t1 * t2 := by
      have hc := prod_three_ge_corner_b30 (by norm_num : (0 : ℝ) < 2 / 7)
        hb0.1 hb0.2 hb1.1 hb1.2 hb2.1 hb2.2 hsum_t
      linarith
    have hgm_am_eq : GM / AM = (t0 * t1 * t2) ^ ((1 : ℝ) / 3) := by
      have hprod_eq : perronZ γ L (oddLift3 L u 0) * perronZ γ L (oddLift3 L u 1) *
          perronZ γ L (oddLift3 L u 2) = (t0 * t1 * t2) * AM ^ 3 := by
        dsimp only [t0, t1, t2]; rw [ht_eq 0, ht_eq 1, ht_eq 2]; field_simp [ne_of_gt hAM_pos]
      dsimp only [GM]; unfold geomMean3
      rw [hprod_eq, Real.mul_rpow (by linarith : 0 ≤ t0 * t1 * t2) (by positivity)]
      have hAM3 : (AM ^ 3) ^ ((1 : ℝ) / 3) = AM := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hAM_pos)]; norm_num
      rw [hAM3]; field_simp [ne_of_gt hAM_pos]
    have hratio_le : AM / GM ≤ (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : (176 / 343 : ℝ) ^ ((1 : ℝ) / 3) ≤ GM / AM := by
        rw [hgm_am_eq]; exact Real.rpow_le_rpow (by norm_num) hprod_lb (by norm_num)
      have hinv := one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 176 / 343) _) h1
      have hl : 1 / (GM / AM) = AM / GM := by field_simp [ne_of_gt hGM_pos, ne_of_gt hAM_pos]
      have hr : 1 / (176 / 343 : ℝ) ^ ((1 : ℝ) / 3) = (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [one_div, ← Real.inv_rpow (by norm_num)]; norm_num
      linarith
    exact le_trans hed_le hratio_le
  · rw [hdef.2.1 u hu hact, Real.exp_zero]
    have h1 : (1 : ℝ) ^ ((1 : ℝ) / 3) ≤ (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    simpa using h1

private lemma time_reversal_QL_identity_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ)
    {v : ℕ} (hv : v ∈ U3 L) :
    pbKernelTrans γ L (fun u => piZ γ L u * f u) v / piZ γ L v = opQL γ L f v := by
  have hhv := mem_U3_half3_b30 (by omega : 1 ≤ L) hv
  have hpv := parentAct3_mem_Act3_b30 hL hv
  have hpvU := (Finset.mem_filter.1 hpv).1
  have hpvA := (Finset.mem_filter.1 hpv).2
  have hcard := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ L))
  have hh := ne_of_gt (h3_pos_b30 γ)
  have hzv := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hv)
  have hzh := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hhv)
  have hzp := ne_of_gt (perronZ_pos_b30 (by omega : 1 ≤ L) γ hpvU)
  have htot_h := ne_of_gt (pDblB_pActB_spec_b30 hL γ hhv).1
  have htot_p := ne_of_gt (pDblB_pActB_spec_b30 hL γ hpvU).1
  have hdbl_h : dbl3 L (half3 L v) = v := dbl3_half3_b30 (mem_U3_iff_b30.1 hv).1
  have hob_p : oddBase3 L (parentAct3 L v) = v % 3 ^ (L - 1) := oddBase3_parentAct3_b30 hL hv
  unfold pbKernelTrans opQL opA0Q opA1Q
  rw [exp_pbDefect_eq_b30 hL γ hhv, exp_pbDefect_eq_b30 hL γ hpvU]
  unfold piZ pDblB pActB pbDoubleWeight pbActWeight
  simp only [hpvA, ↓reduceIte]
  rw [hdbl_h]
  have hlift_eq : ∀ j : ℕ, oddLift3 L (parentAct3 L v) j = v % 3 ^ (L - 1) + j * 3 ^ (L - 1) := by
    intro j; unfold oddLift3; rw [hob_p]
  rw [hlift_eq 0, hlift_eq 1, hlift_eq 2]
  field_simp [hcard, hh, hzv, hzh, hzp, htot_h, htot_p]

/-- Pure-`ℕ` Euler period `2 ^ (2 * 3 ^ (L - 1)) % 3 ^ L = 1` for EVERY `L ≥ 1`. -/
private lemma two_pow_totient_mod_b30 : ∀ L : ℕ, 1 ≤ L → 2 ^ (2 * 3 ^ (L - 1)) % 3 ^ L = 1 := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => decide
    | succ r =>
      have ih' := ih (by omega : 1 ≤ r + 1)
      rw [show r + 1 - 1 = r by omega] at ih'
      rw [show r + 1 + 1 - 1 = r + 1 by omega]
      have hexp : 2 ^ (2 * 3 ^ (r + 1)) = (2 ^ (2 * 3 ^ r)) ^ 3 := by
        rw [← pow_mul]; congr 1; rw [pow_succ]; ring
      rw [hexp]
      set a := 2 ^ (2 * 3 ^ r)
      set q := a / 3 ^ (r + 1)
      have ha_eq : a = 1 + 3 ^ (r + 1) * q := by
        have h := Nat.mod_add_div a (3 ^ (r + 1)); rw [ih'] at h; exact h.symm
      have hcub : a ^ 3 = 1 + 3 ^ (r + 2) * (q + 3 ^ (r + 1) * q ^ 2 + 3 ^ (2 * r + 1) * q ^ 3) := by
        rw [ha_eq]
        have h3_1 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := by rw [pow_succ']
        have h3_2 : (3 ^ (r + 1)) ^ 2 = 3 ^ (r + 2) * 3 ^ r := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        have h3_3 : (3 ^ (r + 1)) ^ 3 = 3 ^ (r + 2) * 3 ^ (2 * r + 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        calc (1 + 3 ^ (r + 1) * q) ^ 3
            = 1 + 3 * 3 ^ (r + 1) * q + 3 * (3 ^ (r + 1)) ^ 2 * q ^ 2 + (3 ^ (r + 1)) ^ 3 * q ^ 3 := by ring
          _ = 1 + 3 ^ (r + 2) * q + 3 ^ (r + 2) * (3 ^ (r + 1) * q ^ 2) +
                3 ^ (r + 2) * (3 ^ (2 * r + 1) * q ^ 3) := by
              rw [h3_1, h3_3]; have hsq : 3 * (3 ^ (r + 1)) ^ 2 = 3 * 3 ^ (r + 1) * 3 ^ (r + 1) := by ring
              rw [hsq]; ring
          _ = _ := by ring
      rw [hcub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have hge9 : 9 ≤ 3 ^ (r + 2) := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

private lemma dbl3_iter_lt_b30 {L u : ℕ} (hu : u < 3 ^ L) :
    ∀ n : ℕ, (dbl3 L)^[n] u = (2 ^ n * u) % 3 ^ L := by
  intro n
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hu]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold dbl3
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ', mul_assoc]

private lemma half3_iter_mem_U3_b30 {L : ℕ} (hL : 1 ≤ L) :
    ∀ n : ℕ, ∀ v ∈ U3 L, (half3 L)^[n] v ∈ U3 L := by
  intro n
  induction n with
  | zero => intro v hv; simpa using hv
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply']
    exact mem_U3_half3_b30 hL (ih v hv)

private lemma dbl3_half3_iter_cancel_b30 {L : ℕ} (hL : 1 ≤ L) :
    ∀ n : ℕ, ∀ v ∈ U3 L, (dbl3 L)^[n] ((half3 L)^[n] v) = v := by
  intro n
  induction n with
  | zero => intro v _; simp
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    have h1 := ih (half3 L v) (mem_U3_half3_b30 hL hv)
    calc dbl3 L ((dbl3 L)^[k] ((half3 L)^[k] (half3 L v)))
        = dbl3 L (half3 L v) := by rw [h1]
      _ = v := dbl3_half3_b30 (mem_U3_iff_b30.1 hv).1

private lemma half3_iter_period_b30 {L v : ℕ} (hL : 1 ≤ L) (hv : v ∈ U3 L) :
    (half3 L)^[2 * 3 ^ (L - 1)] v = v := by
  set P := 2 * 3 ^ (L - 1)
  have hmem := half3_iter_mem_U3_b30 hL P v hv
  have hcancel := dbl3_half3_iter_cancel_b30 hL P v hv
  have hdbl := dbl3_iter_lt_b30 (mem_U3_iff_b30.1 hmem).1 P
  rw [hdbl, Nat.mul_mod, two_pow_totient_mod_b30 L hL, one_mul, Nat.mod_mod,
    Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hmem).1] at hcancel
  exact hcancel

private lemma opKL_telescope_b30 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (f : ℕ → ℝ) {v : ℕ} (hv : v ∈ U3 L) :
    opKL γ L f v - opA0Q γ L (opKL γ L f) v = opA1Q γ L f v := by
  set P := 2 * 3 ^ (L - 1)
  set c0 : ℕ → ℝ := fun w => ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L w))
  have hc0_bd : ∀ w ∈ U3 L, 0 < c0 w ∧ c0 w < 1 := by
    intro w hw
    have hp0 := p0_bounds_unit_b30 hγ0 hγ1
    have hed := exp_pbDefect_harnack_bounds_b30 hL hγ1 (mem_U3_half3_b30 (by omega) hw)
    have hpos : 0 < c0 w := mul_pos (by linarith) (Real.exp_pos _)
    have hcub : ((3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < 1 ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((343 / 176 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlt1 : (3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 1 := by
      by_contra hge
      have h1 : (1 : ℝ) ^ 3 ≤ ((3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (not_lt.1 hge) 3
      linarith
    exact ⟨hpos, lt_of_le_of_lt (mul_le_mul hp0.2 hed.2 (by linarith) (by norm_num)) hlt1⟩
  have hPpos : 0 < P := by dsimp only [P]; positivity
  -- Product invariance along the cycle: ∏_{j<P} c0 (half^[j] (half v)) = ∏_{j<P} c0 (half^[j] v)
  have hprod_shift : ∀ n : ℕ,
      c0 v * ∏ j ∈ Finset.range n, c0 ((half3 L)^[j] (half3 L v)) =
      ∏ j ∈ Finset.range (n + 1), c0 ((half3 L)^[j] v) := by
    intro n
    rw [Finset.prod_range_succ', mul_comm]
    simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
  have hprod_eq : ∏ j ∈ Finset.range P, c0 ((half3 L)^[j] (half3 L v)) =
      ∏ j ∈ Finset.range P, c0 ((half3 L)^[j] v) := by
    have h1 := hprod_shift P
    rw [Finset.prod_range_succ, half3_iter_period_b30 (by omega) hv] at h1
    have hc0_ne : c0 v ≠ 0 := ne_of_gt (hc0_bd v hv).1
    exact mul_left_cancel₀ hc0_ne (by linarith)
  have hprod_lt1 : ∏ j ∈ Finset.range P, c0 ((half3 L)^[j] v) < 1 := by
    cases hP : P with
    | zero => omega
    | succ m =>
      have h0 : c0 ((half3 L)^[0] v) < 1 := by simpa using (hc0_bd v hv).2
      have hrest_bd : ∀ k : ℕ, 0 ≤ ∏ j ∈ Finset.range k, c0 ((half3 L)^[j + 1] v) ∧
          ∏ j ∈ Finset.range k, c0 ((half3 L)^[j + 1] v) ≤ 1 := by
        intro k
        induction k with
        | zero => simp
        | succ r ihr =>
          rw [Finset.prod_range_succ]
          have hmem := hc0_bd _ (half3_iter_mem_U3_b30 (by omega) (r + 1) v hv)
          exact ⟨mul_nonneg ihr.1 (le_of_lt hmem.1), by nlinarith⟩
      rw [Finset.prod_range_succ']
      have hrest := hrest_bd m
      have h0_pos : 0 < c0 ((half3 L)^[0] v) := by simpa using (hc0_bd v hv).1
      nlinarith
  have hden_ne : 1 - ∏ j ∈ Finset.range P, c0 ((half3 L)^[j] v) ≠ 0 := by linarith
  -- Sum shift!
  set orbV : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, c0 ((half3 L)^[j] v)
  set orbH : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, c0 ((half3 L)^[j] (half3 L v))
  have hsum_shift :
      (∑ n ∈ Finset.range P, orbV n * opA1Q γ L f ((half3 L)^[n] v)) -
      c0 v * (∑ n ∈ Finset.range P, orbH n * opA1Q γ L f ((half3 L)^[n] (half3 L v))) =
      (1 - orbV P) * opA1Q γ L f v := by
    cases hP : P with
    | zero => omega
    | succ m =>
      rw [Finset.sum_range_succ', Finset.mul_sum, Finset.sum_range_succ]
      have hmatch : ∀ n ∈ Finset.range m,
          c0 v * (orbH n * opA1Q γ L f ((half3 L)^[n] (half3 L v))) =
          orbV (n + 1) * opA1Q γ L f ((half3 L)^[n + 1] v) := by
        intro n _
        rw [← mul_assoc, hprod_shift n, Function.iterate_succ_apply]
      rw [Finset.sum_congr rfl hmatch]
      have hlast : c0 v * (orbH m * opA1Q γ L f ((half3 L)^[m] (half3 L v))) =
          orbV (m + 1) * opA1Q γ L f v := by
        have hper : (half3 L)^[m + 1] v = v := by
          rw [← hP]; exact half3_iter_period_b30 (by omega) hv
        rw [← mul_assoc, hprod_shift m, ← Function.iterate_succ_apply (half3 L) m v, hper]
      rw [hlast]
      have h0 : orbV 0 = 1 := by simp [orbV]
      simp only [Function.iterate_zero, id_eq, h0, one_mul]
      ring
  unfold opKL opA0Q
  dsimp only
  change (1 / (1 - orbV P)) * (∑ n ∈ Finset.range P, orbV n * opA1Q γ L f ((half3 L)^[n] v)) -
      c0 v * ((1 / (1 - orbH P)) * (∑ n ∈ Finset.range P, orbH n * opA1Q γ L f ((half3 L)^[n] (half3 L v)))) =
      opA1Q γ L f v
  have hH_eq : orbH P = orbV P := hprod_eq
  rw [hH_eq]
  have hcomb : (1 / (1 - orbV P)) * (∑ n ∈ Finset.range P, orbV n * opA1Q γ L f ((half3 L)^[n] v)) -
      c0 v * ((1 / (1 - orbV P)) * (∑ n ∈ Finset.range P, orbH n * opA1Q γ L f ((half3 L)^[n] (half3 L v)))) =
      (1 / (1 - orbV P)) *
        ((∑ n ∈ Finset.range P, orbV n * opA1Q γ L f ((half3 L)^[n] v)) -
          c0 v * (∑ n ∈ Finset.range P, orbH n * opA1Q γ L f ((half3 L)^[n] (half3 L v)))) := by ring
  rw [hcomb, hsum_shift]
  have hden_ne' : 1 - orbV P ≠ 0 := hden_ne
  rw [one_div_mul_eq_div, mul_div_cancel_left₀ _ hden_ne']

private lemma opA0Q_homog_zero_b30 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {d : ℕ → ℝ} (hd : ∀ v ∈ U3 L, d v - opA0Q γ L d v = 0) :
    ∀ v ∈ U3 L, d v = 0 := by
  obtain ⟨v0, hv0, hmax⟩ := Finset.exists_max_image (U3 L) (fun v => |d v|) (U3_nonempty_b30 (by omega))
  have hle := hmax (half3 L v0) (mem_U3_half3_b30 (by omega) hv0)
  have heq : d v0 = opA0Q γ L d v0 := by linarith [hd v0 hv0]
  have hp0 := p0_bounds_unit_b30 hγ0 hγ1
  have hed := exp_pbDefect_harnack_bounds_b30 hL hγ1 (mem_U3_half3_b30 (by omega) hv0)
  set c := ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L v0))
  have hc_pos : 0 < c := mul_pos (by linarith) (Real.exp_pos _)
  have hc_lt1 : c < 1 := by
    have hcub : ((3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < 1 ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((343 / 176 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
    have hlt1 : (3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 1 := by
      by_contra hge
      linarith [pow_le_pow_left₀ (by norm_num) (not_lt.1 hge) 3]
    exact lt_of_le_of_lt (mul_le_mul hp0.2 hed.2 (by linarith) (by norm_num)) hlt1
  have habs : |d v0| = c * |d (half3 L v0)| := by
    have h1 := congrArg abs heq
    unfold opA0Q at h1
    rw [abs_mul, abs_of_pos hc_pos] at h1; exact h1
  have h0 : |d v0| = 0 := by nlinarith [abs_nonneg (d v0)]
  intro v hv
  exact abs_eq_zero.1 (le_antisymm (by linarith [hmax v hv]) (abs_nonneg _))

private lemma opKL_linear_sum_on_U3_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ)
    {v : ℕ} (hv : v ∈ U3 L) :
    opKL γ L f v = ∑ u ∈ Act3 L, f u * opKL γ L (fun w => if w = u then 1 else 0) v := by
  have hdecomp : ∀ x ∈ U3 L,
      opA1Q γ L f x = ∑ u ∈ Act3 L, f u * opA1Q γ L (fun w => if w = u then 1 else 0) x := by
    intro x hx
    have hpa := parentAct3_mem_Act3_b30 hL hx
    rw [Finset.sum_eq_single (parentAct3 L x)]
    · unfold opA1Q; simp; ring
    · intro u _ hne; unfold opA1Q; simp [Ne.symm hne]
    · intro hnot; exact absurd hpa hnot
  unfold opKL
  dsimp only
  have hinner : ∀ n ∈ Finset.range (2 * 3 ^ (L - 1)),
      (∏ j ∈ Finset.range n,
        ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v)))) *
        opA1Q γ L f ((half3 L)^[n] v) =
      ∑ u ∈ Act3 L, f u *
        ((∏ j ∈ Finset.range n,
          ((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) (half3 L ((half3 L)^[j] v)))) *
          opA1Q γ L (fun w => if w = u then 1 else 0) ((half3 L)^[n] v)) := by
    intro n _
    rw [hdecomp _ (half3_iter_mem_U3_b30 (by omega) n v hv), Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum]; ring

private lemma opKL_iter_linear_sum_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) :
    ∀ m : ℕ, 1 ≤ m → ∀ (f : ℕ → ℝ) (v : ℕ), v ∈ U3 L →
      (opKL γ L)^[m] f v = ∑ u ∈ Act3 L, f u * (opKL γ L)^[m] (fun w => if w = u then 1 else 0) v := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ k ih =>
    intro _ f v hv
    cases k with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl, Function.iterate_one]
      exact opKL_linear_sum_on_U3_b30 hL γ f hv
    | succ r =>
      have hk1 : 1 ≤ r + 1 := by omega
      rw [Function.iterate_succ_apply']
      rw [opKL_linear_sum_on_U3_b30 hL γ ((opKL γ L)^[r + 1] f) hv]
      have hsub : ∀ x ∈ Act3 L,
          (opKL γ L)^[r + 1] f x * opKL γ L (fun w => if w = x then 1 else 0) v =
          ∑ u ∈ Act3 L, f u *
            ((opKL γ L)^[r + 1] (fun w => if w = u then 1 else 0) x *
              opKL γ L (fun w => if w = x then 1 else 0) v) := by
        intro x hx
        rw [ih hk1 f x (Finset.mem_filter.1 hx).1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Function.iterate_succ_apply' (opKL γ L) (r + 1)]
      exact (opKL_linear_sum_on_U3_b30 hL γ ((opKL γ L)^[r + 1] (fun w => if w = u then 1 else 0)) hv).symm

private lemma half3_mod_pow_b30 {L m v1 v2 : ℕ} (hm : m ≤ L)
    (hv1 : v1 < 3 ^ L) (hv2 : v2 < 3 ^ L) (hmod : v1 % 3 ^ m = v2 % 3 ^ m) :
    half3 L v1 % 3 ^ m = half3 L v2 % 3 ^ m := by
  have hdvd : 3 ^ m ∣ 3 ^ L := pow_three_dvd_b30 hm
  have h1 : (2 * half3 L v1) % 3 ^ m = v1 % 3 ^ m := by
    have hd1 : (2 * half3 L v1) % 3 ^ L = v1 := dbl3_half3_b30 hv1
    calc (2 * half3 L v1) % 3 ^ m
        = ((2 * half3 L v1) % 3 ^ L) % 3 ^ m := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = v1 % 3 ^ m := by rw [hd1]
  have h2 : (2 * half3 L v2) % 3 ^ m = v2 % 3 ^ m := by
    have hd2 : (2 * half3 L v2) % 3 ^ L = v2 := dbl3_half3_b30 hv2
    calc (2 * half3 L v2) % 3 ^ m
        = ((2 * half3 L v2) % 3 ^ L) % 3 ^ m := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = v2 % 3 ^ m := by rw [hd2]
  have h2eq : (2 * half3 L v1) % 3 ^ m = (2 * half3 L v2) % 3 ^ m := by linarith
  have hcop : Nat.Coprime 2 (3 ^ m) := by
    have hodd := pow_three_odd_b30 m
    exact Nat.Coprime.symm (Nat.coprime_two_right.2 (Nat.odd_iff.2 hodd))
  exact Nat.ModEq.cancel_left_of_coprime hcop.symm h2eq

private lemma parentAct3_mod_pow_b30 {L k w1 w2 : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L)
    (hmod : w1 % 3 ^ (k - 1) = w2 % 3 ^ (k - 1)) :
    parentAct3 L w1 % 3 ^ k = parentAct3 L w2 % 3 ^ k := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b30 hk1
  have hmul : (3 * w1 + 1) % 3 ^ k = (3 * w2 + 1) % 3 ^ k := by
    have h3w : (3 * w1) % 3 ^ k = (3 * w2) % 3 ^ k := by
      rw [h3k, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]
    rw [Nat.add_mod, h3w, ← Nat.add_mod]
  unfold parentAct3
  have hdvd : 3 ^ k ∣ 3 ^ L := pow_three_dvd_b30 hkL
  have harg : ((3 * w1 + 1) % 3 ^ L) % 3 ^ k = ((3 * w2 + 1) % 3 ^ L) % 3 ^ k := by
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, hmul]
  exact half3_mod_pow_b30 hkL (Nat.mod_lt _ (pow_three_pos_b30 L))
    (Nat.mod_lt _ (pow_three_pos_b30 L)) harg

private lemma opR0_rank_one_coalescence_b30 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) (f : ℕ → ℝ) :
    ∀ v ∈ U3 L,
      (opR0 γ L)^[L] f v =
        ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * f u := by
  -- Step 1: Mod-3^k drop invariance!
  have hdrop : ∀ (k : ℕ), 1 ≤ k → k ≤ L → ∀ (g : ℕ → ℝ),
      (∀ u1 ∈ U3 L, ∀ u2 ∈ U3 L, u1 % 3 ^ k = u2 % 3 ^ k → g u1 = g u2) →
      ∀ v1 ∈ U3 L, ∀ v2 ∈ U3 L, v1 % 3 ^ (k - 1) = v2 % 3 ^ (k - 1) →
        opR0 γ L g v1 = opR0 γ L g v2 := by
    intro k hk1 hkL g hg v1 hv1 v2 hv2 hmod
    have hiter : ∀ n : ℕ, ((half3 L)^[n] v1) % 3 ^ (k - 1) = ((half3 L)^[n] v2) % 3 ^ (k - 1) := by
      intro n
      induction n with
      | zero => simpa using hmod
      | succ r ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact half3_mod_pow_b30 (by omega : k - 1 ≤ L)
          (mem_U3_iff_b30.1 (half3_iter_mem_U3_b30 (by omega) r v1 hv1)).1
          (mem_U3_iff_b30.1 (half3_iter_mem_U3_b30 (by omega) r v2 hv2)).1 ih
    unfold opR0; dsimp only; congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hw1 := half3_iter_mem_U3_b30 (by omega) n v1 hv1
    have hw2 := half3_iter_mem_U3_b30 (by omega) n v2 hv2
    exact hg _ (Finset.mem_filter.1 (parentAct3_mem_Act3_b30 hL hw1)).1
      _ (Finset.mem_filter.1 (parentAct3_mem_Act3_b30 hL hw2)).1
      (parentAct3_mod_pow_b30 hk1 hkL (hiter n))
  have hiter_mod : ∀ m : ℕ, m ≤ L →
      ∀ v1 ∈ U3 L, ∀ v2 ∈ U3 L, v1 % 3 ^ (L - m) = v2 % 3 ^ (L - m) →
        (opR0 γ L)^[m] f v1 = (opR0 γ L)^[m] f v2 := by
    intro m
    induction m with
    | zero =>
      intro _ v1 hv1 v2 hv2 hmod
      simp only [Nat.sub_zero, Function.iterate_zero, id_eq] at hmod ⊢
      rw [Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hv1).1, Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hv2).1] at hmod
      rw [hmod]
    | succ r ih =>
      intro hrL v1 hv1 v2 hv2 hmod
      rw [Function.iterate_succ_apply']
      have h1 := hdrop (L - r) (by omega) (by omega) ((opR0 γ L)^[r] f) (ih (by omega)) v1 hv1 v2 hv2
      rw [show L - r - 1 = L - (r + 1) by omega] at h1
      exact h1 hmod
  have hconst : ∀ v1 ∈ U3 L, ∀ v2 ∈ U3 L, (opR0 γ L)^[L] f v1 = (opR0 γ L)^[L] f v2 := by
    intro v1 hv1 v2 hv2
    apply hiter_mod L le_rfl v1 hv1 v2 hv2
    simp [Nat.mod_one]
  -- Step 2: Exact left eigenvector μ_0(u) = 3 * perronZ γ (L - 1) (oddBase3 L u) / |U3 L| on Act3 L!
  set p0 : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hp0 := p0_pos_lt_one_b30 γ
  have hR0_tel : ∀ (g : ℕ → ℝ) (v : ℕ), v ∈ U3 L →
      opR0 γ L g v - p0 * opR0 γ L g (half3 L v) = (1 - p0) * g (parentAct3 L v) := by
    intro g v hv
    set P := 2 * 3 ^ (L - 1)
    have hPpos : 0 < P := by dsimp only [P]; positivity
    have hp0P : p0 ^ P < 1 := pow_lt_one₀ (le_of_lt hp0.1) hp0.2 (by omega)
    have hden_ne : 1 - p0 ^ P ≠ 0 := by linarith
    have hshift :
        (∑ n ∈ Finset.range P, p0 ^ n * g (parentAct3 L ((half3 L)^[n] v))) -
        p0 * (∑ n ∈ Finset.range P, p0 ^ n * g (parentAct3 L ((half3 L)^[n] (half3 L v)))) =
        (1 - p0 ^ P) * g (parentAct3 L v) := by
      cases hP : P with
      | zero => omega
      | succ m =>
        rw [Finset.sum_range_succ', Finset.mul_sum, Finset.sum_range_succ]
        have hmatch : ∀ n ∈ Finset.range m,
            p0 * (p0 ^ n * g (parentAct3 L ((half3 L)^[n] (half3 L v)))) =
            p0 ^ (n + 1) * g (parentAct3 L ((half3 L)^[n + 1] v)) := by
          intro n _; rw [Function.iterate_succ_apply, pow_succ']; ring
        rw [Finset.sum_congr rfl hmatch]
        have hlast : p0 * (p0 ^ m * g (parentAct3 L ((half3 L)^[m] (half3 L v)))) =
            p0 ^ (m + 1) * g (parentAct3 L v) := by
          have hper : (half3 L)^[m + 1] v = v := by
            rw [← hP]; exact half3_iter_period_b30 (by omega) hv
          rw [← Function.iterate_succ_apply (half3 L) m v, hper, pow_succ']; ring
        rw [hlast]
        simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
        ring
    unfold opR0; dsimp only
    change ((1 - p0) / (1 - p0 ^ P)) * (∑ n ∈ Finset.range P, p0 ^ n * g (parentAct3 L ((half3 L)^[n] v))) -
        p0 * (((1 - p0) / (1 - p0 ^ P)) * (∑ n ∈ Finset.range P, p0 ^ n * g (parentAct3 L ((half3 L)^[n] (half3 L v))))) =
        (1 - p0) * g (parentAct3 L v)
    have hcomb : ((1 - p0) / (1 - p0 ^ P)) * (∑ n ∈ Finset.range P, p0 ^ n * g (parentAct3 L ((half3 L)^[n] v))) -
        p0 * (((1 - p0) / (1 - p0 ^ P)) * (∑ n ∈ Finset.range P, p0 ^ n * g (parentAct3 L ((half3 L)^[n] (half3 L v))))) =
        ((1 - p0) / (1 - p0 ^ P)) *
          ((∑ n ∈ Finset.range P, p0 ^ n * g (parentAct3 L ((half3 L)^[n] v))) -
            p0 * (∑ n ∈ Finset.range P, p0 ^ n * g (parentAct3 L ((half3 L)^[n] (half3 L v))))) := by ring
    rw [hcomb, hshift]; field_simp [hden_ne]
  have hmu0_inv : ∀ g : ℕ → ℝ,
      ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * opR0 γ L g u =
      ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * g u := by
    intro g
    have hh := ne_of_gt (h3_pos_b30 γ)
    have hcard := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ L))
    have h1p_ne : 1 - p0 ≠ 0 := by linarith [hp0.2]
    -- Pair piZ with (I - P_0)(R_0 g) = (1 - p0) * (g ∘ parentAct3)
    have hpair : ∑ v ∈ U3 L, piZ γ L v * (opR0 γ L g v - p0 * opR0 γ L g (half3 L v)) =
        (1 - p0) * ∑ v ∈ U3 L, piZ γ L v * g (parentAct3 L v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => by rw [hR0_tel g v hv]; ring
    -- Left side equals (1 - p0) * ∑_{u ∈ Act3 L} mu0(u) * (opR0 g)(u) via perronZ_telescope
    have hlhs : ∑ v ∈ U3 L, piZ γ L v * (opR0 γ L g v - p0 * opR0 γ L g (half3 L v)) =
        (1 - p0) * ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * opR0 γ L g u := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib]
      have hshift_s : ∑ v ∈ U3 L, piZ γ L v * (p0 * opR0 γ L g (half3 L v)) =
          ∑ u ∈ U3 L, (piZ γ L (dbl3 L u) * p0) * opR0 γ L g u := by
        rw [← sum_U3_dbl3_b30 (by omega : 1 ≤ L) (fun v => piZ γ L v * (p0 * opR0 γ L g (half3 L v)))]
        refine Finset.sum_congr rfl fun u hu => by rw [half3_dbl3_b30 (mem_U3_iff_b30.1 hu).1]; ring
      rw [hshift_s, ← Finset.sum_sub_distrib, Finset.mul_sum]
      have htel_u : ∀ u ∈ U3 L,
          piZ γ L u * opR0 γ L g u - piZ γ L (dbl3 L u) * p0 * opR0 γ L g u =
          if u % 9 = 2 ∨ u % 9 = 8 then
            (1 - p0) * ((3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * opR0 γ L g u)
          else 0 := by
        intro u hu
        have ht := perronZ_telescope_b30 hL γ hu
        have h1p := one_sub_p0_b30 γ
        unfold piZ; dsimp only [p0]
        split_ifs with hact
        · simp only [hact, ↓reduceIte] at ht
          have h1 : perronZ γ L u / ((U3 L).card : ℝ) -
              perronZ γ L (dbl3 L u) / ((U3 L).card : ℝ) * ((2 : ℝ) ^ (-γ) / h3 γ) =
              (h3 γ * perronZ γ L u - (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u)) / (h3 γ * ((U3 L).card : ℝ)) := by
            field_simp [hh, hcard]
          have h2 : perronZ γ L u / ((U3 L).card : ℝ) * opR0 γ L g u -
              perronZ γ L (dbl3 L u) / ((U3 L).card : ℝ) * ((2 : ℝ) ^ (-γ) / h3 γ) * opR0 γ L g u =
              (perronZ γ L u / ((U3 L).card : ℝ) -
                perronZ γ L (dbl3 L u) / ((U3 L).card : ℝ) * ((2 : ℝ) ^ (-γ) / h3 γ)) * opR0 γ L g u := by ring
          rw [h2, h1, ht, h1p]; field_simp [hh, hcard]
        · simp only [hact, ↓reduceIte] at ht
          have h1 : perronZ γ L u / ((U3 L).card : ℝ) -
              perronZ γ L (dbl3 L u) / ((U3 L).card : ℝ) * ((2 : ℝ) ^ (-γ) / h3 γ) =
              (h3 γ * perronZ γ L u - (2 : ℝ) ^ (-γ) * perronZ γ L (dbl3 L u)) / (h3 γ * ((U3 L).card : ℝ)) := by
            field_simp [hh, hcard]
          have h2 : perronZ γ L u / ((U3 L).card : ℝ) * opR0 γ L g u -
              perronZ γ L (dbl3 L u) / ((U3 L).card : ℝ) * ((2 : ℝ) ^ (-γ) / h3 γ) * opR0 γ L g u =
              (perronZ γ L u / ((U3 L).card : ℝ) -
                perronZ γ L (dbl3 L u) / ((U3 L).card : ℝ) * ((2 : ℝ) ^ (-γ) / h3 γ)) * opR0 γ L g u := by ring
          rw [h2, h1, ht]; simp
      rw [Finset.sum_congr rfl htel_u, ← Finset.sum_filter]; rfl
    -- Right side equals (1 - p0) * ∑_{u ∈ Act3 L} mu0(u) * g(u) via sum_U3_by_parentAct3
    have hrhs : ∑ v ∈ U3 L, piZ γ L v * g (parentAct3 L v) =
        ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * g u := by
      rw [sum_U3_by_parentAct3_b30 hL]
      refine Finset.sum_congr rfl fun u hu => ?_
      have ht : ∀ j ∈ Finset.range 3,
          piZ γ L (oddLift3 L u j) * g (parentAct3 L (oddLift3 L u j)) =
          piZ γ L (oddLift3 L u j) * g u := fun j _ => by rw [parentAct3_oddLift3_b30 hL hu]
      rw [Finset.sum_congr rfl ht, ← Finset.sum_mul]
      congr 1
      unfold piZ; rw [← Finset.sum_div]
      have hob := oddBase3_mem_U3_b30 hL hu
      have hc := perronZ_coarseProj_b30 hL γ hob
      unfold coarseProj at hc; rw [Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hob).1] at hc
      unfold oddLift3; congr 1; linarith
    rw [hlhs, hrhs] at hpair
    exact mul_left_cancel₀ h1p_ne hpair
  have hmu0_iter : ∀ m : ℕ,
      ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * (opR0 γ L)^[m] f u =
      ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * f u := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hmu0_inv, ih]
  have hmu0_sum1 : ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) = 1 := by
    rw [sum_Act3_oddBase3_b30 hL (fun w => 3 * perronZ γ (L - 1) w / ((U3 L).card : ℝ)),
      card_U3_succ_b30 hL]
    have hrew : ∀ w ∈ U3 (L - 1),
        3 * perronZ γ (L - 1) w / (3 * ((U3 (L - 1)).card : ℝ)) =
        (1 / ((U3 (L - 1)).card : ℝ)) * perronZ γ (L - 1) w := by
      intro w _; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    exact perronZ_mean_one_b30 (by omega : 1 ≤ L - 1) γ
  intro v hv
  have hL_eq := hmu0_iter L
  have hconst_sum :
      ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * (opR0 γ L)^[L] f u =
      (opR0 γ L)^[L] f v := by
    have ht : ∀ u ∈ Act3 L,
        (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * (opR0 γ L)^[L] f u =
        (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * (opR0 γ L)^[L] f v := by
      intro u hu; rw [hconst u (Finset.mem_filter.1 hu).1 v hv]
    rw [Finset.sum_congr rfl ht, ← Finset.sum_mul, hmu0_sum1, one_mul]
  linarith

/-- **Theorem 5 (`[LW3]` + `[LX3]` `μ_z` — Exact Time-Reversal `Q_L = A_0 + A_1` Factorization,
Unconditional Harnack Contraction `‖A_0‖_∞ < 937/1000`, `K_L := (I - A_0)^{-1} A_1`, Exact Left
Eigenvector `μ_z = π_z · p_{act, B}`, Non-Circular `K_L^m` Bound, & Exact `L`-Step Rank-`1`
Coalescence of `R_0`)**:
1. **Exact `4`-Line Time-Reversal / Feynman–Kac Factorization (`∀ L ≥ 2, ∀ γ : ℝ, ∀ f`)**:
   - `∀ v ∈ U_3(L), pbKernelTrans γ L (piZ · f) v / piZ γ L v = opQL γ L f v`,
   - Exact left eigenvector: `∑_{v ∈ U_3(L)} piZ γ L v * opQL γ L f v = ∑_{u ∈ U_3(L)} piZ γ L u * f u`,
   - Stationary Radon–Nikodym fixed point: `pbKernelTrans γ L π_B = π_B → opQL γ L (π_B / piZ) = π_B / piZ`.
2. **Unconditional `5`-Line Harnack Contraction (`∀ L ≥ 2, ∀ γ ∈ [0, 1], ∀ v ∈ U_3(L)`)**:
   - `1 ≤ exp(d_B(v)) ≤ (343 / 176)^{1/3}`,
   - `0 < (A_0 1)(v) ≤ (3 / 4) · (343 / 176)^{1/3} < 937 / 1000 < 1`,
   - `0 < (Q_L 1)(v) ≤ (9 / 4) · (343 / 176)^{1/3} < 282 / 100`.
3. **Unconditional `K_L = (I - A_0)^{-1} A_1`, Exact Left Eigenvector `μ_z = π_z · p_{act, B}`, &
   Non-Circular `K_L^m` Upper Bound on `r_L = π_B / π_z` (`∀ L ≥ 2, ∀ γ ∈ [0, 1]`)**:
   - Exact resolvent: `opKL γ L f v - opA0Q γ L (opKL γ L f) v = opA1Q γ L f v`,
   - Exact left eigenvector `μ_z`: `∑_{v ∈ Act3 L} (piZ v · pActB v) · opKL f v = ∑_{u ∈ Act3 L} (piZ u · pActB u) · f u`,
   - Exact `K_L^m` fixed point (`opQL r = r → (opKL)^[m] r = r`) and BOTH non-circular upper bounds
     (`π_B v / piZ v ≤ M · ∑_{Act} π_B ≤ M` AND tighter `π_B v / piZ v ≤ M · ∑_{Act} π_B · pActB ≤ M`)!
4. **Exact `L`-Step Rank-`1` Coalescence of Unperturbed `R_0` (`∀ L ≥ 2, ∀ γ : ℝ, ∀ f, ∀ v ∈ U_3(L)`)**:
   `(opR0 γ L)^[L] f v = ∑_{u ∈ Act3 L} (3 · perronZ γ (L - 1) (oddBase3 L u) / |U_3(L)|) · f u`! -/
theorem exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence :
    (∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L →
      (∀ v ∈ U3 L, pbKernelTrans γ L (fun u => piZ γ L u * f u) v / piZ γ L v = opQL γ L f v) ∧
      (∑ v ∈ U3 L, piZ γ L v * opQL γ L f v = ∑ u ∈ U3 L, piZ γ L u * f u) ∧
      (∀ πB : ℕ → ℝ, (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
        ∀ v ∈ U3 L, opQL γ L (fun u => πB u / piZ γ L u) v = πB v / piZ γ L v)) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 → ∀ v ∈ U3 L,
      1 ≤ Real.exp (pbDefect L γ (perronZ γ L) v) ∧
      Real.exp (pbDefect L γ (perronZ γ L) v) ≤ (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) ∧
      0 < opA0Q γ L (fun _ => 1) v ∧
      opA0Q γ L (fun _ => 1) v ≤ (3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) ∧
      (3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 937 / 1000 ∧
      0 < opQL γ L (fun _ => 1) v ∧
      opQL γ L (fun _ => 1) v ≤ (9 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) ∧
      (9 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 282 / 100) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ (f : ℕ → ℝ) (v : ℕ), v ∈ U3 L →
        opKL γ L f v - opA0Q γ L (opKL γ L f) v = opA1Q γ L f v) ∧
      (∀ f : ℕ → ℝ,
        ∑ v ∈ Act3 L, (piZ γ L v * pActB γ L v) * opKL γ L f v =
          ∑ u ∈ Act3 L, (piZ γ L u * pActB γ L u) * f u) ∧
      (∀ (πB : ℕ → ℝ), (∀ u ∈ U3 L, 0 ≤ πB u) → (∑ u ∈ U3 L, πB u = 1) →
        (∀ v ∈ U3 L, pbKernelTrans γ L πB v = πB v) →
        (∀ (m : ℕ) (v : ℕ), v ∈ U3 L →
          (opKL γ L)^[m] (fun u => πB u / piZ γ L u) v = πB v / piZ γ L v) ∧
        (∀ (m : ℕ) (v : ℕ) (M : ℝ), 1 ≤ m → v ∈ U3 L → 0 ≤ M →
          (∀ u ∈ Act3 L, (opKL γ L)^[m] (fun w => if w = u then 1 else 0) v ≤ M * piZ γ L u) →
          πB v / piZ γ L v ≤ M * (∑ u ∈ Act3 L, πB u) ∧ M * (∑ u ∈ Act3 L, πB u) ≤ M) ∧
        (∀ (m : ℕ) (v : ℕ) (M : ℝ), 1 ≤ m → v ∈ U3 L → 0 ≤ M →
          (∀ u ∈ Act3 L, (opKL γ L)^[m] (fun w => if w = u then 1 else 0) v ≤ M * (piZ γ L u * pActB γ L u)) →
          πB v / piZ γ L v ≤ M * (∑ u ∈ Act3 L, πB u * pActB γ L u) ∧
          M * (∑ u ∈ Act3 L, πB u * pActB γ L u) ≤ M))) ∧
    (∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ) (v : ℕ), 2 ≤ L → v ∈ U3 L →
      (opR0 γ L)^[L] f v =
        ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * f u) := by
  have hleft_QL : ∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L →
      ∑ v ∈ U3 L, piZ γ L v * opQL γ L f v = ∑ u ∈ U3 L, piZ γ L u * f u := by
    intro L γ f hL
    have hcard_pos := card_U3_pos_b30 (by omega : 1 ≤ L)
    have ht : ∀ v ∈ U3 L, piZ γ L v * opQL γ L f v = pbKernelTrans γ L (fun u => piZ γ L u * f u) v := by
      intro v hv
      have hpiv := ne_of_gt (div_pos (perronZ_pos_b30 (by omega : 1 ≤ L) γ hv) hcard_pos)
      rw [← time_reversal_QL_identity_b30 hL γ f hv]
      exact mul_div_cancel₀ _ hpiv
    rw [Finset.sum_congr rfl ht]
    have hadj := pbKernel_adjoint_b30 hL γ (fun u => piZ γ L u * f u) (fun _ => 1)
    simp only [mul_one] at hadj
    rw [← hadj]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hpb1 : pbKernelOp L γ (perronZ γ L) (fun _ => 1) u = 1 := by
      unfold pbKernelOp
      have htot : pbDoubleWeight L γ (perronZ γ L) u + pbActWeight L γ (perronZ γ L) u =
          bellmanOp L γ geomMean3 (perronZ γ L) u := rfl
      have htot_ne := ne_of_gt (pDblB_pActB_spec_b30 hL γ hu).1
      dsimp only
      split_ifs with hact
      · rw [htot]; field_simp [htot_ne]; linarith
      · have hB0 : pbActWeight L γ (perronZ γ L) u = 0 := by unfold pbActWeight; simp only [hact, ↓reduceIte]
        have hdb_pos : 0 < pbDoubleWeight L γ (perronZ γ L) u :=
          mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
            (perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_dbl3_b30 (by omega) hu))
        rw [add_zero, hB0, add_zero, mul_one, div_self (ne_of_gt hdb_pos)]
    rw [hpb1, mul_one]
  refine ⟨?_, ?_, ?_, fun L γ f v hL hv => opR0_rank_one_coalescence_b30 hL γ f v hv⟩
  · intro L γ f hL
    refine ⟨fun v hv => time_reversal_QL_identity_b30 hL γ f hv, hleft_QL L γ f hL, ?_⟩
    intro πB hstat v hv
    have hcard_pos := card_U3_pos_b30 (by omega : 1 ≤ L)
    have hfn : ∀ u ∈ U3 L, piZ γ L u * (πB u / piZ γ L u) = πB u := fun u hu =>
      mul_div_cancel₀ _ (ne_of_gt (div_pos (perronZ_pos_b30 (by omega) γ hu) hcard_pos))
    have htr : pbKernelTrans γ L (fun u => piZ γ L u * (πB u / piZ γ L u)) v = pbKernelTrans γ L πB v := by
      unfold pbKernelTrans; dsimp only
      rw [hfn _ (mem_U3_half3_b30 (by omega) hv),
        hfn _ (Finset.mem_filter.1 (parentAct3_mem_Act3_b30 hL hv)).1]
    rw [← time_reversal_QL_identity_b30 hL γ (fun u => πB u / piZ γ L u) hv, htr, hstat v hv]
  · intro L γ hL hγ0 hγ1 v hv
    have hed_v := exp_pbDefect_harnack_bounds_b30 hL hγ1 hv
    have hed_h := exp_pbDefect_harnack_bounds_b30 hL hγ1 (mem_U3_half3_b30 (by omega) hv)
    have hed_p := exp_pbDefect_harnack_bounds_b30 hL hγ1 (Finset.mem_filter.1 (parentAct3_mem_Act3_b30 hL hv)).1
    have hp0 := p0_bounds_unit_b30 hγ0 hγ1
    have hA0_pos : 0 < opA0Q γ L (fun _ => 1) v := by
      unfold opA0Q; rw [mul_one]; exact mul_pos (by linarith) (Real.exp_pos _)
    have hA0_le : opA0Q γ L (fun _ => 1) v ≤ (3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
      unfold opA0Q; rw [mul_one]
      exact mul_le_mul hp0.2 hed_h.2 (by linarith) (by norm_num)
    have hA0_num : (3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 937 / 1000 := by
      have hcub : ((3 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (937 / 1000 : ℝ) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast ((343 / 176 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hge
      linarith [pow_le_pow_left₀ (by norm_num) (not_lt.1 hge) 3]
    have hQ1_num : (9 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) < 282 / 100 := by
      have hcub : ((9 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (282 / 100 : ℝ) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast ((343 / 176 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
      by_contra hge
      linarith [pow_le_pow_left₀ (by norm_num) (not_lt.1 hge) 3]
    have hvm := mem_U3_mod_pred_b30 hL hv
    have h0 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 0 hL hvm (by omega))
    have h1 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 1 hL hvm (by omega))
    have h2 := perronZ_pos_b30 (by omega : 1 ≤ L) γ (mem_U3_fiber_lift_b30 2 hL hvm (by omega))
    have hGM_pos : 0 < geomMean3 (perronZ γ L (v % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)))
        (perronZ γ L (v % 3 ^ (L - 1) + 1 * 3 ^ (L - 1)))
        (perronZ γ L (v % 3 ^ (L - 1) + 2 * 3 ^ (L - 1))) := by
      unfold geomMean3; exact Real.rpow_pos_of_pos (mul_pos (mul_pos h0 h1) h2) _
    have hA1_pos : 0 < opA1Q γ L (fun _ => 1) v := by
      unfold opA1Q; rw [mul_one]
      exact mul_pos (mul_pos (div_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith [h3_pos_b30 γ]))
        (div_pos hGM_pos (perronZ_pos_b30 (by omega) γ hv))) (Real.exp_pos _)
    have hGM_le_AM : geomMean3 (perronZ γ L (v % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)))
        (perronZ γ L (v % 3 ^ (L - 1) + 1 * 3 ^ (L - 1)))
        (perronZ γ L (v % 3 ^ (L - 1) + 2 * 3 ^ (L - 1))) ≤ perronZ γ (L - 1) (v % 3 ^ (L - 1)) := by
      have hle := geomMean3_le_arithMean3_b30 h0 h1 h2
      have hc := perronZ_coarseProj_b30 hL γ hvm
      unfold coarseProj at hc
      rw [Nat.mod_eq_of_lt (mem_U3_iff_b30.1 hvm).1, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hc
      unfold arithMean3 at hle; linarith
    have hinv_rat : perronZ γ (L - 1) (v % 3 ^ (L - 1)) / perronZ γ L v ≤ 7 / 2 := by
      have hlo := (universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.1 γ L hγ1 hL v hv).1
      unfold fiberRatio at hlo
      have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 / 7) hlo
      have hl : 1 / (perronZ γ L v / perronZ γ (L - 1) (v % 3 ^ (L - 1))) =
          perronZ γ (L - 1) (v % 3 ^ (L - 1)) / perronZ γ L v := by
        field_simp [ne_of_gt (perronZ_pos_b30 (by omega) γ hv), ne_of_gt (perronZ_pos_b30 (by omega) γ hvm)]
      linarith
    have hA1_le : opA1Q γ L (fun _ => 1) v ≤
        (1 - (2 : ℝ) ^ (-γ) / h3 γ) * (7 / 2 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
      unfold opA1Q; rw [mul_one, ← one_sub_p0_b30 γ]
      have h1 : geomMean3 (perronZ γ L (v % 3 ^ (L - 1) + 0 * 3 ^ (L - 1)))
          (perronZ γ L (v % 3 ^ (L - 1) + 1 * 3 ^ (L - 1)))
          (perronZ γ L (v % 3 ^ (L - 1) + 2 * 3 ^ (L - 1))) / perronZ γ L v ≤ 7 / 2 :=
        le_trans (div_le_div_of_nonneg_right hGM_le_AM (le_of_lt (perronZ_pos_b30 (by omega) γ hv))) hinv_rat
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith [hp0.2] : 0 ≤ 1 - (2 : ℝ) ^ (-γ) / h3 γ)
      exact mul_le_mul h2 hed_p.2 (by linarith) (mul_nonneg (by linarith [hp0.2]) (by norm_num))
    have hQ1_le : opQL γ L (fun _ => 1) v ≤ (9 / 4 : ℝ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
      unfold opQL
      have hA0_p : opA0Q γ L (fun _ => 1) v ≤ ((2 : ℝ) ^ (-γ) / h3 γ) * (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := by
        unfold opA0Q; rw [mul_one]
        exact mul_le_mul_of_nonneg_left hed_h.2 (by linarith)
      have hrp_nn : 0 ≤ (343 / 176 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
      nlinarith [hp0.1]
    exact ⟨hed_v.1, hed_v.2, hA0_pos, hA0_le, hA0_num, add_pos hA0_pos hA1_pos, hQ1_le, hQ1_num⟩
  · intro L γ hL hγ0 hγ1
    have htel : ∀ (f : ℕ → ℝ) (v : ℕ), v ∈ U3 L →
        opKL γ L f v - opA0Q γ L (opKL γ L f) v = opA1Q γ L f v :=
      fun f v hv => opKL_telescope_b30 hL hγ0 hγ1 f hv
    -- Exact left eigenvector μ_z = piZ * pActB on Act3 L!
    have hmuZ_eq : ∀ u ∈ U3 L,
        piZ γ L u - piZ γ L (dbl3 L u) *
          (((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) u)) =
        piZ γ L u * pActB γ L u := by
      intro u hu
      have hcard := ne_of_gt (card_U3_pos_b30 (by omega : 1 ≤ L))
      have hh := ne_of_gt (h3_pos_b30 γ)
      have htot := ne_of_gt (pDblB_pActB_spec_b30 hL γ hu).1
      rw [exp_pbDefect_eq_b30 hL γ hu]
      have hsum1 := (pDblB_pActB_spec_b30 hL γ hu).2.2.2.1
      have hdbl_term : piZ γ L (dbl3 L u) *
          (((2 : ℝ) ^ (-γ) / h3 γ) * (h3 γ * perronZ γ L u / bellmanOp L γ geomMean3 (perronZ γ L) u)) =
          piZ γ L u * pDblB γ L u := by
        unfold piZ pDblB pbDoubleWeight
        field_simp [hcard, hh, htot]
      rw [hdbl_term,
        show piZ γ L u - piZ γ L u * pDblB γ L u = piZ γ L u * (1 - pDblB γ L u) by ring,
        show 1 - pDblB γ L u = pActB γ L u by linarith]
    have hmuZ_inv : ∀ f : ℕ → ℝ,
        ∑ v ∈ Act3 L, (piZ γ L v * pActB γ L v) * opKL γ L f v =
        ∑ u ∈ Act3 L, (piZ γ L u * pActB γ L u) * f u := by
      intro f
      -- For any g : ℕ → ℝ, ∑_{v ∈ U3 L} piZ v * (g v - opA0Q g v) = ∑_{u ∈ Act3 L} (piZ u * pActB u) * g u!
      have hIA0 : ∀ g : ℕ → ℝ,
          ∑ v ∈ U3 L, piZ γ L v * (g v - opA0Q γ L g v) =
          ∑ u ∈ Act3 L, (piZ γ L u * pActB γ L u) * g u := by
        intro g
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
        have hshift : ∑ v ∈ U3 L, piZ γ L v * opA0Q γ L g v =
            ∑ u ∈ U3 L, piZ γ L (dbl3 L u) *
              (((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) u)) * g u := by
          rw [← sum_U3_dbl3_b30 (by omega : 1 ≤ L) (fun v => piZ γ L v * opA0Q γ L g v)]
          refine Finset.sum_congr rfl fun u hu => ?_
          unfold opA0Q; rw [half3_dbl3_b30 (mem_U3_iff_b30.1 hu).1]; ring
        rw [hshift, ← Finset.sum_sub_distrib]
        have ht : ∀ u ∈ U3 L,
            piZ γ L u * g u - piZ γ L (dbl3 L u) *
              (((2 : ℝ) ^ (-γ) / h3 γ) * Real.exp (pbDefect L γ (perronZ γ L) u)) * g u =
            (piZ γ L u * pActB γ L u) * g u := fun u hu => by rw [← hmuZ_eq u hu]; ring
        rw [Finset.sum_congr rfl ht]
        have hsplit := (Finset.sum_filter_add_sum_filter_not (s := U3 L)
          (p := fun u => u % 9 = 2 ∨ u % 9 = 8)
          (f := fun u => (piZ γ L u * pActB γ L u) * g u)).symm
        rw [hsplit]
        have h0 : ∑ u ∈ (U3 L).filter (fun u => ¬ (u % 9 = 2 ∨ u % 9 = 8)),
            (piZ γ L u * pActB γ L u) * g u = 0 :=
          Finset.sum_eq_zero fun u hu => by
            have hu' := Finset.mem_filter.1 hu
            have hB0 : pActB γ L u = 0 := by unfold pActB pbActWeight; simp only [hu'.2, ↓reduceIte, zero_div]
            rw [hB0]; ring
        rw [h0, add_zero]; rfl
      rw [← hIA0 (opKL γ L f), ← hIA0 f]
      have hstep : ∑ v ∈ U3 L, piZ γ L v * (opKL γ L f v - opA0Q γ L (opKL γ L f) v) =
          ∑ v ∈ U3 L, piZ γ L v * opA1Q γ L f v :=
        Finset.sum_congr rfl fun v hv => by rw [htel f v hv]
      rw [hstep]
      have hQL := hleft_QL L γ f hL
      have hQsplit : ∑ v ∈ U3 L, piZ γ L v * opQL γ L f v =
          (∑ v ∈ U3 L, piZ γ L v * opA0Q γ L f v) + ∑ v ∈ U3 L, piZ γ L v * opA1Q γ L f v := by
        unfold opQL; simp_rw [mul_add]; rw [Finset.sum_add_distrib]
      have hsub : ∑ v ∈ U3 L, piZ γ L v * (f v - opA0Q γ L f v) =
          (∑ v ∈ U3 L, piZ γ L v * f v) - ∑ v ∈ U3 L, piZ γ L v * opA0Q γ L f v := by
        simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]
      linarith
    refine ⟨htel, hmuZ_inv, ?_⟩
    intro πB hπB_nn hπB_sum hπB_stat
    set rL : ℕ → ℝ := fun u => πB u / piZ γ L u
    have hcard_pos := card_U3_pos_b30 (by omega : 1 ≤ L)
    have hKL_fix1 : ∀ v ∈ U3 L, opKL γ L rL v = rL v := by
      have hQL_fix : ∀ v ∈ U3 L, opQL γ L rL v = rL v := by
        intro v hv
        have hfn : ∀ u ∈ U3 L, piZ γ L u * rL u = πB u := fun u hu =>
          mul_div_cancel₀ _ (ne_of_gt (div_pos (perronZ_pos_b30 (by omega) γ hu) hcard_pos))
        have htr : pbKernelTrans γ L (fun u => piZ γ L u * rL u) v = pbKernelTrans γ L πB v := by
          unfold pbKernelTrans; dsimp only
          rw [hfn _ (mem_U3_half3_b30 (by omega) hv),
            hfn _ (Finset.mem_filter.1 (parentAct3_mem_Act3_b30 hL hv)).1]
        rw [← time_reversal_QL_identity_b30 hL γ rL hv, htr, hπB_stat v hv]
      have hd : ∀ v ∈ U3 L, (opKL γ L rL v - rL v) - opA0Q γ L (fun w => opKL γ L rL w - rL w) v = 0 := by
        intro v hv
        have h1 := htel rL v hv
        have h2 := hQL_fix v hv
        unfold opQL at h2
        unfold opA0Q at h1 h2 ⊢
        linarith
      intro v hv
      exact sub_eq_zero.1 (opA0Q_homog_zero_b30 hL hγ0 hγ1 hd v hv)
    have hKL_fix_m : ∀ (m : ℕ) (v : ℕ), v ∈ U3 L → (opKL γ L)^[m] rL v = rL v := by
      intro m
      induction m with
      | zero => intro v _; simp
      | succ k ih =>
        intro v hv
        rw [Function.iterate_succ_apply']
        have hagree : opKL γ L ((opKL γ L)^[k] rL) v = opKL γ L rL v := by
          rw [opKL_linear_sum_on_U3_b30 hL γ ((opKL γ L)^[k] rL) hv,
            opKL_linear_sum_on_U3_b30 hL γ rL hv]
          exact Finset.sum_congr rfl fun u hu => by rw [ih u (Finset.mem_filter.1 hu).1]
        rw [hagree, hKL_fix1 v hv]
    have hact_le1 : ∑ u ∈ Act3 L, πB u ≤ 1 := by
      rw [← hπB_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun u hu _ => hπB_nn u hu)
    refine ⟨hKL_fix_m, ?_, ?_⟩
    · intro m v M hm hv hM hK_le
      have hfix := hKL_fix_m m v hv
      rw [opKL_iter_linear_sum_b30 hL γ m hm rL v hv] at hfix
      have hbound : rL v ≤ M * ∑ u ∈ Act3 L, πB u := by
        rw [← hfix, Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        have huU := (Finset.mem_filter.1 hu).1
        have hpi_pos : 0 < piZ γ L u := div_pos (perronZ_pos_b30 (by omega) γ huU) hcard_pos
        have hr_nn : 0 ≤ rL u := div_nonneg (hπB_nn u huU) (le_of_lt hpi_pos)
        have hmul := mul_le_mul_of_nonneg_left (hK_le u hu) hr_nn
        have hcancel : rL u * (M * piZ γ L u) = M * πB u := by
          dsimp only [rL]; field_simp [ne_of_gt hpi_pos]
        linarith
      exact ⟨hbound, by nlinarith⟩
    · intro m v M hm hv hM hK_le
      have hfix := hKL_fix_m m v hv
      rw [opKL_iter_linear_sum_b30 hL γ m hm rL v hv] at hfix
      have hbound : rL v ≤ M * ∑ u ∈ Act3 L, πB u * pActB γ L u := by
        rw [← hfix, Finset.mul_sum]
        refine Finset.sum_le_sum fun u hu => ?_
        have huU := (Finset.mem_filter.1 hu).1
        have hpi_pos : 0 < piZ γ L u := div_pos (perronZ_pos_b30 (by omega) γ huU) hcard_pos
        have hr_nn : 0 ≤ rL u := div_nonneg (hπB_nn u huU) (le_of_lt hpi_pos)
        have hmul := mul_le_mul_of_nonneg_left (hK_le u hu) hr_nn
        have hcancel : rL u * (M * (piZ γ L u * pActB γ L u)) = M * (πB u * pActB γ L u) := by
          dsimp only [rL]; field_simp [ne_of_gt hpi_pos]
        linarith
      have hsum_le : ∑ u ∈ Act3 L, πB u * pActB γ L u ≤ ∑ u ∈ Act3 L, πB u := by
        refine Finset.sum_le_sum fun u hu => ?_
        have huU := (Finset.mem_filter.1 hu).1
        have hspec := pDblB_pActB_spec_b30 hL γ huU
        have hpB_le1 : pActB γ L u ≤ 1 := by linarith [hspec.2.1, hspec.2.2.2.1]
        nlinarith [hπB_nn u huU]
      exact ⟨hbound, by nlinarith⟩

/-! ============================================================================================
    §6. Capstone Master Theorem
    ============================================================================================ -/

/-- **Theorem 6 (Capstone Master — `[LT3]` + `[LU3]` + `[LV3]` + `[LW3]` + `[LX3]` `μ_z`)**:
Unifies all five pure-theory, zero-table Pillar 3 milestones into one theorem:
1. Unconditional all-`γ` Harnack fiber monotonicity & universal `[2/7, 11/7]` envelope (`∀ γ ≤ 1, L ≥ 2`).
2. Exact `z_L`-cancelled `χ²`, telescoping Harnack-Shannon master sum, & end-to-end zero-table
   conditional analytic knockout bridge via Stage 618 (`H(z_N) = o(N)` + Lemma (B) ⇒ `kappaQ → +∞`).
3. Formal Barrier `#44` (`⟨π_z, G_z⟩ = log h_3 + c · D_L > log h_3`) & `2`-line Pinsker residual bound.
4. Exact `2`-term `W_{L-1}` Poisson decomposition (`-⟨δ_L, φ⟩ = T_fib + T_coarse`) & Formal Barrier `#45`.
5. Exact time-reversal `Q_L = A_0 + A_1` factorization, unconditional Harnack contraction
   `‖A_0‖_∞ < 937/1000`, `K_L := (I - A_0)^{-1} A_1`, exact left eigenvector `μ_z = π_z · p_{act, B}`,
   non-circular `K_L^m` bounds, & exact `L`-step Rank-`1` coalescence of `R_0`! -/
theorem universal_all_gamma_harnack_shannon_pinsker_barriers4445_and_QL_master :
    (∀ (γ : ℝ) (L : ℕ), γ ≤ 1 → 2 ≤ L → ∀ u ∈ U3 L,
      (2 / 7 : ℝ) ≤ fiberRatio γ L u ∧ fiberRatio γ L u ≤ 11 / 7) ∧
    (∀ (N : ℕ) (γ : ℝ), 2 ≤ N →
      ∑ L ∈ Finset.Icc 2 N, (∑ u ∈ U3 L, piZ γ L u * pbDefect L γ (perronZ γ L) u) ≤
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ * harnackMin γ 2) * shannonH γ N ∧
      shannonH γ N ≤ Real.log (l2SqU3 N (perronZ γ N))) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L →
      ∑ u ∈ U3 L, piZ γ L u * ruelleDualGz γ L u =
        Real.log (h3 γ) + ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * fwdKL γ L ∧
      (1 / 2 : ℝ) * ∑ v ∈ U3 L, |pbKernelTrans γ L (piZ γ L) v - piZ γ L v| ≤
        ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) * (fwdKL γ L / harnackMin γ 2 + Real.sqrt (fwdKL γ L / 2))) ∧
    (∀ (L : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ L →
      (∀ v ∈ U3 (L - 1), coarseProj L f v = 0) →
      ∀ u ∈ U3 L, pbKernelOp L γ (perronZ γ L) f u = pDblB γ L u * f (dbl3 L u)) ∧
    (∀ (L : ℕ) (γ : ℝ), 2 ≤ L → 0 ≤ γ → γ ≤ 1 →
      (∀ v ∈ U3 L, opA0Q γ L (fun _ => 1) v < 937 / 1000 ∧ opQL γ L (fun _ => 1) v < 282 / 100) ∧
      (∀ f : ℕ → ℝ, ∑ v ∈ Act3 L, (piZ γ L v * pActB γ L v) * opKL γ L f v =
        ∑ u ∈ Act3 L, (piZ γ L u * pActB γ L u) * f u) ∧
      (∀ (f : ℕ → ℝ) (v : ℕ), v ∈ U3 L →
        (opR0 γ L)^[L] f v =
          ∑ u ∈ Act3 L, (3 * perronZ γ (L - 1) (oddBase3 L u) / ((U3 L).card : ℝ)) * f u)) := by
  refine ⟨universal_all_gamma_harnack_fiber_monotonicity_and_exact_two_sevenths_eleven_sevenths_envelope.2.2.1,
    ?_, ?_, ?_, ?_⟩
  · intro N γ hN
    have h := exact_chi_squared_shannon_entropy_master_sum_and_zero_table_lemmaA_knockout_bridge.2.2.1 N γ hN
    exact ⟨h.2.2.1, h.2.1⟩
  · intro L γ hL
    exact ⟨(formal_barrier_44_ruelle_tilt_excess_and_pinsker_one_step_residual_bound.1 L γ hL).1,
      (formal_barrier_44_ruelle_tilt_excess_and_pinsker_one_step_residual_bound.2.2 L γ hL).2⟩
  · intro L γ f hL hf u hu
    exact (exact_two_term_wavelet_poisson_decomposition_and_formal_barrier_45.2.2.2 L γ hL).1 f hf u hu
  · intro L γ hL hγ0 hγ1
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      have h := exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.1 L γ hL hγ0 hγ1 v hv
      exact ⟨lt_of_le_of_lt h.2.2.2.1 h.2.2.2.2.1, lt_of_le_of_lt h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2⟩
    · exact (exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.1 L γ hL hγ0 hγ1).2.1
    · intro f v hv
      exact exact_time_reversal_QL_factorization_unconditional_harnack_contraction_KL_and_rank_one_coalescence.2.2.2 L γ f v hL hv

end UniversalAllGammaHarnackShannonMasterSumPinskerBarriers4445AndTimeReversalQL

end
