module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Collatz.WallOneThreeFiberSliceContractionTwoStepConjugationBlockHadamardAndTwoStepIsometry

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 9 — Exact Positive Displaced-Collision Identity (`shellL2(n) = 2 ∑_{d ≥ 1} 4^{-d} A_d(n+1)`, ZERO Minus Signs!), Exact Dual Affine Random Walk on `Aff(ℤ_3)`, `6`-Line `2`-Adic Invariant Trap `Ω_{≥1}` & Universal Zero Displaced-`ℚ`-Collision Theorem vs `SHIFT` Step-`2` Shattering, & All-`m ≥ 1` / All-`p ∈ (0, 1)` Dual-Walk MAX-Bellman Barrier #12 (`[JF1]` + `[JG1A–B]` + `[JH1A–B]`)

Pure deep Wall-1 `3`-adic & `2`-adic harmonic-analysis, random-walk, and barrier theory (ZERO prime tables,
ZERO `4ℤ` witness ladders):

1. **§1 `[JF1]` Exact Positive Displaced-Collision Identity (`ZERO` Minus Signs, `ZERO` Fourier Cancellation!)**:
   - Unifies all `v_min ≥ 0` Syracuse measures `vMinSyrMeasureP v_min p N` (`v_min = 0`: `SHIFT`, `v_min = 1`: `TRUE`,
     `v_min = 2`: `V ≥ 2`) and defines the non-negative displaced `T_4^d`-collision correlation
     `displacedCorrA v_min p N d = 3^N ∑_u μ_N(u) μ_N(T_4^d u) ≥ 0`.
   - **`exact_positive_displaced_collision_identity`**: Proves for EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, and EVERY `N : ℕ`:
     * Exact finite-periodic identity AND exact `HasSum` series identity:
       `HasSum (fun d => 2 * Λ(3, p) * (1 - p)^(2(d+1)) * A_{d+1}(N)) (vMinShellL2P v_min p N - (Λ(3, p) - 1) * vMinSyrL2P v_min p N)`,
     * **Critical Collatz `p = 1/2` (`Λ = 1`)**: the `E[h_N^2]` term VANISHES IDENTICALLY, giving
       **`HasSum (fun d => 2 * (1/4)^(d+1) * displacedCorrA 1 (1/2) (n+1) (d+1)) (shellL2 n)`** AND
       **`shellL2 n = ∑' d : ℕ, 2 * (1/4)^(d+1) * displacedCorrA 1 (1/2) (n+1) (d+1)`** (`ZERO` minus signs!),
     * **Exact `1`-line origin of `10 / 21`**: `displacedCorrA 1 (1/2) 1 d = if d % 3 = 0 then 5/3 else 2/3` ⇒ `shellL2 0 = 10 / 21`!
   - `displacedCorrA_telescoping`: Exact shell telescoping `E[δ_b(u) δ_b(T_4^d u)] = A_d(b + 1) - A_d(b)` for ALL `v_min, p, b, d`!
   - `displacedCorrA_one_step_pairings`: Exact `1`-step resolvent pairings `A_1(N + 1) = 3 p^2 (1 - p) E[F_N(u) F_N(map u)]`
     separating `TRUE` (`2u + 1`), `SHIFT` (`8u + 3`), and `V ≥ 2` (`8u + 5`)!

2. **§2 `[JG1A]` Exact Dual Affine Random Walk Recursion on `Aff(ℤ_3)`**:
   - Defines `affineCorrB v_min p N α β = 3^N ∑_u μ_N(u) μ_N(α u + β)` (`displacedCorrA = affineCorrB (4^d) (T_4^d 0)`
     and `vMinSyrL2P = affineCorrB 1 0`).
   - **`exact_dual_affine_walk_recursion`**: Proves the exact untruncated dual affine random walk identity
     `affineCorrB v_min p (N + 1) α β = 3 ∑_{j, j' < 2·3^N : valid} w_N(j) w_N(j') * affineCorrB v_min p N α' β'`
     for EVERY `v_min : ℕ`, `p ∈ (0, 1)`, `N : ℕ`, `α ∈ (ℤ/3^(N+1) ℤ)^×`, `β ∈ ℤ/3^(N+1) ℤ`,
     PLUS the exact `1`-step `{β = 0}` jump lower bound `affineCorrB v_min p (N + 1) (2^k) 0 ≥ 3 · w_N(k mod 2·3^N) · w_N(0) · E[h_N^2]`!

3. **§3 `[JG1B]` + `[JH1A]` `6`-Line Exact `2`-Adic Invariant Trap `Ω_{≥1}` & Universal Zero Displaced-`ℚ`-Collision Theorem vs `SHIFT` Step-`2` Shattering**:
   - Elementary `2`-adic valuation `HasTwoVal β v` and invariant trap `InTwoAdicTrap k β`
     (`β ≠ 0 ∧ (k ≥ 0 → v_2(β) ≥ 0) ∧ (k < 0 → v_2(β) = k)`).
   - **`two_adic_trap_omega_invariance_and_shift_step2_shattering`**:
     * Every `T_4^d` (`d ≥ 1`) lies in `Ω_{≥1}`,
     * `Ω_{≥1}` is `100%` disjoint from `{β = 0}`,
     * `Ω_{≥1}` is `100%` forward-invariant under EVERY dual step `(V, V')` with `V ≥ 1, V' ≥ 1` (`TRUE, V ≥ 2, ...`),
     * **Brutal `SHIFT` Step-`2` Shattering**: `(2, 1) →^{(1, 4)} (-1, 1/2) ∈ Ω_{≥1} →^{(0, 0)} (-1, 0) ∉ Ω_{≥1}`!
   - **`universal_zero_displaced_rat_collision_vs_shift_L2_explosion`**:
     * `8`-line proof from `Ω_{≥1}` invariance: for EVERY `v_min ≥ 1`, EVERY `N ≥ 1`, EVERY `k : ℤ`, EVERY `c ∈ ℤ_{(2)} \ {0}`
       (in particular EVERY `T_4^d`, `d ≥ 1`!), and EVERY words `v, w : Fin N → ℕ` with `∀ i, v_min ≤ v i ∧ v_min ≤ w i`:
       **`syrWordRat v ≠ (2 : ℚ) ^ k * syrWordRat w + c`**!
     * Contrasted with `SHIFT` (`v_min = 0`) exploding ALREADY at `L = 2`: `syrWordRat ![0, 1] = 4 * syrWordRat ![0, 4] + 1 = 2`
       and `L = 3`: `syrWordRat ![1, 0, 1] = 4 * syrWordRat ![0, 0, 4] + 1`!

4. **§4 `[JH1B]` Exact Untruncated Dual-Walk MAX-Bellman Barrier #12 (ALL `m ≥ 1`, ALL `p ∈ (0, 1)`, ALL `v_min : ℕ`!) & Wave 9 Master Capstone**:
   - **`dual_walk_max_bellman_barrier_twelve`**:
     * Exact ALL-`m ≥ 1`, ALL-`p ∈ (0, 1)`, ALL-`v_min` column-stochasticity of the `9`-lift average operator
       `∑_{α ∈ (ℤ/3^m ℤ)^×, β} (T_avg φ)(α, β) = ∑_{α ∈ (ℤ/3^m ℤ)^×, β} φ(α, β)` (`AVG = 1` exact!),
     * Universal ALL-`m ≥ 1` strict MAX-Bellman contraction impossibility,
     * Universal ALL-`p ∈ (0, 1)`, ALL-`v_min` **`m = 1` NON-STRICT MAX-Bellman impossibility**: for EVERY strictly positive
       `φ : Aff(ℤ/3ℤ) → ℝ`, `∃ (α, β) (lift), φ α β < (T_lift φ) α_u β_u` STRICTLY!
     * Exact `(1, 0) → (1, 0)` self-loop weight at lift `(1, 0)` equals `threeFiberSliceKernel p 0` (`= 65/63 > 1` at `p = 1/2`)!
   - Master Capstone: `wall_one_positive_displaced_collision_dual_affine_walk_two_adic_trap_and_bellman_barrier_master`.
-/

namespace WallOnePositiveDisplacedCollisionDualAffineWalkTwoAdicTrapAndBellmanBarrier

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
open WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder
open WallOneTwoAdicCollisionClassificationTwoStepTraceBarrierAndSubcriticalPhase
open WallOneAllDOperatorNormIllusionSubcriticalShiftedBlowupAndExactLqSharpness
open WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction
open WallOneIntegerCommutatorChasmRealSpaceFiberSingularBarrierAndJointLaw
open WallOneSharpNineSeventhsBoundAndAllDPositiveConeLasotaYorkeBarrier
open WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian
open WallOnePureShellTFourParsevalSplitHalfSubmultiplicativityAndOffDiagChasm
open WallOneThreeFiberSliceContractionTwoStepConjugationBlockHadamardAndTwoStepIsometry

-- ============================================================================
-- §1. `[JF1]` EXACT POSITIVE DISPLACED-COLLISION IDENTITY (`ZERO` MINUS SIGNS!)
-- ============================================================================

/-- General `v_min`-shifted Syracuse measure `μ_N^{(v_min, p)} : ZMod (3^N) → ℝ`,
iterating `vMinMarkovOpP v_min p` from `μ_0 ≡ 1`. -/
noncomputable def vMinSyrMeasureP (v_min : ℕ) (p : ℝ) : (N : ℕ) → ZMod (3 ^ N) → ℝ
  | 0 => fun _ => 1
  | N + 1 => vMinMarkovOpP v_min p N (vMinSyrMeasureP v_min p N)

/-- General `v_min`-shifted Syracuse `L^2` norm squared `E[h_N^2] = 3^N ∑_u (μ_N^{(v_min, p)} u)^2`. -/
noncomputable def vMinSyrL2P (v_min : ℕ) (p : ℝ) (N : ℕ) : ℝ :=
  ((3 ^ N : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP v_min p N u) ^ 2

/-- General `v_min`-shifted shell `L^2` increment `vMinSyrL2P v_min p (N + 1) - vMinSyrL2P v_min p N`. -/
noncomputable def vMinShellL2P (v_min : ℕ) (p : ℝ) (N : ℕ) : ℝ :=
  vMinSyrL2P v_min p (N + 1) - vMinSyrL2P v_min p N

/-- Non-negative displaced `T_4^d`-collision correlation
`A_d^{(v_min, p)}(N) = 3^N ∑_{u ∈ ZMod (3^N)} μ_N(u) · μ_N(T_4^d u) ≥ 0`. -/
noncomputable def displacedCorrA (v_min : ℕ) (p : ℝ) (N d : ℕ) : ℝ :=
  ((3 ^ N : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N),
    vMinSyrMeasureP v_min p N u * vMinSyrMeasureP v_min p N (tFourIter N d u)

/-- Exact `1`-step resolvent `F_N^{(v_min, p)}(u) = (1 - (1 - p)^{2·3^N})^{-1} ∑_{t < 3^N} (1 - p)^{2 t} μ_N(T_4^t u)`. -/
noncomputable def vMinResolventF (v_min : ℕ) (p : ℝ) (N : ℕ) (u : ZMod (3 ^ N)) : ℝ :=
  ((1 - (1 - p) ^ (2 * 3 ^ N))⁻¹) *
    ∑ t ∈ Finset.range (3 ^ N), (1 - p) ^ (2 * t) * vMinSyrMeasureP v_min p N (tFourIter N t u)

/-- `vMinSyrMeasureP` is unconditionally non-negative and specializes to `SHIFT` (`v_min = 0`) and `TRUE` (`v_min = 1`). -/
theorem vMinSyrMeasureP_nonneg_and_specializations {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (v_min N : ℕ) (u : ZMod (3 ^ N)), 0 ≤ vMinSyrMeasureP v_min p N u) ∧
    (∀ (v_min N d : ℕ), 0 ≤ displacedCorrA v_min p N d) ∧
    (∀ N : ℕ, vMinSyrMeasureP 0 p N = shiftedSyrMeasureP p N) ∧
    (∀ N : ℕ, vMinSyrMeasureP 1 p N = syrMeasureP p N) ∧
    (∀ n : ℕ, vMinShellL2P 1 (1 / 2) (n + 1) = shellL2 n) := by
  have hnn : ∀ (v_min N : ℕ) (u : ZMod (3 ^ N)), 0 ≤ vMinSyrMeasureP v_min p N u := by
    intro v_min N
    induction N with
    | zero => intro _; dsimp only [vMinSyrMeasureP]; norm_num
    | succ N ih =>
        intro u; dsimp only [vMinSyrMeasureP]; unfold vMinMarkovOpP
        have hr0 : 0 < 1 - p := by linarith
        have hr1 : 1 - p < 1 := by linarith
        have hden : 0 < 1 - (1 - p) ^ (2 * 3 ^ N) := by
          have : (1 - p) ^ (2 * 3 ^ N) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
          linarith
        refine mul_nonneg (inv_nonneg.mpr hden.le) (Finset.sum_nonneg fun j _ => ?_)
        refine mul_nonneg (mul_nonneg hp0.le (pow_nonneg hr0.le j)) ?_
        split_ifs
        · exact ih _
        · exact le_rfl
  have h0 : ∀ N : ℕ, vMinSyrMeasureP 0 p N = shiftedSyrMeasureP p N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
        dsimp only [vMinSyrMeasureP]
        rw [ih, (vMinMarkovOpP_zero_and_one p N _).1]
        rfl
  have h1 : ∀ N : ℕ, vMinSyrMeasureP 1 p N = syrMeasureP p N := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
        dsimp only [vMinSyrMeasureP]
        rw [ih, (vMinMarkovOpP_zero_and_one p N _).2]
        exact markovOpP_syrMeasureP hp0 hp1 N
  refine ⟨hnn, fun v_min N d => ?_, h0, h1, ?_⟩
  · unfold displacedCorrA
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => mul_nonneg (hnn v_min N u) (hnn v_min N _))
  · intro n
    have h1_half : ∀ N : ℕ, vMinSyrMeasureP 1 (1 / 2) N = syrMeasureP (1 / 2) N := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
          dsimp only [vMinSyrMeasureP]
          rw [ih, (vMinMarkovOpP_zero_and_one (1 / 2) N _).2]
          exact markovOpP_syrMeasureP (by norm_num) (by norm_num) N
    unfold vMinShellL2P vMinSyrL2P
    rw [h1_half (n + 2), h1_half (n + 1)]
    exact shellL2P_half_eq_shellL2 n

private theorem tFourIter_add_w9 (N a b : ℕ) (u : ZMod (3 ^ N)) :
    tFourIter N (a + b) u = tFourIter N a (tFourIter N b u) := by
  induction a with
  | zero => simp [tFourIter]
  | succ a iha =>
      rw [show a + 1 + b = (a + b) + 1 by omega]
      dsimp only [tFourIter]; rw [iha]

private theorem tFourIter_periodic_w9 (N d : ℕ) (u : ZMod (3 ^ N)) :
    tFourIter N (d + 3 ^ N) u = tFourIter N d u := by
  obtain ⟨k, rfl⟩ := (tFourIter_eq_fourPowMod_div3_and_full_cycle N).2.1.2 u
  dsimp only
  have hcyc : ∀ m : ℕ, tFourIter N (m + 3 ^ N) 0 = tFourIter N m 0 := by
    intro m; induction m with
    | zero => rw [zero_add]; exact (tFourIter_eq_fourPowMod_div3_and_full_cycle N).2.2
    | succ m ihm => rw [show m + 1 + 3 ^ N = (m + 3 ^ N) + 1 by omega]; dsimp only [tFourIter]; rw [ihm]
  rw [← tFourIter_add_w9, ← tFourIter_add_w9, show d + 3 ^ N + k.val = (d + k.val) + 3 ^ N by omega, hcyc]

private theorem mul_two_pow_bijective_w9 (N k : ℕ) :
    Function.Bijective (fun x : ZMod (3 ^ N) => (2 : ZMod (3 ^ N)) ^ k * x) := by
  have h2i : (2 : ZMod (3 ^ N)) ^ k * (inv2ModThreePow N) ^ k = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => (inv2ModThreePow N) ^ k * y, ?_, ?_⟩
  · intro x
    calc (inv2ModThreePow N) ^ k * ((2 : ZMod (3 ^ N)) ^ k * x)
        = ((2 : ZMod (3 ^ N)) ^ k * (inv2ModThreePow N) ^ k) * x := by ring
      _ = x := by rw [h2i, one_mul]
  · intro y
    calc (2 : ZMod (3 ^ N)) ^ k * ((inv2ModThreePow N) ^ k * y)
        = ((2 : ZMod (3 ^ N)) ^ k * (inv2ModThreePow N) ^ k) * y := by ring
      _ = y := by rw [h2i, one_mul]

private theorem tFourIter_affine_w9 (N d : ℕ) (u : ZMod (3 ^ N)) :
    tFourIter N d u = (4 : ZMod (3 ^ N)) ^ d * u + tFourIter N d 0 := by
  induction d with
  | zero => simp [tFourIter]
  | succ d ihd =>
      dsimp only [tFourIter]; rw [ihd, pow_succ' (4 : ZMod (3 ^ N)) d]; ring

private theorem parseval_dft3_shift_w9 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (d : ℕ) :
    ∑ η : ZMod (3 ^ N),
      ‖dft3 N (fun a => (tFourVec N f a : ℂ)) η‖ ^ 2 *
        Real.cos (2 * Real.pi * ((d : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ)) =
    ((3 ^ N : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N), f u * f (tFourIter N d u) := by
  have hC :
      ((∑ η : ZMod (3 ^ N), ‖dft3 N (fun a => (tFourVec N f a : ℂ)) η‖ ^ 2 *
          Real.cos (2 * Real.pi * ((d : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((∑ η : ZMod (3 ^ N), ((‖dft3 N (fun a => (tFourVec N f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
          e3 N (η * (d : ZMod (3 ^ N)))).re : ℂ) := by
    rw [Complex.re_sum, Complex.ofReal_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun η _ => ?_
    have he3_re : (e3 N (η * (d : ZMod (3 ^ N)))).re =
        Real.cos (2 * Real.pi * ((d : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ)) := by
      have he_pow : e3 N (η * (d : ZMod (3 ^ N))) = (e3 N η) ^ d := by
        induction d with
        | zero => simp [e3_zero]
        | succ k ihk => rw [Nat.cast_succ, mul_add, mul_one, e3_add, ihk, pow_succ]
      rw [he_pow]; unfold e3; rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((η.val : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ)) =
          ((2 * Real.pi * ((d : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp only [Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, he3_re]
  have hsum_C :
      ∑ η : ZMod (3 ^ N), ((‖dft3 N (fun a => (tFourVec N f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) *
        e3 N (η * (d : ZMod (3 ^ N))) =
      (((3 ^ N : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N), f u * f (tFourIter N d u) : ℝ) := by
    have hstar : ∀ η : ZMod (3 ^ N),
        starRingEnd ℂ (dft3 N (fun a => (tFourVec N f a : ℂ)) η) =
          dft3 N (fun a => (tFourVec N f a : ℂ)) (-η) := by
      intro η; unfold dft3; rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, Complex.conj_ofReal, e3_conj]; congr 2; ring
    have hns : ∀ η : ZMod (3 ^ N),
        ((‖dft3 N (fun a => (tFourVec N f a : ℂ)) η‖ ^ 2 : ℝ) : ℂ) =
          dft3 N (fun a => (tFourVec N f a : ℂ)) (-η) * dft3 N (fun a => (tFourVec N f a : ℂ)) η := by
      intro η; rw [← hstar η, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp_rw [hns]
    have hexp :
        ∑ η : ZMod (3 ^ N),
          dft3 N (fun a => (tFourVec N f a : ℂ)) (-η) * dft3 N (fun a => (tFourVec N f a : ℂ)) η *
            e3 N (η * (d : ZMod (3 ^ N))) =
        ∑ a : ZMod (3 ^ N), ∑ c : ZMod (3 ^ N),
          (tFourVec N f a : ℂ) * (tFourVec N f c : ℂ) *
            ∑ η : ZMod (3 ^ N), e3 N (η * (c + (d : ZMod (3 ^ N)) - a)) := by
      have hpt : ∀ η : ZMod (3 ^ N),
          dft3 N (fun a => (tFourVec N f a : ℂ)) (-η) * dft3 N (fun a => (tFourVec N f a : ℂ)) η *
            e3 N (η * (d : ZMod (3 ^ N))) =
          ∑ a : ZMod (3 ^ N), ∑ c : ZMod (3 ^ N),
            (tFourVec N f a : ℂ) * (tFourVec N f c : ℂ) * e3 N (η * (c + (d : ZMod (3 ^ N)) - a)) := by
        intro η; unfold dft3; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        have he : e3 N (-η * a) * e3 N (η * c) * e3 N (η * (d : ZMod (3 ^ N))) =
            e3 N (η * (c + (d : ZMod (3 ^ N)) - a)) := by
          rw [← e3_add, ← e3_add]; congr 1; ring
        calc (tFourVec N f a : ℂ) * e3 N (-η * a) * ((tFourVec N f c : ℂ) * e3 N (η * c)) *
              e3 N (η * (d : ZMod (3 ^ N)))
            = (tFourVec N f a : ℂ) * (tFourVec N f c : ℂ) *
              (e3 N (-η * a) * e3 N (η * c) * e3 N (η * (d : ZMod (3 ^ N)))) := by ring
          _ = _ := by rw [he]
      simp_rw [hpt]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
    rw [hexp]
    have hcoll :
        ∑ a : ZMod (3 ^ N), ∑ c : ZMod (3 ^ N),
          (tFourVec N f a : ℂ) * (tFourVec N f c : ℂ) *
            ∑ η : ZMod (3 ^ N), e3 N (η * (c + (d : ZMod (3 ^ N)) - a)) =
        ((3 ^ N : ℕ) : ℂ) * ∑ c : ZMod (3 ^ N), (tFourVec N f c : ℂ) * (tFourVec N f (c + (d : ZMod (3 ^ N))) : ℂ) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single (c + (d : ZMod (3 ^ N)))]
      · simp only [sub_self, mul_zero, e3_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]; ring
      · intro a _ hne
        have hne0 : c + (d : ZMod (3 ^ N)) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hne1 : e3 N (c + (d : ZMod (3 ^ N)) - a) ≠ 1 := e3_ne_one_of_ne_zero hne0
        have hsum0 : ∑ η : ZMod (3 ^ N), e3 N (η * (c + (d : ZMod (3 ^ N)) - a)) = 0 := by
          have hsh : e3 N (c + (d : ZMod (3 ^ N)) - a) *
              ∑ η : ZMod (3 ^ N), e3 N (η * (c + (d : ZMod (3 ^ N)) - a)) =
              ∑ η : ZMod (3 ^ N), e3 N (η * (c + (d : ZMod (3 ^ N)) - a)) := by
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun η => ?_
            have he : Equiv.addRight 1 η = η + 1 := rfl
            rw [he, ← e3_add]; congr 1; ring
          exact (mul_eq_zero.mp (by linear_combination hsh)).resolve_left (sub_ne_zero.mpr hne1)
        rw [hsum0, mul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcoll]
    have ht4_shift : ∀ c : ZMod (3 ^ N),
        tFourVec N f (c + (d : ZMod (3 ^ N))) = f (tFourIter N d (tFourIter N c.val 0)) := by
      intro c; unfold tFourVec
      have hv : (c + (d : ZMod (3 ^ N))).val = (d + c.val) % 3 ^ N := by
        have hc : c + (d : ZMod (3 ^ N)) = ((d + c.val : ℕ) : ZMod (3 ^ N)) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [hc, ZMod.val_natCast]
      have hmod : ∀ n : ℕ, tFourIter N (n % 3 ^ N) 0 = tFourIter N n 0 := by
        intro n
        have hdm := Nat.div_add_mod n (3 ^ N)
        have hmul : ∀ q rem : ℕ, tFourIter N (rem + q * 3 ^ N) 0 = tFourIter N rem 0 := by
          intro q rem; induction q with
          | zero => simp
          | succ q ihq =>
              rw [show rem + (q + 1) * 3 ^ N = (rem + q * 3 ^ N) + 3 ^ N by ring,
                tFourIter_periodic_w9, ihq]
        have := hmul (n / 3 ^ N) (n % 3 ^ N)
        rw [show n % 3 ^ N + n / 3 ^ N * 3 ^ N = n by linarith] at this
        exact this.symm
      rw [hv, hmod, tFourIter_add_w9]
    have hsum_eq :
        ∑ c : ZMod (3 ^ N), (tFourVec N f c : ℂ) * (tFourVec N f (c + (d : ZMod (3 ^ N))) : ℂ) =
        ∑ u : ZMod (3 ^ N), (f u : ℂ) * (f (tFourIter N d u) : ℂ) := by
      let e := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle N).2.1
      refine Fintype.sum_equiv e _ _ fun c => ?_
      have he : e c = tFourIter N c.val 0 := rfl
      rw [he, ht4_shift c]; rfl
    rw [hsum_eq, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ => by push_cast; rfl
  rw [hsum_C, Complex.ofReal_re] at hC
  exact_mod_cast hC

/-- **EXACT POSITIVE DISPLACED-COLLISION IDENTITY (`[JF1]`, ZERO MINUS SIGNS!)**:
For EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, and EVERY `N : ℕ`:
1. **Exact Finite-Periodic Form**:
   `vMinShellL2P v_min p N = (Λ(3, p) - 1) * vMinSyrL2P v_min p N + 2 * Λ(3, p) * (1 - (1 - p)^(2·3^N))⁻¹ * ∑_{d < 3^N} (1 - p)^(2(d+1)) * displacedCorrA v_min p N (d + 1)`.
2. **Exact Infinite-Series `HasSum` Form**:
   `HasSum (fun d : ℕ => 2 * Λ(3, p) * (1 - p)^(2(d+1)) * displacedCorrA v_min p N (d + 1)) (vMinShellL2P v_min p N - (Λ(3, p) - 1) * vMinSyrL2P v_min p N)`.
3. **CRITICAL COLLATZ `p = 1/2` (`Λ = 1` — `E[h_N^2]` VANISHES IDENTICALLY!)**:
   - `HasSum (fun d : ℕ => 2 * (1 / 4 : ℝ) ^ (d + 1) * displacedCorrA 1 (1 / 2) (n + 1) (d + 1)) (shellL2 n)` AND
   - **`shellL2 n = ∑' d : ℕ, 2 * (1 / 4 : ℝ) ^ (d + 1) * displacedCorrA 1 (1 / 2) (n + 1) (d + 1)`** (EVERY term `≥ 0`!).
4. **Exact `1`-Line Origin of `10 / 21`**:
   For ALL `d : ℕ`, `displacedCorrA 1 (1 / 2) 1 d = if d % 3 = 0 then 5 / 3 else 2 / 3`, and `shellL2 0 = 10 / 21`! -/
theorem exact_positive_displaced_collision_identity :
    (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
      vMinShellL2P v_min p N =
        (apCriticalityLambda 3 p - 1) * vMinSyrL2P v_min p N +
        2 * apCriticalityLambda 3 p * ((1 - (1 - p) ^ (2 * 3 ^ N))⁻¹) *
          ∑ d ∈ Finset.range (3 ^ N), (1 - p) ^ (2 * (d + 1)) * displacedCorrA v_min p N (d + 1)) ∧
    (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
      HasSum (fun d : ℕ => 2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) * displacedCorrA v_min p N (d + 1))
        (vMinShellL2P v_min p N - (apCriticalityLambda 3 p - 1) * vMinSyrL2P v_min p N)) ∧
    (∀ n : ℕ,
      HasSum (fun d : ℕ => 2 * (1 / 4 : ℝ) ^ (d + 1) * displacedCorrA 1 (1 / 2) (n + 1) (d + 1)) (shellL2 n) ∧
      shellL2 n = ∑' d : ℕ, 2 * (1 / 4 : ℝ) ^ (d + 1) * displacedCorrA 1 (1 / 2) (n + 1) (d + 1)) ∧
    ((∀ d : ℕ, displacedCorrA 1 (1 / 2) 1 d = if d % 3 = 0 then (5 / 3 : ℝ) else 2 / 3) ∧
      shellL2 0 = 10 / 21) := by
  have hfin : ∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
      vMinShellL2P v_min p N =
        (apCriticalityLambda 3 p - 1) * vMinSyrL2P v_min p N +
        2 * apCriticalityLambda 3 p * ((1 - (1 - p) ^ (2 * 3 ^ N))⁻¹) *
          ∑ d ∈ Finset.range (3 ^ N), (1 - p) ^ (2 * (d + 1)) * displacedCorrA v_min p N (d + 1) := by
    intro v_min p hp0 hp1 N
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr2_lt1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have hnorm_pos : 0 < 1 - r ^ (2 * 3 ^ N) := by
      have : r ^ (2 * 3 ^ N) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity); linarith
    -- Finite Poisson kernel identity for every η : ZMod (3^N)!
    have hpoisson : ∀ η : ZMod (3 ^ N),
        tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) =
          apCriticalityLambda 3 p *
            (1 + 2 * (1 - r ^ (2 * 3 ^ N))⁻¹ *
              ∑ d ∈ Finset.range (3 ^ N),
                r ^ (2 * (d + 1)) * Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ))) := by
      intro η
      set θ : ℝ := 2 * Real.pi * (η.val : ℝ) / ((3 ^ N : ℕ) : ℝ)
      set z : ℂ := ((r ^ 2 : ℝ) : ℂ) * e3 N η
      have hz_norm : ‖z‖ = r ^ 2 := by
        dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r), e3_norm, mul_one]
      have hz_ne1 : z ≠ 1 := by
        intro h1; have hn := congrArg norm h1; rw [hz_norm, norm_one] at hn; linarith
      have hz_pow_ord : z ^ (3 ^ N) = ((r ^ (2 * 3 ^ N) : ℝ) : ℂ) := by
        dsimp only [z]
        have he_ord : (e3 N η) ^ (3 ^ N) = 1 := by
          have hp : ∀ n : ℕ, (e3 N η) ^ n = e3 N ((n : ZMod (3 ^ N)) * η) := by
            intro n; induction n with
            | zero => simp [e3_zero]
            | succ n ihn => rw [pow_succ, ihn, Nat.cast_succ, add_mul, one_mul, e3_add]
          rw [hp, ZMod.natCast_self, zero_mul, e3_zero]
        rw [mul_pow, he_ord, mul_one, ← Complex.ofReal_pow, ← pow_mul]
      have hgeom_C : ∑ d ∈ Finset.range (3 ^ N), z ^ (d + 1) =
          z * (((1 - r ^ (2 * 3 ^ N) : ℝ) : ℂ) / (1 - z)) := by
        have h1 : ∑ d ∈ Finset.range (3 ^ N), z ^ (d + 1) = z * ∑ d ∈ Finset.range (3 ^ N), z ^ d := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [pow_succ']
        rw [h1, geom_sum_eq hz_ne1, hz_pow_ord]
        have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
        have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne1
        have hcast : ((1 - r ^ (2 * 3 ^ N) : ℝ) : ℂ) = 1 - ((r ^ (2 * 3 ^ N) : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast]; field_simp [h1z, hz1]; ring
      have hre_zpow : ∀ d : ℕ,
          (z ^ (d + 1)).re = r ^ (2 * (d + 1)) * Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ)) := by
        intro d; dsimp only [z]
        rw [mul_pow, ← Complex.ofReal_pow, ← pow_mul]
        unfold e3; rw [← Complex.exp_nat_mul]
        have harg : ((d + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((η.val : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ)) =
            ((2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp only [Complex.mul_re, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
      have hsum_re :
          (1 - r ^ (2 * 3 ^ N))⁻¹ *
            ∑ d ∈ Finset.range (3 ^ N),
              r ^ (2 * (d + 1)) * Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ)) =
          (z / (1 - z)).re := by
        have hdiv : ((1 - r ^ (2 * 3 ^ N) : ℝ) : ℂ)⁻¹ * ∑ d ∈ Finset.range (3 ^ N), z ^ (d + 1) = z / (1 - z) := by
          rw [hgeom_C]
          have hne : ((1 - r ^ (2 * 3 ^ N) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
          have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne1.symm
          field_simp [hne, h1z]
        have hre := congrArg Complex.re hdiv
        rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Complex.re_sum] at hre
        simp_rw [hre_zpow] at hre
        exact hre
      have hz_re : z.re = r ^ 2 * Real.cos θ := by
        dsimp only [z, θ]; unfold e3
        have harg : 2 * (Real.pi : ℂ) * Complex.I * ((η.val : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ) =
            ((2 * Real.pi * (η.val : ℝ) / ((3 ^ N : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp only [Complex.mul_re, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, sub_zero, add_zero]
      have hz_im : z.im = r ^ 2 * Real.sin θ := by
        dsimp only [z, θ]; unfold e3
        have harg : 2 * (Real.pi : ℂ) * Complex.I * ((η.val : ℕ) : ℂ) / ((3 ^ N : ℕ) : ℂ) =
            ((2 * Real.pi * (η.val : ℝ) / ((3 ^ N : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [harg, Complex.exp_mul_I]
        simp only [Complex.mul_im, Complex.add_im, Complex.add_re, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, zero_mul, add_zero, zero_add, mul_one]
      have h1mz_nsq : Complex.normSq (1 - z) = 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 := by
        rw [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hz_re, hz_im]
        have hsc := Real.sin_sq_add_cos_sq θ
        linear_combination r ^ 4 * hsc
      have hre_quot : 1 + 2 * (z / (1 - z)).re = (1 - r ^ 4) / (1 - 2 * r ^ 2 * Real.cos θ + r ^ 4) := by
        rw [Complex.div_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, h1mz_nsq, hz_re, hz_im]
        have hden : 0 < 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 := by
          have h1 : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
          have h2 : 2 * r ^ 2 * Real.cos θ ≤ 2 * r ^ 2 := by nlinarith [Real.cos_le_one θ]
          linarith [show (1 - r ^ 2) ^ 2 = 1 - 2 * r ^ 2 + r ^ 4 by ring]
        have hsc := Real.sin_sq_add_cos_sq θ
        field_simp [hden.ne']
        linear_combination -2 * r ^ 4 * hsc
      rw [mul_assoc 2, hsum_re, hre_quot]
      unfold tFourParsevalKernel apCriticalityLambda
      have h2p : 2 - p ≠ 0 := by linarith
      have hden : 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4 ≠ 0 := by
        have h1 : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
        have h2 : 2 * r ^ 2 * Real.cos θ ≤ 2 * r ^ 2 := by nlinarith [Real.cos_le_one θ]
        linarith [show (1 - r ^ 2) ^ 2 = 1 - 2 * r ^ 2 + r ^ 4 by ring]
      field_simp [h2p, hden]
      have hp_eq : p = 1 - r := by dsimp only [r]; ring
      rw [hp_eq]; ring
    have hstep := vMinMarkovOpP_l2_eq_tFour_parseval v_min hp0 hp1 N (vMinSyrMeasureP v_min p N)
    change vMinSyrL2P v_min p (N + 1) = _ at hstep
    simp_rw [hpoisson] at hstep
    have hpars0 : ∑ η : ZMod (3 ^ N), ‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 =
        vMinSyrL2P v_min p N := by
      have h0 := parseval_dft3_shift_w9 N (vMinSyrMeasureP v_min p N) 0
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_div, Real.cos_zero, mul_one, tFourIter] at h0
      rw [h0]; unfold vMinSyrL2P; congr 1
      refine Finset.sum_congr rfl fun u _ => (sq _).symm
    have hswap :
        ∑ η : ZMod (3 ^ N), ‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 *
          (apCriticalityLambda 3 p * (1 + 2 * (1 - r ^ (2 * 3 ^ N))⁻¹ *
            ∑ d ∈ Finset.range (3 ^ N),
              r ^ (2 * (d + 1)) * Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ)))) =
        apCriticalityLambda 3 p * vMinSyrL2P v_min p N +
        2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ N))⁻¹ *
          ∑ d ∈ Finset.range (3 ^ N), r ^ (2 * (d + 1)) * displacedCorrA v_min p N (d + 1) := by
      have hsplit : ∀ η : ZMod (3 ^ N),
          ‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 *
            (apCriticalityLambda 3 p * (1 + 2 * (1 - r ^ (2 * 3 ^ N))⁻¹ *
              ∑ d ∈ Finset.range (3 ^ N),
                r ^ (2 * (d + 1)) * Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ)))) =
          apCriticalityLambda 3 p * ‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 +
          2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ N))⁻¹ *
            ∑ d ∈ Finset.range (3 ^ N),
              r ^ (2 * (d + 1)) * (‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 *
                Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ))) := by
        intro η
        have hpull :
            ‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 *
              ∑ d ∈ Finset.range (3 ^ N),
                r ^ (2 * (d + 1)) * Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ)) =
            ∑ d ∈ Finset.range (3 ^ N),
              r ^ (2 * (d + 1)) * (‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 *
                Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
        calc ‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 *
              (apCriticalityLambda 3 p * (1 + 2 * (1 - r ^ (2 * 3 ^ N))⁻¹ *
                ∑ d ∈ Finset.range (3 ^ N),
                  r ^ (2 * (d + 1)) * Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ))))
            = apCriticalityLambda 3 p * ‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 +
              2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ N))⁻¹ *
                (‖dft3 N (fun a => (tFourVec N (vMinSyrMeasureP v_min p N) a : ℂ)) η‖ ^ 2 *
                  ∑ d ∈ Finset.range (3 ^ N),
                    r ^ (2 * (d + 1)) * Real.cos (2 * Real.pi * (((d + 1 : ℕ) : ℝ) * (η.val : ℝ)) / ((3 ^ N : ℕ) : ℝ))) := by ring
          _ = _ := by rw [hpull]
      rw [Finset.sum_congr rfl fun η _ => hsplit η, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, hpars0, Finset.sum_comm]
      congr 2
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, parseval_dft3_shift_w9]; rfl
    rw [hswap] at hstep
    unfold vMinShellL2P; linarith
  have hhas : ∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
      HasSum (fun d : ℕ => 2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) * displacedCorrA v_min p N (d + 1))
        (vMinShellL2P v_min p N - (apCriticalityLambda 3 p - 1) * vMinSyrL2P v_min p N) := by
    intro v_min p hp0 hp1 N
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hM_pos : 0 < 3 ^ N := by positivity
    have hper : ∀ d q : ℕ, displacedCorrA v_min p N (d + 1 + q * 3 ^ N) = displacedCorrA v_min p N (d + 1) := by
      intro d q; unfold displacedCorrA; congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      congr 2
      induction q with
      | zero => simp
      | succ q ihq =>
          rw [show d + 1 + (q + 1) * 3 ^ N = (d + 1 + q * 3 ^ N) + 3 ^ N by ring,
            tFourIter_periodic_w9, ihq]
    set f : ℕ → ℝ := fun d =>
      2 * apCriticalityLambda 3 p * r ^ (2 * (d + 1)) * displacedCorrA v_min p N (d + 1)
    set M : ℕ := 3 ^ N
    set S : ℝ := vMinShellL2P v_min p N - (apCriticalityLambda 3 p - 1) * vMinSyrL2P v_min p N
    have hlam_pos : 0 < apCriticalityLambda 3 p := by
      unfold apCriticalityLambda; have : 0 < 2 - p := by linarith
      positivity
    have hf_nn : ∀ d : ℕ, 0 ≤ f d := fun d => by
      dsimp only [f]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hlam_pos.le) (pow_nonneg hr0.le _))
        ((vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).2.1 v_min N (d + 1))
    have hS_eq : S = (1 - r ^ (2 * M))⁻¹ * ∑ i ∈ Finset.range M, f i := by
      dsimp only [S, f, M]
      have hpull : ∑ i ∈ Finset.range (3 ^ N),
          2 * apCriticalityLambda 3 p * r ^ (2 * (i + 1)) * displacedCorrA v_min p N (i + 1) =
          2 * apCriticalityLambda 3 p * ∑ i ∈ Finset.range (3 ^ N),
            r ^ (2 * (i + 1)) * displacedCorrA v_min p N (i + 1) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hpull]; linarith [hfin v_min hp0 hp1 N]
    have hblock : ∀ K : ℕ, ∑ d ∈ Finset.range (K * M), f d =
        (∑ q ∈ Finset.range K, (r ^ (2 * M)) ^ q) * ∑ i ∈ Finset.range M, f i := by
      intro K; induction K with
      | zero => simp
      | succ K ihK =>
          have hadd : ∀ a b : ℕ, ∑ d ∈ Finset.range (a + b), f d =
              (∑ d ∈ Finset.range a, f d) + ∑ d ∈ Finset.range b, f (a + d) := by
            intro a b; induction b with
            | zero => simp
            | succ b ihb =>
                rw [← add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ihb]; ring
          rw [show (K + 1) * M = K * M + M by ring, hadd, ihK, Finset.sum_range_succ, add_mul]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [f]
          rw [show K * M + i + 1 = i + 1 + K * M by omega, hper i K,
            show 2 * (i + 1 + K * M) = 2 * (i + 1) + (2 * M) * K by ring,
            pow_add, pow_mul]; ring
    have hgeom_tend : Filter.Tendsto (fun K : ℕ => ∑ q ∈ Finset.range K, (r ^ (2 * M)) ^ q)
        Filter.atTop (nhds ((1 - r ^ (2 * M))⁻¹)) := by
      have hlt : r ^ (2 * M) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
      exact (hasSum_geometric_of_lt_one (pow_nonneg hr0.le _) hlt).tendsto_sum_nat
    have hblock_tend : Filter.Tendsto (fun K : ℕ => ∑ d ∈ Finset.range (K * M), f d)
        Filter.atTop (nhds S) := by
      simp_rw [hblock]; rw [hS_eq]
      exact hgeom_tend.mul_const _
    have hdiv_tend : Filter.Tendsto (fun n : ℕ => n / M) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B => ⟨B * M, fun n hn => by
        rw [Nat.le_div_iff_mul_le hM_pos]; exact hn⟩
    have hlo_tend : Filter.Tendsto (fun n : ℕ => ∑ d ∈ Finset.range ((n / M) * M), f d)
        Filter.atTop (nhds S) := hblock_tend.comp hdiv_tend
    have hhi_tend : Filter.Tendsto (fun n : ℕ => ∑ d ∈ Finset.range ((n / M + 1) * M), f d)
        Filter.atTop (nhds S) :=
      hblock_tend.comp ((Filter.tendsto_add_atTop_nat 1).comp hdiv_tend)
    have hnat_tend : Filter.Tendsto (fun n : ℕ => ∑ d ∈ Finset.range n, f d) Filter.atTop (nhds S) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tend hhi_tend (fun n => ?_) (fun n => ?_)
      · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) (fun d _ _ => hf_nn d)
        exact Nat.div_mul_le_self n M
      · refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_) (fun d _ _ => hf_nn d)
        have hdm := Nat.div_add_mod n M
        have hml := Nat.mod_lt n hM_pos
        nlinarith
    exact (hasSum_iff_tendsto_nat_of_nonneg hf_nn S).mpr hnat_tend
  refine ⟨hfin, hhas, ?_, ?_⟩
  · intro n
    have h := hhas 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (n + 1)
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    rw [hlam, sub_self, zero_mul, sub_zero,
      (vMinSyrMeasureP_nonneg_and_specializations (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).2.2.2.2 n] at h
    have hfun : (fun d : ℕ => 2 * (1 : ℝ) * (1 - (1 / 2 : ℝ)) ^ (2 * (d + 1)) * displacedCorrA 1 (1 / 2) (n + 1) (d + 1)) =
        (fun d : ℕ => 2 * (1 / 4 : ℝ) ^ (d + 1) * displacedCorrA 1 (1 / 2) (n + 1) (d + 1)) := by
      funext d; rw [show (1 - (1 / 2 : ℝ)) ^ (2 * (d + 1)) = ((1 - (1 / 2 : ℝ)) ^ 2) ^ (d + 1) by rw [pow_mul]]
      norm_num
    rw [hfun] at h
    exact ⟨h, h.tsum_eq.symm⟩
  · have hA1 : ∀ d : ℕ, displacedCorrA 1 (1 / 2) 1 d = if d % 3 = 0 then (5 / 3 : ℝ) else 2 / 3 := by
      intro d
      have hμ1 : ∀ u : ZMod (3 ^ 1), vMinSyrMeasureP 1 (1 / 2) 1 u =
          if u = 0 then 0 else if u = 1 then 1 / 3 else 2 / 3 := by
        intro u
        rw [(vMinSyrMeasureP_nonneg_and_specializations (by norm_num) (by norm_num)).2.2.2.1 1]
        have h0 : syrMeasureP (1 / 2) 1 0 = 0 := syrMeasureP_mod3_zero_eq_zero (1 / 2) 0 0 (by decide)
        have hstep := fun x => syrMeasureP_step_eq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 0 x
        have h1eq := hstep 1
        have h2eq := hstep 2
        have hμ0 : syrMeasureP (1 / 2) 0 0 = 1 := rfl
        have hv1 : ((2 : ZMod (3 ^ 1)) * 1).val = 2 := by decide
        have hv2 : ((2 : ZMod (3 ^ 1)) * 2).val = 1 := by decide
        rw [hv1] at h1eq; rw [hv2] at h2eq
        have h1_val : syrMeasureP (1 / 2) 1 1 = 1 / 3 := by
          simp only [show ¬(2 % 3 = 1) by decide, ↓reduceIte, mul_zero, add_zero, show (2 : ZMod (3 ^ 1)) * 1 = 2 by decide] at h1eq
          simp only [show (1 : ℕ) % 3 = 1 by decide, ↓reduceIte, show (1 : ℕ) / 3 = 0 by decide,
            Nat.cast_zero, hμ0, mul_one, show (2 : ZMod (3 ^ 1)) * 2 = 1 by decide] at h2eq
          linarith
        have h2_val : syrMeasureP (1 / 2) 1 2 = 2 / 3 := by
          simp only [show ¬(2 % 3 = 1) by decide, ↓reduceIte, mul_zero, add_zero, show (2 : ZMod (3 ^ 1)) * 1 = 2 by decide] at h1eq
          linarith
        have hu_cases : u = 0 ∨ u = 1 ∨ u = 2 := by
          have := u.val_lt
          rcases (show u.val = 0 ∨ u.val = 1 ∨ u.val = 2 by omega) with h | h | h
          · left; exact ZMod.val_injective _ h
          · right; left; exact ZMod.val_injective _ h
          · right; right; exact ZMod.val_injective _ h
        rcases hu_cases with rfl | rfl | rfl
        · simp only [↓reduceIte, h0]
        · simp only [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, ↓reduceIte, h1_val]
        · simp only [show (2 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte, h2_val]
      have ht4_1 : ∀ u : ZMod (3 ^ 1), tFourIter 1 d u = u + ((d % 3 : ℕ) : ZMod (3 ^ 1)) := by
        intro u; induction d with
        | zero => simp [tFourIter]
        | succ k ihk =>
            dsimp only [tFourIter]; rw [ihk]
            have h4 : (4 : ZMod (3 ^ 1)) = 1 := by decide
            rw [h4, one_mul, add_assoc]
            congr 1; apply ZMod.val_injective
            have hc : ((k % 3 : ℕ) : ZMod (3 ^ 1)) + 1 = ((k % 3 + 1 : ℕ) : ZMod (3 ^ 1)) := by push_cast; rfl
            rw [hc, ZMod.val_natCast, ZMod.val_natCast, pow_one]; omega
      unfold displacedCorrA
      have hsum3 : ∀ F : ZMod (3 ^ 1) → ℝ, ∑ u : ZMod (3 ^ 1), F u = F 0 + F 1 + F 2 := by
        intro F
        have hcard : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
        rw [hcard]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, show (0 : ZMod (3 ^ 1)) ≠ 1 by decide,
          show (0 : ZMod (3 ^ 1)) ≠ 2 by decide, show (1 : ZMod (3 ^ 1)) ≠ 2 by decide,
          or_self, not_false_eq_true]
        ring
      rw [hsum3]; simp_rw [ht4_1, hμ1]
      have hdm : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases hdm with h | h | h <;> (
        rw [h]
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, zero_add,
          show (1 : ZMod (3 ^ 1)) + 1 = 2 by decide, show (2 : ZMod (3 ^ 1)) + 1 = 0 by decide,
          show (1 : ZMod (3 ^ 1)) + 2 = 0 by decide, show (2 : ZMod (3 ^ 1)) + 2 = 1 by decide,
          show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide,
          show (2 : ZMod (3 ^ 1)) ≠ 1 by decide, ↓reduceIte]
        norm_num)
    refine ⟨hA1, ?_⟩
    have h0 := hfin 1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) 1
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    rw [hlam, sub_self, zero_mul, zero_add,
      (vMinSyrMeasureP_nonneg_and_specializations (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).2.2.2.2 0] at h0
    rw [h0, show 3 ^ 1 = 3 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hA1 1, hA1 2, hA1 3]; norm_num

/-- **EXACT TELESCOPING IDENTITY (`[JF1]`, ALL `v_min, p ∈ (0, 1), b, d : ℕ`)**:
`3^(b + 1) ∑_u δ_b(u) δ_b(T_4^d u) = displacedCorrA v_min p (b + 1) d - displacedCorrA v_min p b d`! -/
theorem displacedCorrA_telescoping (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b d : ℕ) :
    let δ := shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b)
    ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (b + 1)), δ u * δ (tFourIter (b + 1) d u) =
      displacedCorrA v_min p (b + 1) d - displacedCorrA v_min p b d := by
  dsimp only
  set μ := vMinSyrMeasureP v_min p (b + 1)
  set μprev := vMinSyrMeasureP v_min p b
  -- First prove exact 3-fiber marginalization of vMinSyrMeasureP!
  have hmarg : ∀ y : ZMod (3 ^ b),
      μ ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
      μ ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
      μ ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) = μprev y := by
    have hgen : ∀ (k : ℕ) (y : ZMod (3 ^ k)),
        vMinSyrMeasureP v_min p (k + 1) ((y.val : ℕ) : ZMod (3 ^ (k + 1))) +
        vMinSyrMeasureP v_min p (k + 1) ((y.val + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) +
        vMinSyrMeasureP v_min p (k + 1) ((y.val + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
        vMinSyrMeasureP v_min p k y := by
      intro k
      induction k with
      | zero =>
          intro y
          have hy : y = 0 := Subsingleton.elim (α := ZMod 1) y 0
          subst hy
          have h1 : vMinSyrMeasureP v_min p 1 0 + vMinSyrMeasureP v_min p 1 1 + vMinSyrMeasureP v_min p 1 2 =
              ∑ x : ZMod (3 ^ 1), vMinSyrMeasureP v_min p 1 x := by
            have hcard : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
            rw [hcard]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              Finset.sum_singleton, show (0 : ZMod (3 ^ 1)) ≠ 1 by decide,
              show (0 : ZMod (3 ^ 1)) ≠ 2 by decide, show (1 : ZMod (3 ^ 1)) ≠ 2 by decide,
              or_self, not_false_eq_true]; ring
          have hsum_sh : ∑ x : ZMod (3 ^ 1), vMinSyrMeasureP v_min p 1 x =
              ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x := by
            let e := Equiv.ofBijective _ (mul_two_pow_bijective_w9 1 v_min)
            exact Fintype.sum_equiv e _ _ fun x => by
              dsimp only [vMinSyrMeasureP]; rw [vMinMarkovOpP_eq_shifted_mul_two_pow]; rfl
          have hsh_tot : ∑ x : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 x = 1 := by
            have hcard : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
            rw [hcard]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
              Finset.sum_singleton, show (0 : ZMod (3 ^ 1)) ≠ 1 by decide,
              show (0 : ZMod (3 ^ 1)) ≠ 2 by decide, show (1 : ZMod (3 ^ 1)) ≠ 2 by decide,
              or_self, not_false_eq_true]
            have hm := (syrMeasureP_and_shifted_marginal_eq hp0 hp1 0).2 0
            simp only [ZMod.val_zero, pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one,
              Nat.cast_ofNat] at hm
            change shiftedSyrMeasureP p 1 0 + shiftedSyrMeasureP p 1 1 + shiftedSyrMeasureP p 1 2 = 1 at hm
            linarith
          simp only [ZMod.val_zero, pow_zero, zero_add, mul_one, Nat.cast_zero, Nat.cast_one,
            Nat.cast_ofNat]
          rw [h1, hsum_sh, hsh_tot]; rfl
      | succ k ihk =>
          intro y
          -- Use vMinMarkovOpP_preserves_isPureShell on g := μ_{k+1} - lift3 μ_k!
          set δk : ZMod (3 ^ (k + 1)) → ℝ := shellDiff3 k (vMinSyrMeasureP v_min p (k + 1)) (vMinSyrMeasureP v_min p k)
          have hδk_ps : IsPureShell k δk := by
            intro x
            have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
            set y0 : ZMod (3 ^ k) := ((x.val : ℕ) : ZMod (3 ^ k))
            set q := x.val / 3 ^ k
            have hq_lt : q < 3 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact x.val_lt)
            have hpt : ∀ c : ℕ, x + ((c * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
                ((y0.val + ((q + c) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
              intro c
              have hc : x + ((c * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
                  ((x.val + c * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rw [ZMod.natCast_zmod_val]
              have hy0v : y0.val = x.val % 3 ^ k := by dsimp only [y0]; rw [ZMod.val_natCast]
              rw [hc, hy0v]
              have hdm1 := Nat.div_add_mod x.val (3 ^ k)
              have hdm2 := Nat.div_add_mod (q + c) 3
              have heq : x.val + c * 3 ^ k =
                  x.val % 3 ^ k + ((q + c) % 3) * 3 ^ k + 3 ^ (k + 1) * ((q + c) / 3) := by
                calc x.val + c * 3 ^ k
                    = (3 ^ k * q + x.val % 3 ^ k) + c * 3 ^ k := congrArg (· + c * 3 ^ k) hdm1.symm
                  _ = x.val % 3 ^ k + (q + c) * 3 ^ k := by ring
                  _ = x.val % 3 ^ k + (3 * ((q + c) / 3) + (q + c) % 3) * 3 ^ k := by rw [hdm2]
                  _ = x.val % 3 ^ k + ((q + c) % 3) * 3 ^ k + (3 * 3 ^ k) * ((q + c) / 3) := by ring
                  _ = _ := by rw [← h3p]
              have h0z : ((3 ^ (k + 1) * ((q + c) / 3) : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
                rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
              rw [heq, Nat.cast_add, h0z, add_zero]
            have hlift_eq : ∀ c : ℕ, lift3 k (vMinSyrMeasureP v_min p k) (x + ((c * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
                (1 / 3 : ℝ) * vMinSyrMeasureP v_min p k y0 := by
              intro c; unfold lift3; rw [hpt c]; congr 2
              have hlt : y0.val + ((q + c) % 3) * 3 ^ k < 3 ^ (k + 1) := by
                have hc1 : ((q + c) % 3 + 1) * 3 ^ k ≤ 3 * 3 ^ k :=
                  Nat.mul_le_mul_right _ (Nat.mod_lt _ (by decide))
                nlinarith [y0.val_lt, h3p]
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
              apply ZMod.val_injective
              rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y0.val_lt]
            have h0 := hpt 0; simp only [zero_mul, Nat.cast_zero, add_zero] at h0
            have h1 := hpt 1; simp only [one_mul] at h1
            have h2 := hpt 2
            have hl0 := hlift_eq 0; simp only [zero_mul, Nat.cast_zero, add_zero] at hl0
            have hl1 := hlift_eq 1; simp only [one_mul] at hl1
            have hl2 := hlift_eq 2
            dsimp only [δk]; unfold shellDiff3
            rw [hl0, hl1, hl2]
            have hmy := ihk y0
            have hq_cases : q = 0 ∨ q = 1 ∨ q = 2 := by
              rcases (Nat.lt_succ_iff.mp hq_lt).lt_or_eq with hlt2 | h2'
              · rcases (Nat.lt_succ_iff.mp hlt2).lt_or_eq with hlt1 | h1'
                · exact Or.inl (Nat.lt_one_iff.mp hlt1)
                · exact Or.inr (Or.inl h1')
              · exact Or.inr (Or.inr h2')
            have hsum_v : vMinSyrMeasureP v_min p (k + 1) x +
                vMinSyrMeasureP v_min p (k + 1) (x + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) +
                vMinSyrMeasureP v_min p (k + 1) (x + ((2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
                vMinSyrMeasureP v_min p k y0 := by
              conv_lhs => arg 1; arg 1; rw [h0]
              rw [h1, h2]
              rcases hq_cases with hq | hq | hq
              · rw [hq, show 0 % 3 = 0 from rfl, show (0 + 1) % 3 = 1 from rfl,
                  show (0 + 2) % 3 = 2 from rfl, zero_mul, add_zero, one_mul]; exact hmy
              · rw [hq, show 1 % 3 = 1 from rfl, show (1 + 1) % 3 = 2 from rfl,
                  show (1 + 2) % 3 = 0 from rfl, zero_mul, add_zero, one_mul]; linarith
              · rw [hq, show 2 % 3 = 2 from rfl, show (2 + 1) % 3 = 0 from rfl,
                  show (2 + 2) % 3 = 1 from rfl, zero_mul, add_zero, one_mul]; linarith
            linarith
          -- Also vMinMarkovOpP commutes with lift3 (via shiftedMarkovOpP_lift3_comm + 2^{v_min} shift)!
          have hcomm : vMinMarkovOpP v_min p (k + 1) (lift3 k (vMinSyrMeasureP v_min p k)) =
              lift3 (k + 1) (vMinMarkovOpP v_min p k (vMinSyrMeasureP v_min p k)) := by
            funext x
            rw [vMinMarkovOpP_eq_shifted_mul_two_pow]
            -- Directly compute lift3 (k + 1) (vMinMarkovOpP v_min p k f) x!
            have hsh_comm : ∀ (f : ZMod (3 ^ k) → ℝ) (z : ZMod (3 ^ (k + 2))),
                shiftedMarkovOpP p (k + 1) (lift3 k f) z = lift3 (k + 1) (shiftedMarkovOpP p k f) z := by
              intro f z
              have h3p2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
              have h3p1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
              have h3dvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := Nat.pow_dvd_pow 3 (by omega)
              have h3dvd3 : 3 ∣ 3 ^ (k + 1) := by rw [h3p1]; exact dvd_mul_right 3 _
              unfold shiftedMarkovOpP lift3
              have hrange_split : ∀ (H : ℕ → ℝ),
                  ∑ j ∈ Finset.range (2 * 3 ^ (k + 1)), H j =
                  ∑ q ∈ Finset.range 3, ∑ r0 ∈ Finset.range (2 * 3 ^ k), H (r0 + q * (2 * 3 ^ k)) := by
                intro H
                have h3eq : 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by rw [h3p1]; ring
                rw [h3eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
                simp only [zero_mul, add_zero, one_mul]
                have hadd : ∀ a b : ℕ, ∑ j ∈ Finset.range (a + b), H j =
                    (∑ j ∈ Finset.range a, H j) + ∑ j ∈ Finset.range b, H (a + j) := by
                  intro a b; induction b with
                  | zero => simp
                  | succ b ihb =>
                      rw [← add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ihb]; ring
                rw [show 3 * (2 * 3 ^ k) = (2 * 3 ^ k + 2 * 3 ^ k) + 2 * 3 ^ k by ring,
                  hadd, hadd]
                have h2 : ∑ j ∈ Finset.range (2 * 3 ^ k), H (2 * 3 ^ k + j) =
                    ∑ r0 ∈ Finset.range (2 * 3 ^ k), H (r0 + 2 * 3 ^ k) :=
                  Finset.sum_congr rfl fun r0 _ => congrArg H (by ring)
                have h3 : ∑ j ∈ Finset.range (2 * 3 ^ k), H (2 * 3 ^ k + 2 * 3 ^ k + j) =
                    ∑ r0 ∈ Finset.range (2 * 3 ^ k), H (r0 + 2 * (2 * 3 ^ k)) :=
                  Finset.sum_congr rfl fun r0 _ => congrArg H (by ring)
                rw [h2, h3]
              have hper_z : ∀ (q r0 : ℕ),
                  (((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val % 3 =
                    ((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val % 3) ∧
                  (((((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val / 3 : ℕ) : ZMod (3 ^ k)) =
                    ((((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val / 3 : ℕ) : ZMod (3 ^ k))) := by
                intro q r0
                have h2ord : (2 : ZMod (3 ^ (k + 1))) ^ (2 * 3 ^ k) = 1 := by
                  have h2 := two_pow_three_pow_eq_neg_one k
                  calc (2 : ZMod (3 ^ (k + 1))) ^ (2 * 3 ^ k)
                      = ((2 : ZMod (3 ^ (k + 1))) ^ (3 ^ k)) ^ 2 := by rw [mul_comm, pow_mul]
                    _ = (-1) ^ 2 := by rw [h2]
                    _ = 1 := by norm_num
                have hmod_eq : (((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val) % 3 ^ (k + 1) =
                    ((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val := by
                  have hL : (2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z =
                      ((2 ^ (r0 + q * (2 * 3 ^ k)) * z.val : ℕ) : ZMod (3 ^ (k + 2))) := by
                    push_cast; rw [ZMod.natCast_zmod_val]
                  have hR : (2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1))) =
                      ((2 ^ (r0 + q * (2 * 3 ^ k)) * z.val : ℕ) : ZMod (3 ^ (k + 1))) := by
                    push_cast; rw [pow_add (2 : ZMod (3 ^ (k + 1))), mul_comm q, pow_mul, h2ord, one_pow, mul_one]
                  rw [hL, hR, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
                set A := ((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val
                set B := ((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val
                constructor
                · rw [← hmod_eq, Nat.mod_mod_of_dvd _ h3dvd3]
                · apply ZMod.val_injective
                  rw [ZMod.val_natCast, ZMod.val_natCast]
                  have hdm := Nat.div_add_mod A (3 ^ (k + 1))
                  have hdiv : A / 3 = 3 ^ k * (A / 3 ^ (k + 1)) + B / 3 := by
                    rw [← hmod_eq]
                    have h1 : (3 * 3 ^ k * (A / 3 ^ (k + 1)) + A % 3 ^ (k + 1)) / 3 =
                        3 ^ k * (A / 3 ^ (k + 1)) + A % 3 ^ (k + 1) / 3 := by
                      rw [show 3 * 3 ^ k * (A / 3 ^ (k + 1)) + A % 3 ^ (k + 1) =
                        A % 3 ^ (k + 1) + 3 * (3 ^ k * (A / 3 ^ (k + 1))) by ring,
                        Nat.add_mul_div_left _ _ (by decide)]; omega
                    rw [← h3p1, hdm] at h1; exact h1
                  rw [hdiv, Nat.mul_add_mod]
              rw [hrange_split]
              have hterm : ∀ q ∈ Finset.range 3,
                  ∑ r0 ∈ Finset.range (2 * 3 ^ k),
                    p * (1 - p) ^ (r0 + q * (2 * 3 ^ k)) *
                      (if ((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val % 3 = 1 then
                        (1 / 3 : ℝ) * f ((((((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1))).val : ℕ) : ZMod (3 ^ k))
                      else 0) =
                  (1 / 3 : ℝ) * ((1 - p) ^ (2 * 3 ^ k)) ^ q *
                    ∑ r0 ∈ Finset.range (2 * 3 ^ k),
                      p * (1 - p) ^ r0 *
                        (if ((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = 1 then
                          f (((((2 : ZMod (3 ^ (k + 1))) ^ r0 * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val / 3 : ℕ) : ZMod (3 ^ k)))
                        else 0) := by
                intro q _
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r0 _ => ?_
                have hp := hper_z q r0
                have hcast_k : ((((((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1))).val : ℕ) : ZMod (3 ^ k)) =
                    ((((2 : ZMod (3 ^ (k + 2))) ^ (r0 + q * (2 * 3 ^ k)) * z).val / 3 : ℕ) : ZMod (3 ^ k)) := by
                  apply ZMod.val_injective
                  rw [ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast,
                    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (by omega))]
                rw [hp.1, hcast_k, hp.2, pow_add, mul_comm q, pow_mul]
                split_ifs <;> ring
              rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_one]
              set R : ℝ := (1 - p) ^ (2 * 3 ^ k)
              have hR_lt1 : R < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
              have hR3 : (1 - p) ^ (2 * 3 ^ (k + 1)) = R ^ 3 := by
                dsimp only [R]; rw [← pow_mul, h3p1]; congr 1; ring
              rw [hR3]
              have h1R : 1 - R ≠ 0 := by linarith
              have h1R3 : 1 - R ^ 3 ≠ 0 := by
                have : R ^ 3 < 1 := pow_lt_one₀ (pow_nonneg (by linarith) _) hR_lt1 (by decide); linarith
              have hfac : (1 - R ^ 3)⁻¹ * (1 / 3 * R ^ 0 + 1 / 3 * R ^ 1 + 1 / 3 * R ^ 2) =
                  1 / 3 * (1 - R)⁻¹ := by
                field_simp [h1R, h1R3]; ring
              rw [← mul_assoc, hfac, mul_assoc]
            rw [hsh_comm]
            unfold lift3; congr 1
            rw [vMinMarkovOpP_eq_shifted_mul_two_pow]
            congr 1
            have h3dvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := Nat.pow_dvd_pow 3 (by omega)
            apply ZMod.val_injective
            have hL : (2 : ZMod (3 ^ (k + 2))) ^ v_min * x = ((2 ^ v_min * x.val : ℕ) : ZMod (3 ^ (k + 2))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            have hR : (2 : ZMod (3 ^ (k + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (k + 1))) =
                ((2 ^ v_min * x.val : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
            rw [hL, hR, ZMod.val_natCast, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
          have hlin : ∀ (f₁ f₂ : ZMod (3 ^ (k + 1)) → ℝ),
              vMinMarkovOpP v_min p (k + 1) (fun u => f₁ u - f₂ u) =
                fun x => vMinMarkovOpP v_min p (k + 1) f₁ x - vMinMarkovOpP v_min p (k + 1) f₂ x := by
            intro f₁ f₂; funext x; unfold vMinMarkovOpP
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
          have hδk_next : IsPureShell (k + 1) (shellDiff3 (k + 1) (vMinSyrMeasureP v_min p (k + 2)) (vMinSyrMeasureP v_min p (k + 1))) := by
            have heq : shellDiff3 (k + 1) (vMinSyrMeasureP v_min p (k + 2)) (vMinSyrMeasureP v_min p (k + 1)) =
                vMinMarkovOpP v_min p (k + 1) δk := by
              funext x; unfold shellDiff3; dsimp only [vMinSyrMeasureP]
              have hδ_eq : δk = fun u => vMinSyrMeasureP v_min p (k + 1) u - lift3 k (vMinSyrMeasureP v_min p k) u := rfl
              rw [← congrFun hcomm x, hδ_eq, hlin]; rfl
            rw [heq]
            exact vMinMarkovOpP_preserves_isPureShell v_min hp0 hp1 k δk hδk_ps
          have hps_y := hδk_next ((y.val : ℕ) : ZMod (3 ^ (k + 2)))
          unfold shellDiff3 at hps_y
          have hlift_c : ∀ c : ℕ, c < 3 →
              lift3 (k + 1) (vMinSyrMeasureP v_min p (k + 1))
                (((y.val : ℕ) : ZMod (3 ^ (k + 2))) + ((c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))) =
              (1 / 3 : ℝ) * vMinSyrMeasureP v_min p (k + 1) y := by
            intro c hc; unfold lift3; congr 2
            have h3p2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
            have hlt : y.val + c * 3 ^ (k + 1) < 3 ^ (k + 2) := by
              have hc1 : (c + 1) * 3 ^ (k + 1) ≤ 3 * 3 ^ (k + 1) := Nat.mul_le_mul_right _ hc
              nlinarith [y.val_lt, h3p2]
            have hsum_cast : ((y.val : ℕ) : ZMod (3 ^ (k + 2))) + ((c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
                ((y.val + c * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
            rw [hsum_cast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            apply ZMod.val_injective
            rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
          have hl0 := hlift_c 0 (by decide); simp only [zero_mul, Nat.cast_zero, add_zero] at hl0
          have hl1 := hlift_c 1 (by decide); simp only [one_mul] at hl1
          have hl2 := hlift_c 2 (by decide)
          have ha1 : ((y.val : ℕ) : ZMod (3 ^ (k + 2))) + ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
              ((y.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
          have ha2 : ((y.val : ℕ) : ZMod (3 ^ (k + 2))) + ((2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
              ((y.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rfl
          rw [hl0, hl1, hl2, ha1, ha2] at hps_y
          linarith
    exact hgen b
  -- Now expand 3^(b+1) ∑_u (μ u - lift3 μprev u)(μ (T4^d u) - lift3 μprev (T4^d u))!
  have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  have ht4_proj : ∀ u : ZMod (3 ^ (b + 1)),
      (((tFourIter (b + 1) d u).val : ℕ) : ZMod (3 ^ b)) = tFourIter b d ((u.val : ℕ) : ZMod (3 ^ b)) := by
    intro u
    induction d with
    | zero => simp [tFourIter]
    | succ k ihk =>
        dsimp only [tFourIter]
        have h3dvd : 3 ^ b ∣ 3 ^ (b + 1) := Nat.pow_dvd_pow 3 (by omega)
        have hc : (4 : ZMod (3 ^ (b + 1))) * tFourIter (b + 1) k u + 1 =
            ((4 * (tFourIter (b + 1) k u).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast, ← ihk]
        apply ZMod.val_injective
        have hR : (4 : ZMod (3 ^ b)) * (((tFourIter (b + 1) k u).val : ℕ) : ZMod (3 ^ b)) + 1 =
            ((4 * (tFourIter (b + 1) k u).val + 1 : ℕ) : ZMod (3 ^ b)) := by push_cast; rfl
        rw [hR, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  have hbij_t4 : Function.Bijective (fun u : ZMod (3 ^ (b + 1)) => tFourIter (b + 1) d u) := by
    let e0 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1
    have hcomp : (fun u : ZMod (3 ^ (b + 1)) => tFourIter (b + 1) d u) =
        fun u => e0 (e0.symm u + (d : ZMod (3 ^ (b + 1)))) := by
      funext u
      have hu : tFourIter (b + 1) (e0.symm u).val 0 = u := e0.apply_symm_apply u
      have hmod : ∀ n : ℕ, tFourIter (b + 1) (n % 3 ^ (b + 1)) 0 = tFourIter (b + 1) n 0 := by
        intro n
        have hdm := Nat.div_add_mod n (3 ^ (b + 1))
        have hmul : ∀ q rem : ℕ, tFourIter (b + 1) (rem + q * 3 ^ (b + 1)) 0 = tFourIter (b + 1) rem 0 := by
          intro q rem; induction q with
          | zero => simp
          | succ q ihq =>
              rw [show rem + (q + 1) * 3 ^ (b + 1) = (rem + q * 3 ^ (b + 1)) + 3 ^ (b + 1) by ring,
                tFourIter_periodic_w9, ihq]
        have := hmul (n / 3 ^ (b + 1)) (n % 3 ^ (b + 1))
        rw [show n % 3 ^ (b + 1) + n / 3 ^ (b + 1) * 3 ^ (b + 1) = n by linarith] at this
        exact this.symm
      have hv : (e0.symm u + (d : ZMod (3 ^ (b + 1)))).val = (d + (e0.symm u).val) % 3 ^ (b + 1) := by
        have hc : e0.symm u + (d : ZMod (3 ^ (b + 1))) = ((d + (e0.symm u).val : ℕ) : ZMod (3 ^ (b + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [hc, ZMod.val_natCast]
      change tFourIter (b + 1) d u = tFourIter (b + 1) (e0.symm u + (d : ZMod (3 ^ (b + 1)))).val 0
      rw [hv, hmod, tFourIter_add_w9, hu]
    rw [hcomp]
    exact e0.bijective.comp ((Equiv.addRight (d : ZMod (3 ^ (b + 1)))).bijective.comp e0.symm.bijective)
  -- Fiber-sum helper on ZMod (3^(b+1))!
  have hfib_sum : ∀ F : ZMod (3 ^ (b + 1)) → ℝ,
      ∑ x : ZMod (3 ^ (b + 1)), F x =
      ∑ y : ZMod (3 ^ b), (F ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
        F ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
        F ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) := by
    intro F
    let e : ZMod (3 ^ (b + 1)) ≃ ZMod (3 ^ b) × Fin 3 :=
      { toFun := fun x => (((x.val : ℕ) : ZMod (3 ^ b)),
          ⟨x.val / 3 ^ b, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact x.val_lt)⟩)
        invFun := fun yc => ((yc.1.val + yc.2.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
        left_inv := fun x => by
          dsimp only
          have hmod : ((x.val : ℕ) : ZMod (3 ^ b)).val = x.val % 3 ^ b := by rw [ZMod.val_natCast]
          rw [hmod]
          have hdm := Nat.div_add_mod x.val (3 ^ b)
          have heq : x.val % 3 ^ b + x.val / 3 ^ b * 3 ^ b = x.val := by linarith
          rw [heq, ZMod.natCast_zmod_val]
        right_inv := fun ⟨y, c⟩ => by
          dsimp only
          have hlt : y.val + c.val * 3 ^ b < 3 ^ (b + 1) := by
            have hc1 : (c.val + 1) * 3 ^ b ≤ 3 * 3 ^ b := Nat.mul_le_mul_right _ c.isLt
            nlinarith [y.val_lt, h3p]
          apply Prod.ext
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
              add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
          · apply Fin.ext; dsimp only
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
              add_comm, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt y.val_lt, add_zero] }
    rw [Fintype.sum_equiv e _ (fun yc => F (e.symm yc)) (fun x => by rw [e.symm_apply_apply]),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fin.sum_univ_three]
    dsimp only [e, Equiv.coe_fn_symm_mk]
    simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul, Fin.val_two]
  have hproj_c : ∀ (y : ZMod (3 ^ b)) (c : ℕ), c < 3 →
      ((((y.val + c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))).val : ℕ) : ZMod (3 ^ b)) = y := by
    intro y c hc
    have hlt : y.val + c * 3 ^ b < 3 ^ (b + 1) := by
      have hc1 : (c + 1) * 3 ^ b ≤ 3 * 3 ^ b := Nat.mul_le_mul_right _ hc
      nlinarith [y.val_lt, h3p]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
  have hcross1 : ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (b + 1)), μ u * lift3 b μprev (tFourIter (b + 1) d u) =
      displacedCorrA v_min p b d := by
    rw [hfib_sum]
    have hpt : ∀ y : ZMod (3 ^ b),
        μ ((y.val : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (tFourIter (b + 1) d ((y.val : ℕ) : ZMod (3 ^ (b + 1)))) +
        μ ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (tFourIter (b + 1) d ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) +
        μ ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (tFourIter (b + 1) d ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
        (1 / 3 : ℝ) * (μprev y * μprev (tFourIter b d y)) := by
      intro y; unfold lift3
      have h0 := hproj_c y 0 (by decide); simp only [zero_mul, add_zero] at h0
      have h1 := hproj_c y 1 (by decide); simp only [one_mul] at h1
      have h2 := hproj_c y 2 (by decide)
      rw [ht4_proj, ht4_proj, ht4_proj, h0, h1, h2]
      linear_combination (1 / 3 : ℝ) * μprev (tFourIter b d y) * hmarg y
    rw [Finset.sum_congr rfl fun y _ => hpt y, ← Finset.mul_sum,
      show ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) by rw [h3p]; push_cast; rfl]
    unfold displacedCorrA; ring
  have hcross2 : ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (b + 1)), lift3 b μprev u * μ (tFourIter (b + 1) d u) =
      displacedCorrA v_min p b d := by
    let eT := Equiv.ofBijective _ hbij_t4
    have hchg : ∑ u : ZMod (3 ^ (b + 1)), lift3 b μprev u * μ (tFourIter (b + 1) d u) =
        ∑ v : ZMod (3 ^ (b + 1)), μ v * lift3 b μprev (eT.symm v) := by
      refine Fintype.sum_equiv eT _ _ fun u => ?_
      have he : eT u = tFourIter (b + 1) d u := rfl
      rw [eT.symm_apply_apply, he]; ring
    rw [hchg, hfib_sum]
    -- Also tFourIter b d is a bijection, with projection compatible with eT.symm!
    have hbij_b : Function.Bijective (fun y : ZMod (3 ^ b) => tFourIter b d y) := by
      let eb := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle b).2.1
      have hcomp : (fun y : ZMod (3 ^ b) => tFourIter b d y) = fun y => eb (eb.symm y + (d : ZMod (3 ^ b))) := by
        funext y
        have hy : tFourIter b (eb.symm y).val 0 = y := eb.apply_symm_apply y
        have hmod : ∀ n : ℕ, tFourIter b (n % 3 ^ b) 0 = tFourIter b n 0 := by
          intro n; have hdm := Nat.div_add_mod n (3 ^ b)
          have hmul : ∀ q rem : ℕ, tFourIter b (rem + q * 3 ^ b) 0 = tFourIter b rem 0 := by
            intro q rem; induction q with
            | zero => simp
            | succ q ihq => rw [show rem + (q + 1) * 3 ^ b = (rem + q * 3 ^ b) + 3 ^ b by ring, tFourIter_periodic_w9, ihq]
          have := hmul (n / 3 ^ b) (n % 3 ^ b)
          rw [show n % 3 ^ b + n / 3 ^ b * 3 ^ b = n by linarith] at this; exact this.symm
        have hv : (eb.symm y + (d : ZMod (3 ^ b))).val = (d + (eb.symm y).val) % 3 ^ b := by
          have hc : eb.symm y + (d : ZMod (3 ^ b)) = ((d + (eb.symm y).val : ℕ) : ZMod (3 ^ b)) := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rw [hc, ZMod.val_natCast]
        change tFourIter b d y = tFourIter b (eb.symm y + (d : ZMod (3 ^ b))).val 0
        rw [hv, hmod, tFourIter_add_w9, hy]
      rw [hcomp]
      exact eb.bijective.comp ((Equiv.addRight (d : ZMod (3 ^ b))).bijective.comp eb.symm.bijective)
    let eTb := Equiv.ofBijective _ hbij_b
    have hproj_symm : ∀ v : ZMod (3 ^ (b + 1)),
        (((eT.symm v).val : ℕ) : ZMod (3 ^ b)) = eTb.symm ((v.val : ℕ) : ZMod (3 ^ b)) := by
      intro v
      apply eTb.injective
      rw [eTb.apply_symm_apply]
      change tFourIter b d (((eT.symm v).val : ℕ) : ZMod (3 ^ b)) = ((v.val : ℕ) : ZMod (3 ^ b))
      rw [← ht4_proj (eT.symm v)]
      have happ : tFourIter (b + 1) d (eT.symm v) = v := eT.apply_symm_apply v
      rw [happ]
    have hpt : ∀ y : ZMod (3 ^ b),
        μ ((y.val : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (eT.symm ((y.val : ℕ) : ZMod (3 ^ (b + 1)))) +
        μ ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (eT.symm ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) +
        μ ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (eT.symm ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
        (1 / 3 : ℝ) * (μprev y * μprev (eTb.symm y)) := by
      intro y; unfold lift3
      have h0 := hproj_c y 0 (by decide); simp only [zero_mul, add_zero] at h0
      have h1 := hproj_c y 1 (by decide); simp only [one_mul] at h1
      have h2 := hproj_c y 2 (by decide)
      rw [hproj_symm, hproj_symm, hproj_symm, h0, h1, h2]
      linear_combination (1 / 3 : ℝ) * μprev (eTb.symm y) * hmarg y
    rw [Finset.sum_congr rfl fun y _ => hpt y, ← Finset.mul_sum,
      show ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) by rw [h3p]; push_cast; rfl]
    have hchg_b : ∑ y : ZMod (3 ^ b), μprev y * μprev (eTb.symm y) =
        ∑ u : ZMod (3 ^ b), μprev u * μprev (tFourIter b d u) := by
      refine (Fintype.sum_equiv eTb _ _ fun u => ?_).symm
      rw [eTb.symm_apply_apply]; change μprev u * μprev (eTb u) = _; ring
    rw [hchg_b]; unfold displacedCorrA; ring
  have hll : ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (b + 1)),
      lift3 b μprev u * lift3 b μprev (tFourIter (b + 1) d u) = displacedCorrA v_min p b d := by
    rw [hfib_sum]
    have hpt : ∀ y : ZMod (3 ^ b),
        lift3 b μprev ((y.val : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (tFourIter (b + 1) d ((y.val : ℕ) : ZMod (3 ^ (b + 1)))) +
        lift3 b μprev ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (tFourIter (b + 1) d ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) +
        lift3 b μprev ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) * lift3 b μprev (tFourIter (b + 1) d ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
        (1 / 3 : ℝ) * (μprev y * μprev (tFourIter b d y)) := by
      intro y; unfold lift3
      have h0 := hproj_c y 0 (by decide); simp only [zero_mul, add_zero] at h0
      have h1 := hproj_c y 1 (by decide); simp only [one_mul] at h1
      have h2 := hproj_c y 2 (by decide)
      rw [ht4_proj, ht4_proj, ht4_proj, h0, h1, h2]; ring
    rw [Finset.sum_congr rfl fun y _ => hpt y, ← Finset.mul_sum,
      show ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) by rw [h3p]; push_cast; rfl]
    unfold displacedCorrA; ring
  have hexp :
      ∑ u : ZMod (3 ^ (b + 1)), shellDiff3 b μ μprev u * shellDiff3 b μ μprev (tFourIter (b + 1) d u) =
      (∑ u : ZMod (3 ^ (b + 1)), μ u * μ (tFourIter (b + 1) d u)) -
      (∑ u : ZMod (3 ^ (b + 1)), μ u * lift3 b μprev (tFourIter (b + 1) d u)) -
      (∑ u : ZMod (3 ^ (b + 1)), lift3 b μprev u * μ (tFourIter (b + 1) d u)) +
      (∑ u : ZMod (3 ^ (b + 1)), lift3 b μprev u * lift3 b μprev (tFourIter (b + 1) d u)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by unfold shellDiff3; ring
  rw [hexp, mul_add, mul_sub, mul_sub, hcross1, hcross2, hll]
  change displacedCorrA v_min p (b + 1) d - displacedCorrA v_min p b d - displacedCorrA v_min p b d + displacedCorrA v_min p b d = _
  ring

/-- **EXACT `1`-STEP RESOLVENT PAIRING FORMULAS FOR `A_1(N + 1)` (`[JF1]`, ALL `p ∈ (0, 1), N : ℕ`)**:
1. **`TRUE` (`v_min = 1`)**: `A_1^{(1)}(N + 1) = 3 p^2 (1 - p) · 3^N ∑_u F_N^{(1)}(u) F_N^{(1)}(2u + 1)`,
2. **`SHIFT` (`v_min = 0`)**: `A_1^{(0)}(N + 1) = 3 p^2 (1 - p) · 3^N ∑_u F_N^{(0)}(u) F_N^{(0)}(8u + 3)`,
3. **`V ≥ 2` (`v_min = 2`)**: `A_1^{(2)}(N + 1) = 3 p^2 (1 - p) · 3^N ∑_u F_N^{(2)}(u) F_N^{(2)}(8u + 5)`! -/
theorem displacedCorrA_one_step_pairings {p : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1) (N : ℕ) :
    (displacedCorrA 1 p (N + 1) 1 =
      3 * p ^ 2 * (1 - p) * (((3 ^ N : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N),
        vMinResolventF 1 p N u * vMinResolventF 1 p N (2 * u + 1))) ∧
    (displacedCorrA 0 p (N + 1) 1 =
      3 * p ^ 2 * (1 - p) * (((3 ^ N : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N),
        vMinResolventF 0 p N u * vMinResolventF 0 p N (8 * u + 3))) ∧
    (displacedCorrA 2 p (N + 1) 1 =
      3 * p ^ 2 * (1 - p) * (((3 ^ N : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N),
        vMinResolventF 2 p N u * vMinResolventF 2 p N (8 * u + 5))) := by
  -- Helper: exact pointwise evaluation of vMinSyrMeasureP v_min p (N + 1) on the 3 cosets mod 3!
  have h3p : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
  have h3dvd : 3 ∣ 3 ^ (N + 1) := by rw [h3p]; exact dvd_mul_right 3 _
  have h2pow_t4 : ∀ (t : ℕ) (u : ZMod (3 ^ N)),
      (2 : ZMod (3 ^ (N + 1))) ^ (2 * t) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
        ((3 * (tFourIter N t u).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro t u; induction t with
    | zero => simp [tFourIter]
    | succ t iht =>
        rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add (2 : ZMod (3 ^ (N + 1))), mul_assoc, iht]
        dsimp only [tFourIter]
        set v := tFourIter N t u
        have hv_mod : (4 * v + 1 : ZMod (3 ^ N)).val = (4 * v.val + 1) % 3 ^ N := by
          have hc : (4 : ZMod (3 ^ N)) * v + 1 = ((4 * v.val + 1 : ℕ) : ZMod (3 ^ N)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast]
        have hdm := Nat.div_add_mod (4 * v.val + 1) (3 ^ N)
        have h3eq : 4 * (3 * v.val + 1) =
            3 * ((4 * v.val + 1) % 3 ^ N) + 1 + 3 ^ (N + 1) * ((4 * v.val + 1) / 3 ^ N) := by
          rw [h3p]; nlinarith
        have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (N + 1)))) h3eq
        have h0z : ((3 ^ (N + 1) * ((4 * v.val + 1) / 3 ^ N) : ℕ) : ZMod (3 ^ (N + 1))) = 0 := by
          rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [Nat.cast_add, h0z, add_zero] at hc
        rw [hv_mod, ← hc]; push_cast; norm_num
  have hshift_eval : ∀ (v_min : ℕ),
      (∀ x : ZMod (3 ^ (N + 1)), x.val % 3 = 0 → vMinSyrMeasureP v_min p (N + 1) x = 0) ∧
      (∀ u : ZMod (3 ^ N),
        vMinSyrMeasureP v_min p (N + 1) ((inv2ModThreePow (N + 1)) ^ v_min * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
          p * vMinResolventF v_min p N u) ∧
      (∀ u : ZMod (3 ^ N),
        vMinSyrMeasureP v_min p (N + 1) ((inv2ModThreePow (N + 1)) ^ (v_min + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
          p * (1 - p) * vMinResolventF v_min p N u) := by
    intro v_min
    have hsplit_range : ∀ (h : ℕ → ℝ),
        ∑ j ∈ Finset.range (2 * 3 ^ N), h j =
          ∑ t ∈ Finset.range (3 ^ N), (h (2 * t) + h (2 * t + 1)) := by
      intro h; induction (3 ^ N) with
      | zero => simp
      | succ n ihn =>
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
            Finset.sum_range_succ, ihn]; ring
    have h2j_mod3 : ∀ (j : ℕ) (x : ZMod (3 ^ (N + 1))),
        ((2 : ZMod (3 ^ (N + 1))) ^ j * x).val % 3 = (2 ^ j * x.val) % 3 := by
      intro j x
      have hc : (2 : ZMod (3 ^ (N + 1))) ^ j * x = ((2 ^ j * x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
    have h4m_all : ∀ t : ℕ, 2 ^ (2 * t) % 3 = 1 := by
      intro t; rw [pow_mul]; change 4 ^ t % 3 = 1
      induction t with
      | zero => decide
      | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
    have h2i_pow : ∀ k : ℕ, (2 : ZMod (3 ^ (N + 1))) ^ k * (inv2ModThreePow (N + 1)) ^ k = 1 := fun k => by
      rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx0
      dsimp only [vMinSyrMeasureP]; unfold vMinMarkovOpP
      have hzero : ∀ j ∈ Finset.range (2 * 3 ^ N),
          p * (1 - p) ^ j * (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * x).val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ N))) else 0) = 0 := by
        intro j _
        rw [h2j_mod3, Nat.mul_mod, hx0, mul_zero, Nat.zero_mod]
        simp only [Nat.zero_ne_one, ↓reduceIte, mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero]
    · intro u
      dsimp only [vMinSyrMeasureP]; unfold vMinMarkovOpP vMinResolventF
      rw [hsplit_range]
      have hterm : ∀ t ∈ Finset.range (3 ^ N),
          p * (1 - p) ^ (2 * t) * (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 2 * t) * ((inv2ModThreePow (N + 1)) ^ v_min * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))).val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 2 * t) * ((inv2ModThreePow (N + 1)) ^ v_min * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))).val / 3 : ℕ) : ZMod (3 ^ N))) else 0) +
          p * (1 - p) ^ (2 * t + 1) * (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + (2 * t + 1)) * ((inv2ModThreePow (N + 1)) ^ v_min * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))).val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + (2 * t + 1)) * ((inv2ModThreePow (N + 1)) ^ v_min * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))).val / 3 : ℕ) : ZMod (3 ^ N))) else 0) =
          p * ((1 - p) ^ (2 * t) * vMinSyrMeasureP v_min p N (tFourIter N t u)) := by
        intro t _
        have hev : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 2 * t) * ((inv2ModThreePow (N + 1)) ^ v_min * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
            ((3 * (tFourIter N t u).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [pow_add (2 : ZMod (3 ^ (N + 1))), show (2 : ZMod (3 ^ (N + 1))) ^ v_min * 2 ^ (2 * t) *
            ((inv2ModThreePow (N + 1)) ^ v_min * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
            ((2 : ZMod (3 ^ (N + 1))) ^ v_min * (inv2ModThreePow (N + 1)) ^ v_min) *
            ((2 : ZMod (3 ^ (N + 1))) ^ (2 * t) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) by ring,
            h2i_pow, one_mul, h2pow_t4]
        have hodd : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + (2 * t + 1)) * ((inv2ModThreePow (N + 1)) ^ v_min * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
            2 * ((3 * (tFourIter N t u).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [show v_min + (2 * t + 1) = (v_min + 2 * t) + 1 by omega, pow_succ' (2 : ZMod (3 ^ (N + 1))),
            mul_assoc, hev]
        have hlt : 3 * (tFourIter N t u).val + 1 < 3 ^ (N + 1) := by have := (tFourIter N t u).val_lt; omega
        have hval0 : (((3 * (tFourIter N t u).val + 1 : ℕ) : ZMod (3 ^ (N + 1)))).val =
            3 * (tFourIter N t u).val + 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        have hodd_m : (2 * ((3 * (tFourIter N t u).val + 1 : ℕ) : ZMod (3 ^ (N + 1)))).val % 3 = 2 := by
          rw [← pow_one (2 : ZMod (3 ^ (N + 1))), h2j_mod3 1, pow_one, hval0]; omega
        rw [hev, hodd, hodd_m, hval0, show (3 * (tFourIter N t u).val + 1) % 3 = 1 by omega,
          show (3 * (tFourIter N t u).val + 1) / 3 = (tFourIter N t u).val by omega, ZMod.natCast_zmod_val]
        simp only [↓reduceIte, show ¬(2 = 1) by decide, mul_zero, add_zero]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
    · intro u
      dsimp only [vMinSyrMeasureP]; unfold vMinMarkovOpP vMinResolventF
      rw [hsplit_range]
      set y : ZMod (3 ^ (N + 1)) := inv2ModThreePow (N + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))
      have h2y : (2 : ZMod (3 ^ (N + 1))) * y = ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
        dsimp only [y]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
      have hy_mod3 : y.val % 3 = 2 := by
        have h := h2j_mod3 1 y; rw [pow_one, h2y] at h
        have hlt : 3 * u.val + 1 < 3 ^ (N + 1) := by have := u.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h; omega
      have hterm : ∀ t ∈ Finset.range (3 ^ N),
          p * (1 - p) ^ (2 * t) * (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 2 * t) * ((inv2ModThreePow (N + 1)) ^ (v_min + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))).val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 2 * t) * ((inv2ModThreePow (N + 1)) ^ (v_min + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))).val / 3 : ℕ) : ZMod (3 ^ N))) else 0) +
          p * (1 - p) ^ (2 * t + 1) * (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + (2 * t + 1)) * ((inv2ModThreePow (N + 1)) ^ (v_min + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))).val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + (2 * t + 1)) * ((inv2ModThreePow (N + 1)) ^ (v_min + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))).val / 3 : ℕ) : ZMod (3 ^ N))) else 0) =
          p * (1 - p) * ((1 - p) ^ (2 * t) * vMinSyrMeasureP v_min p N (tFourIter N t u)) := by
        intro t _
        have hev : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 2 * t) * ((inv2ModThreePow (N + 1)) ^ (v_min + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
            (2 : ZMod (3 ^ (N + 1))) ^ (2 * t) * y := by
          dsimp only [y]; rw [pow_add (2 : ZMod (3 ^ (N + 1))), pow_succ (inv2ModThreePow (N + 1)) v_min]
          calc (2 : ZMod (3 ^ (N + 1))) ^ v_min * 2 ^ (2 * t) *
                ((inv2ModThreePow (N + 1)) ^ v_min * inv2ModThreePow (N + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))
              = ((2 : ZMod (3 ^ (N + 1))) ^ v_min * (inv2ModThreePow (N + 1)) ^ v_min) *
                ((2 : ZMod (3 ^ (N + 1))) ^ (2 * t) * (inv2ModThreePow (N + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))))) := by ring
            _ = _ := by rw [h2i_pow, one_mul]
        have hodd : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + (2 * t + 1)) * ((inv2ModThreePow (N + 1)) ^ (v_min + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) =
            ((3 * (tFourIter N t u).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          rw [show v_min + (2 * t + 1) = (v_min + 2 * t) + 1 by omega, pow_succ' (2 : ZMod (3 ^ (N + 1))),
            mul_assoc, hev, show 2 * ((2 : ZMod (3 ^ (N + 1))) ^ (2 * t) * y) =
            (2 : ZMod (3 ^ (N + 1))) ^ (2 * t) * (2 * y) by ring, h2y, h2pow_t4]
        have hev_m : ((2 : ZMod (3 ^ (N + 1))) ^ (2 * t) * y).val % 3 = 2 := by
          rw [h2j_mod3, Nat.mul_mod, hy_mod3, h4m_all t]
        have hlt : 3 * (tFourIter N t u).val + 1 < 3 ^ (N + 1) := by have := (tFourIter N t u).val_lt; omega
        have hval1 : (((3 * (tFourIter N t u).val + 1 : ℕ) : ZMod (3 ^ (N + 1)))).val =
            3 * (tFourIter N t u).val + 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hev, hodd, hev_m, hval1, show (3 * (tFourIter N t u).val + 1) % 3 = 1 by omega,
          show (3 * (tFourIter N t u).val + 1) / 3 = (tFourIter N t u).val by omega, ZMod.natCast_zmod_val,
          pow_succ (1 - p) (2 * t)]
        simp only [↓reduceIte, show ¬(2 = 1) by decide, mul_zero, zero_add]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
  -- Generic pairing helper: since T_4(x) ≡ x + 1 (mod 3), ONLY the x ≡ 1 mod 3 coset has BOTH x and 4x+1 nonzero mod 3!
  have hA1_coset : ∀ (v_min : ℕ),
      displacedCorrA v_min p (N + 1) 1 =
        ((3 ^ (N + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N),
          vMinSyrMeasureP v_min p (N + 1) ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) *
          vMinSyrMeasureP v_min p (N + 1) (4 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + 1) := by
    intro v_min
    unfold displacedCorrA; congr 1
    dsimp only [tFourIter]
    let S1 : Finset (ZMod (3 ^ (N + 1))) := Finset.univ.filter (fun x => x.val % 3 = 1)
    rw [← Finset.sum_subset (Finset.subset_univ S1)]
    · refine (Finset.sum_bij (fun (u : ZMod (3 ^ N)) _ => ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) ?_ ?_ ?_ ?_).symm
      · intro u _; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : 3 * u.val + 1 < 3 ^ (N + 1) := by have := u.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      · intro u₁ _ u₂ _ h
        have hv := congrArg ZMod.val h
        have hlt1 : 3 * u₁.val + 1 < 3 ^ (N + 1) := by have := u₁.val_lt; omega
        have hlt2 : 3 * u₂.val + 1 < 3 ^ (N + 1) := by have := u₂.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
        exact ZMod.val_injective _ (by omega)
      · intro x hx
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ N)), Finset.mem_univ _, ?_⟩
        have hlt : x.val / 3 < 3 ^ N := by have := x.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, show 3 * (x.val / 3) + 1 = x.val by omega, ZMod.natCast_zmod_val]
      · intro u _; rfl
    · intro x _ hx_not
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx_not
      have hm : x.val % 3 = 0 ∨ x.val % 3 = 2 := by omega
      rcases hm with hx0 | hx2
      · rw [(hshift_eval v_min).1 x hx0, zero_mul]
      · have h4x0 : (4 * x + 1 : ZMod (3 ^ (N + 1))).val % 3 = 0 := by
          have hc : (4 : ZMod (3 ^ (N + 1))) * x + 1 = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
        rw [(hshift_eval v_min).1 _ h4x0, mul_zero]
  have hcast_u : ∀ (a c : ℕ) (u : ZMod (3 ^ N)),
      ((3 * (a * u.val + c) + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
        ((3 * ((a : ZMod (3 ^ N)) * u + (c : ZMod (3 ^ N))).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro a c u
    have hval : ((a : ZMod (3 ^ N)) * u + (c : ZMod (3 ^ N))).val = (a * u.val + c) % 3 ^ N := by
      have hc : (a : ZMod (3 ^ N)) * u + (c : ZMod (3 ^ N)) = ((a * u.val + c : ℕ) : ZMod (3 ^ N)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [hval]
    have hdm := Nat.div_add_mod (a * u.val + c) (3 ^ N)
    have heq : 3 * (a * u.val + c) + 1 =
        3 * ((a * u.val + c) % 3 ^ N) + 1 + 3 ^ (N + 1) * ((a * u.val + c) / 3 ^ N) := by
      rw [h3p]; nlinarith
    have h0z : ((3 ^ (N + 1) * ((a * u.val + c) / 3 ^ N) : ℕ) : ZMod (3 ^ (N + 1))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [heq, Nat.cast_add, h0z, add_zero]
  -- Also reindex S1 by u ↦ inv2^2 * (3*u + 1) (bijection ZMod (3^N) ≃ S1 since 4 * inv2^2 = 1)!
  have hA1_coset_inv4 : ∀ (v_min : ℕ),
      displacedCorrA v_min p (N + 1) 1 =
        ((3 ^ (N + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N),
          vMinSyrMeasureP v_min p (N + 1) ((inv2ModThreePow (N + 1)) ^ 2 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) *
          vMinSyrMeasureP v_min p (N + 1) (4 * ((inv2ModThreePow (N + 1)) ^ 2 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) + 1) := by
    intro v_min
    have h4i2 : (4 : ZMod (3 ^ (N + 1))) * (inv2ModThreePow (N + 1)) ^ 2 = 1 := by
      calc (4 : ZMod (3 ^ (N + 1))) * (inv2ModThreePow (N + 1)) ^ 2
          = ((2 : ZMod (3 ^ (N + 1))) * inv2ModThreePow (N + 1)) ^ 2 := by ring
        _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]
    have h4_mod3 : ∀ y : ZMod (3 ^ (N + 1)), (4 * y : ZMod (3 ^ (N + 1))).val % 3 = y.val % 3 := by
      intro y
      have hc : (4 : ZMod (3 ^ (N + 1))) * y = ((4 * y.val : ℕ) : ZMod (3 ^ (N + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
    unfold displacedCorrA; congr 1
    dsimp only [tFourIter]
    let S1 : Finset (ZMod (3 ^ (N + 1))) := Finset.univ.filter (fun x => x.val % 3 = 1)
    rw [← Finset.sum_subset (Finset.subset_univ S1)]
    · refine (Finset.sum_bij (fun (u : ZMod (3 ^ N)) _ =>
        (inv2ModThreePow (N + 1)) ^ 2 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) ?_ ?_ ?_ ?_).symm
      · intro u _; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← h4_mod3, ← mul_assoc, h4i2, one_mul]
        have hlt : 3 * u.val + 1 < 3 ^ (N + 1) := by have := u.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
      · intro u₁ _ u₂ _ h
        have h4 := congrArg ((4 : ZMod (3 ^ (N + 1))) * ·) h
        rw [← mul_assoc, ← mul_assoc, h4i2, one_mul, one_mul] at h4
        have hv := congrArg ZMod.val h4
        have hlt1 : 3 * u₁.val + 1 < 3 ^ (N + 1) := by have := u₁.val_lt; omega
        have hlt2 : 3 * u₂.val + 1 < 3 ^ (N + 1) := by have := u₂.val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
        exact ZMod.val_injective _ (by omega)
      · intro x hx
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h4m : (4 * x : ZMod (3 ^ (N + 1))).val % 3 = 1 := by rw [h4_mod3, hx]
        refine ⟨(((4 * x : ZMod (3 ^ (N + 1))).val / 3 : ℕ) : ZMod (3 ^ N)), Finset.mem_univ _, ?_⟩
        have hlt : (4 * x : ZMod (3 ^ (N + 1))).val / 3 < 3 ^ N := by have := (4 * x : ZMod (3 ^ (N + 1))).val_lt; omega
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
          show 3 * ((4 * x : ZMod (3 ^ (N + 1))).val / 3) + 1 = (4 * x : ZMod (3 ^ (N + 1))).val by omega,
          ZMod.natCast_zmod_val, ← mul_assoc, mul_comm ((inv2ModThreePow (N + 1)) ^ 2), h4i2, one_mul]
      · intro u _; rfl
    · intro x _ hx_not
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx_not
      have hm : x.val % 3 = 0 ∨ x.val % 3 = 2 := by omega
      rcases hm with hx0 | hx2
      · rw [(hshift_eval v_min).1 x hx0, zero_mul]
      · have h4x0 : (4 * x + 1 : ZMod (3 ^ (N + 1))).val % 3 = 0 := by
          have hc : (4 : ZMod (3 ^ (N + 1))) * x + 1 = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
        rw [(hshift_eval v_min).1 _ h4x0, mul_zero]
  have h3cast : ((3 ^ (N + 1) : ℕ) : ℝ) = 3 * ((3 ^ N : ℕ) : ℝ) := by rw [h3p]; push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · -- TRUE (v_min = 1)
    rw [hA1_coset_inv4 1]
    have hpt : ∀ u : ZMod (3 ^ N),
        vMinSyrMeasureP 1 p (N + 1) ((inv2ModThreePow (N + 1)) ^ 2 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) *
        vMinSyrMeasureP 1 p (N + 1) (4 * ((inv2ModThreePow (N + 1)) ^ 2 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) + 1) =
        p ^ 2 * (1 - p) * (vMinResolventF 1 p N u * vMinResolventF 1 p N (2 * u + 1)) := by
      intro u
      have hpair := (exact_one_step_physical_space_tFour_pairings N u).1
      rw [mul_comm ((inv2ModThreePow (N + 1)) ^ 2), hpair,
        mul_comm _ (inv2ModThreePow (N + 1)), hcast_u 2 1 u]
      have h1 := (hshift_eval 1).2.2 u
      have h2 := (hshift_eval 1).2.1 ((2 : ZMod (3 ^ N)) * u + 1)
      rw [show (1 : ℕ) + 1 = 2 from rfl] at h1
      rw [pow_one] at h2
      rw [mul_comm (((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))), h1,
        show ((2 : ℕ) : ZMod (3 ^ N)) * u + ((1 : ℕ) : ZMod (3 ^ N)) = 2 * u + 1 by norm_num, h2]
      ring
    rw [Finset.sum_congr rfl fun u _ => hpt u, ← Finset.mul_sum, h3cast]; ring
  · -- SHIFT (v_min = 0)
    rw [hA1_coset 0]
    have hpt : ∀ u : ZMod (3 ^ N),
        vMinSyrMeasureP 0 p (N + 1) ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) *
        vMinSyrMeasureP 0 p (N + 1) (4 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + 1) =
        p ^ 2 * (1 - p) * (vMinResolventF 0 p N u * vMinResolventF 0 p N (8 * u + 3)) := by
      intro u
      have hpair := (exact_one_step_physical_space_tFour_pairings N u).2.1
      rw [hpair, mul_comm _ (inv2ModThreePow (N + 1)), hcast_u 8 3 u]
      have h1 := (hshift_eval 0).2.1 u
      have h2 := (hshift_eval 0).2.2 ((8 : ZMod (3 ^ N)) * u + 3)
      rw [pow_zero, one_mul] at h1
      rw [zero_add, pow_one] at h2
      rw [h1, show ((8 : ℕ) : ZMod (3 ^ N)) * u + ((3 : ℕ) : ZMod (3 ^ N)) = 8 * u + 3 by norm_num, h2]
      ring
    rw [Finset.sum_congr rfl fun u _ => hpt u, ← Finset.mul_sum, h3cast]; ring
  · -- V ≥ 2 (v_min = 2)
    rw [hA1_coset_inv4 2]
    have hpt : ∀ u : ZMod (3 ^ N),
        vMinSyrMeasureP 2 p (N + 1) ((inv2ModThreePow (N + 1)) ^ 2 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) *
        vMinSyrMeasureP 2 p (N + 1) (4 * ((inv2ModThreePow (N + 1)) ^ 2 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) + 1) =
        p ^ 2 * (1 - p) * (vMinResolventF 2 p N u * vMinResolventF 2 p N (8 * u + 5)) := by
      intro u
      have hpair := (exact_one_step_physical_space_tFour_pairings N u).2.2
      rw [mul_comm ((inv2ModThreePow (N + 1)) ^ 2), hpair,
        mul_comm _ ((inv2ModThreePow (N + 1)) ^ 3), hcast_u 8 5 u]
      have h1 := (hshift_eval 2).2.1 u
      have h2 := (hshift_eval 2).2.2 ((8 : ZMod (3 ^ N)) * u + 5)
      rw [show (2 : ℕ) + 1 = 3 from rfl] at h2
      rw [mul_comm (((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))), h1,
        show ((8 : ℕ) : ZMod (3 ^ N)) * u + ((5 : ℕ) : ZMod (3 ^ N)) = 8 * u + 5 by norm_num, h2]
      ring
    rw [Finset.sum_congr rfl fun u _ => hpt u, ← Finset.mul_sum, h3cast]; ring

-- ============================================================================
-- §2. `[JG1A]` EXACT DUAL AFFINE RANDOM WALK RECURSION ON `Aff(ℤ_3)`
-- ============================================================================

/-- General `2`-point affine correlation `B_N^{(v_min, p)}(α, β) = 3^N ∑_u μ_N(u) μ_N(α u + β)`.
Specializes to `vMinSyrL2P` at `(1, 0)` and to `displacedCorrA` at `(4^d, T_4^d(0))`. -/
noncomputable def affineCorrB (v_min : ℕ) (p : ℝ) (N : ℕ) (α β : ZMod (3 ^ N)) : ℝ :=
  ((3 ^ N : ℕ) : ℝ) * ∑ u : ZMod (3 ^ N),
    vMinSyrMeasureP v_min p N u * vMinSyrMeasureP v_min p N (α * u + β)

/-- Normalized period-`2·3^N` geometric transition weight `w_N(j) = (1 - (1 - p)^{2·3^N})^{-1} p (1 - p)^j`. -/
noncomputable def dualWalkWeight (p : ℝ) (N j : ℕ) : ℝ :=
  ((1 - (1 - p) ^ (2 * 3 ^ N))⁻¹) * (p * (1 - p) ^ j)

/-- **EXACT DUAL AFFINE RANDOM WALK RECURSION (`[JG1A]`, ALL `v_min, p ∈ (0, 1), N, α, β`)**:
1. `0 ≤ affineCorrB v_min p N α β`,
2. `affineCorrB v_min p N 1 0 = vMinSyrL2P v_min p N`,
3. `affineCorrB v_min p N (4^d) (T_4^d 0) = displacedCorrA v_min p N d`,
4. `0 < dualWalkWeight p N j` and `∑_{j < 2·3^N} dualWalkWeight p N j = 1`,
5. **Exact untruncated dual affine walk recursion**:
   `B_{N+1}(α, β) = 3 ∑_{j, j' < 2·3^N} [c ≡ 1 (mod 3)] w_N(j) w_N(j') B_N(α'_N, c / 3)`,
   where `α' = α · 2^{j'} · 2^{-j}` and `c = α' + 2^{v_min + j'} β` in `ZMod (3^(N+1))`,
6. **Exact `{β = 0}` 1-step jump lower bound**:
   `3 · w_N(k mod 2·3^N) · w_N(0) · E[h_N^2] ≤ B_{N+1}(2^k, 0)` for ALL `k : ℕ`! -/
theorem exact_dual_affine_walk_recursion {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (v_min N : ℕ) (α β : ZMod (3 ^ N)), 0 ≤ affineCorrB v_min p N α β) ∧
    (∀ (v_min N : ℕ), affineCorrB v_min p N 1 0 = vMinSyrL2P v_min p N) ∧
    (∀ (v_min N d : ℕ), affineCorrB v_min p N ((4 : ZMod (3 ^ N)) ^ d) (tFourIter N d 0) =
      displacedCorrA v_min p N d) ∧
    (∀ N : ℕ, (∀ j : ℕ, 0 < dualWalkWeight p N j) ∧
      ∑ j ∈ Finset.range (2 * 3 ^ N), dualWalkWeight p N j = 1) ∧
    (∀ (v_min N : ℕ) (α β : ZMod (3 ^ (N + 1))),
      affineCorrB v_min p (N + 1) α β =
        3 * ∑ j ∈ Finset.range (2 * 3 ^ N), ∑ j' ∈ Finset.range (2 * 3 ^ N),
          let α' := α * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ j
          let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β
          if c.val % 3 = 1 then
            dualWalkWeight p N j * dualWalkWeight p N j' *
              affineCorrB v_min p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
          else 0) ∧
    (∀ (v_min N k : ℕ),
      3 * dualWalkWeight p N (k % (2 * 3 ^ N)) * dualWalkWeight p N 0 * vMinSyrL2P v_min p N ≤
        affineCorrB v_min p (N + 1) ((2 : ZMod (3 ^ (N + 1))) ^ k) 0) := by
  have hμnn := (vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).1
  have hBnn : ∀ (v_min N : ℕ) (α β : ZMod (3 ^ N)), 0 ≤ affineCorrB v_min p N α β := by
    intro v_min N α β; unfold affineCorrB
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => mul_nonneg (hμnn v_min N u) (hμnn v_min N _))
  have hB10 : ∀ (v_min N : ℕ), affineCorrB v_min p N 1 0 = vMinSyrL2P v_min p N := by
    intro v_min N; unfold affineCorrB vMinSyrL2P; congr 1
    refine Finset.sum_congr rfl fun u _ => by rw [one_mul, add_zero, sq]
  have hBt4 : ∀ (v_min N d : ℕ), affineCorrB v_min p N ((4 : ZMod (3 ^ N)) ^ d) (tFourIter N d 0) =
      displacedCorrA v_min p N d := by
    intro v_min N d; unfold affineCorrB displacedCorrA; congr 1
    refine Finset.sum_congr rfl fun u _ => by rw [← tFourIter_affine_w9]
  have hw_props : ∀ N : ℕ, (∀ j : ℕ, 0 < dualWalkWeight p N j) ∧
      ∑ j ∈ Finset.range (2 * 3 ^ N), dualWalkWeight p N j = 1 := by
    intro N
    have hr0 : 0 < 1 - p := by linarith
    have hr1 : 1 - p < 1 := by linarith
    have hden_pos : 0 < 1 - (1 - p) ^ (2 * 3 ^ N) := by
      have : (1 - p) ^ (2 * 3 ^ N) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
      linarith
    refine ⟨fun j => by unfold dualWalkWeight; positivity, ?_⟩
    unfold dualWalkWeight; rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hgeom : ∀ M : ℕ, p * ∑ j ∈ Finset.range M, (1 - p) ^ j = 1 - (1 - p) ^ M := by
      intro M; induction M with
      | zero => simp
      | succ M ihM =>
          rw [Finset.sum_range_succ, mul_add, ihM, pow_succ]; ring
    rw [hgeom (2 * 3 ^ N), inv_mul_cancel₀ hden_pos.ne']
  have hrec : ∀ (v_min N : ℕ) (α β : ZMod (3 ^ (N + 1))),
      affineCorrB v_min p (N + 1) α β =
        3 * ∑ j ∈ Finset.range (2 * 3 ^ N), ∑ j' ∈ Finset.range (2 * 3 ^ N),
          let α' := α * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ j
          let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β
          if c.val % 3 = 1 then
            dualWalkWeight p N j * dualWalkWeight p N j' *
              affineCorrB v_min p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
          else 0 := by
    intro v_min N α β
    have h3p : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
    have h3dvd : 3 ∣ 3 ^ (N + 1) := by rw [h3p]; exact dvd_mul_right 3 _
    have hμ_w : ∀ x : ZMod (3 ^ (N + 1)),
        vMinSyrMeasureP v_min p (N + 1) x =
          ∑ j ∈ Finset.range (2 * 3 ^ N), dualWalkWeight p N j *
            (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * x).val % 3 = 1 then
              vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ N)))
            else 0) := by
      intro x; dsimp only [vMinSyrMeasureP]; unfold vMinMarkovOpP dualWalkWeight
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    unfold affineCorrB
    simp_rw [hμ_w]
    have hprod_expand : ∀ u : ZMod (3 ^ (N + 1)),
        (∑ j ∈ Finset.range (2 * 3 ^ N), dualWalkWeight p N j *
            (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val % 3 = 1 then
              vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val / 3 : ℕ) : ZMod (3 ^ N)))
            else 0)) *
        (∑ j' ∈ Finset.range (2 * 3 ^ N), dualWalkWeight p N j' *
            (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val % 3 = 1 then
              vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val / 3 : ℕ) : ZMod (3 ^ N)))
            else 0)) =
        ∑ j ∈ Finset.range (2 * 3 ^ N), ∑ j' ∈ Finset.range (2 * 3 ^ N),
          dualWalkWeight p N j * dualWalkWeight p N j' *
            ((if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val % 3 = 1 then
                vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val / 3 : ℕ) : ZMod (3 ^ N)))
              else 0) *
             (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val % 3 = 1 then
                vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val / 3 : ℕ) : ZMod (3 ^ N)))
              else 0)) := by
      intro u; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
    simp_rw [hprod_expand]
    rw [Finset.sum_comm]
    have hswap2 :
        ∑ j ∈ Finset.range (2 * 3 ^ N), ∑ u : ZMod (3 ^ (N + 1)), ∑ j' ∈ Finset.range (2 * 3 ^ N),
          dualWalkWeight p N j * dualWalkWeight p N j' *
            ((if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val % 3 = 1 then
                vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val / 3 : ℕ) : ZMod (3 ^ N)))
              else 0) *
             (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val % 3 = 1 then
                vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val / 3 : ℕ) : ZMod (3 ^ N)))
              else 0)) =
        ∑ j ∈ Finset.range (2 * 3 ^ N), ∑ j' ∈ Finset.range (2 * 3 ^ N),
          dualWalkWeight p N j * dualWalkWeight p N j' *
            ∑ u : ZMod (3 ^ (N + 1)),
              (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val % 3 = 1 then
                vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val / 3 : ℕ) : ZMod (3 ^ N)))
              else 0) *
              (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val % 3 = 1 then
                vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val / 3 : ℕ) : ZMod (3 ^ N)))
              else 0) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ => by rw [← Finset.mul_sum]
    rw [hswap2]
    have h3cast : ((3 ^ (N + 1) : ℕ) : ℝ) = 3 * ((3 ^ N : ℕ) : ℝ) := by rw [h3p]; push_cast; rfl
    rw [h3cast, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    set α' : ZMod (3 ^ (N + 1)) := α * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ j
    set c : ZMod (3 ^ (N + 1)) := α' + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β
    have h2i_j : (2 : ZMod (3 ^ (N + 1))) ^ j * (inv2ModThreePow (N + 1)) ^ j = 1 := by
      rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
    have harg_eq : ∀ u : ZMod (3 ^ (N + 1)),
        (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β) =
          α' * ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β := by
      intro u; dsimp only [α']
      rw [pow_add (2 : ZMod (3 ^ (N + 1))) v_min j, pow_add (2 : ZMod (3 ^ (N + 1))) v_min j']
      calc (2 : ZMod (3 ^ (N + 1))) ^ v_min * 2 ^ j' * (α * u + β)
          = (α * 2 ^ j' * ((2 : ZMod (3 ^ (N + 1))) ^ j * (inv2ModThreePow (N + 1)) ^ j)) *
              ((2 : ZMod (3 ^ (N + 1))) ^ v_min * u) + 2 ^ v_min * 2 ^ j' * β := by rw [h2i_j, mul_one]; ring
        _ = _ := by ring
    let e := Equiv.ofBijective _ (mul_two_pow_bijective_w9 (N + 1) (v_min + j))
    have hreidx :
        ∑ u : ZMod (3 ^ (N + 1)),
          (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u).val / 3 : ℕ) : ZMod (3 ^ N)))
          else 0) *
          (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (α * u + β)).val / 3 : ℕ) : ZMod (3 ^ N)))
          else 0) =
        ∑ x : ZMod (3 ^ (N + 1)),
          (if x.val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((x.val / 3 : ℕ) : ZMod (3 ^ N)))
          else 0) *
          (if (α' * x + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val % 3 = 1 then
            vMinSyrMeasureP v_min p N ((((α' * x + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val / 3 : ℕ) : ZMod (3 ^ N)))
          else 0) := by
      refine Fintype.sum_equiv e _ _ fun u => ?_
      have he : e u = (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * u := rfl
      rw [he, harg_eq u]
    rw [hreidx]
    -- Restrict x to S1 = {3z + 1 : z ∈ ZMod (3^N)}!
    let S1 : Finset (ZMod (3 ^ (N + 1))) := Finset.univ.filter (fun x => x.val % 3 = 1)
    have hS1 :
        ∑ x : ZMod (3 ^ (N + 1)),
          (if x.val % 3 = 1 then
            vMinSyrMeasureP v_min p N (((x.val / 3 : ℕ) : ZMod (3 ^ N)))
          else 0) *
          (if (α' * x + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val % 3 = 1 then
            vMinSyrMeasureP v_min p N ((((α' * x + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val / 3 : ℕ) : ZMod (3 ^ N)))
          else 0) =
        ∑ z : ZMod (3 ^ N),
          vMinSyrMeasureP v_min p N z *
          (if (α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val % 3 = 1 then
            vMinSyrMeasureP v_min p N ((((α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val / 3 : ℕ) : ZMod (3 ^ N)))
          else 0) := by
      rw [← Finset.sum_subset (Finset.subset_univ S1)]
      · refine (Finset.sum_bij (fun (z : ZMod (3 ^ N)) _ => ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))) ?_ ?_ ?_ ?_).symm
        · intro z _; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : 3 * z.val + 1 < 3 ^ (N + 1) := by have := z.val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · intro z₁ _ z₂ _ h
          have hv := congrArg ZMod.val h
          have hlt1 : 3 * z₁.val + 1 < 3 ^ (N + 1) := by have := z₁.val_lt; omega
          have hlt2 : 3 * z₂.val + 1 < 3 ^ (N + 1) := by have := z₂.val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
          exact ZMod.val_injective _ (by omega)
        · intro x hx
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          refine ⟨((x.val / 3 : ℕ) : ZMod (3 ^ N)), Finset.mem_univ _, ?_⟩
          have hlt : x.val / 3 < 3 ^ N := by have := x.val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, show 3 * (x.val / 3) + 1 = x.val by omega, ZMod.natCast_zmod_val]
        · intro z _
          have hlt : 3 * z.val + 1 < 3 ^ (N + 1) := by have := z.val_lt; omega
          have hval : (((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))).val = 3 * z.val + 1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [hval, show (3 * z.val + 1) % 3 = 1 by omega, show (3 * z.val + 1) / 3 = z.val by omega,
            ZMod.natCast_zmod_val]
          simp only [↓reduceIte]
      · intro x _ hx_not
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx_not
        simp only [hx_not, ↓reduceIte, zero_mul]
    rw [hS1]
    have hlin_z : ∀ z : ZMod (3 ^ N),
        α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β =
          ((3 * (α'.val * z.val) + c.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      intro z
      calc α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β
          = 3 * (α' * ((z.val : ℕ) : ZMod (3 ^ (N + 1)))) + c := by dsimp only [c]; push_cast; ring
        _ = ((3 * (α'.val * z.val) + c.val : ℕ) : ZMod (3 ^ (N + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hmod3_z : ∀ z : ZMod (3 ^ N),
        (α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val % 3 =
          c.val % 3 := by
      intro z; rw [hlin_z z, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
    by_cases hc1 : c.val % 3 = 1
    · simp only [hc1, ↓reduceIte]
      have hdiv3_z : ∀ z : ZMod (3 ^ N),
          ((((α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val / 3 : ℕ) : ZMod (3 ^ N))) =
            ((α'.val : ℕ) : ZMod (3 ^ N)) * z + ((c.val / 3 : ℕ) : ZMod (3 ^ N)) := by
        intro z; rw [hlin_z z, ZMod.val_natCast]
        set q := α'.val * z.val + c.val / 3
        have hq_eq : 3 * (α'.val * z.val) + c.val = 3 * q + 1 := by dsimp only [q]; omega
        have hmod_div : (3 * q + 1) % 3 ^ (N + 1) / 3 = q % 3 ^ N := by
          have hdm := Nat.div_add_mod q (3 ^ N)
          have hlt : 3 * (q % 3 ^ N) + 1 < 3 ^ (N + 1) := by
            have := Nat.mod_lt q (show 0 < 3 ^ N by positivity); omega
          have heq : 3 * q + 1 = 3 * (q % 3 ^ N) + 1 + 3 ^ (N + 1) * (q / 3 ^ N) := by rw [h3p]; nlinarith
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]; omega
        rw [hq_eq, hmod_div]
        apply ZMod.val_injective
        have hR : ((α'.val : ℕ) : ZMod (3 ^ N)) * z + ((c.val / 3 : ℕ) : ZMod (3 ^ N)) =
            ((q : ℕ) : ZMod (3 ^ N)) := by dsimp only [q]; push_cast; rw [ZMod.natCast_zmod_val]
        rw [hR, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod]
      have hsum_eq :
          ∑ z : ZMod (3 ^ N),
            vMinSyrMeasureP v_min p N z *
              (if (α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val % 3 = 1 then
                vMinSyrMeasureP v_min p N ((((α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val / 3 : ℕ) : ZMod (3 ^ N)))
              else 0) =
          ∑ z : ZMod (3 ^ N),
            vMinSyrMeasureP v_min p N z *
              vMinSyrMeasureP v_min p N (((α'.val : ℕ) : ZMod (3 ^ N)) * z + ((c.val / 3 : ℕ) : ZMod (3 ^ N))) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hmod3_z z]; simp only [hc1, ↓reduceIte]; rw [hdiv3_z z]
      rw [hsum_eq]; ring
    · simp only [hc1, ↓reduceIte]
      have hzero : ∀ z ∈ (Finset.univ : Finset (ZMod (3 ^ N))),
          vMinSyrMeasureP v_min p N z *
            (if (α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val % 3 = 1 then
              vMinSyrMeasureP v_min p N ((((α' * ((3 * z.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * β).val / 3 : ℕ) : ZMod (3 ^ N)))
            else 0) = 0 := by
        intro z _; rw [hmod3_z z]; simp only [hc1, ↓reduceIte, mul_zero]
      rw [Finset.sum_eq_zero hzero, mul_zero, mul_zero]
  have hjump : ∀ (v_min N k : ℕ),
      3 * dualWalkWeight p N (k % (2 * 3 ^ N)) * dualWalkWeight p N 0 * vMinSyrL2P v_min p N ≤
        affineCorrB v_min p (N + 1) ((2 : ZMod (3 ^ (N + 1))) ^ k) 0 := by
    intro v_min N k
    rw [hrec v_min N ((2 : ZMod (3 ^ (N + 1))) ^ k) 0]
    set j0 := k % (2 * 3 ^ N)
    have hj0_mem : j0 ∈ Finset.range (2 * 3 ^ N) := Finset.mem_range.mpr (Nat.mod_lt k (by positivity))
    have h0_mem : (0 : ℕ) ∈ Finset.range (2 * 3 ^ N) := Finset.mem_range.mpr (by positivity)
    have hterm_nn : ∀ j j' : ℕ,
        0 ≤ (let α' := (2 : ZMod (3 ^ (N + 1))) ^ k * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ j
             let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (0 : ZMod (3 ^ (N + 1)))
             if c.val % 3 = 1 then
               dualWalkWeight p N j * dualWalkWeight p N j' *
                 affineCorrB v_min p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
             else 0) := by
      intro j j'; dsimp only; split_ifs
      · exact mul_nonneg (mul_nonneg ((hw_props N).1 j).le ((hw_props N).1 j').le) (hBnn v_min N _ _)
      · exact le_rfl
    have hle1 :
        (let α' := (2 : ZMod (3 ^ (N + 1))) ^ k * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ j0
         let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 0) * (0 : ZMod (3 ^ (N + 1)))
         if c.val % 3 = 1 then
           dualWalkWeight p N j0 * dualWalkWeight p N 0 *
             affineCorrB v_min p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
         else 0) ≤
        ∑ j ∈ Finset.range (2 * 3 ^ N), ∑ j' ∈ Finset.range (2 * 3 ^ N),
          let α' := (2 : ZMod (3 ^ (N + 1))) ^ k * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ j
          let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + j') * (0 : ZMod (3 ^ (N + 1)))
          if c.val % 3 = 1 then
            dualWalkWeight p N j * dualWalkWeight p N j' *
              affineCorrB v_min p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
          else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun j' _ => hterm_nn j j') hj0_mem)
      exact Finset.single_le_sum (fun j' _ => hterm_nn j0 j') h0_mem
    have h2ord : (2 : ZMod (3 ^ (N + 1))) ^ (2 * 3 ^ N) = 1 := by
      calc (2 : ZMod (3 ^ (N + 1))) ^ (2 * 3 ^ N)
          = ((2 : ZMod (3 ^ (N + 1))) ^ (3 ^ N)) ^ 2 := by rw [mul_comm, pow_mul]
        _ = (-1) ^ 2 := by rw [two_pow_three_pow_eq_neg_one N]
        _ = 1 := by norm_num
    have h2k_eq : (2 : ZMod (3 ^ (N + 1))) ^ k = (2 : ZMod (3 ^ (N + 1))) ^ j0 := by
      have hdm := Nat.div_add_mod k (2 * 3 ^ N)
      conv_lhs => rw [← hdm]
      rw [pow_add (2 : ZMod (3 ^ (N + 1))), pow_mul, h2ord, one_pow, one_mul]
    have hα'_eq : (2 : ZMod (3 ^ (N + 1))) ^ k * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ j0 = 1 := by
      rw [pow_zero, mul_one, h2k_eq, ← mul_pow, two_mul_inv2ModThreePow, one_pow]
    have hc_eq : (1 : ZMod (3 ^ (N + 1))) + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 0) * (0 : ZMod (3 ^ (N + 1))) = 1 := by
      rw [mul_zero, add_zero]
    have h1val : (1 : ZMod (3 ^ (N + 1))).val = 1 := by
      have hgt1 : 1 < 3 ^ (N + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact @ZMod.val_one (3 ^ (N + 1)) ⟨hgt1⟩
    have hval_eval :
        (let α' := (2 : ZMod (3 ^ (N + 1))) ^ k * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ j0
         let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 0) * (0 : ZMod (3 ^ (N + 1)))
         if c.val % 3 = 1 then
           dualWalkWeight p N j0 * dualWalkWeight p N 0 *
             affineCorrB v_min p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
         else 0) =
        dualWalkWeight p N j0 * dualWalkWeight p N 0 * vMinSyrL2P v_min p N := by
      dsimp only
      rw [hα'_eq, hc_eq, h1val, show (1 : ℕ) % 3 = 1 by decide, show (1 : ℕ) / 3 = 0 by decide,
        Nat.cast_one, Nat.cast_zero, hB10]
      simp only [↓reduceIte]
    rw [hval_eval] at hle1
    linarith
  exact ⟨hBnn, hB10, hBt4, hw_props, hrec, hjump⟩

-- ============================================================================
-- §3. `[JG1B]` + `[JH1A]` `6`-LINE EXACT `2`-ADIC INVARIANT TRAP `Ω_{≥1}` &
--     UNIVERSAL ZERO DISPLACED-`ℚ`-COLLISION THEOREM VS `SHIFT` SHATTERING
-- ============================================================================

/-- Elementary `2`-adic valuation predicate on `ℚ`: `β` has exact `2`-adic valuation `v : ℤ` iff
`β = 2^v · (a / b)` with `a : ℤ` odd and `b : ℕ` odd. -/
def HasTwoVal (β : ℚ) (v : ℤ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Odd a ∧ Odd b ∧ β = (2 : ℚ) ^ v * ((a : ℚ) / (b : ℚ))

/-- The exact `2`-adic invariant trap `Ω_{≥1} ⊂ ℤ × ℚ`:
`β ≠ 0` with `v_2(β) ≥ 0` whenever `k ≥ 0`, and `v_2(β) = k` whenever `k < 0`. -/
def InTwoAdicTrap (k : ℤ) (β : ℚ) : Prop :=
  ∃ v : ℤ, HasTwoVal β v ∧ (0 ≤ k → 0 ≤ v) ∧ (k < 0 → v = k)

/-- Exact rational dual affine step `(k, β) ↦ (k + V - V', (2^{k + V - V'} + 2^V β - 1) / 3)`. -/
def dualAffineStepQ (V V' : ℕ) (k : ℤ) (β : ℚ) : ℤ × ℚ :=
  let k' : ℤ := k + (V : ℤ) - (V' : ℤ)
  (k', ((2 : ℚ) ^ k' + (2 : ℚ) ^ V * β - 1) / 3)

private theorem hasTwoVal_ne_zero_w9 {β : ℚ} {v : ℤ} (h : HasTwoVal β v) : β ≠ 0 := by
  rcases h with ⟨a, b, ha, hb, rfl⟩
  have ha0 : (a : ℚ) ≠ 0 := by
    intro h0; have : a = 0 := Int.cast_eq_zero.mp h0
    rcases ha with ⟨m, hm⟩; omega
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := Nat.cast_eq_zero.mp h0
    rcases hb with ⟨m, hm⟩; omega
  exact mul_ne_zero (zpow_ne_zero v (by norm_num)) (div_ne_zero ha0 hb0)

private theorem hasTwoVal_neg_w9 {β : ℚ} {v : ℤ} (h : HasTwoVal β v) : HasTwoVal (-β) v := by
  rcases h with ⟨a, b, ha, hb, rfl⟩
  refine ⟨-a, b, ?_, hb, ?_⟩
  · rcases ha with ⟨m, rfl⟩; exact ⟨-m - 1, by ring⟩
  · push_cast; ring

private theorem hasTwoVal_mul_zpow_w9 {β : ℚ} {v : ℤ} (h : HasTwoVal β v) (m : ℤ) :
    HasTwoVal ((2 : ℚ) ^ m * β) (m + v) := by
  rcases h with ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, ha, hb, by rw [← mul_assoc, ← zpow_add₀ (by norm_num)]⟩

private theorem hasTwoVal_div_three_w9 {β : ℚ} {v : ℤ} (h : HasTwoVal β v) :
    HasTwoVal (β / 3) v := by
  rcases h with ⟨a, b, ha, hb, rfl⟩
  refine ⟨a, 3 * b, ha, Odd.mul ⟨1, rfl⟩ hb, ?_⟩
  push_cast; ring

private theorem hasTwoVal_zpow_w9 (v : ℤ) : HasTwoVal ((2 : ℚ) ^ v) v :=
  ⟨1, 1, ⟨0, rfl⟩, ⟨0, rfl⟩, by simp⟩

private theorem hasTwoVal_add_of_lt_w9 {x y : ℚ} {v₁ v₂ : ℤ}
    (hx : HasTwoVal x v₁) (hy : HasTwoVal y v₂) (hlt : v₁ < v₂) :
    HasTwoVal (x + y) v₁ := by
  rcases hx with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
  rcases hy with ⟨a₂, b₂, ha₂, hb₂, rfl⟩
  set d : ℕ := (v₂ - v₁).toNat
  have hd_pos : 1 ≤ d := by dsimp only [d]; omega
  have hv2_eq : v₂ = v₁ + (d : ℤ) := by dsimp only [d]; omega
  have hb1_ne : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := Nat.cast_eq_zero.mp h0; rcases hb₁ with ⟨m, hm⟩; omega
  have hb2_ne : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := Nat.cast_eq_zero.mp h0; rcases hb₂ with ⟨m, hm⟩; omega
  have hodd_num : Odd (a₁ * (b₂ : ℤ) + (2 : ℤ) ^ d * a₂ * (b₁ : ℤ)) := by
    rcases ha₁ with ⟨m₁, rfl⟩
    rcases hb₂ with ⟨k₂, rfl⟩
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    refine ⟨(2 * m₁ + 1) * (k₂ : ℤ) + m₁ + (2 : ℤ) ^ d' * a₂ * (b₁ : ℤ), ?_⟩
    rw [hd', pow_succ]; push_cast; ring
  refine ⟨a₁ * (b₂ : ℤ) + (2 : ℤ) ^ d * a₂ * (b₁ : ℤ), b₁ * b₂, hodd_num, hb₁.mul hb₂, ?_⟩
  rw [hv2_eq, zpow_add₀ (by norm_num), zpow_natCast]
  push_cast
  field_simp [hb1_ne, hb2_ne]

/-- **EXACT `2`-ADIC INVARIANT TRAP `Ω_{≥1}` & `SHIFT` STEP-`2` SHATTERING (`[JH1A]`)**:
1. Every `T_4^d` (`d ≥ 1`) lies in `Ω_{≥1}`,
2. `Ω_{≥1}` is `100%` disjoint from `{β = 0}`,
3. **Forward Invariance**: For EVERY `V ≥ 1, V' ≥ 1`, `(k, β) ∈ Ω_{≥1} ⇒ dualAffineStepQ V V' k β ∈ Ω_{≥1}`,
4. **`SHIFT` Step-`2` Shattering**: `(2, 1) ∈ Ω_{≥1} →^{(1, 4)} (-1, 1/2) ∈ Ω_{≥1} →^{(0, 0)} (-1, 0) ∉ Ω_{≥1}`! -/
theorem two_adic_trap_omega_invariance_and_shift_step2_shattering :
    (∀ d : ℕ, 1 ≤ d → InTwoAdicTrap (2 * (d : ℤ)) (((4 ^ d - 1 : ℕ) : ℚ) / 3)) ∧
    (∀ k : ℤ, ¬ InTwoAdicTrap k 0) ∧
    (∀ {V V' : ℕ} {k : ℤ} {β : ℚ}, 1 ≤ V → 1 ≤ V' → InTwoAdicTrap k β →
      InTwoAdicTrap (dualAffineStepQ V V' k β).1 (dualAffineStepQ V V' k β).2) ∧
    (InTwoAdicTrap 2 1 ∧
      dualAffineStepQ 1 4 2 1 = (-1, 1 / 2) ∧
      InTwoAdicTrap (-1) (1 / 2) ∧
      dualAffineStepQ 0 0 (-1) (1 / 2) = (-1, 0) ∧
      ¬ InTwoAdicTrap (-1) 0) := by
  have hT4_in : ∀ d : ℕ, 1 ≤ d → InTwoAdicTrap (2 * (d : ℤ)) (((4 ^ d - 1 : ℕ) : ℚ) / 3) := by
    intro d hd
    have h4odd : Odd (4 ^ d - 1 : ℕ) := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
      have h4p : 1 ≤ 4 ^ (d' + 1) := Nat.one_le_pow _ _ (by decide)
      refine ⟨2 * 4 ^ d' - 1, ?_⟩
      have : 4 ^ (d' + 1) = 4 * 4 ^ d' := pow_succ' 4 d'
      have hpos : 1 ≤ 4 ^ d' := Nat.one_le_pow _ _ (by decide)
      omega
    have hval0 : HasTwoVal (((4 ^ d - 1 : ℕ) : ℚ) / 3) 0 := by
      refine ⟨((4 ^ d - 1 : ℕ) : ℤ), 3, ?_, ⟨1, rfl⟩, ?_⟩
      · rcases h4odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      · simp
    exact ⟨0, hval0, fun _ => le_rfl, fun h => by omega⟩
  have hdisj : ∀ k : ℤ, ¬ InTwoAdicTrap k 0 := by
    intro k ⟨v, hv, _, _⟩
    exact hasTwoVal_ne_zero_w9 hv rfl
  have hinv : ∀ {V V' : ℕ} {k : ℤ} {β : ℚ}, 1 ≤ V → 1 ≤ V' → InTwoAdicTrap k β →
      InTwoAdicTrap (dualAffineStepQ V V' k β).1 (dualAffineStepQ V V' k β).2 := by
    intro V V' k β hV hV' ⟨v, hv, hpos, hneg⟩
    dsimp only [dualAffineStepQ]
    set k' : ℤ := k + (V : ℤ) - (V' : ℤ)
    have h2Vβ : HasTwoVal ((2 : ℚ) ^ (V : ℤ) * β) ((V : ℤ) + v) := hasTwoVal_mul_zpow_w9 hv (V : ℤ)
    have h2V_eq : (2 : ℚ) ^ V * β = (2 : ℚ) ^ (V : ℤ) * β := by rw [zpow_natCast]
    have hneg1 : HasTwoVal (-1 : ℚ) 0 := by
      have h := hasTwoVal_neg_w9 (hasTwoVal_zpow_w9 0)
      simpa using h
    rcases lt_trichotomy k' 0 with hk_neg | hk_zero | hk_pos
    · have hVv_gt : k' < (V : ℤ) + v := by
        by_cases hk0 : 0 ≤ k
        · have := hpos hk0; omega
        · have := hneg (by omega); omega
      have hsum1 : HasTwoVal ((2 : ℚ) ^ k' + (2 : ℚ) ^ V * β) k' := by
        rw [h2V_eq]; exact hasTwoVal_add_of_lt_w9 (hasTwoVal_zpow_w9 k') h2Vβ hVv_gt
      have hsum2 : HasTwoVal (((2 : ℚ) ^ k' + (2 : ℚ) ^ V * β) + (-1)) k' :=
        hasTwoVal_add_of_lt_w9 hsum1 hneg1 hk_neg
      have hβ' : HasTwoVal (((2 : ℚ) ^ k' + (2 : ℚ) ^ V * β - 1) / 3) k' := by
        rw [show (2 : ℚ) ^ k' + (2 : ℚ) ^ V * β - 1 = ((2 : ℚ) ^ k' + (2 : ℚ) ^ V * β) + (-1) by ring]
        exact hasTwoVal_div_three_w9 hsum2
      exact ⟨k', hβ', fun h => by omega, fun _ => rfl⟩
    · have hVv_nn : 0 ≤ (V : ℤ) + v := by
        by_cases hk0 : 0 ≤ k
        · have := hpos hk0; omega
        · have := hneg (by omega); omega
      have hβ'_eq : ((2 : ℚ) ^ k' + (2 : ℚ) ^ V * β - 1) / 3 = ((2 : ℚ) ^ (V : ℤ) * β) / 3 := by
        rw [hk_zero, zpow_zero, h2V_eq]; ring
      rw [hβ'_eq]
      exact ⟨(V : ℤ) + v, hasTwoVal_div_three_w9 h2Vβ, fun _ => hVv_nn, fun h => by omega⟩
    · have hVv_pos : 0 < (V : ℤ) + v := by
        by_cases hk0 : 0 ≤ k
        · have := hpos hk0; omega
        · have := hneg (by omega); omega
      have hsum1 : HasTwoVal ((-1 : ℚ) + (2 : ℚ) ^ k') 0 :=
        hasTwoVal_add_of_lt_w9 hneg1 (hasTwoVal_zpow_w9 k') hk_pos
      have hsum2 : HasTwoVal (((-1 : ℚ) + (2 : ℚ) ^ k') + (2 : ℚ) ^ V * β) 0 := by
        rw [h2V_eq]; exact hasTwoVal_add_of_lt_w9 hsum1 h2Vβ hVv_pos
      have hβ' : HasTwoVal (((2 : ℚ) ^ k' + (2 : ℚ) ^ V * β - 1) / 3) 0 := by
        rw [show (2 : ℚ) ^ k' + (2 : ℚ) ^ V * β - 1 = ((-1 : ℚ) + (2 : ℚ) ^ k') + (2 : ℚ) ^ V * β by ring]
        exact hasTwoVal_div_three_w9 hsum2
      exact ⟨0, hβ', fun _ => le_rfl, fun h => by omega⟩
  refine ⟨hT4_in, hdisj, hinv, ?_, ?_, ?_, ?_, hdisj (-1)⟩
  · exact ⟨0, by simpa using hasTwoVal_zpow_w9 0, fun _ => le_rfl, fun h => by omega⟩
  · unfold dualAffineStepQ; norm_num
  · exact ⟨-1, by simpa using hasTwoVal_zpow_w9 (-1), fun h => by omega, fun _ => rfl⟩
  · unfold dualAffineStepQ; norm_num

/-- Exact rational Syracuse word map `X_N(v) ∈ ℚ` defined recursively by
`X_0 = 0`, `X_{N+1}(v) = (3 X_N(v|_N) + 1) / 2^{v_N}`. -/
def syrWordRat : {N : ℕ} → (Fin N → ℕ) → ℚ
  | 0, _ => 0
  | N + 1, v => (3 * syrWordRat (fun i : Fin N => v i.castSucc) + 1) / (2 : ℚ) ^ (v (Fin.last N))

/-- **UNIVERSAL ZERO DISPLACED-`ℚ`-COLLISION THEOREM VS `SHIFT` `L = 2, 3` EXPLOSION (`[JG1B]` + `[JH1A]`)**:
1. **`8`-Line Universal Zero Displaced-`ℚ`-Collision Theorem**: For EVERY `v_min ≥ 1`, EVERY `N ≥ 1`,
   EVERY `k : ℤ`, EVERY `c ∈ ℤ_{(2)} \ {0}` (`HasTwoVal c vc` with `0 ≤ vc`), and EVERY words `v, w : Fin N → ℕ`
   with `∀ i, v_min ≤ v i ∧ v_min ≤ w i`: **`syrWordRat v ≠ 2^k * syrWordRat w + c`**!
2. **Exact `T_4^d` Displaced-Collision Corollary**: For EVERY `v_min ≥ 1`, `N ≥ 1`, `d ≥ 1`, and ALL words `v, w`:
   **`syrWordRat v ≠ 4^d * syrWordRat w + (4^d - 1) / 3`**!
3. **Brutal `SHIFT` (`v_min = 0`) Explosion at `L = 2` and `L = 3`**:
   `syrWordRat ![0, 1] = 4 * syrWordRat ![0, 4] + 1 = 2` AND
   `syrWordRat ![1, 0, 1] = 4 * syrWordRat ![0, 0, 4] + 1`! -/
theorem universal_zero_displaced_rat_collision_vs_shift_L2_explosion :
    (∀ {v_min N : ℕ}, 1 ≤ v_min → 1 ≤ N →
      ∀ (k : ℤ) (c : ℚ) (vc : ℤ), 0 ≤ vc → HasTwoVal c vc →
      ∀ (v w : Fin N → ℕ), (∀ i, v_min ≤ v i) → (∀ i, v_min ≤ w i) →
        syrWordRat v ≠ (2 : ℚ) ^ k * syrWordRat w + c) ∧
    (∀ {v_min N d : ℕ}, 1 ≤ v_min → 1 ≤ N → 1 ≤ d →
      ∀ (v w : Fin N → ℕ), (∀ i, v_min ≤ v i) → (∀ i, v_min ≤ w i) →
        syrWordRat v ≠ (4 : ℚ) ^ d * syrWordRat w + ((4 ^ d - 1 : ℕ) : ℚ) / 3) ∧
    (syrWordRat (![0, 1] : Fin 2 → ℕ) = 4 * syrWordRat (![0, 4] : Fin 2 → ℕ) + 1 ∧
      syrWordRat (![0, 1] : Fin 2 → ℕ) = 2 ∧
      syrWordRat (![1, 0, 1] : Fin 3 → ℕ) = 4 * syrWordRat (![0, 0, 4] : Fin 3 → ℕ) + 1) := by
  have htrap := two_adic_trap_omega_invariance_and_shift_step2_shattering
  -- Core backward induction: no pair of words (v, w) with v_i, w_i ≥ 1 satisfies X_N(v) = 2^k X_N(w) + β for (k, β) ∈ Ω_{≥1}!
  have hno_trap : ∀ (N : ℕ) (k : ℤ) (β : ℚ), InTwoAdicTrap k β →
      ∀ (v w : Fin N → ℕ), (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ w i) →
        syrWordRat v ≠ (2 : ℚ) ^ k * syrWordRat w + β := by
    intro N
    induction N with
    | zero =>
        intro k β htr v w _ _ heq
        simp only [syrWordRat, mul_zero, zero_add] at heq
        exact htrap.2.1 k (heq ▸ htr)
    | succ N ih =>
        intro k β htr v w hv hw heq
        set V := v (Fin.last N)
        set V' := w (Fin.last N)
        set v' : Fin N → ℕ := fun i => v i.castSucc
        set w' : Fin N → ℕ := fun i => w i.castSucc
        have hV : 1 ≤ V := hv (Fin.last N)
        have hV' : 1 ≤ V' := hw (Fin.last N)
        have hstep_tr := htrap.2.2.1 hV hV' htr
        have hstep_eq : syrWordRat v' =
            (2 : ℚ) ^ (dualAffineStepQ V V' k β).1 * syrWordRat w' + (dualAffineStepQ V V' k β).2 := by
          change (3 * syrWordRat v' + 1) / (2 : ℚ) ^ V =
            (2 : ℚ) ^ k * ((3 * syrWordRat w' + 1) / (2 : ℚ) ^ V') + β at heq
          dsimp only [dualAffineStepQ]
          have h2V : (2 : ℚ) ^ V ≠ 0 := by positivity
          have h2V' : (2 : ℚ) ^ V' ≠ 0 := by positivity
          have hpow : (2 : ℚ) ^ (k + (V : ℤ) - (V' : ℤ)) =
              (2 : ℚ) ^ k * (2 : ℚ) ^ V / (2 : ℚ) ^ V' := by
            rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
          have hmul := congrArg (· * (2 : ℚ) ^ V) heq
          rw [div_mul_cancel₀ _ h2V] at hmul
          rw [hpow]
          field_simp [h2V'] at hmul ⊢
          linarith
        exact ih _ _ hstep_tr v' w' (fun i => hv i.castSucc) (fun i => hw i.castSucc) hstep_eq
  have huniv : ∀ {v_min N : ℕ}, 1 ≤ v_min → 1 ≤ N →
      ∀ (k : ℤ) (c : ℚ) (vc : ℤ), 0 ≤ vc → HasTwoVal c vc →
      ∀ (v w : Fin N → ℕ), (∀ i, v_min ≤ v i) → (∀ i, v_min ≤ w i) →
        syrWordRat v ≠ (2 : ℚ) ^ k * syrWordRat w + c := by
    intro v_min N hvm _ k c vc hvc hc v w hv hw heq
    have hv1 : ∀ i, 1 ≤ v i := fun i => le_trans hvm (hv i)
    have hw1 : ∀ i, 1 ≤ w i := fun i => le_trans hvm (hw i)
    by_cases hk : 0 ≤ k
    · exact hno_trap N k c ⟨vc, hc, fun _ => hvc, fun h => by omega⟩ v w hv1 hw1 heq
    · -- Swap v and w: X_N(w) = 2^{-k} X_N(v) + (-2^{-k} c) with -k > 0 and v_2(-2^{-k} c) = -k + vc > 0!
      have hswap : syrWordRat w = (2 : ℚ) ^ (-k) * syrWordRat v + (-(2 : ℚ) ^ (-k) * c) := by
        have hmul := congrArg ((2 : ℚ) ^ (-k) * ·) heq
        rw [mul_add, ← mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, one_mul] at hmul
        linarith
      have hc' : HasTwoVal (-(2 : ℚ) ^ (-k) * c) (-k + vc) := by
        rw [show -(2 : ℚ) ^ (-k) * c = -((2 : ℚ) ^ (-k) * c) by ring]
        exact hasTwoVal_neg_w9 (hasTwoVal_mul_zpow_w9 hc (-k))
      exact hno_trap N (-k) (-(2 : ℚ) ^ (-k) * c)
        ⟨-k + vc, hc', fun _ => by omega, fun h => by omega⟩ w v hw1 hv1 hswap
  refine ⟨huniv, ?_, ?_, ?_, ?_⟩
  · intro v_min N d hvm hN hd v w hv hw heq
    have h4_eq : (4 : ℚ) ^ d = (2 : ℚ) ^ (2 * (d : ℤ)) := by
      rw [show (2 : ℤ) * (d : ℤ) = ((2 * d : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_mul]
      norm_num
    rw [h4_eq] at heq
    exact hno_trap N (2 * (d : ℤ)) (((4 ^ d - 1 : ℕ) : ℚ) / 3) (htrap.1 d hd) v w
      (fun i => le_trans hvm (hv i)) (fun i => le_trans hvm (hw i)) heq
  · norm_num [syrWordRat]
  · norm_num [syrWordRat]
  · norm_num [syrWordRat]

-- ============================================================================
-- §4. `[JH1B]` ALL-`m ≥ 1` & ALL-`p ∈ (0, 1)` DUAL-WALK MAX-BELLMAN BARRIER #12
--     & WAVE 9 MASTER CAPSTONE
-- ============================================================================

/-- Exact `1`-step untruncated dual-walk lift operator at level `m`, mapping
`φ : ZMod (3^m) → ZMod (3^m) → ℝ` to a function on lifted pairs `(α_u, β_u) : ZMod (3^(m+1))`. -/
noncomputable def dualWalkLiftOp (v_min : ℕ) (p : ℝ) (m : ℕ)
    (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (α_u β_u : ZMod (3 ^ (m + 1))) : ℝ :=
  3 * ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
    let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
    let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
    if c.val % 3 = 1 then
      dualWalkWeight p m j * dualWalkWeight p m j' *
        φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
    else 0

/-- Exact `9`-lift average dual-walk operator `T_avg` on `ZMod (3^m) × ZMod (3^m)`. -/
noncomputable def dualWalkAvgOp (v_min : ℕ) (p : ℝ) (m : ℕ)
    (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (α β : ZMod (3 ^ m)) : ℝ :=
  (1 / 9 : ℝ) * ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
    dualWalkLiftOp v_min p m φ
      ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
      ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))

private theorem dualWalkAvgOp_col_stoch_w9 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v_min m : ℕ) (hm : 1 ≤ m) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) :
    ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => α.val % 3 ≠ 0),
      ∑ β : ZMod (3 ^ m), dualWalkAvgOp v_min p m φ α β =
    ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => α.val % 3 ≠ 0),
      ∑ β : ZMod (3 ^ m), φ α β := by
  have hrec_all := exact_dual_affine_walk_recursion hp0 hp1
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have h3dvd_m : 3 ∣ 3 ^ m := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ']; exact dvd_mul_right 3 _
  have h3dvd_m1 : 3 ∣ 3 ^ (m + 1) := by rw [h3p]; exact dvd_mul_right 3 _
  let Um : Finset (ZMod (3 ^ m)) := Finset.univ.filter (fun α => α.val % 3 ≠ 0)
  let Um1 : Finset (ZMod (3 ^ (m + 1))) := Finset.univ.filter (fun α => α.val % 3 ≠ 0)
  have hfib_all : ∀ G : ZMod (3 ^ (m + 1)) → ℝ,
      ∑ β : ZMod (3 ^ m), ∑ ℓ₂ : Fin 3, G ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
        ∑ β_u : ZMod (3 ^ (m + 1)), G β_u := by
    intro G
    let e : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
      { toFun := fun bℓ => ((bℓ.1.val + bℓ.2.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
        invFun := fun x => (((x.val : ℕ) : ZMod (3 ^ m)),
          ⟨x.val / 3 ^ m, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact x.val_lt)⟩)
        left_inv := fun ⟨b, ℓ⟩ => by
          dsimp only
          have hlt : b.val + ℓ.val * 3 ^ m < 3 ^ (m + 1) := by
            have h1 : (ℓ.val + 1) * 3 ^ m ≤ 3 * 3 ^ m := Nat.mul_le_mul_right _ ℓ.isLt
            nlinarith [b.val_lt, h3p]
          apply Prod.ext
          · apply ZMod.val_injective
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
              add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.val_lt]
          · apply Fin.ext; dsimp only
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
              add_comm, mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt b.val_lt, add_zero]
        right_inv := fun x => by
          dsimp only
          have hmod : ((x.val : ℕ) : ZMod (3 ^ m)).val = x.val % 3 ^ m := by rw [ZMod.val_natCast]
          rw [hmod]
          have hdm := Nat.div_add_mod x.val (3 ^ m)
          rw [show x.val % 3 ^ m + x.val / 3 ^ m * 3 ^ m = x.val by linarith, ZMod.natCast_zmod_val] }
    rw [← Fintype.sum_prod_type (fun bℓ : ZMod (3 ^ m) × Fin 3 => G ((bℓ.1.val + bℓ.2.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hfib_U : ∀ G : ZMod (3 ^ (m + 1)) → ℝ,
      ∑ α ∈ Um, ∑ ℓ₁ : Fin 3, G ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
        ∑ α_u ∈ Um1, G α_u := by
    intro G
    have hfilt_L :
        ∑ α ∈ Um, ∑ ℓ₁ : Fin 3, G ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
        ∑ α : ZMod (3 ^ m), ∑ ℓ₁ : Fin 3,
          if (((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val % 3 ≠ 0) then
            G ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hmod3 : ∀ ℓ₁ : Fin 3,
          (((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val % 3) = α.val % 3 := by
        intro ℓ₁
        have hlt : α.val + ℓ₁.val * 3 ^ m < 3 ^ (m + 1) := by
          have h1 : (ℓ₁.val + 1) * 3 ^ m ≤ 3 * 3 ^ m := Nat.mul_le_mul_right _ ℓ₁.isLt
          nlinarith [α.val_lt, h3p]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        obtain ⟨q, hq⟩ := h3dvd_m
        have hmul3 : ℓ₁.val * 3 ^ m = 3 * (ℓ₁.val * q) := by nlinarith
        rw [hmul3, Nat.add_mul_mod_self_left]
      by_cases hα : α.val % 3 = 0
      · simp only [hα, ne_eq, not_true_eq_false, ↓reduceIte]
        symm; refine Finset.sum_eq_zero fun ℓ₁ _ => by rw [hmod3 ℓ₁, hα]; simp only [not_true_eq_false, ↓reduceIte]
      · simp only [ne_eq, hα, not_false_eq_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun ℓ₁ _ => by rw [hmod3 ℓ₁]; simp only [hα, not_false_eq_true, ↓reduceIte]
    rw [hfilt_L, hfib_all (fun x => if x.val % 3 ≠ 0 then G x else 0), ← Finset.sum_filter]
  -- Collapse the 9-lift average sum onto (Um1 × ZMod (3^(m+1)))!
  have havg_collapse :
      ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), dualWalkAvgOp v_min p m φ α β =
      (1 / 9 : ℝ) * ∑ α_u ∈ Um1, ∑ β_u : ZMod (3 ^ (m + 1)), dualWalkLiftOp v_min p m φ α_u β_u := by
    unfold dualWalkAvgOp
    simp_rw [← Finset.mul_sum]
    congr 1
    have hswap : ∀ α : ZMod (3 ^ m),
        ∑ β : ZMod (3 ^ m), ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
          dualWalkLiftOp v_min p m φ
            ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
            ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
        ∑ ℓ₁ : Fin 3, ∑ β_u : ZMod (3 ^ (m + 1)),
          dualWalkLiftOp v_min p m φ ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) β_u := by
      intro α; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ₁ _ => hfib_all _
    simp_rw [hswap]
    exact hfib_U (fun α_u => ∑ β_u : ZMod (3 ^ (m + 1)), dualWalkLiftOp v_min p m φ α_u β_u)
  change ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), dualWalkAvgOp v_min p m φ α β = ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β
  rw [havg_collapse]
  unfold dualWalkLiftOp
  simp_rw [← Finset.mul_sum]
  -- Swap ∑ α_u ∈ Um1, ∑ β_u inside ∑ j, ∑ j'!
  have hinner_eval : ∀ (j j' : ℕ),
      ∑ α_u ∈ Um1, ∑ β_u : ZMod (3 ^ (m + 1)),
        (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
         let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
         if c.val % 3 = 1 then
           dualWalkWeight p m j * dualWalkWeight p m j' *
             φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
         else 0) =
      3 * (dualWalkWeight p m j * dualWalkWeight p m j') *
        ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β := by
    intro j j'
    -- Inner sum over β_u: reindex β_u ↦ c = α' + 2^{v_min + j'} β_u, then restrict to S1!
    have hβ_sum : ∀ α_u : ZMod (3 ^ (m + 1)),
        ∑ β_u : ZMod (3 ^ (m + 1)),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             dualWalkWeight p m j * dualWalkWeight p m j' *
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) =
        dualWalkWeight p m j * dualWalkWeight p m j' *
          ∑ β' : ZMod (3 ^ m),
            φ (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val : ℕ) : ZMod (3 ^ m)) β' := by
      intro α_u
      set α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
      let eβ : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
        (Equiv.ofBijective _ (mul_two_pow_bijective_w9 (m + 1) (v_min + j'))).trans (Equiv.addLeft α')
      have hreidx_c :
          ∑ β_u : ZMod (3 ^ (m + 1)),
            (if (α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val % 3 = 1 then
              dualWalkWeight p m j * dualWalkWeight p m j' *
                φ ((α'.val : ℕ) : ZMod (3 ^ m)) (((α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val / 3 : ℕ) : ZMod (3 ^ m))
            else 0) =
          ∑ c : ZMod (3 ^ (m + 1)),
            if c.val % 3 = 1 then
              dualWalkWeight p m j * dualWalkWeight p m j' *
                φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
            else 0 := Fintype.sum_equiv eβ _ _ (fun _ => rfl)
      dsimp only; rw [hreidx_c]
      let S1 : Finset (ZMod (3 ^ (m + 1))) := Finset.univ.filter (fun c => c.val % 3 = 1)
      rw [← Finset.sum_subset (Finset.subset_univ S1)]
      · rw [Finset.mul_sum]
        refine (Finset.sum_bij (fun (β' : ZMod (3 ^ m)) _ => ((3 * β'.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) ?_ ?_ ?_ ?_).symm
        · intro β' _; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : 3 * β'.val + 1 < 3 ^ (m + 1) := by have := β'.val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · intro b₁ _ b₂ _ h
          have hv := congrArg ZMod.val h
          have hlt1 : 3 * b₁.val + 1 < 3 ^ (m + 1) := by have := b₁.val_lt; omega
          have hlt2 : 3 * b₂.val + 1 < 3 ^ (m + 1) := by have := b₂.val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
          exact ZMod.val_injective _ (by omega)
        · intro c hc
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          refine ⟨((c.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
          have hlt : c.val / 3 < 3 ^ m := by have := c.val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, show 3 * (c.val / 3) + 1 = c.val by omega, ZMod.natCast_zmod_val]
        · intro β' _
          have hlt : 3 * β'.val + 1 < 3 ^ (m + 1) := by have := β'.val_lt; omega
          have hval : (((3 * β'.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))).val = 3 * β'.val + 1 := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [hval, show (3 * β'.val + 1) % 3 = 1 by omega, show (3 * β'.val + 1) / 3 = β'.val by omega,
            ZMod.natCast_zmod_val]
          simp only [↓reduceIte]
      · intro c _ hc_not
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hc_not
        simp only [hc_not, ↓reduceIte]
    simp_rw [hβ_sum]
    rw [← Finset.mul_sum]
    -- Now reindex α_u ∈ Um1 by α_u ↦ α' = α_u * 2^{j'} * inv2^j (bijection Um1 ≃ Um1)!
    have hmul_unit_bij :
        ∑ α_u ∈ Um1, ∑ β' : ZMod (3 ^ m),
          φ (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val : ℕ) : ZMod (3 ^ m)) β' =
        ∑ α' ∈ Um1, ∑ β' : ZMod (3 ^ m), φ ((α'.val : ℕ) : ZMod (3 ^ m)) β' := by
      have h2i_j : (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j = 1 := by
        rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      have h2i_j' : (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j' = 1 := by
        rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      have h2_mod3 : ∀ (k : ℕ) (x : ZMod (3 ^ (m + 1))),
          ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 0 ↔ x.val % 3 = 0 := by
        intro k x
        have hc : (2 : ZMod (3 ^ (m + 1))) ^ k * x = ((2 ^ k * x.val : ℕ) : ZMod (3 ^ (m + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd_m1]
        have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
        constructor
        · intro h0
          have hdvd : 3 ∣ 2 ^ k * x.val := Nat.dvd_of_mod_eq_zero h0
          exact Nat.mod_eq_zero_of_dvd (hcop.dvd_of_dvd_mul_left hdvd)
        · intro h0; rw [Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
      have hpres_U : ∀ x : ZMod (3 ^ (m + 1)),
          (x * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val % 3 ≠ 0 ↔ x.val % 3 ≠ 0 := by
        intro x
        have h1 := h2_mod3 j (x * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j)
        have h2 := h2_mod3 j' x
        have heq : (2 : ZMod (3 ^ (m + 1))) ^ j * (x * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j) =
            (2 : ZMod (3 ^ (m + 1))) ^ j' * x := by
          calc (2 : ZMod (3 ^ (m + 1))) ^ j * (x * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j)
              = ((2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j) * ((2 : ZMod (3 ^ (m + 1))) ^ j' * x) := by ring
            _ = _ := by rw [h2i_j, one_mul]
        rw [heq, h2] at h1
        exact not_congr h1.symm
      refine Finset.sum_bij (fun (α_u : ZMod (3 ^ (m + 1))) _ =>
        α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j) ?_ ?_ ?_ ?_
      · intro α_u hα
        simp only [Um1, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        exact (hpres_U α_u).mpr hα
      · intro a₁ _ a₂ _ h
        have hinv := congrArg (· * (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j') h
        have hsimp : ∀ x : ZMod (3 ^ (m + 1)),
            x * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j *
              (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j' = x := fun x => by
          calc x * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j *
                (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j'
              = x * ((2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j') *
                ((2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j) := by ring
            _ = x := by rw [h2i_j', h2i_j, mul_one, mul_one]
        rw [hsimp a₁, hsimp a₂] at hinv; exact hinv
      · intro α' hα'
        set a0 := α' * (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j'
        have ha0_eq : a0 * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j = α' := by
          dsimp only [a0]
          calc α' * (2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j' *
                (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
              = α' * ((2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j') *
                ((2 : ZMod (3 ^ (m + 1))) ^ j * (inv2ModThreePow (m + 1)) ^ j) := by ring
            _ = α' := by rw [h2i_j', h2i_j, mul_one, mul_one]
        refine ⟨a0, ?_, ha0_eq⟩
        simp only [Um1, Finset.mem_filter, Finset.mem_univ, true_and] at hα' ⊢
        exact (hpres_U a0).mp (ha0_eq.symm ▸ hα')
      · intro _ _; rfl
    rw [hmul_unit_bij, ← hfib_U (fun α' => ∑ β' : ZMod (3 ^ m), φ ((α'.val : ℕ) : ZMod (3 ^ m)) β')]
    have hconst_fib : ∀ α ∈ Um,
        ∑ ℓ₁ : Fin 3, ∑ β' : ZMod (3 ^ m),
          φ ((((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val : ℕ) : ZMod (3 ^ m)) β' =
        3 * ∑ β' : ZMod (3 ^ m), φ α β' := by
      intro α _
      have hpt : ∀ ℓ₁ : Fin 3,
          ((((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val : ℕ) : ZMod (3 ^ m)) = α := by
        intro ℓ₁
        have hlt : α.val + ℓ₁.val * 3 ^ m < 3 ^ (m + 1) := by
          have h1 : (ℓ₁.val + 1) * 3 ^ m ≤ 3 * 3 ^ m := Nat.mul_le_mul_right _ ℓ₁.isLt
          nlinarith [α.val_lt, h3p]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        apply ZMod.val_injective
        rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt α.val_lt]
      simp_rw [hpt]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    rw [Finset.sum_congr rfl hconst_fib, ← Finset.mul_sum]; ring
  -- Swap ∑ α_u ∈ Um1, ∑ β_u inside ∑ j, ∑ j' and plug hinner_eval!
  have hbig_swap :
      ∑ α_u ∈ Um1, ∑ β_u : ZMod (3 ^ (m + 1)),
        ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             dualWalkWeight p m j * dualWalkWeight p m j' *
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) =
      ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
        3 * (dualWalkWeight p m j * dualWalkWeight p m j') *
          ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β := by
    have h1 : ∀ α_u ∈ Um1,
        ∑ β_u : ZMod (3 ^ (m + 1)), ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             dualWalkWeight p m j * dualWalkWeight p m j' *
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) =
        ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m), ∑ β_u : ZMod (3 ^ (m + 1)),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             dualWalkWeight p m j * dualWalkWeight p m j' *
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) := by
      intro α_u _; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => hinner_eval j j'
  rw [hbig_swap]
  have hwsum : ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
      dualWalkWeight p m j * dualWalkWeight p m j' = 1 := by
    have h1 := (hrec_all.2.2.2.1 m).2
    have : ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
        dualWalkWeight p m j * dualWalkWeight p m j' =
        (∑ j ∈ Finset.range (2 * 3 ^ m), dualWalkWeight p m j) *
        (∑ j' ∈ Finset.range (2 * 3 ^ m), dualWalkWeight p m j') := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [this, h1, mul_one]
  have hpull :
      ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
        3 * (dualWalkWeight p m j * dualWalkWeight p m j') * ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β =
      3 * (∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
        dualWalkWeight p m j * dualWalkWeight p m j') * ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β := by
    set C : ℝ := ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β
    have h1 :
        ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
          3 * (dualWalkWeight p m j * dualWalkWeight p m j') * C =
        ∑ j ∈ Finset.range (2 * 3 ^ m),
          (3 * C) * ∑ j' ∈ Finset.range (2 * 3 ^ m), dualWalkWeight p m j * dualWalkWeight p m j' := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
    rw [h1, ← Finset.mul_sum]; ring
  rw [hpull, hwsum]; ring

private theorem dualWalkLiftOp_m1_lifts_w9 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let W0 := threeFiberSliceKernel p 0
    let W1 := 3 * (p / (1 - (1 - p) ^ 6)) ^ 2 *
      ((1 - p) ^ 2 + 2 * (1 - p) ^ 4 + 2 * (1 - p) ^ 6 + (1 - p) ^ 8)
    W1 < W0 ∧ 3 / 2 < W0 + 2 * W1 ∧
    ∀ (v_min : ℕ) (φ : ZMod (3 ^ 1) → ZMod (3 ^ 1) → ℝ),
      dualWalkLiftOp v_min p 1 φ 1 0 = W0 * φ 1 0 + W1 * φ 1 1 + W1 * φ 1 2 ∧
      dualWalkLiftOp v_min p 1 φ 4 0 = W1 * φ 1 0 + W0 * φ 1 1 + W1 * φ 1 2 ∧
      dualWalkLiftOp v_min p 1 φ 7 0 = W1 * φ 1 0 + W1 * φ 1 1 + W0 * φ 1 2 := by
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1mr6_pos : 0 < 1 - r ^ 6 := by
    have : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have h1mr2_pos : 0 < 1 - r ^ 2 := by
    have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  set W0 : ℝ := threeFiberSliceKernel p 0
  set W1 : ℝ := 3 * (p / (1 - r ^ 6)) ^ 2 * (r ^ 2 + 2 * r ^ 4 + 2 * r ^ 6 + r ^ 8)
  have hW0_poly : W0 = 3 * (p / (1 - r ^ 6)) ^ 2 * (1 + r ^ 2 + r ^ 4 + r ^ 6 + r ^ 8 + r ^ 10) := by
    dsimp only [W0]; unfold threeFiberSliceKernel apCriticalityLambda
    have hp_eq : p = 1 - r := by dsimp only [r]; ring
    have h1pr_ne : 1 + r ≠ 0 := by linarith
    have h1mr6_ne : 1 - r ^ 6 ≠ 0 := h1mr6_pos.ne'
    have hr_def : 1 - p = r := rfl
    have hden2 : 1 - 2 * r ^ 6 + r ^ 12 = (1 - r ^ 6) ^ 2 := by ring
    rw [mul_zero, Real.cos_zero, mul_one, hr_def, hp_eq, hden2]
    have h2mp : 2 - (1 - r) = 1 + r := by ring
    rw [h2mp]
    field_simp [h1pr_ne, h1mr6_ne]; ring
  have hW0_gt_W1 : W1 < W0 := by
    rw [hW0_poly]; dsimp only [W1]
    have hdiff :
        3 * (p / (1 - r ^ 6)) ^ 2 * (1 + r ^ 2 + r ^ 4 + r ^ 6 + r ^ 8 + r ^ 10) -
        3 * (p / (1 - r ^ 6)) ^ 2 * (r ^ 2 + 2 * r ^ 4 + 2 * r ^ 6 + r ^ 8) =
        3 * (p / (1 - r ^ 6)) ^ 2 * ((1 - r ^ 4) * (1 - r ^ 6)) := by ring
    have h1mr4_pos : 0 < 1 - r ^ 4 := by
      have : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
    have hpos : 0 < 3 * (p / (1 - r ^ 6)) ^ 2 * ((1 - r ^ 4) * (1 - r ^ 6)) := by positivity
    linarith
  have hrow_sum_gt : 3 / 2 < W0 + 2 * W1 := by
    rw [hW0_poly]; dsimp only [W1]
    have hp_eq : p = 1 - r := by dsimp only [r]; ring
    have h1pr_ne : 1 + r ≠ 0 := by linarith
    have h1mr6_ne : 1 - r ^ 6 ≠ 0 := h1mr6_pos.ne'
    have hsum_eq : W0 + 2 * W1 = 3 * (1 + r ^ 2) / (1 + r) ^ 2 := by
      rw [hW0_poly]; dsimp only [W1]; rw [hp_eq]
      field_simp [h1pr_ne, h1mr6_ne]; ring
    rw [hW0_poly] at hsum_eq; dsimp only [W1] at hsum_eq
    rw [hsum_eq]
    rw [lt_div_iff₀ (sq_pos_of_pos (by linarith : 0 < 1 + r))]
    nlinarith [sq_pos_of_pos (by linarith : 0 < 1 - r)]
  have hm1_lifts : ∀ (v_min : ℕ) (φ : ZMod (3 ^ 1) → ZMod (3 ^ 1) → ℝ),
      dualWalkLiftOp v_min p 1 φ 1 0 = W0 * φ 1 0 + W1 * φ 1 1 + W1 * φ 1 2 ∧
      dualWalkLiftOp v_min p 1 φ 4 0 = W1 * φ 1 0 + W0 * φ 1 1 + W1 * φ 1 2 ∧
      dualWalkLiftOp v_min p 1 φ 7 0 = W1 * φ 1 0 + W1 * φ 1 1 + W0 * φ 1 2 := by
    intro v_min φ
    have hinv2_9 : inv2ModThreePow 2 = (5 : ZMod (3 ^ 2)) := by
      have h := congrArg ((5 : ZMod (3 ^ 2)) * ·) (two_mul_inv2ModThreePow 2)
      rw [← mul_assoc, show (5 : ZMod (3 ^ 2)) * 2 = 1 by decide, one_mul, mul_one] at h
      exact h
    have hsum6 : ∀ F : ℕ → ℝ, ∑ j ∈ Finset.range 6, F j = F 0 + F 1 + F 2 + F 3 + F 4 + F 5 := by
      intro F
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hw_eq : ∀ j : ℕ, dualWalkWeight p 1 j = (p / (1 - r ^ 6)) * r ^ j := by
      intro j; unfold dualWalkWeight; dsimp only [r]
      rw [show 2 * 3 ^ 1 = 6 by norm_num]; ring
    -- Helper evaluating the inner sum over j' ∈ range 6 at any α_u : ZMod 9 and j ∈ range 6!
    have heval_lift : ∀ (α_u : ZMod (3 ^ 2)),
        dualWalkLiftOp v_min p 1 φ α_u 0 =
        3 * (p / (1 - r ^ 6)) ^ 2 *
          ∑ j ∈ Finset.range 6, ∑ j' ∈ Finset.range 6,
            let a := α_u * (2 : ZMod (3 ^ 2)) ^ j' * (5 : ZMod (3 ^ 2)) ^ j
            if a.val % 3 = 1 then
              r ^ (j + j') * φ ((a.val : ℕ) : ZMod (3 ^ 1)) ((a.val / 3 : ℕ) : ZMod (3 ^ 1))
            else 0 := by
      intro α_u; unfold dualWalkLiftOp
      rw [show 2 * 3 ^ 1 = 6 by norm_num, hinv2_9]
      simp only [mul_zero, add_zero, hw_eq]
      rw [mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => ?_
      split_ifs <;> [rw [pow_add r j j']; skip] <;> ring
    have hpoly : ∀ ψ : ZMod (3 ^ 1) → ZMod (3 ^ 1) → ℝ,
        ∑ j ∈ Finset.range 6, ∑ j' ∈ Finset.range 6,
          (let a := (1 : ZMod (3 ^ 2)) * (2 : ZMod (3 ^ 2)) ^ j' * (5 : ZMod (3 ^ 2)) ^ j
           if a.val % 3 = 1 then
             r ^ (j + j') * ψ ((a.val : ℕ) : ZMod (3 ^ 1)) ((a.val / 3 : ℕ) : ZMod (3 ^ 1))
           else 0) =
        (1 + r ^ 2 + r ^ 4 + r ^ 6 + r ^ 8 + r ^ 10) * ψ 1 0 +
        (r ^ 2 + 2 * r ^ 4 + 2 * r ^ 6 + r ^ 8) * ψ 1 1 +
        (r ^ 2 + 2 * r ^ 4 + 2 * r ^ 6 + r ^ 8) * ψ 1 2 := by
      intro ψ
      rw [hsum6]; simp_rw [hsum6]
      simp only [show ((1 : ZMod (3 ^ 2)) * 2 ^ 0 * 5 ^ 0).val = 1 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 1 * 5 ^ 0).val = 2 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 2 * 5 ^ 0).val = 4 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 3 * 5 ^ 0).val = 8 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 4 * 5 ^ 0).val = 7 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 5 * 5 ^ 0).val = 5 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 0 * 5 ^ 1).val = 5 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 1 * 5 ^ 1).val = 1 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 2 * 5 ^ 1).val = 2 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 3 * 5 ^ 1).val = 4 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 4 * 5 ^ 1).val = 8 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 5 * 5 ^ 1).val = 7 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 0 * 5 ^ 2).val = 7 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 1 * 5 ^ 2).val = 5 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 2 * 5 ^ 2).val = 1 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 3 * 5 ^ 2).val = 2 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 4 * 5 ^ 2).val = 4 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 5 * 5 ^ 2).val = 8 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 0 * 5 ^ 3).val = 8 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 1 * 5 ^ 3).val = 7 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 2 * 5 ^ 3).val = 5 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 3 * 5 ^ 3).val = 1 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 4 * 5 ^ 3).val = 2 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 5 * 5 ^ 3).val = 4 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 0 * 5 ^ 4).val = 4 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 1 * 5 ^ 4).val = 8 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 2 * 5 ^ 4).val = 7 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 3 * 5 ^ 4).val = 5 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 4 * 5 ^ 4).val = 1 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 5 * 5 ^ 4).val = 2 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 0 * 5 ^ 5).val = 2 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 1 * 5 ^ 5).val = 4 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 2 * 5 ^ 5).val = 8 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 3 * 5 ^ 5).val = 7 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 4 * 5 ^ 5).val = 5 by decide,
        show ((1 : ZMod (3 ^ 2)) * 2 ^ 5 * 5 ^ 5).val = 1 by decide,
        show (1 : ℕ) % 3 = 1 by decide,
        show ¬((2 : ℕ) % 3 = 1) by decide,
        show (1 : ℕ) / 3 = 0 by decide, show (4 : ℕ) / 3 = 1 by decide, show (7 : ℕ) / 3 = 2 by decide,
        show ((1 : ℕ) : ZMod (3 ^ 1)) = 1 by decide,
        show ((4 : ℕ) : ZMod (3 ^ 1)) = 1 by decide,
        show ((7 : ℕ) : ZMod (3 ^ 1)) = 1 by decide,
        show ((0 : ℕ) : ZMod (3 ^ 1)) = 0 by decide,
        show ((2 : ℕ) : ZMod (3 ^ 1)) = 2 by decide,
        ↓reduceIte, add_zero, zero_add]
      ring
    -- Reuse hpoly for α_u = 4 and α_u = 7 by cyclic shift on φ(1, ·)!!
    have hshift_47 : ∀ (α_u : ZMod (3 ^ 2)) (c_shift : ZMod (3 ^ 1)),
        (α_u = 4 ∧ c_shift = 1) ∨ (α_u = 7 ∧ c_shift = 2) →
        ∑ j ∈ Finset.range 6, ∑ j' ∈ Finset.range 6,
          (let a := α_u * (2 : ZMod (3 ^ 2)) ^ j' * (5 : ZMod (3 ^ 2)) ^ j
           if a.val % 3 = 1 then
             r ^ (j + j') * φ ((a.val : ℕ) : ZMod (3 ^ 1)) ((a.val / 3 : ℕ) : ZMod (3 ^ 1))
           else 0) =
        ∑ j ∈ Finset.range 6, ∑ j' ∈ Finset.range 6,
          (let a := (1 : ZMod (3 ^ 2)) * (2 : ZMod (3 ^ 2)) ^ j' * (5 : ZMod (3 ^ 2)) ^ j
           if a.val % 3 = 1 then
             r ^ (j + j') * φ ((a.val : ℕ) : ZMod (3 ^ 1)) (((a.val / 3 : ℕ) : ZMod (3 ^ 1)) + c_shift)
           else 0) := by
      intro α_u c_shift hcase
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      dsimp only
      set x : ZMod (3 ^ 2) := (1 : ZMod (3 ^ 2)) * (2 : ZMod (3 ^ 2)) ^ j' * (5 : ZMod (3 ^ 2)) ^ j
      have hmul_x : α_u * (2 : ZMod (3 ^ 2)) ^ j' * (5 : ZMod (3 ^ 2)) ^ j = α_u * x := by
        dsimp only [x]; ring
      rw [hmul_x]
      have hx_rel : ∀ z : ZMod (3 ^ 2),
          ((α_u * z).val % 3 = z.val % 3) ∧
          (z.val % 3 = 1 →
            (((α_u * z).val : ℕ) : ZMod (3 ^ 1)) = ((z.val : ℕ) : ZMod (3 ^ 1)) ∧
            (((α_u * z).val / 3 : ℕ) : ZMod (3 ^ 1)) = ((z.val / 3 : ℕ) : ZMod (3 ^ 1)) + c_shift) := by
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hr := hx_rel x
      rw [hr.1]
      split_ifs with h1
      · rcases hr.2 h1 with ⟨ha, hb⟩; rw [ha, hb]
      · rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [heval_lift 1, hpoly φ, hW0_poly]; dsimp only [W1]; ring
    · rw [heval_lift 4, hshift_47 4 1 (Or.inl ⟨rfl, rfl⟩), hpoly (fun a b => φ a (b + 1)), hW0_poly]
      rw [show (0 : ZMod (3 ^ 1)) + 1 = 1 by decide,
        show (1 : ZMod (3 ^ 1)) + 1 = 2 by decide,
        show (2 : ZMod (3 ^ 1)) + 1 = 0 by decide]
      dsimp only [W1]; ring
    · rw [heval_lift 7, hshift_47 7 2 (Or.inr ⟨rfl, rfl⟩), hpoly (fun a b => φ a (b + 2)), hW0_poly]
      rw [show (0 : ZMod (3 ^ 1)) + 2 = 2 by decide,
        show (1 : ZMod (3 ^ 1)) + 2 = 0 by decide,
        show (2 : ZMod (3 ^ 1)) + 2 = 1 by decide]
      dsimp only [W1]; ring
  exact ⟨hW0_gt_W1, hrow_sum_gt, hm1_lifts⟩

/-- **DUAL-WALK MAX-BELLMAN BARRIER #12 (`[JH1B]`, ALL `m ≥ 1`, ALL `p ∈ (0, 1)`, ALL `v_min : ℕ`)**:
1. `dualWalkLiftOp` is the EXACT `1`-step transfer operator for `affineCorrB`,
2. **Exact ALL-`m ≥ 1` Column-Stochasticity (`AVG = 1`)**: For EVERY `n, v_min : ℕ`, EVERY `p ∈ (0, 1)`,
   and EVERY `φ : ZMod (3^(n+1)) → ZMod (3^(n+1)) → ℝ`,
   `∑_{α ∈ (ℤ/3^(n+1) ℤ)^×, β} (T_avg φ)(α, β) = ∑_{α ∈ (ℤ/3^(n+1) ℤ)^×, β} φ(α, β)`,
3. **Universal ALL-`m ≥ 1` Strict MAX-Bellman Impossibility**: NO function `φ` strictly contracts under all `9` lifts,
4. **Exact `m = 1` `(1, 0)` Lift Equations & Self-Loop Identity**: The `(1, 0) → (1, 0)` self-loop weight equals
   `threeFiberSliceKernel p 0` (`= 65 / 63` at `p = 1 / 2`), strictly dominates the off-diagonal weight `W_1`,
   and has row sum `W_0 + 2 W_1 > 3 / 2 > 1` for ALL `p ∈ (0, 1)` and ALL `v_min`,
5. **Universal ALL-`p ∈ (0, 1)`, ALL-`v_min` `m = 1` NON-STRICT MAX-Bellman Impossibility**:
   For EVERY strictly positive `φ : Aff(ℤ/3ℤ) → ℝ_{>0}`, there exists `(α, β, ℓ₁, ℓ₂)` with
   `φ α β < (T_lift φ)(α + 3 ℓ₁, β + 3 ℓ₂)` STRICTLY! -/
theorem dual_walk_max_bellman_barrier_twelve {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (v_min m : ℕ) (α_u β_u : ZMod (3 ^ (m + 1))),
      dualWalkLiftOp v_min p m (affineCorrB v_min p m) α_u β_u = affineCorrB v_min p (m + 1) α_u β_u) ∧
    (∀ (v_min n : ℕ) (φ : ZMod (3 ^ (n + 1)) → ZMod (3 ^ (n + 1)) → ℝ),
      ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun α => α.val % 3 ≠ 0),
        ∑ β : ZMod (3 ^ (n + 1)), dualWalkAvgOp v_min p (n + 1) φ α β =
      ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun α => α.val % 3 ≠ 0),
        ∑ β : ZMod (3 ^ (n + 1)), φ α β) ∧
    (∀ (v_min n : ℕ) (φ : ZMod (3 ^ (n + 1)) → ZMod (3 ^ (n + 1)) → ℝ),
      ∃ α : ZMod (3 ^ (n + 1)), α.val % 3 ≠ 0 ∧ ∃ (β : ZMod (3 ^ (n + 1))) (ℓ₁ ℓ₂ : Fin 3),
        φ α β ≤ dualWalkLiftOp v_min p (n + 1) φ
          ((α.val + ℓ₁.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2)))
          ((β.val + ℓ₂.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2)))) ∧
    (let W0 := threeFiberSliceKernel p 0
     let W1 := 3 * (p / (1 - (1 - p) ^ 6)) ^ 2 *
       ((1 - p) ^ 2 + 2 * (1 - p) ^ 4 + 2 * (1 - p) ^ 6 + (1 - p) ^ 8)
     W1 < W0 ∧ 3 / 2 < W0 + 2 * W1 ∧
     ∀ (v_min : ℕ) (φ : ZMod (3 ^ 1) → ZMod (3 ^ 1) → ℝ),
       dualWalkLiftOp v_min p 1 φ 1 0 = W0 * φ 1 0 + W1 * φ 1 1 + W1 * φ 1 2 ∧
       dualWalkLiftOp v_min p 1 φ 4 0 = W1 * φ 1 0 + W0 * φ 1 1 + W1 * φ 1 2 ∧
       dualWalkLiftOp v_min p 1 φ 7 0 = W1 * φ 1 0 + W1 * φ 1 1 + W0 * φ 1 2) ∧
    (∀ (v_min : ℕ) (φ : ZMod (3 ^ 1) → ZMod (3 ^ 1) → ℝ),
      (∀ α : ZMod (3 ^ 1), α.val % 3 ≠ 0 → ∀ β : ZMod (3 ^ 1), 0 < φ α β) →
      ∃ α : ZMod (3 ^ 1), α.val % 3 ≠ 0 ∧ ∃ (β : ZMod (3 ^ 1)) (ℓ₁ ℓ₂ : Fin 3),
        φ α β < dualWalkLiftOp v_min p 1 φ
          ((α.val + ℓ₁.val * 3 ^ 1 : ℕ) : ZMod (3 ^ 2))
          ((β.val + ℓ₂.val * 3 ^ 1 : ℕ) : ZMod (3 ^ 2))) := by
  have hlift_B : ∀ (v_min m : ℕ) (α_u β_u : ZMod (3 ^ (m + 1))),
      dualWalkLiftOp v_min p m (affineCorrB v_min p m) α_u β_u = affineCorrB v_min p (m + 1) α_u β_u :=
    fun v_min m α_u β_u => ((exact_dual_affine_walk_recursion hp0 hp1).2.2.2.2.1 v_min m α_u β_u).symm
  have hcol_stoch : ∀ (v_min n : ℕ) (φ : ZMod (3 ^ (n + 1)) → ZMod (3 ^ (n + 1)) → ℝ),
      ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun α => α.val % 3 ≠ 0),
        ∑ β : ZMod (3 ^ (n + 1)), dualWalkAvgOp v_min p (n + 1) φ α β =
      ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun α => α.val % 3 ≠ 0),
        ∑ β : ZMod (3 ^ (n + 1)), φ α β :=
    fun v_min n φ => dualWalkAvgOp_col_stoch_w9 hp0 hp1 v_min (n + 1) (by omega) φ
  have hstrict_imp : ∀ (v_min n : ℕ) (φ : ZMod (3 ^ (n + 1)) → ZMod (3 ^ (n + 1)) → ℝ),
      ∃ α : ZMod (3 ^ (n + 1)), α.val % 3 ≠ 0 ∧ ∃ (β : ZMod (3 ^ (n + 1))) (ℓ₁ ℓ₂ : Fin 3),
        φ α β ≤ dualWalkLiftOp v_min p (n + 1) φ
          ((α.val + ℓ₁.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2)))
          ((β.val + ℓ₂.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := by
    intro v_min n φ
    by_contra h
    push Not at h
    have havg_lt : ∀ α ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun α => α.val % 3 ≠ 0),
        ∀ β : ZMod (3 ^ (n + 1)), dualWalkAvgOp v_min p (n + 1) φ α β < φ α β := by
      intro α hα β
      have hαu : α.val % 3 ≠ 0 := (Finset.mem_filter.mp hα).2
      calc dualWalkAvgOp v_min p (n + 1) φ α β
          = (1 / 9 : ℝ) * ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
              dualWalkLiftOp v_min p (n + 1) φ
                ((α.val + ℓ₁.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2)))
                ((β.val + ℓ₂.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := rfl
        _ < (1 / 9 : ℝ) * (9 * φ α β) := by
              refine mul_lt_mul_of_pos_left ?_ (by norm_num)
              calc ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
                    dualWalkLiftOp v_min p (n + 1) φ
                      ((α.val + ℓ₁.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2)))
                      ((β.val + ℓ₂.val * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2)))
                  < ∑ _ℓ₁ : Fin 3, ∑ _ℓ₂ : Fin 3, φ α β :=
                      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun ℓ₁ _ =>
                        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun ℓ₂ _ => h α hαu β ℓ₁ ℓ₂
                _ = 9 * φ α β := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = φ α β := by ring
    have h1_mem : (1 : ZMod (3 ^ (n + 1))) ∈
        (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun α => α.val % 3 ≠ 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hgt1 : 1 < 3 ^ (n + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      rw [@ZMod.val_one (3 ^ (n + 1)) ⟨hgt1⟩]; decide
    have htot_lt :
        ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun α => α.val % 3 ≠ 0),
          ∑ β : ZMod (3 ^ (n + 1)), dualWalkAvgOp v_min p (n + 1) φ α β <
        ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun α => α.val % 3 ≠ 0),
          ∑ β : ZMod (3 ^ (n + 1)), φ α β :=
      Finset.sum_lt_sum_of_nonempty ⟨1, h1_mem⟩ fun α hα =>
        Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_univ _⟩ fun β _ => havg_lt α hα β
    exact htot_lt.ne (hcol_stoch v_min n φ)
  have hm1_pack := dualWalkLiftOp_m1_lifts_w9 hp0 hp1
  rcases hm1_pack with ⟨hW0_gt_W1, hrow_sum_gt, hm1_lifts⟩
  set W0 := threeFiberSliceKernel p 0
  set W1 := 3 * (p / (1 - (1 - p) ^ 6)) ^ 2 *
    ((1 - p) ^ 2 + 2 * (1 - p) ^ 4 + 2 * (1 - p) ^ 6 + (1 - p) ^ 8)
  -- Consequence 2: Universal ALL-p ∈ (0, 1), ALL-v_min m = 1 NON-STRICT MAX-Bellman impossibility!
  have hm1_nonstrict : ∀ (v_min : ℕ) (φ : ZMod (3 ^ 1) → ZMod (3 ^ 1) → ℝ),
      (∀ α : ZMod (3 ^ 1), α.val % 3 ≠ 0 → ∀ β : ZMod (3 ^ 1), 0 < φ α β) →
      ∃ α : ZMod (3 ^ 1), α.val % 3 ≠ 0 ∧ ∃ (β : ZMod (3 ^ 1)) (ℓ₁ ℓ₂ : Fin 3),
        φ α β < dualWalkLiftOp v_min p 1 φ
          ((α.val + ℓ₁.val * 3 ^ 1 : ℕ) : ZMod (3 ^ 2))
          ((β.val + ℓ₂.val * 3 ^ 1 : ℕ) : ZMod (3 ^ 2)) := by
    intro v_min φ hφ_pos
    by_contra h
    push Not at h
    -- Step A: Column-stochasticity forces equality at EVERY (α ∈ U_1, β, ℓ₁, ℓ₂)!
    have havg_le : ∀ α ∈ (Finset.univ : Finset (ZMod (3 ^ 1))).filter (fun α => α.val % 3 ≠ 0),
        ∀ β : ZMod (3 ^ 1), dualWalkAvgOp v_min p 1 φ α β ≤ φ α β := by
      intro α hα β
      have hαu : α.val % 3 ≠ 0 := (Finset.mem_filter.mp hα).2
      calc dualWalkAvgOp v_min p 1 φ α β
          = (1 / 9 : ℝ) * ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
              dualWalkLiftOp v_min p 1 φ
                ((α.val + ℓ₁.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1)))
                ((β.val + ℓ₂.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) := rfl
        _ ≤ (1 / 9 : ℝ) * (9 * φ α β) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              calc ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
                    dualWalkLiftOp v_min p 1 φ
                      ((α.val + ℓ₁.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1)))
                      ((β.val + ℓ₂.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1)))
                  ≤ ∑ _ℓ₁ : Fin 3, ∑ _ℓ₂ : Fin 3, φ α β :=
                      Finset.sum_le_sum fun ℓ₁ _ => Finset.sum_le_sum fun ℓ₂ _ => h α hαu β ℓ₁ ℓ₂
                _ = 9 * φ α β := by
                      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ = φ α β := by ring
    have havg_eq10 : dualWalkAvgOp v_min p 1 φ 1 0 = φ 1 0 := by
      by_contra hne
      have h1_mem : (1 : ZMod (3 ^ 1)) ∈
          (Finset.univ : Finset (ZMod (3 ^ 1))).filter (fun α => α.val % 3 ≠ 0) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; decide
      have hlt : dualWalkAvgOp v_min p 1 φ 1 0 < φ 1 0 := lt_of_le_of_ne (havg_le 1 h1_mem 0) hne
      have htot_lt :
          ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ 1))).filter (fun α => α.val % 3 ≠ 0),
            ∑ β : ZMod (3 ^ 1), dualWalkAvgOp v_min p 1 φ α β <
          ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ 1))).filter (fun α => α.val % 3 ≠ 0),
            ∑ β : ZMod (3 ^ 1), φ α β := by
        refine Finset.sum_lt_sum (fun α hα => Finset.sum_le_sum fun β _ => havg_le α hα β) ?_
        refine ⟨1, h1_mem, Finset.sum_lt_sum (fun β _ => havg_le 1 h1_mem β) ⟨0, Finset.mem_univ _, hlt⟩⟩
      exact htot_lt.ne (dualWalkAvgOp_col_stoch_w9 hp0 hp1 v_min 1 (by decide) φ)
    have hlift_eq10 : ∀ ℓ₁ : Fin 3,
        dualWalkLiftOp v_min p 1 φ
          (((1 : ZMod (3 ^ 1)).val + ℓ₁.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1)))
          (((0 : ZMod (3 ^ 1)).val + (0 : Fin 3).val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) = φ 1 0 := by
      intro ℓ₁
      by_contra hne
      have h1u : (1 : ZMod (3 ^ 1)).val % 3 ≠ 0 := by decide
      have hlt : dualWalkLiftOp v_min p 1 φ
          (((1 : ZMod (3 ^ 1)).val + ℓ₁.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1)))
          (((0 : ZMod (3 ^ 1)).val + (0 : Fin 3).val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) < φ 1 0 :=
        lt_of_le_of_ne (h 1 h1u 0 ℓ₁ 0) hne
      have hlt_avg : dualWalkAvgOp v_min p 1 φ 1 0 < φ 1 0 :=
        calc dualWalkAvgOp v_min p 1 φ 1 0
            = (1 / 9 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
                dualWalkLiftOp v_min p 1 φ
                  (((1 : ZMod (3 ^ 1)).val + a.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1)))
                  (((0 : ZMod (3 ^ 1)).val + b.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) := rfl
          _ < (1 / 9 : ℝ) * (9 * φ 1 0) := by
                refine mul_lt_mul_of_pos_left ?_ (by norm_num)
                calc ∑ a : Fin 3, ∑ b : Fin 3,
                      dualWalkLiftOp v_min p 1 φ
                        (((1 : ZMod (3 ^ 1)).val + a.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1)))
                        (((0 : ZMod (3 ^ 1)).val + b.val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1)))
                    < ∑ _a : Fin 3, ∑ _b : Fin 3, φ 1 0 :=
                        Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => h 1 h1u 0 a b)
                          ⟨ℓ₁, Finset.mem_univ _, Finset.sum_lt_sum (fun b _ => h 1 h1u 0 ℓ₁ b) ⟨0, Finset.mem_univ _, hlt⟩⟩
                  _ = 9 * φ 1 0 := by
                        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ = φ 1 0 := by ring
      exact hlt_avg.ne havg_eq10
    have hc1 : (((1 : ZMod (3 ^ 1)).val + (0 : Fin 3).val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) = 1 := by decide
    have hc4 : (((1 : ZMod (3 ^ 1)).val + (1 : Fin 3).val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) = 4 := by decide
    have hc7 : (((1 : ZMod (3 ^ 1)).val + (2 : Fin 3).val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) = 7 := by decide
    have hc0 : (((0 : ZMod (3 ^ 1)).val + (0 : Fin 3).val * 3 ^ 1 : ℕ) : ZMod (3 ^ (1 + 1))) = 0 := by decide
    have he1 := hlift_eq10 0
    have he4 := hlift_eq10 1
    have he7 := hlift_eq10 2
    rw [hc1, hc0] at he1
    rw [hc4, hc0] at he4
    rw [hc7, hc0] at he7
    rcases hm1_lifts v_min φ with ⟨hl1, hl4, hl7⟩
    rw [hl1] at he1; rw [hl4] at he4; rw [hl7] at he7
    have hdiff1 : (W0 - W1) * (φ 1 0 - φ 1 1) = 0 := by linear_combination he1 - he4
    have hdiff2 : (W0 - W1) * (φ 1 0 - φ 1 2) = 0 := by linear_combination he1 - he7
    have hW_ne : W0 - W1 ≠ 0 := sub_ne_zero.mpr hW0_gt_W1.ne'
    have hφ11 : φ 1 1 = φ 1 0 := (sub_eq_zero.mp ((mul_eq_zero.mp hdiff1).resolve_left hW_ne)).symm
    have hφ12 : φ 1 2 = φ 1 0 := (sub_eq_zero.mp ((mul_eq_zero.mp hdiff2).resolve_left hW_ne)).symm
    rw [hφ11, hφ12] at he1
    have hprod_eq : (W0 + 2 * W1 - 1) * φ 1 0 = 0 := by linear_combination he1
    have hpos_prod : 0 < (W0 + 2 * W1 - 1) * φ 1 0 :=
      mul_pos (by linarith only [hrow_sum_gt]) (hφ_pos 1 (by decide) 0)
    exact hpos_prod.ne' hprod_eq
  exact ⟨hlift_B, hcol_stoch, hstrict_imp, ⟨hW0_gt_W1, hrow_sum_gt, hm1_lifts⟩, hm1_nonstrict⟩

/-- **WAVE 9 MASTER CAPSTONE (`[JF1]` + `[JG1A–B]` + `[JH1A–B]`)**:
Bundles:
1. Exact Positive Displaced-Collision Identity (`shellL2 n = ∑' d, 2 · (1/4)^(d+1) · A_{d+1}(n+1)`, ZERO minus signs, `10/21` at `n = 0`),
2. Exact Shell Telescoping `E[δ_b(u) δ_b(T_4^d u)] = A_d(b + 1) - A_d(b)` & Exact `1`-Step Resolvent Pairings (`TRUE: 2u+1`, `SHIFT: 8u+3`, `V ≥ 2: 8u+5`),
3. Exact Untruncated Dual Affine Random Walk Recursion on `Aff(ℤ_3)` + `{β = 0}` 1-step jump lower bound,
4. `6`-Line Exact `2`-Adic Invariant Trap `Ω_{≥1}` + Universal Zero Displaced-`ℚ`-Collision Theorem vs `SHIFT` Step-`2` Shattering & `L = 2, 3` Explosions,
5. All-`m ≥ 1` Column-Stochasticity (`AVG = 1`) + All-`m ≥ 1` Strict & All-`p ∈ (0, 1)` `m = 1` Non-Strict Dual-Walk MAX-Bellman Barrier #12! -/
theorem wall_one_positive_displaced_collision_dual_affine_walk_two_adic_trap_and_bellman_barrier_master :
    (∀ n : ℕ,
      HasSum (fun d : ℕ => 2 * (1 / 4 : ℝ) ^ (d + 1) * displacedCorrA 1 (1 / 2) (n + 1) (d + 1)) (shellL2 n) ∧
      shellL2 n = ∑' d : ℕ, 2 * (1 / 4 : ℝ) ^ (d + 1) * displacedCorrA 1 (1 / 2) (n + 1) (d + 1)) ∧
    (shellL2 0 = 10 / 21) ∧
    (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ b d : ℕ,
      let δ := shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b)
      ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (b + 1)), δ u * δ (tFourIter (b + 1) d u) =
        displacedCorrA v_min p (b + 1) d - displacedCorrA v_min p b d) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ (v_min N k : ℕ),
      3 * dualWalkWeight p N (k % (2 * 3 ^ N)) * dualWalkWeight p N 0 * vMinSyrL2P v_min p N ≤
        affineCorrB v_min p (N + 1) ((2 : ZMod (3 ^ (N + 1))) ^ k) 0) ∧
    (∀ {V V' : ℕ} {k : ℤ} {β : ℚ}, 1 ≤ V → 1 ≤ V' → InTwoAdicTrap k β →
      InTwoAdicTrap (dualAffineStepQ V V' k β).1 (dualAffineStepQ V V' k β).2) ∧
    (∀ {v_min N : ℕ}, 1 ≤ v_min → 1 ≤ N →
      ∀ (k : ℤ) (c : ℚ) (vc : ℤ), 0 ≤ vc → HasTwoVal c vc →
      ∀ (v w : Fin N → ℕ), (∀ i, v_min ≤ v i) → (∀ i, v_min ≤ w i) →
        syrWordRat v ≠ (2 : ℚ) ^ k * syrWordRat w + c) ∧
    (syrWordRat (![0, 1] : Fin 2 → ℕ) = 4 * syrWordRat (![0, 4] : Fin 2 → ℕ) + 1 ∧
      syrWordRat (![1, 0, 1] : Fin 3 → ℕ) = 4 * syrWordRat (![0, 0, 4] : Fin 3 → ℕ) + 1) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ (v_min : ℕ) (φ : ZMod (3 ^ 1) → ZMod (3 ^ 1) → ℝ),
      (∀ α : ZMod (3 ^ 1), α.val % 3 ≠ 0 → ∀ β : ZMod (3 ^ 1), 0 < φ α β) →
      ∃ α : ZMod (3 ^ 1), α.val % 3 ≠ 0 ∧ ∃ (β : ZMod (3 ^ 1)) (ℓ₁ ℓ₂ : Fin 3),
        φ α β < dualWalkLiftOp v_min p 1 φ
          ((α.val + ℓ₁.val * 3 ^ 1 : ℕ) : ZMod (3 ^ 2))
          ((β.val + ℓ₂.val * 3 ^ 1 : ℕ) : ZMod (3 ^ 2))) :=
  ⟨exact_positive_displaced_collision_identity.2.2.1,
    exact_positive_displaced_collision_identity.2.2.2.2,
    fun v_min {_p} hp0 hp1 b d => displacedCorrA_telescoping v_min hp0 hp1 b d,
    fun {_p} hp0 hp1 v_min N k => (exact_dual_affine_walk_recursion hp0 hp1).2.2.2.2.2 v_min N k,
    fun hV hV' htr => two_adic_trap_omega_invariance_and_shift_step2_shattering.2.2.1 hV hV' htr,
    fun hvm hN k c vc hvc hc v w hv hw =>
      universal_zero_displaced_rat_collision_vs_shift_L2_explosion.1 hvm hN k c vc hvc hc v w hv hw,
    ⟨universal_zero_displaced_rat_collision_vs_shift_L2_explosion.2.2.1,
      universal_zero_displaced_rat_collision_vs_shift_L2_explosion.2.2.2.2⟩,
    fun {_p} hp0 hp1 v_min φ hφ => (dual_walk_max_bellman_barrier_twelve hp0 hp1).2.2.2.2 v_min φ hφ⟩

end WallOnePositiveDisplacedCollisionDualAffineWalkTwoAdicTrapAndBellmanBarrier
end
