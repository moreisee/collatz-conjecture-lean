module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Collatz.WallOnePureShellTFourParsevalSplitHalfSubmultiplicativityAndOffDiagChasm

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 8 — Exact `3`-Fiber Slice `97.27%` Subcritical Contraction (`K_p = K_p^{(3)} + K_p^{(≠0)}`), Exact `2`-Line Conjugation `P_p^{(v_min+2)} = P_p^{(v_min)} ∘ T_4`, Barrier #11A Exact `1`- & `2`-Step Pure-Shell Singular-Value Isometry, ALL-`b ≥ 1` Exact Block-Hadamard Flatness (`|U_0|^2 = 3^{b+1} · 1_{ω' ≡ ω}`, `|U_1|^2 = 3^{b+1} · 1_{ω' ≡ -ω}`), Exact Two-Value Modulus Theorem & Barrier #10 `1`-Step Incoherent Collapse, & Exact `1`-Step Physical-Space `T_4`-Pairing Laws (`[JD1A–B]` + `[JE1A]` + `[JE1C]`)

Pure deep Wall-1 `3`-adic Fourier, harmonic-analysis, and spectral operator theory (ZERO prime tables,
ZERO `4ℤ` witness ladders):

1. **§1 `[JD1A]` Exact `3`-Fiber Slice Decomposition `K_p = K_p^{(3)} + K_p^{(≠0)}` & `97.27%` Subcritical
   Universal Contraction Theorem**:
   - `threeFiberSliceKernel_eq_three_point_avg`: Exact closed-form `3`-point cosine-averaging identity
     `(1/3) (K_p(θ) + K_p(θ + 2π/3) + K_p(θ + 4π/3)) = Λ(3, p) · (1 - (1 - p)^12) / (1 - 2(1 - p)^6 cos(3θ) + (1 - p)^12)`.
   - `threeFiberSliceKernel_bounds_and_97pct_subcritical_contraction`:
     * Exact sandwich `0 < Λ(3, p)(1 - r^6)/(1 + r^6) ≤ K_p^{(3)}(θ) ≤ K_p^{(3)}(0) = Λ(3, p)(1 + r^6)/(1 - r^6)`,
     * Exact rational values `K_{1/4}^{(3)}(0) = 14475 / 23569` and `K_{1/2}^{(3)}(0) = 65 / 63`,
     * **Universal `97.27%` Subcritical Contraction**: `K_p^{(3)}(0) < 1` STRICTLY for ALL `p ∈ (0, 48635 / 100000]`
       (over `97.27%` of `(0, 1/2)`!) and `1 < K_p^{(3)}(0)` STRICTLY for ALL `p ∈ [48636 / 100000, 1)`!
   - `pure_shell_diag3_plus_cross_decomposition`: Splits `shellL2P p (b + 1)` and `shiftedShellL2P p (b + 1)`
     into `diag3ShellTerm + crossShellTerm`, proving `diag3ShellTerm < shellL2P p b` strictly for ALL
     `p ∈ (0, 48635 / 100000]` and ALL `b : ℕ` (so 100% of any subcritical amplification on `97.27%` of `(0, 1/2)`
     MUST come strictly from the `3 ∤ d` cross-fiber term `crossShellTerm > 0`!).

2. **§2 `[JD1B]` + `[JE1A]` General `v_min`-Transfer Operator `vMinMarkovOpP`, Exact `2`-Line Conjugation
   `P_p^{(v_min + 2)} = P_p^{(v_min)} ∘ T_4`, & Barrier #11A Exact `1`-Step AND `2`-Step Pure-Shell
   Singular-Value Isometry (`V ≥ 2` vs `SHIFT`!)**:
   - Unifies `SHIFT` (`v_min = 0`), `TRUE` (`v_min = 1`), and `V ≥ 2` (`v_min = 2`) under `vMinMarkovOpP v_min p m`.
   - `vMinMarkovOpP_add_two_eq_comp_tFour`: Exact all-`v_min`, all-`p`, all-`m`, all-`g` conjugation
     `vMinMarkovOpP (v_min + 2) p m g = vMinMarkovOpP v_min p m (tFourPullback m g)`!
   - `vMinMarkovOpP_l2_eq_tFour_parseval` & `vMinMarkovOpP_preserves_isPureShell`: Exact `T_4`-orbit Parseval
     and pure-shell subspace preservation `W_b → W_{b+1}` for EVERY `v_min : ℕ`.
   - **`barrier_eleven_a_one_and_two_step_pure_shell_isometry`**: Proves unconditionally for ALL `p ∈ (0, 1)`,
     ALL `m : ℕ`, ALL `v_min : ℕ`, and ALL `g` (including pure shells `IsPureShell b g`):
     * `‖P_p^{(v₁)} g‖_2^2 = ‖P_p^{(v₂)} g‖_2^2` (`1`-step universal isometry ∀ `v₁, v₂`), AND
     * **`‖(P_p^{(v_min + 2)})^2 g‖_2^2 = ‖(P_p^{(v_min)})^2 (tFourPullback m g)‖_2^2`** (`2`-step exact isometry!),
     with `tFourPullback (b + 1)` an `L^2`-isometric bijection on `IsPureShell b` — proving `V ≥ 2` (bounded
     even at `p = 1/2`) and `SHIFT` (`v_min = 0`, blows up at `p < 0.4977`) have **IDENTICAL `1`-step AND `2`-step
     pure-shell singular spectra**, diverging for the VERY FIRST TIME at `d = 3`!

3. **§3 `[JD1B]` ALL-`b ≥ 1` Exact Block-Hadamard Flatness, Exact `T_4`-Fourier Transfer Matrix Formula,
   Exact Two-Value Modulus Theorem, & Barrier #10 (`1`-Step Incoherent Collapse)**:
   - `blockHadamardU0_and_U1_norm_sq_exact`: Via the `1`-line `3`-adic cross-difference identity
     `(1 + 3 γ A B x)(1 + 3 γ x) - (1 + 3 γ B x)(1 + 3 γ A x) = 3 γ x (A - 1)(B - 1)`, proves UNCONDITIONALLY
     for ALL `b ≥ 1` and ALL primitive modes `ω ∈ (ℤ/3^b ℤ)^×, ω' ∈ (ℤ/3^(b+1) ℤ)^×`:
     * **`‖U_0(ω', ω)‖^2 = if ω'.val % 3 = ω.val % 3 then 3^(b + 1) else 0`**,
     * **`‖U_1(ω', ω)‖^2 = if ω'.val % 3 ≠ ω.val % 3 then 3^(b + 1) else 0`**!
   - `dft3_tFourVec_vMinMarkovOpP_eq_mat_mul`: Exact closed-form `T_4`-Fourier transfer matrix
     `pureShellTransferMat v_min p b ω' ω` for ALL `v_min, b : ℕ`, `p ∈ (0, 1)`, and `g : ZMod (3^b) → ℝ`!
   - **`two_value_modulus_theorem_and_barrier_ten_incoherent_collapse`**:
     * Exact Two-Value Modulus Theorem for the phase-blind Markov matrix `Q^{(v_min)}(ω', ω) = ‖M^{(v_min)}(ω', ω)‖^2 / K_p(2π ω / 3^b)`,
     * Exact column-stochasticity `∑_{ω' ∈ (ℤ/3^(b+1) ℤ)^×} Q^{(v_min)}(ω', ω) = 1`,
     * **Barrier #10 (Exact `1`-Step Incoherent Collapse)**: For EVERY negation-symmetric weight `W(-ω') = W(ω')`
       (and in particular the amplification-cone indicator `1_{cos(2π ω'/3^(b+1)) > (1-p)^2}` AND `K_p(2π ω'/3^(b+1))` itself!),
       `∑_{ω' ∈ (ℤ/3^(b+1) ℤ)^×} Q^{(v_min)}(ω', ω) · W(ω') = (1 / (2 · 3^b)) ∑_{ω' ∈ (ℤ/3^(b+1) ℤ)^×} W(ω')`,
       completely independent of BOTH `ω` and `v_min` (`SHIFT`, `TRUE`, `V ≥ 2` identical)!

4. **§4 `[JE1C]` Exact `1`-Step Physical-Space `T_4`-Pairing Identities & Wave 8 Master Capstone**:
   - `exact_one_step_physical_space_tFour_pairings`: Proves unconditionally for ALL `m : ℕ` and ALL `u : ZMod (3^m)`
     the exact `1`-step physical-space `T_4`-pairing laws in `ZMod (3^(m+1))` separating `TRUE` (`2u + 1`),
     `SHIFT` (`8u + 3`), and `V ≥ 2` (`8u + 5`)!
   - Master capstone: `wall_one_three_fiber_slice_two_step_conjugation_block_hadamard_and_two_step_isometry_master`.
-/

namespace WallOneThreeFiberSliceContractionTwoStepConjugationBlockHadamardAndTwoStepIsometry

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

-- ============================================================================
-- §1. `[JD1A]` EXACT `3`-FIBER SLICE DECOMPOSITION `K_p = K_p^{(3)} + K_p^{(≠0)}`
--     & `97.27%` SUBCRITICAL UNIVERSAL CONTRACTION THEOREM
-- ============================================================================

/-- Exact `3`-fiber diagonal slice kernel
`K_p^{(3)}(θ) = Λ(3, p) · (1 - (1 - p)^12) / (1 - 2(1 - p)^6 cos(3θ) + (1 - p)^12)`. -/
noncomputable def threeFiberSliceKernel (p θ : ℝ) : ℝ :=
  apCriticalityLambda 3 p * (1 - (1 - p) ^ 12) /
    (1 - 2 * (1 - p) ^ 6 * Real.cos (3 * θ) + (1 - p) ^ 12)

/-- Exact `3 ∤ d` cross-fiber kernel `K_p^{(≠0)}(θ) = K_p(θ) - K_p^{(3)}(θ)`. -/
noncomputable def crossFiberKernel (p θ : ℝ) : ℝ :=
  tFourParsevalKernel p θ - threeFiberSliceKernel p θ

/-- Pure-shell `3`-fiber diagonal term `Diag3(b)` for `TRUE` (`v_shift = false`) and `SHIFT` (`v_shift = true`). -/
noncomputable def diag3ShellTerm (v_shift : Bool) (p : ℝ) (b : ℕ) : ℝ :=
  let δ : ZMod (3 ^ (b + 1)) → ℝ :=
    if v_shift then shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)
    else shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)
  ∑ ω ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0),
    ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 *
      threeFiberSliceKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))

/-- Pure-shell `3 ∤ d` cross-fiber term `Cross(b)` for `TRUE` (`v_shift = false`) and `SHIFT` (`v_shift = true`). -/
noncomputable def crossShellTerm (v_shift : Bool) (p : ℝ) (b : ℕ) : ℝ :=
  let δ : ZMod (3 ^ (b + 1)) → ℝ :=
    if v_shift then shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)
    else shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)
  ∑ ω ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0),
    ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ω‖ ^ 2 *
      crossFiberKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))

/-- **EXACT `3`-POINT COSINE-AVERAGING IDENTITY (`[JD1A]`)**:
For EVERY `p ∈ (0, 1)` and EVERY `θ : ℝ`, averaging `tFourParsevalKernel p` over `{θ, θ + 2π/3, θ + 4π/3}`
annihilates all `3 ∤ d` Fourier harmonics and produces `threeFiberSliceKernel p θ` EXACTLY! -/
theorem threeFiberSliceKernel_eq_three_point_avg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) :
    threeFiberSliceKernel p θ =
      (1 / 3 : ℝ) * (tFourParsevalKernel p θ +
        tFourParsevalKernel p (θ + 2 * Real.pi / 3) +
        tFourParsevalKernel p (θ + 4 * Real.pi / 3)) := by
  unfold threeFiberSliceKernel tFourParsevalKernel apCriticalityLambda
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h2p : 0 < 2 - p := by linarith
  have hp_eq : p = 1 - r := by dsimp only [r]; ring
  have h2p_eq : 2 - p = 1 + r := by dsimp only [r]; ring
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin_2pi3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos_4pi3 : Real.cos (4 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_three]
  have hsin_4pi3 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_three]
  set c : ℝ := Real.cos θ
  set s : ℝ := Real.sin θ
  have hsc : s ^ 2 = 1 - c ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ; linarith
  have hcos3 : Real.cos (3 * θ) = 4 * c ^ 3 - 3 * c := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.cos_add, Real.cos_two_mul, Real.sin_two_mul]
    have h1 : 2 * s * c * s = 2 * c * s ^ 2 := by ring
    change (2 * c ^ 2 - 1) * c - 2 * s * c * s = 4 * c ^ 3 - 3 * c
    rw [h1, hsc]; ring
  have hcos1 : Real.cos (θ + 2 * Real.pi / 3) = -(1 / 2 : ℝ) * c - Real.sqrt 3 / 2 * s := by
    rw [Real.cos_add, hcos_2pi3, hsin_2pi3]; ring
  have hcos2 : Real.cos (θ + 4 * Real.pi / 3) = -(1 / 2 : ℝ) * c + Real.sqrt 3 / 2 * s := by
    rw [Real.cos_add, hcos_4pi3, hsin_4pi3]; ring
  have hden_pos : ∀ α : ℝ, 0 < 1 - 2 * r ^ 2 * Real.cos α + r ^ 4 := by
    intro α
    have h1 : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
    have h2 : Real.cos α ≤ 1 := Real.cos_le_one α
    have h3 : 2 * r ^ 2 * Real.cos α ≤ 2 * r ^ 2 := by nlinarith
    linarith [show (1 - r ^ 2) ^ 2 = 1 - 2 * r ^ 2 + r ^ 4 by ring]
  have hd0_pos := hden_pos θ
  have hd1_pos := hden_pos (θ + 2 * Real.pi / 3)
  have hd2_pos := hden_pos (θ + 4 * Real.pi / 3)
  have hd3_pos : 0 < 1 - 2 * r ^ 6 * Real.cos (3 * θ) + r ^ 12 := by
    have hr6_lt1 : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have h1 : 0 < (1 - r ^ 6) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : Real.cos (3 * θ) ≤ 1 := Real.cos_le_one _
    have h3 : 2 * r ^ 6 * Real.cos (3 * θ) ≤ 2 * r ^ 6 := by nlinarith [pow_nonneg hr0.le 6]
    linarith [show (1 - r ^ 6) ^ 2 = 1 - 2 * r ^ 6 + r ^ 12 by ring]
  set d0 : ℝ := 1 - 2 * r ^ 2 * Real.cos θ + r ^ 4
  set d1 : ℝ := 1 - 2 * r ^ 2 * Real.cos (θ + 2 * Real.pi / 3) + r ^ 4
  set d2 : ℝ := 1 - 2 * r ^ 2 * Real.cos (θ + 4 * Real.pi / 3) + r ^ 4
  set d3 : ℝ := 1 - 2 * r ^ 6 * Real.cos (3 * θ) + r ^ 12
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hd1d2 : d1 * d2 = (1 + r ^ 2 * c + r ^ 4) ^ 2 - 3 * r ^ 4 * (1 - c ^ 2) := by
    dsimp only [d1, d2]; rw [hcos1, hcos2]
    have h1 :
        (1 - 2 * r ^ 2 * (-(1 / 2) * c - Real.sqrt 3 / 2 * s) + r ^ 4) *
          (1 - 2 * r ^ 2 * (-(1 / 2) * c + Real.sqrt 3 / 2 * s) + r ^ 4) =
        (1 + r ^ 2 * c + r ^ 4) ^ 2 - Real.sqrt 3 ^ 2 * r ^ 4 * s ^ 2 := by ring
    rw [h1, hsqrt3, hsc]
  have hd1_add_d2 : d1 + d2 = 2 * (1 + r ^ 2 * c + r ^ 4) := by
    dsimp only [d1, d2]; rw [hcos1, hcos2]; ring
  have hprod : d0 * d1 * d2 = d3 := by
    calc d0 * d1 * d2 = d0 * (d1 * d2) := by ring
      _ = (1 - 2 * r ^ 2 * c + r ^ 4) * ((1 + r ^ 2 * c + r ^ 4) ^ 2 - 3 * r ^ 4 * (1 - c ^ 2)) := by
          rw [hd1d2]
      _ = 1 - 2 * r ^ 6 * (4 * c ^ 3 - 3 * c) + r ^ 12 := by ring
      _ = d3 := by dsimp only [d3]; rw [hcos3]
  have hpair : d1 * d2 + d0 * d2 + d0 * d1 = 3 * (1 + r ^ 4 + r ^ 8) := by
    calc d1 * d2 + d0 * d2 + d0 * d1 = d1 * d2 + d0 * (d1 + d2) := by ring
      _ = ((1 + r ^ 2 * c + r ^ 4) ^ 2 - 3 * r ^ 4 * (1 - c ^ 2)) +
            (1 - 2 * r ^ 2 * c + r ^ 4) * (2 * (1 + r ^ 2 * c + r ^ 4)) := by
          rw [hd1d2, hd1_add_d2]
      _ = 3 * (1 + r ^ 4 + r ^ 8) := by ring
  change (3 : ℝ) * p / (2 - p) * (1 - r ^ 12) / d3 =
    1 / 3 * (3 * p ^ 2 * (1 + r ^ 2) / d0 + 3 * p ^ 2 * (1 + r ^ 2) / d1 +
      3 * p ^ 2 * (1 + r ^ 2) / d2)
  have hrhs :
      1 / 3 * (3 * p ^ 2 * (1 + r ^ 2) / d0 + 3 * p ^ 2 * (1 + r ^ 2) / d1 +
        3 * p ^ 2 * (1 + r ^ 2) / d2) =
      p ^ 2 * (1 + r ^ 2) * (d1 * d2 + d0 * d2 + d0 * d1) / (d0 * d1 * d2) := by
    field_simp [hd0_pos.ne', hd1_pos.ne', hd2_pos.ne']
  rw [hrhs, hpair, hprod]
  field_simp [h2p.ne', hd3_pos.ne']
  rw [hp_eq]; ring

/-- **EXACT `3`-FIBER SLICE BOUNDS & `97.27%` SUBCRITICAL UNIVERSAL CONTRACTION (`[JD1A]`)**:
1. For EVERY `p ∈ (0, 1)` and EVERY `θ : ℝ`:
   `0 < Λ(3, p) (1 - r^6)/(1 + r^6) ≤ K_p^{(3)}(θ) ≤ K_p^{(3)}(0) = Λ(3, p) (1 + r^6)/(1 - r^6)`.
2. Exact rational values: `K_{1/4}^{(3)}(0) = 14475 / 23569` and `K_{1/2}^{(3)}(0) = 65 / 63`.
3. **Universal `97.27%` Subcritical Contraction**: For EVERY `p ∈ (0, 48635 / 100000]`,
   **`threeFiberSliceKernel p 0 < 1`** STRICTLY (hence `threeFiberSliceKernel p θ < 1` for ALL `θ : ℝ`!),
   while for EVERY `p ∈ [48636 / 100000, 1)`, **`1 < threeFiberSliceKernel p 0`** STRICTLY! -/
theorem threeFiberSliceKernel_bounds_and_97pct_subcritical_contraction :
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ θ : ℝ,
      0 < apCriticalityLambda 3 p * ((1 - (1 - p) ^ 6) / (1 + (1 - p) ^ 6)) ∧
      apCriticalityLambda 3 p * ((1 - (1 - p) ^ 6) / (1 + (1 - p) ^ 6)) ≤ threeFiberSliceKernel p θ ∧
      threeFiberSliceKernel p θ ≤ threeFiberSliceKernel p 0 ∧
      threeFiberSliceKernel p 0 = apCriticalityLambda 3 p * ((1 + (1 - p) ^ 6) / (1 - (1 - p) ^ 6))) ∧
    threeFiberSliceKernel (1 / 4) 0 = 14475 / 23569 ∧
    threeFiberSliceKernel (1 / 2) 0 = 65 / 63 ∧
    (∀ {p : ℝ}, 0 < p → p ≤ 48635 / 100000 → threeFiberSliceKernel p 0 < 1) ∧
    (∀ {p : ℝ}, 48636 / 100000 ≤ p → p < 1 → 1 < threeFiberSliceKernel p 0) := by
  have h0_eq : ∀ {p : ℝ}, 0 < p → p < 1 →
      threeFiberSliceKernel p 0 = apCriticalityLambda 3 p * ((1 + (1 - p) ^ 6) / (1 - (1 - p) ^ 6)) := by
    intro p hp0 hp1
    unfold threeFiberSliceKernel
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr6 : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have h1m : 1 - r ^ 6 ≠ 0 := by linarith
    have hden : 1 - 2 * r ^ 6 * Real.cos (3 * 0) + r ^ 12 = (1 - r ^ 6) ^ 2 := by
      rw [mul_zero, Real.cos_zero]; ring
    rw [hden]
    have hnum : 1 - r ^ 12 = (1 - r ^ 6) * (1 + r ^ 6) := by ring
    rw [hnum]
    field_simp [h1m]
  have hQ_mono : ∀ {r₁ r₂ : ℝ}, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ 1 →
      r₁ + r₁ ^ 2 + r₁ ^ 3 + r₁ ^ 4 + r₁ ^ 5 - r₁ ^ 6 ≤
      r₂ + r₂ ^ 2 + r₂ ^ 3 + r₂ ^ 4 + r₂ ^ 5 - r₂ ^ 6 := by
    intro r₁ r₂ hr₁ hle hr₂
    have hr₂_nn : 0 ≤ r₂ := le_trans hr₁ hle
    have h1mr₂ : 0 ≤ 1 - r₂ := by linarith
    have h1mr₁5 : 0 ≤ 1 - r₁ ^ 5 := by
      have : r₁ ^ 5 ≤ 1 := pow_le_one₀ hr₁ (le_trans hle hr₂); linarith
    have hfac :
        (r₂ + r₂ ^ 2 + r₂ ^ 3 + r₂ ^ 4 + r₂ ^ 5 - r₂ ^ 6) -
        (r₁ + r₁ ^ 2 + r₁ ^ 3 + r₁ ^ 4 + r₁ ^ 5 - r₁ ^ 6) =
        (r₂ - r₁) * (
          (1 - r₁ ^ 5) + (r₂ + r₁) + (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) +
          (r₂ ^ 3 + r₂ ^ 2 * r₁ + r₂ * r₁ ^ 2 + r₁ ^ 3) +
          (1 - r₂) * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4)) := by ring
    have hnn : 0 ≤ (r₂ - r₁) * (
          (1 - r₁ ^ 5) + (r₂ + r₁) + (r₂ ^ 2 + r₂ * r₁ + r₁ ^ 2) +
          (r₂ ^ 3 + r₂ ^ 2 * r₁ + r₂ * r₁ ^ 2 + r₁ ^ 3) +
          (1 - r₂) * (r₂ ^ 4 + r₂ ^ 3 * r₁ + r₂ ^ 2 * r₁ ^ 2 + r₂ * r₁ ^ 3 + r₁ ^ 4)) := by
      apply mul_nonneg (by linarith)
      positivity
    linarith
  have hchar : ∀ {p : ℝ}, 0 < p → p < 1 →
      1 - threeFiberSliceKernel p 0 =
        2 * p * ((1 - p) + (1 - p) ^ 2 + (1 - p) ^ 3 + (1 - p) ^ 4 + (1 - p) ^ 5 - (1 - p) ^ 6 - 1) /
          ((2 - p) * (1 - (1 - p) ^ 6)) := by
    intro p hp0 hp1
    rw [h0_eq hp0 hp1]
    unfold apCriticalityLambda
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr6 : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have h2p : 2 - p ≠ 0 := by linarith
    have h1m : 1 - r ^ 6 ≠ 0 := by linarith
    field_simp [h2p, h1m]
    have hp_eq : p = 1 - r := by dsimp only [r]; ring
    rw [hp_eq]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp0 hp1 θ
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr6_pos : 0 < r ^ 6 := pow_pos hr0 6
    have hr6_lt1 : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have hlam_pos : 0 < apCriticalityLambda 3 p := by
      unfold apCriticalityLambda; exact div_pos (by linarith) (by linarith)
    have hnum_pos : 0 < apCriticalityLambda 3 p * (1 - r ^ 12) := by
      have : r ^ 12 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
      exact mul_pos hlam_pos (by linarith)
    have hden_lo : 0 < (1 - r ^ 6) ^ 2 := sq_pos_of_pos (by linarith)
    have hden_le1 : (1 - r ^ 6) ^ 2 ≤ 1 - 2 * r ^ 6 * Real.cos (3 * θ) + r ^ 12 := by
      have hcos := Real.cos_le_one (3 * θ)
      have : 2 * r ^ 6 * Real.cos (3 * θ) ≤ 2 * r ^ 6 := by nlinarith
      linarith [show (1 - r ^ 6) ^ 2 = 1 - 2 * r ^ 6 + r ^ 12 by ring]
    have hden_le2 : 1 - 2 * r ^ 6 * Real.cos (3 * θ) + r ^ 12 ≤ (1 + r ^ 6) ^ 2 := by
      have hcos := Real.neg_one_le_cos (3 * θ)
      have : -(2 * r ^ 6) ≤ 2 * r ^ 6 * Real.cos (3 * θ) := by nlinarith
      linarith [show (1 + r ^ 6) ^ 2 = 1 + 2 * r ^ 6 + r ^ 12 by ring]
    have hden_pos : 0 < 1 - 2 * r ^ 6 * Real.cos (3 * θ) + r ^ 12 := lt_of_lt_of_le hden_lo hden_le1
    have hlo_eq : apCriticalityLambda 3 p * ((1 - r ^ 6) / (1 + r ^ 6)) =
        apCriticalityLambda 3 p * (1 - r ^ 12) / (1 + r ^ 6) ^ 2 := by
      have h1p : 1 + r ^ 6 ≠ 0 := by linarith
      field_simp [h1p]; ring
    have hhi_eq : apCriticalityLambda 3 p * ((1 + r ^ 6) / (1 - r ^ 6)) =
        apCriticalityLambda 3 p * (1 - r ^ 12) / (1 - r ^ 6) ^ 2 := by
      have h1m : 1 - r ^ 6 ≠ 0 := by linarith
      field_simp [h1m]; ring
    refine ⟨mul_pos hlam_pos (div_pos (by linarith) (by linarith)), ?_, ?_, h0_eq hp0 hp1⟩
    · rw [hlo_eq]; unfold threeFiberSliceKernel
      exact div_le_div_of_nonneg_left hnum_pos.le hden_pos hden_le2
    · rw [h0_eq hp0 hp1, hhi_eq]; unfold threeFiberSliceKernel
      exact div_le_div_of_nonneg_left hnum_pos.le hden_lo hden_le1
  · rw [h0_eq (by norm_num) (by norm_num)]; unfold apCriticalityLambda; norm_num
  · rw [h0_eq (by norm_num) (by norm_num)]; unfold apCriticalityLambda; norm_num
  · intro p hp0 hp_le
    have hp1 : p < 1 := by linarith
    have hr_ge : (51365 / 100000 : ℝ) ≤ 1 - p := by linarith
    have hr_le : 1 - p ≤ 1 := by linarith
    have hQ0 : (1 : ℝ) < (51365 / 100000 : ℝ) + (51365 / 100000) ^ 2 + (51365 / 100000) ^ 3 +
        (51365 / 100000) ^ 4 + (51365 / 100000) ^ 5 - (51365 / 100000) ^ 6 := by norm_num
    have hQ_gt1 : 1 < (1 - p) + (1 - p) ^ 2 + (1 - p) ^ 3 + (1 - p) ^ 4 + (1 - p) ^ 5 - (1 - p) ^ 6 :=
      lt_of_lt_of_le hQ0 (hQ_mono (by norm_num) hr_ge hr_le)
    have hden_pos : 0 < (2 - p) * (1 - (1 - p) ^ 6) := by
      have : (1 - p) ^ 6 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by decide)
      exact mul_pos (by linarith) (by linarith)
    have hdiff_pos : 0 < 1 - threeFiberSliceKernel p 0 := by
      rw [hchar hp0 hp1]
      exact div_pos (by nlinarith) hden_pos
    linarith
  · intro p hp_ge hp1
    have hp0 : 0 < p := by linarith
    have hr0 : 0 ≤ 1 - p := by linarith
    have hr_le : 1 - p ≤ (51364 / 100000 : ℝ) := by linarith
    have hQ0 : (51364 / 100000 : ℝ) + (51364 / 100000) ^ 2 + (51364 / 100000) ^ 3 +
        (51364 / 100000) ^ 4 + (51364 / 100000) ^ 5 - (51364 / 100000) ^ 6 < 1 := by norm_num
    have hQ_lt1 : (1 - p) + (1 - p) ^ 2 + (1 - p) ^ 3 + (1 - p) ^ 4 + (1 - p) ^ 5 - (1 - p) ^ 6 < 1 :=
      lt_of_le_of_lt (hQ_mono hr0 hr_le (by norm_num)) hQ0
    have hden_pos : 0 < (2 - p) * (1 - (1 - p) ^ 6) := by
      have : (1 - p) ^ 6 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by decide)
      exact mul_pos (by linarith) (by linarith)
    have hdiff_neg : 1 - threeFiberSliceKernel p 0 < 0 := by
      rw [hchar hp0 hp1]
      exact div_neg_of_neg_of_pos (by nlinarith) hden_pos
    linarith

/-- **EXACT PURE-SHELL `Diag3 + Cross` DECOMPOSITION & `97.27%` SUBCRITICAL CROSS-NECESSITY (`[JD1A]`)**:
For EVERY `p ∈ (0, 1)` and EVERY `b : ℕ`:
1. `shellL2P p (b + 1) = diag3ShellTerm false p b + crossShellTerm false p b` AND
   `shiftedShellL2P p (b + 1) = diag3ShellTerm true p b + crossShellTerm true p b`.
2. Unconditional `Diag3` upper cap:
   `diag3ShellTerm false p b ≤ threeFiberSliceKernel p 0 * shellL2P p b` AND
   `diag3ShellTerm true p b ≤ threeFiberSliceKernel p 0 * shiftedShellL2P p b`.
3. **`97.27%` Subcritical Cross-Necessity**: For EVERY `p ∈ (0, 48635 / 100000]` and EVERY `b : ℕ`:
   - `diag3ShellTerm false p b < shellL2P p b` AND `diag3ShellTerm true p b < shiftedShellL2P p b` STRICTLY!
   - Therefore, whenever `shellL2P p b ≤ shellL2P p (b + 1)` (resp. `shiftedShellL2P p b ≤ shiftedShellL2P p (b + 1)`),
     we MUST have **`0 < crossShellTerm false p b`** (resp. **`0 < crossShellTerm true p b`**) STRICTLY! -/
theorem pure_shell_diag3_plus_cross_decomposition {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : ℕ) :
    (shellL2P p (b + 1) = diag3ShellTerm false p b + crossShellTerm false p b ∧
     shiftedShellL2P p (b + 1) = diag3ShellTerm true p b + crossShellTerm true p b) ∧
    (diag3ShellTerm false p b ≤ threeFiberSliceKernel p 0 * shellL2P p b ∧
     diag3ShellTerm true p b ≤ threeFiberSliceKernel p 0 * shiftedShellL2P p b) ∧
    (p ≤ 48635 / 100000 →
      diag3ShellTerm false p b < shellL2P p b ∧
      diag3ShellTerm true p b < shiftedShellL2P p b ∧
      (shellL2P p b ≤ shellL2P p (b + 1) → 0 < crossShellTerm false p b) ∧
      (shiftedShellL2P p b ≤ shiftedShellL2P p (b + 1) → 0 < crossShellTerm true p b)) := by
  obtain ⟨hzero, hpars_t, hpars_s, ⟨hpos_t, hpos_s⟩, hprob_t, _, _⟩ :=
    (pure_shell_tFour_parseval_and_amplification_cone hp0 hp1).1 b
  have hsum_t : shellL2P p (b + 1) = diag3ShellTerm false p b + crossShellTerm false p b := by
    rw [hpars_t]; unfold diag3ShellTerm crossShellTerm crossFiberKernel
    simp only [Bool.false_eq_true, ↓reduceIte, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hsum_s : shiftedShellL2P p (b + 1) = diag3ShellTerm true p b + crossShellTerm true p b := by
    rw [hpars_s]; unfold diag3ShellTerm crossShellTerm crossFiberKernel
    simp only [↓reduceIte, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => by ring
  have hsh_t_eq : shellL2P p b =
      ∑ ω ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0),
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) (shellDiff3 b (syrMeasureP p (b + 1)) (syrMeasureP p b)) a : ℂ)) ω‖ ^ 2 := by
    have h := hprob_t
    rw [← Finset.sum_div, div_eq_iff hpos_t.ne', one_mul] at h
    exact h.symm
  have hsh_s_eq : shiftedShellL2P p b =
      ∑ ω ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0),
        ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) (shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)) a : ℂ)) ω‖ ^ 2 := by
    set δs := shellDiff3 b (shiftedSyrMeasureP p (b + 1)) (shiftedSyrMeasureP p b)
    have hparseval : ∑ ω : ZMod (3 ^ (b + 1)), ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 =
        ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ a : ZMod (3 ^ (b + 1)), (tFourVec (b + 1) δs a) ^ 2 := by
      have hC : ((∑ ω : ZMod (3 ^ (b + 1)), ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 : ℝ) : ℂ) =
          (((3 ^ (b + 1) : ℕ) : ℝ) * ∑ a : ZMod (3 ^ (b + 1)), (tFourVec (b + 1) δs a) ^ 2 : ℝ) := by
        have hstar : ∀ ω : ZMod (3 ^ (b + 1)),
            starRingEnd ℂ (dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω) =
              dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) (-ω) := by
          intro ω; unfold dft3; rw [map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [map_mul, Complex.conj_ofReal, e3_conj]; congr 2; ring
        have hns : ∀ ω : ZMod (3 ^ (b + 1)),
            ((‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 : ℝ) : ℂ) =
              dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) (-ω) *
                dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω := by
          intro ω; rw [← hstar ω, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_sum]; simp_rw [hns]
        have hexp :
            ∑ ω : ZMod (3 ^ (b + 1)),
              dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) (-ω) *
                dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω =
            ∑ a : ZMod (3 ^ (b + 1)), ∑ c : ZMod (3 ^ (b + 1)),
              (tFourVec (b + 1) δs a : ℂ) * (tFourVec (b + 1) δs c : ℂ) *
                ∑ ω : ZMod (3 ^ (b + 1)), e3 (b + 1) (ω * (c - a)) := by
          have hpt : ∀ ω : ZMod (3 ^ (b + 1)),
              dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) (-ω) *
                dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω =
              ∑ a : ZMod (3 ^ (b + 1)), ∑ c : ZMod (3 ^ (b + 1)),
                (tFourVec (b + 1) δs a : ℂ) * (tFourVec (b + 1) δs c : ℂ) *
                  e3 (b + 1) (ω * (c - a)) := by
            intro ω; unfold dft3; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have he : e3 (b + 1) (-ω * a) * e3 (b + 1) (ω * c) = e3 (b + 1) (ω * (c - a)) := by
              rw [← e3_add]; congr 1; ring
            calc (tFourVec (b + 1) δs a : ℂ) * e3 (b + 1) (-ω * a) *
                  ((tFourVec (b + 1) δs c : ℂ) * e3 (b + 1) (ω * c))
                = (tFourVec (b + 1) δs a : ℂ) * (tFourVec (b + 1) δs c : ℂ) *
                  (e3 (b + 1) (-ω * a) * e3 (b + 1) (ω * c)) := by ring
              _ = _ := by rw [he]
          simp_rw [hpt]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
        rw [hexp]
        have hcoll :
            ∑ a : ZMod (3 ^ (b + 1)), ∑ c : ZMod (3 ^ (b + 1)),
              (tFourVec (b + 1) δs a : ℂ) * (tFourVec (b + 1) δs c : ℂ) *
                ∑ ω : ZMod (3 ^ (b + 1)), e3 (b + 1) (ω * (c - a)) =
            ((3 ^ (b + 1) : ℕ) : ℂ) * ∑ a : ZMod (3 ^ (b + 1)), ((tFourVec (b + 1) δs a) ^ 2 : ℂ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [sub_self, mul_zero, e3_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
              nsmul_eq_mul, mul_one]; ring
          · intro c _ hne
            have hne1 : e3 (b + 1) (c - a) ≠ 1 := e3_ne_one_of_ne_zero (sub_ne_zero.mpr hne)
            have hsum0 : ∑ ω : ZMod (3 ^ (b + 1)), e3 (b + 1) (ω * (c - a)) = 0 := by
              have hsh : e3 (b + 1) (c - a) * ∑ ω : ZMod (3 ^ (b + 1)), e3 (b + 1) (ω * (c - a)) =
                  ∑ ω : ZMod (3 ^ (b + 1)), e3 (b + 1) (ω * (c - a)) := by
                rw [Finset.mul_sum]
                refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun ω => ?_
                have he : Equiv.addRight 1 ω = ω + 1 := rfl
                rw [he, ← e3_add]; congr 1; ring
              exact (mul_eq_zero.mp (by linear_combination hsh)).resolve_left (sub_ne_zero.mpr hne1)
            rw [hsum0, mul_zero]
          · intro h; exact (h (Finset.mem_univ a)).elim
        rw [hcoll, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ => by push_cast; rfl
      exact_mod_cast hC
    have hfilt_eq :
        ∑ ω : ZMod (3 ^ (b + 1)), ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 =
        ∑ ω ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω => ω.val % 3 ≠ 0),
          ‖dft3 (b + 1) (fun a => (tFourVec (b + 1) δs a : ℂ)) ω‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hnot => ?_
      have h0 : ω.val % 3 = 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot; exact hnot
      rw [(hzero ω h0).2, norm_zero, zero_pow (by decide)]
    have ht4_l2 : ∑ a : ZMod (3 ^ (b + 1)), (tFourVec (b + 1) δs a) ^ 2 =
        ∑ x : ZMod (3 ^ (b + 1)), (δs x) ^ 2 :=
      Fintype.sum_equiv (Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1) _ _
        fun _ => rfl
    have hδs_l2 : ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (b + 1)), (δs x) ^ 2 =
        shiftedShellL2P p b := by
      have hm := (syrMeasureP_and_shifted_marginal_eq hp0 hp1 b).2
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have hfib_sum : ∀ f : ZMod (3 ^ (b + 1)) → ℝ,
          ∑ x : ZMod (3 ^ (b + 1)), f x =
          ∑ y : ZMod (3 ^ b), (f ((y.val : ℕ) : ZMod (3 ^ (b + 1))) +
            f ((y.val + 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
            f ((y.val + 2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) := by
        intro f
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
        rw [Fintype.sum_equiv e _ (fun yc => f (e.symm yc)) (fun x => by rw [e.symm_apply_apply]),
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Fin.sum_univ_three]
        dsimp only [e, Equiv.coe_fn_symm_mk]
        simp only [Fin.val_zero, zero_mul, add_zero, Fin.val_one, one_mul, Fin.val_two]
      unfold shiftedShellL2P shiftedSyrL2P
      rw [hfib_sum (fun x => (δs x) ^ 2), hfib_sum (fun x => (shiftedSyrMeasureP p (b + 1) x) ^ 2),
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hl : ∀ c : ℕ, c < 3 →
          lift3 b (shiftedSyrMeasureP p b) ((y.val + c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
            (1 / 3 : ℝ) * shiftedSyrMeasureP p b y := by
        intro c hc; unfold lift3; congr 2
        have hlt : y.val + c * 3 ^ b < 3 ^ (b + 1) := by
          have hc1 : (c + 1) * 3 ^ b ≤ 3 * 3 ^ b := Nat.mul_le_mul_right _ hc
          nlinarith [y.val_lt, h3p]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        apply ZMod.val_injective
        rw [ZMod.val_natCast, add_comm, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt y.val_lt]
      have hl0 := hl 0 (by decide); simp only [zero_mul, add_zero] at hl0
      have hl1 := hl 1 (by decide); simp only [one_mul] at hl1
      have hl2 := hl 2 (by decide)
      dsimp only [δs]; unfold shellDiff3
      rw [hl0, hl1, hl2, show ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) by rw [h3p]; push_cast; rfl]
      have hmy := hm y
      linear_combination -2 * ((3 ^ b : ℕ) : ℝ) * shiftedSyrMeasureP p b y * hmy
    rw [← hfilt_eq, hparseval, ht4_l2, hδs_l2]
  have hcap_t : diag3ShellTerm false p b ≤ threeFiberSliceKernel p 0 * shellL2P p b := by
    rw [hsh_t_eq, Finset.mul_sum]
    unfold diag3ShellTerm; simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (threeFiberSliceKernel_bounds_and_97pct_subcritical_contraction.1 hp0 hp1 _).2.2.1 (sq_nonneg _)
  have hcap_s : diag3ShellTerm true p b ≤ threeFiberSliceKernel p 0 * shiftedShellL2P p b := by
    rw [hsh_s_eq, Finset.mul_sum]
    unfold diag3ShellTerm; simp only [↓reduceIte]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (threeFiberSliceKernel_bounds_and_97pct_subcritical_contraction.1 hp0 hp1 _).2.2.1 (sq_nonneg _)
  refine ⟨⟨hsum_t, hsum_s⟩, ⟨hcap_t, hcap_s⟩, fun hp_le => ?_⟩
  have hK_lt1 : threeFiberSliceKernel p 0 < 1 :=
    threeFiberSliceKernel_bounds_and_97pct_subcritical_contraction.2.2.2.1 hp0 hp_le
  have hlt_t : diag3ShellTerm false p b < shellL2P p b := by nlinarith
  have hlt_s : diag3ShellTerm true p b < shiftedShellL2P p b := by nlinarith
  exact ⟨hlt_t, hlt_s, fun h => by linarith, fun h => by linarith⟩

-- ============================================================================
-- §2. `[JD1B]` + `[JE1A]` GENERAL `v_min`-TRANSFER OPERATOR `vMinMarkovOpP`,
--     EXACT `2`-LINE CONJUGATION `P_p^{(v_min + 2)} = P_p^{(v_min)} ∘ T_4`,
--     & BARRIER #11A EXACT `1`-STEP AND `2`-STEP PURE-SHELL ISOMETRY
-- ============================================================================

/-- General `v_min`-shifted `1`-step Syracuse transfer operator `P_p^{(v_min)} : ℝ^{3^m} → ℝ^{3^(m+1)}`:
`v_min = 0` is `SHIFT` (`V ≥ 0`), `v_min = 1` is `TRUE` (`V ≥ 1`), `v_min = 2` is `V ≥ 2`. -/
noncomputable def vMinMarkovOpP (v_min : ℕ) (p : ℝ) (m : ℕ) (μ : ZMod (3 ^ m) → ℝ)
    (x : ZMod (3 ^ (m + 1))) : ℝ :=
  ((1 - (1 - p) ^ (2 * 3 ^ m))⁻¹) *
    ∑ j ∈ Finset.range (2 * 3 ^ m),
      p * (1 - p) ^ j *
        (if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val % 3 = 1 then
          μ (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0)

/-- `T_4`-pullback operator `(f ∘ T_4)(u) = f(4 u + 1)` on `ZMod (3^m)`. -/
def tFourPullback (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (u : ZMod (3 ^ m)) : ℝ :=
  f (4 * u + 1)

/-- Pure-shell zero-`3`-fiber-sum subspace `W_b ⊂ ℝ^{3^(b+1)}`. -/
def IsPureShell (b : ℕ) (g : ZMod (3 ^ (b + 1)) → ℝ) : Prop :=
  ∀ x : ZMod (3 ^ (b + 1)),
    g x + g (x + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) +
      g (x + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) = 0

/-- Exact relation `vMinMarkovOpP v_min p m μ x = shiftedMarkovOpP p m μ (2^{v_min} * x)`
(specializing to `shiftedMarkovOpP` at `v_min = 0` and `markovOpP` at `v_min = 1`). -/
theorem vMinMarkovOpP_eq_shifted_mul_two_pow (v_min : ℕ) (p : ℝ) (m : ℕ) (μ : ZMod (3 ^ m) → ℝ)
    (x : ZMod (3 ^ (m + 1))) :
    vMinMarkovOpP v_min p m μ x =
      shiftedMarkovOpP p m μ ((2 : ZMod (3 ^ (m + 1))) ^ v_min * x) := by
  unfold vMinMarkovOpP shiftedMarkovOpP
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have heq : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x =
      (2 : ZMod (3 ^ (m + 1))) ^ j * ((2 : ZMod (3 ^ (m + 1))) ^ v_min * x) := by
    rw [pow_add (2 : ZMod (3 ^ (m + 1)))]; ring
  rw [heq]

theorem vMinMarkovOpP_zero_and_one (p : ℝ) (m : ℕ) (μ : ZMod (3 ^ m) → ℝ) :
    vMinMarkovOpP 0 p m μ = shiftedMarkovOpP p m μ ∧
    vMinMarkovOpP 1 p m μ = markovOpP p m μ := by
  constructor
  · funext x; rw [vMinMarkovOpP_eq_shifted_mul_two_pow, pow_zero, one_mul]
  · funext x; unfold vMinMarkovOpP markovOpP
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm 1 j]

/-- **EXACT `2`-LINE CONJUGATION `P_p^{(v_min + 2)} = P_p^{(v_min)} ∘ T_4` (`[JD1B]`)**:
For EVERY `v_min : ℕ`, EVERY `p : ℝ`, EVERY `m : ℕ`, and EVERY `g : ZMod (3^m) → ℝ`:
`vMinMarkovOpP (v_min + 2) p m g = vMinMarkovOpP v_min p m (tFourPullback m g)` IDENTICALLY!
In particular, `V ≥ 2` (`v_min = 2`, bounded even at `p = 1/2`) and `SHIFT` (`v_min = 0`, blows up at
`p < 0.4977`) are conjugated by a single shift along the `T_4`-cycle! -/
theorem vMinMarkovOpP_add_two_eq_comp_tFour (v_min : ℕ) (p : ℝ) (m : ℕ) (g : ZMod (3 ^ m) → ℝ) :
    vMinMarkovOpP (v_min + 2) p m g = vMinMarkovOpP v_min p m (tFourPullback m g) := by
  funext x
  unfold vMinMarkovOpP tFourPullback
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  set w : ZMod (3 ^ (m + 1)) := (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x
  have h4w : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + 2 + j) * x = 4 * w := by
    dsimp only [w]
    rw [show v_min + 2 + j = (v_min + j) + 2 by omega, pow_add (2 : ZMod (3 ^ (m + 1)))]
    norm_num; ring
  rw [h4w]
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [h3p]; exact dvd_mul_right 3 _
  have h4w_val : (4 * w).val = (4 * w.val) % 3 ^ (m + 1) := by
    have hc : (4 : ZMod (3 ^ (m + 1))) * w = ((4 * w.val : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  have hmod3 : (4 * w).val % 3 = w.val % 3 := by
    rw [h4w_val, Nat.mod_mod_of_dvd _ h3dvd]; omega
  rw [hmod3]
  split_ifs with hw
  · congr 1
    set u : ℕ := w.val / 3
    have hw_eq : w.val = 3 * u + 1 := by omega
    have h4w_nat : 4 * w.val = 3 * (4 * u + 1) + 1 := by omega
    have hdiv_mod : ((3 * (4 * u + 1) + 1) % 3 ^ (m + 1)) / 3 = (4 * u + 1) % 3 ^ m := by
      have hdm := Nat.div_add_mod (4 * u + 1) (3 ^ m)
      have hdecomp : 3 * (4 * u + 1) + 1 =
          3 ^ (m + 1) * ((4 * u + 1) / 3 ^ m) + (3 * ((4 * u + 1) % 3 ^ m) + 1) := by
        rw [h3p]; linarith
      have hlt : 3 * ((4 * u + 1) % 3 ^ m) + 1 < 3 ^ (m + 1) := by
        have hm := Nat.mod_lt (4 * u + 1) (by positivity : 0 < 3 ^ m); omega
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]; omega
    apply ZMod.val_injective
    rw [h4w_val, h4w_nat, hdiv_mod, ZMod.val_natCast]
    have hc : (4 : ZMod (3 ^ m)) * ((u : ℕ) : ZMod (3 ^ m)) + 1 =
        ((4 * u + 1 : ℕ) : ZMod (3 ^ m)) := by push_cast; rfl
    rw [hc, ZMod.val_natCast, Nat.mod_mod]
  · rfl

private theorem mul_two_pow_bijective_w8 (m k : ℕ) :
    Function.Bijective (fun x : ZMod (3 ^ m) => (2 : ZMod (3 ^ m)) ^ k * x) := by
  refine ⟨fun x y h => ?_, fun y => ⟨(inv2ModThreePow m) ^ k * y, ?_⟩⟩
  · have hmul := congrArg ((inv2ModThreePow m) ^ k * ·) h
    have hinv : (inv2ModThreePow m) ^ k * (2 : ZMod (3 ^ m)) ^ k = 1 := by
      rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
    rw [← mul_assoc, ← mul_assoc, hinv, one_mul, one_mul] at hmul
    exact hmul
  · dsimp only; rw [← mul_assoc, ← mul_pow, two_mul_inv2ModThreePow, one_pow, one_mul]

/-- Exact `T_4`-Fourier shift law: `dft3 m (tFourVec m (tFourPullback m g)) ω = e3 m (-ω) * dft3 m (tFourVec m g) ω`. -/
theorem dft3_tFourVec_tFourPullback (m : ℕ) (g : ZMod (3 ^ m) → ℝ) (ω : ZMod (3 ^ m)) :
    dft3 m (fun a => (tFourVec m (tFourPullback m g) a : ℂ)) ω =
      e3 m (-ω) * dft3 m (fun a => (tFourVec m g a : ℂ)) ω := by
  have ht4_succ : ∀ a : ZMod (3 ^ m), tFourVec m (tFourPullback m g) a = tFourVec m g (a + 1) := by
    intro a; unfold tFourVec tFourPullback
    have h3m_cyc : ∀ k : ℕ, tFourIter m (k + 3 ^ m) 0 = tFourIter m k 0 := by
      intro k
      induction k with
      | zero => rw [zero_add]; exact (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.2
      | succ k ihk =>
          rw [show k + 1 + 3 ^ m = (k + 3 ^ m) + 1 by omega]
          dsimp only [tFourIter]; rw [ihk]
    have h3m_mod : ∀ n : ℕ, tFourIter m (n % 3 ^ m) 0 = tFourIter m n 0 := by
      intro n
      have hdm := Nat.div_add_mod n (3 ^ m)
      have hmul : ∀ q r : ℕ, tFourIter m (r + q * 3 ^ m) 0 = tFourIter m r 0 := by
        intro q r
        induction q with
        | zero => simp
        | succ q ihq =>
            rw [show r + (q + 1) * 3 ^ m = (r + q * 3 ^ m) + 3 ^ m by ring, h3m_cyc, ihq]
      have := hmul (n / 3 ^ m) (n % 3 ^ m)
      rw [show n % 3 ^ m + n / 3 ^ m * 3 ^ m = n by linarith] at this
      exact this.symm
    have ha1_val : (a + 1 : ZMod (3 ^ m)).val = (a.val + 1) % 3 ^ m := by
      have hc : (a + 1 : ZMod (3 ^ m)) = ((a.val + 1 : ℕ) : ZMod (3 ^ m)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [ha1_val, h3m_mod]; rfl
  unfold dft3
  rw [Finset.mul_sum]
  let e : ZMod (3 ^ m) ≃ ZMod (3 ^ m) := Equiv.addRight 1
  refine Fintype.sum_equiv e _ _ fun a => ?_
  have he : e a = a + 1 := rfl
  dsimp only; rw [he, ht4_succ a]
  have he3 : e3 m (-ω) * e3 m (ω * (a + 1)) = e3 m (ω * a) := by
    rw [← e3_add]; congr 1; ring
  calc (tFourVec m g (a + 1) : ℂ) * e3 m (ω * a)
      = (tFourVec m g (a + 1) : ℂ) * (e3 m (-ω) * e3 m (ω * (a + 1))) := by rw [he3]
    _ = e3 m (-ω) * ((tFourVec m g (a + 1) : ℂ) * e3 m (ω * (a + 1))) := by ring

/-- Exact `T_4`-Orbit Parseval identity for EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, EVERY `m : ℕ`,
and EVERY `g : ZMod (3^m) → ℝ`! -/
theorem vMinMarkovOpP_l2_eq_tFour_parseval (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (m : ℕ) (g : ZMod (3 ^ m) → ℝ) :
    ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m g x) ^ 2 =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m g a : ℂ)) η‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
  have hsum : ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m g x) ^ 2 =
      ∑ x : ZMod (3 ^ (m + 1)), (shiftedMarkovOpP p m g x) ^ 2 := by
    let e := Equiv.ofBijective _ (mul_two_pow_bijective_w8 (m + 1) v_min)
    exact Fintype.sum_equiv e _ _ fun x => by
      rw [vMinMarkovOpP_eq_shifted_mul_two_pow]; rfl
  rw [hsum]
  exact shiftedMarkovOpP_l2_eq_tFour_parseval hp0 hp1 m g

/-- `tFourPullback` is an `L^2`-isometric bijection on `ZMod (3^m)` AND preserves the pure-shell subspace `W_b`! -/
theorem tFourPullback_preserves_isPureShell_and_l2 (b : ℕ) :
    (∀ g : ZMod (3 ^ (b + 1)) → ℝ, IsPureShell b g → IsPureShell b (tFourPullback (b + 1) g)) ∧
    (∀ m (g : ZMod (3 ^ m) → ℝ), ∑ x : ZMod (3 ^ m), (tFourPullback m g x) ^ 2 = ∑ x : ZMod (3 ^ m), (g x) ^ 2) ∧
    (∀ m, Function.Bijective (tFourPullback m)) ∧
    (∀ g : ZMod (3 ^ (b + 1)) → ℝ, IsPureShell b g →
      ∃ h : ZMod (3 ^ (b + 1)) → ℝ, IsPureShell b h ∧ tFourPullback (b + 1) h = g) := by
  have hbij_T4 : ∀ m, Function.Bijective (fun u : ZMod (3 ^ m) => (4 : ZMod (3 ^ m)) * u + 1) := by
    intro m
    let inv4 : ZMod (3 ^ m) := (inv2ModThreePow m) ^ 2
    have h4i : (4 : ZMod (3 ^ m)) * inv4 = 1 := by
      dsimp only [inv4]
      rw [show (4 : ZMod (3 ^ m)) = 2 ^ 2 by norm_num, ← mul_pow, two_mul_inv2ModThreePow, one_pow]
    refine ⟨fun u v h => ?_, fun y => ⟨inv4 * (y - 1), ?_⟩⟩
    · have h1 : (4 : ZMod (3 ^ m)) * u = 4 * v := by linear_combination h
      have h2 := congrArg (inv4 * ·) h1
      rw [← mul_assoc, ← mul_assoc, mul_comm inv4 4, h4i, one_mul, one_mul] at h2; exact h2
    · dsimp only; rw [← mul_assoc, h4i, one_mul, sub_add_cancel]
  have hshift_T4 : ∀ (x : ZMod (3 ^ (b + 1))) (c : ℕ),
      (4 : ZMod (3 ^ (b + 1))) * (x + ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) + 1 =
        (4 * x + 1) + ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
    intro x c
    have h3 : (3 : ZMod (3 ^ (b + 1))) * ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) = 0 := by
      have hc : (3 : ZMod (3 ^ (b + 1))) * ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
          ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 1))) := by
        rw [pow_succ' 3 b]; push_cast; ring
      rw [hc, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    linear_combination h3
  have hpres : ∀ g : ZMod (3 ^ (b + 1)) → ℝ, IsPureShell b g → IsPureShell b (tFourPullback (b + 1) g) := by
    intro g hg x; unfold tFourPullback
    have h1 := hshift_T4 x 1; simp only [one_mul] at h1
    have h2 := hshift_T4 x 2
    rw [h1, h2]; exact hg (4 * x + 1)
  refine ⟨hpres, ?_, ?_, ?_⟩
  · intro m g
    let e := Equiv.ofBijective _ (hbij_T4 m)
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro m
    let e := Equiv.ofBijective _ (hbij_T4 m)
    refine ⟨fun f₁ f₂ h => funext fun y => ?_, fun g => ⟨fun u => g (e.symm u), funext fun u => ?_⟩⟩
    · have := congrFun h (e.symm y); unfold tFourPullback at this
      have he : 4 * e.symm y + 1 = y := e.apply_symm_apply y
      rw [he] at this; exact this
    · unfold tFourPullback; exact congrArg g (e.symm_apply_apply u)
  · intro g hg
    let e := Equiv.ofBijective _ (hbij_T4 (b + 1))
    refine ⟨fun u => g (e.symm u), ?_, funext fun u => congrArg g (e.symm_apply_apply u)⟩
    intro x
    set y := e.symm x
    have hy : e y = x := e.apply_symm_apply x
    have h1 : e (y + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) = x + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      have hs := hshift_T4 y 1; simp only [one_mul] at hs
      change 4 * (y + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) + 1 = _; rw [hs]; exact congrArg (· + _) hy
    have h2 : e (y + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) = x + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      have hs := hshift_T4 y 2
      change 4 * (y + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) + 1 = _; rw [hs]; exact congrArg (· + _) hy
    have hs1 : e.symm (x + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) = y + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      rw [← h1, e.symm_apply_apply]
    have hs2 : e.symm (x + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) = y + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      rw [← h2, e.symm_apply_apply]
    dsimp only; rw [hs1, hs2]; exact hg y

/-- Every `vMinMarkovOpP v_min p (b + 1)` preserves the pure-shell subspace `W_b → W_{b + 1}`! -/
theorem vMinMarkovOpP_preserves_isPureShell (v_min : ℕ) {p : ℝ} (_hp0 : 0 < p) (_hp1 : p < 1) (b : ℕ)
    (g : ZMod (3 ^ (b + 1)) → ℝ) (hg : IsPureShell b g) :
    IsPureShell (b + 1) (vMinMarkovOpP v_min p (b + 1) g) := by
  have h2pow_ne0 : ∀ n : ℕ, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
    intro n; induction n with
    | zero => left; decide
    | succ k ihk =>
        rcases ihk with h1 | h2
        · right; rw [pow_succ, Nat.mul_mod, h1]
        · left; rw [pow_succ, Nat.mul_mod, h2]
  have hsh_pres : IsPureShell (b + 1) (shiftedMarkovOpP p (b + 1) g) := by
    intro x
    unfold shiftedMarkovOpP
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    suffices hzero : ∀ j ∈ Finset.range (2 * 3 ^ (b + 1)),
        (if ((2 : ZMod (3 ^ (b + 2))) ^ j * x).val % 3 = 1 then
          g (((((2 : ZMod (3 ^ (b + 2))) ^ j * x).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) +
        (if ((2 : ZMod (3 ^ (b + 2))) ^ j * (x + ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))).val % 3 = 1 then
          g (((((2 : ZMod (3 ^ (b + 2))) ^ j * (x + ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) +
        (if ((2 : ZMod (3 ^ (b + 2))) ^ j * (x + ((2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))).val % 3 = 1 then
          g (((((2 : ZMod (3 ^ (b + 2))) ^ j * (x + ((2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) = 0 by
      have hterm : ∀ j ∈ Finset.range (2 * 3 ^ (b + 1)),
          p * (1 - p) ^ j * (if ((2 : ZMod (3 ^ (b + 2))) ^ j * x).val % 3 = 1 then
            g (((((2 : ZMod (3 ^ (b + 2))) ^ j * x).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) +
          p * (1 - p) ^ j * (if ((2 : ZMod (3 ^ (b + 2))) ^ j * (x + ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))).val % 3 = 1 then
            g (((((2 : ZMod (3 ^ (b + 2))) ^ j * (x + ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) +
          p * (1 - p) ^ j * (if ((2 : ZMod (3 ^ (b + 2))) ^ j * (x + ((2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))).val % 3 = 1 then
            g (((((2 : ZMod (3 ^ (b + 2))) ^ j * (x + ((2 * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) else 0) = 0 := by
        intro j hj; rw [← mul_add, ← mul_add, hzero j hj, mul_zero]
      rw [Finset.sum_eq_zero hterm, mul_zero]
    intro j _
    set z : ZMod (3 ^ (b + 2)) := (2 : ZMod (3 ^ (b + 2))) ^ j * x
    have h2j_mod3 : ∀ c : ℕ, (2 : ZMod (3 ^ (b + 2))) ^ j * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
        ((((2 ^ j * c) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
      intro c
      have hc : (2 : ZMod (3 ^ (b + 2))) ^ j * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
          ((2 ^ j * c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; ring
      rw [hc]
      have hdm := Nat.div_add_mod (2 ^ j * c) 3
      have h3p2 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
      have heq : 2 ^ j * c * 3 ^ (b + 1) =
          (2 ^ j * c) % 3 * 3 ^ (b + 1) + 3 ^ (b + 2) * ((2 ^ j * c) / 3) := by
        rw [h3p2]
        calc 2 ^ j * c * 3 ^ (b + 1)
            = (3 * ((2 ^ j * c) / 3) + (2 ^ j * c) % 3) * 3 ^ (b + 1) := congrArg (· * 3 ^ (b + 1)) hdm.symm
          _ = _ := by ring
      have h0z : ((3 ^ (b + 2) * ((2 ^ j * c) / 3) : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      rw [heq, Nat.cast_add, h0z, add_zero]
    have h2j_ne0 : 2 ^ j % 3 = 1 ∨ 2 ^ j % 3 = 2 := h2pow_ne0 j
    have hshift_div : ∀ c : ℕ,
        (z + ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val % 3 = z.val % 3 ∧
        ((((z + ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val / 3 : ℕ) : ZMod (3 ^ (b + 1)))) =
          ((z.val / 3 : ℕ) : ZMod (3 ^ (b + 1))) + ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      intro c
      have h3p2 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
      have h3p1 : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [h3p2]; exact dvd_mul_right 3 _
      have hv : (z + ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))).val =
          (z.val + c * 3 ^ (b + 1)) % 3 ^ (b + 2) := by
        have hc : z + ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
            ((z.val + c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast]
      have hz_add3 : z.val + c * 3 ^ (b + 1) = z.val + 3 * (c * 3 ^ b) := by rw [h3p1]; ring
      refine ⟨by rw [hv, Nat.mod_mod_of_dvd _ h3dvd, hz_add3, Nat.add_mul_mod_self_left], ?_⟩
      apply ZMod.val_injective
      have hcast_rhs : ((z.val / 3 : ℕ) : ZMod (3 ^ (b + 1))) + ((c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
          ((z.val / 3 + c * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by push_cast; rfl
      rw [hcast_rhs, hv, ZMod.val_natCast, ZMod.val_natCast]
      have hdm := Nat.div_add_mod (z.val + c * 3 ^ (b + 1)) (3 ^ (b + 2))
      have hdiv_eq : (z.val + c * 3 ^ (b + 1)) % 3 ^ (b + 2) / 3 +
          3 ^ (b + 1) * ((z.val + c * 3 ^ (b + 1)) / 3 ^ (b + 2)) =
          z.val / 3 + c * 3 ^ b := by
        have h1 : (z.val + c * 3 ^ (b + 1)) / 3 = z.val / 3 + c * 3 ^ b := by
          rw [hz_add3, Nat.add_mul_div_left _ _ (by decide)]
        have hdiv_aux : ∀ M q rem : ℕ, M = 3 * 3 ^ (b + 1) →
            (M * q + rem) / 3 = 3 ^ (b + 1) * q + rem / 3 := by
          intro M q rem hM
          rw [hM, show 3 * 3 ^ (b + 1) * q + rem = rem + 3 * (3 ^ (b + 1) * q) by ring,
            Nat.add_mul_div_left _ _ (by decide)]; omega
        have h2 := hdiv_aux (3 ^ (b + 2)) ((z.val + c * 3 ^ (b + 1)) / 3 ^ (b + 2))
          ((z.val + c * 3 ^ (b + 1)) % 3 ^ (b + 2)) h3p2
        rw [hdm] at h2; omega
      have hlt : (z.val + c * 3 ^ (b + 1)) % 3 ^ (b + 2) / 3 < 3 ^ (b + 1) := by
        have := Nat.mod_lt (z.val + c * 3 ^ (b + 1)) (by positivity : 0 < 3 ^ (b + 2)); omega
      rw [Nat.mod_eq_of_lt hlt, ← hdiv_eq,
        add_comm ((z.val + c * 3 ^ (b + 1)) % 3 ^ (b + 2) / 3), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have h1 := h2j_mod3 1; simp only [one_mul, mul_one] at h1
    have h2 := h2j_mod3 2
    rw [mul_add, mul_add, h1, h2]
    rcases h2j_ne0 with h21 | h22
    · have h21' : 2 ^ j * 2 % 3 = 2 := by rw [Nat.mul_mod, h21]
      rw [h21, one_mul, h21']
      have hs1 := hshift_div 1; simp only [one_mul] at hs1
      have hs2 := hshift_div 2
      rw [hs1.1, hs2.1, hs1.2, hs2.2]
      split_ifs
      · exact hg ((z.val / 3 : ℕ) : ZMod (3 ^ (b + 1)))
      · ring
    · have h22' : 2 ^ j * 2 % 3 = 1 := by rw [Nat.mul_mod, h22]
      rw [h22, h22', one_mul]
      have hs1 := hshift_div 1; simp only [one_mul] at hs1
      have hs2 := hshift_div 2
      rw [hs1.1, hs2.1, hs1.2, hs2.2]
      split_ifs
      · linarith [hg ((z.val / 3 : ℕ) : ZMod (3 ^ (b + 1)))]
      · ring
  intro x
  rw [vMinMarkovOpP_eq_shifted_mul_two_pow, vMinMarkovOpP_eq_shifted_mul_two_pow,
    vMinMarkovOpP_eq_shifted_mul_two_pow, mul_add, mul_add]
  have h2v : ∀ c : ℕ, (2 : ZMod (3 ^ (b + 2))) ^ v_min * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
      ((((2 ^ v_min * c) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
    intro c
    have hc : (2 : ZMod (3 ^ (b + 2))) ^ v_min * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
        ((2 ^ v_min * c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; ring
    rw [hc]
    have hdm := Nat.div_add_mod (2 ^ v_min * c) 3
    have h3p2 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
    have heq : 2 ^ v_min * c * 3 ^ (b + 1) =
        (2 ^ v_min * c) % 3 * 3 ^ (b + 1) + 3 ^ (b + 2) * ((2 ^ v_min * c) / 3) := by
      rw [h3p2]
      calc 2 ^ v_min * c * 3 ^ (b + 1)
          = (3 * ((2 ^ v_min * c) / 3) + (2 ^ v_min * c) % 3) * 3 ^ (b + 1) := congrArg (· * 3 ^ (b + 1)) hdm.symm
        _ = _ := by ring
    have h0z : ((3 ^ (b + 2) * ((2 ^ v_min * c) / 3) : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [heq, Nat.cast_add, h0z, add_zero]
  have h2v_ne0 : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := h2pow_ne0 v_min
  have h1 := h2v 1; simp only [one_mul, mul_one] at h1
  have h2 := h2v 2
  rw [h1, h2]
  rcases h2v_ne0 with hv1 | hv2
  · have hv1' : 2 ^ v_min * 2 % 3 = 2 := by rw [Nat.mul_mod, hv1]
    rw [hv1, one_mul, hv1']; exact hsh_pres ((2 : ZMod (3 ^ (b + 2))) ^ v_min * x)
  · have hv2' : 2 ^ v_min * 2 % 3 = 1 := by rw [Nat.mul_mod, hv2]
    rw [hv2, hv2', one_mul]; linarith [hsh_pres ((2 : ZMod (3 ^ (b + 2))) ^ v_min * x)]

/-- **BARRIER #11A — EXACT `1`-STEP AND `2`-STEP PURE-SHELL SINGULAR-VALUE ISOMETRY (`[JE1A]`)**:
For EVERY `p ∈ (0, 1)`, EVERY `m : ℕ`, EVERY `v_min : ℕ`, and EVERY `g : ZMod (3^m) → ℝ`:
1. **`1`-Step Universal Isometry (`∀ v₁ v₂ : ℕ`)**:
   `‖vMinMarkovOpP v₁ p m g‖_2^2 = ‖vMinMarkovOpP v₂ p m g‖_2^2`!
2. **`2`-Step Exact Conjugation Isometry (`v_min + 2` vs `v_min`, in particular `V ≥ 2` vs `SHIFT`!)**:
   `‖vMinMarkovOpP (v_min + 2) p (m + 1) (vMinMarkovOpP (v_min + 2) p m g)‖_2^2 =`
   `‖vMinMarkovOpP v_min p (m + 1) (vMinMarkovOpP v_min p m (tFourPullback m g))‖_2^2`!
3. **Pure-Shell Operator-Norm & Rayleigh-Quotient Equivalence (`W_b → W_{b+2}`)**:
   Since `tFourPullback (b + 1)` is an `L^2`-isometric bijection preserving `IsPureShell b` AND
   `vMinMarkovOpP v_min` maps `W_b → W_{b+1} → W_{b+2}`, `(P_p^{(V ≥ 2)})^2` and `(P_p^{(SHIFT)})^2`
   have **IDENTICAL `1`-step AND `2`-step singular spectra**, diverging for the VERY FIRST TIME at `d = 3`! -/
theorem barrier_eleven_a_one_and_two_step_pure_shell_isometry {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (v₁ v₂ m : ℕ) (g : ZMod (3 ^ m) → ℝ),
      ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v₁ p m g x) ^ 2 =
        ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v₂ p m g x) ^ 2) ∧
    (∀ (v_min m : ℕ) (g : ZMod (3 ^ m) → ℝ),
      ∑ x : ZMod (3 ^ (m + 2)),
        (vMinMarkovOpP (v_min + 2) p (m + 1) (vMinMarkovOpP (v_min + 2) p m g) x) ^ 2 =
      ∑ x : ZMod (3 ^ (m + 2)),
        (vMinMarkovOpP v_min p (m + 1) (vMinMarkovOpP v_min p m (tFourPullback m g)) x) ^ 2) ∧
    (∀ (v_min b : ℕ) (g : ZMod (3 ^ (b + 1)) → ℝ), IsPureShell b g →
      IsPureShell (b + 2) (vMinMarkovOpP (v_min + 2) p (b + 2) (vMinMarkovOpP (v_min + 2) p (b + 1) g)) ∧
      IsPureShell (b + 2) (vMinMarkovOpP v_min p (b + 2) (vMinMarkovOpP v_min p (b + 1) (tFourPullback (b + 1) g)))) := by
  have h1step : ∀ (v₁ v₂ m : ℕ) (g : ZMod (3 ^ m) → ℝ),
      ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v₁ p m g x) ^ 2 =
        ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v₂ p m g x) ^ 2 := by
    intro v₁ v₂ m g
    have h1 := vMinMarkovOpP_l2_eq_tFour_parseval v₁ hp0 hp1 m g
    have h2 := vMinMarkovOpP_l2_eq_tFour_parseval v₂ hp0 hp1 m g
    have h3m_pos : (0 : ℝ) < ((3 ^ (m + 1) : ℕ) : ℝ) := by positivity
    nlinarith
  have ht4_iso : ∀ (v_min m : ℕ) (f : ZMod (3 ^ m) → ℝ),
      ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m (tFourPullback m f) x) ^ 2 =
        ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m f x) ^ 2 := by
    intro v_min m f
    have h1 := vMinMarkovOpP_l2_eq_tFour_parseval v_min hp0 hp1 m (tFourPullback m f)
    have h2 := vMinMarkovOpP_l2_eq_tFour_parseval v_min hp0 hp1 m f
    have hnorm : ∀ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m (tFourPullback m f) a : ℂ)) η‖ =
          ‖dft3 m (fun a => (tFourVec m f a : ℂ)) η‖ := by
      intro η
      rw [dft3_tFourVec_tFourPullback, norm_mul, e3_norm, one_mul]
    simp_rw [hnorm] at h1
    have h3m_pos : (0 : ℝ) < ((3 ^ (m + 1) : ℕ) : ℝ) := by positivity
    nlinarith
  refine ⟨h1step, ?_, ?_⟩
  · intro v_min m g
    rw [vMinMarkovOpP_add_two_eq_comp_tFour v_min p (m + 1),
      vMinMarkovOpP_add_two_eq_comp_tFour v_min p m]
    exact ht4_iso v_min (m + 1) (vMinMarkovOpP v_min p m (tFourPullback m g))
  · intro v_min b g hg
    exact ⟨vMinMarkovOpP_preserves_isPureShell (v_min + 2) hp0 hp1 (b + 1) _
        (vMinMarkovOpP_preserves_isPureShell (v_min + 2) hp0 hp1 b g hg),
      vMinMarkovOpP_preserves_isPureShell v_min hp0 hp1 (b + 1) _
        (vMinMarkovOpP_preserves_isPureShell v_min hp0 hp1 b _
          ((tFourPullback_preserves_isPureShell_and_l2 b).1 g hg))⟩

-- ============================================================================
-- §3. `[JD1B]` ALL-`b ≥ 1` EXACT BLOCK-HADAMARD FLATNESS, EXACT `T_4`-FOURIER
--     TRANSFER MATRIX, TWO-VALUE MODULUS THEOREM, & BARRIER #10
-- ============================================================================

/-- Inverse of the full `T_4`-orbit bijection `j ↦ tFourIter (b + 1) j.val 0` on `ZMod (3^(b+1))`. -/
noncomputable def tFourPos1 (b : ℕ) : ZMod (3 ^ (b + 1)) → ZMod (3 ^ (b + 1)) :=
  (Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1).symm

/-- `T_4`-orbit position `j_0(k)` of the branch-0 image `3 · T_4^k(0) + 1` in `ZMod (3^(b+1))`. -/
noncomputable def jBranch0 (b : ℕ) (k : ZMod (3 ^ b)) : ZMod (3 ^ (b + 1)) :=
  tFourPos1 b (((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))))

/-- `T_4`-orbit position `j_1(k)` of the branch-1 image `inv2 · (3 · T_4^k(0) + 1)` in `ZMod (3^(b+1))`. -/
noncomputable def jBranch1 (b : ℕ) (k : ZMod (3 ^ b)) : ZMod (3 ^ (b + 1)) :=
  tFourPos1 b (inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))))

/-- Exact `T_4`-orbit cross-DFT matrix `U_0(ω', ω) = ∑_k e3(b+1)(ω' · j_0(k)) · e3(b)(-ω · k)`. -/
noncomputable def blockHadamardU0 (b : ℕ) (ω' : ZMod (3 ^ (b + 1))) (ω : ZMod (3 ^ b)) : ℂ :=
  ∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * jBranch0 b k) * e3 b (-ω * k)

/-- Exact `T_4`-orbit cross-DFT matrix `U_1(ω', ω) = ∑_k e3(b+1)(ω' · j_1(k)) · e3(b)(-ω · k)`. -/
noncomputable def blockHadamardU1 (b : ℕ) (ω' : ZMod (3 ^ (b + 1))) (ω : ZMod (3 ^ b)) : ℂ :=
  ∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * jBranch1 b k) * e3 b (-ω * k)

/-- Exact `T_4`-Fourier `1`-step transfer matrix `M^{(v_min)}_{b → b+1}(ω', ω)` for EVERY `v_min, b : ℕ`
and EVERY `p ∈ (0, 1)`. -/
noncomputable def pureShellTransferMat (v_min : ℕ) (p : ℝ) (b : ℕ)
    (ω' : ZMod (3 ^ (b + 1))) (ω : ZMod (3 ^ b)) : ℂ :=
  let r : ℂ := ((1 - p : ℝ) : ℂ)
  let q : ℕ := v_min / 2
  let fac : ℂ := e3 b (-ω * ((q : ℕ) : ZMod (3 ^ b))) /
    (((3 ^ b : ℕ) : ℂ) * (1 - r ^ 2 * e3 b (-ω)))
  if v_min % 2 = 0 then
    ((p : ℂ) * blockHadamardU0 b ω' ω + (p : ℂ) * r * blockHadamardU1 b ω' ω) * fac
  else
    ((p : ℂ) * r * e3 b (-ω) * blockHadamardU0 b ω' ω + (p : ℂ) * blockHadamardU1 b ω' ω) * fac

/-- Phase-blind `1`-step Markov transition kernel `Q^{(v_min)}(ω', ω) = ‖M^{(v_min)}(ω', ω)‖^2 / K_p(2π ω / 3^b)`. -/
noncomputable def phaseBlindMarkovKernel (v_min : ℕ) (p : ℝ) (b : ℕ)
    (ω' : ZMod (3 ^ (b + 1))) (ω : ZMod (3 ^ b)) : ℝ :=
  ‖pureShellTransferMat v_min p b ω' ω‖ ^ 2 /
    tFourParsevalKernel p (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ))

private theorem four_pow_three_pow_lte_w8 (r : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ r) = 1 + 3 ^ (r + 1) * u ∧ u % 3 = 1 := by
  induction r with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ r ih =>
      obtain ⟨u, hu, hmod⟩ := ih
      refine ⟨u + 3 ^ (r + 1) * u ^ 2 + 3 ^ (2 * r + 1) * u ^ 3, ?_, ?_⟩
      · rw [pow_succ 3 r, pow_mul, hu]
        have hpow0 : 3 ^ (r + 2) * u = 3 * (3 ^ (r + 1) * u) := by rw [pow_succ' 3 (r + 1)]; ring
        have hpow1 : 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2) = 3 * (3 ^ (r + 1) * u) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          have h1 : 3 ^ (r + 2) * 3 ^ (r + 1) = 3 * 3 ^ ((r + 1) * 2) := by
            rw [← pow_add, ← pow_succ']; congr 1; omega
          calc 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2)
              = (3 ^ (r + 2) * 3 ^ (r + 1)) * u ^ 2 := by ring
            _ = (3 * 3 ^ ((r + 1) * 2)) * u ^ 2 := by rw [h1]
            _ = _ := by ring
        have hpow2 : 3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3) = (3 ^ (r + 1) * u) ^ 3 := by
          rw [mul_pow, ← pow_mul]
          have h2 : 3 ^ (r + 2) * 3 ^ (2 * r + 1) = 3 ^ ((r + 1) * 3) := by
            rw [← pow_add]; congr 1; omega
          calc 3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3)
              = (3 ^ (r + 2) * 3 ^ (2 * r + 1)) * u ^ 3 := by ring
            _ = 3 ^ ((r + 1) * 3) * u ^ 3 := by rw [h2]
        calc (1 + 3 ^ (r + 1) * u) ^ 3
            = 1 + 3 * (3 ^ (r + 1) * u) + 3 * (3 ^ (r + 1) * u) ^ 2 + (3 ^ (r + 1) * u) ^ 3 := by ring
          _ = 1 + 3 ^ (r + 2) * u + 3 ^ (r + 2) * (3 ^ (r + 1) * u ^ 2) +
                3 ^ (r + 2) * (3 ^ (2 * r + 1) * u ^ 3) := by rw [hpow0, hpow1, hpow2]
          _ = _ := by ring
      · have h3_1 : 3 ∣ 3 ^ (r + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have h3_2 : 3 ∣ 3 ^ (2 * r + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        obtain ⟨c1, hc1⟩ := h3_1
        obtain ⟨c2, hc2⟩ := h3_2
        have heq : u + 3 ^ (r + 1) * u ^ 2 + 3 ^ (2 * r + 1) * u ^ 3 =
            u + 3 * (c1 * u ^ 2 + c2 * u ^ 3) := by rw [hc1, hc2]; ring
        rw [heq, Nat.add_mul_mod_self_left, hmod]

private theorem four_pow_mul_three_pow_lte_w8 (t s0 : ℕ) :
    ∃ α : ℕ, 4 ^ (3 ^ t * s0) = 1 + 3 ^ (t + 1) * α ∧ α % 3 = s0 % 3 := by
  obtain ⟨u, hu, hum⟩ := four_pow_three_pow_lte_w8 t
  rw [pow_mul, hu]
  induction s0 with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ s0 ih =>
      obtain ⟨α, hα, hαm⟩ := ih
      refine ⟨α + u + 3 ^ (t + 1) * α * u, ?_, ?_⟩
      · rw [pow_succ, hα]; ring
      · have h3d : 3 ∣ 3 ^ (t + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        obtain ⟨c, hc⟩ := h3d
        have heq : α + u + 3 ^ (t + 1) * α * u = α + u + 3 * (c * α * u) := by rw [hc]; ring
        rw [heq, Nat.add_mul_mod_self_left, Nat.add_mod, hαm, hum]
        omega

private theorem nat_factor_three_pow (n : ℕ) (hn : 0 < n) :
    ∃ t s0 : ℕ, n = 3 ^ t * s0 ∧ s0 % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h3 : n % 3 = 0
      · have hpos : 0 < n / 3 := by omega
        have hlt : n / 3 < n := by omega
        obtain ⟨t, s0, hts, hs0⟩ := ih (n / 3) hlt hpos
        refine ⟨t + 1, s0, ?_, hs0⟩
        rw [pow_succ', mul_assoc, ← hts]; omega
      · exact ⟨0, n, by simp, h3⟩

private theorem four_pow_injective_zmod_w8 (m : ℕ) (a d : ZMod (3 ^ m))
    (h : (4 : ZMod (3 ^ (m + 1))) ^ a.val = (4 : ZMod (3 ^ (m + 1))) ^ d.val) : a = d := by
  have h1 := (tFourIter_eq_fourPowMod_div3_and_full_cycle m).1 a
  have h2 := (tFourIter_eq_fourPowMod_div3_and_full_cycle m).1 d
  have hfp : fourPowMod m a = fourPowMod m d := h
  have ht4 : tFourIter m a.val 0 = tFourIter m d.val 0 := by rw [h1, h2, hfp]
  exact (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.1.1 ht4

private theorem four_pow_add_zmod_w8 (m : ℕ) (a d : ZMod (3 ^ m)) :
    (4 : ZMod (3 ^ (m + 1))) ^ (a + d).val =
      (4 : ZMod (3 ^ (m + 1))) ^ a.val * (4 : ZMod (3 ^ (m + 1))) ^ d.val := by
  have h4_ord : (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
    have h2 := two_pow_three_pow_eq_neg_one m
    calc (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)
        = ((2 : ZMod (3 ^ (m + 1))) ^ 2) ^ (3 ^ m) := by norm_num
      _ = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (-1) ^ 2 := by rw [h2]
      _ = 1 := by norm_num
  have hval : (a + d).val = (a.val + d.val) % 3 ^ m := by
    have hc : a + d = ((a.val + d.val : ℕ) : ZMod (3 ^ m)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  have hdm := Nat.div_add_mod (a.val + d.val) (3 ^ m)
  rw [← pow_add (4 : ZMod (3 ^ (m + 1))), ← hdm, pow_add (4 : ZMod (3 ^ (m + 1))),
    pow_mul (4 : ZMod (3 ^ (m + 1))), h4_ord, one_pow, one_mul, hval]

private theorem three_mul_four_pow_add_zmod_w8 (b : ℕ) (k d : ZMod (3 ^ b)) :
    (3 : ZMod (3 ^ (b + 2))) * (4 : ZMod (3 ^ (b + 2))) ^ (k + d).val =
      3 * ((4 : ZMod (3 ^ (b + 2))) ^ k.val * (4 : ZMod (3 ^ (b + 2))) ^ d.val) := by
  obtain ⟨u, hu, _⟩ := four_pow_three_pow_lte_w8 b
  have h3_4ord : (3 : ZMod (3 ^ (b + 2))) * (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b) = 3 := by
    have h4 : (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b) = 1 + ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 2))) := by
      have h := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 2)))) hu
      push_cast at h ⊢; exact h
    rw [h4, mul_add, mul_one]
    have hz : (3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
      have hc : (3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 2))) =
          ((3 ^ (b + 2) * u : ℕ) : ZMod (3 ^ (b + 2))) := by
        rw [pow_succ' 3 (b + 1)]; push_cast; ring
      rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hz, add_zero]
  have hval : (k + d).val = (k.val + d.val) % 3 ^ b := by
    have hc : k + d = ((k.val + d.val : ℕ) : ZMod (3 ^ b)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  have hdm := Nat.div_add_mod (k.val + d.val) (3 ^ b)
  rw [← pow_add (4 : ZMod (3 ^ (b + 2))), ← hdm, pow_add (4 : ZMod (3 ^ (b + 2))),
    pow_mul (4 : ZMod (3 ^ (b + 2))), hval]
  have hq : ∀ q : ℕ, (3 : ZMod (3 ^ (b + 2))) * ((4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b)) ^ q = 3 := by
    intro q
    induction q with
    | zero => simp
    | succ q ihq => rw [pow_succ ((4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b)) q, ← mul_assoc, ihq, h3_4ord]
  rw [← mul_assoc, hq]

private theorem three_pow_succ_mul_mod3_w8 (b m : ℕ) :
    ((3 ^ (b + 1) * m : ℕ) : ZMod (3 ^ (b + 2))) =
      ((3 ^ (b + 1) * (m % 3) : ℕ) : ZMod (3 ^ (b + 2))) := by
  have hdm := Nat.div_add_mod m 3
  have h3p2 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
  have heq : 3 ^ (b + 1) * m = 3 ^ (b + 1) * (m % 3) + 3 ^ (b + 2) * (m / 3) := by
    rw [h3p2]
    calc 3 ^ (b + 1) * m = 3 ^ (b + 1) * (3 * (m / 3) + m % 3) := congrArg (3 ^ (b + 1) * ·) hdm.symm
      _ = _ := by ring
  have h0z : ((3 ^ (b + 2) * (m / 3) : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [heq, Nat.cast_add, h0z, add_zero]

private theorem blockHadamard_unified_norm_sq (b : ℕ) (hb : 1 ≤ b)
    (jFun : ZMod (3 ^ b) → ZMod (3 ^ (b + 1))) (γ : ZMod (3 ^ (b + 2)))
    (hγ_mod3 : γ.val % 3 = 1 ∨ γ.val % 3 = 2)
    (hj_eq : ∀ k : ZMod (3 ^ b),
      (4 : ZMod (3 ^ (b + 2))) ^ (jFun k).val = 1 + 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ k.val)
    (ω' : ZMod (3 ^ (b + 1))) (hω' : ω'.val % 3 ≠ 0)
    (ω : ZMod (3 ^ b)) :
    ‖∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * jFun k) * e3 b (-ω * k)‖ ^ 2 =
      if (ω'.val * γ.val) % 3 = ω.val % 3 then ((3 ^ (b + 1) : ℕ) : ℝ) else 0 := by
  -- Step 1: 4^{σ * 3^b} = 1 + 3^{b+1} * σ in ZMod (3^{b+2})!
  have h4_sig : ∀ σ : ℕ, (4 : ZMod (3 ^ (b + 2))) ^ (3 ^ b * σ) =
      1 + ((3 ^ (b + 1) * (σ % 3) : ℕ) : ZMod (3 ^ (b + 2))) := by
    intro σ
    obtain ⟨α, hα, hαm⟩ := four_pow_mul_three_pow_lte_w8 b σ
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 2)))) hα
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
    rw [hc, three_pow_succ_mul_mod3_w8, hαm]
  -- Step 2: Shift law for step = 3^{b-1}: jFun (k + 3^{b-1}) - jFun k = γ.val * 3^b!
  have hstep_shift : ∀ (d : ℕ) (k : ZMod (3 ^ b)),
      jFun (k + ((d * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))) =
        jFun k + (((d * γ.val) % 3 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
    intro d k
    apply four_pow_injective_zmod_w8 (b + 1)
    rw [hj_eq, four_pow_add_zmod_w8, hj_eq]
    have hmul3 : 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + ((d * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))).val =
        γ * (3 * ((4 : ZMod (3 ^ (b + 2))) ^ k.val *
          (4 : ZMod (3 ^ (b + 2))) ^ (((d * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))).val)) := by
      have h := three_mul_four_pow_add_zmod_w8 b k ((d * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))
      calc 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + ((d * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))).val
          = γ * (3 * (4 : ZMod (3 ^ (b + 2))) ^ (k + ((d * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))).val) := by ring
        _ = _ := by rw [h]
    rw [hmul3]
    have hd_val : (((d * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))).val = (d % 3) * 3 ^ (b - 1) := by
      rw [ZMod.val_natCast]
      have h3b : 3 ^ b = 3 * 3 ^ (b - 1) := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega]
        exact pow_succ' 3 (b - 1)
      have hdm := Nat.div_add_mod d 3
      have heq : d * 3 ^ (b - 1) = (d % 3) * 3 ^ (b - 1) + 3 ^ b * (d / 3) := by
        rw [h3b]
        calc d * 3 ^ (b - 1) = (3 * (d / 3) + d % 3) * 3 ^ (b - 1) := congrArg (· * 3 ^ (b - 1)) hdm.symm
          _ = _ := by ring
      have hlt : (d % 3) * 3 ^ (b - 1) < 3 ^ b := by
        rw [h3b]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt d (by decide)) (by positivity)
      rw [heq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hd_val]
    obtain ⟨α, hα, hαm⟩ := four_pow_mul_three_pow_lte_w8 (b - 1) (d % 3)
    have h4d : (4 : ZMod (3 ^ (b + 2))) ^ ((d % 3) * 3 ^ (b - 1)) =
        1 + ((3 ^ b * α : ℕ) : ZMod (3 ^ (b + 2))) := by
      have h := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 2)))) hα
      rw [mul_comm, show b - 1 + 1 = b by omega] at h
      push_cast at h ⊢; exact h
    rw [h4d]
    have h4k_mod3 : ((4 : ZMod (3 ^ (b + 2))) ^ k.val).val % 3 = 1 := by
      have hc : (4 : ZMod (3 ^ (b + 2))) ^ k.val = ((4 ^ k.val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
      have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      induction k.val with
      | zero => decide
      | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]
    have hterm_lhs :
        γ * (3 * ((4 : ZMod (3 ^ (b + 2))) ^ k.val * (1 + ((3 ^ b * α : ℕ) : ZMod (3 ^ (b + 2)))))) =
        3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ k.val +
          ((3 ^ (b + 1) * ((d * γ.val) % 3) : ℕ) : ZMod (3 ^ (b + 2))) := by
      have h1 : γ * (3 * ((4 : ZMod (3 ^ (b + 2))) ^ k.val * (1 + ((3 ^ b * α : ℕ) : ZMod (3 ^ (b + 2)))))) =
          3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ k.val +
          γ * (4 : ZMod (3 ^ (b + 2))) ^ k.val * (3 * ((3 ^ b * α : ℕ) : ZMod (3 ^ (b + 2)))) := by ring
      rw [h1]; congr 1
      have h2 : γ * (4 : ZMod (3 ^ (b + 2))) ^ k.val * (3 * ((3 ^ b * α : ℕ) : ZMod (3 ^ (b + 2)))) =
          ((3 ^ (b + 1) * (γ.val * ((4 : ZMod (3 ^ (b + 2))) ^ k.val).val * α) : ℕ) : ZMod (3 ^ (b + 2))) := by
        rw [pow_succ' 3 b]; push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [h2, three_pow_succ_mul_mod3_w8]
      congr 2
      have hm : (γ.val * ((4 : ZMod (3 ^ (b + 2))) ^ k.val).val * α) % 3 = (d * γ.val) % 3 := by
        rw [Nat.mul_mod, Nat.mul_mod γ.val, h4k_mod3, hαm, Nat.mod_mod]
        rw [mul_one, Nat.mod_mod, mul_comm, ← Nat.mul_mod]
      exact hm
    rw [hterm_lhs]
    have hval_sig : (((d * γ.val) % 3 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))).val =
        (d * γ.val) % 3 * 3 ^ b := by
      have h3p1 : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have hlt : (d * γ.val) % 3 * 3 ^ b < 3 ^ (b + 1) := by
        rw [h3p1]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by positivity)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    rw [hval_sig, mul_comm ((d * γ.val) % 3), h4_sig, Nat.mod_mod]
    have hkill : 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ k.val *
        ((3 ^ (b + 1) * ((d * γ.val) % 3) : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
      have h3z : (3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) * ((d * γ.val) % 3) : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
        have h3p : 3 * 3 ^ (b + 1) = 3 ^ (b + 2) := (pow_succ' 3 (b + 1)).symm
        calc (3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) * ((d * γ.val) % 3) : ℕ) : ZMod (3 ^ (b + 2)))
            = ((3 * 3 ^ (b + 1) * ((d * γ.val) % 3) : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; ring
          _ = ((3 ^ (b + 2) * ((d * γ.val) % 3) : ℕ) : ZMod (3 ^ (b + 2))) := by rw [h3p]
          _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
      calc 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ k.val *
            ((3 ^ (b + 1) * ((d * γ.val) % 3) : ℕ) : ZMod (3 ^ (b + 2)))
          = γ * (4 : ZMod (3 ^ (b + 2))) ^ k.val *
            (3 * ((3 ^ (b + 1) * ((d * γ.val) % 3) : ℕ) : ZMod (3 ^ (b + 2)))) := by ring
        _ = 0 := by rw [h3z, mul_zero]
    linear_combination -hkill
  -- Step 3: For EVERY s not divisible by 3^(b-1), the inner sum ∑_k e3(b+1)(ω'*(jFun(k+s)-jFun k)) = 0!
  have hinner_zero : ∀ s : ZMod (3 ^ b), s.val % 3 ^ (b - 1) ≠ 0 →
      ∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * (jFun (k + s) - jFun k)) = 0 := by
    intro s hs_ndvd
    have hs_pos : 0 < s.val := by
      by_contra h0; push Not at h0
      have : s.val = 0 := Nat.eq_zero_of_le_zero h0
      rw [this, Nat.zero_mod] at hs_ndvd; exact hs_ndvd rfl
    obtain ⟨t, s0, hts, hs0⟩ := nat_factor_three_pow s.val hs_pos
    have ht_lt : t + 1 ≤ b - 1 := by
      by_contra hge; push Not at hge
      have hdvd : 3 ^ (b - 1) ∣ s.val := by
        rw [hts]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) s0
      exact hs_ndvd (Nat.mod_eq_zero_of_dvd hdvd)
    set c_nat : ℕ := 3 ^ (b - 2 - t)
    set c : ZMod (3 ^ b) := (c_nat : ZMod (3 ^ b))
    have hc_val : c.val = c_nat := by
      dsimp only [c, c_nat]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    obtain ⟨α, hα, hαm⟩ := four_pow_mul_three_pow_lte_w8 t s0
    obtain ⟨β, hβ, hβm⟩ := four_pow_three_pow_lte_w8 (b - 2 - t)
    set σ : ℕ := (γ.val * α) % 3
    have hσ_ne0 : σ ≠ 0 := by
      dsimp only [σ]; rw [Nat.mul_mod, hαm]
      have hs0_lt := Nat.mod_lt s0 (by decide : 0 < 3)
      rcases hγ_mod3 with h1 | h2
      · rw [h1]; omega
      · rw [h2]; omega
    have h2nd_diff : ∀ k : ZMod (3 ^ b),
        (jFun (k + c + s) - jFun (k + c)) - (jFun (k + s) - jFun k) =
          ((σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
      intro k
      suffices heq : jFun (k + c + s) + jFun k =
          jFun (k + c) + jFun (k + s) + ((σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) by
        linear_combination heq
      apply four_pow_injective_zmod_w8 (b + 1)
      rw [four_pow_add_zmod_w8, four_pow_add_zmod_w8, four_pow_add_zmod_w8,
        hj_eq, hj_eq, hj_eq, hj_eq]
      set x : ZMod (3 ^ (b + 2)) := (4 : ZMod (3 ^ (b + 2))) ^ k.val
      set A : ZMod (3 ^ (b + 2)) := (4 : ZMod (3 ^ (b + 2))) ^ s.val
      set B : ZMod (3 ^ (b + 2)) := (4 : ZMod (3 ^ (b + 2))) ^ c.val
      have hkc : 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + c).val = 3 * γ * B * x := by
        calc 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + c).val
            = γ * (3 * (4 : ZMod (3 ^ (b + 2))) ^ (k + c).val) := by ring
          _ = γ * (3 * (x * B)) := by rw [three_mul_four_pow_add_zmod_w8]
          _ = 3 * γ * B * x := by ring
      have hks : 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + s).val = 3 * γ * A * x := by
        calc 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + s).val
            = γ * (3 * (4 : ZMod (3 ^ (b + 2))) ^ (k + s).val) := by ring
          _ = γ * (3 * (x * A)) := by rw [three_mul_four_pow_add_zmod_w8]
          _ = 3 * γ * A * x := by ring
      have hkcs : 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + c + s).val = 3 * γ * A * B * x := by
        calc 3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + c + s).val
            = γ * (3 * (4 : ZMod (3 ^ (b + 2))) ^ ((k + c) + s).val) := by ring
          _ = γ * (3 * ((4 : ZMod (3 ^ (b + 2))) ^ (k + c).val * A)) := by
              rw [three_mul_four_pow_add_zmod_w8]
          _ = A * (3 * γ * (4 : ZMod (3 ^ (b + 2))) ^ (k + c).val) := by ring
          _ = A * (3 * γ * B * x) := by rw [hkc]
          _ = 3 * γ * A * B * x := by ring
      rw [hkc, hks, hkcs]
      have hA : A - 1 = ((3 ^ (t + 1) * α : ℕ) : ZMod (3 ^ (b + 2))) := by
        dsimp only [A]; rw [hts]
        have h := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 2)))) hα
        push_cast at h ⊢; linear_combination h
      have hB : B - 1 = ((3 ^ (b - 1 - t) * β : ℕ) : ZMod (3 ^ (b + 2))) := by
        dsimp only [B]; rw [hc_val]
        have h := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 2)))) hβ
        rw [show b - 2 - t + 1 = b - 1 - t by omega] at h
        push_cast at h ⊢; linear_combination h
      have hx_mod3 : x.val % 3 = 1 := by
        dsimp only [x]
        have hc : (4 : ZMod (3 ^ (b + 2))) ^ k.val = ((4 ^ k.val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
        have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
        induction k.val with
        | zero => decide
        | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]
      have hdiff_id : (1 + 3 * γ * A * B * x) * (1 + 3 * γ * x) -
          (1 + 3 * γ * B * x) * (1 + 3 * γ * A * x) =
          ((3 ^ (b + 1) * σ : ℕ) : ZMod (3 ^ (b + 2))) := by
        have h1 : (1 + 3 * γ * A * B * x) * (1 + 3 * γ * x) -
            (1 + 3 * γ * B * x) * (1 + 3 * γ * A * x) = 3 * γ * x * ((A - 1) * (B - 1)) := by ring
        rw [h1, hA, hB]
        have h2 : 3 * γ * x * (((3 ^ (t + 1) * α : ℕ) : ZMod (3 ^ (b + 2))) *
              ((3 ^ (b - 1 - t) * β : ℕ) : ZMod (3 ^ (b + 2)))) =
            ((3 ^ (b + 1) * (γ.val * x.val * α * β) : ℕ) : ZMod (3 ^ (b + 2))) := by
          have hexp : 3 * 3 ^ (t + 1) * 3 ^ (b - 1 - t) = 3 ^ (b + 1) := by
            rw [← pow_succ' 3 (t + 1), ← pow_add]; congr 1; omega
          have hnat : 3 * γ.val * x.val * ((3 ^ (t + 1) * α) * (3 ^ (b - 1 - t) * β)) =
              3 ^ (b + 1) * (γ.val * x.val * α * β) := by
            calc 3 * γ.val * x.val * ((3 ^ (t + 1) * α) * (3 ^ (b - 1 - t) * β))
                = (3 * 3 ^ (t + 1) * 3 ^ (b - 1 - t)) * (γ.val * x.val * α * β) := by ring
              _ = _ := by rw [hexp]
          calc 3 * γ * x * (((3 ^ (t + 1) * α : ℕ) : ZMod (3 ^ (b + 2))) *
                ((3 ^ (b - 1 - t) * β : ℕ) : ZMod (3 ^ (b + 2))))
              = ((3 * γ.val * x.val * ((3 ^ (t + 1) * α) * (3 ^ (b - 1 - t) * β)) : ℕ) : ZMod (3 ^ (b + 2))) := by
                  push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            _ = ((3 ^ (b + 1) * (γ.val * x.val * α * β) : ℕ) : ZMod (3 ^ (b + 2))) := by rw [hnat]
        rw [h2, three_pow_succ_mul_mod3_w8]
        congr 2
        dsimp only [σ]
        rw [Nat.mul_mod, Nat.mul_mod (γ.val * x.val), Nat.mul_mod γ.val, hx_mod3, hβm]
        simp only [mul_one, Nat.mod_mod]
        rw [← Nat.mul_mod]
      have hval_sig : ((σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))).val = σ * 3 ^ b := by
        have h3p1 : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
        have hlt : σ * 3 ^ b < 3 ^ (b + 1) := by
          rw [h3p1]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by decide)) (by positivity)
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hval_sig, mul_comm σ (3 ^ b), h4_sig, show σ % 3 = σ from Nat.mod_mod _ 3]
      have hkill : ((1 + 3 * γ * B * x) * (1 + 3 * γ * A * x) - 1) *
          ((3 ^ (b + 1) * σ : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
        have h3z : (3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) * σ : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
          have h3p : 3 * 3 ^ (b + 1) = 3 ^ (b + 2) := (pow_succ' 3 (b + 1)).symm
          calc (3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) * σ : ℕ) : ZMod (3 ^ (b + 2)))
              = ((3 * 3 ^ (b + 1) * σ : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; ring
            _ = ((3 ^ (b + 2) * σ : ℕ) : ZMod (3 ^ (b + 2))) := by rw [h3p]
            _ = 0 := by rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
        calc ((1 + 3 * γ * B * x) * (1 + 3 * γ * A * x) - 1) *
              ((3 ^ (b + 1) * σ : ℕ) : ZMod (3 ^ (b + 2)))
            = (γ * B * x + γ * A * x + 3 * γ * B * x * γ * A * x) *
              (3 * ((3 ^ (b + 1) * σ : ℕ) : ZMod (3 ^ (b + 2)))) := by ring
          _ = 0 := by rw [h3z, mul_zero]
      have hfinal : (1 + 3 * γ * A * B * x) * (1 + 3 * γ * x) =
          (1 + 3 * γ * B * x) * (1 + 3 * γ * A * x) *
            (1 + ((3 ^ (b + 1) * σ : ℕ) : ZMod (3 ^ (b + 2)))) := by
        linear_combination hdiff_id - hkill
      exact hfinal
    set S : ℂ := ∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * (jFun (k + s) - jFun k))
    have hshiftS : e3 (b + 1) (ω' * ((σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) * S = S := by
      dsimp only [S]; rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight c) _ _ fun k => ?_
      have he : Equiv.addRight c k = k + c := rfl
      rw [he, ← e3_add]
      congr 1
      have h2 := h2nd_diff k
      linear_combination -ω' * h2
    have hne0 : ω' * ((σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      have hc : ω' * ((σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
          ((ω'.val * σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hc, ZMod.val_natCast, ZMod.val_zero] at hv
      have h3p1 : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have h3dvd : 3 ∣ ω'.val * σ := by
        have hd : 3 ^ (b + 1) ∣ ω'.val * σ * 3 ^ b := Nat.dvd_of_mod_eq_zero hv
        have hd' : 3 * 3 ^ b ∣ ω'.val * σ * 3 ^ b := by rwa [← h3p1]
        exact (Nat.mul_dvd_mul_iff_right (by positivity : 0 < 3 ^ b)).mp hd'
      have hm : (ω'.val * σ) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3dvd
      have hσ_lt : σ < 3 := Nat.mod_lt _ (by decide)
      have hω'_lt := Nat.mod_lt ω'.val (by decide : 0 < 3)
      rw [Nat.mul_mod] at hm
      have hσ_cases : σ = 1 ∨ σ = 2 := by omega
      rcases hσ_cases with h1 | h2
      · rw [h1] at hm; omega
      · rw [h2] at hm; omega
    have hne1 : e3 (b + 1) (ω' * ((σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) ≠ 1 :=
      e3_ne_one_of_ne_zero hne0
    have hfac : (e3 (b + 1) (ω' * ((σ * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) - 1) * S = 0 := by
      linear_combination hshiftS
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  -- Step 4: Expand ‖∑_k ...‖^2 = ∑_s e3(b)(-ω*s) * ∑_k e3(b+1)(ω'*(jFun(k+s)-jFun k)) and keep ONLY s ∈ {0, 3^(b-1), 2*3^(b-1)}!
  have hC : ((‖∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * jFun k) * e3 b (-ω * k)‖ ^ 2 : ℝ) : ℂ) =
      ((if (ω'.val * γ.val) % 3 = ω.val % 3 then ((3 ^ (b + 1) : ℕ) : ℝ) else 0 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rw [map_sum, Finset.sum_mul]
    have hpt : ∀ k₁ : ZMod (3 ^ b),
        starRingEnd ℂ (e3 (b + 1) (ω' * jFun k₁) * e3 b (-ω * k₁)) *
          (∑ k₂ : ZMod (3 ^ b), e3 (b + 1) (ω' * jFun k₂) * e3 b (-ω * k₂)) =
        ∑ s : ZMod (3 ^ b), e3 b (-ω * s) * e3 (b + 1) (ω' * (jFun (k₁ + s) - jFun k₁)) := by
      intro k₁
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addLeft k₁) _ _ fun s => ?_).symm
      have he : Equiv.addLeft k₁ s = k₁ + s := rfl
      rw [he, map_mul, e3_conj, e3_conj]
      have h1 : e3 (b + 1) (-(ω' * jFun k₁)) * e3 (b + 1) (ω' * jFun (k₁ + s)) =
          e3 (b + 1) (ω' * (jFun (k₁ + s) - jFun k₁)) := by
        rw [← e3_add]; congr 1; ring
      have h2 : e3 b (-(-ω * k₁)) * e3 b (-ω * (k₁ + s)) = e3 b (-ω * s) := by
        rw [← e3_add]; congr 1; ring
      symm
      calc e3 (b + 1) (-(ω' * jFun k₁)) * e3 b (-(-ω * k₁)) *
            (e3 (b + 1) (ω' * jFun (k₁ + s)) * e3 b (-ω * (k₁ + s)))
          = (e3 b (-(-ω * k₁)) * e3 b (-ω * (k₁ + s))) *
            (e3 (b + 1) (-(ω' * jFun k₁)) * e3 (b + 1) (ω' * jFun (k₁ + s))) := by ring
        _ = _ := by rw [h1, h2]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hpull : ∀ s : ZMod (3 ^ b),
        ∑ k : ZMod (3 ^ b), e3 b (-ω * s) * e3 (b + 1) (ω' * (jFun (k + s) - jFun k)) =
        e3 b (-ω * s) * ∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * (jFun (k + s) - jFun k)) := fun s =>
      (Finset.mul_sum _ _ _).symm
    simp_rw [hpull]
    -- Restrict s-sum to {d * 3^(b-1) | d : Fin 3}!
    have h3b : 3 ^ b = 3 * 3 ^ (b - 1) := by
      conv_lhs => rw [show b = (b - 1) + 1 by omega]
      exact pow_succ' 3 (b - 1)
    let fS : Fin 3 → ZMod (3 ^ b) := fun d => ((d.val * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))
    have hfS_val : ∀ d : Fin 3, (fS d).val = d.val * 3 ^ (b - 1) := by
      intro d; dsimp only [fS]
      have hlt : d.val * 3 ^ (b - 1) < 3 ^ b := by
        rw [h3b]; exact Nat.mul_lt_mul_of_pos_right d.isLt (by positivity)
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    have hfilt :
        ∑ s : ZMod (3 ^ b), e3 b (-ω * s) * ∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * (jFun (k + s) - jFun k)) =
        ∑ d : Fin 3, e3 b (-ω * fS d) * ∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * (jFun (k + fS d) - jFun k)) := by
      have hmem : ∀ s : ZMod (3 ^ b), s.val % 3 ^ (b - 1) = 0 →
          ∃ d : Fin 3, fS d = s := by
        intro s hs
        have hq_lt : s.val / 3 ^ (b - 1) < 3 := by
          have hlt : s.val < 3 * 3 ^ (b - 1) := h3b ▸ s.val_lt
          exact Nat.div_lt_of_lt_mul (by linarith)
        refine ⟨⟨s.val / 3 ^ (b - 1), hq_lt⟩, ?_⟩
        apply ZMod.val_injective
        rw [hfS_val]
        have hdm := Nat.div_add_mod s.val (3 ^ (b - 1))
        rw [hs, add_zero, mul_comm] at hdm; exact hdm
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image fS Finset.univ))]
      · refine Finset.sum_image fun d₁ _ d₂ _ heq => ?_
        have hv := congrArg ZMod.val heq
        rw [hfS_val, hfS_val] at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ (b - 1)) hv)
      · intro s _ hs_not
        by_cases hdvd : s.val % 3 ^ (b - 1) = 0
        · obtain ⟨d, rfl⟩ := hmem s hdvd
          exact (hs_not (Finset.mem_image_of_mem fS (Finset.mem_univ d))).elim
        · rw [hinner_zero s hdvd, mul_zero]
    rw [hfilt]
    have hterm_d : ∀ d : Fin 3,
        e3 b (-ω * fS d) * ∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * (jFun (k + fS d) - jFun k)) =
        ((3 ^ b : ℕ) : ℂ) * (e3 1 ((((ω'.val * γ.val : ℕ) : ZMod (3 ^ 1)) - ((ω.val : ℕ) : ZMod (3 ^ 1))))) ^ d.val := by
      intro d
      have hsh : ∀ k : ZMod (3 ^ b), jFun (k + fS d) - jFun k =
          (((d.val * γ.val) % 3 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := fun k => by
        have h := hstep_shift d.val k; linear_combination h
      simp_rw [hsh, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have hpow_e3 : e3 b (-ω * fS d) * e3 (b + 1) (ω' * (((d.val * γ.val) % 3 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
          (e3 1 ((((ω'.val * γ.val : ℕ) : ZMod (3 ^ 1)) - ((ω.val : ℕ) : ZMod (3 ^ 1))))) ^ d.val := by
        have he3_neg : ∀ (m : ℕ) (x : ZMod (3 ^ m)), e3 m (-x) = (e3 m x)⁻¹ := fun m x =>
          eq_inv_of_mul_eq_one_left (by rw [← e3_add, neg_add_cancel, e3_zero])
        have he3_scale : ∀ (k m : ℕ),
            e3 (k + 1) ((m * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) = e3 1 ((m : ℕ) : ZMod (3 ^ 1)) := by
          intro k m
          unfold e3
          have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
          have hdm := Nat.div_add_mod m 3
          have hval1 : ((m * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))).val = (m % 3) * 3 ^ k := by
            rw [ZMod.val_natCast]
            have heq : m * 3 ^ k = (m % 3) * 3 ^ k + 3 ^ (k + 1) * (m / 3) := by
              rw [h3p]; calc m * 3 ^ k = (3 * (m / 3) + m % 3) * 3 ^ k := congrArg (· * 3 ^ k) hdm.symm
                _ = _ := by ring
            have hlt : (m % 3) * 3 ^ k < 3 ^ (k + 1) := by
              rw [h3p]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt m (by decide)) (by positivity)
            rw [heq, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
          have hval2 : ((m : ℕ) : ZMod (3 ^ 1)).val = m % 3 := by
            rw [ZMod.val_natCast, pow_one]
          rw [hval1, hval2]
          congr 1
          have h3k_ne : ((3 ^ k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          have h3p_c : ((3 ^ (k + 1) : ℕ) : ℂ) = 3 * ((3 ^ k : ℕ) : ℂ) := by
            rw [h3p]; push_cast; rfl
          have h31_c : ((3 ^ 1 : ℕ) : ℂ) = 3 := by norm_num
          rw [h3p_c, h31_c]; push_cast
          field_simp [h3k_ne]
        have he3_pow : ∀ (m : ℕ) (x : ZMod (3 ^ m)) (n : ℕ),
            e3 m (((n : ℕ) : ZMod (3 ^ m)) * x) = (e3 m x) ^ n := by
          intro m x n
          induction n with
          | zero => simp [e3_zero]
          | succ n ihn =>
              rw [Nat.cast_succ, add_mul, one_mul, e3_add, ihn, pow_succ]
        have h1 : e3 b (-ω * fS d) = e3 1 (-(((d.val * ω.val : ℕ) : ZMod (3 ^ 1)))) := by
          have hmul : -ω * fS d = -(((d.val * ω.val * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ b))) := by
            dsimp only [fS]; push_cast; rw [ZMod.natCast_zmod_val]; ring
          rw [hmul, he3_neg, he3_neg]
          congr 1
          have hb_eq : (b - 1) + 1 = b := by omega
          have hsc : e3 ((b - 1) + 1) (((d.val * ω.val) * 3 ^ (b - 1) : ℕ) : ZMod (3 ^ ((b - 1) + 1))) =
              e3 1 ((d.val * ω.val : ℕ) : ZMod (3 ^ 1)) := he3_scale (b - 1) (d.val * ω.val)
          revert hsc; rw [hb_eq]; intro hsc; exact hsc
        have h2 : e3 (b + 1) (ω' * (((d.val * γ.val) % 3 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
            e3 1 (((d.val * (ω'.val * γ.val) : ℕ) : ZMod (3 ^ 1))) := by
          have hmul : ω' * (((d.val * γ.val) % 3 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
              (((ω'.val * ((d.val * γ.val) % 3)) * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rw [hmul, he3_scale b]
          congr 1
          apply ZMod.val_injective
          rw [ZMod.val_natCast, ZMod.val_natCast, pow_one]
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          congr 1; ring
        rw [h1, h2, ← e3_add, ← he3_pow]
        congr 1; push_cast; ring
      calc e3 b (-ω * fS d) * (((3 ^ b : ℕ) : ℂ) * e3 (b + 1) (ω' * (((d.val * γ.val) % 3 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))))
          = ((3 ^ b : ℕ) : ℂ) * (e3 b (-ω * fS d) * e3 (b + 1) (ω' * (((d.val * γ.val) % 3 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))))) := by ring
        _ = _ := by rw [hpow_e3]
    simp_rw [hterm_d, ← Finset.mul_sum]
    set z1 : ZMod (3 ^ 1) := ((ω'.val * γ.val : ℕ) : ZMod (3 ^ 1)) - ((ω.val : ℕ) : ZMod (3 ^ 1))
    have hz1_zero_iff : z1 = 0 ↔ (ω'.val * γ.val) % 3 = ω.val % 3 := by
      constructor
      · intro h0
        have heq : ((ω'.val * γ.val : ℕ) : ZMod (3 ^ 1)) = ((ω.val : ℕ) : ZMod (3 ^ 1)) :=
          sub_eq_zero.mp h0
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, pow_one] at hv; exact hv
      · intro hm
        apply sub_eq_zero.mpr; apply ZMod.val_injective
        rw [ZMod.val_natCast, ZMod.val_natCast, pow_one]; exact hm
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two]
    by_cases hmatch : (ω'.val * γ.val) % 3 = ω.val % 3
    · have hz0 : z1 = 0 := hz1_zero_iff.mpr hmatch
      rw [hz0, e3_zero]
      simp only [hmatch, ↓reduceIte, one_pow]
      rw [pow_succ' 3 b]; push_cast; ring
    · have hzne : z1 ≠ 0 := fun h => hmatch (hz1_zero_iff.mp h)
      have hne1 : e3 1 z1 ≠ 1 := e3_ne_one_of_ne_zero hzne
      have hcube : (e3 1 z1) ^ 3 = 1 := by
        have h3z : (3 : ZMod (3 ^ 1)) * z1 = 0 := by
          have h30 : ((3 ^ 1 : ℕ) : ZMod (3 ^ 1)) = 0 := ZMod.natCast_self _
          simp only [pow_one, Nat.cast_ofNat] at h30; rw [h30, zero_mul]
        calc (e3 1 z1) ^ 3 = e3 1 z1 * e3 1 z1 * e3 1 z1 := by ring
          _ = e3 1 (z1 + z1 + z1) := by rw [← e3_add, ← e3_add]
          _ = e3 1 ((3 : ZMod (3 ^ 1)) * z1) := by congr 1; ring
          _ = 1 := by rw [h3z, e3_zero]
      have hsum0 : 1 + e3 1 z1 + (e3 1 z1) ^ 2 = 0 := by
        have hfac : (e3 1 z1 - 1) * (1 + e3 1 z1 + (e3 1 z1) ^ 2) = 0 := by
          linear_combination hcube
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
      rw [hsum0, mul_zero]
      simp only [hmatch, ↓reduceIte, Complex.ofReal_zero]
  exact_mod_cast hC

/-- **ALL-`b ≥ 1` EXACT BLOCK-HADAMARD FLATNESS THEOREM (`[JD1B]`)**:
For EVERY `b ≥ 1` and EVERY primitive pair `ω ∈ (ℤ/3^b ℤ)^×`, `ω' ∈ (ℤ/3^(b+1) ℤ)^×`:
- **`‖blockHadamardU0 b ω' ω‖ ^ 2 = if ω'.val % 3 = ω.val % 3 then 3^(b + 1) else 0`**,
- **`‖blockHadamardU1 b ω' ω‖ ^ 2 = if ω'.val % 3 ≠ ω.val % 3 then 3^(b + 1) else 0`**! -/
theorem blockHadamardU0_and_U1_norm_sq_exact (b : ℕ) (hb : 1 ≤ b)
    (ω' : ZMod (3 ^ (b + 1))) (hω' : ω'.val % 3 ≠ 0)
    (ω : ZMod (3 ^ b)) (hω : ω.val % 3 ≠ 0) :
    (‖blockHadamardU0 b ω' ω‖ ^ 2 =
      if ω'.val % 3 = ω.val % 3 then ((3 ^ (b + 1) : ℕ) : ℝ) else 0) ∧
    (‖blockHadamardU1 b ω' ω‖ ^ 2 =
      if ω'.val % 3 ≠ ω.val % 3 then ((3 ^ (b + 1) : ℕ) : ℝ) else 0) := by
  have h4_tFour : ∀ (m : ℕ) (a : ZMod (3 ^ m)),
      (4 : ZMod (3 ^ (m + 1))) ^ a.val = ((3 * (tFourIter m a.val 0).val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
    intro m a
    have h1 := (tFourIter_eq_fourPowMod_div3_and_full_cycle m).1 a
    have hfp_mod3 : (fourPowMod m a).val % 3 = 1 := by
      unfold fourPowMod
      have hc : (4 : ZMod (3 ^ (m + 1))) ^ a.val = ((4 ^ a.val : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      induction a.val with
      | zero => decide
      | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]
    have hlt_div : (fourPowMod m a).val / 3 < 3 ^ m := by
      have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have := (fourPowMod m a).val_lt; omega
    have hv : (tFourIter m a.val 0).val = (fourPowMod m a).val / 3 := by
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_div]
    rw [hv, show 3 * ((fourPowMod m a).val / 3) + 1 = (fourPowMod m a).val by omega,
      ZMod.natCast_zmod_val]; rfl
  have h3_cast : ∀ (y : ZMod (3 ^ (b + 1))),
      ((3 * y.val : ℕ) : ZMod (3 ^ (b + 2))) = 3 * ((y.val : ℕ) : ZMod (3 ^ (b + 2))) := fun y => by
    push_cast; rfl
  have h3_lift_mul : ∀ (n : ℕ),
      ((3 * (n % 3 ^ (b + 1)) : ℕ) : ZMod (3 ^ (b + 2))) = ((3 * n : ℕ) : ZMod (3 ^ (b + 2))) := by
    intro n
    have hdm := Nat.div_add_mod n (3 ^ (b + 1))
    have h3p2 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
    have heq : 3 * n = 3 * (n % 3 ^ (b + 1)) + 3 ^ (b + 2) * (n / 3 ^ (b + 1)) := by
      rw [h3p2]
      calc 3 * n = 3 * (3 ^ (b + 1) * (n / 3 ^ (b + 1)) + n % 3 ^ (b + 1)) := congrArg (3 * ·) hdm.symm
        _ = _ := by ring
    have h0z : ((3 ^ (b + 2) * (n / 3 ^ (b + 1)) : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [heq, Nat.cast_add, h0z, add_zero]
  have ht4_pos_apply : ∀ y : ZMod (3 ^ (b + 1)),
      tFourIter (b + 1) (tFourPos1 b y).val 0 = y := fun y =>
    (Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1).apply_symm_apply y
  have hj0_eq : ∀ k : ZMod (3 ^ b),
      (4 : ZMod (3 ^ (b + 2))) ^ (jBranch0 b k).val =
        1 + 3 * (1 : ZMod (3 ^ (b + 2))) * (4 : ZMod (3 ^ (b + 2))) ^ k.val := by
    intro k
    rw [h4_tFour (b + 1) (jBranch0 b k)]
    unfold jBranch0; rw [ht4_pos_apply]
    have hx_eq : ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) =
        (4 : ZMod (3 ^ (b + 1))) ^ k.val := (h4_tFour b k).symm
    have hx_val : (((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val =
        4 ^ k.val % 3 ^ (b + 1) := by
      rw [hx_eq]
      have hc : (4 : ZMod (3 ^ (b + 1))) ^ k.val = ((4 ^ k.val : ℕ) : ZMod (3 ^ (b + 1))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast]
    rw [hx_val, Nat.cast_add, h3_lift_mul, Nat.cast_one, add_comm]
    push_cast; ring
  have hinv2_mod3 : (inv2ModThreePow (b + 2)).val % 3 = 2 := by
    have h2i := two_mul_inv2ModThreePow (b + 2)
    have hv := congrArg ZMod.val h2i
    have h1val : (1 : ZMod (3 ^ (b + 2))).val = 1 := by
      have : Fact (1 < 3 ^ (b + 2)) := ⟨by
        have h1 : 3 ^ 2 ≤ 3 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega⟩
      exact ZMod.val_one _
    have hc : (2 : ZMod (3 ^ (b + 2))) * inv2ModThreePow (b + 2) =
        ((2 * (inv2ModThreePow (b + 2)).val : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast, h1val] at hv
    have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hm : (2 * (inv2ModThreePow (b + 2)).val) % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd _ h3dvd, hv]
    omega
  have hj1_eq : ∀ k : ZMod (3 ^ b),
      (4 : ZMod (3 ^ (b + 2))) ^ (jBranch1 b k).val =
        1 + 3 * inv2ModThreePow (b + 2) * (4 : ZMod (3 ^ (b + 2))) ^ k.val := by
    intro k
    rw [h4_tFour (b + 1) (jBranch1 b k)]
    unfold jBranch1; rw [ht4_pos_apply]
    have hx_eq : ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) =
        (4 : ZMod (3 ^ (b + 1))) ^ k.val := (h4_tFour b k).symm
    have hinv_proj : inv2ModThreePow (b + 1) =
        (((inv2ModThreePow (b + 2)).val : ℕ) : ZMod (3 ^ (b + 1))) := by
      have h2i := two_mul_inv2ModThreePow (b + 2)
      have hv := congrArg ZMod.val h2i
      have hc : (2 : ZMod (3 ^ (b + 2))) * inv2ModThreePow (b + 2) =
          ((2 * (inv2ModThreePow (b + 2)).val : ℕ) : ZMod (3 ^ (b + 2))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have h1val : (1 : ZMod (3 ^ (b + 2))).val = 1 := by
        have : Fact (1 < 3 ^ (b + 2)) := ⟨by
          have h1 : 3 ^ 2 ≤ 3 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega⟩
        exact ZMod.val_one _
      rw [hc, ZMod.val_natCast, h1val] at hv
      have h2proj : (2 : ZMod (3 ^ (b + 1))) * (((inv2ModThreePow (b + 2)).val : ℕ) : ZMod (3 ^ (b + 1))) = 1 := by
        apply ZMod.val_injective
        have hc1 : (2 : ZMod (3 ^ (b + 1))) * (((inv2ModThreePow (b + 2)).val : ℕ) : ZMod (3 ^ (b + 1))) =
            ((2 * (inv2ModThreePow (b + 2)).val : ℕ) : ZMod (3 ^ (b + 1))) := by push_cast; rfl
        have h1v1 : (1 : ZMod (3 ^ (b + 1))).val = 1 := by
          have : Fact (1 < 3 ^ (b + 1)) := ⟨by
            have h1 : 3 ^ 1 ≤ 3 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega⟩
          exact ZMod.val_one _
        have hdvd : 3 ^ (b + 1) ∣ 3 ^ (b + 2) := Nat.pow_dvd_pow 3 (by omega)
        rw [hc1, ZMod.val_natCast, h1v1, ← Nat.mod_mod_of_dvd _ hdvd, hv, Nat.mod_eq_of_lt (by
          have h1 : 3 ^ 1 ≤ 3 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)]
      have hmul := congrArg (inv2ModThreePow (b + 1) * ·) h2proj
      rw [← mul_assoc, mul_comm (inv2ModThreePow (b + 1)) 2, two_mul_inv2ModThreePow,
        one_mul, mul_one] at hmul
      exact hmul.symm
    have hprod_val : (inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val =
        ((inv2ModThreePow (b + 2)).val * 4 ^ k.val) % 3 ^ (b + 1) := by
      rw [hx_eq, hinv_proj]
      have hc : (((inv2ModThreePow (b + 2)).val : ℕ) : ZMod (3 ^ (b + 1))) * (4 : ZMod (3 ^ (b + 1))) ^ k.val =
          (((inv2ModThreePow (b + 2)).val * 4 ^ k.val : ℕ) : ZMod (3 ^ (b + 1))) := by push_cast; rfl
      rw [hc, ZMod.val_natCast]
    rw [hprod_val, Nat.cast_add, h3_lift_mul, Nat.cast_one, add_comm]
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  constructor
  · have h1val : (1 : ZMod (3 ^ (b + 2))).val = 1 := by
      have : Fact (1 < 3 ^ (b + 2)) := ⟨by
        have h1 : 3 ^ 2 ≤ 3 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega⟩
      exact ZMod.val_one _
    have h0 := blockHadamard_unified_norm_sq b hb (jBranch0 b) (1 : ZMod (3 ^ (b + 2)))
      (Or.inl (by rw [h1val])) hj0_eq ω' hω' ω
    rw [h1val, mul_one] at h0
    exact h0
  · have h1 := blockHadamard_unified_norm_sq b hb (jBranch1 b) (inv2ModThreePow (b + 2))
      (Or.inr hinv2_mod3) hj1_eq ω' hω' ω
    have hiff : (ω'.val * (inv2ModThreePow (b + 2)).val) % 3 = ω.val % 3 ↔ ω'.val % 3 ≠ ω.val % 3 := by
      rw [Nat.mul_mod, hinv2_mod3]
      have hlt1 := Nat.mod_lt ω'.val (by decide : 0 < 3)
      have hlt2 := Nat.mod_lt ω.val (by decide : 0 < 3)
      rcases (show ω'.val % 3 = 1 ∨ ω'.val % 3 = 2 by omega) with h | h <;>
        rcases (show ω.val % 3 = 1 ∨ ω.val % 3 = 2 by omega) with k | k <;>
        simp [h, k]
    unfold blockHadamardU1; rw [h1]
    by_cases h : ω'.val % 3 = ω.val % 3
    · have h' : ¬ ((ω'.val * (inv2ModThreePow (b + 2)).val) % 3 = ω.val % 3) := by tauto
      simp only [h, h', ne_eq, not_true_eq_false, ↓reduceIte]
    · have h' : (ω'.val * (inv2ModThreePow (b + 2)).val) % 3 = ω.val % 3 := by tauto
      simp only [h, h', ne_eq, not_false_eq_true, ↓reduceIte]

/-- **EXACT `T_4`-FOURIER TRANSFER MATRIX FORMULA (`∀ v_min, b : ℕ, p ∈ (0, 1), g : ZMod (3^b) → ℝ`)**:
`dft3 (b + 1) (tFourVec (b + 1) (vMinMarkovOpP v_min p b g)) ω' = ∑_ω pureShellTransferMat v_min p b ω' ω * dft3 b (tFourVec b g) ω`! -/
theorem dft3_tFourVec_vMinMarkovOpP_eq_mat_mul (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ) (g : ZMod (3 ^ b) → ℝ) (ω' : ZMod (3 ^ (b + 1))) :
    dft3 (b + 1) (fun j => (tFourVec (b + 1) (vMinMarkovOpP v_min p b g) j : ℂ)) ω' =
      ∑ ω : ZMod (3 ^ b),
        pureShellTransferMat v_min p b ω' ω * dft3 b (fun k => (tFourVec b g k : ℂ)) ω := by
  -- First prove the core cases v_min = 0 (SHIFT) and v_min = 1 (TRUE), then reduce arbitrary v_min via conjugation!
  have hbase : ∀ (par : ℕ), par = 0 ∨ par = 1 → ∀ (f : ZMod (3 ^ b) → ℝ),
      dft3 (b + 1) (fun j => (tFourVec (b + 1) (vMinMarkovOpP par p b f) j : ℂ)) ω' =
        ∑ ω : ZMod (3 ^ b),
          pureShellTransferMat par p b ω' ω * dft3 b (fun k => (tFourVec b f k : ℂ)) ω := by
    intro par hpar f
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hr2_lt1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide)
    have hnorm_pos : 0 < 1 - r ^ (2 * 3 ^ b) := by
      have : r ^ (2 * 3 ^ b) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
      linarith
    -- Auxiliary resolvent F(u) = (1 - r^{2*3^b})^{-1} * ∑_{t < 3^b} r^{2t} f(T_4^t u)
    let F : ZMod (3 ^ b) → ℝ := fun u =>
      (1 - r ^ (2 * 3 ^ b))⁻¹ * ∑ t ∈ Finset.range (3 ^ b), r ^ (2 * t) * f (tFourIter b t u)
    -- Step A: Exact pointwise evaluation of vMinMarkovOpP 0 (SHIFT) and vMinMarkovOpP 1 (TRUE) via F!
    have h2pow_t4 : ∀ (t : ℕ) (u : ZMod (3 ^ b)),
        (2 : ZMod (3 ^ (b + 1))) ^ (2 * t) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1))) =
          ((3 * (tFourIter b t u).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) := by
      intro t u
      induction t with
      | zero => simp [tFourIter]
      | succ t iht =>
          rw [show 2 * (t + 1) = 2 + 2 * t by omega, pow_add (2 : ZMod (3 ^ (b + 1))), mul_assoc, iht]
          dsimp only [tFourIter]
          set v := tFourIter b t u
          have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
          have hv_mod : (4 * v + 1 : ZMod (3 ^ b)).val = (4 * v.val + 1) % 3 ^ b := by
            have hc : (4 : ZMod (3 ^ b)) * v + 1 = ((4 * v.val + 1 : ℕ) : ZMod (3 ^ b)) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast]
          have hdm := Nat.div_add_mod (4 * v.val + 1) (3 ^ b)
          have h3eq : 4 * (3 * v.val + 1) =
              3 * ((4 * v.val + 1) % 3 ^ b) + 1 + 3 ^ (b + 1) * ((4 * v.val + 1) / 3 ^ b) := by
            rw [h3p]; nlinarith
          have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 1)))) h3eq
          have h0z : ((3 ^ (b + 1) * ((4 * v.val + 1) / 3 ^ b) : ℕ) : ZMod (3 ^ (b + 1))) = 0 := by
            rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
          rw [Nat.cast_add, h0z, add_zero] at hc
          rw [hv_mod, ← hc]; push_cast; norm_num
    have hshift_eval :
        (∀ x : ZMod (3 ^ (b + 1)), x.val % 3 = 0 → vMinMarkovOpP 0 p b f x = 0) ∧
        (∀ u : ZMod (3 ^ b), vMinMarkovOpP 0 p b f ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1))) = p * F u) ∧
        (∀ u : ZMod (3 ^ b),
          vMinMarkovOpP 0 p b f (inv2ModThreePow (b + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) =
            p * r * F u) := by
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have h3dvd : 3 ∣ 3 ^ (b + 1) := by rw [h3p]; exact dvd_mul_right 3 _
      have h2j_mod3 : ∀ (j : ℕ) (x : ZMod (3 ^ (b + 1))),
          ((2 : ZMod (3 ^ (b + 1))) ^ j * x).val % 3 = (2 ^ j * x.val) % 3 := by
        intro j x
        have hc : (2 : ZMod (3 ^ (b + 1))) ^ j * x = ((2 ^ j * x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      have hsplit_range : ∀ (h : ℕ → ℝ),
          ∑ j ∈ Finset.range (2 * 3 ^ b), h j =
            ∑ t ∈ Finset.range (3 ^ b), (h (2 * t) + h (2 * t + 1)) := by
        intro h
        induction (3 ^ b) with
        | zero => simp
        | succ n ihn =>
            rw [show 2 * (n + 1) = 2 * n + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ihn]; ring
      refine ⟨?_, ?_, ?_⟩
      · intro x hx0
        unfold vMinMarkovOpP
        have hzero : ∀ j ∈ Finset.range (2 * 3 ^ b),
            p * (1 - p) ^ j * (if ((2 : ZMod (3 ^ (b + 1))) ^ (0 + j) * x).val % 3 = 1 then
              f (((((2 : ZMod (3 ^ (b + 1))) ^ (0 + j) * x).val / 3 : ℕ) : ZMod (3 ^ b))) else 0) = 0 := by
          intro j _
          rw [zero_add, h2j_mod3, Nat.mul_mod, hx0, mul_zero, Nat.zero_mod]
          simp only [Nat.zero_ne_one, ↓reduceIte, mul_zero]
        rw [Finset.sum_eq_zero hzero, mul_zero]
      · intro u
        unfold vMinMarkovOpP F
        rw [hsplit_range]
        have hterm : ∀ t ∈ Finset.range (3 ^ b),
            p * r ^ (2 * t) * (if ((2 : ZMod (3 ^ (b + 1))) ^ (0 + 2 * t) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val % 3 = 1 then
              f (((((2 : ZMod (3 ^ (b + 1))) ^ (0 + 2 * t) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val / 3 : ℕ) : ZMod (3 ^ b))) else 0) +
            p * r ^ (2 * t + 1) * (if ((2 : ZMod (3 ^ (b + 1))) ^ (0 + (2 * t + 1)) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val % 3 = 1 then
              f (((((2 : ZMod (3 ^ (b + 1))) ^ (0 + (2 * t + 1)) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val / 3 : ℕ) : ZMod (3 ^ b))) else 0) =
            p * (r ^ (2 * t) * f (tFourIter b t u)) := by
          intro t _
          rw [zero_add, zero_add, h2pow_t4 t u]
          have hlt : 3 * (tFourIter b t u).val + 1 < 3 ^ (b + 1) := by
            have := (tFourIter b t u).val_lt; omega
          have hval0 : (((3 * (tFourIter b t u).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val =
              3 * (tFourIter b t u).val + 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have h2odd : ((2 : ZMod (3 ^ (b + 1))) ^ (2 * t + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val % 3 = 2 := by
            rw [pow_succ' (2 : ZMod (3 ^ (b + 1))), mul_assoc, h2pow_t4 t u,
              ← pow_one (2 : ZMod (3 ^ (b + 1))), h2j_mod3 1, pow_one, hval0]; omega
          rw [h2odd, hval0]
          have hm1 : (3 * (tFourIter b t u).val + 1) % 3 = 1 := by omega
          have hd1 : (3 * (tFourIter b t u).val + 1) / 3 = (tFourIter b t u).val := by omega
          rw [hm1, hd1, ZMod.natCast_zmod_val]
          simp only [↓reduceIte, show ¬(2 = 1) by decide, mul_zero, add_zero]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
      · intro u
        unfold vMinMarkovOpP F
        rw [hsplit_range]
        set y : ZMod (3 ^ (b + 1)) := inv2ModThreePow (b + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1)))
        have h2y : (2 : ZMod (3 ^ (b + 1))) * y = ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1))) := by
          dsimp only [y]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
        have hy_mod3 : y.val % 3 = 2 := by
          have h := h2j_mod3 1 y; rw [pow_one, h2y] at h
          have hlt : 3 * u.val + 1 < 3 ^ (b + 1) := by have := u.val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at h; omega
        have h4m_all : ∀ t : ℕ, 2 ^ (2 * t) % 3 = 1 := by
          intro t; rw [pow_mul]; change 4 ^ t % 3 = 1
          induction t with
          | zero => decide
          | succ k ihk => rw [pow_succ, Nat.mul_mod, ihk]
        have hterm : ∀ t ∈ Finset.range (3 ^ b),
            p * r ^ (2 * t) * (if ((2 : ZMod (3 ^ (b + 1))) ^ (0 + 2 * t) * y).val % 3 = 1 then
              f (((((2 : ZMod (3 ^ (b + 1))) ^ (0 + 2 * t) * y).val / 3 : ℕ) : ZMod (3 ^ b))) else 0) +
            p * r ^ (2 * t + 1) * (if ((2 : ZMod (3 ^ (b + 1))) ^ (0 + (2 * t + 1)) * y).val % 3 = 1 then
              f (((((2 : ZMod (3 ^ (b + 1))) ^ (0 + (2 * t + 1)) * y).val / 3 : ℕ) : ZMod (3 ^ b))) else 0) =
            p * r * (r ^ (2 * t) * f (tFourIter b t u)) := by
          intro t _
          rw [zero_add, zero_add]
          have heven_mod : ((2 : ZMod (3 ^ (b + 1))) ^ (2 * t) * y).val % 3 = 2 := by
            rw [h2j_mod3, Nat.mul_mod, hy_mod3, h4m_all t]
          have hodd_eq : (2 : ZMod (3 ^ (b + 1))) ^ (2 * t + 1) * y =
              ((3 * (tFourIter b t u).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) := by
            rw [pow_succ (2 : ZMod (3 ^ (b + 1))), mul_assoc, h2y, h2pow_t4 t u]
          have hlt : 3 * (tFourIter b t u).val + 1 < 3 ^ (b + 1) := by
            have := (tFourIter b t u).val_lt; omega
          have hval1 : (((3 * (tFourIter b t u).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))).val =
              3 * (tFourIter b t u).val + 1 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          rw [heven_mod, hodd_eq, hval1]
          have hm1 : (3 * (tFourIter b t u).val + 1) % 3 = 1 := by omega
          have hd1 : (3 * (tFourIter b t u).val + 1) / 3 = (tFourIter b t u).val := by omega
          rw [hm1, hd1, ZMod.natCast_zmod_val, pow_succ r (2 * t)]
          simp only [↓reduceIte, show ¬(2 = 1) by decide, mul_zero, zero_add]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
    -- Step B: DFT of tFourVec b F is dft3 b (tFourVec b f) ω / (1 - r^2 * e3 b (-ω))!
    have hdft_F : ∀ ω : ZMod (3 ^ b),
        dft3 b (fun k => (tFourVec b F k : ℂ)) ω =
          dft3 b (fun k => (tFourVec b f k : ℂ)) ω / (1 - (r : ℂ) ^ 2 * e3 b (-ω)) := by
      intro ω
      have hdenom_ne : (1 : ℂ) - (r : ℂ) ^ 2 * e3 b (-ω) ≠ 0 := by
        intro h0
        have heq : (r : ℂ) ^ 2 * e3 b (-ω) = 1 := by linear_combination -h0
        have hn := congrArg norm heq
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, e3_norm, mul_one,
          norm_one] at hn
        linarith
      have ht4_add : ∀ (t : ℕ) (k : ZMod (3 ^ b)),
          tFourIter b t (tFourIter b k.val 0) = tFourIter b (k + (t : ZMod (3 ^ b))).val 0 := by
        intro t k
        have hcomp : ∀ n m : ℕ, tFourIter b n (tFourIter b m 0) = tFourIter b (n + m) 0 := by
          intro n m; induction n with
          | zero => simp [tFourIter]
          | succ n ihn =>
              rw [show n + 1 + m = (n + m) + 1 by omega]; dsimp only [tFourIter]; rw [ihn]
        have h3m_cyc : ∀ n : ℕ, tFourIter b (n + 3 ^ b) 0 = tFourIter b n 0 := by
          intro n; induction n with
          | zero => rw [zero_add]; exact (tFourIter_eq_fourPowMod_div3_and_full_cycle b).2.2
          | succ n ihn => rw [show n + 1 + 3 ^ b = (n + 3 ^ b) + 1 by omega]; dsimp only [tFourIter]; rw [ihn]
        have h3m_mod : ∀ n : ℕ, tFourIter b (n % 3 ^ b) 0 = tFourIter b n 0 := by
          intro n
          have hdm := Nat.div_add_mod n (3 ^ b)
          have hmul : ∀ q s : ℕ, tFourIter b (s + q * 3 ^ b) 0 = tFourIter b s 0 := by
            intro q s; induction q with
            | zero => simp
            | succ q ihq => rw [show s + (q + 1) * 3 ^ b = (s + q * 3 ^ b) + 3 ^ b by ring, h3m_cyc, ihq]
          have := hmul (n / 3 ^ b) (n % 3 ^ b)
          rw [show n % 3 ^ b + n / 3 ^ b * 3 ^ b = n by linarith] at this
          exact this.symm
        rw [hcomp]
        have hkv : (k + (t : ZMod (3 ^ b))).val = (t + k.val) % 3 ^ b := by
          have hc : k + (t : ZMod (3 ^ b)) = ((t + k.val : ℕ) : ZMod (3 ^ b)) := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rw [hc, ZMod.val_natCast]
        rw [hkv, h3m_mod]
      unfold dft3 tFourVec
      dsimp only [F]
      simp_rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm_t : ∀ t ∈ Finset.range (3 ^ b),
          ∑ k : ZMod (3 ^ b),
            (((1 - r ^ (2 * 3 ^ b))⁻¹ : ℝ) : ℂ) * ((r : ℂ) ^ (2 * t) * (f (tFourIter b t (tFourIter b k.val 0)) : ℂ)) *
              e3 b (ω * k) =
          (((1 - r ^ (2 * 3 ^ b))⁻¹ : ℝ) : ℂ) * ((r : ℂ) ^ 2 * e3 b (-ω)) ^ t *
            (∑ k : ZMod (3 ^ b), (f (tFourIter b k.val 0) : ℂ) * e3 b (ω * k)) := by
        intro t _
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.addRight (t : ZMod (3 ^ b))) _ _ fun k => ?_
        have he : Equiv.addRight (t : ZMod (3 ^ b)) k = k + (t : ZMod (3 ^ b)) := rfl
        rw [he, ht4_add t k]
        have he3_pow : ∀ n : ℕ, (e3 b (-ω)) ^ n = e3 b (-ω * (n : ZMod (3 ^ b))) := by
          intro n; induction n with
          | zero => simp [e3_zero]
          | succ n ihn => rw [pow_succ, ihn, Nat.cast_succ, mul_add, mul_one, e3_add]
        have he3_mul : e3 b (-ω * (t : ZMod (3 ^ b))) * e3 b (ω * (k + (t : ZMod (3 ^ b)))) =
            e3 b (ω * k) := by rw [← e3_add]; congr 1; ring
        rw [mul_pow, ← pow_mul, he3_pow t]
        calc (((1 - r ^ (2 * 3 ^ b))⁻¹ : ℝ) : ℂ) * ((r : ℂ) ^ (2 * t) * (f (tFourIter b (k + ↑t).val 0) : ℂ)) *
              e3 b (ω * k)
            = (((1 - r ^ (2 * 3 ^ b))⁻¹ : ℝ) : ℂ) * ((r : ℂ) ^ (2 * t) * (f (tFourIter b (k + ↑t).val 0) : ℂ)) *
              (e3 b (-ω * (t : ZMod (3 ^ b))) * e3 b (ω * (k + (t : ZMod (3 ^ b))))) := by rw [he3_mul]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm_t, ← Finset.sum_mul, ← Finset.mul_sum]
      have hgeom_ne : (r : ℂ) ^ 2 * e3 b (-ω) ≠ 1 := by
        intro h1; exact hdenom_ne (by linear_combination -h1)
      rw [geom_sum_eq hgeom_ne]
      have he3_ord : (e3 b (-ω)) ^ (3 ^ b) = 1 := by
        have hpow : ∀ n : ℕ, (e3 b (-ω)) ^ n = e3 b ((n : ZMod (3 ^ b)) * (-ω)) := by
          intro n; induction n with
          | zero => simp [e3_zero]
          | succ n ihn => rw [pow_succ, ihn, Nat.cast_succ, add_mul, one_mul, e3_add]
        rw [hpow, ZMod.natCast_self, zero_mul, e3_zero]
      rw [mul_pow, ← pow_mul, he3_ord, mul_one]
      have h1m_ne : ((1 - r ^ (2 * 3 ^ b) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      have hfrac : (((1 - r ^ (2 * 3 ^ b))⁻¹ : ℝ) : ℂ) *
          (((r : ℂ) ^ (2 * 3 ^ b) - 1) / ((r : ℂ) ^ 2 * e3 b (-ω) - 1)) =
          1 / (1 - (r : ℂ) ^ 2 * e3 b (-ω)) := by
        rw [Complex.ofReal_inv]
        have hcast : ((1 - r ^ (2 * 3 ^ b) : ℝ) : ℂ) = 1 - (r : ℂ) ^ (2 * 3 ^ b) := by push_cast; rfl
        have hsub_ne : (r : ℂ) ^ 2 * e3 b (-ω) - 1 ≠ 0 := sub_ne_zero.mpr hgeom_ne
        rw [hcast] at h1m_ne ⊢
        field_simp [h1m_ne, hsub_ne, hdenom_ne]; ring
      rw [hfrac]; ring
    -- Step C: Fourier inversion on ZMod (3^b): (tFourVec b F k : ℂ) = (3^b)^{-1} ∑_ω dft3(F, ω) e3(-ω k)!
    have hinv_F : ∀ (G : ZMod (3 ^ b) → ℝ) (k : ZMod (3 ^ b)),
        (tFourVec b G k : ℂ) =
          (((3 ^ b : ℕ) : ℂ))⁻¹ * ∑ ω : ZMod (3 ^ b), dft3 b (fun a => (tFourVec b G a : ℂ)) ω * e3 b (-ω * k) := by
      intro G k
      have h3b_ne : ((3 ^ b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      suffices hsum : ∑ ω : ZMod (3 ^ b), dft3 b (fun a => (tFourVec b G a : ℂ)) ω * e3 b (-ω * k) =
          ((3 ^ b : ℕ) : ℂ) * (tFourVec b G k : ℂ) by
        rw [hsum, inv_mul_cancel_left₀ h3b_ne]
      unfold dft3
      have hexp : ∑ ω : ZMod (3 ^ b), (∑ a : ZMod (3 ^ b), (tFourVec b G a : ℂ) * e3 b (ω * a)) * e3 b (-ω * k) =
          ∑ a : ZMod (3 ^ b), (tFourVec b G a : ℂ) * ∑ ω : ZMod (3 ^ b), e3 b (ω * (a - k)) := by
        have hpt : ∀ ω : ZMod (3 ^ b),
            (∑ a : ZMod (3 ^ b), (tFourVec b G a : ℂ) * e3 b (ω * a)) * e3 b (-ω * k) =
            ∑ a : ZMod (3 ^ b), (tFourVec b G a : ℂ) * e3 b (ω * (a - k)) := by
          intro ω; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_assoc, ← e3_add]; congr 2; ring
        simp_rw [hpt]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [hexp, Finset.sum_eq_single k]
      · simp only [sub_self, mul_zero, e3_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul, mul_one]; ring
      · intro a _ hne
        have hne0 : a - k ≠ 0 := sub_ne_zero.mpr hne
        have hne1 : e3 b (a - k) ≠ 1 := e3_ne_one_of_ne_zero hne0
        have hsum0 : ∑ ω : ZMod (3 ^ b), e3 b (ω * (a - k)) = 0 := by
          have hsh : e3 b (a - k) * ∑ ω : ZMod (3 ^ b), e3 b (ω * (a - k)) =
              ∑ ω : ZMod (3 ^ b), e3 b (ω * (a - k)) := by
            rw [Finset.mul_sum]
            refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun ω => ?_
            have he : Equiv.addRight 1 ω = ω + 1 := rfl
            rw [he, ← e3_add]; congr 1; ring
          exact (mul_eq_zero.mp (by linear_combination hsh)).resolve_left (sub_ne_zero.mpr hne1)
        rw [hsum0, mul_zero]
      · intro h; exact (h (Finset.mem_univ k)).elim
    -- Step D: Partition ZMod (3^(b+1)) into x%3=0, x%3=1 (jBranch0), x%3=2 (jBranch1)!
    have hsplit_dft : ∀ h : ZMod (3 ^ (b + 1)) → ℝ,
        (∀ x : ZMod (3 ^ (b + 1)), x.val % 3 = 0 → h x = 0) →
        dft3 (b + 1) (fun j => (tFourVec (b + 1) h j : ℂ)) ω' =
          ∑ k : ZMod (3 ^ b), (h ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) : ℂ) *
            e3 (b + 1) (ω' * jBranch0 b k) +
          ∑ k : ZMod (3 ^ b),
            (h (inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) : ℂ) *
            e3 (b + 1) (ω' * jBranch1 b k) := by
      intro h hh0
      unfold dft3 tFourVec
      let e1 := Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1
      rw [Fintype.sum_equiv e1 _ (fun x => (h x : ℂ) * e3 (b + 1) (ω' * tFourPos1 b x)) fun j => by
        have hpos : tFourPos1 b (e1 j) = j := e1.symm_apply_apply j
        rw [hpos]; rfl]
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have h3dvd : 3 ∣ 3 ^ (b + 1) := by rw [h3p]; exact dvd_mul_right 3 _
      -- Split ∑_{x : ZMod (3^(b+1))} by x.val % 3 = 0, 1, 2!
      let S1 : Finset (ZMod (3 ^ (b + 1))) := Finset.univ.filter (fun x => x.val % 3 = 1)
      let S2 : Finset (ZMod (3 ^ (b + 1))) := Finset.univ.filter (fun x => x.val % 3 = 2)
      have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun x _ h1 h2 => by omega
      have hsub_eq :
          ∑ x : ZMod (3 ^ (b + 1)), (h x : ℂ) * e3 (b + 1) (ω' * tFourPos1 b x) =
          ∑ x ∈ S1, (h x : ℂ) * e3 (b + 1) (ω' * tFourPos1 b x) +
          ∑ x ∈ S2, (h x : ℂ) * e3 (b + 1) (ω' * tFourPos1 b x) := by
        rw [← Finset.sum_union hdisj, ← Finset.sum_subset (Finset.subset_univ (S1 ∪ S2))]
        intro x _ hx_not
        have hm0 : x.val % 3 = 0 := by
          simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or] at hx_not
          omega
        rw [hh0 x hm0, Complex.ofReal_zero, zero_mul]
      rw [hsub_eq]
      congr 1
      · refine (Finset.sum_bij (fun (k : ZMod (3 ^ b)) _ =>
            ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) ?_ ?_ ?_ ?_).symm
        · intro k _
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          have hlt : 3 * (tFourIter b k.val 0).val + 1 < 3 ^ (b + 1) := by
            have := (tFourIter b k.val 0).val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · intro k₁ _ k₂ _ heq
          have hv := congrArg ZMod.val heq
          have hlt1 : 3 * (tFourIter b k₁.val 0).val + 1 < 3 ^ (b + 1) := by
            have := (tFourIter b k₁.val 0).val_lt; omega
          have hlt2 : 3 * (tFourIter b k₂.val 0).val + 1 < 3 ^ (b + 1) := by
            have := (tFourIter b k₂.val 0).val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
          have hveq : (tFourIter b k₁.val 0).val = (tFourIter b k₂.val 0).val := by omega
          exact (tFourIter_eq_fourPowMod_div3_and_full_cycle b).2.1.1 (ZMod.val_injective _ hveq)
        · intro x hx
          simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          let u : ZMod (3 ^ b) := ((x.val / 3 : ℕ) : ZMod (3 ^ b))
          obtain ⟨k, hk⟩ := (tFourIter_eq_fourPowMod_div3_and_full_cycle b).2.1.2 u
          dsimp only at hk
          refine ⟨k, Finset.mem_univ k, ?_⟩
          have hu_val : u.val = x.val / 3 := by
            dsimp only [u]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := x.val_lt; omega)]
          rw [hk, hu_val, show 3 * (x.val / 3) + 1 = x.val by omega, ZMod.natCast_zmod_val]
        · intro k _; rfl
      · refine (Finset.sum_bij (fun (k : ZMod (3 ^ b)) _ =>
            inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) ?_ ?_ ?_ ?_).symm
        · intro k _
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
          set y := inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))
          have h2y : (2 : ZMod (3 ^ (b + 1))) * y = ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) := by
            dsimp only [y]; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
          have hc : (2 : ZMod (3 ^ (b + 1))) * y = ((2 * y.val : ℕ) : ZMod (3 ^ (b + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          have hlt : 3 * (tFourIter b k.val 0).val + 1 < 3 ^ (b + 1) := by
            have := (tFourIter b k.val 0).val_lt; omega
          have hv := congrArg ZMod.val h2y
          rw [hc, ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
          have hm : (2 * y.val) % 3 = 1 := by rw [← Nat.mod_mod_of_dvd _ h3dvd, hv]; omega
          omega
        · intro k₁ _ k₂ _ heq
          have h2 := congrArg ((2 : ZMod (3 ^ (b + 1))) * ·) heq
          rw [← mul_assoc, ← mul_assoc, two_mul_inv2ModThreePow, one_mul, one_mul] at h2
          have hv := congrArg ZMod.val h2
          have hlt1 : 3 * (tFourIter b k₁.val 0).val + 1 < 3 ^ (b + 1) := by
            have := (tFourIter b k₁.val 0).val_lt; omega
          have hlt2 : 3 * (tFourIter b k₂.val 0).val + 1 < 3 ^ (b + 1) := by
            have := (tFourIter b k₂.val 0).val_lt; omega
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2] at hv
          have hveq : (tFourIter b k₁.val 0).val = (tFourIter b k₂.val 0).val := by omega
          exact (tFourIter_eq_fourPowMod_div3_and_full_cycle b).2.1.1 (ZMod.val_injective _ hveq)
        · intro x hx
          simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          set w : ZMod (3 ^ (b + 1)) := 2 * x
          have hw_mod : w.val % 3 = 1 := by
            have hc : w = ((2 * x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
              dsimp only [w]; push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
          let u : ZMod (3 ^ b) := ((w.val / 3 : ℕ) : ZMod (3 ^ b))
          obtain ⟨k, hk⟩ := (tFourIter_eq_fourPowMod_div3_and_full_cycle b).2.1.2 u
          dsimp only at hk
          refine ⟨k, Finset.mem_univ k, ?_⟩
          have hu_val : u.val = w.val / 3 := by
            dsimp only [u]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := w.val_lt; omega)]
          rw [hk, hu_val, show 3 * (w.val / 3) + 1 = w.val by omega, ZMod.natCast_zmod_val]
          dsimp only [w]; rw [← mul_assoc, mul_comm (inv2ModThreePow (b + 1)) 2,
            two_mul_inv2ModThreePow, one_mul]
        · intro k _; rfl
    rcases hpar with rfl | rfl
    · -- par = 0 (SHIFT)
      rw [hsplit_dft _ hshift_eval.1]
      have hterm0 : ∀ k : ZMod (3 ^ b),
          (vMinMarkovOpP 0 p b f ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) : ℂ) =
          (p : ℂ) * (tFourVec b F k : ℂ) := fun k => by
        rw [hshift_eval.2.1]; push_cast; rfl
      have hterm1 : ∀ k : ZMod (3 ^ b),
          (vMinMarkovOpP 0 p b f (inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) : ℂ) =
          (p : ℂ) * (r : ℂ) * (tFourVec b F k : ℂ) := fun k => by
        rw [hshift_eval.2.2]; push_cast; rfl
      have hexp0 :
          ∑ k : ZMod (3 ^ b),
            (vMinMarkovOpP 0 p b f ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) : ℂ) *
              e3 (b + 1) (ω' * jBranch0 b k) =
          ∑ ω : ZMod (3 ^ b), ∑ k : ZMod (3 ^ b),
            (p : ℂ) * (((3 ^ b : ℕ) : ℂ)⁻¹ * (dft3 b (fun a => (tFourVec b F a : ℂ)) ω * e3 b (-ω * k))) *
              e3 (b + 1) (ω' * jBranch0 b k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hterm0 k, hinv_F F k, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      have hexp1 :
          ∑ k : ZMod (3 ^ b),
            (vMinMarkovOpP 0 p b f (inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) : ℂ) *
              e3 (b + 1) (ω' * jBranch1 b k) =
          ∑ ω : ZMod (3 ^ b), ∑ k : ZMod (3 ^ b),
            (p : ℂ) * (r : ℂ) * (((3 ^ b : ℕ) : ℂ)⁻¹ * (dft3 b (fun a => (tFourVec b F a : ℂ)) ω * e3 b (-ω * k))) *
              e3 (b + 1) (ω' * jBranch1 b k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hterm1 k, hinv_F F k, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hexp0, hexp1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      unfold pureShellTransferMat blockHadamardU0 blockHadamardU1
      simp only [Nat.zero_mod, ↓reduceIte, Nat.zero_div, Nat.cast_zero, mul_zero, e3_zero]
      rw [hdft_F ω]
      have hfac1 :
          ∑ k : ZMod (3 ^ b),
            (p : ℂ) * (((3 ^ b : ℕ) : ℂ)⁻¹ * (dft3 b (fun a => (tFourVec b f a : ℂ)) ω / (1 - (r : ℂ) ^ 2 * e3 b (-ω)) *
              e3 b (-ω * k))) * e3 (b + 1) (ω' * jBranch0 b k) =
          (p : ℂ) * (∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * jBranch0 b k) * e3 b (-ω * k)) *
            (1 / (((3 ^ b : ℕ) : ℂ) * (1 - (r : ℂ) ^ 2 * e3 b (-ω)))) *
            dft3 b (fun a => (tFourVec b f a : ℂ)) ω := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [one_div, mul_inv, div_eq_mul_inv]; ring
      have hfac2 :
          ∑ k : ZMod (3 ^ b),
            (p : ℂ) * (r : ℂ) * (((3 ^ b : ℕ) : ℂ)⁻¹ * (dft3 b (fun a => (tFourVec b f a : ℂ)) ω / (1 - (r : ℂ) ^ 2 * e3 b (-ω)) *
              e3 b (-ω * k))) * e3 (b + 1) (ω' * jBranch1 b k) =
          (p : ℂ) * (r : ℂ) * (∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * jBranch1 b k) * e3 b (-ω * k)) *
            (1 / (((3 ^ b : ℕ) : ℂ) * (1 - (r : ℂ) ^ 2 * e3 b (-ω)))) *
            dft3 b (fun a => (tFourVec b f a : ℂ)) ω := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [one_div, mul_inv, div_eq_mul_inv]; ring
      rw [hfac1, hfac2]; ring
    · -- par = 1 (TRUE): vMinMarkovOpP 1 p b f x = vMinMarkovOpP 0 p b f (2 * x)!
      have htrue_zero : ∀ x : ZMod (3 ^ (b + 1)), x.val % 3 = 0 → vMinMarkovOpP 1 p b f x = 0 := by
        intro x hx0
        rw [vMinMarkovOpP_eq_shifted_mul_two_pow, pow_one, ← (vMinMarkovOpP_zero_and_one p b f).1]
        apply hshift_eval.1
        have h3dvd : 3 ∣ 3 ^ (b + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have hc : (2 : ZMod (3 ^ (b + 1))) * x = ((2 * x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
      have htrue_b0 : ∀ u : ZMod (3 ^ b),
          vMinMarkovOpP 1 p b f ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1))) = p * r * tFourPullback b F u := by
        intro u
        rw [vMinMarkovOpP_eq_shifted_mul_two_pow, pow_one, ← (vMinMarkovOpP_zero_and_one p b f).1]
        have h2u : (2 : ZMod (3 ^ (b + 1))) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1))) =
            inv2ModThreePow (b + 1) * ((3 * (4 * u + 1 : ZMod (3 ^ b)).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) := by
          have h4 := h2pow_t4 1 u
          dsimp only [tFourIter] at h4
          have hmul := congrArg (inv2ModThreePow (b + 1) * ·) h4
          have h42 : inv2ModThreePow (b + 1) * (2 : ZMod (3 ^ (b + 1))) ^ (2 * 1) = 2 := by
            rw [show (2 : ZMod (3 ^ (b + 1))) ^ (2 * 1) = 2 * 2 by norm_num,
              ← mul_assoc, mul_comm (inv2ModThreePow (b + 1)) 2, two_mul_inv2ModThreePow, one_mul]
          rw [← mul_assoc, h42] at hmul; exact hmul
        rw [h2u, hshift_eval.2.2]; rfl
      have htrue_b1 : ∀ u : ZMod (3 ^ b),
          vMinMarkovOpP 1 p b f (inv2ModThreePow (b + 1) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) =
            p * F u := by
        intro u
        rw [vMinMarkovOpP_eq_shifted_mul_two_pow, pow_one, ← (vMinMarkovOpP_zero_and_one p b f).1,
          ← mul_assoc, two_mul_inv2ModThreePow, one_mul, hshift_eval.2.1]
      rw [hsplit_dft _ htrue_zero]
      have hterm0 : ∀ k : ZMod (3 ^ b),
          (vMinMarkovOpP 1 p b f ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) : ℂ) =
          (p : ℂ) * (r : ℂ) * (tFourVec b (tFourPullback b F) k : ℂ) := fun k => by
        rw [htrue_b0]; push_cast; rfl
      have hterm1 : ∀ k : ZMod (3 ^ b),
          (vMinMarkovOpP 1 p b f (inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) : ℂ) =
          (p : ℂ) * (tFourVec b F k : ℂ) := fun k => by
        rw [htrue_b1]; push_cast; rfl
      have hexp0 :
          ∑ k : ZMod (3 ^ b),
            (vMinMarkovOpP 1 p b f ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1))) : ℂ) *
              e3 (b + 1) (ω' * jBranch0 b k) =
          ∑ ω : ZMod (3 ^ b), ∑ k : ZMod (3 ^ b),
            (p : ℂ) * (r : ℂ) * (((3 ^ b : ℕ) : ℂ)⁻¹ * (e3 b (-ω) * dft3 b (fun a => (tFourVec b F a : ℂ)) ω * e3 b (-ω * k))) *
              e3 (b + 1) (ω' * jBranch0 b k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hterm0 k, hinv_F (tFourPullback b F) k, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => by rw [dft3_tFourVec_tFourPullback]
      have hexp1 :
          ∑ k : ZMod (3 ^ b),
            (vMinMarkovOpP 1 p b f (inv2ModThreePow (b + 1) * ((3 * (tFourIter b k.val 0).val + 1 : ℕ) : ZMod (3 ^ (b + 1)))) : ℂ) *
              e3 (b + 1) (ω' * jBranch1 b k) =
          ∑ ω : ZMod (3 ^ b), ∑ k : ZMod (3 ^ b),
            (p : ℂ) * (((3 ^ b : ℕ) : ℂ)⁻¹ * (dft3 b (fun a => (tFourVec b F a : ℂ)) ω * e3 b (-ω * k))) *
              e3 (b + 1) (ω' * jBranch1 b k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hterm1 k, hinv_F F k, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      rw [hexp0, hexp1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      unfold pureShellTransferMat blockHadamardU0 blockHadamardU1
      simp only [show ¬(1 % 2 = 0) by decide, ↓reduceIte, show (1 : ℕ) / 2 = 0 by decide,
        Nat.cast_zero, mul_zero, e3_zero]
      rw [hdft_F ω]
      have hfac1 :
          ∑ k : ZMod (3 ^ b),
            (p : ℂ) * (r : ℂ) * (((3 ^ b : ℕ) : ℂ)⁻¹ * (e3 b (-ω) * (dft3 b (fun a => (tFourVec b f a : ℂ)) ω /
              (1 - (r : ℂ) ^ 2 * e3 b (-ω))) * e3 b (-ω * k))) * e3 (b + 1) (ω' * jBranch0 b k) =
          (p : ℂ) * (r : ℂ) * e3 b (-ω) * (∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * jBranch0 b k) * e3 b (-ω * k)) *
            (1 / (((3 ^ b : ℕ) : ℂ) * (1 - (r : ℂ) ^ 2 * e3 b (-ω)))) *
            dft3 b (fun a => (tFourVec b f a : ℂ)) ω := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [one_div, mul_inv, div_eq_mul_inv]; ring
      have hfac2 :
          ∑ k : ZMod (3 ^ b),
            (p : ℂ) * (((3 ^ b : ℕ) : ℂ)⁻¹ * (dft3 b (fun a => (tFourVec b f a : ℂ)) ω /
              (1 - (r : ℂ) ^ 2 * e3 b (-ω)) * e3 b (-ω * k))) * e3 (b + 1) (ω' * jBranch1 b k) =
          (p : ℂ) * (∑ k : ZMod (3 ^ b), e3 (b + 1) (ω' * jBranch1 b k) * e3 b (-ω * k)) *
            (1 / (((3 ^ b : ℕ) : ℂ) * (1 - (r : ℂ) ^ 2 * e3 b (-ω)))) *
            dft3 b (fun a => (tFourVec b f a : ℂ)) ω := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by rw [one_div, mul_inv, div_eq_mul_inv]; ring
      rw [hfac1, hfac2]; ring
  -- Now prove for ALL v_min by strong induction on v_min using vMinMarkovOpP_add_two_eq_comp_tFour!
  induction v_min using Nat.strongRecOn generalizing g with
  | ind v ih =>
      rcases v with _ | _ | v'
      · exact hbase 0 (Or.inl rfl) g
      · exact hbase 1 (Or.inr rfl) g
      · rw [vMinMarkovOpP_add_two_eq_comp_tFour v' p b g, ih v' (by omega) (tFourPullback b g)]
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [dft3_tFourVec_tFourPullback]
        unfold pureShellTransferMat; dsimp only
        have hmod : (v' + 2) % 2 = v' % 2 := by omega
        have hdiv : (v' + 2) / 2 = v' / 2 + 1 := by omega
        rw [hmod, hdiv]
        have he3_shift : e3 b (-ω * (((v' / 2 + 1 : ℕ) : ZMod (3 ^ b)))) =
            e3 b (-ω * ((v' / 2 : ℕ) : ZMod (3 ^ b))) * e3 b (-ω) := by
          rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, e3_add]
        rw [he3_shift]
        split_ifs <;> ring

/-- **EXACT TWO-VALUE MODULUS THEOREM & BARRIER #10 (`1`-STEP INCOHERENT COLLAPSE, `[JD1B]`)**:
For EVERY `b ≥ 1`, EVERY `p ∈ (0, 1)`, EVERY `v_min : ℕ`, and EVERY primitive input mode
`ω ∈ (ℤ/3^b ℤ)^×`:
1. **Exact Two-Value Modulus Theorem**: For EVERY primitive output mode `ω' ∈ (ℤ/3^(b+1) ℤ)^×`,
   `phaseBlindMarkovKernel v_min p b ω' ω =`
   `if (ω'.val % 3 = ω.val % 3 ↔ v_min % 2 = 0) then 1 / (3^b (1 + (1 - p)^2)) else (1 - p)^2 / (3^b (1 + (1 - p)^2))`!
   (Depends ONLY on `(ω' mod 3, ω mod 3, v_min mod 2)` — rank-`2` block-constant!)
2. **Exact Column-Stochasticity**:
   `∑_{ω' ∈ (ℤ/3^(b+1) ℤ)^×} phaseBlindMarkovKernel v_min p b ω' ω = 1`.
3. **BARRIER #10 — UNIVERSAL `1`-STEP INCOHERENT COLLAPSE**: For EVERY negation-symmetric weight
   `W : ZMod (3^(b+1)) → ℝ` (`∀ ω', W (-ω') = W ω'`):
   `∑_{ω' ∈ (ℤ/3^(b+1) ℤ)^×} phaseBlindMarkovKernel v_min p b ω' ω * W ω' = (1 / (2 · 3^b)) ∑_{ω' ∈ (ℤ/3^(b+1) ℤ)^×} W ω'`,
   completely independent of BOTH `ω` AND `v_min` (`SHIFT`, `TRUE`, `V ≥ 2` identical)!
4. **Amplification-Cone Specialization**: Every input mode `ω ∈ (ℤ/3^b ℤ)^×` hits the amplification cone
   `{ω' ∈ (ℤ/3^(b+1) ℤ)^× : (1 - p)^2 < Real.cos (2π ω' / 3^(b+1))}` with the EXACT SAME uniform
   probability `|cone| / (2 · 3^b)` across `SHIFT`, `TRUE`, and `V ≥ 2` alike! -/
theorem two_value_modulus_theorem_and_barrier_ten_incoherent_collapse
    (b : ℕ) (hb : 1 ≤ b) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v_min : ℕ) (ω : ZMod (3 ^ b)) (hω : ω.val % 3 ≠ 0) :
    (∀ ω' : ZMod (3 ^ (b + 1)), ω'.val % 3 ≠ 0 →
      phaseBlindMarkovKernel v_min p b ω' ω =
        if (ω'.val % 3 = ω.val % 3 ↔ v_min % 2 = 0) then
          1 / (((3 ^ b : ℕ) : ℝ) * (1 + (1 - p) ^ 2))
        else
          (1 - p) ^ 2 / (((3 ^ b : ℕ) : ℝ) * (1 + (1 - p) ^ 2))) ∧
    (∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0),
      phaseBlindMarkovKernel v_min p b ω' ω = 1) ∧
    (∀ W : ZMod (3 ^ (b + 1)) → ℝ, (∀ ω', W (-ω') = W ω') →
      ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0),
        phaseBlindMarkovKernel v_min p b ω' ω * W ω' =
      (1 / (2 * ((3 ^ b : ℕ) : ℝ))) *
        ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0), W ω') ∧
    (let cone : Finset (ZMod (3 ^ (b + 1))) :=
        (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter
          (fun ω' => ω'.val % 3 ≠ 0 ∧ (1 - p) ^ 2 < Real.cos (2 * Real.pi * (ω'.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)))
      ∑ ω' ∈ cone, phaseBlindMarkovKernel v_min p b ω' ω =
        (cone.card : ℝ) / (2 * ((3 ^ b : ℕ) : ℝ))) := by
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1r2_pos : 0 < 1 + r ^ 2 := by positivity
  have h3b_pos : (0 : ℝ) < ((3 ^ b : ℕ) : ℝ) := by positivity
  -- Compute ‖1 - r^2 * e3 b (-ω)‖^2 = 1 - 2 r^2 cos(2π ω / 3^b) + r^4!
  have hden_norm_sq :
      ‖(1 : ℂ) - ((r : ℂ) ^ 2 * e3 b (-ω))‖ ^ 2 =
        1 - 2 * r ^ 2 * Real.cos (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) + r ^ 4 := by
    have he3_neg_val : e3 b (-ω) = Complex.exp (-(2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) * Complex.I) := by
      have hmul : e3 b (-ω) * e3 b ω = 1 := by rw [← e3_add, neg_add_cancel, e3_zero]
      have hinv : e3 b (-ω) = (e3 b ω)⁻¹ := eq_inv_of_mul_eq_one_left hmul
      rw [hinv]; unfold e3; rw [← Complex.exp_neg]; congr 1; push_cast; ring
    have hang_cast : -(2 * (Real.pi : ℂ) * ((ω.val : ℝ) : ℂ) / (((3 ^ b : ℕ) : ℝ) : ℂ)) =
        ((-(2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
    rw [he3_neg_val, Complex.exp_mul_I, hang_cast, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    have hre : ((1 : ℂ) - (r : ℂ) ^ 2 * ((Real.cos (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) : ℂ) +
        ((-Real.sin (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)).re =
        1 - r ^ 2 * Real.cos (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) := by
      simp only [sq, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one]
    have him : ((1 : ℂ) - (r : ℂ) ^ 2 * ((Real.cos (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) : ℂ) +
        ((-Real.sin (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)).im =
        r ^ 2 * Real.sin (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) := by
      simp only [sq, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.mul_re, Complex.add_im,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]; ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ))
    linear_combination r ^ 4 * hsc
  have hQ_exact : ∀ ω' : ZMod (3 ^ (b + 1)), ω'.val % 3 ≠ 0 →
      phaseBlindMarkovKernel v_min p b ω' ω =
        if (ω'.val % 3 = ω.val % 3 ↔ v_min % 2 = 0) then
          1 / (((3 ^ b : ℕ) : ℝ) * (1 + r ^ 2))
        else
          r ^ 2 / (((3 ^ b : ℕ) : ℝ) * (1 + r ^ 2)) := by
    intro ω' hω'
    obtain ⟨hU0, hU1⟩ := blockHadamardU0_and_U1_norm_sq_exact b hb ω' hω' ω hω
    unfold phaseBlindMarkovKernel pureShellTransferMat tFourParsevalKernel
    set D : ℝ := 1 - 2 * r ^ 2 * Real.cos (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) + r ^ 4
    have hKp_den_pos : 0 < D := by
      dsimp only [D]
      have h1 : 0 < (1 - r ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
      have h2 : 2 * r ^ 2 * Real.cos (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) ≤ 2 * r ^ 2 := by
        nlinarith [Real.cos_le_one (2 * Real.pi * (ω.val : ℝ) / ((3 ^ b : ℕ) : ℝ))]
      linarith [show (1 - r ^ 2) ^ 2 = 1 - 2 * r ^ 2 + r ^ 4 by ring]
    have hfac_nsq :
        ‖e3 b (-ω * ((v_min / 2 : ℕ) : ZMod (3 ^ b))) /
          (((3 ^ b : ℕ) : ℂ) * (1 - ((r : ℂ) ^ 2 * e3 b (-ω))))‖ ^ 2 =
        1 / ((((3 ^ b : ℕ) : ℝ) ^ 2) * D) := by
      rw [norm_div, e3_norm, norm_mul, Complex.norm_natCast, div_pow, one_pow, mul_pow, hden_norm_sq]
    have h3p_r : ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) := by
      rw [pow_succ' 3 b]; push_cast; rfl
    by_cases hsame : ω'.val % 3 = ω.val % 3
    · have hU0' : ‖blockHadamardU0 b ω' ω‖ ^ 2 = 3 * ((3 ^ b : ℕ) : ℝ) := by
        rw [hU0]; simp only [hsame, ↓reduceIte, h3p_r]
      have hU1_zero : blockHadamardU1 b ω' ω = 0 := by
        have h := hU1; simp only [hsame, ne_eq, not_true_eq_false, ↓reduceIte] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      rw [hU1_zero]
      by_cases heven : v_min % 2 = 0
      · simp only [heven, hsame, ↓reduceIte, mul_zero, add_zero]
        rw [norm_mul, mul_pow, hfac_nsq, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg hp0.le, hU0']
        change (p ^ 2 * (3 * ((3 ^ b : ℕ) : ℝ)) * (1 / (((3 ^ b : ℕ) : ℝ) ^ 2 * D))) /
          (3 * p ^ 2 * (1 + r ^ 2) / D) = 1 / (((3 ^ b : ℕ) : ℝ) * (1 + r ^ 2))
        field_simp [h3b_pos.ne', h1r2_pos.ne', hKp_den_pos.ne', hp0.ne']
      · simp only [heven, hsame, iff_false, ↓reduceIte, mul_zero, add_zero]
        rw [norm_mul, mul_pow, hfac_nsq, norm_mul, norm_mul, norm_mul, e3_norm, mul_one,
          mul_pow, mul_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hp0.le, Real.norm_of_nonneg hr0.le, hU0']
        change (p ^ 2 * r ^ 2 * (3 * ((3 ^ b : ℕ) : ℝ)) * (1 / (((3 ^ b : ℕ) : ℝ) ^ 2 * D))) /
          (3 * p ^ 2 * (1 + r ^ 2) / D) = r ^ 2 / (((3 ^ b : ℕ) : ℝ) * (1 + r ^ 2))
        field_simp [h3b_pos.ne', h1r2_pos.ne', hKp_den_pos.ne', hp0.ne']
    · have hU1' : ‖blockHadamardU1 b ω' ω‖ ^ 2 = 3 * ((3 ^ b : ℕ) : ℝ) := by
        have h := hU1; simp only [hsame, ne_eq, not_false_eq_true, ↓reduceIte] at h
        rw [h, h3p_r]
      have hU0_zero : blockHadamardU0 b ω' ω = 0 := by
        have h := hU0; simp only [hsame, ↓reduceIte] at h
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      rw [hU0_zero]
      by_cases heven : v_min % 2 = 0
      · simp only [heven, hsame, iff_true, ↓reduceIte, mul_zero, zero_add]
        rw [norm_mul, mul_pow, hfac_nsq, norm_mul, norm_mul, mul_pow, mul_pow,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hp0.le,
          Real.norm_of_nonneg hr0.le, hU1']
        change (p ^ 2 * r ^ 2 * (3 * ((3 ^ b : ℕ) : ℝ)) * (1 / (((3 ^ b : ℕ) : ℝ) ^ 2 * D))) /
          (3 * p ^ 2 * (1 + r ^ 2) / D) = r ^ 2 / (((3 ^ b : ℕ) : ℝ) * (1 + r ^ 2))
        field_simp [h3b_pos.ne', h1r2_pos.ne', hKp_den_pos.ne', hp0.ne']
      · simp only [heven, hsame, ↓reduceIte, mul_zero, zero_add]
        rw [norm_mul, mul_pow, hfac_nsq, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg hp0.le, hU1']
        change (p ^ 2 * (3 * ((3 ^ b : ℕ) : ℝ)) * (1 / (((3 ^ b : ℕ) : ℝ) ^ 2 * D))) /
          (3 * p ^ 2 * (1 + r ^ 2) / D) = 1 / (((3 ^ b : ℕ) : ℝ) * (1 + r ^ 2))
        field_simp [h3b_pos.ne', h1r2_pos.ne', hKp_den_pos.ne', hp0.ne']
  -- Helper: negation swaps mod-3 classes on (ℤ/3^(b+1) ℤ)^×!
  have hneg_mod3 : ∀ ω' : ZMod (3 ^ (b + 1)), ω'.val % 3 ≠ 0 →
      (-ω').val % 3 ≠ 0 ∧ (-ω').val % 3 ≠ ω'.val % 3 := by
    intro ω' hω'
    have hne0 : ω' ≠ 0 := fun h0 => by rw [h0, ZMod.val_zero] at hω'; exact hω' rfl
    have hpos : 0 < ω'.val := Nat.pos_of_ne_zero fun h0 => hne0 (ZMod.val_injective _ (by rw [h0, ZMod.val_zero]))
    have hlt : ω'.val < 3 ^ (b + 1) := ω'.val_lt
    have hsum : (-ω').val + ω'.val = 3 ^ (b + 1) := by
      have hnv : (-ω').val = 3 ^ (b + 1) - ω'.val := by
        have h0 : (-ω' + ω').val = 0 := by rw [neg_add_cancel, ZMod.val_zero]
        have hc : -ω' + ω' = (((-ω').val + ω'.val : ℕ) : ZMod (3 ^ (b + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast] at h0
        have hdvd : 3 ^ (b + 1) ∣ (-ω').val + ω'.val := Nat.dvd_of_mod_eq_zero h0
        obtain ⟨k, hk⟩ := hdvd
        have hlt2 : (-ω').val + ω'.val < 2 * 3 ^ (b + 1) := by have := (-ω').val_lt; omega
        have hk1 : k = 1 := by
          rcases k with _ | _ | k'
          · omega
          · rfl
          · have : 2 * 3 ^ (b + 1) ≤ (k' + 2) * 3 ^ (b + 1) := by nlinarith
            linarith [show 3 ^ (b + 1) * (k' + 2) = (k' + 2) * 3 ^ (b + 1) by ring]
        rw [hk1, mul_one] at hk; omega
      omega
    have h3dvd : 3 ∣ 3 ^ (b + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    obtain ⟨m, hm⟩ := h3dvd
    omega
  -- Prove Barrier #10 first (column-stochasticity is W = 1, cone is W = indicator)!
  have hsymm : ∀ W : ZMod (3 ^ (b + 1)) → ℝ, (∀ ω', W (-ω') = W ω') →
      ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0),
        phaseBlindMarkovKernel v_min p b ω' ω * W ω' =
      (1 / (2 * ((3 ^ b : ℕ) : ℝ))) *
        ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0), W ω' := by
    intro W hW
    set U : Finset (ZMod (3 ^ (b + 1))) := Finset.univ.filter (fun ω' => ω'.val % 3 ≠ 0)
    have hpair : ∀ ω' ∈ U,
        phaseBlindMarkovKernel v_min p b ω' ω + phaseBlindMarkovKernel v_min p b (-ω') ω =
          1 / ((3 ^ b : ℕ) : ℝ) := by
      intro ω' hmem
      have hω' : ω'.val % 3 ≠ 0 := (Finset.mem_filter.mp hmem).2
      obtain ⟨hn0, hndiff⟩ := hneg_mod3 ω' hω'
      rw [hQ_exact ω' hω', hQ_exact (-ω') hn0]
      have hxor : (ω'.val % 3 = ω.val % 3) ↔ ¬ ((-ω').val % 3 = ω.val % 3) := by omega
      by_cases h1 : (ω'.val % 3 = ω.val % 3 ↔ v_min % 2 = 0)
      · have h2 : ¬ ((-ω').val % 3 = ω.val % 3 ↔ v_min % 2 = 0) := by tauto
        simp only [h1, h2, ↓reduceIte]
        field_simp [h3b_pos.ne', h1r2_pos.ne']
      · have h2 : (-ω').val % 3 = ω.val % 3 ↔ v_min % 2 = 0 := by tauto
        simp only [h1, h2, ↓reduceIte]
        field_simp [h3b_pos.ne', h1r2_pos.ne']; ring
    have hneg_sum :
        ∑ ω' ∈ U, phaseBlindMarkovKernel v_min p b ω' ω * W ω' =
        ∑ ω' ∈ U, phaseBlindMarkovKernel v_min p b (-ω') ω * W ω' := by
      refine (Finset.sum_bij (fun ω' _ => -ω') ?_ ?_ ?_ ?_).symm
      · intro ω' hmem
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
        exact (hneg_mod3 ω' hmem).1
      · intro a _ c _ h; exact neg_inj.mp h
      · intro y hy
        refine ⟨-y, ?_, neg_neg y⟩
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact (hneg_mod3 y hy).1
      · intro ω' _; rw [hW ω']
    have h2S : 2 * ∑ ω' ∈ U, phaseBlindMarkovKernel v_min p b ω' ω * W ω' =
        (1 / ((3 ^ b : ℕ) : ℝ)) * ∑ ω' ∈ U, W ω' := by
      calc 2 * ∑ ω' ∈ U, phaseBlindMarkovKernel v_min p b ω' ω * W ω'
          = ∑ ω' ∈ U, phaseBlindMarkovKernel v_min p b ω' ω * W ω' +
            ∑ ω' ∈ U, phaseBlindMarkovKernel v_min p b (-ω') ω * W ω' := by rw [← hneg_sum]; ring
        _ = ∑ ω' ∈ U, (phaseBlindMarkovKernel v_min p b ω' ω +
              phaseBlindMarkovKernel v_min p b (-ω') ω) * W ω' := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun ω' _ => by ring
        _ = ∑ ω' ∈ U, (1 / ((3 ^ b : ℕ) : ℝ)) * W ω' :=
            Finset.sum_congr rfl fun ω' hmem => by rw [hpair ω' hmem]
        _ = (1 / ((3 ^ b : ℕ) : ℝ)) * ∑ ω' ∈ U, W ω' := (Finset.mul_sum _ _ _).symm
    have hfinal : ∑ ω' ∈ U, phaseBlindMarkovKernel v_min p b ω' ω * W ω' =
        (1 / (2 * ((3 ^ b : ℕ) : ℝ))) * ∑ ω' ∈ U, W ω' := by
      have : (1 / (2 * ((3 ^ b : ℕ) : ℝ))) = (1 / 2) * (1 / ((3 ^ b : ℕ) : ℝ)) := by ring
      rw [this]; linarith
    exact hfinal
  -- Card of units(b+1) = 2 * 3^b!
  have hcard_units : ((Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0)).card =
      2 * 3 ^ b := by
    have hpart : ((Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 = 0)).card +
        ((Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0)).card =
        (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext ω'; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hdiv3 : ((Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 = 0)).card = 3 ^ b := by
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      refine Finset.card_bij (fun (ω' : ZMod (3 ^ (b + 1))) _ => ((ω'.val / 3 : ℕ) : ZMod (3 ^ b))) ?_ ?_ ?_ |>.trans (by rw [Finset.card_univ, ZMod.card])
      · intro _ _; exact Finset.mem_univ _
      · intro a ha c hc heq
        have ha0 : a.val % 3 = 0 := (Finset.mem_filter.mp ha).2
        have hc0 : c.val % 3 = 0 := (Finset.mem_filter.mp hc).2
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := a.val_lt; omega),
          ZMod.val_natCast, Nat.mod_eq_of_lt (by have := c.val_lt; omega)] at hv
        exact ZMod.val_injective _ (by omega)
      · intro y _
        have hlt3y : 3 * y.val < 3 ^ (b + 1) := by have := y.val_lt; omega
        refine ⟨((3 * y.val : ℕ) : ZMod (3 ^ (b + 1))), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt3y]; omega
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt3y]
          have : 3 * y.val / 3 = y.val := by omega
          rw [this, ZMod.natCast_zmod_val]
    have htot : (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).card = 3 ^ (b + 1) := by
      rw [Finset.card_univ, ZMod.card]
    have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
    simp only [ne_eq] at hpart ⊢; omega
  refine ⟨hQ_exact, ?_, hsymm, ?_⟩
  · have h1 := hsymm (fun _ => 1) (fun _ => rfl)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, hcard_units] at h1
    rw [h1]; push_cast; field_simp [h3b_pos.ne']
  · dsimp only
    let Wcone : ZMod (3 ^ (b + 1)) → ℝ := fun ω' =>
      if (1 - p) ^ 2 < Real.cos (2 * Real.pi * (ω'.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) then 1 else 0
    have hWcone_symm : ∀ ω' : ZMod (3 ^ (b + 1)), Wcone (-ω') = Wcone ω' := by
      intro ω'; dsimp only [Wcone]
      have hcos_eq : Real.cos (2 * Real.pi * ((-ω').val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) =
          Real.cos (2 * Real.pi * (ω'.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) := by
        by_cases hz : ω' = 0
        · rw [hz, neg_zero]
        · have hpos : 0 < ω'.val := Nat.pos_of_ne_zero fun h0 => hz (ZMod.val_injective _ (by rw [h0, ZMod.val_zero]))
          have hlt : ω'.val < 3 ^ (b + 1) := ω'.val_lt
          have hsum : (-ω').val + ω'.val = 3 ^ (b + 1) := by
            have h0 : (-ω' + ω').val = 0 := by rw [neg_add_cancel, ZMod.val_zero]
            have hc : -ω' + ω' = (((-ω').val + ω'.val : ℕ) : ZMod (3 ^ (b + 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast] at h0
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
            have hlt2 : (-ω').val + ω'.val < 2 * 3 ^ (b + 1) := by have := (-ω').val_lt; omega
            have hk1 : k = 1 := by
              rcases k with _ | _ | k'
              · omega
              · rfl
              · have : 2 * 3 ^ (b + 1) ≤ (k' + 2) * 3 ^ (b + 1) := by nlinarith
                linarith [show 3 ^ (b + 1) * (k' + 2) = (k' + 2) * 3 ^ (b + 1) by ring]
            rw [hk1, mul_one] at hk; omega
          have h3p_ne : ((3 ^ (b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
          have hang : 2 * Real.pi * ((-ω').val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ) =
              2 * Real.pi - 2 * Real.pi * (ω'.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ) := by
            have hcast : ((-ω').val : ℝ) = ((3 ^ (b + 1) : ℕ) : ℝ) - (ω'.val : ℝ) := by
              have h := congrArg (fun n : ℕ => (n : ℝ)) hsum; rw [Nat.cast_add] at h; linarith
            rw [hcast]; field_simp [h3p_ne]
          rw [hang, Real.cos_two_pi_sub]
      rw [hcos_eq]
    have hsc := hsymm Wcone hWcone_symm
    have hlhs :
        ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter
            (fun ω' => ω'.val % 3 ≠ 0 ∧ (1 - p) ^ 2 < Real.cos (2 * Real.pi * (ω'.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))),
          phaseBlindMarkovKernel v_min p b ω' ω =
        ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0),
          phaseBlindMarkovKernel v_min p b ω' ω * Wcone ω' := by
      rw [← Finset.filter_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ω' _ => by dsimp only [Wcone]; split_ifs <;> ring
    have hrhs :
        ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0), Wcone ω' =
        (((Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter
            (fun ω' => ω'.val % 3 ≠ 0 ∧ (1 - p) ^ 2 < Real.cos (2 * Real.pi * (ω'.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)))).card : ℝ) := by
      symm
      rw [← Finset.filter_filter, Finset.card_eq_sum_ones, Nat.cast_sum,
        Nat.cast_one, Finset.sum_filter]
    rw [hlhs, hsc, hrhs]; ring

-- ============================================================================
-- §4. `[JE1C]` EXACT `1`-STEP PHYSICAL-SPACE `T_4`-PAIRING IDENTITIES &
--     WAVE 8 MASTER CAPSTONE
-- ============================================================================

/-- **EXACT `1`-STEP PHYSICAL-SPACE `T_4`-PAIRING IDENTITIES (`[JE1C]`, ALL `m : ℕ`, ALL `u : ZMod (3^m)`)**:
For EVERY `m : ℕ` and EVERY `u : ZMod (3^m)`, inside `ZMod (3^(m+1))`:
1. **`TRUE` (`V ≥ 1`)**: `T_4((3u + 1) · 2^{-2}) = (3(2u + 1) + 1) · 2^{-1}`,
2. **`SHIFT` (`V ≥ 0`)**: `T_4(3u + 1) = (3(8u + 3) + 1) · 2^{-1}`,
3. **`V ≥ 2`**: `T_4((3u + 1) · 2^{-2}) = (3(8u + 5) + 1) · 2^{-3}`! -/
theorem exact_one_step_physical_space_tFour_pairings (m : ℕ) (u : ZMod (3 ^ m)) :
    let inv2 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1)
    let x : ZMod (3 ^ (m + 1)) := ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))
    (4 * (x * inv2 ^ 2) + 1 = ((3 * (2 * u.val + 1) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2) ∧
    (4 * x + 1 = ((3 * (8 * u.val + 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2) ∧
    (4 * (x * inv2 ^ 2) + 1 = ((3 * (8 * u.val + 5) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2 ^ 3) := by
  dsimp only
  set inv2 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1)
  have h2i : (2 : ZMod (3 ^ (m + 1))) * inv2 = 1 := two_mul_inv2ModThreePow (m + 1)
  have h4i2 : (4 : ZMod (3 ^ (m + 1))) * inv2 ^ 2 = 1 := by
    calc (4 : ZMod (3 ^ (m + 1))) * inv2 ^ 2 = (2 * inv2) ^ 2 := by ring
      _ = 1 := by rw [h2i, one_pow]
  have h8i3 : (8 : ZMod (3 ^ (m + 1))) * inv2 ^ 3 = 1 := by
    calc (8 : ZMod (3 ^ (m + 1))) * inv2 ^ 3 = (2 * inv2) ^ 3 := by ring
      _ = 1 := by rw [h2i, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · have hmul : (2 : ZMod (3 ^ (m + 1))) * (4 * (((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2 ^ 2) + 1) =
        2 * (((3 * (2 * u.val + 1) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2) := by
      have hL : 2 * (4 * (((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2 ^ 2) + 1) =
          2 * (((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) * (4 * inv2 ^ 2) + 1) := by ring
      have hR : 2 * (((3 * (2 * u.val + 1) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2) =
          ((3 * (2 * u.val + 1) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * (2 * inv2) := by ring
      rw [hL, h4i2, mul_one, hR, h2i, mul_one]; push_cast; ring
    have h := congrArg (inv2 * ·) hmul
    rw [← mul_assoc inv2 2, ← mul_assoc inv2 2, mul_comm inv2 2, h2i, one_mul, one_mul] at h; exact h
  · have hmul : (2 : ZMod (3 ^ (m + 1))) * (4 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) + 1) =
        2 * (((3 * (8 * u.val + 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2) := by
      have hR : 2 * (((3 * (8 * u.val + 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2) =
          ((3 * (8 * u.val + 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * (2 * inv2) := by ring
      rw [hR, h2i, mul_one]; push_cast; ring
    have h := congrArg (inv2 * ·) hmul
    rw [← mul_assoc inv2 2, ← mul_assoc inv2 2, mul_comm inv2 2, h2i, one_mul, one_mul] at h; exact h
  · have hmul : (8 : ZMod (3 ^ (m + 1))) * (4 * (((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2 ^ 2) + 1) =
        8 * (((3 * (8 * u.val + 5) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2 ^ 3) := by
      have hL : 8 * (4 * (((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2 ^ 2) + 1) =
          8 * (((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) * (4 * inv2 ^ 2) + 1) := by ring
      have hR : 8 * (((3 * (8 * u.val + 5) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2 ^ 3) =
          ((3 * (8 * u.val + 5) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * (8 * inv2 ^ 3) := by ring
      rw [hL, h4i2, mul_one, hR, h8i3, mul_one]; push_cast; ring
    have h := congrArg (inv2 ^ 3 * ·) hmul
    rw [← mul_assoc (inv2 ^ 3) 8, ← mul_assoc (inv2 ^ 3) 8, mul_comm (inv2 ^ 3) 8, h8i3, one_mul, one_mul] at h; exact h

/-- **PHASE 25 PILLAR 1 WAVE 8 MASTER CAPSTONE (`[JD1A–B]` + `[JE1A]` + `[JE1C]`)**:
Unifies all four Wave 8 deep Wall-1 theorems:
1. Exact `3`-fiber slice identity `K_p^{(3)}(θ) = (1/3)(K_p(θ) + K_p(θ + 2π/3) + K_p(θ + 4π/3))`,
   exact rational evaluations `K_{1/4}^{(3)}(0) = 14475/23569`, `K_{1/2}^{(3)}(0) = 65/63`,
   universal `97.27%` subcritical contraction `∀ p ∈ (0, 48635/100000], K_p^{(3)}(0) < 1`, AND
   pure-shell `Diag3 + Cross` cross-necessity;
2. Exact `2`-line conjugation `P_p^{(v_min + 2)} = P_p^{(v_min)} ∘ T_4` AND **Barrier #11A** exact
   `1`-step AND `2`-step pure-shell singular-value isometry (`V ≥ 2` vs `SHIFT`);
3. ALL-`b ≥ 1` Exact Block-Hadamard Flatness (`|U_0|^2 = 3^{b+1} · 1_{ω' ≡ ω}`, `|U_1|^2 = 3^{b+1} · 1_{ω' ≡ -ω}`),
   exact `T_4`-Fourier transfer matrix formula, Exact Two-Value Modulus Theorem, AND **Barrier #10**
   exact `1`-step incoherent collapse onto uniform cone-hitting probability `|cone| / (2 · 3^b)`;
4. Exact `1`-step physical-space `T_4`-pairing laws (`TRUE` `2u+1`, `SHIFT` `8u+3`, `V ≥ 2` `8u+5`)! -/
theorem wall_one_three_fiber_slice_two_step_conjugation_block_hadamard_and_two_step_isometry_master :
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ θ : ℝ,
      threeFiberSliceKernel p θ =
        (1 / 3 : ℝ) * (tFourParsevalKernel p θ +
          tFourParsevalKernel p (θ + 2 * Real.pi / 3) +
          tFourParsevalKernel p (θ + 4 * Real.pi / 3))) ∧
    (∀ {p : ℝ}, 0 < p → p ≤ 48635 / 100000 → ∀ b : ℕ,
      threeFiberSliceKernel p 0 < 1 ∧
      diag3ShellTerm false p b < shellL2P p b ∧
      diag3ShellTerm true p b < shiftedShellL2P p b ∧
      (shellL2P p b ≤ shellL2P p (b + 1) → 0 < crossShellTerm false p b) ∧
      (shiftedShellL2P p b ≤ shiftedShellL2P p (b + 1) → 0 < crossShellTerm true p b)) ∧
    (∀ (v_min : ℕ) (p : ℝ) (m : ℕ) (g : ZMod (3 ^ m) → ℝ),
      vMinMarkovOpP (v_min + 2) p m g = vMinMarkovOpP v_min p m (tFourPullback m g)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ (v_min m : ℕ) (g : ZMod (3 ^ m) → ℝ),
      ∑ x : ZMod (3 ^ (m + 2)),
        (vMinMarkovOpP (v_min + 2) p (m + 1) (vMinMarkovOpP (v_min + 2) p m g) x) ^ 2 =
      ∑ x : ZMod (3 ^ (m + 2)),
        (vMinMarkovOpP v_min p (m + 1) (vMinMarkovOpP v_min p m (tFourPullback m g)) x) ^ 2) ∧
    (∀ (b : ℕ), 1 ≤ b → ∀ (ω' : ZMod (3 ^ (b + 1))), ω'.val % 3 ≠ 0 →
      ∀ (ω : ZMod (3 ^ b)), ω.val % 3 ≠ 0 →
        ‖blockHadamardU0 b ω' ω‖ ^ 2 =
          (if ω'.val % 3 = ω.val % 3 then ((3 ^ (b + 1) : ℕ) : ℝ) else 0) ∧
        ‖blockHadamardU1 b ω' ω‖ ^ 2 =
          (if ω'.val % 3 ≠ ω.val % 3 then ((3 ^ (b + 1) : ℕ) : ℝ) else 0)) ∧
    (∀ (b : ℕ), 1 ≤ b → ∀ {p : ℝ}, 0 < p → p < 1 → ∀ (v_min : ℕ) (ω : ZMod (3 ^ b)),
      ω.val % 3 ≠ 0 → ∀ (W : ZMod (3 ^ (b + 1)) → ℝ), (∀ ω', W (-ω') = W ω') →
        ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0),
          phaseBlindMarkovKernel v_min p b ω' ω * W ω' =
        (1 / (2 * ((3 ^ b : ℕ) : ℝ))) *
          ∑ ω' ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun ω' => ω'.val % 3 ≠ 0), W ω') ∧
    (∀ (m : ℕ) (u : ZMod (3 ^ m)),
      let inv2 : ZMod (3 ^ (m + 1)) := inv2ModThreePow (m + 1)
      let x : ZMod (3 ^ (m + 1)) := ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))
      (4 * (x * inv2 ^ 2) + 1 = ((3 * (2 * u.val + 1) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2) ∧
      (4 * x + 1 = ((3 * (8 * u.val + 3) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2) ∧
      (4 * (x * inv2 ^ 2) + 1 = ((3 * (8 * u.val + 5) + 1 : ℕ) : ZMod (3 ^ (m + 1))) * inv2 ^ 3)) := by
  refine ⟨fun hp0 hp1 θ => threeFiberSliceKernel_eq_three_point_avg hp0 hp1 θ,
    fun {p} hp0 hp_le b => ?_,
    vMinMarkovOpP_add_two_eq_comp_tFour,
    fun hp0 hp1 v_min m g => (barrier_eleven_a_one_and_two_step_pure_shell_isometry hp0 hp1).2.1 v_min m g,
    fun b hb ω' hω' ω hω => blockHadamardU0_and_U1_norm_sq_exact b hb ω' hω' ω hω,
    fun b hb {p} hp0 hp1 v_min ω hω W hW =>
      (two_value_modulus_theorem_and_barrier_ten_incoherent_collapse b hb hp0 hp1 v_min ω hω).2.2.1 W hW,
    exact_one_step_physical_space_tFour_pairings⟩
  have hp1 : p < 1 := by linarith
  have hlt1 := threeFiberSliceKernel_bounds_and_97pct_subcritical_contraction.2.2.2.1 hp0 hp_le
  have hcross := (pure_shell_diag3_plus_cross_decomposition hp0 hp1 b).2.2 hp_le
  exact ⟨hlt1, hcross.1, hcross.2.1, hcross.2.2.1, hcross.2.2.2⟩

end WallOneThreeFiberSliceContractionTwoStepConjugationBlockHadamardAndTwoStepIsometry
end

