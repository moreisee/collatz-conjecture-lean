module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Collatz.WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 13 — Exact Universal `×2`-Dirichlet Energy Identity (`[JR1A]`), Exact Multiplicative-Character Parseval & `4^m`-Affine Poisson Autocorrelation Master Law (`[JS1]`), Exact `3`-Adic Jacobi–Hadamard Flatness & Isometric Polar Decomposition `T_N(p) = U_N(p) D_N(p)`, & Unconditional Pure-Shell `L^2 → L^∞` Flatness Bound (`[JT1A]` + `[JU1A]`)

Pure deep Wall-1 `3`-adic harmonic analysis, spectral operator theory, and exact `L^2 → L^∞`
flatness theory (ZERO prime tables, ZERO `4ℤ` witness ladders, 100% standalone on `HEAD`):

1. **§1 (`[JR1A]`) Exact Universal `×2`-Dirichlet Energy Identity (`ALL v_min, ALL p ∈ (0, 1), ALL m, ANY f`)**:
   - Proves the `2`-line pointwise `×2`-shift cancellation
     `P_p f(x) - (1 - p) P_p f(2 x) = p F_0(x)` (`vMinMarkovOpP_two_shift_cancellation`),
   - Proves the **Exact Universal `×2`-Dirichlet Energy Identity** (`exact_universal_dirichlet2_energy_identity`):
     * For ANY `f : ZMod (3^m) → ℝ`: `‖P_p f‖_2^2 + ((1 - p) / p^2) · Dir_2(P_p f) = 3 · ‖f‖_2^2`,
     * Exact `vMinSyrL2P` and pure-shell `vMinShellL2P` identities for ALL `v_min, p ∈ (0, 1), b`,
     * Exact critical `p = 1/2` `R_2 = 1` contraction equivalences:
       `sh(b + 1) + 2 Dir_2(δ_{b+1}) = 3 sh(b)`,
       `5 sh(b + 1) - 4 ⟨δ_{b+1}, δ_{b+1}(2·)⟩ = 3 sh(b)`, and
       `sh(b + 1) ≤ sh(b) ↔ sh(b + 1) ≤ Dir_2(δ_{b+1}) ↔ 2 ⟨δ_{b+1}, δ_{b+1}(2·)⟩ ≤ sh(b + 1)`.

2. **§2 (`[JS1]`) Exact Multiplicative-Character Pure-Shell Parseval, Two-Sided Spectral Sandwich, & `4^m`-Affine Poisson Autocorrelation Master Law (`ALL v_min, ALL p ∈ (0, 1), ALL b`)**:
   - Defines `vMinPureShellCoeff v_min p b j = dft3 (b + 1) (tFourVec (b + 1) δ_b) j` and
     `vMinShellDisplacedCorr v_min p b d = 3^(b+1) ∑_u δ_b(u) δ_b(T_4^d u)`.
   - Proves (`exact_multiplicative_character_parseval_and_poisson_autocorrelation`):
     * `3 ∣ j → vMinPureShellCoeff v_min p b j = 0`,
     * `∑_{3 ∤ j} ‖c_b(j)‖^2 = vMinShellL2P v_min p b`,
     * `∑_{3 ∤ j} ‖c_b(j)‖^2 · tFourParsevalKernel p (2π j / 3^(b+1)) = vMinShellL2P v_min p (b + 1)`,
     * Two-sided spectral sandwich `(3 p^2 / (1 + (1 - p)^2)) sh(b) ≤ sh(b + 1) ≤ (3 (1 + (1 - p)^2) / (2 - p)^2) sh(b)`,
     * Exact `4^m`-affine Poisson autocorrelation master law (`HasSum` & `tsum`):
       `HasSum (fun d => 2 Λ(3, p) (1 - p)^{2(d+1)} E[δ_b(u) δ_b(T_4^{d+1} u)]) (sh(b + 1) - Λ(3, p) sh(b))`,
     * Critical `p = 1/2` exact telescoping shell-growth law:
       `sh(b + 1) - sh(b) = ∑' d, 2 · (1/4)^(d+1) · E[δ_b(u) δ_b(T_4^{d+1} u)]`.

3. **§3 (`[JT1A]` + `[JU1A]`) Exact `3`-Adic Stationary-Phase Parity Law, Flat Jacobi–Hadamard Modulus, Isometric Polar Decomposition `T_b(p) = U_b(p) D_b(p)`, & Unconditional Pure-Shell `L^2 → L^∞` Flatness Bound (`ALL v_min, ALL p ∈ (0, 1), ALL b`)**:
   - Constructs the exact `3`-adic discrete-log map `threeAdicDlog4 b : ZMod (2 · 3^(b+1)) → ZMod (3^(b+2))`
     satisfying `4^{u(t)} = 3 · 2^t + 1` in `ZMod (3^(b+3))`, the `3`-adic Jacobi–Hadamard matrix
     `jacobiHadamardEntry b k r`, the pure-shell transfer matrix `pureShellTransferEntry v_min p b k j`,
     and its polar isometry `polarIsometryEntry v_min p b k j`.
   - **`three_adic_stationary_phase_parity_and_zero_leakage`**:
     * Exact `3`-adic shift congruence `u(t + 2 · 3^b) = u(t) + (2^t % 3) · 3^(b+1)`,
     * Exact zero leakage in BOTH directions (`J(3 ∣ k, 3 ∤ r) = 0` & `J(3 ∤ k, 3 ∣ r) = 0`),
     * Exact stationary-phase parity sign law `J(k, r + 3^(b+1)) = (if k % 3 = r % 3 then 1 else -1) · J(k, r)`.
   - **`three_adic_jacobi_hadamard_flatness_and_polar_decomposition`**:
     * **Exact Flat `3`-Adic Jacobi–Hadamard Modulus**: `‖J(k, r)‖^2 = 1 / (4 · 3^b)` for ALL `b : ℕ`, `3 ∤ k`, `3 ∤ r`
       (proved unconditionally via exact `3`-adic LTE second-difference cancellation!),
     * **Exact Gram Identity**: `(J^{pp})^* J^{pp} = (3 / 2) I`,
     * **Exact Pure-Shell Evolution**: `c_{b+1}(k) = ∑_{3 ∤ j} T_b(p)_{k, j} · c_b(j)` for ALL `v_min, p ∈ (0, 1), b, k`,
     * **Exact Isometric Polar Decomposition `T_b(p) = U_b(p) D_b(p)`**: `U_b^* U_b = I` AND exact two-value
       quasi-Hadamard modulus `‖U_b(k, j)‖^2 = 3^{-(b+1)} · (if (k % 3 = j % 3 ↔ v_min % 2 = 0) then 1/(1+r^2) else r^2/(1+r^2)) < 3^{-(b+1)}`.
   - **`unconditional_pure_shell_l2_to_linf_flatness_bound`**:
     * Exact closed-form `‖T_b(p)_{k, j}‖^2`,
     * **Exact constant row `L^2` norm squared** (independent of BOTH `k` and `v_min`!):
       `∑_{3 ∤ j} ‖T_b(p)_{k, j}‖^2 = (p / (2 - p)) · (1 - (1 - p)^{4 · 3^b}) / (1 + (1 - p)^{2 · 3^b} + (1 - p)^{4 · 3^b}) < p / (2 - p)`,
     * **UNCONDITIONAL `L^2 → L^∞` FLATNESS BOUND (bypassing Barrier #17!)**:
       `∀ v_min, p ∈ (0, 1), b, k : ZMod (3^(b+2))`,
       `‖vMinPureShellCoeff v_min p (b + 1) k‖ ≤ √(p / (2 - p)) · √(vMinShellL2P v_min p b)`
       (and at critical Collatz `p = 1/2`, `‖c_{n+2}(k)‖ ≤ (1 / √3) · √(shellL2 n)`!).
-/

namespace WallOneTwoDirichletMultiplicativeParsevalThreeAdicJacobiHadamardPolarAndUnconditionalL2ToLinf

open scoped BigOperators
open Filter Topology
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
open WallOnePositiveDisplacedCollisionDualAffineWalkTwoAdicTrapAndBellmanBarrier
open WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen

-- ============================================================================
-- §1. `[JR1A]` EXACT UNIVERSAL `×2`-DIRICHLET ENERGY IDENTITY
-- ============================================================================

/-- `×2`-Dirichlet energy `Dir_2(f) = 3^m ∑_{x ∈ ZMod (3^m)} (f(x) - f(2 x))^2`. -/
noncomputable def dirichlet2Energy (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ℝ :=
  ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (f x - f (2 * x)) ^ 2

/-- `×2`-autocorrelation inner product `⟨f, f(2 ·)⟩ = 3^m ∑_{x ∈ ZMod (3^m)} f(x) · f(2 x)`. -/
noncomputable def inner2ThreePow (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ℝ :=
  ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), f x * f (2 * x)

private theorem two_pow_two_mul_three_pow_w13 (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have h := two_pow_three_pow_eq_neg_one m
  calc (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h]
    _ = 1 := by norm_num

private theorem zmod_mul_two_pow_bijective_w13 (m k : ℕ) :
    Function.Bijective (fun x : ZMod (3 ^ m) => (2 : ZMod (3 ^ m)) ^ k * x) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => (inv2ModThreePow m) ^ k * y, ?_, ?_⟩
  · intro x; dsimp only
    have h : (inv2ModThreePow m) ^ k * (2 : ZMod (3 ^ m)) ^ k = 1 := by
      rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
    rw [← mul_assoc, h, one_mul]
  · intro y; dsimp only
    have h : (2 : ZMod (3 ^ m)) ^ k * (inv2ModThreePow m) ^ k = 1 := by
      rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
    rw [← mul_assoc, h, one_mul]

private theorem sum_mod3_eq_one_div3_w13 (m : ℕ) (g : ZMod (3 ^ m) → ℝ) :
    ∑ y : ZMod (3 ^ (m + 1)), (if y.val % 3 = 1 then g ((y.val / 3 : ℕ) : ZMod (3 ^ m)) else 0) =
      ∑ u : ZMod (3 ^ m), g u := by
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij (fun y => ((y.val / 3 : ℕ) : ZMod (3 ^ m))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro y₁ hy₁ y₂ hy₂ hEq
    have hm1 : y₁.val % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₁)).2
    have hm2 : y₂.val % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy₂)).2
    have hlt1 : y₁.val / 3 < 3 ^ m := Nat.div_lt_of_lt_mul (by rw [← h3p]; exact y₁.val_lt)
    have hlt2 : y₂.val / 3 < 3 ^ m := Nat.div_lt_of_lt_mul (by rw [← h3p]; exact y₂.val_lt)
    have hv := congrArg ZMod.val hEq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    exact ZMod.val_injective _ (by omega)
  · intro u _
    let y : ZMod (3 ^ (m + 1)) := ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))
    have hlt : 3 * u.val + 1 < 3 ^ (m + 1) := by have hu := u.val_lt; omega
    have hyv : y.val = 3 * u.val + 1 := by dsimp only [y]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    refine ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), ?_⟩
    dsimp only; rw [hyv, show (3 * u.val + 1) / 3 = u.val by omega, ZMod.natCast_zmod_val]
  · intro _ _; rfl

/-- **POINTWISE `×2`-SHIFT CANCELLATION IDENTITY (`[JR1A]`, ALL `v_min, m : ℕ`, ALL `p ∈ (0, 1)`, ANY `f`)**:
`P_p f(x) - (1 - p) P_p f(2 x) = p · F_0(x)`! -/
theorem vMinMarkovOpP_two_shift_cancellation (v_min m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ZMod (3 ^ m) → ℝ) (x : ZMod (3 ^ (m + 1))) :
    vMinMarkovOpP v_min p m f x - (1 - p) * vMinMarkovOpP v_min p m f (2 * x) =
      p * (if ((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val % 3 = 1 then
          f (((((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0) := by
  let T := 2 * 3 ^ m
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hden_pos : 0 < 1 - (1 - p) ^ T := by
    linarith [pow_lt_one₀ hr0.le hr1 (by positivity : T ≠ 0)]
  have h2T : (2 : ZMod (3 ^ (m + 1))) ^ T = 1 := two_pow_two_mul_three_pow_w13 m
  let g : ℕ → ℝ := fun j =>
    if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val % 3 = 1 then
      f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ m)))
    else 0
  have hgT : g T = g 0 := by
    dsimp only [g]
    have hpow : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + T) = (2 : ZMod (3 ^ (m + 1))) ^ (v_min + 0) := by
      rw [pow_add (2 : ZMod (3 ^ (m + 1))), h2T, add_zero, mul_one]
    rw [hpow]
  have hg0 : g 0 = if ((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val % 3 = 1 then
      f (((((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val / 3 : ℕ) : ZMod (3 ^ m))) else 0 := by
    dsimp only [g]; rw [add_zero]
  have hshift :
      vMinMarkovOpP v_min p m f (2 * x) =
        ((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1) := by
    unfold vMinMarkovOpP; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    have hpow : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * (2 * x) =
        (2 : ZMod (3 ^ (m + 1))) ^ (v_min + (j + 1)) * x := by
      rw [show v_min + (j + 1) = (v_min + j) + 1 by omega, pow_succ (2 : ZMod (3 ^ (m + 1)))]; ring
    rw [hpow]
  have hbase :
      vMinMarkovOpP v_min p m f x =
        ((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j := rfl
  have hsum_id :
      (∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j) -
        (1 - p) * (∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1)) =
      (1 - (1 - p) ^ T) * (p * g 0) := by
    have hmul : (1 - p) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1) =
        ∑ j ∈ Finset.range T, p * (1 - p) ^ (j + 1) * g (j + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hmul]
    have hpeel1 := Finset.sum_range_succ (fun j => p * (1 - p) ^ j * g j) T
    have hpeel2 := Finset.sum_range_succ' (fun j => p * (1 - p) ^ j * g j) T
    rw [hgT] at hpeel1; rw [pow_zero, mul_one] at hpeel2; linarith
  rw [hbase, hshift, ← hg0]
  have hcomb : ((1 - (1 - p) ^ T)⁻¹) * (∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j) -
      (1 - p) * (((1 - (1 - p) ^ T)⁻¹) * ∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1)) =
      ((1 - (1 - p) ^ T)⁻¹) *
        ((∑ j ∈ Finset.range T, p * (1 - p) ^ j * g j) -
          (1 - p) * (∑ j ∈ Finset.range T, p * (1 - p) ^ j * g (j + 1))) := by ring
  rw [hcomb, hsum_id, inv_mul_cancel_left₀ hden_pos.ne']

private theorem dirichlet2Energy_eq_two_norm_sub_two_inner (m : ℕ) (g : ZMod (3 ^ m) → ℝ) :
    dirichlet2Energy m g =
      2 * (((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), (g x) ^ 2) - 2 * inner2ThreePow m g := by
  unfold dirichlet2Energy inner2ThreePow
  have hshift_sq : ∑ x : ZMod (3 ^ m), (g (2 * x)) ^ 2 = ∑ x : ZMod (3 ^ m), (g x) ^ 2 := by
    have hbij := zmod_mul_two_pow_bijective_w13 m 1
    exact Fintype.sum_bijective _ hbij _ (fun y => (g y) ^ 2) fun x => by rw [pow_one]
  have hexp : ∑ x : ZMod (3 ^ m), (g x - g (2 * x)) ^ 2 =
      (∑ x : ZMod (3 ^ m), (g x) ^ 2) + (∑ x : ZMod (3 ^ m), (g (2 * x)) ^ 2) -
        2 * ∑ x : ZMod (3 ^ m), g x * g (2 * x) := by
    have hterm : ∀ x : ZMod (3 ^ m), (g x - g (2 * x)) ^ 2 =
        ((g x) ^ 2 + (g (2 * x)) ^ 2) - 2 * (g x * g (2 * x)) := fun x => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hshift_sq]; ring

private theorem zmod_castHom_val_w13 {M N : ℕ} [NeZero M] (h : N ∣ M) (x : ZMod M) :
    ZMod.castHom h (ZMod N) x = ((x.val : ℕ) : ZMod N) := by
  have hx : ((x.val : ℕ) : ZMod M) = x := ZMod.natCast_zmod_val x
  conv_lhs => rw [← hx]
  rw [map_natCast]

private theorem mul_three_pow_mod_succ_w13 (m n : ℕ) :
    (3 ^ m * n) % 3 ^ (m + 1) = 3 ^ m * (n % 3) := by
  rw [pow_succ 3 m, Nat.mul_mod_mul_left]

private theorem two_pow_mod_three_w13 (n : ℕ) :
    2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ihn =>
      rw [pow_succ, Nat.mul_mod, ihn]
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp only [h, h1, ↓reduceIte]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp only [h, h1, ↓reduceIte]

private theorem vMinMarkovOpP_lift3_comm_w13 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ) (μ : ZMod (3 ^ b) → ℝ) :
    vMinMarkovOpP v_min p (b + 1) (lift3 b μ) = lift3 (b + 1) (vMinMarkovOpP v_min p b μ) := by
  let u : ZMod (3 ^ (b + 2)) → ℝ := vMinMarkovOpP v_min p (b + 1) (lift3 b μ)
  let v : ZMod (3 ^ (b + 2)) → ℝ := lift3 (b + 1) (vMinMarkovOpP v_min p b μ)
  have hstep : ∀ x : ZMod (3 ^ (b + 2)), u x - v x = (1 - p) * (u (2 * x) - v (2 * x)) := by
    intro x
    have hu := vMinMarkovOpP_two_shift_cancellation v_min (b + 1) hp0 hp1 (lift3 b μ) x
    have hv0 := vMinMarkovOpP_two_shift_cancellation v_min b hp0 hp1 μ ((x.val : ℕ) : ZMod (3 ^ (b + 1)))
    have h2x : (((2 * x).val : ℕ) : ZMod (3 ^ (b + 1))) = 2 * ((x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
      have hdvd := Nat.pow_dvd_pow 3 (Nat.le_succ (b + 1))
      rw [← zmod_castHom_val_w13 hdvd (2 * x), map_mul, map_ofNat, zmod_castHom_val_w13 hdvd x]
    have hv : v x - (1 - p) * v (2 * x) =
        (1 / 3 : ℝ) * (p * (if ((2 : ZMod (3 ^ (b + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (b + 1)))).val % 3 = 1 then
            μ (((((2 : ZMod (3 ^ (b + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (b + 1)))).val / 3 : ℕ) : ZMod (3 ^ b)))
          else 0)) := by
      dsimp only [v]; unfold lift3; rw [h2x]; linarith
    set w : ZMod (3 ^ (b + 2)) := (2 : ZMod (3 ^ (b + 2))) ^ v_min * x
    have hw_proj : ((w.val : ℕ) : ZMod (3 ^ (b + 1))) =
        (2 : ZMod (3 ^ (b + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
      have hdvd := Nat.pow_dvd_pow 3 (Nat.le_succ (b + 1))
      rw [← zmod_castHom_val_w13 hdvd w]
      dsimp only [w]; rw [map_mul, map_pow, map_ofNat, zmod_castHom_val_w13 hdvd x]
    have h3p1 : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
    have hw_mod : ((2 : ZMod (3 ^ (b + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (b + 1)))).val % 3 = w.val % 3 := by
      rw [← hw_proj, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [h3p1]; exact dvd_mul_right 3 _)]
    have hw_div : ((((((2 : ZMod (3 ^ (b + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (b + 1)))).val / 3 : ℕ) :
          ZMod (3 ^ b)))) =
        ((((((w.val / 3 : ℕ) : ZMod (3 ^ (b + 1)))).val : ℕ) : ZMod (3 ^ b))) := by
      rw [← hw_proj, ZMod.val_natCast, ZMod.val_natCast]
      apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]
      have hdiv_mod : (w.val % 3 ^ (b + 1)) / 3 = (w.val / 3) % 3 ^ b := by
        rw [h3p1, mul_comm 3, Nat.mod_mul_left_div_self]
      have hmod_lt : (w.val / 3) % 3 ^ b < 3 ^ b := Nat.mod_lt _ (by positivity)
      have hmod_lt1 : w.val / 3 < 3 ^ (b + 1) := by
        have hlt := w.val_lt; have h3p2 : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1); omega
      rw [hdiv_mod, Nat.mod_eq_of_lt hmod_lt, Nat.mod_eq_of_lt hmod_lt1]
    have hrhs_eq : (1 / 3 : ℝ) * (p * (if ((2 : ZMod (3 ^ (b + 1))) ^ v_min *
            ((x.val : ℕ) : ZMod (3 ^ (b + 1)))).val % 3 = 1 then
          μ (((((2 : ZMod (3 ^ (b + 1))) ^ v_min * ((x.val : ℕ) : ZMod (3 ^ (b + 1)))).val / 3 : ℕ) : ZMod (3 ^ b)))
        else 0)) =
        p * (if w.val % 3 = 1 then lift3 b μ ((w.val / 3 : ℕ) : ZMod (3 ^ (b + 1))) else 0) := by
      rw [hw_mod, hw_div]; unfold lift3; split_ifs <;> ring
    change u x - (1 - p) * u (2 * x) = p * (if w.val % 3 = 1 then lift3 b μ ((w.val / 3 : ℕ) : ZMod (3 ^ (b + 1))) else 0) at hu
    linarith [hu, hv, hrhs_eq]
  funext x
  have hpow : ∀ n z, u z - v z = (1 - p) ^ n * (u ((2 : ZMod (3 ^ (b + 2))) ^ n * z) - v ((2 : ZMod (3 ^ (b + 2))) ^ n * z)) := by
    intro n; induction n with
    | zero => intro z; simp
    | succ n ihn =>
        intro z; rw [hstep z, ihn (2 * z), pow_succ' (1 - p) n]
        have h2n : (2 : ZMod (3 ^ (b + 2))) ^ n * (2 * z) = (2 : ZMod (3 ^ (b + 2))) ^ (n + 1) * z := by
          rw [pow_succ (2 : ZMod (3 ^ (b + 2))) n]; ring
        rw [h2n]; ring
  have hT := hpow (2 * 3 ^ (b + 1)) x
  rw [two_pow_two_mul_three_pow_w13 (b + 1), one_mul] at hT
  have hr_lt1 : (1 - p) ^ (2 * 3 ^ (b + 1)) < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (by positivity)
  nlinarith

private theorem vMinMarkovOpP_sub_w13 (v_min : ℕ) (p : ℝ) (m : ℕ)
    (f g : ZMod (3 ^ m) → ℝ) :
    vMinMarkovOpP v_min p m (fun u => f u - g u) =
      fun x => vMinMarkovOpP v_min p m f x - vMinMarkovOpP v_min p m g x := by
  funext x; unfold vMinMarkovOpP
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem vMinMarkovOpP_shellDiff3_w13 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ) :
    vMinMarkovOpP v_min p (b + 1)
        (shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b)) =
      shellDiff3 (b + 1) (vMinSyrMeasureP v_min p (b + 2)) (vMinSyrMeasureP v_min p (b + 1)) := by
  have hsub : shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b) =
      fun u => vMinSyrMeasureP v_min p (b + 1) u - lift3 b (vMinSyrMeasureP v_min p b) u := rfl
  rw [hsub, vMinMarkovOpP_sub_w13, vMinMarkovOpP_lift3_comm_w13 v_min hp0 hp1]
  rfl

private theorem vMinShellL2P_eq_norm2Sq_shellDiff3_w13 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ) :
    vMinShellL2P v_min p b =
      ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (b + 1)),
        (shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b) u) ^ 2 := by
  have h0 := displacedCorrA_telescoping v_min hp0 hp1 b 0
  dsimp only at h0
  have ht0 : ∀ m (u : ZMod (3 ^ m)), tFourIter m 0 u = u := fun _ _ => rfl
  simp_rw [ht0] at h0
  have hsq : ∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
      ∑ u : ZMod (3 ^ m), f u * f u = ∑ u : ZMod (3 ^ m), (f u) ^ 2 := fun _ _ =>
    Finset.sum_congr rfl fun _ _ => (sq _).symm
  have hA : ∀ N, displacedCorrA v_min p N 0 = vMinSyrL2P v_min p N := fun N => by
    unfold displacedCorrA vMinSyrL2P
    simp_rw [ht0]; rw [hsq]
  rw [hsq] at h0
  rw [hA (b + 1), hA b] at h0
  unfold vMinShellL2P; linarith

/-- **EXACT UNIVERSAL `×2`-DIRICHLET ENERGY IDENTITY (`[JR1A]`, ALL `v_min, p ∈ (0, 1), m, b, ANY f`)**:
1. **Universal Operator Identity**:
   `‖P_p f‖_2^2 + ((1 - p) / p^2) · Dir_2(P_p f) = 3 · ‖f‖_2^2` for EVERY `f : ZMod (3^m) → ℝ`.
2. **Exact `E_{N+1}` & Pure-Shell `sh(b + 1)` Identities**:
   - `vMinSyrL2P v_min p (N + 1) + ((1 - p) / p^2) · Dir_2(μ_{N+1}) = 3 · vMinSyrL2P v_min p N`,
   - `vMinShellL2P v_min p (b + 1) + ((1 - p) / p^2) · Dir_2(δ_{b+1}) = 3 · vMinShellL2P v_min p b`.
3. **Exact Critical `p = 1/2` `R_2 = 1` Contraction Criterion**:
   - `sh(b + 1) + 2 · Dir_2(δ_{b+1}) = 3 · sh(b)`,
   - `5 · sh(b + 1) - 4 · inner2ThreePow (b + 2) δ_{b+1} = 3 · sh(b)`,
   - `sh(b + 1) ≤ sh(b) ↔ sh(b + 1) ≤ Dir_2(δ_{b+1})`,
   - `sh(b + 1) ≤ sh(b) ↔ 2 · inner2ThreePow (b + 2) δ_{b+1} ≤ sh(b + 1)`. -/
theorem exact_universal_dirichlet2_energy_identity :
    (∀ (v_min m : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ (f : ZMod (3 ^ m) → ℝ),
      ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m f x) ^ 2 +
        ((1 - p) / p ^ 2) * dirichlet2Energy (m + 1) (vMinMarkovOpP v_min p m f) =
      3 * (((3 ^ m : ℕ) : ℝ) * ∑ u : ZMod (3 ^ m), (f u) ^ 2)) ∧
    (∀ (v_min N : ℕ) {p : ℝ}, 0 < p → p < 1 →
      vMinSyrL2P v_min p (N + 1) +
        ((1 - p) / p ^ 2) * dirichlet2Energy (N + 1) (vMinSyrMeasureP v_min p (N + 1)) =
      3 * vMinSyrL2P v_min p N) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      let δ1 := shellDiff3 (b + 1) (vMinSyrMeasureP v_min p (b + 2)) (vMinSyrMeasureP v_min p (b + 1))
      vMinShellL2P v_min p (b + 1) + ((1 - p) / p ^ 2) * dirichlet2Energy (b + 2) δ1 =
      3 * vMinShellL2P v_min p b) ∧
    (∀ (v_min b : ℕ),
      let δ1 := shellDiff3 (b + 1) (vMinSyrMeasureP v_min (1 / 2) (b + 2))
        (vMinSyrMeasureP v_min (1 / 2) (b + 1))
      vMinShellL2P v_min (1 / 2) (b + 1) + 2 * dirichlet2Energy (b + 2) δ1 =
        3 * vMinShellL2P v_min (1 / 2) b ∧
      5 * vMinShellL2P v_min (1 / 2) (b + 1) - 4 * inner2ThreePow (b + 2) δ1 =
        3 * vMinShellL2P v_min (1 / 2) b ∧
      (vMinShellL2P v_min (1 / 2) (b + 1) ≤ vMinShellL2P v_min (1 / 2) b ↔
        vMinShellL2P v_min (1 / 2) (b + 1) ≤ dirichlet2Energy (b + 2) δ1) ∧
      (vMinShellL2P v_min (1 / 2) (b + 1) ≤ vMinShellL2P v_min (1 / 2) b ↔
        2 * inner2ThreePow (b + 2) δ1 ≤ vMinShellL2P v_min (1 / 2) (b + 1))) := by
  have hop : ∀ (v_min m : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ (f : ZMod (3 ^ m) → ℝ),
      ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m f x) ^ 2 +
        ((1 - p) / p ^ 2) * dirichlet2Energy (m + 1) (vMinMarkovOpP v_min p m f) =
      3 * (((3 ^ m : ℕ) : ℝ) * ∑ u : ZMod (3 ^ m), (f u) ^ 2) := by
    intro v_min m p hp0 hp1 f
    set g := vMinMarkovOpP v_min p m f
    have hpt : ∀ x : ZMod (3 ^ (m + 1)),
        (g x - (1 - p) * g (2 * x)) ^ 2 =
        p ^ 2 * (if ((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val % 3 = 1 then
            (f (((((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val / 3 : ℕ) : ZMod (3 ^ m)))) ^ 2
          else 0) := by
      intro x
      have hc := vMinMarkovOpP_two_shift_cancellation v_min m hp0 hp1 f x
      change g x - (1 - p) * g (2 * x) = _ at hc
      rw [hc, mul_pow]
      congr 1; split_ifs <;> ring
    have hrhs_sum :
        ∑ x : ZMod (3 ^ (m + 1)),
          (if ((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val % 3 = 1 then
            (f (((((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val / 3 : ℕ) : ZMod (3 ^ m)))) ^ 2
          else 0) =
        ∑ u : ZMod (3 ^ m), (f u) ^ 2 := by
      have hbij := zmod_mul_two_pow_bijective_w13 (m + 1) v_min
      rw [Fintype.sum_bijective _ hbij _
        (fun y => if y.val % 3 = 1 then (f ((y.val / 3 : ℕ) : ZMod (3 ^ m))) ^ 2 else 0)
        (fun _ => rfl)]
      exact sum_mod3_eq_one_div3_w13 m (fun u => (f u) ^ 2)
    have hsq_sum :
        ∑ x : ZMod (3 ^ (m + 1)), (g x - (1 - p) * g (2 * x)) ^ 2 =
          p ^ 2 * ∑ u : ZMod (3 ^ m), (f u) ^ 2 := by
      simp_rw [hpt, ← Finset.mul_sum, hrhs_sum]
    have hshift_sq : ∑ x : ZMod (3 ^ (m + 1)), (g (2 * x)) ^ 2 = ∑ x : ZMod (3 ^ (m + 1)), (g x) ^ 2 := by
      have hbij := zmod_mul_two_pow_bijective_w13 (m + 1) 1
      exact Fintype.sum_bijective _ hbij _ (fun y => (g y) ^ 2) fun x => by rw [pow_one]
    have hexp :
        ∑ x : ZMod (3 ^ (m + 1)), (g x - (1 - p) * g (2 * x)) ^ 2 =
          (1 + (1 - p) ^ 2) * ∑ x : ZMod (3 ^ (m + 1)), (g x) ^ 2 -
            2 * (1 - p) * ∑ x : ZMod (3 ^ (m + 1)), g x * g (2 * x) := by
      have hterm : ∀ x : ZMod (3 ^ (m + 1)),
          (g x - (1 - p) * g (2 * x)) ^ 2 =
          ((g x) ^ 2 + (1 - p) ^ 2 * (g (2 * x)) ^ 2) - 2 * (1 - p) * (g x * g (2 * x)) := fun x => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hshift_sq]; ring
    have hmain :
        (1 + (1 - p) ^ 2) * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (g x) ^ 2) -
          2 * (1 - p) * inner2ThreePow (m + 1) g =
        3 * p ^ 2 * (((3 ^ m : ℕ) : ℝ) * ∑ u : ZMod (3 ^ m), (f u) ^ 2) := by
      have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      unfold inner2ThreePow
      have hcomb := congrArg (((3 ^ (m + 1) : ℕ) : ℝ) * ·) (hexp.symm.trans hsq_sum)
      rw [h3p] at hcomb ⊢
      linarith
    have hdir := dirichlet2Energy_eq_two_norm_sub_two_inner (m + 1) g
    have hp_ne : p ≠ 0 := hp0.ne'
    rw [hdir]
    field_simp [hp_ne]
    linarith
  have hsyr : ∀ (v_min N : ℕ) {p : ℝ}, 0 < p → p < 1 →
      vMinSyrL2P v_min p (N + 1) +
        ((1 - p) / p ^ 2) * dirichlet2Energy (N + 1) (vMinSyrMeasureP v_min p (N + 1)) =
      3 * vMinSyrL2P v_min p N := by
    intro v_min N p hp0 hp1
    exact hop v_min N hp0 hp1 (vMinSyrMeasureP v_min p N)
  have hsh : ∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      let δ1 := shellDiff3 (b + 1) (vMinSyrMeasureP v_min p (b + 2)) (vMinSyrMeasureP v_min p (b + 1))
      vMinShellL2P v_min p (b + 1) + ((1 - p) / p ^ 2) * dirichlet2Energy (b + 2) δ1 =
      3 * vMinShellL2P v_min p b := by
    intro v_min b p hp0 hp1
    dsimp only
    have h1 := hop v_min (b + 1) hp0 hp1
      (shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b))
    rw [vMinMarkovOpP_shellDiff3_w13 v_min hp0 hp1 b] at h1
    rw [vMinShellL2P_eq_norm2Sq_shellDiff3_w13 v_min hp0 hp1 (b + 1),
      vMinShellL2P_eq_norm2Sq_shellDiff3_w13 v_min hp0 hp1 b]
    exact h1
  refine ⟨hop, hsyr, hsh, ?_⟩
  intro v_min b
  dsimp only
  set δ1 := shellDiff3 (b + 1) (vMinSyrMeasureP v_min (1 / 2) (b + 2))
    (vMinSyrMeasureP v_min (1 / 2) (b + 1))
  have hcrit := hsh v_min b (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  dsimp only at hcrit
  have hcoeff : ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) ^ 2) = 2 := by norm_num
  rw [hcoeff] at hcrit
  have hdir := dirichlet2Energy_eq_two_norm_sub_two_inner (b + 2) δ1
  have hnorm : ((3 ^ (b + 2) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (b + 2)), (δ1 x) ^ 2 =
      vMinShellL2P v_min (1 / 2) (b + 1) :=
    (vMinShellL2P_eq_norm2Sq_shellDiff3_w13 v_min (by norm_num) (by norm_num) (b + 1)).symm
  rw [hnorm] at hdir
  refine ⟨hcrit, by linarith, ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

-- ============================================================================
-- §2. `[JS1]` EXACT MULTIPLICATIVE-CHARACTER PARSEVAL, TWO-SIDED SPECTRAL
--     SANDWICH, & `4^m`-AFFINE POISSON AUTOCORRELATION MASTER LAW
-- ============================================================================

/-- Pure-shell multiplicative-character Fourier coefficient
`c_b^{(v_min, p)}(j) = dft3 (b + 1) (tFourVec (b + 1) δ_b) j` on `ZMod (3^(b+1))`. -/
noncomputable def vMinPureShellCoeff (v_min : ℕ) (p : ℝ) (b : ℕ) (j : ZMod (3 ^ (b + 1))) : ℂ :=
  dft3 (b + 1)
    (fun a => (tFourVec (b + 1)
      (shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b)) a : ℂ)) j

/-- Pure-shell displaced `T_4^d`-autocorrelation
`3^(b+1) ∑_{u ∈ ZMod (3^(b+1))} δ_b(u) · δ_b(T_4^d u)`. -/
noncomputable def vMinShellDisplacedCorr (v_min : ℕ) (p : ℝ) (b d : ℕ) : ℝ :=
  let δ := shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b)
  ((3 ^ (b + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (b + 1)), δ u * δ (tFourIter (b + 1) d u)

private theorem vMinMarkovOpP_l2_eq_tFour_parseval_w13 (v_min m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (μ : ZMod (3 ^ m) → ℝ) :
    ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m μ x) ^ 2 =
      ∑ η : ZMod (3 ^ m),
        ‖dft3 m (fun a => (tFourVec m μ a : ℂ)) η‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (η.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
  have hbij := zmod_mul_two_pow_bijective_w13 (m + 1) v_min
  have hsum : ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m μ x) ^ 2 =
      ∑ y : ZMod (3 ^ (m + 1)), (shiftedMarkovOpP p m μ y) ^ 2 := by
    exact Fintype.sum_bijective _ hbij _ (fun y => (shiftedMarkovOpP p m μ y) ^ 2)
      (fun x => by rw [vMinMarkovOpP_eq_shifted_mul_two_pow])
  rw [hsum]
  exact shiftedMarkovOpP_l2_eq_tFour_parseval hp0 hp1 m μ

private theorem dft3_parseval_tFourVec_w13 (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ∑ η : ZMod (3 ^ m), ‖dft3 m (fun a => (tFourVec m f a : ℂ)) η‖ ^ 2 =
      ((3 ^ m : ℕ) : ℝ) * ∑ u : ZMod (3 ^ m), (f u) ^ 2 := by
  have hp := dft3_plancherel m (fun a => (tFourVec m f a : ℂ))
  have hnorm : ∑ a : ZMod (3 ^ m), ‖(tFourVec m f a : ℂ)‖ ^ 2 = ∑ a : ZMod (3 ^ m), (tFourVec m f a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hbij := (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.1
  have hreindex : ∑ a : ZMod (3 ^ m), (tFourVec m f a) ^ 2 = ∑ u : ZMod (3 ^ m), (f u) ^ 2 :=
    Fintype.sum_bijective _ hbij _ (fun u => (f u) ^ 2) (fun _ => rfl)
  rw [hp, hnorm, hreindex]

private theorem vMinSyrMeasureP_shellDiff3_isPureShell_w13 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ) :
    IsPureShell b (shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b)) := by
  have hmarg : ∀ (k : ℕ) (x : ZMod (3 ^ (k + 1))),
      vMinSyrMeasureP v_min p (k + 1) x +
      vMinSyrMeasureP v_min p (k + 1) (x + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) +
      vMinSyrMeasureP v_min p (k + 1) (x + ((2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) =
      vMinSyrMeasureP v_min p k ((x.val : ℕ) : ZMod (3 ^ k)) := by
    intro k
    induction k with
    | zero =>
        intro x
        have hsum3 : ∀ F : ZMod (3 ^ 1) → ℝ, ∑ z : ZMod (3 ^ 1), F z = F 0 + F 1 + F 2 := by
          intro F
          have hcard : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
          rw [hcard]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            Finset.sum_singleton, show (0 : ZMod (3 ^ 1)) ≠ 1 by decide,
            show (0 : ZMod (3 ^ 1)) ≠ 2 by decide, show (1 : ZMod (3 ^ 1)) ≠ 2 by decide,
            or_self, not_false_eq_true]; ring
        have htot : ∑ z : ZMod (3 ^ 1), vMinSyrMeasureP v_min p 1 z = 1 := by
          have hbij := zmod_mul_two_pow_bijective_w13 1 v_min
          have hsh : ∑ z : ZMod (3 ^ 1), vMinSyrMeasureP v_min p 1 z =
              ∑ z : ZMod (3 ^ 1), shiftedSyrMeasureP p 1 z := by
            refine Fintype.sum_bijective _ hbij _ (fun y => shiftedSyrMeasureP p 1 y) fun z => ?_
            dsimp only [vMinSyrMeasureP]
            rw [vMinMarkovOpP_eq_shifted_mul_two_pow]; rfl
          rw [hsh]
          have hspec := (vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).2.2.1 1
          have hmarg_sh : shiftedSyrMeasureP p 1 0 + shiftedSyrMeasureP p 1 1 + shiftedSyrMeasureP p 1 2 = 1 := by
            have hstep := fun z => (vMinMarkovOpP_two_shift_cancellation 0 0 hp0 hp1 (fun _ => 1) z)
            have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2
            simp only [pow_zero, one_mul, mul_zero,
              show (0 : ZMod (3 ^ 1)).val = 0 by decide,
              show (1 : ZMod (3 ^ 1)).val = 1 by decide,
              show (2 : ZMod (3 ^ 1)).val = 2 by decide,
              show (2 : ZMod (3 ^ 1)) * 1 = 2 by decide,
              show (2 : ZMod (3 ^ 1)) * 2 = 1 by decide] at h0 h1 h2
            norm_num at h0 h1 h2
            have heq : ∀ z, shiftedSyrMeasureP p 1 z = vMinMarkovOpP 0 p 0 (fun _ => 1) z := fun z => by
              rw [← hspec]; rfl
            rw [heq 0, heq 1, heq 2]
            have hp_ne : p ≠ 0 := hp0.ne'
            have hadd : p * (vMinMarkovOpP 0 p 0 (fun _ => 1) 0 +
                vMinMarkovOpP 0 p 0 (fun _ => 1) 1 + vMinMarkovOpP 0 p 0 (fun _ => 1) 2) = p := by
              linarith
            exact mul_left_cancel₀ hp_ne (by linarith)
          rw [hsum3]; exact hmarg_sh
        have hrot : vMinSyrMeasureP v_min p 1 x +
            vMinSyrMeasureP v_min p 1 (x + ((3 ^ 0 : ℕ) : ZMod (3 ^ 1))) +
            vMinSyrMeasureP v_min p 1 (x + ((2 * 3 ^ 0 : ℕ) : ZMod (3 ^ 1))) =
            ∑ z : ZMod (3 ^ 1), vMinSyrMeasureP v_min p 1 z := by
          rw [hsum3]
          have hx : x = 0 ∨ x = 1 ∨ x = 2 := by
            have := x.val_lt
            rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 by omega) with h | h | h
            · left; exact ZMod.val_injective _ h
            · right; left; exact ZMod.val_injective _ h
            · right; right; exact ZMod.val_injective _ h
          rcases hx with rfl | rfl | rfl <;>
            simp only [pow_zero, mul_one, Nat.cast_one, Nat.cast_ofNat, zero_add,
              show (1 : ZMod (3 ^ 1)) + 1 = 2 by decide, show (1 : ZMod (3 ^ 1)) + 2 = 0 by decide,
              show (2 : ZMod (3 ^ 1)) + 1 = 0 by decide, show (2 : ZMod (3 ^ 1)) + 2 = 1 by decide] <;>
            ring
        rw [hrot, htot]; rfl
    | succ k ih =>
        intro x
        set s1 : ZMod (3 ^ (k + 2)) := ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))
        set s2 : ZMod (3 ^ (k + 2)) := ((2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2)))
        have h2s1 : (2 : ZMod (3 ^ (k + 2))) * s1 = s2 := by
          dsimp only [s1, s2]; push_cast; ring
        have h2s2 : (2 : ZMod (3 ^ (k + 2))) * s2 = s1 := by
          dsimp only [s1, s2]
          have h3p : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
          have hcast : ((4 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
              ((3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
            have hadd : 4 * 3 ^ (k + 1) = 3 ^ (k + 2) + 3 ^ (k + 1) := by omega
            rw [hadd, Nat.cast_add, ZMod.natCast_self, zero_add]
          have hmul : (2 : ZMod (3 ^ (k + 2))) * ((2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) =
              ((4 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; ring
          rw [hmul, hcast]
        let u : ZMod (3 ^ (k + 2)) → ℝ := fun z =>
          vMinSyrMeasureP v_min p (k + 2) z +
          vMinSyrMeasureP v_min p (k + 2) (z + s1) +
          vMinSyrMeasureP v_min p (k + 2) (z + s2)
        let v : ZMod (3 ^ (k + 2)) → ℝ := fun z =>
          vMinSyrMeasureP v_min p (k + 1) ((z.val : ℕ) : ZMod (3 ^ (k + 1)))
        have hstep_u : ∀ z : ZMod (3 ^ (k + 2)),
            u z - (1 - p) * u (2 * z) =
              p * (if ((2 : ZMod (3 ^ (k + 1))) ^ v_min * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = 1 then
                  vMinSyrMeasureP v_min p k
                    ((((((2 : ZMod (3 ^ (k + 1))) ^ v_min *
                      ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val / 3 : ℕ) : ZMod (3 ^ k))))
                else 0) := by
          intro z
          have h0 := vMinMarkovOpP_two_shift_cancellation v_min (k + 1) hp0 hp1
            (vMinSyrMeasureP v_min p (k + 1)) z
          have h1 := vMinMarkovOpP_two_shift_cancellation v_min (k + 1) hp0 hp1
            (vMinSyrMeasureP v_min p (k + 1)) (z + s1)
          have h2 := vMinMarkovOpP_two_shift_cancellation v_min (k + 1) hp0 hp1
            (vMinSyrMeasureP v_min p (k + 1)) (z + s2)
          rw [mul_add, h2s1] at h1
          rw [mul_add, h2s2] at h2
          have hsum_lhs : u z - (1 - p) * u (2 * z) =
              (vMinMarkovOpP v_min p (k + 1) (vMinSyrMeasureP v_min p (k + 1)) z -
                (1 - p) * vMinMarkovOpP v_min p (k + 1) (vMinSyrMeasureP v_min p (k + 1)) (2 * z)) +
              (vMinMarkovOpP v_min p (k + 1) (vMinSyrMeasureP v_min p (k + 1)) (z + s1) -
                (1 - p) * vMinMarkovOpP v_min p (k + 1) (vMinSyrMeasureP v_min p (k + 1)) (2 * z + s2)) +
              (vMinMarkovOpP v_min p (k + 1) (vMinSyrMeasureP v_min p (k + 1)) (z + s2) -
                (1 - p) * vMinMarkovOpP v_min p (k + 1) (vMinSyrMeasureP v_min p (k + 1)) (2 * z + s1)) := by
            dsimp only [u, vMinSyrMeasureP]; ring
          rw [hsum_lhs, h0, h1, h2]
          set w : ZMod (3 ^ (k + 2)) := (2 : ZMod (3 ^ (k + 2))) ^ v_min * z
          have h2v_s : ∀ n : ℕ, (2 : ZMod (3 ^ (k + 2))) ^ n * s1 = s1 ∧
              (2 : ZMod (3 ^ (k + 2))) ^ n * s2 = s2 ∨
              (2 : ZMod (3 ^ (k + 2))) ^ n * s1 = s2 ∧
              (2 : ZMod (3 ^ (k + 2))) ^ n * s2 = s1 := by
            intro n; induction n with
            | zero => left; simp
            | succ t iht =>
                rcases iht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
                · right
                  rw [pow_succ' (2 : ZMod (3 ^ (k + 2))), mul_assoc, ht1, mul_assoc, ht2]
                  exact ⟨h2s1, h2s2⟩
                · left
                  rw [pow_succ' (2 : ZMod (3 ^ (k + 2))), mul_assoc, ht1, mul_assoc, ht2]
                  exact ⟨h2s2, h2s1⟩
          have hw_rot :
              (if w.val % 3 = 1 then vMinSyrMeasureP v_min p (k + 1) ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0) +
              (if ((2 : ZMod (3 ^ (k + 2))) ^ v_min * (z + s1)).val % 3 = 1 then
                vMinSyrMeasureP v_min p (k + 1) ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * (z + s1)).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0) +
              (if ((2 : ZMod (3 ^ (k + 2))) ^ v_min * (z + s2)).val % 3 = 1 then
                vMinSyrMeasureP v_min p (k + 1) ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * (z + s2)).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0) =
              (if w.val % 3 = 1 then vMinSyrMeasureP v_min p (k + 1) ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0) +
              (if (w + s1).val % 3 = 1 then vMinSyrMeasureP v_min p (k + 1) (((w + s1).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0) +
              (if (w + s2).val % 3 = 1 then vMinSyrMeasureP v_min p (k + 1) (((w + s2).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0) := by
            rcases h2v_s v_min with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
            · rw [mul_add, hs1, mul_add, hs2]
            · rw [mul_add, hs1, mul_add, hs2]; ring
          have h3p2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
          have h3p1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
          have hws1_mod : (w + s1).val % 3 = w.val % 3 := by
            have hval : (w + s1).val = (w.val + 3 ^ (k + 1)) % 3 ^ (k + 2) := by
              have hc : w + s1 = ((w.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
                dsimp only [s1]; push_cast; rw [ZMod.natCast_zmod_val]
              rw [hc, ZMod.val_natCast]
            have h3dvd2 : 3 ∣ 3 ^ (k + 2) := by rw [h3p2]; exact dvd_mul_right 3 _
            rw [hval, Nat.mod_mod_of_dvd _ h3dvd2, h3p1, Nat.add_mul_mod_self_left]
          have hws2_mod : (w + s2).val % 3 = w.val % 3 := by
            have hval : (w + s2).val = (w.val + 2 * 3 ^ (k + 1)) % 3 ^ (k + 2) := by
              have hc : w + s2 = ((w.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
                dsimp only [s2]; push_cast; rw [ZMod.natCast_zmod_val]
              rw [hc, ZMod.val_natCast]
            have h3dvd2 : 3 ∣ 3 ^ (k + 2) := by rw [h3p2]; exact dvd_mul_right 3 _
            have h23 : 2 * 3 ^ (k + 1) = 3 * (2 * 3 ^ k) := by rw [h3p1]; ring
            rw [hval, Nat.mod_mod_of_dvd _ h3dvd2, h23, Nat.add_mul_mod_self_left]
          have hws1_div : (((w + s1).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) =
              ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))) + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
            have hval : (w + s1).val = (w.val + 3 ^ (k + 1)) % 3 ^ (k + 2) := by
              have hc : w + s1 = ((w.val + 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
                dsimp only [s1]; push_cast; rw [ZMod.natCast_zmod_val]
              rw [hc, ZMod.val_natCast]
            have hlt := w.val_lt
            rw [hval]
            have hrhs : ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))) + ((3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
                ((w.val / 3 + 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
            rw [hrhs]; apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]
            by_cases hlt1 : w.val + 3 ^ (k + 1) < 3 ^ (k + 2)
            · rw [Nat.mod_eq_of_lt hlt1]
              have hd : (w.val + 3 ^ (k + 1)) / 3 = w.val / 3 + 3 ^ k := by omega
              rw [hd]
            · have hge : 3 ^ (k + 2) ≤ w.val + 3 ^ (k + 1) := Nat.le_of_not_lt hlt1
              have hlt2 : w.val + 3 ^ (k + 1) - 3 ^ (k + 2) < 3 ^ (k + 2) := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
              have hd : (w.val + 3 ^ (k + 1) - 3 ^ (k + 2)) / 3 = w.val / 3 + 3 ^ k - 3 ^ (k + 1) := by omega
              have hge1 : 3 ^ (k + 1) ≤ w.val / 3 + 3 ^ k := by omega
              have hlt3 : w.val / 3 + 3 ^ k - 3 ^ (k + 1) < 3 ^ (k + 1) := by omega
              rw [hd, Nat.mod_eq_of_lt hlt3, Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt3]
          have hws2_div : (((w + s2).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) =
              ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))) + ((2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by
            have hval : (w + s2).val = (w.val + 2 * 3 ^ (k + 1)) % 3 ^ (k + 2) := by
              have hc : w + s2 = ((w.val + 2 * 3 ^ (k + 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
                dsimp only [s2]; push_cast; rw [ZMod.natCast_zmod_val]
              rw [hc, ZMod.val_natCast]
            have hlt := w.val_lt
            rw [hval]
            have hrhs : ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))) + ((2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
                ((w.val / 3 + 2 * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; rfl
            rw [hrhs]; apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]
            by_cases hlt1 : w.val + 2 * 3 ^ (k + 1) < 3 ^ (k + 2)
            · rw [Nat.mod_eq_of_lt hlt1]
              have hd : (w.val + 2 * 3 ^ (k + 1)) / 3 = w.val / 3 + 2 * 3 ^ k := by omega
              rw [hd]
            · have hge : 3 ^ (k + 2) ≤ w.val + 2 * 3 ^ (k + 1) := Nat.le_of_not_lt hlt1
              have hlt2 : w.val + 2 * 3 ^ (k + 1) - 3 ^ (k + 2) < 3 ^ (k + 2) := by omega
              rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
              have hd : (w.val + 2 * 3 ^ (k + 1) - 3 ^ (k + 2)) / 3 =
                  w.val / 3 + 2 * 3 ^ k - 3 ^ (k + 1) := by omega
              have hge1 : 3 ^ (k + 1) ≤ w.val / 3 + 2 * 3 ^ k := by omega
              have hlt3 : w.val / 3 + 2 * 3 ^ k - 3 ^ (k + 1) < 3 ^ (k + 1) := by omega
              rw [hd, Nat.mod_eq_of_lt hlt3, Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt3]
          have hw_proj : ((w.val : ℕ) : ZMod (3 ^ (k + 1))) =
              (2 : ZMod (3 ^ (k + 1))) ^ v_min * ((z.val : ℕ) : ZMod (3 ^ (k + 1))) := by
            have hdvd := Nat.pow_dvd_pow 3 (Nat.le_succ (k + 1))
            rw [← zmod_castHom_val_w13 hdvd w]
            dsimp only [w]; rw [map_mul, map_pow, map_ofNat, zmod_castHom_val_w13 hdvd z]
          have hw_mod_eq :
              ((2 : ZMod (3 ^ (k + 1))) ^ v_min * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = w.val % 3 := by
            rw [← hw_proj, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by rw [h3p1]; exact dvd_mul_right 3 _)]
          have hw_div_eq :
              ((((((2 : ZMod (3 ^ (k + 1))) ^ v_min * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val / 3 : ℕ) :
                ZMod (3 ^ k)))) =
              ((((((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1)))).val : ℕ) : ZMod (3 ^ k))) := by
            rw [← hw_proj, ZMod.val_natCast, ZMod.val_natCast]
            apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]
            have hdiv_mod : (w.val % 3 ^ (k + 1)) / 3 = (w.val / 3) % 3 ^ k := by
              rw [h3p1, mul_comm 3, Nat.mod_mul_left_div_self]
            have hmod_lt : (w.val / 3) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
            have hmod_lt1 : w.val / 3 < 3 ^ (k + 1) := by have := w.val_lt; omega
            rw [hdiv_mod, Nat.mod_eq_of_lt hmod_lt, Nat.mod_eq_of_lt hmod_lt1]
          rw [← mul_add, ← mul_add]
          congr 1
          rw [hw_rot, hws1_mod, hws2_mod, hws1_div, hws2_div, hw_mod_eq]
          by_cases hm : w.val % 3 = 1
          · simp only [hm, ↓reduceIte]
            rw [ih ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))), hw_div_eq]
          · simp only [hm, ↓reduceIte, add_zero]
        have hstep_v : ∀ z : ZMod (3 ^ (k + 2)),
            v z - (1 - p) * v (2 * z) =
              p * (if ((2 : ZMod (3 ^ (k + 1))) ^ v_min * ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val % 3 = 1 then
                  vMinSyrMeasureP v_min p k
                    ((((((2 : ZMod (3 ^ (k + 1))) ^ v_min *
                      ((z.val : ℕ) : ZMod (3 ^ (k + 1)))).val / 3 : ℕ) : ZMod (3 ^ k))))
                else 0) := by
          intro z
          dsimp only [v]
          have h2z : (((2 * z).val : ℕ) : ZMod (3 ^ (k + 1))) =
              2 * ((z.val : ℕ) : ZMod (3 ^ (k + 1))) := by
            have hdvd := Nat.pow_dvd_pow 3 (Nat.le_succ (k + 1))
            rw [← zmod_castHom_val_w13 hdvd (2 * z), map_mul, map_ofNat, zmod_castHom_val_w13 hdvd z]
          rw [h2z]
          exact vMinMarkovOpP_two_shift_cancellation v_min k hp0 hp1 (vMinSyrMeasureP v_min p k)
            ((z.val : ℕ) : ZMod (3 ^ (k + 1)))
        -- Unique fixed point of contraction d(z) = (1 - p) * d(2*z)
        let d : ZMod (3 ^ (k + 2)) → ℝ := fun z => u z - v z
        have hd : ∀ z, d z = (1 - p) * d (2 * z) := fun z => by
          dsimp only [d]; linarith [hstep_u z, hstep_v z]
        have hpow : ∀ n z, d z = (1 - p) ^ n * d ((2 : ZMod (3 ^ (k + 2))) ^ n * z) := by
          intro n; induction n with
          | zero => intro z; simp
          | succ n ihn =>
              intro z; rw [hd z, ihn (2 * z), pow_succ' (1 - p) n]
              have h2n : (2 : ZMod (3 ^ (k + 2))) ^ n * (2 * z) = (2 : ZMod (3 ^ (k + 2))) ^ (n + 1) * z := by
                rw [pow_succ (2 : ZMod (3 ^ (k + 2))) n]; ring
              rw [h2n]; ring
        have hT := hpow (2 * 3 ^ (k + 1)) x
        rw [two_pow_two_mul_three_pow_w13 (k + 1), one_mul] at hT
        have hr_lt1 : (1 - p) ^ (2 * 3 ^ (k + 1)) < 1 :=
          pow_lt_one₀ (by linarith) (by linarith) (by positivity)
        have hdx0 : d x = 0 := by nlinarith
        dsimp only [d, u, v, s1, s2] at hdx0; linarith
  intro x
  unfold shellDiff3 lift3
  have hdvd := Nat.pow_dvd_pow 3 (Nat.le_succ b)
  have h1 : (((x + ((3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))).val : ℕ) : ZMod (3 ^ b)) =
      ((x.val : ℕ) : ZMod (3 ^ b)) := by
    rw [← zmod_castHom_val_w13 hdvd, map_add, map_natCast, ZMod.natCast_self, add_zero, zmod_castHom_val_w13 hdvd]
  have h2 : (((x + ((2 * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))).val : ℕ) : ZMod (3 ^ b)) =
      ((x.val : ℕ) : ZMod (3 ^ b)) := by
    rw [← zmod_castHom_val_w13 hdvd, map_add, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      add_zero, zmod_castHom_val_w13 hdvd]
  rw [h1, h2]
  linarith [hmarg b x]

/-- **EXACT MULTIPLICATIVE-CHARACTER PURE-SHELL PARSEVAL, TWO-SIDED SPECTRAL SANDWICH, & `4^m`-AFFINE POISSON AUTOCORRELATION MASTER LAW (`[JS1]`, ALL `v_min, p ∈ (0, 1), b`)**:
1. Exact `3`-divisibility vanishing: `j.val % 3 = 0 → vMinPureShellCoeff v_min p b j = 0`.
2. Exact pure-shell Parseval: `∑_{3 ∤ j} ‖c_b(j)‖^2 = vMinShellL2P v_min p b`.
3. Exact weighted `1`-step Parseval:
   `∑_{3 ∤ j} ‖c_b(j)‖^2 · tFourParsevalKernel p (2π j / 3^(b+1)) = vMinShellL2P v_min p (b + 1)`.
4. Unconditional two-sided spectral sandwich:
   `(3 p^2 / (1 + (1 - p)^2)) · sh(b) ≤ sh(b + 1) ≤ (3 (1 + (1 - p)^2) / (2 - p)^2) · sh(b)`.
5. Exact `4^m`-affine Poisson autocorrelation master law (`HasSum` & `tsum`):
   `HasSum (fun d => 2 Λ(3, p) (1 - p)^{2(d+1)} vMinShellDisplacedCorr v_min p b (d + 1)) (sh(b + 1) - Λ(3, p) sh(b))`.
6. Critical Collatz `p = 1/2` exact telescoping shell-growth law:
   `vMinShellL2P v_min (1/2) (b + 1) - vMinShellL2P v_min (1/2) b = ∑' d, 2 · (1/4)^(d+1) · vMinShellDisplacedCorr v_min (1/2) b (d + 1)`. -/
theorem exact_multiplicative_character_parseval_and_poisson_autocorrelation :
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ j : ZMod (3 ^ (b + 1)),
      j.val % 3 = 0 → vMinPureShellCoeff v_min p b j = 0) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
        ‖vMinPureShellCoeff v_min p b j‖ ^ 2 = vMinShellL2P v_min p b) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
        ‖vMinPureShellCoeff v_min p b j‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) =
      vMinShellL2P v_min p (b + 1)) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      (3 * p ^ 2 / (1 + (1 - p) ^ 2)) * vMinShellL2P v_min p b ≤ vMinShellL2P v_min p (b + 1) ∧
      vMinShellL2P v_min p (b + 1) ≤ (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) * vMinShellL2P v_min p b) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      HasSum (fun d : ℕ => 2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) *
          vMinShellDisplacedCorr v_min p b (d + 1))
        (vMinShellL2P v_min p (b + 1) - apCriticalityLambda 3 p * vMinShellL2P v_min p b)) ∧
    (∀ (v_min b : ℕ),
      vMinShellL2P v_min (1 / 2) (b + 1) - vMinShellL2P v_min (1 / 2) b =
        ∑' d : ℕ, 2 * (1 / 4 : ℝ) ^ (d + 1) * vMinShellDisplacedCorr v_min (1 / 2) b (d + 1)) := by
  have hvan : ∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ j : ZMod (3 ^ (b + 1)),
      j.val % 3 = 0 → vMinPureShellCoeff v_min p b j = 0 := by
    intro v_min b p hp0 hp1 j hj
    exact dft3_tFourVec_eq_zero_of_dvd_three b _
      (vMinSyrMeasureP_shellDiff3_isPureShell_w13 v_min hp0 hp1 b) j hj
  have hpars0 : ∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
        ‖vMinPureShellCoeff v_min p b j‖ ^ 2 = vMinShellL2P v_min p b := by
    intro v_min b p hp0 hp1
    have hall := dft3_parseval_tFourVec_w13 (b + 1)
      (shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b))
    rw [← vMinShellL2P_eq_norm2Sq_shellDiff3_w13 v_min hp0 hp1 b] at hall
    rw [← hall]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    have hj0 : j.val % 3 = 0 := by
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    change ‖vMinPureShellCoeff v_min p b j‖ ^ 2 = 0
    rw [hvan v_min b hp0 hp1 j hj0, norm_zero, sq, zero_mul]
  have hpars1 : ∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
        ‖vMinPureShellCoeff v_min p b j‖ ^ 2 *
          tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) =
      vMinShellL2P v_min p (b + 1) := by
    intro v_min b p hp0 hp1
    have hstep := vMinMarkovOpP_l2_eq_tFour_parseval_w13 v_min (b + 1) hp0 hp1
      (shellDiff3 b (vMinSyrMeasureP v_min p (b + 1)) (vMinSyrMeasureP v_min p b))
    rw [vMinMarkovOpP_shellDiff3_w13 v_min hp0 hp1 b,
      ← vMinShellL2P_eq_norm2Sq_shellDiff3_w13 v_min hp0 hp1 (b + 1)] at hstep
    rw [hstep]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    have hj0 : j.val % 3 = 0 := by
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    change ‖vMinPureShellCoeff v_min p b j‖ ^ 2 * _ = 0
    rw [hvan v_min b hp0 hp1 j hj0, norm_zero, sq, zero_mul, zero_mul]
  have hsand : ∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      (3 * p ^ 2 / (1 + (1 - p) ^ 2)) * vMinShellL2P v_min p b ≤ vMinShellL2P v_min p (b + 1) ∧
      vMinShellL2P v_min p (b + 1) ≤ (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) * vMinShellL2P v_min p b := by
    intro v_min b p hp0 hp1
    rw [← hpars0 v_min b hp0 hp1, ← hpars1 v_min b hp0 hp1]
    have hker := fun θ => (tFourParsevalKernel_cone_iff_and_bounds hp0 hp1 θ).2
    rw [Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun j _ => ?_
      have hlo := (hker (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))).1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
    · refine Finset.sum_le_sum fun j _ => ?_
      have hhi := (hker (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))).2
      rw [mul_comm (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2)]
      exact mul_le_mul_of_nonneg_left hhi (sq_nonneg _)
  have hpois : ∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      HasSum (fun d : ℕ => 2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) *
          vMinShellDisplacedCorr v_min p b (d + 1))
        (vMinShellL2P v_min p (b + 1) - apCriticalityLambda 3 p * vMinShellL2P v_min p b) := by
    intro v_min b p hp0 hp1
    have h1 := exact_positive_displaced_collision_identity.2.1 v_min hp0 hp1 (b + 1)
    have h0 := exact_positive_displaced_collision_identity.2.1 v_min hp0 hp1 b
    have hsub := h1.sub h0
    have hfun : (fun d : ℕ =>
        2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) * displacedCorrA v_min p (b + 1) (d + 1) -
        2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) * displacedCorrA v_min p b (d + 1)) =
      (fun d : ℕ => 2 * apCriticalityLambda 3 p * (1 - p) ^ (2 * (d + 1)) *
        vMinShellDisplacedCorr v_min p b (d + 1)) := by
      funext d
      have htel := displacedCorrA_telescoping v_min hp0 hp1 b (d + 1)
      change vMinShellDisplacedCorr v_min p b (d + 1) =
        displacedCorrA v_min p (b + 1) (d + 1) - displacedCorrA v_min p b (d + 1) at htel
      rw [htel]; ring
    have hval : (vMinShellL2P v_min p (b + 1) - (apCriticalityLambda 3 p - 1) * vMinSyrL2P v_min p (b + 1)) -
        (vMinShellL2P v_min p b - (apCriticalityLambda 3 p - 1) * vMinSyrL2P v_min p b) =
        vMinShellL2P v_min p (b + 1) - apCriticalityLambda 3 p * vMinShellL2P v_min p b := by
      unfold vMinShellL2P; ring
    rw [hfun, hval] at hsub
    exact hsub
  refine ⟨hvan, hpars0, hpars1, hsand, hpois, ?_⟩
  intro v_min b
  have hcrit := hpois v_min b (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
  have hpow : ∀ d : ℕ, (1 - (1 / 2 : ℝ)) ^ (2 * (d + 1)) = (1 / 4 : ℝ) ^ (d + 1) := fun d => by
    rw [pow_mul]; norm_num
  simp_rw [hlam, hpow, mul_one, one_mul] at hcrit
  exact hcrit.tsum_eq.symm

-- ============================================================================
-- §3. `[JT1A]` + `[JU1A]` EXACT `3`-ADIC JACOBI–HADAMARD FLATNESS, ISOMETRIC
--     POLAR DECOMPOSITION `T_b(p) = U_b(p) D_b(p)`, & UNCONDITIONAL `L^2 → L^∞`
-- ============================================================================

/-- Additive character `e_{2·3^(b+1)}(x) = exp(2πi · x.val / (2 · 3^(b+1)))` on `ZMod (2 · 3^(b+1))`. -/
noncomputable def eTwoThree (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ))

/-- Exact `3`-adic discrete-log map `u(t) : ZMod (3^(b+2))` solving `4^{u(t)} = 3 · 2^t + 1` in `ZMod (3^(b+3))`,
defined via the inverse of the single full `T_4`-cycle `a ↦ T_4^{a.val}(0)`. -/
noncomputable def threeAdicDlog4 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) : ZMod (3 ^ (b + 2)) :=
  (Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1).symm
    ((2 : ZMod (3 ^ (b + 2))) ^ t.val)

/-- Exact `3`-adic Jacobi–Hadamard matrix entry
`J_{b+2}(k, r) = (2 · 3^(b+1))⁻¹ ∑_{t ∈ ZMod (2·3^(b+1))} e3 (b+2) (k · u(t)) · eTwoThree b (-(r · t))`. -/
noncomputable def jacobiHadamardEntry (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  (((2 * 3 ^ (b + 1) : ℕ) : ℂ)⁻¹) *
    ∑ t : ZMod (2 * 3 ^ (b + 1)),
      e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t))

/-- Exact geometric-series transfer eigenvalue
`λ_p^{(v_min)}(r) = p · eTwoThree b (-r)^{v_min} / (1 - (1 - p) · eTwoThree b (-r))`. -/
noncomputable def pureShellTransferWeight (v_min : ℕ) (p : ℝ) (b : ℕ)
    (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  (p : ℂ) * (eTwoThree b (-r)) ^ v_min / (1 - ((1 - p : ℝ) : ℂ) * eTwoThree b (-r))

/-- Exact pure-shell Fourier transfer matrix entry `T_b^{(v_min, p)}(k, j)` mapping `ZMod (3^(b+1))`
pure-shell modes `c_b(j)` to `ZMod (3^(b+2))` pure-shell modes `c_{b+1}(k)`. -/
noncomputable def pureShellTransferEntry (v_min : ℕ) (p : ℝ) (b : ℕ)
    (k : ZMod (3 ^ (b + 2))) (j : ZMod (3 ^ (b + 1))) : ℂ :=
  let j0 : ZMod (2 * 3 ^ (b + 1)) := ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  let j1 : ZMod (2 * 3 ^ (b + 1)) := j0 + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  jacobiHadamardEntry b k j0 * pureShellTransferWeight v_min p b j0 +
    jacobiHadamardEntry b k j1 * pureShellTransferWeight v_min p b j1

/-- Exact polar isometry entry `U_b^{(v_min, p)}(k, j) = T_b^{(v_min, p)}(k, j) / √(K_p(2π j / 3^(b+1)))`. -/
noncomputable def polarIsometryEntry (v_min : ℕ) (p : ℝ) (b : ℕ)
    (k : ZMod (3 ^ (b + 2))) (j : ZMod (3 ^ (b + 1))) : ℂ :=
  pureShellTransferEntry v_min p b k j /
    ((Real.sqrt (tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) : ℝ) : ℂ)

-- Helper lemmas for eTwoThree and 3-adic LTE arithmetic

private theorem two_mul_three_pow_pos_w13 (b : ℕ) : 0 < 2 * 3 ^ (b + 1) := by positivity

private theorem two_mul_three_pow_ne_zero_C_w13 (b : ℕ) : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (two_mul_three_pow_pos_w13 b))

private theorem eTwoThree_eq_exp_ofReal (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    eTwoThree b x = Complex.exp (↑(2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) * Complex.I) := by
  unfold eTwoThree; congr 1; push_cast; ring

private theorem eTwoThree_zero (b : ℕ) : eTwoThree b 0 = 1 := by
  unfold eTwoThree; simp

private theorem eTwoThree_norm (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) : ‖eTwoThree b x‖ = 1 := by
  rw [eTwoThree_eq_exp_ofReal]; exact Complex.norm_exp_ofReal_mul_I _

private theorem eTwoThree_natCast (b n : ℕ) :
    eTwoThree b (n : ZMod (2 * 3 ^ (b + 1))) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ)) := by
  unfold eTwoThree
  have hval : ((n : ZMod (2 * 3 ^ (b + 1))).val) = n % (2 * 3 ^ (b + 1)) :=
    ZMod.val_natCast (n := 2 * 3 ^ (b + 1)) n
  have hdiv : n = (2 * 3 ^ (b + 1)) * (n / (2 * 3 ^ (b + 1))) + n % (2 * 3 ^ (b + 1)) :=
    (Nat.div_add_mod n (2 * 3 ^ (b + 1))).symm
  have hcast : (n : ℂ) = ((2 * 3 ^ (b + 1) : ℕ) : ℂ) * ((n / (2 * 3 ^ (b + 1)) : ℕ) : ℂ) +
      ((n % (2 * 3 ^ (b + 1)) : ℕ) : ℂ) := by exact_mod_cast hdiv
  have hne := two_mul_three_pow_ne_zero_C_w13 b
  have hexp :
      2 * Real.pi * Complex.I * (n : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((n % (2 * 3 ^ (b + 1)) : ℕ) : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) +
          ((n / (2 * 3 ^ (b + 1)) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]; field_simp [hne]; ring
  rw [hval, hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private theorem eTwoThree_add (b : ℕ) (x y : ZMod (2 * 3 ^ (b + 1))) :
    eTwoThree b (x + y) = eTwoThree b x * eTwoThree b y := by
  have hx : ((x.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) = x := ZMod.natCast_zmod_val x
  have hy : ((y.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) = y := ZMod.natCast_zmod_val y
  have hxy : (((x.val + y.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))) = x + y := by push_cast; rw [hx, hy]
  rw [← hxy, eTwoThree_natCast]
  conv_rhs => rw [← hx, ← hy]
  rw [eTwoThree_natCast, eTwoThree_natCast, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem eTwoThree_neg (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    eTwoThree b (-x) = starRingEnd ℂ (eTwoThree b x) := by
  rw [eTwoThree_eq_exp_ofReal, eTwoThree_eq_exp_ofReal]
  have hprod : eTwoThree b (-x) * eTwoThree b x = 1 := by
    rw [← eTwoThree_add, neg_add_cancel, eTwoThree_zero]
  have hconj : starRingEnd ℂ (Complex.exp (↑(2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) * Complex.I)) *
      Complex.exp (↑(2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) * Complex.I) = 1 := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have h0 : ↑(2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) * -Complex.I +
        ↑(2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  rw [← eTwoThree_eq_exp_ofReal, ← eTwoThree_eq_exp_ofReal]
  have hne : eTwoThree b x ≠ 0 := by rw [eTwoThree_eq_exp_ofReal]; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (by rw [hprod, eTwoThree_eq_exp_ofReal, hconj])

private theorem eTwoThree_mul_nat (b : ℕ) (n : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    eTwoThree b ((n : ZMod (2 * 3 ^ (b + 1))) * x) = (eTwoThree b x) ^ n := by
  induction n with
  | zero => simp [eTwoThree_zero]
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, eTwoThree_add, ih, pow_succ]

private theorem eTwoThree_half (b : ℕ) :
    eTwoThree b ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = -1 := by
  rw [eTwoThree_natCast]
  have hne : (3 : ℂ) ^ (b + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((3 ^ (b + 1) : ℕ) : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast; field_simp [hne]
  rw [harg, Complex.exp_pi_mul_I]

private theorem eTwoThree_two_mul (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    eTwoThree b (2 * x) = e3 (b + 1) ((x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
  have h1 : 2 * x = ((2 * x.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [h1, eTwoThree_natCast, e3_natCast]
  congr 1; push_cast
  have hne : (3 : ℂ) ^ (b + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hne]

private theorem eTwoThree_eq_one_iff (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    eTwoThree b x = 1 ↔ x = 0 := by
  constructor
  · intro h
    rw [eTwoThree_eq_exp_ofReal, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hre : 2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_add, Complex.intCast_re, Complex.intCast_im,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hT : ((2 * 3 ^ (b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hxn : (x.val : ℝ) = (n : ℝ) * ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := by
      have hdiv : (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) = (n : ℝ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * ((x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ))
            = 2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := by ring
          _ = (n : ℝ) * (2 * Real.pi) := hre
          _ = 2 * Real.pi * (n : ℝ) := by ring
      exact (div_eq_iff hT).mp hdiv
    have hxlt : (x.val : ℝ) < ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := Nat.cast_lt.mpr x.val_lt
    have hxnn : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
    have hn0 : n = 0 := by
      have hTpos : (0 : ℝ) < ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := by positivity
      have hn_lt1 : (n : ℝ) < 1 := by nlinarith
      have hn_ge0 : (0 : ℝ) ≤ (n : ℝ) := by nlinarith
      have h1 : n < 1 := by exact_mod_cast hn_lt1
      have h2 : 0 ≤ n := by exact_mod_cast hn_ge0
      omega
    rw [hn0, Int.cast_zero, zero_mul] at hxn
    have hxv : x.val = 0 := by exact_mod_cast hxn
    exact ZMod.val_injective _ (by rw [ZMod.val_zero]; exact hxv)
  · rintro rfl; exact eTwoThree_zero b

private theorem sum_eTwoThree_eq (b : ℕ) (r : ZMod (2 * 3 ^ (b + 1))) :
    ∑ t : ZMod (2 * 3 ^ (b + 1)), eTwoThree b (r * t) =
      if r = 0 then ((2 * 3 ^ (b + 1) : ℕ) : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [eTwoThree_zero]
  · simp only [hr, ↓reduceIte]
    have hrot : eTwoThree b r * ∑ t : ZMod (2 * 3 ^ (b + 1)), eTwoThree b (r * t) =
        ∑ t : ZMod (2 * 3 ^ (b + 1)), eTwoThree b (r * t) := by
      rw [Finset.mul_sum]
      let e : ZMod (2 * 3 ^ (b + 1)) ≃ ZMod (2 * 3 ^ (b + 1)) := Equiv.addRight 1
      refine Fintype.sum_equiv e _ _ fun t => ?_
      change eTwoThree b r * eTwoThree b (r * t) = eTwoThree b (r * (t + 1))
      rw [← eTwoThree_add, mul_add, mul_one, add_comm]
    have hne : eTwoThree b r ≠ 1 := fun h => hr ((eTwoThree_eq_one_iff b r).mp h)
    have hfac : (eTwoThree b r - 1) * ∑ t : ZMod (2 * 3 ^ (b + 1)), eTwoThree b (r * t) = 0 := by
      linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

private theorem e3_eq_one_iff_w13 (m : ℕ) (x : ZMod (3 ^ m)) : e3 m x = 1 ↔ x = 0 := by
  constructor
  · intro h
    rw [e3_eq_exp_ofReal, Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hre : 2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hn
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_add, Complex.intCast_re, Complex.intCast_im,
        Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at him
      linarith
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have hT : ((3 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
    have hxn : (x.val : ℝ) = (n : ℝ) * ((3 ^ m : ℕ) : ℝ) := by
      have hdiv : (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ) = (n : ℝ) := by
        apply mul_left_cancel₀ hpi
        calc 2 * Real.pi * ((x.val : ℝ) / ((3 ^ m : ℕ) : ℝ))
            = 2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ) := by ring
          _ = (n : ℝ) * (2 * Real.pi) := hre
          _ = 2 * Real.pi * (n : ℝ) := by ring
      exact (div_eq_iff hT).mp hdiv
    have hxlt : (x.val : ℝ) < ((3 ^ m : ℕ) : ℝ) := Nat.cast_lt.mpr x.val_lt
    have hxnn : (0 : ℝ) ≤ (x.val : ℝ) := Nat.cast_nonneg _
    have hn0 : n = 0 := by
      have hTpos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
      have hn_lt1 : (n : ℝ) < 1 := by nlinarith
      have hn_ge0 : (0 : ℝ) ≤ (n : ℝ) := by nlinarith
      have h1 : n < 1 := by exact_mod_cast hn_lt1
      have h2 : 0 ≤ n := by exact_mod_cast hn_ge0
      omega
    rw [hn0, Int.cast_zero, zero_mul] at hxn
    have hxv : x.val = 0 := by exact_mod_cast hxn
    exact ZMod.val_injective _ (by rw [ZMod.val_zero]; exact hxv)
  · rintro rfl; exact e3_zero m

private theorem e3_neg_w13 (m : ℕ) (x : ZMod (3 ^ m)) : e3 m (-x) = starRingEnd ℂ (e3 m x) := by
  have hprod : e3 m (-x) * e3 m x = 1 := by rw [← e3_add, neg_add_cancel, e3_zero]
  have hconj : starRingEnd ℂ (e3 m x) * e3 m x = 1 := by
    rw [e3_eq_exp_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have h0 : ↑(2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) * -Complex.I +
        ↑(2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hne : e3 m x ≠ 0 := by rw [e3_eq_exp_ofReal]; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (by rw [hprod, hconj])

private theorem sum_e3_eq_w13 (m : ℕ) (x : ZMod (3 ^ m)) :
    ∑ k : ZMod (3 ^ m), e3 m (k * x) = if x = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
  by_cases hx : x = 0
  · subst hx; simp [e3_zero]
  · simp only [hx, ↓reduceIte]
    have hrot : e3 m x * ∑ k : ZMod (3 ^ m), e3 m (k * x) = ∑ k : ZMod (3 ^ m), e3 m (k * x) := by
      rw [Finset.mul_sum]
      let e : ZMod (3 ^ m) ≃ ZMod (3 ^ m) := Equiv.addRight 1
      refine Fintype.sum_equiv e _ _ fun k => ?_
      change e3 m x * e3 m (k * x) = e3 m ((k + 1) * x)
      rw [← e3_add, add_mul, one_mul, add_comm]
    have hne : e3 m x ≠ 1 := fun h => hx ((e3_eq_one_iff_w13 m x).mp h)
    have hfac : (e3 m x - 1) * ∑ k : ZMod (3 ^ m), e3 m (k * x) = 0 := by linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

-- Core 3-adic discrete-log & LTE arithmetic

private theorem four_pow_three_pow_lte_w13 (r : ℕ) :
    ∃ u : ℕ, 4 ^ (3 ^ r) = 1 + 3 ^ (r + 1) * u ∧ u % 3 = 1 := by
  induction r with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ r ih =>
      obtain ⟨u, hu, hmod⟩ := ih
      refine ⟨u + 3 ^ (r + 1) * u ^ 2 + 3 ^ (2 * r + 1) * u ^ 3, ?_, ?_⟩
      · rw [pow_succ 3 r, pow_mul, hu]
        have hpow0 : 3 ^ (r + 2) * u = 3 * (3 ^ (r + 1) * u) := by
          rw [pow_succ' 3 (r + 1)]; ring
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

private theorem four_pow_three_pow_eq_one_w13 (m : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
  have h2 := two_pow_three_pow_eq_neg_one m
  calc (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ 2) ^ (3 ^ m) := by norm_num
    _ = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h2]
    _ = 1 := by norm_num

private theorem four_pow_zmod_add_w13 (m : ℕ) (a c : ZMod (3 ^ m)) :
    (4 : ZMod (3 ^ (m + 1))) ^ (a + c).val =
      (4 : ZMod (3 ^ (m + 1))) ^ a.val * (4 : ZMod (3 ^ (m + 1))) ^ c.val := by
  have hval : (a + c).val = (a.val + c.val) % 3 ^ m := by
    have hc : a + c = ((a.val + c.val : ℕ) : ZMod (3 ^ m)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  rw [hval, ← pow_add (4 : ZMod (3 ^ (m + 1)))]
  set n := a.val + c.val
  conv_rhs => rw [← Nat.div_add_mod n (3 ^ m)]
  rw [pow_add (4 : ZMod (3 ^ (m + 1))), pow_mul (4 : ZMod (3 ^ (m + 1))),
    four_pow_three_pow_eq_one_w13 m, one_pow, one_mul]

private theorem four_pow_zmod_inj_w13 (m : ℕ) {a c : ZMod (3 ^ m)}
    (h : (4 : ZMod (3 ^ (m + 1))) ^ a.val = (4 : ZMod (3 ^ (m + 1))) ^ c.val) : a = c := by
  have hinj := (fourPowMod_bijective_div3 m).1
  apply hinj
  dsimp only
  have hfp : fourPowMod m a = fourPowMod m c := h
  rw [hfp]

private theorem three_mul_tFourIter_add_one_w13 (m k : ℕ) :
    ((3 * (tFourIter m k 0).val + 1 : ℕ) : ZMod (3 ^ (m + 1))) = (4 : ZMod (3 ^ (m + 1))) ^ k := by
  induction k with
  | zero => simp [tFourIter]
  | succ k ih =>
      dsimp only [tFourIter]
      set u := tFourIter m k 0
      have hmod : (4 * u + 1 : ZMod (3 ^ m)).val = (4 * u.val + 1) % 3 ^ m := by
        have hc : (4 * u + 1 : ZMod (3 ^ m)) = ((4 * u.val + 1 : ℕ) : ZMod (3 ^ m)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast]
      have hdiv := Nat.div_add_mod (4 * u.val + 1) (3 ^ m)
      have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
      have h3eq : 3 * ((4 * u.val + 1) % 3 ^ m) + 1 + 3 ^ (m + 1) * ((4 * u.val + 1) / 3 ^ m) =
          4 * (3 * u.val + 1) := by rw [h3p]; nlinarith [hdiv]
      have hcast := congrArg (fun n : ℕ => (n : ZMod (3 ^ (m + 1)))) h3eq
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hcast
      push_cast at hcast
      rw [hmod]
      have hlhs : ((3 * ((4 * u.val + 1) % 3 ^ m) + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
          3 * (((4 * u.val + 1) % 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + 1 := by push_cast; rfl
      have hrhs : (4 : ZMod (3 ^ (m + 1))) * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
          4 * (3 * (u.val : ZMod (3 ^ (m + 1))) + 1) := by push_cast; rfl
      rw [hlhs, hcast, ← hrhs, ih, ← pow_succ']

private theorem tFourIter_threeAdicDlog4_w13 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    tFourIter (b + 2) (threeAdicDlog4 b t).val 0 = (2 : ZMod (3 ^ (b + 2))) ^ t.val := by
  let e := Equiv.ofBijective (fun a : ZMod (3 ^ (b + 2)) => tFourIter (b + 2) a.val 0)
    (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1
  change e (e.symm ((2 : ZMod (3 ^ (b + 2))) ^ t.val)) = (2 : ZMod (3 ^ (b + 2))) ^ t.val
  exact e.apply_symm_apply _

private theorem four_pow_threeAdicDlog4_w13 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    (4 : ZMod (3 ^ (b + 3))) ^ (threeAdicDlog4 b t).val =
      3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1 := by
  have ht4 := tFourIter_threeAdicDlog4_w13 b t
  rw [← three_mul_tFourIter_add_one_w13 (b + 2) (threeAdicDlog4 b t).val, ht4]
  have hval : ((2 : ZMod (3 ^ (b + 2))) ^ t.val).val = 2 ^ t.val % 3 ^ (b + 2) := by
    have hc : (2 : ZMod (3 ^ (b + 2))) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rfl
    rw [hc, ZMod.val_natCast]
  rw [hval]
  have h3p : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
  have hdiv := Nat.div_add_mod (2 ^ t.val) (3 ^ (b + 2))
  have hnat : 3 * (2 ^ t.val % 3 ^ (b + 2)) + 1 + 3 ^ (b + 3) * (2 ^ t.val / 3 ^ (b + 2)) =
      3 * 2 ^ t.val + 1 := by rw [h3p]; nlinarith [hdiv]
  have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hnat
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] at hc
  push_cast at hc ⊢
  exact hc

private theorem two_pow_mod_three_pow_add_w13 (b : ℕ) (t1 t2 : ZMod (2 * 3 ^ (b + 1))) :
    (2 : ZMod (3 ^ (b + 2))) ^ (t1 + t2).val =
      (2 : ZMod (3 ^ (b + 2))) ^ t1.val * (2 : ZMod (3 ^ (b + 2))) ^ t2.val := by
  have hval : (t1 + t2).val = (t1.val + t2.val) % (2 * 3 ^ (b + 1)) := by
    have hc : t1 + t2 = ((t1.val + t2.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  rw [hval, ← pow_add (2 : ZMod (3 ^ (b + 2)))]
  set n := t1.val + t2.val
  conv_rhs => rw [← Nat.div_add_mod n (2 * 3 ^ (b + 1))]
  rw [pow_add (2 : ZMod (3 ^ (b + 2))), pow_mul (2 : ZMod (3 ^ (b + 2))),
    two_pow_two_mul_three_pow_w13 (b + 1), one_pow, one_mul]

private theorem three_mul_two_pow_zmod_add_w13 (b : ℕ) (t1 t2 : ZMod (2 * 3 ^ (b + 1))) :
    (3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ (t1 + t2).val =
      (3 : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ t1.val *
        (2 : ZMod (3 ^ (b + 3))) ^ t2.val) := by
  have h2eq := two_pow_mod_three_pow_add_w13 b t1 t2
  have h3p : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
  have hmod : 2 ^ (t1 + t2).val % 3 ^ (b + 2) = (2 ^ t1.val * 2 ^ t2.val) % 3 ^ (b + 2) := by
    have hv := congrArg ZMod.val h2eq
    have hc1 : (2 : ZMod (3 ^ (b + 2))) ^ (t1 + t2).val =
        ((2 ^ (t1 + t2).val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    have hc2 : (2 : ZMod (3 ^ (b + 2))) ^ t1.val * (2 : ZMod (3 ^ (b + 2))) ^ t2.val =
        ((2 ^ t1.val * 2 ^ t2.val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  have h3mod : (3 * 2 ^ (t1 + t2).val) % 3 ^ (b + 3) = (3 * (2 ^ t1.val * 2 ^ t2.val)) % 3 ^ (b + 3) := by
    rw [h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]
  have hcast : ((3 * 2 ^ (t1 + t2).val : ℕ) : ZMod (3 ^ (b + 3))) =
      ((3 * (2 ^ t1.val * 2 ^ t2.val) : ℕ) : ZMod (3 ^ (b + 3))) := by
    apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h3mod
  push_cast at hcast; exact hcast

private theorem four_pow_mul_three_pow_top_w13 (b c : ℕ) :
    (4 : ZMod (3 ^ (b + 3))) ^ (((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val) =
      1 + ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
  have h4ord := four_pow_three_pow_eq_one_w13 (b + 2)
  have hval_eq : (4 : ZMod (3 ^ (b + 3))) ^ (((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val) =
      (4 : ZMod (3 ^ (b + 3))) ^ (c * 3 ^ (b + 1)) := by
    rw [ZMod.val_natCast]
    set n := c * 3 ^ (b + 1)
    conv_rhs => rw [← Nat.div_add_mod n (3 ^ (b + 2))]
    rw [pow_add (4 : ZMod (3 ^ (b + 3))), pow_mul (4 : ZMod (3 ^ (b + 3))), h4ord, one_pow, one_mul]
  rw [hval_eq, mul_comm c, pow_mul (4 : ZMod (3 ^ (b + 3)))]
  obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w13 (b + 1)
  have h4s : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (b + 1)) =
      1 + ((3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hu
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
    rw [hc]; congr 1
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, mul_three_pow_mod_succ_w13 (b + 2) u, humod, mul_one]
    have hlt : 3 ^ (b + 2) < 3 ^ (b + 3) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact (Nat.mod_eq_of_lt hlt).symm
  rw [h4s]
  let α : ZMod (3 ^ (b + 3)) := ((3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))
  clear hval_eq
  change (1 + α) ^ c = 1 + ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))
  have hsq0 : α ^ 2 = 0 := by
    have hdvd : 3 ^ (b + 3) ∣ 3 ^ (b + 2) * 3 ^ (b + 2) := by
      rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hc : α ^ 2 = ((3 ^ (b + 3) * q : ℕ) : ZMod (3 ^ (b + 3))) := by
      dsimp only [α]; rw [sq, ← Nat.cast_mul, hq]
    rw [hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  induction c with
  | zero => simp
  | succ c ihc =>
      rw [pow_succ (1 + α) c, ihc]
      have hmul : (1 + ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))) * (1 + α) =
          1 + (((c + 1) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) +
          (c : ZMod (3 ^ (b + 3))) * α ^ 2 := by
        dsimp only [α]; push_cast; ring
      rw [hmul, hsq0, mul_zero, add_zero]

private theorem mul_top_three_pow_mod3_w13 (b : ℕ) (a : ZMod (3 ^ (b + 3))) (c : ℕ)
    (ha : a.val % 3 = 1) :
    a * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
      ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
  have hc : a * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
      ((3 ^ (b + 2) * (a.val * c) : ℕ) : ZMod (3 ^ (b + 3))) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  rw [hc]
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast, mul_comm c, mul_three_pow_mod_succ_w13 (b + 2),
    mul_three_pow_mod_succ_w13 (b + 2), Nat.mul_mod, ha, one_mul, Nat.mod_mod]

private theorem threeAdicDlog4_shift_top_w13 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    threeAdicDlog4 b (t + ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
      threeAdicDlog4 b t + (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
  apply four_pow_zmod_inj_w13 (b + 2)
  rw [four_pow_threeAdicDlog4_w13, four_pow_zmod_add_w13, four_pow_threeAdicDlog4_w13,
    four_pow_mul_three_pow_top_w13]
  have hstep_val : ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))).val = 2 * 3 ^ b := by
    have hlt : 2 * 3 ^ b < 2 * 3 ^ (b + 1) := by
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have hpos : 0 < 3 ^ b := by positivity
      omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [three_mul_two_pow_zmod_add_w13, hstep_val]
  obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w13 b
  have h2pow : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ b) =
      1 + ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 3))) := by
    have h4eq : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ b) = (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ b) := by
      rw [pow_mul]; norm_num
    rw [h4eq]
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hu
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc; exact hc
  rw [h2pow]
  have hA_mod3 : (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1).val % 3 = 1 := by
    have hc : 3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1 =
        ((3 * 2 ^ t.val + 1 : ℕ) : ZMod (3 ^ (b + 3))) := by push_cast; rfl
    have h3dvd : 3 ∣ 3 ^ (b + 3) := by rw [pow_succ']; exact dvd_mul_right 3 _
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_add_mod]
  conv_rhs => rw [mul_add, mul_one, mul_top_three_pow_mod3_w13 b _ _ hA_mod3]
  have hexp : (3 : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ t.val *
      (1 + ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 3))))) + 1 =
      (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) +
      ((3 ^ (b + 2) * (2 ^ t.val * u) : ℕ) : ZMod (3 ^ (b + 3))) := by
    have h3p : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
    rw [h3p]; push_cast; ring
  rw [hexp]
  congr 1
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast, mul_comm (2 ^ t.val % 3),
    mul_three_pow_mod_succ_w13 (b + 2), mul_three_pow_mod_succ_w13 (b + 2),
    Nat.mul_mod, humod, mul_one, Nat.mod_mod]

private theorem jacobiHadamardEntry_shift_top_factor (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (par : ℕ) :
    let S : Finset (ZMod (2 * 3 ^ (b + 1))) :=
      Finset.univ.filter (fun t => t.val % 2 = par % 2)
    e3 (b + 2) (k * (((2 ^ (par % 2) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) *
      eTwoThree b (-(r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))) *
      (∑ t ∈ S, e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t))) =
    ∑ t ∈ S, e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t)) := by
  intro S
  set step : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  have hpar_step : ∀ t : ZMod (2 * 3 ^ (b + 1)), (t + step).val % 2 = t.val % 2 := by
    intro t
    have hc : t + step = ((t.val + 2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      dsimp only [step]; push_cast; rw [ZMod.natCast_zmod_val]
    have h2dvd : 2 ∣ 2 * 3 ^ (b + 1) := dvd_mul_right 2 _
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mul_mod_self_left]
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (fun t => t + step) ?_ ?_ ?_ ?_
  · intro t ht
    have htm := (Finset.mem_filter.mp ht).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_step, htm]⟩
  · intro t1 _ t2 _ h; exact add_right_cancel h
  · intro t ht
    have htm := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    refine ⟨t - step, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), sub_add_cancel t step⟩
    have h1 := hpar_step (t - step)
    rw [sub_add_cancel] at h1; linarith
  · intro t ht
    have htm : t.val % 2 = par % 2 := (Finset.mem_filter.mp ht).2
    have h2mod : 2 ^ t.val % 3 = 2 ^ (par % 2) % 3 := by
      have hmod2 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
        intro n; induction n with
        | zero => decide
        | succ n ihn =>
            rw [pow_succ, Nat.mul_mod, ihn]
            by_cases h : n % 2 = 0
            · have h1 : (n + 1) % 2 ≠ 0 := by omega
              simp only [h, h1, ↓reduceIte]
            · have h1 : (n + 1) % 2 = 0 := by omega
              simp only [h, h1, ↓reduceIte]
      rw [hmod2 t.val, hmod2 (par % 2), Nat.mod_mod, htm]
    rw [threeAdicDlog4_shift_top_w13, h2mod, mul_add, e3_add, mul_add, neg_add, eTwoThree_add]
    ring

private theorem e3_top_mul_eTwoThree_top_eq_one_iff (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (c : ℕ) :
    e3 (b + 2) (k * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) *
      eTwoThree b (-(r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))) = 1 ↔
      (k.val * c) % 3 = r.val % 3 := by
  have h1 : e3 (b + 2) (k * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) =
      e3 1 ((k.val * c : ℕ) : ZMod (3 ^ 1)) := by
    have hc : k * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
        (((k.val * c) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [hc, e3_natCast, e3_natCast]
    congr 1; push_cast
    have h3p : (3 : ℂ) ^ (b + 2) = 3 * (3 : ℂ) ^ (b + 1) := by rw [pow_succ']
    have hne : (3 : ℂ) ^ (b + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h3p]; field_simp [hne]
  have h2 : eTwoThree b (-(r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))) =
      e3 1 (-((r.val : ℕ) : ZMod (3 ^ 1))) := by
    rw [eTwoThree_neg, e3_neg_w13]
    congr 1
    have hc : r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) =
        ((r.val * (2 * 3 ^ b) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, eTwoThree_natCast, e3_natCast]
    congr 1; push_cast
    have h3p : (3 : ℂ) ^ (b + 1) = 3 * (3 : ℂ) ^ b := by rw [pow_succ']
    have hne : (3 : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h3p]; field_simp [hne]
  rw [h1, h2, ← e3_add, e3_eq_one_iff_w13]
  constructor
  · intro h
    have hsub : ((k.val * c : ℕ) : ZMod (3 ^ 1)) = ((r.val : ℕ) : ZMod (3 ^ 1)) := by
      linear_combination h
    have hv := congrArg ZMod.val hsub
    rw [ZMod.val_natCast, ZMod.val_natCast, pow_one] at hv; exact hv
  · intro h
    have heq : ((k.val * c : ℕ) : ZMod (3 ^ 1)) = ((r.val : ℕ) : ZMod (3 ^ 1)) := by
      apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast, pow_one]; exact h
    rw [heq, add_neg_cancel]

/-- **EXACT `3`-ADIC STATIONARY-PHASE PARITY LAW & ZERO LEAKAGE (`[JT1A]` + `[JU1A]`, ALL `b : ℕ`)**:
1. Exact `3`-adic shift congruence `u(t + 2 · 3^b) = u(t) + (2^t % 3) · 3^(b+1)`.
2. Exact zero leakage in BOTH directions:
   - `k.val % 3 = 0 → r.val % 3 ≠ 0 → jacobiHadamardEntry b k r = 0`,
   - `k.val % 3 ≠ 0 → r.val % 3 = 0 → jacobiHadamardEntry b k r = 0`.
3. Exact stationary-phase parity sign law (`3 ∤ k, 3 ∤ r`):
   `jacobiHadamardEntry b k (r + 3^(b+1)) = (if k.val % 3 = r.val % 3 then 1 else -1) * jacobiHadamardEntry b k r`. -/
theorem three_adic_stationary_phase_parity_and_zero_leakage (b : ℕ) :
    (∀ t : ZMod (2 * 3 ^ (b + 1)),
      threeAdicDlog4 b (t + ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
        threeAdicDlog4 b t + (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) ∧
    (∀ (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      k.val % 3 = 0 → r.val % 3 ≠ 0 → jacobiHadamardEntry b k r = 0) ∧
    (∀ (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      k.val % 3 ≠ 0 → r.val % 3 = 0 → jacobiHadamardEntry b k r = 0) ∧
    (∀ (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      k.val % 3 ≠ 0 → r.val % 3 ≠ 0 →
      jacobiHadamardEntry b k (r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
        (if k.val % 3 = r.val % 3 then (1 : ℂ) else -1) * jacobiHadamardEntry b k r) := by
  have hsplit : ∀ (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      ∑ t : ZMod (2 * 3 ^ (b + 1)), e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t)) =
      (∑ t ∈ Finset.univ.filter (fun t : ZMod (2 * 3 ^ (b + 1)) => t.val % 2 = 0),
        e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t))) +
      (∑ t ∈ Finset.univ.filter (fun t : ZMod (2 * 3 ^ (b + 1)) => t.val % 2 = 1),
        e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t))) := by
    intro k r
    rw [← Finset.sum_union]
    · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      have := Nat.mod_lt t.val (by decide : 0 < 2); omega
    · rw [Finset.disjoint_filter]; intro t _ h0 h1; omega
  have hkill_par : ∀ (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))) (par : ℕ),
      (k.val * (2 ^ (par % 2) % 3)) % 3 ≠ r.val % 3 →
      ∑ t ∈ Finset.univ.filter (fun t : ZMod (2 * 3 ^ (b + 1)) => t.val % 2 = par % 2),
        e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t)) = 0 := by
    intro k r par hne_mod
    have hrot := jacobiHadamardEntry_shift_top_factor b k r par
    dsimp only at hrot
    have hne1 : e3 (b + 2) (k * (((2 ^ (par % 2) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) *
        eTwoThree b (-(r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))) ≠ 1 := by
      intro h; exact hne_mod ((e3_top_mul_eTwoThree_top_eq_one_iff b k r (2 ^ (par % 2) % 3)).mp h)
    have hfac : (e3 (b + 2) (k * (((2 ^ (par % 2) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) *
        eTwoThree b (-(r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))) - 1) *
        (∑ t ∈ Finset.univ.filter (fun t : ZMod (2 * 3 ^ (b + 1)) => t.val % 2 = par % 2),
          e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t))) = 0 := by
      linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
  refine ⟨threeAdicDlog4_shift_top_w13 b, ?_, ?_, ?_⟩
  · intro k r hk hr
    unfold jacobiHadamardEntry; rw [hsplit]
    have h0 := hkill_par k r 0 (by simp [hk]; exact hr.symm)
    have h1 := hkill_par k r 1 (by simp [Nat.mul_mod, hk]; exact hr.symm)
    simp only [Nat.zero_mod, Nat.one_mod] at h0 h1
    rw [h0, h1, add_zero, mul_zero]
  · intro k r hk hr
    unfold jacobiHadamardEntry; rw [hsplit]
    have h0 := hkill_par k r 0 (by rw [hr]; simp; omega)
    have h1 := hkill_par k r 1 (by rw [hr]; simp; omega)
    simp only [Nat.zero_mod, Nat.one_mod] at h0 h1
    rw [h0, h1, add_zero, mul_zero]
  · intro k r hk hr
    let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
    have hr_mod : (r + h).val % 3 = r.val % 3 := by
      have hc : r + h = ((r.val + 3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
        dsimp only [h]; push_cast; rw [ZMod.natCast_zmod_val]
      have h3dvd : 3 ∣ 2 * 3 ^ (b + 1) := by rw [pow_succ']; exact ⟨2 * 3 ^ b, by ring⟩
      have h3add : ∀ n : ℕ, (n + 3 ^ (b + 1)) % 3 = n % 3 := fun n => by
        rw [pow_succ' 3 b, Nat.add_mul_mod_self_left]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, h3add]
    have hterm : ∀ t : ZMod (2 * 3 ^ (b + 1)),
        e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-((r + h) * t)) =
        (-1 : ℂ) ^ t.val * (e3 (b + 2) (k * threeAdicDlog4 b t) * eTwoThree b (-(r * t))) := by
      intro t
      rw [add_mul, neg_add, eTwoThree_add]
      have hht : eTwoThree b (-(h * t)) = (-1 : ℂ) ^ t.val := by
        rw [eTwoThree_neg]
        have h1 : h * t = ((t.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) * h := by
          calc h * t = t * h := mul_comm h t
            _ = ((t.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) * h := by rw [ZMod.natCast_zmod_val t]
        rw [h1, eTwoThree_mul_nat, eTwoThree_half]
        simp
      rw [hht]; ring
    unfold jacobiHadamardEntry
    rw [hsplit k (r + h), hsplit k r]
    by_cases heq : k.val % 3 = r.val % 3
    · simp only [heq, ↓reduceIte, one_mul]
      have hodd1 := hkill_par k r 1 (by simp; omega)
      have hodd2 := hkill_par k (r + h) 1 (by rw [hr_mod]; simp; omega)
      simp only [Nat.one_mod] at hodd1 hodd2
      rw [hodd1, hodd2, add_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      have hte : t.val % 2 = 0 := (Finset.mem_filter.mp ht).2
      rw [hterm t, (Even.neg_one_pow (Nat.even_iff.mpr hte)), one_mul]
    · simp only [heq, ↓reduceIte]
      have heven1 := hkill_par k r 0 (by simp; omega)
      have heven2 := hkill_par k (r + h) 0 (by rw [hr_mod]; simp; omega)
      simp only [Nat.zero_mod] at heven1 heven2
      rw [heven1, heven2, zero_add, zero_add]
      rw [mul_left_comm (-1 : ℂ)]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hto : t.val % 2 = 1 := (Finset.mem_filter.mp ht).2
      rw [hterm t, (Odd.neg_one_pow (Nat.odd_iff.mpr hto))]

-- Exact 3-adic LTE second-difference cancellation for flat Jacobi-Hadamard modulus!

private theorem four_pow_three_pow_mul_lte_w13 (m q : ℕ) (hq : q % 3 ≠ 0) :
    ∃ w : ℕ, 4 ^ (3 ^ m * q) = 1 + 3 ^ (m + 1) * w ∧ w % 3 ≠ 0 := by
  obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w13 m
  rw [pow_mul, hu]
  have hgen : ∀ n : ℕ, ∃ w : ℕ, (1 + 3 ^ (m + 1) * u) ^ n = 1 + 3 ^ (m + 1) * w ∧ w % 3 = n % 3 := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ n ihn =>
        obtain ⟨w, hw, hwmod⟩ := ihn
        refine ⟨w + u + 3 ^ (m + 1) * w * u, ?_, ?_⟩
        · rw [pow_succ, hw]; ring
        · have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
          obtain ⟨c, hc⟩ := h3dvd
          have heq : w + u + 3 ^ (m + 1) * w * u = (w + u) + 3 * (c * w * u) := by rw [hc]; ring
          rw [heq, Nat.add_mul_mod_self_left, Nat.add_mod, hwmod, humod]
          omega
  obtain ⟨w, hw, hwmod⟩ := hgen q
  exact ⟨w, hw, by rw [hwmod]; exact hq⟩

private theorem factor_out_three_pow_w13 :
    ∀ n : ℕ, n ≠ 0 → ∃ m q : ℕ, n = 3 ^ m * q ∧ q % 3 ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn
      by_cases h3 : n % 3 = 0
      · have hpos : 0 < n / 3 := by omega
        have hlt : n / 3 < n := by omega
        obtain ⟨m, q, hq_eq, hq3⟩ := ih (n / 3) hlt hpos.ne'
        refine ⟨m + 1, q, ?_, hq3⟩
        have hndiv : n = 3 * (n / 3) := by omega
        rw [hndiv, hq_eq, pow_succ', mul_assoc]
      · exact ⟨0, n, by simp, h3⟩

private theorem threeAdicDlog4_second_diff_const_w13 (b : ℕ) (Δ : ZMod (2 * 3 ^ (b + 1)))
    (hΔ : Δ.val % (2 * 3 ^ b) ≠ 0) :
    ∃ (a C : ℕ), a ≤ b ∧ C % 3 ≠ 0 ∧
      ∀ t : ZMod (2 * 3 ^ (b + 1)),
        let step : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ a : ℕ) : ZMod (2 * 3 ^ (b + 1)))
        threeAdicDlog4 b (t + step + Δ) - threeAdicDlog4 b (t + step) =
          (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t) +
            ((((2 ^ t.val * C) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
  have hΔ_pos : 0 < Δ.val := by
    by_contra h0; have hv : Δ.val = 0 := by omega
    rw [hv, Nat.zero_mod] at hΔ; exact hΔ rfl
  -- Choose (a, C) according to parity and 3-adic valuation of Δ.val!
  have hchoose : ∃ a C : ℕ, a ≤ b ∧ C % 3 ≠ 0 ∧
      (3 : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ a) - 1) *
        ((2 : ZMod (3 ^ (b + 3))) ^ Δ.val - 1) =
      ((C * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
    by_cases hodd : Δ.val % 2 = 1
    · -- Δ odd: pick a = b, so 2^(2*3^b) - 1 = 4^(3^b) - 1 = 3^(b+1) * u, and 2^Δ - 1 ≡ 1 (mod 3)!
      obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w13 b
      have h2Δ_mod3 : (2 ^ Δ.val) % 3 = 2 := by
        have hmod2 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
          intro n; induction n with
          | zero => decide
          | succ n ihn =>
              rw [pow_succ, Nat.mul_mod, ihn]
              by_cases h : n % 2 = 0
              · have h1 : (n + 1) % 2 ≠ 0 := by omega
                simp only [h, h1, ↓reduceIte]
              · have h1 : (n + 1) % 2 = 0 := by omega
                simp only [h, h1, ↓reduceIte]
        rw [hmod2 Δ.val]; simp only [show Δ.val % 2 ≠ 0 by omega, ↓reduceIte]
      have h2Δ_ge1 : 1 ≤ 2 ^ Δ.val := Nat.one_le_pow _ 2 (by decide)
      refine ⟨b, u * (2 ^ Δ.val - 1), le_rfl, ?_, ?_⟩
      · rw [Nat.mul_mod, humod, one_mul]; omega
      · have hstep_eq : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ b) - 1 =
            ((3 ^ (b + 1) * u : ℕ) : ZMod (3 ^ (b + 3))) := by
          have h4 : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ b) = (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ b) := by
            rw [pow_mul]; norm_num
          rw [h4]
          have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hu
          rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
          linear_combination hc
        have hΔ_eq : (2 : ZMod (3 ^ (b + 3))) ^ Δ.val - 1 =
            ((2 ^ Δ.val - 1 : ℕ) : ZMod (3 ^ (b + 3))) := by
          rw [Nat.cast_sub h2Δ_ge1]; push_cast; rfl
        rw [hstep_eq, hΔ_eq]
        have h3p : 3 ^ (b + 2) = 3 * 3 ^ (b + 1) := pow_succ' 3 (b + 1)
        rw [h3p]; push_cast; ring
    · -- Δ even: Δ.val = 2 * k, k ≠ 0, 3^b ∤ k!
      have hkeven : Δ.val = 2 * (Δ.val / 2) := by omega
      set k := Δ.val / 2
      have hk_ne : k ≠ 0 := by omega
      obtain ⟨m, q, hkq, hq3⟩ := factor_out_three_pow_w13 k hk_ne
      have hm_lt : m < b := by
        by_contra hge
        have hbm : b ≤ m := Nat.le_of_not_lt hge
        have hdvd : 2 * 3 ^ b ∣ Δ.val := by
          rw [hkeven, hkq]
          obtain ⟨r, hr⟩ := Nat.pow_dvd_pow 3 hbm
          exact ⟨r * q, by rw [hr]; ring⟩
        exact hΔ (Nat.mod_eq_zero_of_dvd hdvd)
      set a := b - 1 - m
      have ha_le : a ≤ b := by omega
      have ham : a + m + 1 = b := by omega
      obtain ⟨w1, hw1, hw1_mod⟩ := four_pow_three_pow_lte_w13 a
      obtain ⟨w2, hw2, hw2_mod⟩ := four_pow_three_pow_mul_lte_w13 m q hq3
      refine ⟨a, w1 * w2, ha_le, ?_, ?_⟩
      · rw [Nat.mul_mod, hw1_mod, one_mul, Nat.mod_mod]; exact hw2_mod
      · have h1 : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ a) - 1 =
            ((3 ^ (a + 1) * w1 : ℕ) : ZMod (3 ^ (b + 3))) := by
          have h4 : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ a) = (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ a) := by
            rw [pow_mul]; norm_num
          rw [h4]
          have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hw1
          rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
          linear_combination hc
        have h2 : (2 : ZMod (3 ^ (b + 3))) ^ Δ.val - 1 =
            ((3 ^ (m + 1) * w2 : ℕ) : ZMod (3 ^ (b + 3))) := by
          have h4 : (2 : ZMod (3 ^ (b + 3))) ^ Δ.val = (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ m * q) := by
            rw [hkeven, hkq, pow_mul]; norm_num
          rw [h4]
          have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hw2
          rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
          linear_combination hc
        rw [h1, h2]
        have hpow : 3 * 3 ^ (a + 1) * 3 ^ (m + 1) = 3 ^ (b + 2) := by
          rw [← pow_succ' 3 (a + 1), ← pow_add]; congr 1; omega
        have hcast := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hpow
        push_cast at hcast ⊢
        calc (3 : ZMod (3 ^ (b + 3))) * ((3 : ZMod (3 ^ (b + 3))) ^ (a + 1) * (w1 : ZMod (3 ^ (b + 3)))) *
              ((3 : ZMod (3 ^ (b + 3))) ^ (m + 1) * (w2 : ZMod (3 ^ (b + 3))))
            = (3 * (3 : ZMod (3 ^ (b + 3))) ^ (a + 1) * (3 : ZMod (3 ^ (b + 3))) ^ (m + 1)) *
              ((w1 : ZMod (3 ^ (b + 3))) * (w2 : ZMod (3 ^ (b + 3)))) := by ring
          _ = (3 : ZMod (3 ^ (b + 3))) ^ (b + 2) * ((w1 : ZMod (3 ^ (b + 3))) * (w2 : ZMod (3 ^ (b + 3)))) := by
                rw [hcast]
          _ = _ := by ring
  obtain ⟨a, C, ha_le, hC3, hprod⟩ := hchoose
  refine ⟨a, C, ha_le, hC3, fun t => ?_⟩
  dsimp only
  set step : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ a : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  have hstep_lt : 2 * 3 ^ a < 2 * 3 ^ (b + 1) := by
    have : 3 ^ a < 3 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    omega
  have hstep_val : step.val = 2 * 3 ^ a := by
    dsimp only [step]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hstep_lt]
  -- Prove the equality by applying 4^(·) in ZMod (3^(b+3))!
  set u0 := threeAdicDlog4 b t
  set u1 := threeAdicDlog4 b (t + Δ)
  set u2 := threeAdicDlog4 b (t + step)
  set u3 := threeAdicDlog4 b (t + step + Δ)
  set top : ZMod (3 ^ (b + 2)) := ((((2 ^ t.val * C) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))
  suffices hsum : u3 + u0 = u2 + (u1 + top) by linear_combination hsum
  apply four_pow_zmod_inj_w13 (b + 2)
  rw [four_pow_zmod_add_w13, four_pow_zmod_add_w13, four_pow_zmod_add_w13,
    four_pow_threeAdicDlog4_w13, four_pow_threeAdicDlog4_w13,
    four_pow_threeAdicDlog4_w13, four_pow_threeAdicDlog4_w13,
    four_pow_mul_three_pow_top_w13]
  -- Rewrite every 3 * 2^(...) using three_mul_two_pow_zmod_add_w13!
  set x : ZMod (3 ^ (b + 3)) := (2 : ZMod (3 ^ (b + 3))) ^ t.val
  set y : ZMod (3 ^ (b + 3)) := (2 : ZMod (3 ^ (b + 3))) ^ Δ.val
  set z : ZMod (3 ^ (b + 3)) := (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ a)
  have h_u1 : (3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ (t + Δ).val = 3 * (x * y) :=
    three_mul_two_pow_zmod_add_w13 b t Δ
  have h_u2 : (3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ (t + step).val = 3 * (x * z) := by
    rw [three_mul_two_pow_zmod_add_w13 b t step, hstep_val]
  have h_u3 : (3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ (t + step + Δ).val = 3 * (x * z * y) := by
    rw [three_mul_two_pow_zmod_add_w13 b (t + step) Δ]
    have hmul : (3 : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ (t + step).val * y) =
        ((3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ (t + step).val) * y := by ring
    rw [hmul, h_u2]; ring
  rw [h_u1, h_u2, h_u3]
  -- Algebraic key: (3 x z y + 1)(3 x + 1) - (3 x z + 1)(3 x y + 1) = x * (3 * (z - 1) * (y - 1))!
  have hdiff : (3 * (x * z * y) + 1) * (3 * x + 1) - (3 * (x * z) + 1) * (3 * (x * y) + 1) =
      x * (3 * (z - 1) * (y - 1)) := by ring
  have hDen_mod3 : ((3 * (x * z) + 1) * (3 * (x * y) + 1)).val % 3 = 1 := by
    have hc : (3 * (x * z) + 1) * (3 * (x * y) + 1) =
        (((3 * (2 ^ t.val * 2 ^ (2 * 3 ^ a)) + 1) * (3 * (2 ^ t.val * 2 ^ Δ.val) + 1) : ℕ) :
          ZMod (3 ^ (b + 3))) := by dsimp only [x, y, z]; push_cast; rfl
    have h3dvd : 3 ∣ 3 ^ (b + 3) := by rw [pow_succ']; exact dvd_mul_right 3 _
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, Nat.mul_add_mod, Nat.mul_add_mod]
  have hrhs_eq : (3 * (x * z) + 1) * ((3 * (x * y) + 1) *
      (1 + ((((2 ^ t.val * C) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))))) =
      (3 * (x * z) + 1) * (3 * (x * y) + 1) +
      ((((2 ^ t.val * C) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
    rw [← mul_assoc, mul_add, mul_one, mul_top_three_pow_mod3_w13 b _ _ hDen_mod3]
  have hx_prod : x * (3 * (z - 1) * (y - 1)) =
      ((((2 ^ t.val * C) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
    rw [hprod]
    have hc : x * ((C * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
        ((3 ^ (b + 2) * (2 ^ t.val * C) : ℕ) : ZMod (3 ^ (b + 3))) := by
      dsimp only [x]; push_cast; ring
    rw [hc]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, mul_comm ((2 ^ t.val * C) % 3),
      mul_three_pow_mod_succ_w13 (b + 2), mul_three_pow_mod_succ_w13 (b + 2), Nat.mod_mod]
  rw [hrhs_eq, ← hx_prod]
  linear_combination hdiff

private theorem jacobiHadamardEntry_norm_sq_flat_w13 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (hk : k.val % 3 ≠ 0) (hr : r.val % 3 ≠ 0) :
    ‖jacobiHadamardEntry b k r‖ ^ 2 = 1 / (4 * ((3 ^ b : ℕ) : ℝ)) := by
  let T : ℕ := 2 * 3 ^ (b + 1)
  have hTpos : (0 : ℝ) < (T : ℝ) := by dsimp only [T]; positivity
  -- Compute ‖J(k, r)‖^2 = (1 / T^2) * Re(∑_{Δ} eTwoThree b (-(r * Δ)) * ∑_t e3 (b+2) (k * (u(t+Δ) - u(t))))!
  have hnsq_C : ((‖jacobiHadamardEntry b k r‖ ^ 2 : ℝ) : ℂ) =
      starRingEnd ℂ (jacobiHadamardEntry b k r) * jacobiHadamardEntry b k r := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hinner_C :
      starRingEnd ℂ (jacobiHadamardEntry b k r) * jacobiHadamardEntry b k r =
      ((T : ℂ) ^ 2)⁻¹ * ∑ Δ : ZMod T, eTwoThree b (-(r * Δ)) *
        ∑ t : ZMod T, e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) := by
    unfold jacobiHadamardEntry
    have hstar_inv : starRingEnd ℂ (((T : ℂ)⁻¹)) = (T : ℂ)⁻¹ := by simp
    rw [map_mul, hstar_inv, map_sum]
    have hprod :
        ((T : ℂ)⁻¹ * ∑ t2 : ZMod T, starRingEnd ℂ (e3 (b + 2) (k * threeAdicDlog4 b t2) *
          eTwoThree b (-(r * t2)))) *
        ((T : ℂ)⁻¹ * ∑ t1 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t1) * eTwoThree b (-(r * t1))) =
        ((T : ℂ) ^ 2)⁻¹ * ∑ t2 : ZMod T, ∑ t1 : ZMod T,
          e3 (b + 2) (k * (threeAdicDlog4 b t1 - threeAdicDlog4 b t2)) *
            eTwoThree b (-(r * (t1 - t2))) := by
      have hfactor : ((T : ℂ)⁻¹ * ∑ t2 : ZMod T, starRingEnd ℂ (e3 (b + 2) (k * threeAdicDlog4 b t2) *
            eTwoThree b (-(r * t2)))) *
          ((T : ℂ)⁻¹ * ∑ t1 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t1) * eTwoThree b (-(r * t1))) =
          ((T : ℂ) ^ 2)⁻¹ * ((∑ t2 : ZMod T, starRingEnd ℂ (e3 (b + 2) (k * threeAdicDlog4 b t2) *
            eTwoThree b (-(r * t2)))) *
          (∑ t1 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t1) * eTwoThree b (-(r * t1)))) := by
        rw [sq, mul_inv]; ring
      rw [hfactor]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [map_mul, ← e3_neg_w13, ← eTwoThree_neg]
      have he3 : e3 (b + 2) (-(k * threeAdicDlog4 b t2)) * e3 (b + 2) (k * threeAdicDlog4 b t1) =
          e3 (b + 2) (k * (threeAdicDlog4 b t1 - threeAdicDlog4 b t2)) := by
        rw [← e3_add]; congr 1; ring
      have he2 : eTwoThree b (-(-(r * t2))) * eTwoThree b (-(r * t1)) =
          eTwoThree b (-(r * (t1 - t2))) := by
        rw [← eTwoThree_add]; congr 1; ring
      calc (e3 (b + 2) (-(k * threeAdicDlog4 b t2)) * eTwoThree b (-(-(r * t2)))) *
            (e3 (b + 2) (k * threeAdicDlog4 b t1) * eTwoThree b (-(r * t1)))
          = (e3 (b + 2) (-(k * threeAdicDlog4 b t2)) * e3 (b + 2) (k * threeAdicDlog4 b t1)) *
            (eTwoThree b (-(-(r * t2))) * eTwoThree b (-(r * t1))) := by ring
        _ = _ := by rw [he3, he2]
    rw [hprod]; congr 1
    -- Reindex t1 = t2 + Δ, then swap sums!
    have hre : ∀ t2 : ZMod T,
        ∑ t1 : ZMod T, e3 (b + 2) (k * (threeAdicDlog4 b t1 - threeAdicDlog4 b t2)) *
          eTwoThree b (-(r * (t1 - t2))) =
        ∑ Δ : ZMod T, e3 (b + 2) (k * (threeAdicDlog4 b (t2 + Δ) - threeAdicDlog4 b t2)) *
          eTwoThree b (-(r * Δ)) := by
      intro t2
      let e : ZMod T ≃ ZMod T := Equiv.addLeft t2
      refine (Fintype.sum_equiv e _ _ fun Δ => ?_).symm
      change e3 (b + 2) (k * (threeAdicDlog4 b (t2 + Δ) - threeAdicDlog4 b t2)) *
          eTwoThree b (-(r * Δ)) =
        e3 (b + 2) (k * (threeAdicDlog4 b (t2 + Δ) - threeAdicDlog4 b t2)) *
          eTwoThree b (-(r * (t2 + Δ - t2)))
      rw [add_sub_cancel_left]
    simp_rw [hre]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Δ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  -- Now prove the inner t-sum vanishes for EVERY Δ with Δ.val % (2 * 3^b) ≠ 0!
  have hvan_Δ : ∀ Δ : ZMod T, Δ.val % (2 * 3 ^ b) ≠ 0 →
      ∑ t : ZMod T, e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) = 0 := by
    intro Δ hΔ
    obtain ⟨a, C, ha_le, hC3, hdiff⟩ := threeAdicDlog4_second_diff_const_w13 b Δ hΔ
    set step : ZMod T := ((2 * 3 ^ a : ℕ) : ZMod T)
    have hpar_step : ∀ t : ZMod T, (t + step).val % 2 = t.val % 2 := by
      intro t
      have hc : t + step = ((t.val + 2 * 3 ^ a : ℕ) : ZMod T) := by
        dsimp only [step]; push_cast; rw [ZMod.natCast_zmod_val]
      have h2dvd : 2 ∣ T := dvd_mul_right 2 _
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mul_mod_self_left]
    have hkill : ∀ par : ℕ,
        ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
          e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) = 0 := by
      intro par
      set c_par : ℕ := (2 ^ (par % 2) * C) % 3
      have hc_ne : c_par ≠ 0 := by
        dsimp only [c_par]; rw [Nat.mul_mod]
        have h2p : 2 ^ (par % 2) % 3 = 1 ∨ 2 ^ (par % 2) % 3 = 2 := by
          rcases (show par % 2 = 0 ∨ par % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
        rcases h2p with h | h <;> rw [h] <;> omega
      set ω : ℂ := e3 (b + 2) (k * ((c_par * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        have h0 := (e3_eq_one_iff_w13 (b + 2) _).mp h1
        have hc : k * ((c_par * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
            ((3 ^ (b + 1) * (k.val * c_par) : ℕ) : ZMod (3 ^ (b + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [hc] at h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero, mul_three_pow_mod_succ_w13 (b + 1)] at hv
        have h3pos : 0 < 3 ^ (b + 1) := by positivity
        have hm0 : (k.val * c_par) % 3 = 0 := by
          have : 3 ^ (b + 1) * ((k.val * c_par) % 3) = 0 := hv
          exact (mul_eq_zero.mp this).resolve_left h3pos.ne'
        have hc_lt : c_par < 3 := Nat.mod_lt _ (by decide)
        rw [Nat.mul_mod] at hm0
        have hk_cases : k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
        have hc_cases : c_par = 1 ∨ c_par = 2 := by omega
        rcases hk_cases with hkv | hkv <;> rcases hc_cases with hcv | hcv <;>
          simp [hkv, hcv] at hm0
      have hrot : ω * ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
            e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) =
          ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
            e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun t => t + step) ?_ ?_ ?_ ?_
        · intro t ht
          have htm := (Finset.mem_filter.mp ht).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_step, htm]⟩
        · intro t1 _ t2 _ h; exact add_right_cancel h
        · intro t ht
          have htm := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
          refine ⟨t - step, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
            sub_add_cancel t step⟩
          have h1 := hpar_step (t - step); rw [sub_add_cancel] at h1; linarith
        · intro t ht
          have htm : t.val % 2 = par % 2 := (Finset.mem_filter.mp ht).2
          have h2mod : (2 ^ t.val * C) % 3 = c_par := by
            dsimp only [c_par]
            have hmod2 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
              intro n; induction n with
              | zero => decide
              | succ n ihn =>
                  rw [pow_succ, Nat.mul_mod, ihn]
                  by_cases h : n % 2 = 0
                  · have h1 : (n + 1) % 2 ≠ 0 := by omega
                    simp only [h, h1, ↓reduceIte]
                  · have h1 : (n + 1) % 2 = 0 := by omega
                    simp only [h, h1, ↓reduceIte]
            rw [Nat.mul_mod, Nat.mul_mod (2 ^ (par % 2)), hmod2 t.val, hmod2 (par % 2), Nat.mod_mod, htm]
          have hd := hdiff t; dsimp only at hd
          rw [hd, h2mod, mul_add, e3_add]; dsimp only [ω]; ring
      have hfac : (ω - 1) * ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
          e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) = 0 := by
        linear_combination hrot
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    have hsplit : ∑ t : ZMod T, e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) =
        (∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = 0),
          e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t))) +
        (∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = 1),
          e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t))) := by
      rw [← Finset.sum_union]
      · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        have := Nat.mod_lt t.val (by decide : 0 < 2); omega
      · rw [Finset.disjoint_filter]; intro t _ h0 h1; omega
    rw [hsplit]
    have h0 := hkill 0; have h1 := hkill 1
    simp only [Nat.zero_mod, Nat.one_mod] at h0 h1
    rw [h0, h1, add_zero]
  -- Reduce ∑_{Δ : ZMod T} to the 3 surviving values Δ ∈ {0, s, 2s} where s = 2 * 3^b!
  let s : ZMod T := ((2 * 3 ^ b : ℕ) : ZMod T)
  have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  have h3b_pos : 0 < 3 ^ b := by positivity
  have hs_val : s.val = 2 * 3 ^ b := by
    dsimp only [s]
    have hlt : 2 * 3 ^ b < T := by dsimp only [T]; omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h2s_val : (s + s).val = 4 * 3 ^ b := by
    have hc : s + s = ((4 * 3 ^ b : ℕ) : ZMod T) := by dsimp only [s]; push_cast; ring
    have hlt : 4 * 3 ^ b < T := by dsimp only [T]; omega
    rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hs_ne0 : (0 : ZMod T) ≠ s := fun h => by
    have := congrArg ZMod.val h; rw [ZMod.val_zero, hs_val] at this; omega
  have h2s_ne0 : (0 : ZMod T) ≠ s + s := fun h => by
    have := congrArg ZMod.val h; rw [ZMod.val_zero, h2s_val] at this; omega
  have hs_ne2s : s ≠ s + s := fun h => by
    have := congrArg ZMod.val h; rw [hs_val, h2s_val] at this; omega
  have hsurv :
      ∑ Δ : ZMod T, eTwoThree b (-(r * Δ)) *
        ∑ t : ZMod T, e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) =
      ∑ t : ZMod T,
        (1 +
          eTwoThree b (-(r * s)) * e3 (b + 2) (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) +
          (eTwoThree b (-(r * s)) * e3 (b + 2) (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))) ^ 2) := by
    have hsub : ∑ Δ ∈ ({0, s, s + s} : Finset (ZMod T)),
          eTwoThree b (-(r * Δ)) *
            ∑ t : ZMod T, e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) =
        ∑ Δ : ZMod T, eTwoThree b (-(r * Δ)) *
          ∑ t : ZMod T, e3 (b + 2) (k * (threeAdicDlog4 b (t + Δ) - threeAdicDlog4 b t)) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun Δ _ hΔ_not => ?_
      have hmod_ne : Δ.val % (2 * 3 ^ b) ≠ 0 := by
        intro h0
        have hlt : Δ.val < 6 * 3 ^ b := by have := Δ.val_lt; dsimp only [T] at this; omega
        have hq_lt : Δ.val / (2 * 3 ^ b) < 3 := Nat.div_lt_of_lt_mul (by linarith)
        have hq : Δ.val / (2 * 3 ^ b) = 0 ∨ Δ.val / (2 * 3 ^ b) = 1 ∨ Δ.val / (2 * 3 ^ b) = 2 := by
          generalize Δ.val / (2 * 3 ^ b) = q at hq_lt; omega
        have hdiv : Δ.val = (2 * 3 ^ b) * (Δ.val / (2 * 3 ^ b)) := by
          have := Nat.div_add_mod Δ.val (2 * 3 ^ b); rw [h0, add_zero] at this; exact this.symm
        apply hΔ_not
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hq with hq | hq | hq
        · left; apply ZMod.val_injective; rw [ZMod.val_zero, hdiv, hq, mul_zero]
        · right; left; apply ZMod.val_injective; rw [hs_val, hdiv, hq, mul_one]
        · right; right; apply ZMod.val_injective; rw [h2s_val, hdiv, hq]; ring
      rw [hvan_Δ Δ hmod_ne, mul_zero]
    rw [← hsub]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hs_ne0, h2s_ne0, hs_ne2s, or_self, not_false_eq_true]
    rw [mul_zero, neg_zero, eTwoThree_zero, one_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h0t : e3 (b + 2) (k * (threeAdicDlog4 b (t + 0) - threeAdicDlog4 b t)) = 1 := by
      rw [add_zero, sub_self, mul_zero, e3_zero]
    have h1t : threeAdicDlog4 b (t + s) - threeAdicDlog4 b t =
        (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
      rw [threeAdicDlog4_shift_top_w13 b t, add_sub_cancel_left]
    have hpar_s : (t + s).val % 2 = t.val % 2 := by
      have hc : t + s = ((t.val + 2 * 3 ^ b : ℕ) : ZMod T) := by
        dsimp only [s]; push_cast; rw [ZMod.natCast_zmod_val]
      have h2dvd : 2 ∣ T := dvd_mul_right 2 _
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mul_mod_self_left]
    have h2mod_s : 2 ^ (t + s).val % 3 = 2 ^ t.val % 3 := by
      have hmod2 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
        intro n; induction n with
        | zero => decide
        | succ n ihn =>
            rw [pow_succ, Nat.mul_mod, ihn]
            by_cases h : n % 2 = 0
            · have h1 : (n + 1) % 2 ≠ 0 := by omega
              simp only [h, h1, ↓reduceIte]
            · have h1 : (n + 1) % 2 = 0 := by omega
              simp only [h, h1, ↓reduceIte]
      rw [hmod2, hmod2, hpar_s]
    have h2t : threeAdicDlog4 b (t + (s + s)) - threeAdicDlog4 b t =
        (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) +
        (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
      rw [← add_assoc, threeAdicDlog4_shift_top_w13 b (t + s), h2mod_s,
        threeAdicDlog4_shift_top_w13 b t]; ring
    rw [h0t, h1t, h2t, mul_add k, e3_add, mul_add r, neg_add, eTwoThree_add]; ring
  -- Evaluate the t-sum: each term is 3 on the surviving parity and 0 on the other!
  have hgeom3 : ∀ t : ZMod T,
      let z := eTwoThree b (-(r * s)) *
        e3 (b + 2) (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))
      1 + z + z ^ 2 = if (k.val * (2 ^ t.val % 3)) % 3 = r.val % 3 then (3 : ℂ) else 0 := by
    intro t; dsimp only
    set z := eTwoThree b (-(r * s)) *
      e3 (b + 2) (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))
    have hz3 : z ^ 3 = 1 := by
      dsimp only [z]; rw [mul_pow]
      have ha : (eTwoThree b (-(r * s))) ^ 3 = 1 := by
        rw [← eTwoThree_mul_nat]
        have h3s : ((3 : ℕ) : ZMod T) * (-(r * s)) = 0 := by
          dsimp only [s]
          have h1 : ((3 : ℕ) : ZMod T) * ((2 * 3 ^ b : ℕ) : ZMod T) = 0 := by
            have hnat : 3 * (2 * 3 ^ b) = T := by dsimp only [T]; rw [h3p]; ring
            have hc : ((3 : ℕ) : ZMod T) * ((2 * 3 ^ b : ℕ) : ZMod T) = ((T : ℕ) : ZMod T) := by
              rw [← Nat.cast_mul, hnat]
            rw [hc, ZMod.natCast_self]
          calc ((3 : ℕ) : ZMod T) * -(r * ((2 * 3 ^ b : ℕ) : ZMod T))
              = -r * (((3 : ℕ) : ZMod T) * ((2 * 3 ^ b : ℕ) : ZMod T)) := by ring
            _ = 0 := by rw [h1, mul_zero]
        rw [h3s, eTwoThree_zero]
      have hb : (e3 (b + 2) (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))) ^ 3 = 1 := by
        have h1 : (e3 (b + 2) (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))) ^ 3 =
            e3 (b + 2) ((3 : ZMod (3 ^ (b + 2))) *
              (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))) := by
          set u := k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))
          rw [show (3 : ZMod (3 ^ (b + 2))) * u = u + u + u by ring, e3_add, e3_add]; ring
        have h0 : (3 : ZMod (3 ^ (b + 2))) *
            (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) = 0 := by
          have h3b2 : (3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) = 0 := by
            have hnat : 3 * 3 ^ (b + 1) = 3 ^ (b + 2) := (pow_succ' 3 (b + 1)).symm
            have hc : (3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
                ((3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 2))) := by
              rw [show (3 : ZMod (3 ^ (b + 2))) = ((3 : ℕ) : ZMod (3 ^ (b + 2))) by rfl, ← Nat.cast_mul, hnat]
            rw [hc, ZMod.natCast_self]
          calc (3 : ZMod (3 ^ (b + 2))) *
                (k * (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))))
              = k * ((2 ^ t.val % 3 : ℕ) : ZMod (3 ^ (b + 2))) *
                ((3 : ZMod (3 ^ (b + 2))) * ((3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) := by push_cast; ring
            _ = 0 := by rw [h3b2, mul_zero]
        rw [h1, h0, e3_zero]
      rw [ha, hb, mul_one]
    by_cases hcond : (k.val * (2 ^ t.val % 3)) % 3 = r.val % 3
    · simp only [hcond, ↓reduceIte]
      have hz1 : z = 1 := by
        dsimp only [z]; rw [mul_comm]
        exact (e3_top_mul_eTwoThree_top_eq_one_iff b k r (2 ^ t.val % 3)).mpr hcond
      rw [hz1]; norm_num
    · simp only [hcond, ↓reduceIte]
      have hzne1 : z ≠ 1 := fun h => hcond ((e3_top_mul_eTwoThree_top_eq_one_iff b k r (2 ^ t.val % 3)).mp
        (by dsimp only [z] at h; rw [mul_comm] at h; exact h))
      have hfac : (z - 1) * (1 + z + z ^ 2) = 0 := by linear_combination hz3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hzne1)
  have hsum_t :
      ∑ t : ZMod T, (if (k.val * (2 ^ t.val % 3)) % 3 = r.val % 3 then (3 : ℂ) else 0) =
        3 * ((3 ^ (b + 1) : ℕ) : ℂ) := by
    set par : ℕ := if k.val % 3 = r.val % 3 then 0 else 1
    have hiff : ∀ t : ZMod T, ((k.val * (2 ^ t.val % 3)) % 3 = r.val % 3) ↔ (t.val % 2 = par) := by
      intro t
      rw [two_pow_mod_three_w13 t.val]; dsimp only [par]
      have hk_cases : k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
      have hr_cases : r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
      have ht_cases : t.val % 2 = 0 ∨ t.val % 2 = 1 := by omega
      rcases ht_cases with htv | htv <;> rcases hk_cases with hkv | hkv <;> rcases hr_cases with hrv | hrv <;>
        simp [htv, hkv, hrv, Nat.mul_mod]
    have hfilt : ∑ t : ZMod T, (if (k.val * (2 ^ t.val % 3)) % 3 = r.val % 3 then (3 : ℂ) else 0) =
        ∑ _t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par), (3 : ℂ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hiff t
    rw [hfilt, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun t : ZMod T => t.val % 2 = par)).card = 3 ^ (b + 1) := by
      calc (Finset.univ.filter (fun t : ZMod T => t.val % 2 = par)).card
          = (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).card := by
            refine Finset.card_bij (fun (t : ZMod T) _ => ((t.val / 2 : ℕ) : ZMod (3 ^ (b + 1)))) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro t1 ht1 t2 ht2 hEq
              have hm1 : t1.val % 2 = par := (Finset.mem_filter.mp ht1).2
              have hm2 : t2.val % 2 = par := (Finset.mem_filter.mp ht2).2
              have hlt1 : t1.val / 2 < 3 ^ (b + 1) := by have := t1.val_lt; dsimp only [T] at this; omega
              have hlt2 : t2.val / 2 < 3 ^ (b + 1) := by have := t2.val_lt; dsimp only [T] at this; omega
              have hv := congrArg ZMod.val hEq
              rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
              exact ZMod.val_injective _ (by omega)
            · intro y _
              have hpar_lt : par < 2 := by dsimp only [par]; split_ifs <;> omega
              have hlt : 2 * y.val + par < T := by have := y.val_lt; dsimp only [T]; omega
              let t : ZMod T := ((2 * y.val + par : ℕ) : ZMod T)
              have htv : t.val = 2 * y.val + par := by dsimp only [t]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
              refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
              rw [htv, show (2 * y.val + par) / 2 = y.val by omega, ZMod.natCast_zmod_val]
        _ = 3 ^ (b + 1) := by simp [ZMod.card]
    rw [hcard, mul_comm]
  -- Combine everything and take Complex.ofReal_injective!
  have hfinal_C : ((‖jacobiHadamardEntry b k r‖ ^ 2 : ℝ) : ℂ) =
      ((1 / (4 * ((3 ^ b : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [hnsq_C, hinner_C, hsurv]
    simp_rw [hgeom3]
    rw [hsum_t]
    dsimp only [T]
    have h3ne : (3 : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast; rw [pow_succ' (3 : ℂ) b]
    field_simp [h3ne]; ring
  exact Complex.ofReal_injective hfinal_C

private theorem threeAdicDlog4_injective_w13 (b : ℕ) : Function.Injective (threeAdicDlog4 b) := by
  intro t1 t2 h
  have h4 : (2 : ZMod (3 ^ (b + 2))) ^ t1.val = (2 : ZMod (3 ^ (b + 2))) ^ t2.val := by
    rw [← tFourIter_threeAdicDlog4_w13 b t1, ← tFourIter_threeAdicDlog4_w13 b t2, h]
  -- So 2^t1.val = 2^t2.val in ZMod (3^(b+2))!
  wlog hle : t1.val ≤ t2.val generalizing t1 t2
  · exact (this h.symm h4.symm (Nat.le_of_not_ge hle)).symm
  have hd_pow : (2 : ZMod (3 ^ (b + 2))) ^ (t2.val - t1.val) = 1 := by
    have hmul : (2 : ZMod (3 ^ (b + 2))) ^ t1.val * (2 : ZMod (3 ^ (b + 2))) ^ (t2.val - t1.val) =
        (2 : ZMod (3 ^ (b + 2))) ^ t1.val * 1 := by
      rw [← pow_add (2 : ZMod (3 ^ (b + 2))), Nat.add_sub_cancel' hle, mul_one]; exact h4.symm
    have hinv := congrArg ((inv2ModThreePow (b + 2)) ^ t1.val * ·) hmul
    have hc : (inv2ModThreePow (b + 2)) ^ t1.val * (2 : ZMod (3 ^ (b + 2))) ^ t1.val = 1 := by
      rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
    rw [← mul_assoc, ← mul_assoc, hc, one_mul, one_mul] at hinv; exact hinv
  have hd_lt : t2.val - t1.val < 2 * 3 ^ (b + 1) := by have := t2.val_lt; omega
  have hd_even : (t2.val - t1.val) % 2 = 0 := by
    have hmod3 : (2 ^ (t2.val - t1.val)) % 3 = 1 := by
      have hv := congrArg ZMod.val hd_pow
      have hc : (2 : ZMod (3 ^ (b + 2))) ^ (t2.val - t1.val) =
          ((2 ^ (t2.val - t1.val) : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
      have h1val : (1 : ZMod (3 ^ (b + 2))).val = 1 := by
        have : Fact (1 < 3 ^ (b + 2)) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
        exact ZMod.val_one (3 ^ (b + 2))
      rw [hc, ZMod.val_natCast, h1val] at hv
      have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have := congrArg (· % 3) hv
      rw [Nat.mod_mod_of_dvd _ h3dvd] at this; exact this
    have hmod2 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
      intro n; induction n with
      | zero => decide
      | succ n ihn =>
          rw [pow_succ, Nat.mul_mod, ihn]
          by_cases h : n % 2 = 0
          · have h1 : (n + 1) % 2 ≠ 0 := by omega
            simp only [h, h1, ↓reduceIte]
          · have h1 : (n + 1) % 2 = 0 := by omega
            simp only [h, h1, ↓reduceIte]
    rw [hmod2] at hmod3; by_contra hne; simp only [hne, ↓reduceIte] at hmod3; omega
  set k := (t2.val - t1.val) / 2
  have hk_lt : k < 3 ^ (b + 1) := by omega
  have h4k : (4 : ZMod (3 ^ (b + 2))) ^ k = 1 := by
    have h2k : 2 * k = t2.val - t1.val := by omega
    rw [← hd_pow, ← h2k, pow_mul]; norm_num
  have hk_eq0 : ((k : ℕ) : ZMod (3 ^ (b + 1))) = 0 := by
    apply four_pow_zmod_inj_w13 (b + 1)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ZMod.val_zero, pow_zero]; exact h4k
  have hkv := congrArg ZMod.val hk_eq0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ZMod.val_zero] at hkv
  exact ZMod.val_injective _ (by omega)

private theorem jacobiHadamardEntry_gram_w13 (b : ℕ) (r1 r2 : ZMod (2 * 3 ^ (b + 1)))
    (hr1 : r1.val % 3 ≠ 0) (hr2 : r2.val % 3 ≠ 0) :
    ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
      starRingEnd ℂ (jacobiHadamardEntry b k r1) * jacobiHadamardEntry b k r2 =
    if r1 = r2 then (3 / 2 : ℂ) else 0 := by
  -- First replace the filtered sum by the full sum over k : ZMod (3^(b+2)) using zero leakage!
  have hfull :
      ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
        starRingEnd ℂ (jacobiHadamardEntry b k r1) * jacobiHadamardEntry b k r2 =
      ∑ k : ZMod (3 ^ (b + 2)),
        starRingEnd ℂ (jacobiHadamardEntry b k r1) * jacobiHadamardEntry b k r2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hk0 : k.val % 3 = 0 := by
      by_contra hne; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
    rw [(three_adic_stationary_phase_parity_and_zero_leakage b).2.1 k r1 hk0 hr1, map_zero, zero_mul]
  rw [hfull]
  let T : ℕ := 2 * 3 ^ (b + 1)
  have hTne : (T : ℂ) ≠ 0 := two_mul_three_pow_ne_zero_C_w13 b
  have hexp :
      ∑ k : ZMod (3 ^ (b + 2)),
        starRingEnd ℂ (jacobiHadamardEntry b k r1) * jacobiHadamardEntry b k r2 =
      ((T : ℂ) ^ 2)⁻¹ * ∑ t1 : ZMod T, ∑ t2 : ZMod T,
        (eTwoThree b (r1 * t1 - r2 * t2)) *
          ∑ k : ZMod (3 ^ (b + 2)), e3 (b + 2) (k * (threeAdicDlog4 b t2 - threeAdicDlog4 b t1)) := by
    unfold jacobiHadamardEntry
    have hterm : ∀ k : ZMod (3 ^ (b + 2)),
        starRingEnd ℂ (((T : ℂ)⁻¹) * ∑ t1 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t1) *
            eTwoThree b (-(r1 * t1))) *
        (((T : ℂ)⁻¹) * ∑ t2 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t2) *
            eTwoThree b (-(r2 * t2))) =
        ((T : ℂ) ^ 2)⁻¹ * ∑ t1 : ZMod T, ∑ t2 : ZMod T,
          eTwoThree b (r1 * t1 - r2 * t2) *
            e3 (b + 2) (k * (threeAdicDlog4 b t2 - threeAdicDlog4 b t1)) := by
      intro k
      have hstar_inv : starRingEnd ℂ ((T : ℂ)⁻¹) = (T : ℂ)⁻¹ := by simp
      rw [map_mul, hstar_inv, map_sum]
      have hfac : ((T : ℂ)⁻¹ * ∑ t1 : ZMod T, starRingEnd ℂ (e3 (b + 2) (k * threeAdicDlog4 b t1) *
            eTwoThree b (-(r1 * t1)))) *
          ((T : ℂ)⁻¹ * ∑ t2 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t2) *
            eTwoThree b (-(r2 * t2))) =
          ((T : ℂ) ^ 2)⁻¹ * ((∑ t1 : ZMod T, starRingEnd ℂ (e3 (b + 2) (k * threeAdicDlog4 b t1) *
            eTwoThree b (-(r1 * t1)))) *
          (∑ t2 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t2) * eTwoThree b (-(r2 * t2)))) := by
        rw [sq, mul_inv]; ring
      rw [hfac]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      rw [map_mul, ← e3_neg_w13, ← eTwoThree_neg]
      have he3 : e3 (b + 2) (-(k * threeAdicDlog4 b t1)) * e3 (b + 2) (k * threeAdicDlog4 b t2) =
          e3 (b + 2) (k * (threeAdicDlog4 b t2 - threeAdicDlog4 b t1)) := by
        rw [← e3_add]; congr 1; ring
      have he2 : eTwoThree b (-(-(r1 * t1))) * eTwoThree b (-(r2 * t2)) =
          eTwoThree b (r1 * t1 - r2 * t2) := by
        rw [← eTwoThree_add]; congr 1; ring
      calc (e3 (b + 2) (-(k * threeAdicDlog4 b t1)) * eTwoThree b (-(-(r1 * t1)))) *
            (e3 (b + 2) (k * threeAdicDlog4 b t2) * eTwoThree b (-(r2 * t2)))
          = (eTwoThree b (-(-(r1 * t1))) * eTwoThree b (-(r2 * t2))) *
            (e3 (b + 2) (-(k * threeAdicDlog4 b t1)) * e3 (b + 2) (k * threeAdicDlog4 b t2)) := by ring
        _ = _ := by rw [he2, he3]
    change ∑ k : ZMod (3 ^ (b + 2)),
        starRingEnd ℂ (((T : ℂ)⁻¹) * ∑ t1 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t1) *
            eTwoThree b (-(r1 * t1))) *
        (((T : ℂ)⁻¹) * ∑ t2 : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b t2) *
            eTwoThree b (-(r2 * t2))) = _
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [← Finset.mul_sum]
  rw [hexp]
  have hinner : ∀ t1 : ZMod T,
      ∑ t2 : ZMod T, eTwoThree b (r1 * t1 - r2 * t2) *
        ∑ k : ZMod (3 ^ (b + 2)), e3 (b + 2) (k * (threeAdicDlog4 b t2 - threeAdicDlog4 b t1)) =
      ((3 ^ (b + 2) : ℕ) : ℂ) * eTwoThree b ((r1 - r2) * t1) := by
    intro t1
    have hsum_k : ∀ t2 : ZMod T,
        eTwoThree b (r1 * t1 - r2 * t2) *
          ∑ k : ZMod (3 ^ (b + 2)), e3 (b + 2) (k * (threeAdicDlog4 b t2 - threeAdicDlog4 b t1)) =
        if t2 = t1 then ((3 ^ (b + 2) : ℕ) : ℂ) * eTwoThree b ((r1 - r2) * t1) else 0 := by
      intro t2
      rw [sum_e3_eq_w13]
      by_cases ht : t2 = t1
      · subst ht; simp only [sub_self, ↓reduceIte, sub_mul]; ring
      · have hne : threeAdicDlog4 b t2 - threeAdicDlog4 b t1 ≠ 0 :=
          sub_ne_zero.mpr (fun h => ht (threeAdicDlog4_injective_w13 b h))
        simp only [ht, hne, ↓reduceIte, mul_zero]
    simp only [hsum_k, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [sum_eTwoThree_eq b (r1 - r2)]
  by_cases hreq : r1 = r2
  · subst hreq
    simp only [sub_self, ↓reduceIte]
    dsimp only [T]; push_cast
    have h3ne : (3 : ℂ) ^ (b + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [pow_succ' (3 : ℂ) (b + 1)]; field_simp [h3ne]
  · have hsub_ne : r1 - r2 ≠ 0 := sub_ne_zero.mpr hreq
    simp only [hreq, hsub_ne, ↓reduceIte, mul_zero]

private theorem sum_zmod_two_mul_three_pow_split_w13 (b : ℕ) (F : ZMod (2 * 3 ^ (b + 1)) → ℂ) :
    ∑ r : ZMod (2 * 3 ^ (b + 1)), F r =
      ∑ j : ZMod (3 ^ (b + 1)),
        (F ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) +
         F (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))))) := by
  let M := 3 ^ (b + 1)
  have h1 : ∑ r ∈ Finset.univ.filter (fun r : ZMod (2 * M) => r.val < M), F r =
      ∑ j : ZMod M, F ((j.val : ℕ) : ZMod (2 * M)) := by
    refine Finset.sum_nbij (fun r => ((r.val : ℕ) : ZMod M)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r1 hr1 r2 hr2 hEq
      have hlt1 : r1.val < M := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2
      have hlt2 : r2.val < M := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2
      have hv := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact ZMod.val_injective _ hv
    · intro j _
      have hlt : j.val < 2 * M := by have := j.val_lt; omega
      let r : ZMod (2 * M) := ((j.val : ℕ) : ZMod (2 * M))
      have hrv : r.val = j.val := by dsimp only [r]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrv]; exact j.val_lt⟩), ?_⟩
      dsimp only; rw [hrv, ZMod.natCast_zmod_val]
    · intro r hr
      have hlt : r.val < M := (Finset.mem_filter.mp hr).2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.natCast_zmod_val]
  have h2 : ∑ r ∈ Finset.univ.filter (fun r : ZMod (2 * M) => ¬ r.val < M), F r =
      ∑ j : ZMod M, F (((j.val : ℕ) : ZMod (2 * M)) + ((M : ℕ) : ZMod (2 * M))) := by
    refine Finset.sum_nbij (fun r => ((r.val - M : ℕ) : ZMod M)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro r1 hr1 r2 hr2 hEq
      have hge1 : M ≤ r1.val := Nat.le_of_not_lt (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2
      have hge2 : M ≤ r2.val := Nat.le_of_not_lt (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2
      have hlt1 : r1.val - M < M := by have := r1.val_lt; omega
      have hlt2 : r2.val - M < M := by have := r2.val_lt; omega
      have hv := congrArg ZMod.val hEq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact ZMod.val_injective _ (by omega)
    · intro j _
      have hlt : j.val + M < 2 * M := by have := j.val_lt; omega
      let r : ZMod (2 * M) := ((j.val + M : ℕ) : ZMod (2 * M))
      have hrv : r.val = j.val + M := by dsimp only [r]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), ?_⟩
      dsimp only; rw [hrv, Nat.add_sub_cancel, ZMod.natCast_zmod_val]
    · intro r hr
      have hge : M ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
      have hlt : r.val - M < M := by have := r.val_lt; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      congr 1; rw [← Nat.cast_add, Nat.sub_add_cancel hge, ZMod.natCast_zmod_val]
  rw [Finset.sum_add_distrib, ← h1, ← h2, ← Finset.sum_union]
  · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]; exact em _
  · rw [Finset.disjoint_filter]; intro r _ h hnot; exact hnot h

private theorem dft3_vMinMarkovOpP_eq_transfer_w13 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ) (δ : ZMod (3 ^ (b + 1)) → ℝ) (hδ : IsPureShell b δ) (k : ZMod (3 ^ (b + 2))) :
    dft3 (b + 2) (fun a => (tFourVec (b + 2) (vMinMarkovOpP v_min p (b + 1) δ) a : ℂ)) k =
      ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
        pureShellTransferEntry v_min p b k j *
          dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) j := by
  let M0 : ℕ := 3 ^ (b + 1)
  let M1 : ℕ := 3 ^ (b + 2)
  let T : ℕ := 2 * M0
  have hr0 : 0 < 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hden_pos : 0 < 1 - (1 - p) ^ T := by
    linarith [pow_lt_one₀ hr0.le hr1 (by positivity : T ≠ 0)]
  -- Step 1: Reindex a -> x = tFourIter (b+2) a.val 0, expand vMinMarkovOpP, reindex y = 2^(v_min+j) * x -> β : ZMod M0!
  let invT4 : ZMod M1 ≃ ZMod M1 :=
    (Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1).symm
  have hstep1 :
      dft3 (b + 2) (fun a => (tFourVec (b + 2) (vMinMarkovOpP v_min p (b + 1) δ) a : ℂ)) k =
      (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) * ∑ s ∈ Finset.range T,
        ((p * (1 - p) ^ s : ℝ) : ℂ) * ∑ β : ZMod M0,
          (tFourVec (b + 1) δ β : ℂ) *
            e3 (b + 2) (k * threeAdicDlog4 b
              (((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T))) := by
    unfold dft3 tFourVec
    have hre_a :
        ∑ a : ZMod M1, (vMinMarkovOpP v_min p (b + 1) δ (tFourIter (b + 2) a.val 0) : ℂ) * e3 (b + 2) (k * a) =
        ∑ x : ZMod M1, (vMinMarkovOpP v_min p (b + 1) δ x : ℂ) * e3 (b + 2) (k * invT4 x) := by
      refine (Fintype.sum_equiv invT4 _ _ fun x => ?_).symm
      have h1 : tFourIter (b + 2) (invT4 x).val 0 = x := by
        let e := Equiv.ofBijective (fun a : ZMod M1 => tFourIter (b + 2) a.val 0)
          (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1
        change e (e.symm x) = x; exact e.apply_symm_apply x
      rw [h1]
    rw [hre_a]
    unfold vMinMarkovOpP
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_sum]
    have hswap :
        ∑ x : ZMod M1,
          ((((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) *
            ∑ s ∈ Finset.range T,
              ((p * (1 - p) ^ s : ℝ) : ℂ) *
                ((if ((2 : ZMod M1) ^ (v_min + s) * x).val % 3 = 1 then
                    δ (((((2 : ZMod M1) ^ (v_min + s) * x).val / 3 : ℕ) : ZMod M0))
                  else 0 : ℝ) : ℂ)) * e3 (b + 2) (k * invT4 x) =
        (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) * ∑ s ∈ Finset.range T,
          ((p * (1 - p) ^ s : ℝ) : ℂ) * ∑ x : ZMod M1,
            ((if ((2 : ZMod M1) ^ (v_min + s) * x).val % 3 = 1 then
                δ (((((2 : ZMod M1) ^ (v_min + s) * x).val / 3 : ℕ) : ZMod M0))
              else 0 : ℝ) : ℂ) * e3 (b + 2) (k * invT4 x) := by
      have hpull : ∀ x : ZMod M1,
          ((((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) *
            ∑ s ∈ Finset.range T,
              ((p * (1 - p) ^ s : ℝ) : ℂ) *
                ((if ((2 : ZMod M1) ^ (v_min + s) * x).val % 3 = 1 then
                    δ (((((2 : ZMod M1) ^ (v_min + s) * x).val / 3 : ℕ) : ZMod M0))
                  else 0 : ℝ) : ℂ)) * e3 (b + 2) (k * invT4 x) =
          (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) *
            ∑ s ∈ Finset.range T,
              ((p * (1 - p) ^ s : ℝ) : ℂ) *
                (((if ((2 : ZMod M1) ^ (v_min + s) * x).val % 3 = 1 then
                    δ (((((2 : ZMod M1) ^ (v_min + s) * x).val / 3 : ℕ) : ZMod M0))
                  else 0 : ℝ) : ℂ) * e3 (b + 2) (k * invT4 x)) := by
        intro x; rw [mul_assoc, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hpull, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
    have hnorm_cast : (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) = (1 - (1 - (p : ℂ)) ^ T)⁻¹ := by
      push_cast; rfl
    have hps_cast : ∀ s, ((p * (1 - p) ^ s : ℝ) : ℂ) = (p : ℂ) * (1 - (p : ℂ)) ^ s := by
      intro s; push_cast; rfl
    rw [← hnorm_cast]
    simp_rw [← hps_cast]
    rw [hswap]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    -- For fixed s, reindex x -> y = 2^(v_min + s) * x, filter y % 3 = 1, reindex y = 3 * tFourIter(b+1, β) + 1!
    let eMul : ZMod M1 ≃ ZMod M1 := Equiv.ofBijective _ (zmod_mul_two_pow_bijective_w13 (b + 2) (v_min + s))
    have hre_y :
        ∑ x : ZMod M1,
          ((if ((2 : ZMod M1) ^ (v_min + s) * x).val % 3 = 1 then
              δ (((((2 : ZMod M1) ^ (v_min + s) * x).val / 3 : ℕ) : ZMod M0))
            else 0 : ℝ) : ℂ) * e3 (b + 2) (k * invT4 x) =
        ∑ y : ZMod M1,
          (if y.val % 3 = 1 then
            (δ ((y.val / 3 : ℕ) : ZMod M0) : ℂ) * e3 (b + 2) (k * invT4 (eMul.symm y))
          else 0) := by
      refine Fintype.sum_equiv eMul _ _ fun x => ?_
      change ((if (eMul x).val % 3 = 1 then δ (((eMul x).val / 3 : ℕ) : ZMod M0) else 0 : ℝ) : ℂ) *
          e3 (b + 2) (k * invT4 x) =
        if (eMul x).val % 3 = 1 then
          (δ (((eMul x).val / 3 : ℕ) : ZMod M0) : ℂ) * e3 (b + 2) (k * invT4 (eMul.symm (eMul x)))
        else 0
      rw [Equiv.symm_apply_apply]
      split_ifs <;> simp
    rw [hre_y, ← Finset.sum_filter]
    -- Bijection β : ZMod M0 ↦ (3 * (tFourIter (b+1) β.val 0).val + 1 : ZMod M1) = 4^β.val!
    have h3p : M1 = 3 * M0 := pow_succ' 3 (b + 1)
    let fβ : ZMod M0 → ZMod M1 := fun β =>
      ((3 * (tFourIter (b + 1) β.val 0).val + 1 : ℕ) : ZMod M1)
    have hfβ_lt : ∀ β : ZMod M0, 3 * (tFourIter (b + 1) β.val 0).val + 1 < M1 := fun β => by
      have := (tFourIter (b + 1) β.val 0).val_lt; omega
    have hfβ_val : ∀ β : ZMod M0, (fβ β).val = 3 * (tFourIter (b + 1) β.val 0).val + 1 := fun β => by
      dsimp only [fβ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hfβ_lt β)]
    refine (Finset.sum_nbij fβ ?_ ?_ ?_ ?_).symm
    · intro β _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfβ_val β]; omega⟩
    · intro β1 _ β2 _ hEq
      have hv := congrArg ZMod.val hEq
      rw [hfβ_val β1, hfβ_val β2] at hv
      have hu : tFourIter (b + 1) β1.val 0 = tFourIter (b + 1) β2.val 0 := ZMod.val_injective _ (by omega)
      exact (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1.1 hu
    · intro y hy
      have hym : y.val % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      have hlt : y.val / 3 < M0 := by have := y.val_lt; omega
      let z : ZMod M0 := ((y.val / 3 : ℕ) : ZMod M0)
      obtain ⟨β, hβ⟩ := (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 1)).2.1.2 z
      dsimp only at hβ
      refine ⟨β, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      apply ZMod.val_injective; rw [hfβ_val β, hβ]
      dsimp only [z]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
    · intro β _
      have hdiv : ((fβ β).val / 3 : ℕ) = (tFourIter (b + 1) β.val 0).val := by
        rw [hfβ_val β]; omega
      rw [hdiv, ZMod.natCast_zmod_val]
      congr 2
      -- Prove invT4 (eMul.symm (fβ β)) = threeAdicDlog4 b (2*β - v_min - s)!
      have hfβ_pow : fβ β = (2 : ZMod M1) ^ (2 * β.val) := by
        dsimp only [fβ]
        rw [three_mul_tFourIter_add_one_w13 (b + 1) β.val, pow_mul]; norm_num
      have hx_pow : eMul.symm (fβ β) =
          (2 : ZMod M1) ^ (((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T)).val := by
        apply eMul.injective
        rw [Equiv.apply_symm_apply, hfβ_pow]
        change (2 : ZMod M1) ^ (2 * β.val) = (2 : ZMod M1) ^ (v_min + s) *
            (2 : ZMod M1) ^ (((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T)).val
        set t : ZMod T := ((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T)
        have h2T : (2 : ZMod M1) ^ T = 1 := two_pow_two_mul_three_pow_w13 (b + 1)
        have hpow_mod : ∀ n : ℕ, (2 : ZMod M1) ^ n = (2 : ZMod M1) ^ (n % T) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n T]
          rw [pow_add (2 : ZMod M1), pow_mul (2 : ZMod M1), h2T, one_pow, one_mul]
        have hsum_mod : (v_min + s + t.val) % T = (2 * β.val) % T := by
          have hc : ((v_min + s + t.val : ℕ) : ZMod T) = ((2 * β.val : ℕ) : ZMod T) := by
            have h1 : ((v_min + s + t.val : ℕ) : ZMod T) = ((v_min : ℕ) : ZMod T) + ((s : ℕ) : ZMod T) + t := by
              rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val]
            rw [h1]; dsimp only [t]; ring
          have hv := congrArg ZMod.val hc
          rw [ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
        rw [← pow_add (2 : ZMod M1), hpow_mod (v_min + s + t.val), hsum_mod, ← hpow_mod]
      rw [hx_pow]; rfl
  -- Step 2: Expand e3 (b+2) (k * threeAdicDlog4 b t) by finite Fourier inversion on ZMod T!
  have hfourier : ∀ t : ZMod T,
      e3 (b + 2) (k * threeAdicDlog4 b t) =
        ∑ r : ZMod T, jacobiHadamardEntry b k r * eTwoThree b (r * t) := by
    intro t
    unfold jacobiHadamardEntry
    have hpull : ∀ r : ZMod T,
        (((T : ℂ)⁻¹) * ∑ u : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b u) * eTwoThree b (-(r * u))) *
          eTwoThree b (r * t) =
        ((T : ℂ)⁻¹) * ∑ u : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b u) * eTwoThree b (r * (t - u)) := by
      intro r; rw [mul_assoc, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [mul_assoc, ← eTwoThree_add]; congr 2; ring
    change _ = ∑ r : ZMod T,
      (((T : ℂ)⁻¹) * ∑ u : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b u) * eTwoThree b (-(r * u))) *
        eTwoThree b (r * t)
    simp_rw [hpull, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ u : ZMod T,
        ∑ r : ZMod T, e3 (b + 2) (k * threeAdicDlog4 b u) * eTwoThree b (r * (t - u)) =
          if u = t then ((T : ℂ)) * e3 (b + 2) (k * threeAdicDlog4 b t) else 0 := by
      intro u
      rw [← Finset.mul_sum]
      have hcomm : ∑ r : ZMod T, eTwoThree b (r * (t - u)) = ∑ r : ZMod T, eTwoThree b ((t - u) * r) :=
        Finset.sum_congr rfl fun r _ => by rw [mul_comm]
      rw [hcomm, sum_eTwoThree_eq]
      by_cases hu : u = t
      · subst hu; simp only [sub_self, ↓reduceIte]; ring
      · have hne : t - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
        simp only [hu, hne, ↓reduceIte, mul_zero]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hTne : (T : ℂ) ≠ 0 := two_mul_three_pow_ne_zero_C_w13 b
    rw [← mul_assoc, inv_mul_cancel₀ hTne, one_mul]
  -- Step 3: Plug hfourier into hstep1, separate sums over s and β!
  rw [hstep1]
  have hgeom : ∀ r : ZMod T,
      (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) *
        ∑ s ∈ Finset.range T, ((p * (1 - p) ^ s : ℝ) : ℂ) * eTwoThree b (-(r * ((s : ℕ) : ZMod T))) =
      (p : ℂ) / (1 - ((1 - p : ℝ) : ℂ) * eTwoThree b (-r)) := by
    intro r
    set w : ℂ := ((1 - p : ℝ) : ℂ) * eTwoThree b (-r)
    have hw_norm : ‖w‖ < 1 := by
      dsimp only [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, eTwoThree_norm, mul_one]
      exact hr1
    have h1mw_ne : 1 - w ≠ 0 := by
      intro h0
      have hw1 : w = 1 := by linear_combination -h0
      rw [hw1, norm_one] at hw_norm; linarith
    have hwT : w ^ T = (((1 - p) ^ T : ℝ) : ℂ) := by
      dsimp only [w]; rw [mul_pow, ← eTwoThree_mul_nat]
      have h0 : ((T : ℕ) : ZMod T) * (-r) = 0 := by rw [ZMod.natCast_self, zero_mul]
      rw [h0, eTwoThree_zero, mul_one]; push_cast; rfl
    have hsum_w : ∑ s ∈ Finset.range T, ((p * (1 - p) ^ s : ℝ) : ℂ) * eTwoThree b (-(r * ((s : ℕ) : ZMod T))) =
        (p : ℂ) * ∑ s ∈ Finset.range T, w ^ s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      have he : eTwoThree b (-(r * ((s : ℕ) : ZMod T))) = (eTwoThree b (-r)) ^ s := by
        rw [show -(r * ((s : ℕ) : ZMod T)) = ((s : ℕ) : ZMod T) * (-r) by ring, eTwoThree_mul_nat]
      rw [he]; dsimp only [w]; rw [mul_pow]; push_cast; ring
    have hgs : (1 - w) * ∑ s ∈ Finset.range T, w ^ s = 1 - w ^ T := by
      have := geom_sum_mul w T
      linear_combination -this
    rw [hsum_w]
    have hden_ne : ((1 - (1 - p) ^ T : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have h1mwT : 1 - w ^ T = ((1 - (1 - p) ^ T : ℝ) : ℂ) := by rw [hwT]; push_cast; rfl
    rw [eq_div_iff h1mw_ne]
    calc (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) * ((p : ℂ) * ∑ s ∈ Finset.range T, w ^ s) * (1 - w)
        = (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) * (p : ℂ) * ((1 - w) * ∑ s ∈ Finset.range T, w ^ s) := by ring
      _ = (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) * (p : ℂ) * ((1 - (1 - p) ^ T : ℝ) : ℂ) := by rw [hgs, h1mwT]
      _ = (p : ℂ) := by field_simp [hden_ne]
  have hcombine :
      (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) * ∑ s ∈ Finset.range T,
        ((p * (1 - p) ^ s : ℝ) : ℂ) * ∑ β : ZMod M0,
          (tFourVec (b + 1) δ β : ℂ) *
            e3 (b + 2) (k * threeAdicDlog4 b
              (((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T))) =
      ∑ r : ZMod T,
        jacobiHadamardEntry b k r * pureShellTransferWeight v_min p b r *
          dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0) := by
    have hinner_β : ∀ s : ℕ,
        ∑ β : ZMod M0,
          (tFourVec (b + 1) δ β : ℂ) *
            e3 (b + 2) (k * threeAdicDlog4 b
              (((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T))) =
        ∑ r : ZMod T,
          jacobiHadamardEntry b k r * (eTwoThree b (-r)) ^ v_min *
            eTwoThree b (-(r * ((s : ℕ) : ZMod T))) *
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0) := by
      intro s
      simp_rw [hfourier, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      unfold dft3; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      have he_split :
          eTwoThree b (r * (((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T))) =
          e3 (b + 1) (((r.val : ℕ) : ZMod M0) * β) * (eTwoThree b (-r)) ^ v_min *
            eTwoThree b (-(r * ((s : ℕ) : ZMod T))) := by
        have harg : r * (((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T)) =
            (2 * (r * ((β.val : ℕ) : ZMod T))) + ((v_min : ℕ) : ZMod T) * (-r) +
              (-(r * ((s : ℕ) : ZMod T))) := by push_cast; ring
        rw [harg, eTwoThree_add, eTwoThree_add, eTwoThree_mul_nat, eTwoThree_two_mul]
        congr 2
        have hcast : (((r * ((β.val : ℕ) : ZMod T)).val : ℕ) : ZMod M0) =
            ((r.val : ℕ) : ZMod M0) * β := by
          have hdvd : M0 ∣ T := dvd_mul_left M0 2
          rw [← zmod_castHom_val_w13 hdvd, map_mul, zmod_castHom_val_w13 hdvd, map_natCast, ZMod.natCast_zmod_val]
        rw [hcast]
      rw [he_split]; ring
    have hinner_mul :
        ∑ s ∈ Finset.range T,
          ((p * (1 - p) ^ s : ℝ) : ℂ) * ∑ β : ZMod M0,
            (tFourVec (b + 1) δ β : ℂ) *
              e3 (b + 2) (k * threeAdicDlog4 b
                (((2 * β.val : ℕ) : ZMod T) - ((v_min : ℕ) : ZMod T) - ((s : ℕ) : ZMod T))) =
        ∑ r : ZMod T, ∑ s ∈ Finset.range T,
          ((p * (1 - p) ^ s : ℝ) : ℂ) *
            (jacobiHadamardEntry b k r * (eTwoThree b (-r)) ^ v_min *
              eTwoThree b (-(r * ((s : ℕ) : ZMod T))) *
              dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0)) := by
      rw [Finset.sum_congr rfl fun s _ => by rw [hinner_β s, Finset.mul_sum], Finset.sum_comm]
    rw [hinner_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfact : ∀ s : ℕ,
        ((p * (1 - p) ^ s : ℝ) : ℂ) *
          (jacobiHadamardEntry b k r * (eTwoThree b (-r)) ^ v_min *
            eTwoThree b (-(r * ((s : ℕ) : ZMod T))) *
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0)) =
        (jacobiHadamardEntry b k r * (eTwoThree b (-r)) ^ v_min *
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0)) *
          (((p * (1 - p) ^ s : ℝ) : ℂ) * eTwoThree b (-(r * ((s : ℕ) : ZMod T)))) := fun _ => by ring
    simp_rw [hfact, ← Finset.mul_sum]
    calc (((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) *
          ((jacobiHadamardEntry b k r * (eTwoThree b (-r)) ^ v_min *
              dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0)) *
            ∑ s ∈ Finset.range T, ((p * (1 - p) ^ s : ℝ) : ℂ) * eTwoThree b (-(r * ((s : ℕ) : ZMod T))))
        = jacobiHadamardEntry b k r *
            ((eTwoThree b (-r)) ^ v_min *
              ((((1 - (1 - p) ^ T : ℝ) : ℂ)⁻¹) *
                ∑ s ∈ Finset.range T, ((p * (1 - p) ^ s : ℝ) : ℂ) * eTwoThree b (-(r * ((s : ℕ) : ZMod T))))) *
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0) := by ring
      _ = jacobiHadamardEntry b k r *
            ((eTwoThree b (-r)) ^ v_min * ((p : ℂ) / (1 - ((1 - p : ℝ) : ℂ) * eTwoThree b (-r)))) *
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0) := by rw [hgeom r]
      _ = jacobiHadamardEntry b k r * pureShellTransferWeight v_min p b r *
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) ((r.val : ℕ) : ZMod M0) := by
            unfold pureShellTransferWeight; ring
  rw [hcombine, sum_zmod_two_mul_three_pow_split_w13]
  have hcollapse : ∀ j : ZMod M0,
      jacobiHadamardEntry b k ((j.val : ℕ) : ZMod T) *
          pureShellTransferWeight v_min p b ((j.val : ℕ) : ZMod T) *
          dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ))
            ((((((j.val : ℕ) : ZMod T)).val : ℕ) : ZMod M0)) +
        jacobiHadamardEntry b k (((j.val : ℕ) : ZMod T) + ((M0 : ℕ) : ZMod T)) *
          pureShellTransferWeight v_min p b (((j.val : ℕ) : ZMod T) + ((M0 : ℕ) : ZMod T)) *
          dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ))
            (((((((j.val : ℕ) : ZMod T) + ((M0 : ℕ) : ZMod T))).val : ℕ) : ZMod M0)) =
      pureShellTransferEntry v_min p b k j * dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) j := by
    intro j
    have hlt0 : j.val < T := by have := j.val_lt; dsimp only [T]; omega
    have hlt1 : j.val + M0 < T := by have := j.val_lt; dsimp only [T]; omega
    have hv0 : (((j.val : ℕ) : ZMod T).val : ℕ) = j.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt0]
    have hv1 : ((((j.val : ℕ) : ZMod T) + ((M0 : ℕ) : ZMod T)).val : ℕ) = j.val + M0 := by
      rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have hc0 : (((((j.val : ℕ) : ZMod T).val : ℕ) : ZMod M0)) = j := by
      rw [hv0, ZMod.natCast_zmod_val]
    have hc1 : ((((((j.val : ℕ) : ZMod T) + ((M0 : ℕ) : ZMod T)).val : ℕ) : ZMod M0)) = j := by
      rw [hv1, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]
    rw [hc0, hc1]; unfold pureShellTransferEntry; dsimp only; ring
  have hsum_col :
      ∑ j : ZMod M0,
        (jacobiHadamardEntry b k ((j.val : ℕ) : ZMod T) *
            pureShellTransferWeight v_min p b ((j.val : ℕ) : ZMod T) *
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ))
              ((((((j.val : ℕ) : ZMod T)).val : ℕ) : ZMod M0)) +
          jacobiHadamardEntry b k (((j.val : ℕ) : ZMod T) + ((M0 : ℕ) : ZMod T)) *
            pureShellTransferWeight v_min p b (((j.val : ℕ) : ZMod T) + ((M0 : ℕ) : ZMod T)) *
            dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ))
              (((((((j.val : ℕ) : ZMod T) + ((M0 : ℕ) : ZMod T))).val : ℕ) : ZMod M0))) =
      ∑ j : ZMod M0,
        pureShellTransferEntry v_min p b k j * dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) j :=
    Finset.sum_congr rfl fun j _ => hcollapse j
  rw [hsum_col]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_).symm
  have hj0 : j.val % 3 = 0 := by
    by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
  rw [dft3_tFourVec_eq_zero_of_dvd_three b δ hδ j hj0, mul_zero]

-- Exact closed-form |T_b(p)_{k, j}|^2 and polar decomposition identities!

private theorem pureShellTransferEntry_norm_sq_w13 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ) (k : ZMod (3 ^ (b + 2))) (j : ZMod (3 ^ (b + 1)))
    (hk : k.val % 3 ≠ 0) (hj : j.val % 3 ≠ 0) :
    ‖pureShellTransferEntry v_min p b k j‖ ^ 2 =
      (1 / ((3 ^ b : ℕ) : ℝ)) *
        (p ^ 2 * (if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then (1 : ℝ) else (1 - p) ^ 2)) /
        (1 - 2 * (1 - p) ^ 2 * Real.cos (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) +
          (1 - p) ^ 4) := by
  let M0 : ℕ := 3 ^ (b + 1)
  let T : ℕ := 2 * M0
  let j0 : ZMod T := ((j.val : ℕ) : ZMod T)
  let h : ZMod T := ((M0 : ℕ) : ZMod T)
  let z : ℂ := eTwoThree b (-j0)
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hj0_val : j0.val = j.val := by
    dsimp only [j0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := j.val_lt; dsimp only [T, M0]; omega)]
  have hj0_mod3 : j0.val % 3 ≠ 0 := by rw [hj0_val]; exact hj
  have hsign := (three_adic_stationary_phase_parity_and_zero_leakage b).2.2.2 k j0 hk hj0_mod3
  rw [hj0_val] at hsign
  have he_j1 : eTwoThree b (-(j0 + h)) = -z := by
    rw [neg_add, eTwoThree_add]
    have hh : eTwoThree b (-h) = -1 := by
      rw [eTwoThree_neg, show h = ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) from rfl, eTwoThree_half]; simp
    rw [hh]; dsimp only [z]; ring
  have hz_norm : ‖z‖ = 1 := eTwoThree_norm b (-j0)
  have h1mrz_ne : 1 - (r : ℂ) * z ≠ 0 := by
    intro h0
    have heq : (r : ℂ) * z = 1 := by linear_combination -h0
    have hn := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz_norm, mul_one, norm_one] at hn
    linarith
  have h1prz_ne : 1 + (r : ℂ) * z ≠ 0 := by
    intro h0
    have heq : (r : ℂ) * z = -1 := by linear_combination h0
    have hn := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz_norm, mul_one, norm_neg, norm_one] at hn
    linarith
  have h1mr2z2_ne : 1 - (r : ℂ) ^ 2 * z ^ 2 ≠ 0 := by
    have hfac : 1 - (r : ℂ) ^ 2 * z ^ 2 = (1 - (r : ℂ) * z) * (1 + (r : ℂ) * z) := by ring
    rw [hfac]; exact mul_ne_zero h1mrz_ne h1prz_ne
  -- Compute pureShellTransferEntry = J(k, j0) * (p * z^v_min / (1 - r^2 z^2)) * (if ... then 2 else 2 * r * z)!
  have hT_eq : pureShellTransferEntry v_min p b k j =
      jacobiHadamardEntry b k j0 *
        ((p : ℂ) * z ^ v_min *
          (if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then (2 : ℂ) else 2 * (r : ℂ) * z) /
          (1 - (r : ℂ) ^ 2 * z ^ 2)) := by
    unfold pureShellTransferEntry pureShellTransferWeight
    dsimp only
    change jacobiHadamardEntry b k j0 * ((p : ℂ) * z ^ v_min / (1 - (r : ℂ) * z)) +
        jacobiHadamardEntry b k (j0 + h) *
          ((p : ℂ) * (eTwoThree b (-(j0 + h))) ^ v_min / (1 - (r : ℂ) * eTwoThree b (-(j0 + h)))) = _
    rw [hsign, he_j1]
    have hneg_pow : (-z) ^ v_min = (-1 : ℂ) ^ v_min * z ^ v_min := by
      rw [show -z = (-1 : ℂ) * z by ring, mul_pow]
    have hneg_val : (-1 : ℂ) ^ v_min = if v_min % 2 = 0 then (1 : ℂ) else -1 := by
      by_cases hv : v_min % 2 = 0
      · simp only [hv, ↓reduceIte]; exact Even.neg_one_pow (Nat.even_iff.mpr hv)
      · simp only [hv, ↓reduceIte]; exact Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
    rw [hneg_pow, hneg_val]
    have hsub_neg : 1 - (r : ℂ) * -z = 1 + (r : ℂ) * z := by ring
    rw [hsub_neg]
    by_cases hkj : k.val % 3 = j.val % 3 <;> by_cases hv : v_min % 2 = 0
    · simp only [hkj, hv, ↓reduceIte, iff_self]; field_simp [h1mrz_ne, h1prz_ne, h1mr2z2_ne]; ring
    · simp only [hkj, hv, ↓reduceIte, true_iff]; field_simp [h1mrz_ne, h1prz_ne, h1mr2z2_ne]; ring
    · simp only [hkj, hv, ↓reduceIte, false_iff, not_true_eq_false]; field_simp [h1mrz_ne, h1prz_ne, h1mr2z2_ne]; ring
    · simp only [hkj, hv, ↓reduceIte, iff_self]; field_simp [h1mrz_ne, h1prz_ne, h1mr2z2_ne]; ring
  -- Compute ‖1 - r^2 z^2‖^2 = 1 - 2 r^2 cos(2π j / M0) + r^4!
  have hden_nsq : ‖1 - (r : ℂ) ^ 2 * z ^ 2‖ ^ 2 =
      1 - 2 * r ^ 2 * Real.cos (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) + r ^ 4 := by
    have hz2 : z ^ 2 = starRingEnd ℂ (e3 (b + 1) j) := by
      dsimp only [z]
      rw [eTwoThree_neg, ← map_pow, ← eTwoThree_mul_nat, show ((2 : ℕ) : ZMod T) * j0 = 2 * j0 by push_cast; rfl,
        eTwoThree_two_mul, hj0_val, ZMod.natCast_zmod_val]
    have he3_re : (starRingEnd ℂ (e3 (b + 1) j)).re = Real.cos (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) := by
      rw [Complex.conj_re, e3_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero]; ring
    have he3_im : (starRingEnd ℂ (e3 (b + 1) j)).im = -Real.sin (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) := by
      rw [Complex.conj_im, e3_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero]; rfl
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz2]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im, Complex.one_im, Complex.mul_im,
      show ((r : ℂ) ^ 2).re = r ^ 2 by norm_cast, show ((r : ℂ) ^ 2).im = 0 by norm_cast,
      he3_re, he3_im]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ))
    linear_combination r ^ 4 * hsc
  rw [hT_eq, norm_mul, mul_pow, jacobiHadamardEntry_norm_sq_flat_w13 b k j0 hk hj0_mod3,
    norm_div, div_pow, norm_mul, norm_mul, norm_pow, hz_norm, one_pow, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0, hden_nsq]
  have hmid : ‖if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then (2 : ℂ) else 2 * (r : ℂ) * z‖ ^ 2 =
      4 * (if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then (1 : ℝ) else r ^ 2) := by
    by_cases hc : k.val % 3 = j.val % 3 ↔ v_min % 2 = 0
    · simp only [hc, ↓reduceIte, Complex.norm_ofNat]; norm_num
    · simp only [hc, ↓reduceIte, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr0, hz_norm, mul_one]; ring
  rw [mul_pow, hmid]
  ring

private theorem polar_column_gram_w13 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (b : ℕ) (j1 j2 : ZMod (3 ^ (b + 1))) (hj1 : j1.val % 3 ≠ 0) (hj2 : j2.val % 3 ≠ 0) :
    ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
      starRingEnd ℂ (pureShellTransferEntry v_min p b k j1) * pureShellTransferEntry v_min p b k j2 =
    if j1 = j2 then
      ((tFourParsevalKernel p (2 * Real.pi * (j1.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) : ℝ) : ℂ)
    else 0 := by
  let M0 : ℕ := 3 ^ (b + 1)
  let T : ℕ := 2 * M0
  let h : ZMod T := ((M0 : ℕ) : ZMod T)
  let a0 : ZMod T := ((j1.val : ℕ) : ZMod T)
  let a1 : ZMod T := a0 + h
  let b0 : ZMod T := ((j2.val : ℕ) : ZMod T)
  let b1 : ZMod T := b0 + h
  have ha0_val : a0.val = j1.val := by dsimp only [a0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := j1.val_lt; dsimp only [T]; omega)]
  have hb0_val : b0.val = j2.val := by dsimp only [b0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := j2.val_lt; dsimp only [T]; omega)]
  have ha1_val : a1.val = j1.val + M0 := by
    dsimp only [a1, a0, h]; rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := j1.val_lt; dsimp only [T]; omega)]
  have hb1_val : b1.val = j2.val + M0 := by
    dsimp only [b1, b0, h]; rw [← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := j2.val_lt; dsimp only [T]; omega)]
  have h3M0 : M0 % 3 = 0 := by
    dsimp only [M0]; rw [pow_succ']; exact Nat.mul_mod_right 3 _
  have ha0_3 : a0.val % 3 ≠ 0 := by rw [ha0_val]; exact hj1
  have hb0_3 : b0.val % 3 ≠ 0 := by rw [hb0_val]; exact hj2
  have ha1_3 : a1.val % 3 ≠ 0 := by rw [ha1_val, Nat.add_mod, h3M0, add_zero, Nat.mod_mod]; exact hj1
  have hb1_3 : b1.val % 3 ≠ 0 := by rw [hb1_val, Nat.add_mod, h3M0, add_zero, Nat.mod_mod]; exact hj2
  have ha0_ne_b1 : a0 ≠ b1 := fun heq => by
    have := congrArg ZMod.val heq; rw [ha0_val, hb1_val] at this; have := j1.val_lt; omega
  have ha1_ne_b0 : a1 ≠ b0 := fun heq => by
    have := congrArg ZMod.val heq; rw [ha1_val, hb0_val] at this; have := j2.val_lt; omega
  have ha0_eq_b0 : a0 = b0 ↔ j1 = j2 := by
    constructor
    · intro heq; apply ZMod.val_injective; have := congrArg ZMod.val heq; rw [ha0_val, hb0_val] at this; exact this
    · rintro rfl; rfl
  have ha1_eq_b1 : a1 = b1 ↔ j1 = j2 := by
    constructor
    · intro heq; apply ZMod.val_injective; have := congrArg ZMod.val heq; rw [ha1_val, hb1_val] at this; omega
    · rintro rfl; rfl
  -- Expand product of two-term sums and apply jacobiHadamardEntry_gram_w13 to all 4 pairs!
  have hexp :
      ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
        starRingEnd ℂ (pureShellTransferEntry v_min p b k j1) * pureShellTransferEntry v_min p b k j2 =
      starRingEnd ℂ (pureShellTransferWeight v_min p b a0) * pureShellTransferWeight v_min p b b0 *
        (∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
          starRingEnd ℂ (jacobiHadamardEntry b k a0) * jacobiHadamardEntry b k b0) +
      starRingEnd ℂ (pureShellTransferWeight v_min p b a0) * pureShellTransferWeight v_min p b b1 *
        (∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
          starRingEnd ℂ (jacobiHadamardEntry b k a0) * jacobiHadamardEntry b k b1) +
      starRingEnd ℂ (pureShellTransferWeight v_min p b a1) * pureShellTransferWeight v_min p b b0 *
        (∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
          starRingEnd ℂ (jacobiHadamardEntry b k a1) * jacobiHadamardEntry b k b0) +
      starRingEnd ℂ (pureShellTransferWeight v_min p b a1) * pureShellTransferWeight v_min p b b1 *
        (∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
          starRingEnd ℂ (jacobiHadamardEntry b k a1) * jacobiHadamardEntry b k b1) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold pureShellTransferEntry; dsimp only
    simp only [map_add, map_mul]
    change (starRingEnd ℂ (jacobiHadamardEntry b k a0) * starRingEnd ℂ (pureShellTransferWeight v_min p b a0) +
        starRingEnd ℂ (jacobiHadamardEntry b k a1) * starRingEnd ℂ (pureShellTransferWeight v_min p b a1)) *
      (jacobiHadamardEntry b k b0 * pureShellTransferWeight v_min p b b0 +
        jacobiHadamardEntry b k b1 * pureShellTransferWeight v_min p b b1) = _
    ring
  rw [hexp, jacobiHadamardEntry_gram_w13 b a0 b0 ha0_3 hb0_3,
    jacobiHadamardEntry_gram_w13 b a0 b1 ha0_3 hb1_3,
    jacobiHadamardEntry_gram_w13 b a1 b0 ha1_3 hb0_3,
    jacobiHadamardEntry_gram_w13 b a1 b1 ha1_3 hb1_3]
  simp only [ha0_ne_b1, ha1_ne_b0, ↓reduceIte, mul_zero, add_zero]
  by_cases hj12 : j1 = j2
  · subst hj12
    have h00 : a0 = b0 := ha0_eq_b0.mpr rfl
    have h11 : a1 = b1 := ha1_eq_b1.mpr rfl
    simp only [h00, h11, ↓reduceIte]
    -- Show (3/2) * (|λ(a0)|^2 + |λ(a1)|^2) = tFourParsevalKernel p (2π j1 / M0)!
    have hnsq0 : starRingEnd ℂ (pureShellTransferWeight v_min p b b0) * pureShellTransferWeight v_min p b b0 =
        ((‖pureShellTransferWeight v_min p b b0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hnsq1 : starRingEnd ℂ (pureShellTransferWeight v_min p b b1) * pureShellTransferWeight v_min p b b1 =
        ((‖pureShellTransferWeight v_min p b b1‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnsq0, hnsq1]
    set z : ℂ := eTwoThree b (-b0)
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hz_norm : ‖z‖ = 1 := eTwoThree_norm b (-b0)
    have he_b1 : eTwoThree b (-b1) = -z := by
      dsimp only [b1]; rw [neg_add, eTwoThree_add]
      have hh : eTwoThree b (-h) = -1 := by
        rw [eTwoThree_neg, show h = ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) from rfl, eTwoThree_half]; simp
      rw [hh]; dsimp only [z]; ring
    have hlam0 : ‖pureShellTransferWeight v_min p b b0‖ ^ 2 = p ^ 2 / ‖1 - (r : ℂ) * z‖ ^ 2 := by
      unfold pureShellTransferWeight
      change ‖(p : ℂ) * z ^ v_min / (1 - (r : ℂ) * z)‖ ^ 2 = _
      rw [norm_div, div_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0,
        norm_pow, hz_norm, one_pow, mul_one]
    have hlam1 : ‖pureShellTransferWeight v_min p b b1‖ ^ 2 = p ^ 2 / ‖1 + (r : ℂ) * z‖ ^ 2 := by
      unfold pureShellTransferWeight
      rw [he_b1]
      change ‖(p : ℂ) * (-z) ^ v_min / (1 - (r : ℂ) * -z)‖ ^ 2 = _
      rw [show 1 - (r : ℂ) * -z = 1 + (r : ℂ) * z by ring,
        norm_div, div_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0,
        norm_pow, norm_neg, hz_norm, one_pow, mul_one]
    have hsum_d : ‖1 - (r : ℂ) * z‖ ^ 2 + ‖1 + (r : ℂ) * z‖ ^ 2 = 2 * (1 + r ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq z
        rw [hz_norm, one_pow, Complex.normSq_apply] at this; linarith
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_im, Complex.add_im, Complex.one_im, Complex.mul_im]
      linear_combination 2 * r ^ 2 * hz2
    have hprod_d : ‖1 - (r : ℂ) * z‖ ^ 2 * ‖1 + (r : ℂ) * z‖ ^ 2 =
        1 - 2 * r ^ 2 * Real.cos (2 * Real.pi * (j1.val : ℝ) / ((M0 : ℕ) : ℝ)) + r ^ 4 := by
      rw [← mul_pow, ← norm_mul, show (1 - (r : ℂ) * z) * (1 + (r : ℂ) * z) = 1 - (r : ℂ) ^ 2 * z ^ 2 by ring]
      have hz2 : z ^ 2 = starRingEnd ℂ (e3 (b + 1) j1) := by
        dsimp only [z]
        rw [eTwoThree_neg, ← map_pow, ← eTwoThree_mul_nat, show ((2 : ℕ) : ZMod T) * b0 = 2 * b0 by push_cast; rfl,
          eTwoThree_two_mul, hb0_val, ZMod.natCast_zmod_val]
      have he3_re : (starRingEnd ℂ (e3 (b + 1) j1)).re = Real.cos (2 * Real.pi * (j1.val : ℝ) / ((M0 : ℕ) : ℝ)) := by
        rw [Complex.conj_re, e3_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero]; ring
      have he3_im : (starRingEnd ℂ (e3 (b + 1) j1)).im = -Real.sin (2 * Real.pi * (j1.val : ℝ) / ((M0 : ℕ) : ℝ)) := by
        rw [Complex.conj_im, e3_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_add, add_zero]; rfl
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz2]
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im, Complex.one_im, Complex.mul_im,
        show ((r : ℂ) ^ 2).re = r ^ 2 by norm_cast, show ((r : ℂ) ^ 2).im = 0 by norm_cast,
        he3_re, he3_im]
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * (j1.val : ℝ) / ((M0 : ℕ) : ℝ))
      linear_combination r ^ 4 * hsc
    have hd1_pos : 0 < ‖1 - (r : ℂ) * z‖ ^ 2 := by
      have hne : 1 - (r : ℂ) * z ≠ 0 := fun h0 => by
        have heq : (r : ℂ) * z = 1 := by linear_combination -h0
        have hn := congrArg norm heq
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz_norm, mul_one, norm_one] at hn
        linarith
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hd2_pos : 0 < ‖1 + (r : ℂ) * z‖ ^ 2 := by
      have hne : 1 + (r : ℂ) * z ≠ 0 := fun h0 => by
        have heq : (r : ℂ) * z = -1 := by linear_combination h0
        have hn := congrArg norm heq
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, hz_norm, mul_one, norm_neg, norm_one] at hn
        linarith
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hreal : (‖pureShellTransferWeight v_min p b b0‖ ^ 2) * (3 / 2 : ℝ) +
        (‖pureShellTransferWeight v_min p b b1‖ ^ 2) * (3 / 2 : ℝ) =
        tFourParsevalKernel p (2 * Real.pi * (j1.val : ℝ) / ((M0 : ℕ) : ℝ)) := by
      rw [hlam0, hlam1]
      unfold tFourParsevalKernel
      have hden_pos : 0 < 1 - 2 * r ^ 2 * Real.cos (2 * Real.pi * (j1.val : ℝ) / ((M0 : ℕ) : ℝ)) + r ^ 4 := by
        rw [← hprod_d]; exact mul_pos hd1_pos hd2_pos
      change p ^ 2 / ‖1 - (r : ℂ) * z‖ ^ 2 * (3 / 2) + p ^ 2 / ‖1 + (r : ℂ) * z‖ ^ 2 * (3 / 2) =
        3 * p ^ 2 * (1 + r ^ 2) / (1 - 2 * r ^ 2 * Real.cos (2 * Real.pi * (j1.val : ℝ) / ((M0 : ℕ) : ℝ)) + r ^ 4)
      set d1 : ℝ := ‖1 - (r : ℂ) * z‖ ^ 2
      set d2 : ℝ := ‖1 + (r : ℂ) * z‖ ^ 2
      have hcomb : p ^ 2 / d1 * (3 / 2) + p ^ 2 / d2 * (3 / 2) =
          (3 * p ^ 2 / 2) * (d1 + d2) / (d1 * d2) := by
        field_simp [hd1_pos.ne', hd2_pos.ne']; ring
      rw [hcomb, hsum_d, hprod_d]; ring
    have h32 : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by norm_num
    rw [← h32, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hreal]
  · have h00 : a0 ≠ b0 := fun h => hj12 (ha0_eq_b0.mp h)
    have h11 : a1 ≠ b1 := fun h => hj12 (ha1_eq_b1.mp h)
    simp only [hj12, h00, h11, ↓reduceIte, mul_zero, add_zero]

/-- **EXACT `3`-ADIC JACOBI–HADAMARD FLATNESS, GRAM ISOMETRY, PURE-SHELL EVOLUTION, & POLAR DECOMPOSITION (`[JT1A]` + `[JU1A]`)**:
For EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, and EVERY `b : ℕ`:
1. **Exact Flat `3`-Adic Jacobi–Hadamard Modulus**:
   `∀ k, r` with `3 ∤ k, 3 ∤ r`: `‖jacobiHadamardEntry b k r‖^2 = 1 / (4 · 3^b)`.
2. **Exact Gram Identity**:
   `∀ r₁, r₂` with `3 ∤ r₁, 3 ∤ r₂`: `∑_{3 ∤ k} conj(J(k, r₁)) · J(k, r₂) = if r₁ = r₂ then 3 / 2 else 0`.
3. **Exact Pure-Shell Evolution**:
   For ANY pure-shell `δ` (`IsPureShell b δ`) and ALL `k : ZMod (3^(b+2))`:
   `dft3 (b + 2) (tFourVec (b + 2) (P_p δ)) k = ∑_{3 ∤ j} T_b(p)_{k, j} · dft3 (b + 1) (tFourVec (b + 1) δ) j`,
   and in particular `vMinPureShellCoeff v_min p (b + 1) k = ∑_{3 ∤ j} T_b(p)_{k, j} · vMinPureShellCoeff v_min p b j`.
4. **Exact Isometric Polar Decomposition `T_b(p) = U_b(p) D_b(p)`**:
   - `pureShellTransferEntry v_min p b k j = polarIsometryEntry v_min p b k j * √(K_p(2π j / 3^(b+1)))`,
   - `∑_{3 ∤ k} conj(U_b(k, j₁)) · U_b(k, j₂) = if j₁ = j₂ then 1 else 0`,
   - Exact two-value quasi-Hadamard modulus (`3 ∤ k, 3 ∤ j`):
     `‖U_b(k, j)‖^2 = 3^{-(b+1)} · (if (k % 3 = j % 3 ↔ v_min % 2 = 0) then 1/(1+(1-p)^2) else (1-p)^2/(1+(1-p)^2)) < 3^{-(b+1)}`! -/
theorem three_adic_jacobi_hadamard_flatness_and_polar_decomposition :
    (∀ (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      k.val % 3 ≠ 0 → r.val % 3 ≠ 0 →
      ‖jacobiHadamardEntry b k r‖ ^ 2 = 1 / (4 * ((3 ^ b : ℕ) : ℝ))) ∧
    (∀ (b : ℕ) (r1 r2 : ZMod (2 * 3 ^ (b + 1))),
      r1.val % 3 ≠ 0 → r2.val % 3 ≠ 0 →
      ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
        starRingEnd ℂ (jacobiHadamardEntry b k r1) * jacobiHadamardEntry b k r2 =
      if r1 = r2 then (3 / 2 : ℂ) else 0) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ (δ : ZMod (3 ^ (b + 1)) → ℝ), IsPureShell b δ →
      ∀ k : ZMod (3 ^ (b + 2)),
        dft3 (b + 2) (fun a => (tFourVec (b + 2) (vMinMarkovOpP v_min p (b + 1) δ) a : ℂ)) k =
          ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
            pureShellTransferEntry v_min p b k j * dft3 (b + 1) (fun a => (tFourVec (b + 1) δ a : ℂ)) j) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ k : ZMod (3 ^ (b + 2)),
      vMinPureShellCoeff v_min p (b + 1) k =
        ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
          pureShellTransferEntry v_min p b k j * vMinPureShellCoeff v_min p b j) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      (∀ (k : ZMod (3 ^ (b + 2))) (j : ZMod (3 ^ (b + 1))),
        pureShellTransferEntry v_min p b k j =
          polarIsometryEntry v_min p b k j *
            ((Real.sqrt (tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) : ℝ) : ℂ)) ∧
      (∀ (j1 j2 : ZMod (3 ^ (b + 1))), j1.val % 3 ≠ 0 → j2.val % 3 ≠ 0 →
        ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
          starRingEnd ℂ (polarIsometryEntry v_min p b k j1) * polarIsometryEntry v_min p b k j2 =
        if j1 = j2 then 1 else 0) ∧
      (∀ (k : ZMod (3 ^ (b + 2))) (j : ZMod (3 ^ (b + 1))), k.val % 3 ≠ 0 → j.val % 3 ≠ 0 →
        ‖polarIsometryEntry v_min p b k j‖ ^ 2 =
          (1 / ((3 ^ (b + 1) : ℕ) : ℝ)) *
            (if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then
              1 / (1 + (1 - p) ^ 2)
            else
              (1 - p) ^ 2 / (1 + (1 - p) ^ 2)) ∧
        ‖polarIsometryEntry v_min p b k j‖ ^ 2 < 1 / ((3 ^ (b + 1) : ℕ) : ℝ))) := by
  refine ⟨jacobiHadamardEntry_norm_sq_flat_w13, jacobiHadamardEntry_gram_w13,
    fun v_min b p hp0 hp1 δ hδ k => dft3_vMinMarkovOpP_eq_transfer_w13 v_min hp0 hp1 b δ hδ k, ?_, ?_⟩
  · intro v_min b p hp0 hp1 k
    unfold vMinPureShellCoeff
    rw [← vMinMarkovOpP_shellDiff3_w13 v_min hp0 hp1 b]
    exact dft3_vMinMarkovOpP_eq_transfer_w13 v_min hp0 hp1 b _
      (vMinSyrMeasureP_shellDiff3_isPureShell_w13 v_min hp0 hp1 b) k
  · intro v_min b p hp0 hp1
    have hKpos : ∀ θ : ℝ, 0 < tFourParsevalKernel p θ := fun θ => by
      have hlo := (tFourParsevalKernel_cone_iff_and_bounds hp0 hp1 θ).2.1
      have hpos : 0 < 3 * p ^ 2 / (1 + (1 - p) ^ 2) := by positivity
      linarith
    refine ⟨?_, ?_, ?_⟩
    · intro k j
      unfold polarIsometryEntry
      have hs_pos : 0 < Real.sqrt (tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) :=
        Real.sqrt_pos.mpr (hKpos _)
      have hs_ne : ((Real.sqrt (tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ))) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr hs_pos.ne'
      exact (div_mul_cancel₀ _ hs_ne).symm
    · intro j1 j2 hj1 hj2
      set s1 : ℝ := Real.sqrt (tFourParsevalKernel p (2 * Real.pi * (j1.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)))
      set s2 : ℝ := Real.sqrt (tFourParsevalKernel p (2 * Real.pi * (j2.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)))
      have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr (hKpos _)
      have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr (hKpos _)
      have hpull :
          ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
            starRingEnd ℂ (polarIsometryEntry v_min p b k j1) * polarIsometryEntry v_min p b k j2 =
          ((s1 : ℂ) * (s2 : ℂ))⁻¹ *
            ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
              starRingEnd ℂ (pureShellTransferEntry v_min p b k j1) * pureShellTransferEntry v_min p b k j2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        unfold polarIsometryEntry
        change starRingEnd ℂ (pureShellTransferEntry v_min p b k j1 / (s1 : ℂ)) *
            (pureShellTransferEntry v_min p b k j2 / (s2 : ℂ)) = _
        rw [map_div₀, Complex.conj_ofReal]; ring
      rw [hpull, polar_column_gram_w13 v_min hp0 hp1 b j1 j2 hj1 hj2]
      by_cases hj12 : j1 = j2
      · subst hj12
        simp only [↓reduceIte]
        have hsq : ((s1 : ℂ) * (s1 : ℂ)) =
            ((tFourParsevalKernel p (2 * Real.pi * (j1.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) : ℝ) : ℂ) := by
          norm_cast; exact Real.mul_self_sqrt (hKpos _).le
        have hne : ((s1 : ℂ) * (s1 : ℂ)) ≠ 0 := by
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs1_pos.ne') (Complex.ofReal_ne_zero.mpr hs1_pos.ne')
        change ((s1 : ℂ) * (s1 : ℂ))⁻¹ * _ = 1
        rw [← hsq, inv_mul_cancel₀ hne]
      · simp only [hj12, ↓reduceIte, mul_zero]
    · intro k j hk hj
      unfold polarIsometryEntry
      set θ : ℝ := 2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)
      have hK_pos : 0 < tFourParsevalKernel p θ := hKpos θ
      have hsq : ‖pureShellTransferEntry v_min p b k j / ((Real.sqrt (tFourParsevalKernel p θ) : ℝ) : ℂ)‖ ^ 2 =
          ‖pureShellTransferEntry v_min p b k j‖ ^ 2 / tFourParsevalKernel p θ := by
        rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt hK_pos.le]
      rw [hsq, pureShellTransferEntry_norm_sq_w13 v_min hp0 hp1 b k j hk hj]
      unfold tFourParsevalKernel
      have hr0 : 0 < 1 - p := by linarith
      have hr1 : 1 - p < 1 := by linarith
      have hden_pos : 0 < 1 - 2 * (1 - p) ^ 2 * Real.cos θ + (1 - p) ^ 4 := by
        have h1 : 0 < (1 - (1 - p) ^ 2) ^ 2 := sq_pos_of_pos (by nlinarith)
        have h2 : 2 * (1 - p) ^ 2 * Real.cos θ ≤ 2 * (1 - p) ^ 2 := by nlinarith [Real.cos_le_one θ]
        linarith [show (1 - (1 - p) ^ 2) ^ 2 = 1 - 2 * (1 - p) ^ 2 + (1 - p) ^ 4 by ring]
      have h1r2_pos : 0 < 1 + (1 - p) ^ 2 := by positivity
      have h3b_pos : (0 : ℝ) < ((3 ^ b : ℕ) : ℝ) := by positivity
      have h3p : ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      set D : ℝ := 1 - 2 * (1 - p) ^ 2 * Real.cos θ + (1 - p) ^ 4
      have hD_ne : D ≠ 0 := hden_pos.ne'
      have heq : (1 / ((3 ^ b : ℕ) : ℝ)) *
            (p ^ 2 * (if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then (1 : ℝ) else (1 - p) ^ 2)) / D /
          (3 * p ^ 2 * (1 + (1 - p) ^ 2) / D) =
          (1 / ((3 ^ (b + 1) : ℕ) : ℝ)) *
            (if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then
              1 / (1 + (1 - p) ^ 2)
            else
              (1 - p) ^ 2 / (1 + (1 - p) ^ 2)) := by
        rw [h3p]
        by_cases hc : k.val % 3 = j.val % 3 ↔ v_min % 2 = 0 <;>
          simp only [hc, ↓reduceIte] <;>
          (field_simp [hD_ne, h1r2_pos.ne', h3b_pos.ne', hp0.ne'])
      refine ⟨heq, ?_⟩
      rw [heq]
      have hfac_lt1 : (if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then
          1 / (1 + (1 - p) ^ 2) else (1 - p) ^ 2 / (1 + (1 - p) ^ 2)) < 1 := by
        by_cases hc : k.val % 3 = j.val % 3 ↔ v_min % 2 = 0
        · simp only [hc, ↓reduceIte]; rw [div_lt_one h1r2_pos]; nlinarith
        · simp only [hc, ↓reduceIte]; rw [div_lt_one h1r2_pos]; linarith
      have h3b1_pos : (0 : ℝ) < 1 / ((3 ^ (b + 1) : ℕ) : ℝ) := by positivity
      nlinarith

-- Exact closed-form row L^2 norm squared & Unconditional L^2 → L^∞ flatness bound!

private theorem sum_tFourParsevalKernel_all_w13 (m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / ((3 ^ m : ℕ) : ℝ)) *
      ∑ j : ZMod (3 ^ m), tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) =
    apCriticalityLambda 3 p * ((1 + (1 - p) ^ (2 * 3 ^ m)) / (1 - (1 - p) ^ (2 * 3 ^ m))) := by
  -- Apply vMinMarkovOpP_l2_eq_tFour_parseval_w13 to the unit-L^2 Dirac delta δ0(u) = if u = 0 then 1 else 0!
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_pos : 0 < 1 - r ^ (2 * 3 ^ m) := by
    linarith [pow_lt_one₀ hr0.le hr1 (by positivity : 2 * 3 ^ m ≠ 0)]
  let δ0 : ZMod (3 ^ m) → ℝ := fun u => if u = 0 then 1 else 0
  have hdft_one : ∀ j : ZMod (3 ^ m), dft3 m (fun a => (tFourVec m δ0 a : ℂ)) j = 1 := by
    intro j; unfold dft3 tFourVec
    have h0 : ∀ a : ZMod (3 ^ m), tFourIter m a.val 0 = 0 ↔ a = 0 := by
      intro a
      have hinj := (tFourIter_eq_fourPowMod_div3_and_full_cycle m).2.1.1
      constructor
      · intro h; exact hinj (by simpa [tFourIter] using h)
      · rintro rfl; simp [tFourIter]
    have hterm : ∀ a : ZMod (3 ^ m), (δ0 (tFourIter m a.val 0) : ℂ) * e3 m (j * a) =
        if a = 0 then 1 else 0 := by
      intro a; dsimp only [δ0]
      by_cases ha : a = 0
      · subst ha; simp [tFourIter, e3_zero]
      · have hne : tFourIter m a.val 0 ≠ 0 := fun h => ha ((h0 a).mp h)
        simp [ha, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpars := shiftedMarkovOpP_l2_eq_tFour_parseval hp0 hp1 m δ0
  simp_rw [hdft_one, norm_one, one_pow, one_mul] at hpars
  -- Directly compute shiftedMarkovOpP p m δ0 x for all x : ZMod (3^(m+1))!
  -- Notice (2^j * x).val % 3 = 1 ∧ (2^j * x).val / 3 = 0 ↔ 2^j * x = 1 in ZMod (3^(m+1))!
  have hcond_iff : ∀ y : ZMod (3 ^ (m + 1)),
      (y.val % 3 = 1 ∧ ((y.val / 3 : ℕ) : ZMod (3 ^ m)) = 0) ↔ y = 1 := by
    intro y
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have h1val : (1 : ZMod (3 ^ (m + 1))).val = 1 := by
      have : Fact (1 < 3 ^ (m + 1)) := ⟨by have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega⟩
      exact ZMod.val_one (3 ^ (m + 1))
    constructor
    · rintro ⟨hm, hd⟩
      have hlt : y.val / 3 < 3 ^ m := by have := y.val_lt; omega
      have hv := congrArg ZMod.val hd
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv
      exact ZMod.val_injective _ (by rw [h1val]; omega)
    · rintro rfl; rw [h1val]; simp
  -- Every x = 2^(-j) has a UNIQUE j ∈ range(2*3^m) with 2^j * x = 1, giving p * r^j / (1 - r^(2*3^m))!
  -- Wait: simpler! Just sum ∑_x (shiftedMarkovOpP p m δ0 x)^2 over the orbit x = (inv2)^j (j < 2*3^m)!
  have h2_inj : ∀ j1 j2 : ℕ, j1 < 2 * 3 ^ m → j2 < 2 * 3 ^ m →
      (inv2ModThreePow (m + 1)) ^ j1 = (inv2ModThreePow (m + 1)) ^ j2 → j1 = j2 := by
    intro j1 j2 hj1 hj2 hEq
    wlog hle : j1 ≤ j2 generalizing j1 j2
    · exact (this j2 j1 hj2 hj1 hEq.symm (Nat.le_of_not_ge hle)).symm
    have hpow2 : (2 : ZMod (3 ^ (m + 1))) ^ (j2 - j1) = 1 := by
      have hmul := congrArg ((2 : ZMod (3 ^ (m + 1))) ^ j2 * ·) hEq
      have hcancel : ∀ k : ℕ, (2 : ZMod (3 ^ (m + 1))) ^ k * (inv2ModThreePow (m + 1)) ^ k = 1 := fun k => by
        rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      rw [hcancel j2] at hmul
      have hsplit : (2 : ZMod (3 ^ (m + 1))) ^ j2 * (inv2ModThreePow (m + 1)) ^ j1 =
          (2 : ZMod (3 ^ (m + 1))) ^ (j2 - j1) := by
        conv_lhs => rw [show j2 = (j2 - j1) + j1 by omega]
        rw [pow_add (2 : ZMod (3 ^ (m + 1))), mul_assoc, hcancel j1, mul_one]
      rw [hsplit] at hmul; exact hmul
    have hd_even : (j2 - j1) % 2 = 0 := by
      have hmod3 : (2 ^ (j2 - j1)) % 3 = 1 := by
        have hv := congrArg ZMod.val hpow2
        have hc : (2 : ZMod (3 ^ (m + 1))) ^ (j2 - j1) = ((2 ^ (j2 - j1) : ℕ) : ZMod (3 ^ (m + 1))) := by
          push_cast; rfl
        have h1val : (1 : ZMod (3 ^ (m + 1))).val = 1 := by
          have : Fact (1 < 3 ^ (m + 1)) := ⟨by have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide); omega⟩
          exact ZMod.val_one (3 ^ (m + 1))
        rw [hc, ZMod.val_natCast, h1val] at hv
        have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have := congrArg (· % 3) hv; rw [Nat.mod_mod_of_dvd _ h3dvd] at this; exact this
      have hmod2 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
        intro n; induction n with
        | zero => decide
        | succ n ihn =>
            rw [pow_succ, Nat.mul_mod, ihn]
            by_cases h : n % 2 = 0
            · have h1 : (n + 1) % 2 ≠ 0 := by omega
              simp only [h, h1, ↓reduceIte]
            · have h1 : (n + 1) % 2 = 0 := by omega
              simp only [h, h1, ↓reduceIte]
      rw [hmod2] at hmod3; by_contra hne; simp only [hne, ↓reduceIte] at hmod3; omega
    set k := (j2 - j1) / 2
    have hk_lt : k < 3 ^ m := by omega
    have h4k : (4 : ZMod (3 ^ (m + 1))) ^ k = 1 := by
      rw [← hpow2, show j2 - j1 = 2 * k by omega, pow_mul]; norm_num
    have hk0 : ((k : ℕ) : ZMod (3 ^ m)) = 0 := by
      apply four_pow_zmod_inj_w13 m
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ZMod.val_zero, pow_zero]; exact h4k
    have hkv := congrArg ZMod.val hk0
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ZMod.val_zero] at hkv; omega
  have hval_on_orb : ∀ j : ℕ, j < 2 * 3 ^ m →
      shiftedMarkovOpP p m δ0 ((inv2ModThreePow (m + 1)) ^ j) =
        ((1 - r ^ (2 * 3 ^ m))⁻¹) * (p * r ^ j) := by
    intro j hj
    unfold shiftedMarkovOpP; congr 1
    have hterm : ∀ i ∈ Finset.range (2 * 3 ^ m),
        p * (1 - p) ^ i *
          (if ((2 : ZMod (3 ^ (m + 1))) ^ i * (inv2ModThreePow (m + 1)) ^ j).val % 3 = 1 then
            δ0 (((((2 : ZMod (3 ^ (m + 1))) ^ i * (inv2ModThreePow (m + 1)) ^ j).val / 3 : ℕ) : ZMod (3 ^ m)))
          else 0) =
        if i = j then p * r ^ j else 0 := by
      intro i hi
      have hi_lt : i < 2 * 3 ^ m := Finset.mem_range.mp hi
      have heq_iff : (2 : ZMod (3 ^ (m + 1))) ^ i * (inv2ModThreePow (m + 1)) ^ j = 1 ↔ i = j := by
        constructor
        · intro h1
          have hmul := congrArg ((inv2ModThreePow (m + 1)) ^ i * ·) h1
          have hcancel : (inv2ModThreePow (m + 1)) ^ i * (2 : ZMod (3 ^ (m + 1))) ^ i = 1 := by
            rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
          rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
          exact (h2_inj i j hi_lt hj hmul.symm)
        · rintro rfl; rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      set y := (2 : ZMod (3 ^ (m + 1))) ^ i * (inv2ModThreePow (m + 1)) ^ j
      by_cases hij : i = j
      · have hy1 : y = 1 := heq_iff.mpr hij
        have ⟨hm, hd⟩ := (hcond_iff y).mpr hy1
        simp only [hij, hm, hd, δ0, ↓reduceIte, mul_one]; dsimp only [r]
      · have hyne : y ≠ 1 := fun h => hij (heq_iff.mp h)
        simp only [hij, ↓reduceIte]
        by_cases hm : y.val % 3 = 1
        · have hdne : ((y.val / 3 : ℕ) : ZMod (3 ^ m)) ≠ 0 := fun hd => hyne ((hcond_iff y).mp ⟨hm, hd⟩)
          simp only [hm, hdne, δ0, ↓reduceIte, mul_zero]
        · simp only [hm, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm]; simp only [Finset.sum_ite_eq', Finset.mem_range.mpr hj, ↓reduceIte]
  have hval_off_orb : ∀ x : ZMod (3 ^ (m + 1)),
      (∀ j ∈ Finset.range (2 * 3 ^ m), x ≠ (inv2ModThreePow (m + 1)) ^ j) →
      shiftedMarkovOpP p m δ0 x = 0 := by
    intro x hx
    unfold shiftedMarkovOpP
    have hsum0 : ∑ i ∈ Finset.range (2 * 3 ^ m),
        p * (1 - p) ^ i *
          (if ((2 : ZMod (3 ^ (m + 1))) ^ i * x).val % 3 = 1 then
            δ0 (((((2 : ZMod (3 ^ (m + 1))) ^ i * x).val / 3 : ℕ) : ZMod (3 ^ m)))
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      set y := (2 : ZMod (3 ^ (m + 1))) ^ i * x
      have hyne : y ≠ 1 := by
        intro hy1
        have hmul := congrArg ((inv2ModThreePow (m + 1)) ^ i * ·) hy1
        have hcancel : (inv2ModThreePow (m + 1)) ^ i * (2 : ZMod (3 ^ (m + 1))) ^ i = 1 := by
          rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
        rw [← mul_assoc, hcancel, one_mul, mul_one] at hmul
        exact hx i hi hmul
      by_cases hm : y.val % 3 = 1
      · have hdne : ((y.val / 3 : ℕ) : ZMod (3 ^ m)) ≠ 0 := fun hd => hyne ((hcond_iff y).mp ⟨hm, hd⟩)
        simp only [hm, hdne, δ0, ↓reduceIte, mul_zero]
      · simp only [hm, ↓reduceIte, mul_zero]
    rw [hsum0, mul_zero]
  have hsum_sq : ∑ x : ZMod (3 ^ (m + 1)), (shiftedMarkovOpP p m δ0 x) ^ 2 =
      ((1 - r ^ (2 * 3 ^ m))⁻¹) ^ 2 * p ^ 2 * ∑ j ∈ Finset.range (2 * 3 ^ m), (r ^ 2) ^ j := by
    let S : Finset (ZMod (3 ^ (m + 1))) :=
      (Finset.range (2 * 3 ^ m)).image (fun j => (inv2ModThreePow (m + 1)) ^ j)
    have hsub : ∑ x ∈ S, (shiftedMarkovOpP p m δ0 x) ^ 2 =
        ∑ x : ZMod (3 ^ (m + 1)), (shiftedMarkovOpP p m δ0 x) ^ 2 := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      have hne : ∀ j ∈ Finset.range (2 * 3 ^ m), x ≠ (inv2ModThreePow (m + 1)) ^ j := fun j hj heq =>
        hx (Finset.mem_image.mpr ⟨j, hj, heq.symm⟩)
      rw [hval_off_orb x hne, zero_pow (by decide)]
    rw [← hsub, Finset.sum_image]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hval_on_orb j (Finset.mem_range.mp hj), mul_pow, mul_pow, ← pow_mul r j 2, mul_comm j 2, pow_mul r 2 j]; ring
    · intro j1 hj1 j2 hj2 hEq
      exact h2_inj j1 j2 (Finset.mem_range.mp hj1) (Finset.mem_range.mp hj2) hEq
  have hgeom_r2 : (1 - r ^ 2) * ∑ j ∈ Finset.range (2 * 3 ^ m), (r ^ 2) ^ j = 1 - (r ^ 2) ^ (2 * 3 ^ m) := by
    have := geom_sum_mul (r ^ 2) (2 * 3 ^ m); linear_combination -this
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hpow4 : (r ^ 2) ^ (2 * 3 ^ m) = (r ^ (2 * 3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have hsum_val : ∑ j ∈ Finset.range (2 * 3 ^ m), (r ^ 2) ^ j =
      (1 - r ^ (2 * 3 ^ m)) * (1 + r ^ (2 * 3 ^ m)) / (1 - r ^ 2) := by
    rw [eq_div_iff h1mr2_pos.ne']
    have : (1 - r ^ (2 * 3 ^ m)) * (1 + r ^ (2 * 3 ^ m)) = 1 - (r ^ 2) ^ (2 * 3 ^ m) := by
      rw [hpow4]; ring
    rw [this]; linarith
  rw [← hpars, hsum_sq, hsum_val]
  unfold apCriticalityLambda
  have h3m_pos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
  have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  have h2p : 0 < 2 - p := by linarith
  have h1mr2_eq : 1 - r ^ 2 = p * (2 - p) := by dsimp only [r]; ring
  rw [h3p, h1mr2_eq]
  field_simp [h3m_pos.ne', hden_pos.ne', hp0.ne', h2p.ne']

/-- **UNCONDITIONAL PURE-SHELL `L^2 → L^∞` FLATNESS BOUND (`[JT1A]` + `[JU1A]`, BYPASSING BARRIER #17!)**:
For EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, and EVERY `b : ℕ`:
1. **Exact Closed-Form `‖T_b(p)_{k, j}‖^2`** (`3 ∤ k, 3 ∤ j`):
   `‖T_b(p)_{k, j}‖^2 = 3^{-b} · p^2 · (if (k % 3 = j % 3 ↔ v_min % 2 = 0) then 1 else (1 - p)^2) / (1 - 2(1-p)^2 cos(2π j / 3^(b+1)) + (1-p)^4)`.
2. **Exact Constant Row `L^2` Norm Squared** (INDEPENDENT of BOTH `k` and `v_min`!):
   `∑_{3 ∤ j} ‖T_b(p)_{k, j}‖^2 = (p / (2 - p)) · (1 - (1 - p)^{4 · 3^b}) / (1 + (1 - p)^{2 · 3^b} + (1 - p)^{4 · 3^b}) < p / (2 - p)`.
3. **UNCONDITIONAL `L^2 → L^∞` FLATNESS BOUND (`∀ k : ZMod (3^(b+2))`, ALL `v_min, p ∈ (0, 1), b`)**:
   - `‖vMinPureShellCoeff v_min p (b + 1) k‖^2 ≤ (p / (2 - p)) · vMinShellL2P v_min p b`,
   - `‖vMinPureShellCoeff v_min p (b + 1) k‖ ≤ √(p / (2 - p)) · √(vMinShellL2P v_min p b)`.
4. **Critical Collatz Specialization (`v_min = 1, p = 1/2`, `∀ n : ℕ, ∀ k : ZMod (3^(n+3))`)**:
   - `‖vMinPureShellCoeff 1 (1 / 2) (n + 2) k‖^2 ≤ (1 / 3) · shellL2 n`,
   - `‖vMinPureShellCoeff 1 (1 / 2) (n + 2) k‖ ≤ (1 / √3) · √(shellL2 n)`. -/
theorem unconditional_pure_shell_l2_to_linf_flatness_bound :
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      ∀ (k : ZMod (3 ^ (b + 2))) (j : ZMod (3 ^ (b + 1))),
        k.val % 3 ≠ 0 → j.val % 3 ≠ 0 →
        ‖pureShellTransferEntry v_min p b k j‖ ^ 2 =
          (1 / ((3 ^ b : ℕ) : ℝ)) *
            (p ^ 2 * (if (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) then (1 : ℝ) else (1 - p) ^ 2)) /
            (1 - 2 * (1 - p) ^ 2 * Real.cos (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) +
              (1 - p) ^ 4)) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      ∀ k : ZMod (3 ^ (b + 2)), k.val % 3 ≠ 0 →
        ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
          ‖pureShellTransferEntry v_min p b k j‖ ^ 2 =
          (p / (2 - p)) * (1 - (1 - p) ^ (4 * 3 ^ b)) /
            (1 + (1 - p) ^ (2 * 3 ^ b) + (1 - p) ^ (4 * 3 ^ b)) ∧
        ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
          ‖pureShellTransferEntry v_min p b k j‖ ^ 2 < p / (2 - p)) ∧
    (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ k : ZMod (3 ^ (b + 2)),
      ‖vMinPureShellCoeff v_min p (b + 1) k‖ ^ 2 ≤ (p / (2 - p)) * vMinShellL2P v_min p b ∧
      ‖vMinPureShellCoeff v_min p (b + 1) k‖ ≤
        Real.sqrt (p / (2 - p)) * Real.sqrt (vMinShellL2P v_min p b)) ∧
    (∀ (n : ℕ) (k : ZMod (3 ^ (n + 3))),
      ‖vMinPureShellCoeff 1 (1 / 2) (n + 2) k‖ ^ 2 ≤ (1 / 3 : ℝ) * shellL2 n ∧
      ‖vMinPureShellCoeff 1 (1 / 2) (n + 2) k‖ ≤ (1 / Real.sqrt 3) * Real.sqrt (shellL2 n)) := by
  have hrow : ∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
      ∀ k : ZMod (3 ^ (b + 2)), k.val % 3 ≠ 0 →
        ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
          ‖pureShellTransferEntry v_min p b k j‖ ^ 2 =
          (p / (2 - p)) * (1 - (1 - p) ^ (4 * 3 ^ b)) /
            (1 + (1 - p) ^ (2 * 3 ^ b) + (1 - p) ^ (4 * 3 ^ b)) ∧
        ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
          ‖pureShellTransferEntry v_min p b k j‖ ^ 2 < p / (2 - p) := by
    intro v_min b p hp0 hp1 k hk
    let M0 : ℕ := 3 ^ (b + 1)
    let U : Finset (ZMod M0) := (Finset.univ : Finset (ZMod M0)).filter (fun j => j.val % 3 ≠ 0)
    -- Pair j with -j on U: j ↦ -j preserves cos(2π j / M0) and flips (k % 3 = j % 3)!
    have hneg_val : ∀ j : ZMod M0, j ≠ 0 → (-j).val = M0 - j.val := by
      intro j hj_ne0
      have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj_ne0 (ZMod.val_injective _ (by rw [ZMod.val_zero]; exact h0)))
      have hlt : j.val < M0 := j.val_lt
      have hadd : ((-j).val + j.val) % M0 = 0 := by
        have hc : (( (-j).val + j.val : ℕ) : ZMod M0) = 0 := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
        have hv := congrArg ZMod.val hc
        rw [ZMod.val_natCast, ZMod.val_zero] at hv; exact hv
      have hlt2 : (-j).val + j.val < 2 * M0 := by have := (-j).val_lt; omega
      have hne0 : (-j).val + j.val ≠ 0 := by omega
      have heqM : (-j).val + j.val = M0 := by
        have hq : ((-j).val + j.val) / M0 = 1 := by
          have hd := Nat.div_add_mod ((-j).val + j.val) M0
          rw [hadd, add_zero] at hd
          have h1 : 1 ≤ ((-j).val + j.val) / M0 := by
            by_contra h0
            have hq0 : ((-j).val + j.val) / M0 = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
            rw [hq0, mul_zero] at hd; exact hne0 hd.symm
          have h2 : ((-j).val + j.val) / M0 < 2 := Nat.div_lt_of_lt_mul (by linarith)
          generalize ((-j).val + j.val) / M0 = q at h1 h2; omega
        have hd := Nat.div_add_mod ((-j).val + j.val) M0
        rw [hadd, hq, mul_one, add_zero] at hd; exact hd.symm
      omega
    have hneg_mem : ∀ j ∈ U, (-j) ∈ U := by
      intro j hj
      have hj3 : j.val % 3 ≠ 0 := (Finset.mem_filter.mp hj).2
      have hj_ne0 : j ≠ 0 := fun h => by subst h; simp at hj3
      have hnv : (-j).val = M0 - j.val := hneg_val j hj_ne0
      have h3M0 : M0 % 3 = 0 := by dsimp only [M0]; rw [pow_succ']; exact Nat.mul_mod_right 3 _
      have hjlt : j.val < M0 := j.val_lt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hnv]; omega⟩
    have hneg_cos : ∀ j ∈ U,
        Real.cos (2 * Real.pi * ((-j).val : ℝ) / ((M0 : ℕ) : ℝ)) =
          Real.cos (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) := by
      intro j hj
      have hj3 : j.val % 3 ≠ 0 := (Finset.mem_filter.mp hj).2
      have hj_ne0 : j ≠ 0 := fun h => by subst h; simp at hj3
      have hnv : (-j).val = M0 - j.val := hneg_val j hj_ne0
      have hjle : j.val ≤ M0 := j.val_lt.le
      have hM0_ne : ((M0 : ℕ) : ℝ) ≠ 0 := by dsimp only [M0]; positivity
      have harg : 2 * Real.pi * (((M0 - j.val : ℕ) : ℝ)) / ((M0 : ℕ) : ℝ) =
          -(2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) + 2 * Real.pi := by
        rw [Nat.cast_sub hjle]; field_simp [hM0_ne]; ring
      rw [hnv, harg, Real.cos_add_two_pi, Real.cos_neg]
    have hneg_flip : ∀ j ∈ U,
        (k.val % 3 = (-j).val % 3 ↔ v_min % 2 = 0) ↔ ¬ (k.val % 3 = j.val % 3 ↔ v_min % 2 = 0) := by
      intro j hj
      have hj3 : j.val % 3 ≠ 0 := (Finset.mem_filter.mp hj).2
      have hj_ne0 : j ≠ 0 := fun h => by subst h; simp at hj3
      have hnv : (-j).val = M0 - j.val := hneg_val j hj_ne0
      have h3M0 : M0 % 3 = 0 := by dsimp only [M0]; rw [pow_succ']; exact Nat.mul_mod_right 3 _
      have hjlt : j.val < M0 := j.val_lt
      have hflip : (k.val % 3 = (-j).val % 3) ↔ ¬ (k.val % 3 = j.val % 3) := by
        rw [hnv]; omega
      rw [hflip]; tauto
    have hsum_neg : ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k (-j)‖ ^ 2 =
        ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ ^ 2 := by
      refine Finset.sum_nbij (fun j => -j) ?_ ?_ ?_ ?_
      · exact fun j hj => hneg_mem j hj
      · intro j1 _ j2 _ h; exact neg_injective h
      · intro j hj; exact ⟨-j, Finset.mem_coe.mpr (hneg_mem j (Finset.mem_coe.mp hj)), neg_neg j⟩
      · intro _ _; rfl
    have h2sum : 2 * ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ ^ 2 =
        (1 / ((M0 : ℕ) : ℝ)) *
          ∑ j ∈ U, tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) := by
      have hadd : 2 * ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ ^ 2 =
          ∑ j ∈ U, (‖pureShellTransferEntry v_min p b k j‖ ^ 2 +
            ‖pureShellTransferEntry v_min p b k (-j)‖ ^ 2) := by
        rw [Finset.sum_add_distrib, hsum_neg]; ring
      rw [hadd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj3 : j.val % 3 ≠ 0 := (Finset.mem_filter.mp hj).2
      have hnj3 : (-j).val % 3 ≠ 0 := (Finset.mem_filter.mp (hneg_mem j hj)).2
      rw [pureShellTransferEntry_norm_sq_w13 v_min hp0 hp1 b k j hk hj3,
        pureShellTransferEntry_norm_sq_w13 v_min hp0 hp1 b k (-j) hk hnj3,
        hneg_cos j hj]
      unfold tFourParsevalKernel
      have h3p : ((M0 : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) := by
        dsimp only [M0]; rw [pow_succ']; push_cast; ring
      have h3b_ne : ((3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
      change _ = (1 / ((M0 : ℕ) : ℝ)) * _
      rw [h3p]
      by_cases hc : k.val % 3 = j.val % 3 ↔ v_min % 2 = 0
      · have hc' : ¬ (k.val % 3 = (-j).val % 3 ↔ v_min % 2 = 0) :=
          fun h => (hneg_flip j hj).mp h hc
        simp only [hc, hc', ↓reduceIte]
        field_simp [h3b_ne]
      · have hc' : k.val % 3 = (-j).val % 3 ↔ v_min % 2 = 0 := (hneg_flip j hj).mpr hc
        simp only [hc, hc', ↓reduceIte]
        field_simp [h3b_ne]; ring
    -- Split ∑_{j : ZMod M0} K_p = ∑_{j ∈ U} K_p + ∑_{j' : ZMod (3^b)} K_p(2π j' / 3^b)!
    have hdiv3_sum :
        ∑ j ∈ (Finset.univ : Finset (ZMod M0)).filter (fun j => j.val % 3 = 0),
          tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) =
        ∑ j' : ZMod (3 ^ b), tFourParsevalKernel p (2 * Real.pi * (j'.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) := by
      have h3p : M0 = 3 * 3 ^ b := pow_succ' 3 b
      refine Finset.sum_nbij (fun j => ((j.val / 3 : ℕ) : ZMod (3 ^ b))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 hj1 j2 hj2 hEq
        have hm1 : j1.val % 3 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj1)).2
        have hm2 : j2.val % 3 = 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj2)).2
        have hlt1 : j1.val / 3 < 3 ^ b := by have := j1.val_lt; omega
        have hlt2 : j2.val / 3 < 3 ^ b := by have := j2.val_lt; omega
        have hv := congrArg ZMod.val hEq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact ZMod.val_injective _ (by omega)
      · intro j' _
        have hlt : 3 * j'.val < M0 := by have := j'.val_lt; omega
        let j : ZMod M0 := ((3 * j'.val : ℕ) : ZMod M0)
        have hjv : j.val = 3 * j'.val := by dsimp only [j]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        refine ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩), ?_⟩
        dsimp only; rw [hjv, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]
      · intro j hj
        have hm : j.val % 3 = 0 := (Finset.mem_filter.mp hj).2
        have hlt : j.val / 3 < 3 ^ b := by have := j.val_lt; omega
        have hv : (((j.val / 3 : ℕ) : ZMod (3 ^ b)).val : ℕ) = j.val / 3 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hv]; congr 1
        have hjeq : (j.val : ℝ) = 3 * ((j.val / 3 : ℕ) : ℝ) := by
          have : j.val = 3 * (j.val / 3) := by omega
          exact_mod_cast this
        have h3pR : ((M0 : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) := by exact_mod_cast h3p
        rw [hjeq, h3pR]; ring
    have hsplit_all :
        ∑ j : ZMod M0, tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) =
        (∑ j ∈ U, tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ))) +
        ∑ j' : ZMod (3 ^ b), tFourParsevalKernel p (2 * Real.pi * (j'.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) := by
      rw [← hdiv3_sum, ← Finset.sum_union]
      · congr 1; ext j; simp only [U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
        exact em' _
      · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact h1 h2
    have hS1 := sum_tFourParsevalKernel_all_w13 (b + 1) hp0 hp1
    have hS0 := sum_tFourParsevalKernel_all_w13 b hp0 hp1
    have hU_avg :
        (1 / ((M0 : ℕ) : ℝ)) *
          ∑ j ∈ U, tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((M0 : ℕ) : ℝ)) =
        apCriticalityLambda 3 p *
          ((1 + (1 - p) ^ (2 * 3 ^ (b + 1))) / (1 - (1 - p) ^ (2 * 3 ^ (b + 1))) -
            (1 / 3 : ℝ) * ((1 + (1 - p) ^ (2 * 3 ^ b)) / (1 - (1 - p) ^ (2 * 3 ^ b)))) := by
      have h3pR : ((M0 : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) := by
        dsimp only [M0]; rw [pow_succ']; push_cast; ring
      have h1 := congrArg ((1 / ((M0 : ℕ) : ℝ)) * ·) hsplit_all
      rw [mul_add, hS1] at h1
      have hterm0 : (1 / ((M0 : ℕ) : ℝ)) *
          ∑ j' : ZMod (3 ^ b), tFourParsevalKernel p (2 * Real.pi * (j'.val : ℝ) / ((3 ^ b : ℕ) : ℝ)) =
          (1 / 3 : ℝ) * ((1 / ((3 ^ b : ℕ) : ℝ)) *
            ∑ j' : ZMod (3 ^ b), tFourParsevalKernel p (2 * Real.pi * (j'.val : ℝ) / ((3 ^ b : ℕ) : ℝ))) := by
        rw [h3pR]; ring
      rw [hterm0, hS0] at h1; linarith
    -- Simplify using x = (1 - p)^(2 * 3^b) ∈ (0, 1): x^3 = (1 - p)^(2 * 3^(b+1)), x^2 = (1 - p)^(4 * 3^b)!
    set x : ℝ := (1 - p) ^ (2 * 3 ^ b)
    have hr0 : 0 < 1 - p := by linarith
    have hr1 : 1 - p < 1 := by linarith
    have hx0 : 0 < x := pow_pos hr0 _
    have hx1 : x < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    have hx2 : (1 - p) ^ (4 * 3 ^ b) = x ^ 2 := by
      dsimp only [x]; rw [← pow_mul]; congr 1; ring
    have hx3 : (1 - p) ^ (2 * 3 ^ (b + 1)) = x ^ 3 := by
      dsimp only [x]; rw [← pow_mul]; congr 1; rw [pow_succ']; ring
    have h1mx : 1 - x ≠ 0 := by linarith
    have h1mx3 : 1 - x ^ 3 ≠ 0 := by nlinarith [show 1 - x ^ 3 = (1 - x) * (1 + x + x ^ 2) by ring]
    have hden_pos : 0 < 1 + x + x ^ 2 := by nlinarith
    have h2p : 0 < 2 - p := by linarith
    have hexact : ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ ^ 2 =
        (p / (2 - p)) * (1 - x ^ 2) / (1 + x + x ^ 2) := by
      rw [hx3] at hU_avg
      unfold apCriticalityLambda at hU_avg
      have hcomb : 2 * ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ ^ 2 =
          (3 * p / (2 - p)) * ((1 + x ^ 3) / (1 - x ^ 3) - (1 / 3 : ℝ) * ((1 + x) / (1 - x))) :=
        h2sum.trans hU_avg
      have halg : (3 * p / (2 - p)) * ((1 + x ^ 3) / (1 - x ^ 3) - (1 / 3 : ℝ) * ((1 + x) / (1 - x))) =
          2 * ((p / (2 - p)) * (1 - x ^ 2) / (1 + x + x ^ 2)) := by
        field_simp [h2p.ne', h1mx, h1mx3, hden_pos.ne']
        ring
      linarith
    rw [← hx2] at hexact
    refine ⟨hexact, ?_⟩
    rw [hexact, hx2]
    have hfrac_lt1 : (1 - x ^ 2) / (1 + x + x ^ 2) < 1 := by
      rw [div_lt_one hden_pos]; nlinarith
    have hp2p_pos : 0 < p / (2 - p) := div_pos hp0 h2p
    rw [mul_div_assoc]
    nlinarith
  have hl2linf : ∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ k : ZMod (3 ^ (b + 2)),
      ‖vMinPureShellCoeff v_min p (b + 1) k‖ ^ 2 ≤ (p / (2 - p)) * vMinShellL2P v_min p b ∧
      ‖vMinPureShellCoeff v_min p (b + 1) k‖ ≤
        Real.sqrt (p / (2 - p)) * Real.sqrt (vMinShellL2P v_min p b) := by
    intro v_min b p hp0 hp1 k
    have hsh_nn : 0 ≤ vMinShellL2P v_min p b := by
      rw [vMinShellL2P_eq_norm2Sq_shellDiff3_w13 v_min hp0 hp1 b]
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hp2p_nn : 0 ≤ p / (2 - p) := div_nonneg hp0.le (by linarith)
    have hsq_bound : ‖vMinPureShellCoeff v_min p (b + 1) k‖ ^ 2 ≤ (p / (2 - p)) * vMinShellL2P v_min p b := by
      by_cases hk : k.val % 3 = 0
      · rw [exact_multiplicative_character_parseval_and_poisson_autocorrelation.1 v_min (b + 1) hp0 hp1 k hk,
          norm_zero, zero_pow (by decide)]
        exact mul_nonneg hp2p_nn hsh_nn
      · rw [three_adic_jacobi_hadamard_flatness_and_polar_decomposition.2.2.2.1 v_min b hp0 hp1 k]
        set U : Finset (ZMod (3 ^ (b + 1))) :=
          (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0)
        have htri : ‖∑ j ∈ U, pureShellTransferEntry v_min p b k j * vMinPureShellCoeff v_min p b j‖ ≤
            ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ * ‖vMinPureShellCoeff v_min p b j‖ := by
          calc ‖∑ j ∈ U, pureShellTransferEntry v_min p b k j * vMinPureShellCoeff v_min p b j‖
              ≤ ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j * vMinPureShellCoeff v_min p b j‖ :=
                norm_sum_le _ _
            _ = ∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ * ‖vMinPureShellCoeff v_min p b j‖ := by
                refine Finset.sum_congr rfl fun j _ => norm_mul _ _
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq U
          (fun j => ‖pureShellTransferEntry v_min p b k j‖)
          (fun j => ‖vMinPureShellCoeff v_min p b j‖)
        have hstep1 : ‖∑ j ∈ U, pureShellTransferEntry v_min p b k j * vMinPureShellCoeff v_min p b j‖ ^ 2 ≤
            (∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ ^ 2) *
              (∑ j ∈ U, ‖vMinPureShellCoeff v_min p b j‖ ^ 2) := by
          calc ‖∑ j ∈ U, pureShellTransferEntry v_min p b k j * vMinPureShellCoeff v_min p b j‖ ^ 2
              ≤ (∑ j ∈ U, ‖pureShellTransferEntry v_min p b k j‖ * ‖vMinPureShellCoeff v_min p b j‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) htri 2
            _ ≤ _ := hcs
        have hrow_lt := (hrow v_min b hp0 hp1 k hk).2
        have hpars0 := exact_multiplicative_character_parseval_and_poisson_autocorrelation.2.1 v_min b hp0 hp1
        rw [hpars0] at hstep1
        exact hstep1.trans (mul_le_mul_of_nonneg_right hrow_lt.le hsh_nn)
    refine ⟨hsq_bound, ?_⟩
    have hrt := Real.sqrt_le_sqrt hsq_bound
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hp2p_nn] at hrt
    exact hrt
  refine ⟨fun v_min b p hp0 hp1 k j hk hj => pureShellTransferEntry_norm_sq_w13 v_min hp0 hp1 b k j hk hj,
    hrow, hl2linf, ?_⟩
  intro n k
  have h1 := hl2linf 1 (n + 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) k
  have hsh := (vMinSyrMeasureP_nonneg_and_specializations (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).2.2.2.2 n
  have hcoeff : (1 / 2 : ℝ) / (2 - 1 / 2) = 1 / 3 := by norm_num
  have hsqrt : Real.sqrt (1 / 3 : ℝ) = 1 / Real.sqrt 3 := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  rw [hsh, hcoeff, hsqrt] at h1
  exact h1

-- ============================================================================
-- §4. MASTER CAPSTONE
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 13 MASTER CAPSTONE**:
Combines all four Wall-1 harmonic-analysis & operator breakthroughs across ALL `v_min : ℕ`,
ALL `p ∈ (0, 1)`, and ALL `b : ℕ`:
1. `[JR1A]` Exact Universal `×2`-Dirichlet Energy Identity + critical `p = 1/2` `R_2 = 1` equivalence;
2. `[JS1]` Exact Multiplicative-Character Pure-Shell Parseval, Two-Sided Spectral Sandwich, &
   `4^m`-Affine Poisson Autocorrelation Master Law;
3. `[JT1A]` + `[JU1A]` Exact `3`-Adic Stationary-Phase Parity Law, Zero Leakage, Flat Jacobi–Hadamard
   Modulus `‖J(k, r)‖^2 = 1 / (4 · 3^b)`, Gram Isometry `(J^{pp})^* J^{pp} = (3/2) I`, Exact Pure-Shell
   Evolution `c_{b+1} = T_b(p) c_b`, & Isometric Polar Decomposition `T_b(p) = U_b(p) D_b(p)`
   (`U_b^* U_b = I`, exact two-value quasi-Hadamard modulus `< 3^{-(b+1)}`);
4. `[JU1A]` Exact Constant Row `L^2` Norm Squared & **Unconditional Pure-Shell `L^2 → L^∞` Flatness Bound**
   `‖c_{b+1}(k)‖ ≤ √(p / (2 - p)) · √(sh(b))` (`≤ (1 / √3) · √(shellL2 n)` at critical Collatz `p = 1/2`),
   bypassing Barrier #17! -/
theorem wall_one_two_dirichlet_multiplicative_parseval_jacobi_hadamard_polar_and_l2_to_linf_master :
    -- (1) [JR1A] Exact Universal ×2-Dirichlet Energy Identity & p = 1/2 R_2 = 1 equivalence
    ((∀ (v_min m : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ (f : ZMod (3 ^ m) → ℝ),
        ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (vMinMarkovOpP v_min p m f x) ^ 2 +
          ((1 - p) / p ^ 2) * dirichlet2Energy (m + 1) (vMinMarkovOpP v_min p m f) =
        3 * (((3 ^ m : ℕ) : ℝ) * ∑ u : ZMod (3 ^ m), (f u) ^ 2)) ∧
      (∀ (v_min b : ℕ),
        let δ1 := shellDiff3 (b + 1) (vMinSyrMeasureP v_min (1 / 2) (b + 2))
          (vMinSyrMeasureP v_min (1 / 2) (b + 1))
        vMinShellL2P v_min (1 / 2) (b + 1) ≤ vMinShellL2P v_min (1 / 2) b ↔
          vMinShellL2P v_min (1 / 2) (b + 1) ≤ dirichlet2Energy (b + 2) δ1)) ∧
    -- (2) [JS1] Exact Multiplicative-Character Parseval & Critical 4^m-Affine Poisson Master Law
    ((∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 →
        ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun j => j.val % 3 ≠ 0),
          ‖vMinPureShellCoeff v_min p b j‖ ^ 2 *
            tFourParsevalKernel p (2 * Real.pi * (j.val : ℝ) / ((3 ^ (b + 1) : ℕ) : ℝ)) =
        vMinShellL2P v_min p (b + 1)) ∧
      (∀ (v_min b : ℕ),
        vMinShellL2P v_min (1 / 2) (b + 1) - vMinShellL2P v_min (1 / 2) b =
          ∑' d : ℕ, 2 * (1 / 4 : ℝ) ^ (d + 1) * vMinShellDisplacedCorr v_min (1 / 2) b (d + 1))) ∧
    -- (3) [JT1A] Exact Flat 3-Adic Jacobi-Hadamard Modulus, Evolution, & Isometric Polar Decomposition
    ((∀ (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
        k.val % 3 ≠ 0 → r.val % 3 ≠ 0 →
        ‖jacobiHadamardEntry b k r‖ ^ 2 = 1 / (4 * ((3 ^ b : ℕ) : ℝ))) ∧
      (∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ (j1 j2 : ZMod (3 ^ (b + 1))),
        j1.val % 3 ≠ 0 → j2.val % 3 ≠ 0 →
        ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
          starRingEnd ℂ (polarIsometryEntry v_min p b k j1) * polarIsometryEntry v_min p b k j2 =
        if j1 = j2 then 1 else 0)) ∧
    -- (4) [JU1A] Unconditional Pure-Shell L^2 → L^∞ Flatness Bound (ALL v_min, p, b, k & Collatz 1/√3)
    ((∀ (v_min b : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ k : ZMod (3 ^ (b + 2)),
        ‖vMinPureShellCoeff v_min p (b + 1) k‖ ≤
          Real.sqrt (p / (2 - p)) * Real.sqrt (vMinShellL2P v_min p b)) ∧
      (∀ (n : ℕ) (k : ZMod (3 ^ (n + 3))),
        ‖vMinPureShellCoeff 1 (1 / 2) (n + 2) k‖ ≤ (1 / Real.sqrt 3) * Real.sqrt (shellL2 n))) :=
  ⟨⟨exact_universal_dirichlet2_energy_identity.1,
    fun v_min b => (exact_universal_dirichlet2_energy_identity.2.2.2 v_min b).2.2.1⟩,
   ⟨exact_multiplicative_character_parseval_and_poisson_autocorrelation.2.2.1,
    exact_multiplicative_character_parseval_and_poisson_autocorrelation.2.2.2.2.2⟩,
   ⟨three_adic_jacobi_hadamard_flatness_and_polar_decomposition.1,
    fun v_min b _ hp0 hp1 j1 j2 hj1 hj2 =>
      (three_adic_jacobi_hadamard_flatness_and_polar_decomposition.2.2.2.2 v_min b hp0 hp1).2.1 j1 j2 hj1 hj2⟩,
   ⟨fun v_min b _ hp0 hp1 k =>
      (unconditional_pure_shell_l2_to_linf_flatness_bound.2.2.1 v_min b hp0 hp1 k).2,
    fun n k => (unconditional_pure_shell_l2_to_linf_flatness_bound.2.2.2 n k).2⟩⟩

end WallOneTwoDirichletMultiplicativeParsevalThreeAdicJacobiHadamardPolarAndUnconditionalL2ToLinf

end
