module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Collatz.WallOneZeroCutoffShellCancellationExcursionSchurOperatorAndMultiPathShiftBlowup

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 12 — Exact Universal `×4`-Dirichlet Energy Identity, Barriers #15–#16 & Grand Amenability Barrier #17 (`G = ℤ[1/4] ⋊ ℤ` Symmetric `(2, -1, -1)` Følner Tripole), Exact Sharp `L^q = 2` Criticality & Unique-`3x+1` `L^q` Window Theorem, `L^∞` `p = 1 / 3` Phase Transition, & Rigorous `SHIFT` `L^q` Blowup Strictly Below `q = 2` (`[JM1C]` + `[JN1A–C]` + `[JO1A–B]` + `[JP1A]` + `[JQ1]`)

100% pure deep Wall-1 `3`-adic & `2`-adic harmonic-analysis, amenability, and `L^q` criticality theory
(ZERO prime tables, ZERO `4ℤ` witness ladders):

1. **§1. `[JN1A]` Exact Universal `×4`-Dirichlet Energy Identity (`ALL v_min, ALL p ∈ (0, 1), ALL N`)**:
   - Proves the `3`-line pointwise `×4`-shift cancellation identity
     `P_p f(x) - (1 - p)^2 P_p f(4 x) = p F_0(x) + p (1 - p) F_1(x)` (disjoint supports!), yielding:
     * **Universal operator identity** (ANY `f : ZMod (3^m) → ℝ`):
       `‖P_p f‖_2^2 + ((1 - p)^2 / (p^2 (2 - p)^2)) ‖D_4 (P_p f)‖_2^2 = K_p(0) ‖f‖_2^2`
       and the sharp `d = 1` operator-norm bound `‖P_p f‖_2^2 ≤ K_p(0) ‖f‖_2^2`,
     * **Exact `E_{N+1}` & `B_{N+1}(4, 0)` identities** (`∀ v_min, p ∈ (0, 1), N : ℕ`),
     * **Exact `shellL2(N + 1)` `×4`-Dirichlet energy identity** (`∀ v_min, p ∈ (0, 1), N : ℕ`),
       specializing at critical `p = 1 / 2` to **`shellL2(N + 1) + (4 / 9) Dir_4(δ_{N+1}) = (5 / 3) shellL2(N)`**!
2. **§2. `[JM1C]` + `[JN1B]` + `[JO1A]` Barriers #15, #16, & GRAND AMENABILITY BARRIER #17**:
   - **Barrier #15**: `K_p(0) = 3 / 2 + 3 p^2 / (2 (2 - p)^2) > 3 / 2` ∀ `p ∈ (0, 1]`.
   - **Barrier #16**: Exact physical zero-support constant
     `C_supp(p) = 3 (1 + r^2) (1 + r^4) / ((1 + r)^2 (1 + r^2 + r^4)) = (3 / 2) E[(P_p 1_{3 ∤ u})^2]`,
     with `C_supp(p) - 1 = p^2 (11 - 22 p + 21 p^2 - 10 p^3 + 2 p^4) / ((2 - p)^2 (1 + r^2 + r^4)) > 0`
     ∀ `p ∈ (0, 1]` (`C_supp(1 / 2) = 85 / 63`), AND exact all-`d ≥ 1` marginalization lower bound
     `(3 / 2) E[(P_p^d 1_{3 ∤ u})^2] ≥ (2 / 3) E[h_d^2] ≥ 1 + p^2 / (2 - p)^2 > 1`!
   - **GRAND AMENABILITY BARRIER #17 (`grand_amenability_barrier_seventeen`)**:
     Using the exact symmetric **`(2, -1, -1)` Følner tripole** on `S_{M, H} = {m · 2^{-e} : 1 ≤ e ≤ 2M, 1 ≤ m ≤ H, 2 ∤ m, 3 ∤ m}`
     (whose lift symmetry `ψ(0) = 2, ψ(1) = ψ(2) = -1` satisfies `ψ((2^v c) % 3) = ψ(c)` at EVERY step `1..d`,
     eliminating the `- E O` dipole cross-term loss for all `d ≥ 2`!), proves unconditionally for
     **EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, EVERY `d ≥ 1`, EVERY `μ ≥ 0`, AND EVERY `ε > 0`**:
     `∃ b ≥ 1, ∃ g ∈ W_b^{(0)}, 0 < ‖g‖_2^2 ∧ ((3 / 2) E[(P_p^d 1_{3 ∤ u})^2] - ε) ‖g‖_2^2 ≤ ‖P_p^d g‖_2^2 - μ ‖D_4 g‖_2^2`,
     completely destroying ALL worst-case pure-shell and `×4`-penalized `L^2` contractions (`∃ g ∈ W_b^{(0)}, ‖g‖_2^2 < ‖P_p^d g‖_2^2 - μ ‖D_4 g‖_2^2`)!
3. **§3. `[JN1C]` + `[JO1B]` + `[JP1A]` + `[JQ1]` Exact Sharp `L^q = 2` Criticality, Unique-`3x+1` `L^q` Window, `L^∞` `p = 1 / 3` Transition, & Rigorous `SHIFT` `L^q` Blowup Strictly Below `q = 2`**:
   - Explicit nilpotent-series fixed point `fixedPointUnitThreePow v_min N` proving `3^N μ_N(x^*) ≥ (3 p)^N`
     (`L^∞` blowup ∀ `p > 1 / 3`, `[JO1B]` `E[h_N^q] ≥ (3^{q-1} p^q)^N`).
   - Exact `3`-line superadditivity `E[h_N^q] ≥ Λ_q(3, p)^N` (`Λ_q(m, p) = m^{q-1} p^q / (1 - (1 - p)^q)`):
     * **EXACT SHARP `q = 2` WALL AT CRITICAL `p = 1 / 2`**: `Λ_q(3, 1/2) < 1` on `(1, 2)`, `Λ_2 = 1`,
       and `Λ_q(3, 1/2) > 1 ⇒ E[h_N^q] → ∞` for **EVERY `q > 2` and EVERY `v_min : ℕ`**!
     * **EXACT `L^3` CRITICAL CURVE**: `E[h_N^3] → ∞` for ALL `p ∈ ((-3 + √105) / 16, 1)` and ALL `v_min : ℕ`!
     * **UNIQUE-`3x+1` `L^q` WINDOW THEOREM (`[JQ1]`)**: `∀ m ≥ 4, ∀ q > 1, 1 < Λ_q(m, 1 / 2)` (1-line `(2^{q-1} - 1)^2 > 0` proof!), so `m = 3` is the **UNIQUE** integer `m ≥ 3` with an open `L^q` window `q ∈ (1, 2)`!
   - **RIGOROUS `SHIFT` `L^q` BLOWUP STRICTLY BELOW `q = 2` (`shift_rigorous_lq_blowup_strictly_below_two`)**:
     Exact `4`-step `(1, 0, 1, 2) ~ (0, 0, 4, 0)` (`S_4 = 4, W_4 = 55`) affine-collision superadditivity proves
     `E[(h_N^{(SHIFT, 1/2)})^q] → +∞` exponentially for **EVERY `q ≥ 1999 / 1000 < 2`**, breaking Tao's `q ∈ (1, 2)` regime for `SHIFT`!
4. **§4. Master Capstone**: `wall_one_dirichlet_energy_amenability_barrier_seventeen_sharp_lq_two_and_shift_sub_two_master`.
-/

namespace WallOneDirichletEnergyAmenabilityBarrierSeventeenSharpLqTwoCriticalityAndShiftSubTwoBlowup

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
open WallOnePositiveDisplacedCollisionDualAffineWalkTwoAdicTrapAndBellmanBarrier
open WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen
open WallOneZeroCutoffShellCancellationExcursionSchurOperatorAndMultiPathShiftBlowup

-- ============================================================================
-- §1. `[JN1A]` EXACT UNIVERSAL `×4`-DIRICHLET ENERGY IDENTITY
-- ============================================================================

/-- Probability-density normalized `L^2` norm squared `‖f‖_2^2 = 3^m ∑_{u ∈ ZMod (3^m)} f(u)^2`
(for `f = μ_m`, `‖μ_m‖_2^2 = E[h_m^2] = vMinSyrL2P`). -/
noncomputable def norm2SqThreePow (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ℝ :=
  ((3 ^ m : ℕ) : ℝ) * ∑ u : ZMod (3 ^ m), (f u) ^ 2

/-- `×4`-Dirichlet energy `Dir_4(f) = 3^m ∑_{u ∈ ZMod (3^m)} (f(u) - f(4 u))^2`. -/
noncomputable def dirichlet4Energy (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ℝ :=
  ((3 ^ m : ℕ) : ℝ) * ∑ u : ZMod (3 ^ m), (f u - f (4 * u)) ^ 2

/-- Exact `×4`-Dirichlet coupling constant `α_p = (1 - p)^2 / (p^2 (2 - p)^2)` (`= 4 / 9` at `p = 1 / 2`). -/
noncomputable def dirichlet4Coeff (p : ℝ) : ℝ :=
  (1 - p) ^ 2 / (p ^ 2 * (2 - p) ^ 2)

/-- Exact zero-frequency kernel envelope `K_p(0) = 3 (1 + (1 - p)^2) / (2 - p)^2` (`= 5 / 3` at `p = 1 / 2`). -/
noncomputable def dirichlet4KernelZero (p : ℝ) : ℝ :=
  3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2

private theorem two_pow_two_mul_three_pow_eq_one_w12 (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have h := two_pow_three_pow_eq_neg_one m
  calc (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h]
    _ = 1 := by norm_num

private theorem zmod_mul_two_pow_bijective_w12 (m k : ℕ) :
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

private theorem sum_mod3_eq_one_div3_w12 (m : ℕ) (g : ZMod (3 ^ m) → ℝ) :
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

private theorem sum_shift_step_sq_w12 (m k : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ∑ x : ZMod (3 ^ (m + 1)),
      (if ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 1 then
        f (((((2 : ZMod (3 ^ (m + 1))) ^ k * x).val / 3 : ℕ) : ZMod (3 ^ m)))
       else 0) ^ 2 =
    ∑ u : ZMod (3 ^ m), (f u) ^ 2 := by
  have hbij := zmod_mul_two_pow_bijective_w12 (m + 1) k
  rw [Fintype.sum_bijective _ hbij _
    (fun y => (if y.val % 3 = 1 then f ((y.val / 3 : ℕ) : ZMod (3 ^ m)) else 0) ^ 2)
    (fun _ => rfl)]
  have hsq : ∀ y : ZMod (3 ^ (m + 1)),
      (if y.val % 3 = 1 then f ((y.val / 3 : ℕ) : ZMod (3 ^ m)) else 0) ^ 2 =
      if y.val % 3 = 1 then (f ((y.val / 3 : ℕ) : ZMod (3 ^ m))) ^ 2 else 0 := by
    intro y; split_ifs <;> ring
  simp_rw [hsq]
  exact sum_mod3_eq_one_div3_w12 m (fun u => (f u) ^ 2)

/-- **POINTWISE `×4`-SHIFT CANCELLATION IDENTITY (`[JN1A]`, ALL `v_min, m : ℕ`, ALL `p ∈ (0, 1)`, ANY `f`)**:
`P_p f(x) - (1 - p)^2 P_p f(4 x) = p F_0(x) + p (1 - p) F_1(x)` where `F_0, F_1` have disjoint supports! -/
theorem vMinMarkovOpP_four_shift_cancellation (v_min m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ZMod (3 ^ m) → ℝ) (x : ZMod (3 ^ (m + 1))) :
    vMinMarkovOpP v_min p m f x - (1 - p) ^ 2 * vMinMarkovOpP v_min p m f (4 * x) =
      p * (if ((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val % 3 = 1 then
          f (((((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0) +
      p * (1 - p) * (if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + 1) * x).val % 3 = 1 then
          f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + 1) * x).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0) := by
  set r : ℝ := 1 - p
  set M : ℕ := 2 * 3 ^ m
  have hM_ge2 : 2 ≤ M := by
    dsimp only [M]
    have : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    omega
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden_pos : 0 < 1 - r ^ M := by
    have : r ^ M < 1 := pow_lt_one₀ hr0.le hr1 (by omega)
    linarith
  have h2M : (2 : ZMod (3 ^ (m + 1))) ^ M = 1 := two_pow_two_mul_three_pow_eq_one_w12 m
  let T : ℕ → ℝ := fun j =>
    if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val % 3 = 1 then
      f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ m)))
    else 0
  have hT_per : ∀ j : ℕ, T (j + M) = T j := by
    intro j; dsimp only [T]
    have hpow : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + (j + M)) = (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) := by
      rw [← add_assoc, pow_add _ (v_min + j) M, h2M, mul_one]
    rw [hpow]
  have h4_eq : ∀ j : ℕ,
      (if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * (4 * x)).val % 3 = 1 then
          f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * (4 * x)).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0) = T (j + 2) := by
    intro j; dsimp only [T]
    have hpow : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * (4 * x) =
        (2 : ZMod (3 ^ (m + 1))) ^ (v_min + (j + 2)) * x := by
      have h4 : (4 : ZMod (3 ^ (m + 1))) = (2 : ZMod (3 ^ (m + 1))) ^ 2 := by norm_num
      rw [h4, ← mul_assoc, ← pow_add, show v_min + j + 2 = v_min + (j + 2) by omega]
    rw [hpow]
  have hM_split1 : M = 2 + (M - 2) := by omega
  have hM_split2 : M = (M - 2) + 2 := by omega
  have hS1 : ∑ j ∈ Finset.range M, p * r ^ j * T j =
      p * T 0 + p * r * T 1 + ∑ k ∈ Finset.range (M - 2), p * r ^ (k + 2) * T (k + 2) := by
    conv_lhs => rw [hM_split1]
    rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, mul_one, pow_one]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [show 2 + k = k + 2 by omega]
  have hS2 : ∑ j ∈ Finset.range M, p * r ^ j * T (j + 2) =
      (∑ k ∈ Finset.range (M - 2), p * r ^ k * T (k + 2)) +
      p * r ^ (M - 2) * T 0 + p * r ^ (M - 1) * T 1 := by
    conv_lhs => rw [hM_split2]
    rw [Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : M - 2 + 0 + 2 = 0 + M := by omega
    have h1 : M - 2 + 1 + 2 = 1 + M := by omega
    have hm1 : M - 2 + 1 = M - 1 := by omega
    rw [add_zero, h0, h1, hm1, hT_per 0, hT_per 1]
    ring
  have hdiff_sum :
      (∑ j ∈ Finset.range M, p * r ^ j * T j) - r ^ 2 * (∑ j ∈ Finset.range M, p * r ^ j * T (j + 2)) =
      (1 - r ^ M) * (p * T 0 + p * r * T 1) := by
    rw [hS1, hS2]
    have hcancel :
        ∑ k ∈ Finset.range (M - 2), p * r ^ (k + 2) * T (k + 2) =
        r ^ 2 * ∑ k ∈ Finset.range (M - 2), p * r ^ k * T (k + 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [pow_add]; ring
    have hrM2 : r ^ 2 * r ^ (M - 2) = r ^ M := by rw [← pow_add, show 2 + (M - 2) = M by omega]
    have hrM1 : r ^ 2 * r ^ (M - 1) = r ^ M * r := by
      rw [← pow_add, show 2 + (M - 1) = M + 1 by omega, pow_succ]
    rw [hcancel]
    calc p * T 0 + p * r * T 1 + r ^ 2 * ∑ k ∈ Finset.range (M - 2), p * r ^ k * T (k + 2) -
          r ^ 2 * ((∑ k ∈ Finset.range (M - 2), p * r ^ k * T (k + 2)) +
            p * r ^ (M - 2) * T 0 + p * r ^ (M - 1) * T 1)
        = p * T 0 - p * (r ^ 2 * r ^ (M - 2)) * T 0 + p * r * T 1 - p * (r ^ 2 * r ^ (M - 1)) * T 1 := by ring
      _ = p * T 0 - p * r ^ M * T 0 + p * r * T 1 - p * (r ^ M * r) * T 1 := by rw [hrM2, hrM1]
      _ = (1 - r ^ M) * (p * T 0 + p * r * T 1) := by ring
  unfold vMinMarkovOpP
  change (1 - r ^ M)⁻¹ * (∑ j ∈ Finset.range M, p * r ^ j * T j) -
      r ^ 2 * ((1 - r ^ M)⁻¹ * ∑ j ∈ Finset.range M, p * r ^ j *
        (if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * (4 * x)).val % 3 = 1 then
          f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * (4 * x)).val / 3 : ℕ) : ZMod (3 ^ m)))
        else 0)) =
      p * T 0 + p * r * T 1
  simp_rw [h4_eq]
  rw [show (1 - r ^ M)⁻¹ * (∑ j ∈ Finset.range M, p * r ^ j * T j) -
      r ^ 2 * ((1 - r ^ M)⁻¹ * ∑ j ∈ Finset.range M, p * r ^ j * T (j + 2)) =
      (1 - r ^ M)⁻¹ * ((∑ j ∈ Finset.range M, p * r ^ j * T j) -
        r ^ 2 * ∑ j ∈ Finset.range M, p * r ^ j * T (j + 2)) by ring,
    hdiff_sum, inv_mul_cancel_left₀ hden_pos.ne']

private theorem vMinMarkovOpP_linear_sub_w12 (v_min m : ℕ) (p : ℝ)
    (f g : ZMod (3 ^ m) → ℝ) :
    vMinMarkovOpP v_min p m (fun u => f u - g u) =
      fun x => vMinMarkovOpP v_min p m f x - vMinMarkovOpP v_min p m g x := by
  funext x; unfold vMinMarkovOpP
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private theorem vMinMarkovOpP_lift3_comm_w12 (v_min m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (f : ZMod (3 ^ m) → ℝ) :
    vMinMarkovOpP v_min p (m + 1) (lift3 m f) = lift3 (m + 1) (vMinMarkovOpP v_min p m f) := by
  have h3p2 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
  have h3p1 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have h3dvd : 3 ^ (m + 1) ∣ 3 ^ (m + 2) := Nat.pow_dvd_pow 3 (Nat.le_succ _)
  have h3dvd3 : 3 ∣ 3 ^ (m + 1) := by rw [h3p1]; exact dvd_mul_right 3 _
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden1 : 0 < 1 - r ^ (2 * 3 ^ m) := by
    have : r ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity); linarith
  have hden2 : 0 < 1 - r ^ (2 * 3 ^ (m + 1)) := by
    have : r ^ (2 * 3 ^ (m + 1)) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity); linarith
  have h2ord : (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := two_pow_two_mul_three_pow_eq_one_w12 m
  funext x
  unfold vMinMarkovOpP lift3
  have hsplit : ∀ H : ℕ → ℝ,
      ∑ j ∈ Finset.range (2 * 3 ^ (m + 1)), H j =
        ∑ q ∈ Finset.range 3, ∑ r0 ∈ Finset.range (2 * 3 ^ m), H (r0 + q * (2 * 3 ^ m)) := by
    intro H
    have h3eq : 2 * 3 ^ (m + 1) = (2 * 3 ^ m + 2 * 3 ^ m) + 2 * 3 ^ m := by rw [h3p1]; ring
    rw [h3eq, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_mul, add_zero, one_mul]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun r0 _ => congrArg H (by ring)
    · refine Finset.sum_congr rfl fun r0 _ => congrArg H (by ring)
  have hper : ∀ (q r0 : ℕ),
      (((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) * x).val % 3 =
        ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * ((x.val : ℕ) : ZMod (3 ^ (m + 1)))).val % 3) ∧
      (((((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) * x).val / 3 : ℕ) : ZMod (3 ^ m)) =
        ((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * ((x.val : ℕ) : ZMod (3 ^ (m + 1)))).val / 3 : ℕ) : ZMod (3 ^ m))) := by
    intro q r0
    let y_hi := (2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) * x
    let y_lo := (2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * ((x.val : ℕ) : ZMod (3 ^ (m + 1)))
    have hcast : ((y_hi.val : ℕ) : ZMod (3 ^ (m + 1))) = y_lo := by
      have h1 : ZMod.castHom h3dvd (ZMod (3 ^ (m + 1))) y_hi = ((y_hi.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [← h1]; dsimp only [y_hi, y_lo]
      rw [map_mul, map_pow, map_ofNat, pow_add (2 : ZMod (3 ^ (m + 1))), pow_add (2 : ZMod (3 ^ (m + 1))),
        mul_comm q (2 * 3 ^ m), pow_mul, h2ord, one_pow, mul_one, ← pow_add (2 : ZMod (3 ^ (m + 1))),
        ZMod.castHom_apply, ZMod.cast_eq_val]
    have hval_mod : y_hi.val % 3 ^ (m + 1) = y_lo.val := by
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast] at hv; exact hv
    have hmod3 : y_hi.val % 3 = y_lo.val % 3 := by
      rw [← hval_mod, Nat.mod_mod_of_dvd _ h3dvd3]
    have hdiv : ((y_hi.val / 3 : ℕ) : ZMod (3 ^ m)) = ((y_lo.val / 3 : ℕ) : ZMod (3 ^ m)) := by
      set q0 := y_hi.val / 3 ^ (m + 1)
      have hdm : y_hi.val = y_lo.val + (q0 * 3 ^ m) * 3 := by
        have hbase : y_hi.val = y_lo.val + q0 * 3 ^ (m + 1) := by
          rw [← hval_mod, mul_comm]; exact (Nat.mod_add_div y_hi.val (3 ^ (m + 1))).symm
        have hq3 : q0 * 3 ^ (m + 1) = (q0 * 3 ^ m) * 3 := by rw [h3p1]; ring
        rw [hbase, hq3]
      have hd : y_hi.val / 3 = y_lo.val / 3 + q0 * 3 ^ m := by
        rw [hdm, Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
      rw [hd, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    exact ⟨hmod3, hdiv⟩
  rw [hsplit]
  have hval_cast : ∀ (u : ZMod (3 ^ (m + 1))),
      (((u.val : ℕ) : ZMod (3 ^ m))) = (((u.val : ℕ) : ZMod (3 ^ m))) := fun _ => rfl
  have hinner : ∀ q r0 : ℕ,
      p * r ^ (r0 + q * (2 * 3 ^ m)) *
        (if ((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) * x).val % 3 = 1 then
          (1 / 3 : ℝ) * f ((((((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) * x).val / 3 : ℕ) : ZMod (3 ^ (m + 1))).val : ℕ) : ZMod (3 ^ m))
         else 0) =
      r ^ (q * (2 * 3 ^ m)) *
        ((1 / 3 : ℝ) * (p * r ^ r0 *
          (if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * ((x.val : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 = 1 then
            f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * ((x.val : ℕ) : ZMod (3 ^ (m + 1)))).val / 3 : ℕ) : ZMod (3 ^ m)))
           else 0))) := by
    intro q r0
    have hp := hper q r0
    rw [hp.1]
    have hdiv_cast : ∀ a : ℕ, ((((a : ZMod (3 ^ (m + 1))).val : ℕ) : ZMod (3 ^ m))) = (a : ZMod (3 ^ m)) := by
      intro a
      have hdvd_m : 3 ^ m ∣ 3 ^ (m + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ m)
      have h1 : ZMod.castHom hdvd_m (ZMod (3 ^ m)) (a : ZMod (3 ^ (m + 1))) =
          ((((a : ZMod (3 ^ (m + 1))).val : ℕ) : ZMod (3 ^ m))) := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [← h1, map_natCast]
    rw [hdiv_cast, hp.2, pow_add]
    split_ifs <;> ring
  change (1 - r ^ (2 * 3 ^ (m + 1)))⁻¹ *
      ∑ q ∈ Finset.range 3, ∑ r0 ∈ Finset.range (2 * 3 ^ m),
        p * r ^ (r0 + q * (2 * 3 ^ m)) *
          (if ((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) * x).val % 3 = 1 then
            (1 / 3 : ℝ) * f ((((((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) * x).val / 3 : ℕ) : ZMod (3 ^ (m + 1))).val : ℕ) : ZMod (3 ^ m))
           else 0) =
      (1 / 3 : ℝ) * ((1 - r ^ (2 * 3 ^ m))⁻¹ *
        ∑ r0 ∈ Finset.range (2 * 3 ^ m), p * r ^ r0 *
          (if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * ((x.val : ℕ) : ZMod (3 ^ (m + 1)))).val % 3 = 1 then
            f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * ((x.val : ℕ) : ZMod (3 ^ (m + 1)))).val / 3 : ℕ) : ZMod (3 ^ m)))
           else 0))
  simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul]
  have hgeom3 : ∑ q ∈ Finset.range 3, r ^ (q * (2 * 3 ^ m)) =
      (1 - r ^ (2 * 3 ^ (m + 1))) / (1 - r ^ (2 * 3 ^ m)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_mul, pow_zero, one_mul]
    have hpow2 : r ^ (2 * (2 * 3 ^ m)) = (r ^ (2 * 3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    have hpow3 : r ^ (2 * 3 ^ (m + 1)) = (r ^ (2 * 3 ^ m)) ^ 3 := by
      rw [h3p1, show 2 * (3 * 3 ^ m) = (2 * 3 ^ m) * 3 by ring, pow_mul]
    rw [hpow2, hpow3]; field_simp [hden1.ne']; ring
  rw [hgeom3]
  field_simp [hden1.ne', hden2.ne']

/-- **EXACT UNIVERSAL `×4`-DIRICHLET ENERGY IDENTITY (`[JN1A]`, ALL `v_min : ℕ`, ALL `p ∈ (0, 1)`, ALL `N : ℕ`)**:
1. **Universal Operator Identity (ANY `f : ZMod (3^m) → ℝ`)**:
   `‖P_p f‖_2^2 + ((1 - p)^2 / (p^2 (2 - p)^2)) Dir_4(P_p f) = K_p(0) ‖f‖_2^2`,
   yielding the immediate sharp `d = 1` operator-norm bound `‖P_p f‖_2^2 ≤ K_p(0) ‖f‖_2^2`.
2. **Exact `E_{N+1}` `×4`-Dirichlet Identity & Exact `B_{N+1}(4, 0)` Formula**:
   `E_{N+1} + α_p Dir_4(μ_{N+1}) = K_p(0) E_N` and
   `2 (1 - p)^2 B_{N+1}(4, 0) = (1 + (1 - p)^4) E_{N+1} - 3 p^2 (1 + (1 - p)^2) E_N`.
3. **Exact `shellL2(N + 1)` `×4`-Dirichlet Energy Identity**:
   `shellL2(N + 1) + α_p Dir_4(δ_{N+1}) = K_p(0) shellL2(N)` for ALL `v_min, p ∈ (0, 1), N : ℕ`!
4. **Critical Collatz `p = 1 / 2` Specialization**:
   `α_{1/2} = 4 / 9`, `K_{1/2}(0) = 5 / 3`, and
   **`shellL2(N + 1) + (4 / 9) Dir_4(δ_{N+1}) = (5 / 3) shellL2(N)`**! -/
theorem exact_universal_dirichlet4_energy_identity :
    (∀ (v_min m : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ (f : ZMod (3 ^ m) → ℝ),
      norm2SqThreePow (m + 1) (vMinMarkovOpP v_min p m f) +
        dirichlet4Coeff p * dirichlet4Energy (m + 1) (vMinMarkovOpP v_min p m f) =
        dirichlet4KernelZero p * norm2SqThreePow m f ∧
      norm2SqThreePow (m + 1) (vMinMarkovOpP v_min p m f) ≤
        dirichlet4KernelZero p * norm2SqThreePow m f) ∧
    (∀ (v_min N : ℕ) {p : ℝ}, 0 < p → p < 1 →
      vMinSyrL2P v_min p (N + 1) +
        dirichlet4Coeff p * dirichlet4Energy (N + 1) (vMinSyrMeasureP v_min p (N + 1)) =
        dirichlet4KernelZero p * vMinSyrL2P v_min p N ∧
      2 * (1 - p) ^ 2 * affineCorrB v_min p (N + 1) 4 0 =
        (1 + (1 - p) ^ 4) * vMinSyrL2P v_min p (N + 1) -
          3 * p ^ 2 * (1 + (1 - p) ^ 2) * vMinSyrL2P v_min p N) ∧
    (∀ (v_min N : ℕ) {p : ℝ}, 0 < p → p < 1 →
      vMinShellL2P v_min p (N + 1) +
        dirichlet4Coeff p *
          dirichlet4Energy (N + 2)
            (shellDiff3 (N + 1) (vMinSyrMeasureP v_min p (N + 2)) (vMinSyrMeasureP v_min p (N + 1))) =
        dirichlet4KernelZero p * vMinShellL2P v_min p N) ∧
    (dirichlet4Coeff (1 / 2) = 4 / 9 ∧ dirichlet4KernelZero (1 / 2) = 5 / 3 ∧
      ∀ (v_min N : ℕ),
        vMinShellL2P v_min (1 / 2) (N + 1) +
          (4 / 9 : ℝ) *
            dirichlet4Energy (N + 2)
              (shellDiff3 (N + 1) (vMinSyrMeasureP v_min (1 / 2) (N + 2))
                (vMinSyrMeasureP v_min (1 / 2) (N + 1))) =
          (5 / 3 : ℝ) * vMinShellL2P v_min (1 / 2) N) := by
  have huniv_aux : ∀ (v_min m : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ (f : ZMod (3 ^ m) → ℝ),
      let g := vMinMarkovOpP v_min p m f
      ((1 + (1 - p) ^ 4) * norm2SqThreePow (m + 1) g -
        2 * (1 - p) ^ 2 * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), g x * g (4 * x)) =
        3 * p ^ 2 * (1 + (1 - p) ^ 2) * norm2SqThreePow m f) ∧
      (norm2SqThreePow (m + 1) g + dirichlet4Coeff p * dirichlet4Energy (m + 1) g =
        dirichlet4KernelZero p * norm2SqThreePow m f) := by
    intro v_min m p hp0 hp1 f
    dsimp only
    set g := vMinMarkovOpP v_min p m f
    set r : ℝ := 1 - p
    have h2mp : 2 - p ≠ 0 := by linarith
    let F0 : ZMod (3 ^ (m + 1)) → ℝ := fun x =>
      if ((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val % 3 = 1 then
        f (((((2 : ZMod (3 ^ (m + 1))) ^ v_min * x).val / 3 : ℕ) : ZMod (3 ^ m)))
      else 0
    let F1 : ZMod (3 ^ (m + 1)) → ℝ := fun x =>
      if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + 1) * x).val % 3 = 1 then
        f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + 1) * x).val / 3 : ℕ) : ZMod (3 ^ m)))
      else 0
    have hdisj : ∀ x : ZMod (3 ^ (m + 1)), F0 x * F1 x = 0 := by
      intro x; dsimp only [F0, F1]
      split_ifs with h0 h1
      · exfalso
        have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        set y := (2 : ZMod (3 ^ (m + 1))) ^ v_min * x
        have hy2 : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + 1) * x = 2 * y := by
          dsimp only [y]; rw [pow_succ (2 : ZMod (3 ^ (m + 1))) v_min]; ring
        have hcast := congrArg (ZMod.castHom h3dvd (ZMod 3)) hy2
        conv_rhs at hcast => rw [map_mul, map_ofNat]
        rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val] at hcast
        have hv := congrArg ZMod.val hcast
        rw [ZMod.val_natCast, h1, ZMod.val_mul, show (2 : ZMod 3).val = 2 by decide, ZMod.val_natCast, h0] at hv
        norm_num at hv
      · ring
      · ring
      · ring
    have hsum_sq : ∑ x : ZMod (3 ^ (m + 1)), (g x - r ^ 2 * g (4 * x)) ^ 2 =
        p ^ 2 * (1 + r ^ 2) * ∑ u : ZMod (3 ^ m), (f u) ^ 2 := by
      have hpt : ∀ x : ZMod (3 ^ (m + 1)),
          (g x - r ^ 2 * g (4 * x)) ^ 2 = p ^ 2 * (F0 x) ^ 2 + p ^ 2 * r ^ 2 * (F1 x) ^ 2 := by
        intro x
        have hcan := vMinMarkovOpP_four_shift_cancellation v_min m hp0 hp1 f x
        have hd := hdisj x
        calc (g x - r ^ 2 * g (4 * x)) ^ 2
            = (p * F0 x + p * r * F1 x) ^ 2 := by rw [hcan]
          _ = p ^ 2 * (F0 x) ^ 2 + p ^ 2 * r ^ 2 * (F1 x) ^ 2 + 2 * p ^ 2 * r * (F0 x * F1 x) := by ring
          _ = p ^ 2 * (F0 x) ^ 2 + p ^ 2 * r ^ 2 * (F1 x) ^ 2 := by rw [hd, mul_zero, add_zero]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [sum_shift_step_sq_w12 m v_min f, sum_shift_step_sq_w12 m (v_min + 1) f]; ring
    have h4bij : ∑ x : ZMod (3 ^ (m + 1)), (g (4 * x)) ^ 2 = ∑ x : ZMod (3 ^ (m + 1)), (g x) ^ 2 := by
      have h4 : (fun x : ZMod (3 ^ (m + 1)) => (4 : ZMod (3 ^ (m + 1))) * x) =
          (fun x : ZMod (3 ^ (m + 1)) => (2 : ZMod (3 ^ (m + 1))) ^ 2 * x) := by
        funext x; norm_num
      rw [show (∑ x : ZMod (3 ^ (m + 1)), (g (4 * x)) ^ 2) =
          ∑ x : ZMod (3 ^ (m + 1)), (g ((2 : ZMod (3 ^ (m + 1))) ^ 2 * x)) ^ 2 by
          refine Finset.sum_congr rfl fun x _ => by rw [show (4 : ZMod (3 ^ (m + 1))) = 2 ^ 2 by norm_num]]
      exact Fintype.sum_bijective _ (zmod_mul_two_pow_bijective_w12 (m + 1) 2) _ (fun y => (g y) ^ 2) (fun _ => rfl)
    have hLHS : ∑ x : ZMod (3 ^ (m + 1)), (g x - r ^ 2 * g (4 * x)) ^ 2 =
        (1 + r ^ 4) * (∑ x : ZMod (3 ^ (m + 1)), (g x) ^ 2) -
        2 * r ^ 2 * (∑ x : ZMod (3 ^ (m + 1)), g x * g (4 * x)) := by
      have hexp : ∀ x : ZMod (3 ^ (m + 1)),
          (g x - r ^ 2 * g (4 * x)) ^ 2 = (g x) ^ 2 + r ^ 4 * (g (4 * x)) ^ 2 - 2 * r ^ 2 * (g x * g (4 * x)) :=
        fun x => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h4bij]; ring
    have hdir : dirichlet4Energy (m + 1) g =
        2 * norm2SqThreePow (m + 1) g -
        2 * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), g x * g (4 * x)) := by
      unfold dirichlet4Energy norm2SqThreePow
      have hexp : ∀ x : ZMod (3 ^ (m + 1)), (g x - g (4 * x)) ^ 2 = (g x) ^ 2 + (g (4 * x)) ^ 2 - 2 * (g x * g (4 * x)) :=
        fun x => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h4bij]; ring
    have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by rw [pow_succ']; push_cast; rfl
    have hB4 : (1 + r ^ 4) * norm2SqThreePow (m + 1) g -
        2 * r ^ 2 * (((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), g x * g (4 * x)) =
        3 * p ^ 2 * (1 + r ^ 2) * norm2SqThreePow m f := by
      unfold norm2SqThreePow
      rw [hLHS] at hsum_sq
      have hmul := congrArg (((3 ^ (m + 1) : ℕ) : ℝ) * ·) hsum_sq
      rw [h3p] at hmul ⊢
      linarith
    have hDirId : norm2SqThreePow (m + 1) g + dirichlet4Coeff p * dirichlet4Energy (m + 1) g =
        dirichlet4KernelZero p * norm2SqThreePow m f := by
      unfold dirichlet4Coeff dirichlet4KernelZero
      have hcomb : p ^ 2 * (2 - p) ^ 2 * norm2SqThreePow (m + 1) g + r ^ 2 * dirichlet4Energy (m + 1) g =
          3 * p ^ 2 * (1 + r ^ 2) * norm2SqThreePow m f := by
        rw [hdir]
        have hfac : p ^ 2 * (2 - p) ^ 2 = (1 - r ^ 2) ^ 2 := by dsimp only [r]; ring
        rw [hfac]; linarith [hB4]
      dsimp only [r] at hcomb ⊢
      field_simp [hp0.ne', h2mp]
      linarith
    exact ⟨hB4, hDirId⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v_min m p hp0 hp1 f
    have h := (huniv_aux v_min m hp0 hp1 f).2
    have hcoef_nn : 0 ≤ dirichlet4Coeff p := by unfold dirichlet4Coeff; positivity
    have hdir_nn : 0 ≤ dirichlet4Energy (m + 1) (vMinMarkovOpP v_min p m f) := by
      unfold dirichlet4Energy
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact ⟨h, by nlinarith⟩
  · intro v_min N p hp0 hp1
    have h := huniv_aux v_min N hp0 hp1 (vMinSyrMeasureP v_min p N)
    dsimp only at h
    have hL2 : ∀ k, norm2SqThreePow k (vMinSyrMeasureP v_min p k) = vMinSyrL2P v_min p k := fun _ => rfl
    have hB4_eq : ((3 ^ (N + 1) : ℕ) : ℝ) *
        ∑ x : ZMod (3 ^ (N + 1)), vMinSyrMeasureP v_min p (N + 1) x * vMinSyrMeasureP v_min p (N + 1) (4 * x) =
        affineCorrB v_min p (N + 1) 4 0 := by
      unfold affineCorrB; congr 1
      refine Finset.sum_congr rfl fun x _ => by rw [add_zero]
    change _ ∧ _
    have h1 : vMinSyrL2P v_min p (N + 1) +
        dirichlet4Coeff p * dirichlet4Energy (N + 1) (vMinSyrMeasureP v_min p (N + 1)) =
        dirichlet4KernelZero p * vMinSyrL2P v_min p N := h.2
    have h2 : 2 * (1 - p) ^ 2 * affineCorrB v_min p (N + 1) 4 0 =
        (1 + (1 - p) ^ 4) * vMinSyrL2P v_min p (N + 1) -
        3 * p ^ 2 * (1 + (1 - p) ^ 2) * vMinSyrL2P v_min p N := by
      have hb := h.1
      change (1 + (1 - p) ^ 4) * vMinSyrL2P v_min p (N + 1) -
          2 * (1 - p) ^ 2 * (((3 ^ (N + 1) : ℕ) : ℝ) *
            ∑ x : ZMod (3 ^ (N + 1)), vMinSyrMeasureP v_min p (N + 1) x * vMinSyrMeasureP v_min p (N + 1) (4 * x)) =
          3 * p ^ 2 * (1 + (1 - p) ^ 2) * vMinSyrL2P v_min p N at hb
      rw [hB4_eq] at hb; linarith
    exact ⟨h1, h2⟩
  · intro v_min N p hp0 hp1
    set δN := shellDiff3 N (vMinSyrMeasureP v_min p (N + 1)) (vMinSyrMeasureP v_min p N)
    set δN1 := shellDiff3 (N + 1) (vMinSyrMeasureP v_min p (N + 2)) (vMinSyrMeasureP v_min p (N + 1))
    have hmap : vMinMarkovOpP v_min p (N + 1) δN = δN1 := by
      dsimp only [δN, δN1]; unfold shellDiff3
      rw [vMinMarkovOpP_linear_sub_w12, vMinMarkovOpP_lift3_comm_w12 v_min N hp0 hp1]
      rfl
    have hsh : ∀ k, norm2SqThreePow (k + 1)
        (shellDiff3 k (vMinSyrMeasureP v_min p (k + 1)) (vMinSyrMeasureP v_min p k)) =
        vMinShellL2P v_min p k := by
      intro k
      have ht := displacedCorrA_telescoping v_min hp0 hp1 k 0
      dsimp only at ht
      have hA0 : ∀ n, displacedCorrA v_min p n 0 = vMinSyrL2P v_min p n := fun n => by
        unfold displacedCorrA vMinSyrL2P; congr 1
        refine Finset.sum_congr rfl fun u _ => by dsimp only [tFourIter]; rw [sq]
      rw [hA0, hA0] at ht
      unfold norm2SqThreePow vMinShellL2P; rw [← ht]; congr 1
      refine Finset.sum_congr rfl fun u _ => by dsimp only [tFourIter]; rw [sq]
    have h := (huniv_aux v_min (N + 1) hp0 hp1 δN).2
    rw [hmap, hsh (N + 1), hsh N] at h
    exact h
  · have hα : dirichlet4Coeff (1 / 2) = 4 / 9 := by unfold dirichlet4Coeff; norm_num
    have hK : dirichlet4KernelZero (1 / 2) = 5 / 3 := by unfold dirichlet4KernelZero; norm_num
    refine ⟨hα, hK, fun v_min N => ?_⟩
    set δN := shellDiff3 N (vMinSyrMeasureP v_min (1 / 2) (N + 1)) (vMinSyrMeasureP v_min (1 / 2) N)
    set δN1 := shellDiff3 (N + 1) (vMinSyrMeasureP v_min (1 / 2) (N + 2)) (vMinSyrMeasureP v_min (1 / 2) (N + 1))
    have hmap : vMinMarkovOpP v_min (1 / 2) (N + 1) δN = δN1 := by
      dsimp only [δN, δN1]; unfold shellDiff3
      rw [vMinMarkovOpP_linear_sub_w12, vMinMarkovOpP_lift3_comm_w12 v_min N (by norm_num) (by norm_num)]
      rfl
    have hsh : ∀ k, norm2SqThreePow (k + 1)
        (shellDiff3 k (vMinSyrMeasureP v_min (1 / 2) (k + 1)) (vMinSyrMeasureP v_min (1 / 2) k)) =
        vMinShellL2P v_min (1 / 2) k := by
      intro k
      have ht := displacedCorrA_telescoping v_min (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) k 0
      dsimp only at ht
      have hA0 : ∀ n, displacedCorrA v_min (1 / 2) n 0 = vMinSyrL2P v_min (1 / 2) n := fun n => by
        unfold displacedCorrA vMinSyrL2P; congr 1
        refine Finset.sum_congr rfl fun u _ => by dsimp only [tFourIter]; rw [sq]
      rw [hA0, hA0] at ht
      unfold norm2SqThreePow vMinShellL2P; rw [← ht]; congr 1
      refine Finset.sum_congr rfl fun u _ => by dsimp only [tFourIter]; rw [sq]
    have h := (huniv_aux v_min (N + 1) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) δN).2
    rw [hmap, hsh (N + 1), hsh N, hα, hK] at h
    exact h

-- ============================================================================
-- §2. `[JM1C]` + `[JN1B]` + `[JO1A]` BARRIERS #15–#16 & GRAND AMENABILITY BARRIER #17
-- ============================================================================

/-- Physical zero-support pure-shell subspace `W_{b+1}^{(0)} = {g ∈ W_{b+1} : ∀ w, 3 ∣ w → g(w) = 0}`. -/
def IsZeroSupportPureShell (b : ℕ) (g : ZMod (3 ^ (b + 1)) → ℝ) : Prop :=
  IsPureShell b g ∧ ∀ w : ZMod (3 ^ (b + 1)), w.val % 3 = 0 → g w = 0

/-- `d`-step iterate of `vMinMarkovOpP v_min p` mapping `ZMod (3^b) → ℝ` to `ZMod (3^(b+d)) → ℝ`. -/
noncomputable def vMinMarkovIter (v_min : ℕ) (p : ℝ) (b : ℕ) :
    (d : ℕ) → (ZMod (3 ^ b) → ℝ) → (ZMod (3 ^ (b + d)) → ℝ)
  | 0, f => f
  | d + 1, f => vMinMarkovOpP v_min p (b + d) (vMinMarkovIter v_min p b d f)

/-- Measure-normalized unit support function `(1 / 3) · 1_{3 ∤ u}` on `ZMod (3^1)` (`‖unitSupportBase‖_2^2 = 2 / 3`). -/
noncomputable def unitSupportBase : ZMod (3 ^ 1) → ℝ :=
  fun u => if u = 0 then 0 else 1 / 3

/-- Exact Barrier #16 sharp `d = 1` constant on physical zero-support pure shell `W_b^{(0)}`:
`C_supp(p) = 3 (1 + r^2) (1 + r^4) / ((1 + r)^2 (1 + r^2 + r^4))` (`r = 1 - p`, `C_supp(1/2) = 85 / 63`). -/
noncomputable def barrierSixteenCSupp (p : ℝ) : ℝ :=
  let r := 1 - p
  3 * (1 + r ^ 2) * (1 + r ^ 4) / ((1 + r) ^ 2 * (1 + r ^ 2 + r ^ 4))

/-- `3`-fiber marginalization operator `marg3 m g (y) = ∑_{ℓ : Fin 3} g(y + ℓ · 3^m)`. -/
noncomputable def marg3 (m : ℕ) (g : ZMod (3 ^ (m + 1)) → ℝ) (y : ZMod (3 ^ m)) : ℝ :=
  ∑ ℓ : Fin 3, g ((y.val + ℓ.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))

private theorem norm2Sq_marg3_le_w12 (m : ℕ) (g : ZMod (3 ^ (m + 1)) → ℝ) :
    norm2SqThreePow m (marg3 m g) ≤ norm2SqThreePow (m + 1) g := by
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  let e : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
    { toFun := fun yc => ((yc.1.val + yc.2.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
      invFun := fun u => (((u.val : ℕ) : ZMod (3 ^ m)),
        ⟨u.val / 3 ^ m, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3p]; exact u.val_lt)⟩)
      left_inv := fun ⟨y, c⟩ => by
        have hlt : y.val + c.val * 3 ^ m < 3 ^ (m + 1) := by
          have hy := y.val_lt; have hc := c.isLt; nlinarith
        have hval : ((y.val + c.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))).val = y.val + c.val * 3 ^ m := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        refine Prod.ext (ZMod.val_injective _ ?_) (Fin.ext ?_)
        · dsimp only; rw [hval, ZMod.val_natCast, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.val_lt]
        · dsimp only; rw [hval]
          have hpos : 0 < 3 ^ m := by positivity
          rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt y.val_lt, zero_add]
      right_inv := fun u => by
        have hmod : (((u.val : ℕ) : ZMod (3 ^ m))).val = u.val % 3 ^ m := by rw [ZMod.val_natCast]
        dsimp only; rw [hmod]
        have hdm : u.val % 3 ^ m + (u.val / 3 ^ m) * 3 ^ m = u.val := by
          rw [mul_comm]; exact Nat.mod_add_div u.val (3 ^ m)
        rw [hdm, ZMod.natCast_zmod_val] }
  unfold norm2SqThreePow marg3
  rw [← Fintype.sum_equiv e (fun yc => (g (e yc)) ^ 2) (fun u => (g u) ^ 2) (fun _ => rfl),
    Fintype.sum_prod_type]
  rw [show ((3 ^ (m + 1) : ℕ) : ℝ) = ((3 ^ m : ℕ) : ℝ) * 3 by rw [h3p]; push_cast; ring, mul_assoc]
  conv_rhs => rw [Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (Nat.cast_nonneg (3 ^ m) : (0 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ))
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp only [e]
  set a := g ((y.val + (0 : Fin 3).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
  set b := g ((y.val + (1 : Fin 3).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
  set c := g ((y.val + (2 : Fin 3).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
  change (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2)
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]

private theorem marg3_vMinMarkovOpP_comm_w12 (v_min m : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (g : ZMod (3 ^ (m + 1)) → ℝ) :
    marg3 (m + 1) (vMinMarkovOpP v_min p (m + 1) g) = vMinMarkovOpP v_min p m (marg3 m g) := by
  have h3p2 : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
  have h3p1 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have h3dvd : 3 ^ (m + 1) ∣ 3 ^ (m + 2) := Nat.pow_dvd_pow 3 (Nat.le_succ _)
  have h3dvd3 : 3 ∣ 3 ^ (m + 1) := by rw [h3p1]; exact dvd_mul_right 3 _
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hden1 : 0 < 1 - r ^ (2 * 3 ^ m) := by
    have : r ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity); linarith
  have hden2 : 0 < 1 - r ^ (2 * 3 ^ (m + 1)) := by
    have : r ^ (2 * 3 ^ (m + 1)) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity); linarith
  have h2ord : (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := two_pow_two_mul_three_pow_eq_one_w12 m
  funext y
  unfold marg3 vMinMarkovOpP
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsplit : ∀ H : ℕ → ℝ,
      ∑ j ∈ Finset.range (2 * 3 ^ (m + 1)), H j =
        ∑ q ∈ Finset.range 3, ∑ r0 ∈ Finset.range (2 * 3 ^ m), H (r0 + q * (2 * 3 ^ m)) := by
    intro H
    have h3eq : 2 * 3 ^ (m + 1) = (2 * 3 ^ m + 2 * 3 ^ m) + 2 * 3 ^ m := by rw [h3p1]; ring
    rw [h3eq, Finset.sum_range_add, Finset.sum_range_add,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_mul, add_zero, one_mul]
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun r0 _ => congrArg H (by ring)
    · refine Finset.sum_congr rfl fun r0 _ => congrArg H (by ring)
  rw [hsplit]
  -- For each (q, r0), summing over ℓ : Fin 3 gives marg3 m g u whenever (2^(v_min+r0)*y).val % 3 = 1!
  have hfib : ∀ q r0 : ℕ,
      ∑ ℓ : Fin 3, p * r ^ (r0 + q * (2 * 3 ^ m)) *
        (if ((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) *
              ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val % 3 = 1 then
          g (((((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) *
                ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val / 3 : ℕ) : ZMod (3 ^ (m + 1))))
         else 0) =
      r ^ (q * (2 * 3 ^ m)) *
        (p * r ^ r0 *
          (if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * y).val % 3 = 1 then
            ∑ ℓ' : Fin 3, g ((((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * y).val / 3 : ℕ) : ZMod (3 ^ m)).val +
              ℓ'.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
           else 0)) := by
    intro q r0
    rw [← Finset.mul_sum, show p * r ^ (r0 + q * (2 * 3 ^ m)) = r ^ (q * (2 * 3 ^ m)) * (p * r ^ r0) by
      rw [pow_add]; ring, mul_assoc]
    congr 2
    set a2 : ZMod (3 ^ (m + 2)) := (2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m)))
    set z0 : ZMod (3 ^ (m + 1)) := (2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * y
    have hcast_prod : ∀ ℓ : Fin 3,
        (((a2 * ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val : ℕ) : ZMod (3 ^ (m + 1))) = z0 := by
      intro ℓ
      have h1 : ZMod.castHom h3dvd (ZMod (3 ^ (m + 1)))
          (a2 * ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))) =
          (((a2 * ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val : ℕ) : ZMod (3 ^ (m + 1))) := by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [← h1]
      dsimp only [a2, z0]
      rw [map_mul, map_pow, map_ofNat, pow_add (2 : ZMod (3 ^ (m + 1))), pow_add (2 : ZMod (3 ^ (m + 1))),
        mul_comm q (2 * 3 ^ m), pow_mul, h2ord, one_pow, mul_one, ← pow_add (2 : ZMod (3 ^ (m + 1))),
        map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
    have hmod_eq : ∀ ℓ : Fin 3,
        (a2 * ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val % 3 = z0.val % 3 := by
      intro ℓ
      have hv := congrArg ZMod.val (hcast_prod ℓ)
      rw [ZMod.val_natCast] at hv
      rw [← hv, Nat.mod_mod_of_dvd _ h3dvd3]
    simp_rw [hmod_eq]
    by_cases h1 : z0.val % 3 = 1
    · simp only [h1, ↓reduceIte]
      have hz0_div_lt : z0.val / 3 < 3 ^ m := Nat.div_lt_of_lt_mul (by rw [← h3p1]; exact z0.val_lt)
      have hz0_cast_val : (((z0.val / 3 : ℕ) : ZMod (3 ^ m))).val = z0.val / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hz0_div_lt]
      simp_rw [hz0_cast_val]
      -- Show ℓ ↦ ((a2 * (y + ℓ * 3^(m+1))).val / 3 : ZMod (3^(m+1))) bijects Fin 3 onto {z0.val/3 + ℓ' * 3^m}!
      let f_map : Fin 3 → Fin 3 := fun ℓ =>
        ⟨((a2 * ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val / 3 ^ (m + 1)),
          Nat.div_lt_of_lt_mul (by
            have hlt := ZMod.val_lt (a2 * ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))))
            have h3eq : 3 ^ (m + 2) = 3 ^ (m + 1) * 3 := by rw [h3p2, mul_comm]
            exact h3eq ▸ hlt)⟩
      have hf_eq : ∀ ℓ : Fin 3,
          (((a2 * ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) =
          ((z0.val / 3 + (f_map ℓ).val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
        intro ℓ
        set w := a2 * ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))
        have hmod : w.val % 3 ^ (m + 1) = z0.val := by
          have hv := congrArg ZMod.val (hcast_prod ℓ); rw [ZMod.val_natCast] at hv; exact hv
        have hdm : w.val = z0.val + ((f_map ℓ).val * 3 ^ m) * 3 := by
          have hbase : w.val = z0.val + (f_map ℓ).val * 3 ^ (m + 1) := by
            dsimp only [f_map]; rw [← hmod, mul_comm]; exact (Nat.mod_add_div w.val (3 ^ (m + 1))).symm
          have hq3 : (f_map ℓ).val * 3 ^ (m + 1) = ((f_map ℓ).val * 3 ^ m) * 3 := by rw [h3p1]; ring
          rw [hbase, hq3]
        congr 1
        rw [hdm, Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
      have hf_inj : Function.Injective f_map := by
        intro ℓ₁ ℓ₂ hEq
        have hval_eq :
            (a2 * ((y.val + ℓ₁.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val =
            (a2 * ((y.val + ℓ₂.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val := by
          have hdiv := congrArg Fin.val hEq
          have hm1 : (a2 * ((y.val + ℓ₁.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val % 3 ^ (m + 1) = z0.val := by
            have hv := congrArg ZMod.val (hcast_prod ℓ₁); rw [ZMod.val_natCast] at hv; exact hv
          have hm2 : (a2 * ((y.val + ℓ₂.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val % 3 ^ (m + 1) = z0.val := by
            have hv := congrArg ZMod.val (hcast_prod ℓ₂); rw [ZMod.val_natCast] at hv; exact hv
          have hd1 := (Nat.mod_add_div (a2 * ((y.val + ℓ₁.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val (3 ^ (m + 1))).symm
          have hd2 := (Nat.mod_add_div (a2 * ((y.val + ℓ₂.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val (3 ^ (m + 1))).symm
          rw [hm1] at hd1; rw [hm2] at hd2; dsimp only [f_map] at hdiv
          rw [hd1, hd2, hdiv]
        have hz_eq := ZMod.val_injective _ hval_eq
        have hmul_inj := (zmod_mul_two_pow_bijective_w12 (m + 2) (v_min + (r0 + q * (2 * 3 ^ m)))).1 hz_eq
        have hv := congrArg ZMod.val hmul_inj
        have hlt1 : y.val + ℓ₁.val * 3 ^ (m + 1) < 3 ^ (m + 2) := by have hy := y.val_lt; have hℓ := ℓ₁.isLt; nlinarith
        have hlt2 : y.val + ℓ₂.val * 3 ^ (m + 1) < 3 ^ (m + 2) := by have hy := y.val_lt; have hℓ := ℓ₂.isLt; nlinarith
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        have hpos : 0 < 3 ^ (m + 1) := by positivity
        exact Fin.ext (by nlinarith)
      have hf_bij : Function.Bijective f_map := Finite.injective_iff_bijective.mp hf_inj
      simp_rw [hf_eq]
      exact Fintype.sum_bijective f_map hf_bij _ _ (fun _ => rfl)
    · simp only [h1, ↓reduceIte, Finset.sum_const_zero]
  change (1 - r ^ (2 * 3 ^ (m + 1)))⁻¹ *
      ∑ q ∈ Finset.range 3, ∑ r0 ∈ Finset.range (2 * 3 ^ m),
        ∑ ℓ : Fin 3, p * r ^ (r0 + q * (2 * 3 ^ m)) *
          (if ((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) *
                ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val % 3 = 1 then
            g (((((2 : ZMod (3 ^ (m + 2))) ^ (v_min + (r0 + q * (2 * 3 ^ m))) *
                  ((y.val + ℓ.val * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))).val / 3 : ℕ) : ZMod (3 ^ (m + 1))))
           else 0) =
      (1 - r ^ (2 * 3 ^ m))⁻¹ *
        ∑ r0 ∈ Finset.range (2 * 3 ^ m), p * r ^ r0 *
          (if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * y).val % 3 = 1 then
            ∑ ℓ' : Fin 3, g ((((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + r0) * y).val / 3 : ℕ) : ZMod (3 ^ m)).val +
              ℓ'.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
           else 0)
  simp_rw [hfib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hgeom3 : ∑ q ∈ Finset.range 3, r ^ (q * (2 * 3 ^ m)) =
      (1 - r ^ (2 * 3 ^ (m + 1))) / (1 - r ^ (2 * 3 ^ m)) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_mul, pow_zero, one_mul]
    have hpow2 : r ^ (2 * (2 * 3 ^ m)) = (r ^ (2 * 3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    have hpow3 : r ^ (2 * 3 ^ (m + 1)) = (r ^ (2 * 3 ^ m)) ^ 3 := by
      rw [h3p1, show 2 * (3 * 3 ^ m) = (2 * 3 ^ m) * 3 by ring, pow_mul]
    rw [hpow2, hpow3]; field_simp [hden1.ne']; ring
  rw [hgeom3]
  field_simp [hden1.ne', hden2.ne']

private theorem vMinMarkovOpP_smul_w12 (v_min m : ℕ) (p c : ℝ) (f : ZMod (3 ^ m) → ℝ) :
    vMinMarkovOpP v_min p m (fun u => c * f u) = fun x => c * vMinMarkovOpP v_min p m f x := by
  funext x; unfold vMinMarkovOpP
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private def hit9W12 (c y : ZMod (3 ^ 2)) : Bool :=
  decide ((c * y).val % 3 = 1 ∧ (((c * y).val / 3 : ℕ) : ZMod (3 ^ 1)) ≠ 0)

private theorem barrierSixteen_d1_exact_w12 (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (3 / 2 : ℝ) * norm2SqThreePow 2 (vMinMarkovIter v_min p 1 1 unitSupportBase) =
      barrierSixteenCSupp p := by
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1r6 : 1 - r ^ 6 ≠ 0 := by have : r ^ 6 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have h1r2 : 1 - r ^ 2 ≠ 0 := by have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have h1pr : 1 + r ≠ 0 := by linarith
  have h1r24 : 1 + r ^ 2 + r ^ 4 ≠ 0 := by positivity
  -- Shifting x ↦ 2^{v_min} * x permutes ZMod 9 without changing ∑_x (f x)^2!
  have hshift_eq : ∀ x : ZMod (3 ^ 2),
      vMinMarkovIter v_min p 1 1 unitSupportBase x =
        vMinMarkovOpP 0 p 1 unitSupportBase ((2 : ZMod (3 ^ 2)) ^ v_min * x) := by
    intro x; dsimp only [vMinMarkovIter]; unfold vMinMarkovOpP
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hmul : (2 : ZMod (3 ^ 2)) ^ (v_min + j) * x =
        (2 : ZMod (3 ^ 2)) ^ (0 + j) * ((2 : ZMod (3 ^ 2)) ^ v_min * x) := by
      rw [zero_add, pow_add]; ring
    rw [hmul]
  unfold norm2SqThreePow
  simp_rw [hshift_eq]
  rw [Fintype.sum_bijective _ (zmod_mul_two_pow_bijective_w12 2 v_min) _
    (fun y => (vMinMarkovOpP 0 p 1 unitSupportBase y) ^ 2) (fun _ => rfl)]
  -- Evaluate all 9 points of ZMod 9 explicitly!
  have huniv : (Finset.univ : Finset (ZMod (3 ^ 2))) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show (0 : ZMod 9) ≠ 1 by decide, show (0 : ZMod 9) ≠ 2 by decide, show (0 : ZMod 9) ≠ 3 by decide,
    show (0 : ZMod 9) ≠ 4 by decide, show (0 : ZMod 9) ≠ 5 by decide, show (0 : ZMod 9) ≠ 6 by decide,
    show (0 : ZMod 9) ≠ 7 by decide, show (0 : ZMod 9) ≠ 8 by decide,
    show (1 : ZMod 9) ≠ 2 by decide, show (1 : ZMod 9) ≠ 3 by decide, show (1 : ZMod 9) ≠ 4 by decide,
    show (1 : ZMod 9) ≠ 5 by decide, show (1 : ZMod 9) ≠ 6 by decide, show (1 : ZMod 9) ≠ 7 by decide,
    show (1 : ZMod 9) ≠ 8 by decide,
    show (2 : ZMod 9) ≠ 3 by decide, show (2 : ZMod 9) ≠ 4 by decide, show (2 : ZMod 9) ≠ 5 by decide,
    show (2 : ZMod 9) ≠ 6 by decide, show (2 : ZMod 9) ≠ 7 by decide, show (2 : ZMod 9) ≠ 8 by decide,
    show (3 : ZMod 9) ≠ 4 by decide, show (3 : ZMod 9) ≠ 5 by decide, show (3 : ZMod 9) ≠ 6 by decide,
    show (3 : ZMod 9) ≠ 7 by decide, show (3 : ZMod 9) ≠ 8 by decide,
    show (4 : ZMod 9) ≠ 5 by decide, show (4 : ZMod 9) ≠ 6 by decide, show (4 : ZMod 9) ≠ 7 by decide,
    show (4 : ZMod 9) ≠ 8 by decide,
    show (5 : ZMod 9) ≠ 6 by decide, show (5 : ZMod 9) ≠ 7 by decide, show (5 : ZMod 9) ≠ 8 by decide,
    show (6 : ZMod 9) ≠ 7 by decide, show (6 : ZMod 9) ≠ 8 by decide,
    show (7 : ZMod 9) ≠ 8 by decide, or_self, not_false_eq_true]
  have hterm9 : ∀ (c y : ZMod (3 ^ 2)) (w : ℝ),
      w * (if (c * y).val % 3 = 1 then unitSupportBase (((c * y).val / 3 : ℕ) : ZMod (3 ^ 1)) else 0) =
      if hit9W12 c y then w / 3 else 0 := by
    intro c y w; unfold hit9W12 unitSupportBase
    by_cases h1 : (c * y).val % 3 = 1
    · by_cases h2 : (((c * y).val / 3 : ℕ) : ZMod (3 ^ 1)) = 0
      · simp [h1, h2]
      · simp [h1, h2]; ring
    · simp [h1]
  have heval : ∀ y : ZMod (3 ^ 2),
      vMinMarkovOpP 0 p 1 unitSupportBase y =
        (1 - r ^ 6)⁻¹ *
          ((if hit9W12 1 y then p / 3 else 0) +
           (if hit9W12 2 y then p * r / 3 else 0) +
           (if hit9W12 4 y then p * r ^ 2 / 3 else 0) +
           (if hit9W12 8 y then p * r ^ 3 / 3 else 0) +
           (if hit9W12 7 y then p * r ^ 4 / 3 else 0) +
           (if hit9W12 5 y then p * r ^ 5 / 3 else 0)) := by
    intro y; unfold vMinMarkovOpP
    have hrange6 : 2 * 3 ^ 1 = 6 := by decide
    rw [hrange6]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h2_0 : (2 : ZMod (3 ^ 2)) ^ (0 + 0) = 1 := by decide
    have h2_1 : (2 : ZMod (3 ^ 2)) ^ (0 + 1) = 2 := by decide
    have h2_2 : (2 : ZMod (3 ^ 2)) ^ (0 + 2) = 4 := by decide
    have h2_3 : (2 : ZMod (3 ^ 2)) ^ (0 + 3) = 8 := by decide
    have h2_4 : (2 : ZMod (3 ^ 2)) ^ (0 + 4) = 7 := by decide
    have h2_5 : (2 : ZMod (3 ^ 2)) ^ (0 + 5) = 5 := by decide
    rw [h2_0, h2_1, h2_2, h2_3, h2_4, h2_5]
    congr 1
    simp only [pow_zero, mul_one, pow_one]
    change p * _ + p * r * _ + p * r ^ 2 * _ + p * r ^ 3 * _ + p * r ^ 4 * _ + p * r ^ 5 * _ = _
    rw [hterm9 1 y p, hterm9 2 y (p * r), hterm9 4 y (p * r ^ 2), hterm9 8 y (p * r ^ 3),
      hterm9 7 y (p * r ^ 4), hterm9 5 y (p * r ^ 5)]
  have hv0 : vMinMarkovOpP 0 p 1 unitSupportBase 0 = 0 := by
    rw [heval 0]
    simp only [show hit9W12 1 0 = false by decide, show hit9W12 2 0 = false by decide,
      show hit9W12 4 0 = false by decide, show hit9W12 8 0 = false by decide,
      show hit9W12 7 0 = false by decide, show hit9W12 5 0 = false by decide,
      Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero]
  have hv3 : vMinMarkovOpP 0 p 1 unitSupportBase 3 = 0 := by
    rw [heval 3]
    simp only [show hit9W12 1 3 = false by decide, show hit9W12 2 3 = false by decide,
      show hit9W12 4 3 = false by decide, show hit9W12 8 3 = false by decide,
      show hit9W12 7 3 = false by decide, show hit9W12 5 3 = false by decide,
      Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero]
  have hv6 : vMinMarkovOpP 0 p 1 unitSupportBase 6 = 0 := by
    rw [heval 6]
    simp only [show hit9W12 1 6 = false by decide, show hit9W12 2 6 = false by decide,
      show hit9W12 4 6 = false by decide, show hit9W12 8 6 = false by decide,
      show hit9W12 7 6 = false by decide, show hit9W12 5 6 = false by decide,
      Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero]
  have hv1 : vMinMarkovOpP 0 p 1 unitSupportBase 1 = (1 - r ^ 6)⁻¹ * (p * (r ^ 2 + r ^ 4) / 3) := by
    rw [heval 1]
    simp only [show hit9W12 1 1 = false by decide, show hit9W12 2 1 = false by decide,
      show hit9W12 4 1 = true by decide, show hit9W12 8 1 = false by decide,
      show hit9W12 7 1 = true by decide, show hit9W12 5 1 = false by decide,
      Bool.false_eq_true, ↓reduceIte]; ring
  have hv2 : vMinMarkovOpP 0 p 1 unitSupportBase 2 = (1 - r ^ 6)⁻¹ * (p * (r + r ^ 3) / 3) := by
    rw [heval 2]
    simp only [show hit9W12 1 2 = false by decide, show hit9W12 2 2 = true by decide,
      show hit9W12 4 2 = false by decide, show hit9W12 8 2 = true by decide,
      show hit9W12 7 2 = false by decide, show hit9W12 5 2 = false by decide,
      Bool.false_eq_true, ↓reduceIte]; ring
  have hv4 : vMinMarkovOpP 0 p 1 unitSupportBase 4 = (1 - r ^ 6)⁻¹ * (p * (1 + r ^ 2) / 3) := by
    rw [heval 4]
    simp only [show hit9W12 1 4 = true by decide, show hit9W12 2 4 = false by decide,
      show hit9W12 4 4 = true by decide, show hit9W12 8 4 = false by decide,
      show hit9W12 7 4 = false by decide, show hit9W12 5 4 = false by decide,
      Bool.false_eq_true, ↓reduceIte]; ring
  have hv5 : vMinMarkovOpP 0 p 1 unitSupportBase 5 = (1 - r ^ 6)⁻¹ * (p * (r ^ 3 + r ^ 5) / 3) := by
    rw [heval 5]
    simp only [show hit9W12 1 5 = false by decide, show hit9W12 2 5 = false by decide,
      show hit9W12 4 5 = false by decide, show hit9W12 8 5 = true by decide,
      show hit9W12 7 5 = false by decide, show hit9W12 5 5 = true by decide,
      Bool.false_eq_true, ↓reduceIte]; ring
  have hv7 : vMinMarkovOpP 0 p 1 unitSupportBase 7 = (1 - r ^ 6)⁻¹ * (p * (1 + r ^ 4) / 3) := by
    rw [heval 7]
    simp only [show hit9W12 1 7 = true by decide, show hit9W12 2 7 = false by decide,
      show hit9W12 4 7 = false by decide, show hit9W12 8 7 = false by decide,
      show hit9W12 7 7 = true by decide, show hit9W12 5 7 = false by decide,
      Bool.false_eq_true, ↓reduceIte]; ring
  have hv8 : vMinMarkovOpP 0 p 1 unitSupportBase 8 = (1 - r ^ 6)⁻¹ * (p * (r + r ^ 5) / 3) := by
    rw [heval 8]
    simp only [show hit9W12 1 8 = false by decide, show hit9W12 2 8 = true by decide,
      show hit9W12 4 8 = false by decide, show hit9W12 8 8 = false by decide,
      show hit9W12 7 8 = false by decide, show hit9W12 5 8 = true by decide,
      Bool.false_eq_true, ↓reduceIte]; ring
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8]
  unfold barrierSixteenCSupp; dsimp only
  have hp_eq : p = 1 - r := by dsimp only [r]; ring
  have hfac6 : 1 - r ^ 6 = (1 - r) * (1 + r) * (1 + r ^ 2 + r ^ 4) := by ring
  have h1mr : 1 - r ≠ 0 := by linarith
  have h1pr_eq : 1 + (1 - p) = 1 + r := rfl
  rw [h1pr_eq, show (1 - p) = r from rfl, hp_eq, hfac6]
  push_cast
  field_simp [h1mr, h1pr, h1r24]
  ring

/-- **BARRIERS #15 & #16 EXACT CONSTANTS + ALL-`d ≥ 1` STRICT LOWER BOUND (`[JM1C]` + `[JN1B]` + `[JO1A]`)**:
1. **Barrier #15 (`[JM1C]`)**: `∀ p ∈ (0, 1]`, `K_p(0) = 3 / 2 + 3 p^2 / (2 (2 - p)^2) > 3 / 2`.
2. **Barrier #16 (`[JN1B]`)**: For EVERY `v_min : ℕ` and `p ∈ (0, 1)`,
   `(3 / 2) E[(P_p 1_{3 ∤ u})^2] = C_supp(p)`, where for EVERY `p ∈ (0, 1]`:
   `C_supp(p) - 1 = p^2 (11 - 22 p + 21 p^2 - 10 p^3 + 2 p^4) / ((2 - p)^2 (1 + r^2 + r^4)) > 0`,
   and `C_supp(1 / 2) = 85 / 63`.
3. **ALL-`d ≥ 1` Strict Lower Bound (`[JO1A]`)**: For EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, EVERY `d ≥ 1`:
   `1 < 1 + p^2 / (2 - p)^2 = (2 / 3) E[h_1^2] ≤ (2 / 3) E[h_d^2] ≤ (3 / 2) E[(P_p^d 1_{3 ∤ u})^2]`! -/
theorem barrier_fifteen_and_sixteen_exact_constants :
    (∀ {p : ℝ}, 0 < p → p ≤ 1 →
      dirichlet4KernelZero p = 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) ∧
      3 / 2 < dirichlet4KernelZero p) ∧
    (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 →
      (3 / 2 : ℝ) * norm2SqThreePow 2 (vMinMarkovIter v_min p 1 1 unitSupportBase) =
        barrierSixteenCSupp p) ∧
    (∀ {p : ℝ}, 0 < p → p ≤ 1 →
      barrierSixteenCSupp p - 1 =
        p ^ 2 * (11 - 22 * p + 21 * p ^ 2 - 10 * p ^ 3 + 2 * p ^ 4) /
          ((2 - p) ^ 2 * (1 + (1 - p) ^ 2 + (1 - p) ^ 4)) ∧
      1 < barrierSixteenCSupp p) ∧
    barrierSixteenCSupp (1 / 2) = 85 / 63 ∧
    (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 → ∀ d : ℕ, 1 ≤ d →
      1 < 1 + p ^ 2 / (2 - p) ^ 2 ∧
      1 + p ^ 2 / (2 - p) ^ 2 = (2 / 3 : ℝ) * vMinSyrL2P v_min p 1 ∧
      (2 / 3 : ℝ) * vMinSyrL2P v_min p 1 ≤ (2 / 3 : ℝ) * vMinSyrL2P v_min p d ∧
      (2 / 3 : ℝ) * vMinSyrL2P v_min p d ≤
        (3 / 2 : ℝ) * norm2SqThreePow (1 + d) (vMinMarkovIter v_min p 1 d unitSupportBase)) := by
  refine ⟨?_, fun v_min {_p} hp0 hp1 => barrierSixteen_d1_exact_w12 v_min hp0 hp1, ?_,
    by unfold barrierSixteenCSupp; norm_num, ?_⟩
  · intro p hp0 hp1
    have h2mp : 0 < 2 - p := by linarith
    have hid : dirichlet4KernelZero p = 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) := by
      unfold dirichlet4KernelZero; field_simp [h2mp.ne']; ring
    have hpos : 0 < 3 * p ^ 2 / (2 * (2 - p) ^ 2) := by positivity
    exact ⟨hid, by linarith⟩
  · intro p hp0 hp1
    have h2mp : 0 < 2 - p := by linarith
    have hden2 : 0 < 1 + (1 - p) ^ 2 + (1 - p) ^ 4 := by positivity
    have hid : barrierSixteenCSupp p - 1 =
        p ^ 2 * (11 - 22 * p + 21 * p ^ 2 - 10 * p ^ 3 + 2 * p ^ 4) /
          ((2 - p) ^ 2 * (1 + (1 - p) ^ 2 + (1 - p) ^ 4)) := by
      unfold barrierSixteenCSupp; dsimp only
      have h1r : 1 + (1 - p) = 2 - p := by ring
      rw [h1r]; field_simp [h2mp.ne', hden2.ne']; ring
    have hpoly : 0 < 11 - 22 * p + 21 * p ^ 2 - 10 * p ^ 3 + 2 * p ^ 4 := by
      have hsq : 11 - 22 * p + 21 * p ^ 2 - 10 * p ^ 3 + 2 * p ^ 4 =
          2 * (1 - p) ^ 4 + 2 * (1 - p) ^ 3 + 3 * (1 - p) ^ 2 + 2 * (1 - p) + 2 := by ring
      have h1mp : 0 ≤ 1 - p := by linarith
      rw [hsq]; positivity
    have hsub : 0 < barrierSixteenCSupp p - 1 := by rw [hid]; positivity
    exact ⟨hid, by linarith⟩
  · intro v_min p hp0 hp1 d hd
    have h2mp : 0 < 2 - p := by linarith
    have hsq_pos : 0 < p ^ 2 / (2 - p) ^ 2 := by positivity
    have hgt1 : 1 < 1 + p ^ 2 / (2 - p) ^ 2 := by linarith
    -- Exact E[h_1^2] = K_p(0) = 3 * (1 + (1 - p)^2) / (2 - p)^2!
    have hE1 : vMinSyrL2P v_min p 1 = dirichlet4KernelZero p := by
      have h0 := (exact_universal_dirichlet4_energy_identity.2.1 v_min 0 hp0 hp1).1
      have hE0 : vMinSyrL2P v_min p 0 = 1 := by
        unfold vMinSyrL2P
        have hc : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by decide
        rw [hc, Finset.sum_singleton]; simp [vMinSyrMeasureP]
      have hdir1 : dirichlet4Energy 1 (vMinSyrMeasureP v_min p 1) = 0 := by
        unfold dirichlet4Energy
        have h4eq : ∀ u : ZMod (3 ^ 1), (4 : ZMod (3 ^ 1)) * u = u := by decide
        simp_rw [h4eq, sub_self, sq, zero_mul, Finset.sum_const_zero, mul_zero]
      rw [hE0, hdir1, mul_zero, add_zero, mul_one] at h0
      exact h0
    have hE1_eq : 1 + p ^ 2 / (2 - p) ^ 2 = (2 / 3 : ℝ) * vMinSyrL2P v_min p 1 := by
      rw [hE1]; unfold dirichlet4KernelZero; field_simp [h2mp.ne']; ring
    have hmono : (2 / 3 : ℝ) * vMinSyrL2P v_min p 1 ≤ (2 / 3 : ℝ) * vMinSyrL2P v_min p d :=
      mul_le_mul_of_nonneg_left ((vMinSyrL2P_mono v_min hp0 hp1).2.1 1 d hd) (by norm_num)
    -- Use right-indexed unitIter so type is ZMod (3 ^ (k + 1)) → ℝ definitionally!
    let unitIter : (k : ℕ) → ZMod (3 ^ (k + 1)) → ℝ := fun k =>
      Nat.recOn k unitSupportBase (fun m f => vMinMarkovOpP v_min p (m + 1) f)
    have hmarg : ∀ k : ℕ, marg3 k (unitIter k) = fun y => (2 / 3 : ℝ) * vMinSyrMeasureP v_min p k y := by
      intro k
      induction k with
      | zero =>
          funext y; dsimp only [unitIter, vMinSyrMeasureP]; unfold marg3
          have hy : y.val = 0 := by have := y.val_lt; omega
          rw [Fin.sum_univ_three, hy]
          have h0 : ((0 + (0 : Fin 3).val * 3 ^ 0 : ℕ) : ZMod (3 ^ 1)) = 0 := by decide
          have h1 : ((0 + (1 : Fin 3).val * 3 ^ 0 : ℕ) : ZMod (3 ^ 1)) = 1 := by decide
          have h2 : ((0 + (2 : Fin 3).val * 3 ^ 0 : ℕ) : ZMod (3 ^ 1)) = 2 := by decide
          have hv0 : unitSupportBase 0 = 0 := by unfold unitSupportBase; simp
          have hv1 : unitSupportBase 1 = 1 / 3 := by
            unfold unitSupportBase; simp [show (1 : ZMod (3 ^ 1)) ≠ 0 by decide]
          have hv2 : unitSupportBase 2 = 1 / 3 := by
            unfold unitSupportBase; simp [show (2 : ZMod (3 ^ 1)) ≠ 0 by decide]
          rw [h0, h1, h2]
          change unitSupportBase 0 + unitSupportBase 1 + unitSupportBase 2 = (2 / 3 : ℝ) * 1
          rw [hv0, hv1, hv2]
          norm_num
      | succ k ih =>
          have hcomm := marg3_vMinMarkovOpP_comm_w12 v_min k hp0 hp1 (unitIter k)
          rw [ih, vMinMarkovOpP_smul_w12] at hcomm
          exact hcomm
    -- Show unitIter k equals vMinMarkovIter v_min p 1 k unitSupportBase via Nat-cast evaluation!
    have hsame_val : ∀ (a b : ℕ) (h : a = b) (f : ZMod (3 ^ a) → ℝ) (g : ZMod (3 ^ b) → ℝ),
        (∀ n : ℕ, f (n : ZMod (3 ^ a)) = g (n : ZMod (3 ^ b))) →
        norm2SqThreePow a f = norm2SqThreePow b g := by
      intro a b h f g hfg; subst h
      have hf : f = g := funext fun x => by
        have := hfg x.val; rwa [ZMod.natCast_zmod_val] at this
      rw [hf]
    have hstep_same : ∀ (a b : ℕ) (h : a = b) (f : ZMod (3 ^ a) → ℝ) (g : ZMod (3 ^ b) → ℝ),
        (∀ n : ℕ, f (n : ZMod (3 ^ a)) = g (n : ZMod (3 ^ b))) →
        ∀ n : ℕ, vMinMarkovOpP v_min p a f (n : ZMod (3 ^ (a + 1))) =
          vMinMarkovOpP v_min p b g (n : ZMod (3 ^ (b + 1))) := by
      intro a b h f g hfg n; subst h
      have hf : f = g := funext fun x => by
        have := hfg x.val; rwa [ZMod.natCast_zmod_val] at this
      rw [hf]
    have hiter_eq : ∀ k n : ℕ,
        unitIter k (n : ZMod (3 ^ (k + 1))) = vMinMarkovIter v_min p 1 k unitSupportBase (n : ZMod (3 ^ (1 + k))) := by
      intro k
      induction k with
      | zero => intro n; rfl
      | succ k ih =>
          intro n
          exact hstep_same (k + 1) (1 + k) (by omega) (unitIter k) (vMinMarkovIter v_min p 1 k unitSupportBase) ih n
    have hnorm_ge : (2 / 3 : ℝ) * vMinSyrL2P v_min p d ≤
        (3 / 2 : ℝ) * norm2SqThreePow (1 + d) (vMinMarkovIter v_min p 1 d unitSupportBase) := by
      have hj := norm2Sq_marg3_le_w12 d (unitIter d)
      rw [hmarg d] at hj
      have hnorm_eq : norm2SqThreePow (d + 1) (unitIter d) =
          norm2SqThreePow (1 + d) (vMinMarkovIter v_min p 1 d unitSupportBase) :=
        hsame_val (d + 1) (1 + d) (by omega) (unitIter d) (vMinMarkovIter v_min p 1 d unitSupportBase) (hiter_eq d)
      rw [hnorm_eq] at hj
      have hsmul : norm2SqThreePow d (fun y => (2 / 3 : ℝ) * vMinSyrMeasureP v_min p d y) =
          (4 / 9 : ℝ) * vMinSyrL2P v_min p d := by
        unfold norm2SqThreePow vMinSyrL2P
        have hsq : ∀ y : ZMod (3 ^ d), ((2 / 3 : ℝ) * vMinSyrMeasureP v_min p d y) ^ 2 =
            (4 / 9 : ℝ) * (vMinSyrMeasureP v_min p d y) ^ 2 := fun _ => by ring
        simp_rw [hsq, ← Finset.mul_sum]; ring
      rw [hsmul] at hj
      linarith
    exact ⟨hgt1, hE1_eq, hmono, hnorm_ge⟩

-- --- Raw-truncated operator & L^2 error telescoping for Grand Amenability Barrier #17 ---

private noncomputable def rawTruncOpW12 (v_min V_cap : ℕ) (p : ℝ) (m : ℕ)
    (f : ZMod (3 ^ m) → ℝ) (x : ZMod (3 ^ (m + 1))) : ℝ :=
  ∑ j ∈ Finset.range V_cap, p * (1 - p) ^ j *
    if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val % 3 = 1 then
      f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ m)))
    else 0

private noncomputable def rawTruncIterW12 (v_min V_cap : ℕ) (p : ℝ) (b : ℕ) :
    (d : ℕ) → (ZMod (3 ^ b) → ℝ) → (ZMod (3 ^ (b + d)) → ℝ)
  | 0, f => f
  | d + 1, f => rawTruncOpW12 v_min V_cap p (b + d) (rawTruncIterW12 v_min V_cap p b d f)

private noncomputable def norm2W12 (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ℝ :=
  Real.sqrt (norm2SqThreePow m f)

private theorem norm2Sq_nonneg_w12 (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : 0 ≤ norm2SqThreePow m f := by
  unfold norm2SqThreePow; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem norm2_nonneg_w12 (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : 0 ≤ norm2W12 m f :=
  Real.sqrt_nonneg _

private theorem norm2_sq_w12 (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    (norm2W12 m f) ^ 2 = norm2SqThreePow m f :=
  Real.sq_sqrt (norm2Sq_nonneg_w12 m f)

private theorem norm2_add_le_w12 (m : ℕ) (f g : ZMod (3 ^ m) → ℝ) :
    norm2W12 m (fun x => f x + g x) ≤ norm2W12 m f + norm2W12 m g := by
  have h1 : 0 ≤ norm2W12 m f := norm2_nonneg_w12 m f
  have h2 : 0 ≤ norm2W12 m g := norm2_nonneg_w12 m g
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod (3 ^ m))) f g
  have h3m : (0 : ℝ) ≤ ((3 ^ m : ℕ) : ℝ) := by positivity
  have hprod_le : ((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), f x * g x ≤ norm2W12 m f * norm2W12 m g := by
    have hsq : (((3 ^ m : ℕ) : ℝ) * ∑ x : ZMod (3 ^ m), f x * g x) ^ 2 ≤
        (norm2W12 m f * norm2W12 m g) ^ 2 := by
      rw [mul_pow, mul_pow, norm2_sq_w12, norm2_sq_w12]
      unfold norm2SqThreePow
      have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg ((3 ^ m : ℕ) : ℝ))
      linarith
    exact le_of_sq_le_sq hsq (mul_nonneg h1 h2)
  have hsq_add : norm2SqThreePow m (fun x => f x + g x) ≤ (norm2W12 m f + norm2W12 m g) ^ 2 := by
    rw [add_sq, norm2_sq_w12, norm2_sq_w12]
    unfold norm2SqThreePow
    have hexp : ∑ x : ZMod (3 ^ m), (f x + g x) ^ 2 =
        (∑ x : ZMod (3 ^ m), (f x) ^ 2) + 2 * (∑ x : ZMod (3 ^ m), f x * g x) +
        (∑ x : ZMod (3 ^ m), (g x) ^ 2) := by
      have hpt : ∀ x, (f x + g x) ^ 2 = (f x) ^ 2 + 2 * (f x * g x) + (g x) ^ 2 := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp]; linarith
  exact (Real.sqrt_le_iff).mpr ⟨add_nonneg h1 h2, hsq_add⟩

private theorem norm2_sub_le_w12 (m : ℕ) (f g : ZMod (3 ^ m) → ℝ) :
    norm2W12 m f - norm2W12 m g ≤ norm2W12 m (fun x => f x - g x) := by
  have h := norm2_add_le_w12 m (fun x => f x - g x) g
  have heq : (fun x => (f x - g x) + g x) = f := by funext x; ring
  rw [heq] at h; linarith

private theorem norm2_smul_w12 (m : ℕ) {c : ℝ} (hc : 0 ≤ c) (f : ZMod (3 ^ m) → ℝ) :
    norm2W12 m (fun x => c * f x) = c * norm2W12 m f := by
  unfold norm2W12 norm2SqThreePow
  have hsq : ∑ x : ZMod (3 ^ m), (c * f x) ^ 2 = c ^ 2 * ∑ x : ZMod (3 ^ m), (f x) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsq, ← mul_assoc, mul_comm ((3 ^ m : ℕ) : ℝ) (c ^ 2), mul_assoc,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem norm2_finset_sum_le_w12 {ι : Type*} (m : ℕ) (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (F : ι → ZMod (3 ^ m) → ℝ) :
    norm2W12 m (fun x => ∑ i ∈ s, c i * F i x) ≤ ∑ i ∈ s, c i * norm2W12 m (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      unfold norm2W12 norm2SqThreePow; simp
  | @insert a s ha ih =>
      have hca : 0 ≤ c a := hc a (Finset.mem_insert_self a s)
      have hcs : ∀ i ∈ s, 0 ≤ c i := fun i hi => hc i (Finset.mem_insert_of_mem hi)
      have hfn : (fun x => ∑ i ∈ insert a s, c i * F i x) =
          fun x => c a * F a x + ∑ i ∈ s, c i * F i x := by
        funext x; rw [Finset.sum_insert ha]
      rw [hfn, Finset.sum_insert ha]
      calc norm2W12 m (fun x => c a * F a x + ∑ i ∈ s, c i * F i x)
          ≤ norm2W12 m (fun x => c a * F a x) + norm2W12 m (fun x => ∑ i ∈ s, c i * F i x) :=
            norm2_add_le_w12 m _ _
        _ = c a * norm2W12 m (F a) + norm2W12 m (fun x => ∑ i ∈ s, c i * F i x) := by
            rw [norm2_smul_w12 m hca]
        _ ≤ c a * norm2W12 m (F a) + ∑ i ∈ s, c i * norm2W12 m (F i) := by
            linarith [ih hcs]

private theorem norm2_step_atom_w12 (m k : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    norm2W12 (m + 1) (fun x =>
      if ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 1 then
        f (((((2 : ZMod (3 ^ (m + 1))) ^ k * x).val / 3 : ℕ) : ZMod (3 ^ m)))
      else 0) = Real.sqrt 3 * norm2W12 m f := by
  unfold norm2W12 norm2SqThreePow
  rw [sum_shift_step_sq_w12 m k f, pow_succ', Nat.cast_mul, Nat.cast_ofNat, mul_assoc,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]

private theorem norm2_vMinMarkovOpP_and_trunc_bounds_w12 (v_min V_cap m : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (f : ZMod (3 ^ m) → ℝ) :
    norm2W12 (m + 1) (vMinMarkovOpP v_min p m f) ≤ Real.sqrt 3 * norm2W12 m f ∧
    norm2W12 (m + 1) (rawTruncOpW12 v_min V_cap p m f) ≤ Real.sqrt 3 * norm2W12 m f ∧
    norm2W12 (m + 1) (fun x => vMinMarkovOpP v_min p m f x - rawTruncOpW12 v_min V_cap p m f x) ≤
      Real.sqrt 3 * (1 - p) ^ V_cap * norm2W12 m f := by
  set r : ℝ := 1 - p
  set M : ℕ := 2 * 3 ^ m
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have h2M : (2 : ZMod (3 ^ (m + 1))) ^ M = 1 := two_pow_two_mul_three_pow_eq_one_w12 m
  have hden_pos : 0 < 1 - r ^ M := by
    have : r ^ M < 1 := pow_lt_one₀ hr0.le hr1 hM_pos.ne'; linarith
  let T : ℕ → ZMod (3 ^ (m + 1)) → ℝ := fun j x =>
    if ((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val % 3 = 1 then
      f (((((2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ m)))
    else 0
  have hT_mod : ∀ j : ℕ, T j = T (j % M) := by
    intro j; funext x; dsimp only [T]
    have hpow : (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j) = (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j % M) := by
      conv_lhs => rw [← Nat.mod_add_div j M]
      rw [← add_assoc, pow_add _ (v_min + j % M) (M * (j / M)), pow_mul, h2M, one_pow, mul_one]
    rw [hpow]
  have hT_norm : ∀ j, norm2W12 (m + 1) (T j) = Real.sqrt 3 * norm2W12 m f :=
    fun j => norm2_step_atom_w12 m (v_min + j) f
  have hw_pos : ∀ j, 0 ≤ dualWalkWeight p m j := fun j =>
    ((exact_dual_affine_walk_recursion hp0 hp1).2.2.2.1 m).1 j |>.le
  have hw_sum : ∑ j ∈ Finset.range M, dualWalkWeight p m j = 1 :=
    ((exact_dual_affine_walk_recursion hp0 hp1).2.2.2.1 m).2
  -- (1) Full operator norm ≤ √3:
  have hfull : norm2W12 (m + 1) (vMinMarkovOpP v_min p m f) ≤ Real.sqrt 3 * norm2W12 m f := by
    have hfn : vMinMarkovOpP v_min p m f = fun x => ∑ j ∈ Finset.range M, dualWalkWeight p m j * T j x := by
      funext x; unfold vMinMarkovOpP dualWalkWeight; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [T]; ring
    rw [hfn]
    calc norm2W12 (m + 1) (fun x => ∑ j ∈ Finset.range M, dualWalkWeight p m j * T j x)
        ≤ ∑ j ∈ Finset.range M, dualWalkWeight p m j * norm2W12 (m + 1) (T j) :=
          norm2_finset_sum_le_w12 (m + 1) (Finset.range M) (dualWalkWeight p m) (fun j _ => hw_pos j) T
      _ = (∑ j ∈ Finset.range M, dualWalkWeight p m j) * (Real.sqrt 3 * norm2W12 m f) := by
          simp_rw [hT_norm, ← Finset.sum_mul]
      _ = Real.sqrt 3 * norm2W12 m f := by rw [hw_sum, one_mul]
  -- (2) Truncated operator norm ≤ √3:
  have hsum_raw : ∑ k ∈ Finset.range V_cap, p * r ^ k = 1 - r ^ V_cap := by
    rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
    have h1 : r - 1 = -p := by dsimp only [r]; ring
    rw [h1]; field_simp [hp0.ne']; ring
  have htrunc : norm2W12 (m + 1) (rawTruncOpW12 v_min V_cap p m f) ≤ Real.sqrt 3 * norm2W12 m f := by
    have hfn : rawTruncOpW12 v_min V_cap p m f = fun x => ∑ k ∈ Finset.range V_cap, (p * r ^ k) * T k x := by
      funext x; rfl
    rw [hfn]
    calc norm2W12 (m + 1) (fun x => ∑ k ∈ Finset.range V_cap, (p * r ^ k) * T k x)
        ≤ ∑ k ∈ Finset.range V_cap, (p * r ^ k) * norm2W12 (m + 1) (T k) :=
          norm2_finset_sum_le_w12 (m + 1) (Finset.range V_cap) (fun k => p * r ^ k) (fun _ _ => by positivity) T
      _ = (∑ k ∈ Finset.range V_cap, p * r ^ k) * (Real.sqrt 3 * norm2W12 m f) := by
          simp_rw [hT_norm, ← Finset.sum_mul]
      _ = (1 - r ^ V_cap) * (Real.sqrt 3 * norm2W12 m f) := by rw [hsum_raw]
      _ ≤ 1 * (Real.sqrt 3 * norm2W12 m f) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Real.sqrt_nonneg _) (norm2_nonneg_w12 m f))
          have : 0 ≤ r ^ V_cap := by positivity
          linarith
      _ = Real.sqrt 3 * norm2W12 m f := one_mul _
  -- (3) Difference norm ≤ √3 * r^V_cap:
  let c_tr : ℕ → ℝ := fun j => ∑ k ∈ (Finset.range V_cap).filter (fun k => k % M = j), p * r ^ k
  have hc_le : ∀ j ∈ Finset.range M, c_tr j ≤ dualWalkWeight p m j := by
    intro j hj
    have hj_lt : j < M := Finset.mem_range.mp hj
    -- Map k ↦ k / M injects the fiber {k < V_cap : k % M = j} into Finset.range (V_cap / M + 1)!
    have hsub :
        c_tr j ≤ ∑ q ∈ Finset.range (V_cap / M + 1), p * r ^ (j + q * M) := by
      dsimp only [c_tr]
      have hbij : ∑ k ∈ (Finset.range V_cap).filter (fun k => k % M = j), p * r ^ k =
          ∑ q ∈ ((Finset.range V_cap).filter (fun k => k % M = j)).image (fun k => k / M),
            p * r ^ (j + q * M) := by
        symm
        refine Finset.sum_nbij (fun q => j + q * M) ?_ ?_ ?_ ?_
        · intro q hq
          rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
          rw [Finset.mem_filter, Finset.mem_range] at hk
          have hdm : j + k / M * M = k := by rw [← hk.2, mul_comm]; exact Nat.mod_add_div k M
          rw [hdm]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hk.2⟩
        · intro q₁ _ q₂ _ hEq; dsimp only at hEq; nlinarith
        · intro k hk
          rcases Finset.mem_filter.mp (Finset.mem_coe.mp hk) with ⟨hk1, hk2⟩
          refine ⟨k / M, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hk1, hk2⟩, rfl⟩), ?_⟩
          dsimp only; rw [← hk2, mul_comm]; exact Nat.mod_add_div k M
        · intro _ _; rfl
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.le))
    have hgeom : ∑ q ∈ Finset.range (V_cap / M + 1), p * r ^ (j + q * M) =
        dualWalkWeight p m j * (1 - (r ^ M) ^ (V_cap / M + 1)) := by
      have hpull : ∑ q ∈ Finset.range (V_cap / M + 1), p * r ^ (j + q * M) =
          p * r ^ j * ∑ q ∈ Finset.range (V_cap / M + 1), (r ^ M) ^ q := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [pow_add, mul_comm q M, pow_mul]; ring
      rw [hpull, geom_sum_eq (ne_of_lt (pow_lt_one₀ hr0.le hr1 hM_pos.ne'))]
      unfold dualWalkWeight
      dsimp only [r, M] at hden_pos ⊢
      have h1 : (1 - p) ^ (2 * 3 ^ m) - 1 ≠ 0 := by linarith
      field_simp [h1, hden_pos.ne']; ring
    rw [hgeom] at hsub
    have hle1 : 1 - (r ^ M) ^ (V_cap / M + 1) ≤ 1 := by
      have : 0 ≤ (r ^ M) ^ (V_cap / M + 1) := by positivity
      linarith
    calc c_tr j ≤ dualWalkWeight p m j * (1 - (r ^ M) ^ (V_cap / M + 1)) := hsub
      _ ≤ dualWalkWeight p m j * 1 := mul_le_mul_of_nonneg_left hle1 (hw_pos j)
      _ = dualWalkWeight p m j := mul_one _
  have hdiff_fn : (fun x => vMinMarkovOpP v_min p m f x - rawTruncOpW12 v_min V_cap p m f x) =
      fun x => ∑ j ∈ Finset.range M, (dualWalkWeight p m j - c_tr j) * T j x := by
    funext x
    have hfull_x : vMinMarkovOpP v_min p m f x = ∑ j ∈ Finset.range M, dualWalkWeight p m j * T j x := by
      unfold vMinMarkovOpP dualWalkWeight; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [T]; ring
    have htr_x : rawTruncOpW12 v_min V_cap p m f x = ∑ j ∈ Finset.range M, c_tr j * T j x := by
      dsimp only [rawTruncOpW12, c_tr]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => k % M) (s := Finset.range V_cap) (t := Finset.range M)
        (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hM_pos))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_filter] at hk
      change p * r ^ k * T k x = p * r ^ k * T j x
      rw [hT_mod k, hk.2]
    rw [hfull_x, htr_x, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_diff : ∑ j ∈ Finset.range M, (dualWalkWeight p m j - c_tr j) = r ^ V_cap := by
    rw [Finset.sum_sub_distrib, hw_sum]
    have hctr_sum : ∑ j ∈ Finset.range M, c_tr j = ∑ k ∈ Finset.range V_cap, p * r ^ k := by
      dsimp only [c_tr]
      exact Finset.sum_fiberwise_of_maps_to (g := fun k => k % M) (s := Finset.range V_cap)
        (t := Finset.range M) (f := fun k => p * r ^ k)
        (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hM_pos))
    rw [hctr_sum, hsum_raw]; ring
  have hdiff : norm2W12 (m + 1) (fun x => vMinMarkovOpP v_min p m f x - rawTruncOpW12 v_min V_cap p m f x) ≤
      Real.sqrt 3 * r ^ V_cap * norm2W12 m f := by
    rw [hdiff_fn]
    calc norm2W12 (m + 1) (fun x => ∑ j ∈ Finset.range M, (dualWalkWeight p m j - c_tr j) * T j x)
        ≤ ∑ j ∈ Finset.range M, (dualWalkWeight p m j - c_tr j) * norm2W12 (m + 1) (T j) :=
          norm2_finset_sum_le_w12 (m + 1) (Finset.range M) (fun j => dualWalkWeight p m j - c_tr j)
            (fun j hj => sub_nonneg.mpr (hc_le j hj)) T
      _ = (∑ j ∈ Finset.range M, (dualWalkWeight p m j - c_tr j)) * (Real.sqrt 3 * norm2W12 m f) := by
          simp_rw [hT_norm, ← Finset.sum_mul]
      _ = Real.sqrt 3 * r ^ V_cap * norm2W12 m f := by rw [hsum_diff]; ring
  exact ⟨hfull, htrunc, hdiff⟩

private theorem norm2_iter_trunc_error_w12 (v_min V_cap b d : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (f : ZMod (3 ^ b) → ℝ) :
    norm2W12 (b + d) (vMinMarkovIter v_min p b d f) ≤ (Real.sqrt 3) ^ d * norm2W12 b f ∧
    norm2W12 (b + d) (rawTruncIterW12 v_min V_cap p b d f) ≤ (Real.sqrt 3) ^ d * norm2W12 b f ∧
    norm2W12 (b + d) (fun x => vMinMarkovIter v_min p b d f x - rawTruncIterW12 v_min V_cap p b d f x) ≤
      (d : ℝ) * (Real.sqrt 3) ^ d * (1 - p) ^ V_cap * norm2W12 b f := by
  induction d with
  | zero =>
      simp only [vMinMarkovIter, rawTruncIterW12, pow_zero, one_mul, Nat.cast_zero, zero_mul, sub_self]
      refine ⟨le_rfl, le_rfl, ?_⟩
      unfold norm2W12 norm2SqThreePow; simp
  | succ d ih =>
      have h1 := norm2_vMinMarkovOpP_and_trunc_bounds_w12 v_min V_cap (b + d) hp0 hp1 (vMinMarkovIter v_min p b d f)
      have h2 := norm2_vMinMarkovOpP_and_trunc_bounds_w12 v_min V_cap (b + d) hp0 hp1 (rawTruncIterW12 v_min V_cap p b d f)
      have h3 := norm2_vMinMarkovOpP_and_trunc_bounds_w12 v_min V_cap (b + d) hp0 hp1
        (fun x => vMinMarkovIter v_min p b d f x - rawTruncIterW12 v_min V_cap p b d f x)
      have hfull : norm2W12 (b + (d + 1)) (vMinMarkovIter v_min p b (d + 1) f) ≤
          (Real.sqrt 3) ^ (d + 1) * norm2W12 b f := by
        calc norm2W12 (b + (d + 1)) (vMinMarkovIter v_min p b (d + 1) f)
            ≤ Real.sqrt 3 * norm2W12 (b + d) (vMinMarkovIter v_min p b d f) := h1.1
          _ ≤ Real.sqrt 3 * ((Real.sqrt 3) ^ d * norm2W12 b f) :=
              mul_le_mul_of_nonneg_left ih.1 (Real.sqrt_nonneg _)
          _ = (Real.sqrt 3) ^ (d + 1) * norm2W12 b f := by rw [pow_succ']; ring
      have htrunc : norm2W12 (b + (d + 1)) (rawTruncIterW12 v_min V_cap p b (d + 1) f) ≤
          (Real.sqrt 3) ^ (d + 1) * norm2W12 b f := by
        calc norm2W12 (b + (d + 1)) (rawTruncIterW12 v_min V_cap p b (d + 1) f)
            ≤ Real.sqrt 3 * norm2W12 (b + d) (rawTruncIterW12 v_min V_cap p b d f) := h2.2.1
          _ ≤ Real.sqrt 3 * ((Real.sqrt 3) ^ d * norm2W12 b f) :=
              mul_le_mul_of_nonneg_left ih.2.1 (Real.sqrt_nonneg _)
          _ = (Real.sqrt 3) ^ (d + 1) * norm2W12 b f := by rw [pow_succ']; ring
      have hsplit :
          (fun x => vMinMarkovIter v_min p b (d + 1) f x - rawTruncIterW12 v_min V_cap p b (d + 1) f x) =
          fun x =>
            vMinMarkovOpP v_min p (b + d)
              (fun y => vMinMarkovIter v_min p b d f y - rawTruncIterW12 v_min V_cap p b d f y) x +
            (vMinMarkovOpP v_min p (b + d) (rawTruncIterW12 v_min V_cap p b d f) x -
              rawTruncOpW12 v_min V_cap p (b + d) (rawTruncIterW12 v_min V_cap p b d f) x) := by
        funext x; dsimp only [vMinMarkovIter, rawTruncIterW12]
        rw [vMinMarkovOpP_linear_sub_w12]; ring
      have hdiff : norm2W12 (b + (d + 1))
          (fun x => vMinMarkovIter v_min p b (d + 1) f x - rawTruncIterW12 v_min V_cap p b (d + 1) f x) ≤
          ((d + 1 : ℕ) : ℝ) * (Real.sqrt 3) ^ (d + 1) * (1 - p) ^ V_cap * norm2W12 b f := by
        rw [hsplit]
        have hA : norm2W12 (b + (d + 1))
            (vMinMarkovOpP v_min p (b + d)
              (fun y => vMinMarkovIter v_min p b d f y - rawTruncIterW12 v_min V_cap p b d f y)) ≤
            (d : ℝ) * (Real.sqrt 3) ^ (d + 1) * (1 - p) ^ V_cap * norm2W12 b f := by
          calc _ ≤ Real.sqrt 3 * norm2W12 (b + d)
                  (fun y => vMinMarkovIter v_min p b d f y - rawTruncIterW12 v_min V_cap p b d f y) := h3.1
            _ ≤ Real.sqrt 3 * ((d : ℝ) * (Real.sqrt 3) ^ d * (1 - p) ^ V_cap * norm2W12 b f) :=
                mul_le_mul_of_nonneg_left ih.2.2 (Real.sqrt_nonneg _)
            _ = _ := by rw [pow_succ']; ring
        have hB : norm2W12 (b + (d + 1))
            (fun x => vMinMarkovOpP v_min p (b + d) (rawTruncIterW12 v_min V_cap p b d f) x -
              rawTruncOpW12 v_min V_cap p (b + d) (rawTruncIterW12 v_min V_cap p b d f) x) ≤
            (Real.sqrt 3) ^ (d + 1) * (1 - p) ^ V_cap * norm2W12 b f := by
          have hr0 : 0 ≤ 1 - p := by linarith
          calc _ ≤ Real.sqrt 3 * (1 - p) ^ V_cap * norm2W12 (b + d) (rawTruncIterW12 v_min V_cap p b d f) := h2.2.2
            _ ≤ Real.sqrt 3 * (1 - p) ^ V_cap * ((Real.sqrt 3) ^ d * norm2W12 b f) :=
                mul_le_mul_of_nonneg_left ih.2.1 (by positivity)
            _ = _ := by rw [pow_succ']; ring
        calc _ ≤ _ := norm2_add_le_w12 (b + (d + 1)) _ _
          _ ≤ (d : ℝ) * (Real.sqrt 3) ^ (d + 1) * (1 - p) ^ V_cap * norm2W12 b f +
              (Real.sqrt 3) ^ (d + 1) * (1 - p) ^ V_cap * norm2W12 b f := add_le_add hA hB
          _ = ((d + 1 : ℕ) : ℝ) * (Real.sqrt 3) ^ (d + 1) * (1 - p) ^ V_cap * norm2W12 b f := by
              push_cast; ring
      exact ⟨hfull, htrunc, hdiff⟩

-- --- Symmetric `(2, -1, -1)` Følner tripole on `S_{M, H}` for Grand Amenability Barrier #17 ---

private def dyadicEmbW12 (k m e : ℕ) : ZMod (3 ^ k) :=
  (m : ZMod (3 ^ k)) * (inv2ModThreePow k) ^ e

private def tripoleWeightW12 (c : Fin 3) : ℝ :=
  if c.val = 0 then 2 else -1

private theorem tripoleWeight_mul_two_pow_w12 (v : ℕ) (c : Fin 3) :
    tripoleWeightW12 ⟨(2 ^ v * c.val) % 3, Nat.mod_lt _ (by decide)⟩ = tripoleWeightW12 c := by
  unfold tripoleWeightW12
  fin_cases c
  · simp
  · have hne : (2 ^ v * 1) % 3 ≠ 0 := by
      rw [mul_one]; intro h0
      have hdvd : 3 ∣ 2 ^ v := Nat.dvd_of_mod_eq_zero h0
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hdvd
      omega
    simp only [hne, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
  · have hne : (2 ^ v * 2) % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ 2 ^ (v + 1) := by rw [pow_succ]; exact Nat.dvd_of_mod_eq_zero h0
      have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 3) hdvd
      omega
    simp only [hne, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]

private theorem dyadicEmb_inj_w12 (k B_m B_e : ℕ) (hbound : B_m * 2 ^ B_e < 3 ^ k)
    {m₁ e₁ m₂ e₂ : ℕ} (hm₁_le : m₁ ≤ B_m) (he₁_le : e₁ ≤ B_e) (hm₁_odd : m₁ % 2 = 1)
    (hm₂_le : m₂ ≤ B_m) (he₂_le : e₂ ≤ B_e) (hm₂_odd : m₂ % 2 = 1)
    (heq : dyadicEmbW12 k m₁ e₁ = dyadicEmbW12 k m₂ e₂) :
    m₁ = m₂ ∧ e₁ = e₂ := by
  have haux : ∀ a ea b eb : ℕ, a ≤ B_m → ea ≤ B_e → a % 2 = 1 → b ≤ B_m → eb ≤ B_e → b % 2 = 1 →
      ea ≤ eb → dyadicEmbW12 k a ea = dyadicEmbW12 k b eb → a = b ∧ ea = eb := by
    intro a ea b eb ha hea ha_odd hb heb hb_odd hle heq'
    unfold dyadicEmbW12 at heq'
    have hmul := congrArg ((2 : ZMod (3 ^ k)) ^ eb * ·) heq'
    have h2i := two_mul_inv2ModThreePow k
    have hR : (2 : ZMod (3 ^ k)) ^ eb * ((b : ZMod (3 ^ k)) * (inv2ModThreePow k) ^ eb) = (b : ZMod (3 ^ k)) := by
      calc (2 : ZMod (3 ^ k)) ^ eb * ((b : ZMod (3 ^ k)) * (inv2ModThreePow k) ^ eb)
          = ((2 : ZMod (3 ^ k)) * inv2ModThreePow k) ^ eb * (b : ZMod (3 ^ k)) := by rw [mul_pow]; ring
        _ = (b : ZMod (3 ^ k)) := by rw [h2i, one_pow, one_mul]
    have hL : (2 : ZMod (3 ^ k)) ^ eb * ((a : ZMod (3 ^ k)) * (inv2ModThreePow k) ^ ea) =
        ((a * 2 ^ (eb - ea) : ℕ) : ZMod (3 ^ k)) := by
      have heb_eq : eb = ea + (eb - ea) := by omega
      conv_lhs => rw [heb_eq, pow_add]
      push_cast
      calc (2 : ZMod (3 ^ k)) ^ ea * (2 : ZMod (3 ^ k)) ^ (eb - ea) *
            ((a : ZMod (3 ^ k)) * (inv2ModThreePow k) ^ ea)
          = ((2 : ZMod (3 ^ k)) * inv2ModThreePow k) ^ ea *
              ((a : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k)) ^ (eb - ea)) := by rw [mul_pow]; ring
        _ = (a : ZMod (3 ^ k)) * (2 : ZMod (3 ^ k)) ^ (eb - ea) := by rw [h2i, one_pow, one_mul]
    rw [hL, hR] at hmul
    have hlt_a : a * 2 ^ (eb - ea) < 3 ^ k := by
      have h1 : a * 2 ^ (eb - ea) ≤ B_m * 2 ^ B_e :=
        Nat.mul_le_mul ha (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hlt_b : b < 3 ^ k := by
      have h1 : 1 ≤ 2 ^ B_e := Nat.one_le_pow B_e 2 (by decide)
      nlinarith
    have hv := congrArg ZMod.val hmul
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at hv
    have he_eq : eb - ea = 0 := by
      by_contra hne
      have h2dvd : 2 ∣ 2 ^ (eb - ea) := dvd_pow_self 2 hne
      have h2b : 2 ∣ b := by rw [← hv]; exact dvd_mul_of_dvd_right h2dvd a
      omega
    have heq_e : ea = eb := by omega
    rw [he_eq, pow_zero, mul_one] at hv
    exact ⟨hv, heq_e⟩
  rcases le_total e₁ e₂ with hle | hle
  · exact haux m₁ e₁ m₂ e₂ hm₁_le he₁_le hm₁_odd hm₂_le he₂_le hm₂_odd hle heq
  · have h := haux m₂ e₂ m₁ e₁ hm₂_le he₂_le hm₂_odd hm₁_le he₁_le hm₁_odd hle heq.symm
    exact ⟨h.1.symm, h.2.symm⟩

private theorem dyadicEmb_lift_step_w12 (k n e v : ℕ) (hk : 1 ≤ k) (c : Fin 3)
    (he : v + 1 ≤ e) (hn_odd : n % 2 = 1) (hn_gt : 2 ^ (e - v) < n) :
    let x : ZMod (3 ^ (k + 1)) := dyadicEmbW12 (k + 1) n e + ((c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))
    let y : ZMod (3 ^ (k + 1)) := (2 : ZMod (3 ^ (k + 1))) ^ v * x
    let e' := e - v
    (y.val % 3 = 1 ↔ 3 ∣ (n - 2 ^ e')) ∧
    (3 ∣ (n - 2 ^ e') →
      let n' := (n - 2 ^ e') / 3
      n' % 2 = 1 ∧ 3 * n' + 2 ^ e' = n ∧
      ((y.val / 3 : ℕ) : ZMod (3 ^ k)) =
        dyadicEmbW12 k n' e' + ((((2 ^ v * c.val) % 3) * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k))) := by
  dsimp only
  set e' := e - v
  set x : ZMod (3 ^ (k + 1)) := dyadicEmbW12 (k + 1) n e + ((c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))
  set y : ZMod (3 ^ (k + 1)) := (2 : ZMod (3 ^ (k + 1))) ^ v * x
  have h2i := two_mul_inv2ModThreePow (k + 1)
  have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
  have h3dvd : 3 ∣ 3 ^ (k + 1) := by rw [h3p]; exact dvd_mul_right 3 _
  have hy_eq : y = dyadicEmbW12 (k + 1) n e' +
      ((2 : ZMod (3 ^ (k + 1))) ^ v * ((c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := by
    dsimp only [y, x, dyadicEmbW12]
    rw [mul_add]; congr 1
    have he_eq : e = v + e' := by omega
    conv_lhs => rw [he_eq, pow_add (inv2ModThreePow (k + 1)) v e']
    calc (2 : ZMod (3 ^ (k + 1))) ^ v *
          ((n : ZMod (3 ^ (k + 1))) * ((inv2ModThreePow (k + 1)) ^ v * (inv2ModThreePow (k + 1)) ^ e'))
        = ((2 : ZMod (3 ^ (k + 1))) * inv2ModThreePow (k + 1)) ^ v *
            ((n : ZMod (3 ^ (k + 1))) * (inv2ModThreePow (k + 1)) ^ e') := by rw [mul_pow]; ring
      _ = (n : ZMod (3 ^ (k + 1))) * (inv2ModThreePow (k + 1)) ^ e' := by rw [h2i, one_pow, one_mul]
  have hy_2e' : (2 : ZMod (3 ^ (k + 1))) ^ e' * y =
      (n : ZMod (3 ^ (k + 1))) +
      (2 : ZMod (3 ^ (k + 1))) ^ e' * ((2 : ZMod (3 ^ (k + 1))) ^ v * ((c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) := by
    rw [hy_eq, mul_add]; congr 1
    dsimp only [dyadicEmbW12]
    calc (2 : ZMod (3 ^ (k + 1))) ^ e' * ((n : ZMod (3 ^ (k + 1))) * (inv2ModThreePow (k + 1)) ^ e')
        = ((2 : ZMod (3 ^ (k + 1))) * inv2ModThreePow (k + 1)) ^ e' * (n : ZMod (3 ^ (k + 1))) := by rw [mul_pow]; ring
      _ = (n : ZMod (3 ^ (k + 1))) := by rw [h2i, one_pow, one_mul]
  have hiff : y.val % 3 = 1 ↔ 3 ∣ (n - 2 ^ e') := by
    have hcast := congrArg (ZMod.castHom h3dvd (ZMod 3)) hy_2e'
    conv_lhs at hcast => rw [map_mul, map_pow, map_ofNat, ZMod.castHom_apply, ZMod.cast_eq_val]
    conv_rhs at hcast =>
      rw [map_add, map_natCast, map_mul, map_mul, map_natCast, Nat.cast_mul, Nat.cast_pow,
        show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_pow (by omega : k ≠ 0),
        mul_zero, mul_zero, mul_zero, add_zero]
    have h3zero_iff : ((n - 2 ^ e' : ℕ) : ZMod 3) = 0 ↔ 3 ∣ (n - 2 ^ e') :=
      ZMod.natCast_eq_zero_iff (n - 2 ^ e') 3
    rw [← h3zero_iff]
    have hsub_cast : ((n - 2 ^ e' : ℕ) : ZMod 3) = (n : ZMod 3) - (2 : ZMod 3) ^ e' := by
      rw [Nat.cast_sub hn_gt.le, Nat.cast_pow, Nat.cast_ofNat]
    rw [hsub_cast, sub_eq_zero]
    constructor
    · intro hy1
      have hyz : ((y.val : ℕ) : ZMod 3) = 1 := by
        apply ZMod.val_injective; rw [ZMod.val_natCast, hy1]; decide
      rw [hyz, mul_one] at hcast; exact hcast.symm
    · intro hn_eq
      rw [hn_eq] at hcast
      have hunit : (2 : ZMod 3) ^ e' * (2 : ZMod 3) ^ e' = 1 := by
        rw [← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow]
      have h1 := congrArg ((2 : ZMod 3) ^ e' * ·) hcast
      rw [← mul_assoc, hunit, one_mul] at h1
      have hv := congrArg ZMod.val h1
      rw [ZMod.val_natCast, show (1 : ZMod 3).val = 1 by decide] at hv
      exact hv
  refine ⟨hiff, ?_⟩
  intro hdvd
  set n' := (n - 2 ^ e') / 3
  have h3n' : 3 * n' + 2 ^ e' = n := by
    have h1 : 3 * n' = n - 2 ^ e' := Nat.mul_div_cancel' hdvd
    omega
  have he'_pos : 1 ≤ e' := by omega
  have h2e'_even : 2 ∣ 2 ^ e' := dvd_pow_self 2 (by omega)
  have hn'_odd : n' % 2 = 1 := by omega
  refine ⟨hn'_odd, h3n', ?_⟩
  -- Use exact division by 3 in ZMod (3^(k+1))!
  have hy1 : y.val % 3 = 1 := hiff.mpr hdvd
  set q := y.val / 3
  have hy_decomp : y = ((3 * q + 1 : ℕ) : ZMod (3 ^ (k + 1))) := by
    have hdm : 3 * q + 1 = y.val := by dsimp only [q]; omega
    rw [hdm, ZMod.natCast_zmod_val]
  -- Rewrite 2^v * (c.val * 3^k) as 3 * ((2^v * c.val) % 3) * 3^(k-1) in ZMod (3^(k+1))!
  set c' := (2 ^ v * c.val) % 3
  have hck_eq : (2 : ZMod (3 ^ (k + 1))) ^ v * ((c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
      ((3 * (c' * 3 ^ (k - 1)) : ℕ) : ZMod (3 ^ (k + 1))) := by
    have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.succ_sub_one, pow_succ']
    have hdm : 2 ^ v * c.val = c' + 3 * ((2 ^ v * c.val) / 3) := (Nat.mod_add_div _ 3).symm
    have hmul_nat : (2 : ZMod (3 ^ (k + 1))) ^ v * ((c.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
        (((2 ^ v * c.val) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; ring
    rw [hmul_nat, hdm, add_mul, Nat.cast_add]
    have hzero : ((3 * ((2 ^ v * c.val) / 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
      have : 3 * ((2 ^ v * c.val) / 3) * 3 ^ k = ((2 ^ v * c.val) / 3) * 3 ^ (k + 1) := by rw [h3p]; ring
      rw [this, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    rw [hzero, add_zero]
    congr 1; rw [h3k]; ring
  -- Also n = 3 * n' + 2^e' ⇒ 2^e' * (3 * q + 1) = 3 * (n' + 2^e' * c' * 3^(k-1)) + 2^e' in ZMod (3^(k+1))!
  have h3zero : (((3 * ((2 : ℤ) ^ e' * (q : ℤ) - ((n' : ℤ) + (2 : ℤ) ^ e' * ((c' * 3 ^ (k - 1) : ℕ) : ℤ)))) : ℤ) :
      ZMod (3 ^ (k + 1))) = 0 := by
    have hstep := hy_2e'
    rw [hy_decomp, hck_eq, ← h3n'] at hstep
    push_cast at hstep ⊢
    linear_combination hstep
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3zero
  have hdvd_nat : 3 ^ (k + 1) ∣
      Int.natAbs (3 * ((2 : ℤ) ^ e' * (q : ℤ) - ((n' : ℤ) + (2 : ℤ) ^ e' * ((c' * 3 ^ (k - 1) : ℕ) : ℤ)))) :=
    Int.natCast_dvd.mp h3zero
  rw [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide, h3p] at hdvd_nat
  have hdvd_k : 3 ^ k ∣
      Int.natAbs ((2 : ℤ) ^ e' * (q : ℤ) - ((n' : ℤ) + (2 : ℤ) ^ e' * ((c' * 3 ^ (k - 1) : ℕ) : ℤ))) :=
    (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd_nat
  have hzero_k : ((((2 : ℤ) ^ e' * (q : ℤ) - ((n' : ℤ) + (2 : ℤ) ^ e' * ((c' * 3 ^ (k - 1) : ℕ) : ℤ))) : ℤ) :
      ZMod (3 ^ k)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.natCast_dvd.mpr hdvd_k
  have hmul_k : (2 : ZMod (3 ^ k)) ^ e' * (q : ZMod (3 ^ k)) =
      (n' : ZMod (3 ^ k)) + (2 : ZMod (3 ^ k)) ^ e' * ((c' * 3 ^ (k - 1) : ℕ) : ZMod (3 ^ k)) := by
    push_cast at hzero_k ⊢; exact sub_eq_zero.mp hzero_k
  have h2ik : (inv2ModThreePow k) ^ e' * (2 : ZMod (3 ^ k)) ^ e' = 1 := by
    rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
  have hres := congrArg ((inv2ModThreePow k) ^ e' * ·) hmul_k
  rw [← mul_assoc, h2ik, one_mul, mul_add, ← mul_assoc, h2ik, one_mul] at hres
  rw [hres]; unfold dyadicEmbW12; ring

private def folnerIdxW12 (H M : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range H).image (· + 1) |>.filter (fun m => m % 2 = 1 ∧ m % 3 ≠ 0)) ×ˢ
    ((Finset.range (2 * M)).image (· + 1))

private noncomputable def folnerTripoleW12 (b H M : ℕ) (x : ZMod (3 ^ (b + 1))) : ℝ :=
  ∑ s ∈ folnerIdxW12 H M,
    ∑ c : Fin 3,
      if x = dyadicEmbW12 (b + 1) s.1 s.2 + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) then
        tripoleWeightW12 c
      else 0

private theorem folnerIdx_card_w12 (K M : ℕ) :
    (folnerIdxW12 (6 * K) M).card = 4 * K * M := by
  unfold folnerIdxW12
  rw [Finset.card_product]
  have hM : ((Finset.range (2 * M)).image (· + 1)).card = 2 * M := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
  have hK : (((Finset.range (6 * K)).image (· + 1)).filter (fun m => m % 2 = 1 ∧ m % 3 ≠ 0)).card = 2 * K := by
    induction K with
    | zero => simp
    | succ K ih =>
        have hsplit : (Finset.range (6 * (K + 1))).image (· + 1) =
            ((Finset.range (6 * K)).image (· + 1)) ∪
            {6 * K + 1, 6 * K + 2, 6 * K + 3, 6 * K + 4, 6 * K + 5, 6 * K + 6} := by
          ext n; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨a, ha, rfl⟩
            by_cases hlt : a < 6 * K
            · exact Or.inl ⟨a, hlt, rfl⟩
            · exact Or.inr (by omega)
          · rintro (⟨a, ha, rfl⟩ | h)
            · exact ⟨a, by omega, rfl⟩
            · exact ⟨n - 1, by omega, by omega⟩
        have hdisj : Disjoint ((Finset.range (6 * K)).image (· + 1))
            {6 * K + 1, 6 * K + 2, 6 * K + 3, 6 * K + 4, 6 * K + 5, 6 * K + 6} := by
          rw [Finset.disjoint_left]
          intro n hn h2
          rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
          rw [Finset.mem_range] at ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2; omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
        have hblk : ({6 * K + 1, 6 * K + 2, 6 * K + 3, 6 * K + 4, 6 * K + 5, 6 * K + 6} : Finset ℕ).filter
            (fun m => m % 2 = 1 ∧ m % 3 ≠ 0) = {6 * K + 1, 6 * K + 5} := by
          ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          omega
        rw [hblk, Finset.card_pair (by omega)]; ring
  rw [hK, hM]; ring

private theorem folnerTripole_eval_and_shell_w12 (b H M B_m B_e : ℕ) (hb : 1 ≤ b)
    (hH : H ≤ B_m) (hM : 2 * M ≤ B_e) (hbound : B_m * 2 ^ B_e < 3 ^ b) :
    IsZeroSupportPureShell b (folnerTripoleW12 b H M) ∧
    (∀ (n e : ℕ) (c : Fin 3), n ≤ B_m → e ≤ B_e → n % 2 = 1 →
      folnerTripoleW12 b H M (dyadicEmbW12 (b + 1) n e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
        if (n, e) ∈ folnerIdxW12 H M then tripoleWeightW12 c else 0) ∧
    norm2SqThreePow (b + 1) (folnerTripoleW12 b H M) =
      ((3 ^ (b + 1) : ℕ) : ℝ) * (6 * (folnerIdxW12 H M).card) := by
  have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  have h3dvd_b : 3 ^ b ∣ 3 ^ (b + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ b)
  have h3dvd3 : 3 ∣ 3 ^ (b + 1) := by rw [h3p]; exact dvd_mul_right 3 _
  have hemb_cast : ∀ (n e : ℕ) (c : Fin 3),
      ZMod.castHom h3dvd_b (ZMod (3 ^ b))
        (dyadicEmbW12 (b + 1) n e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
      dyadicEmbW12 b n e := by
    intro n e c; unfold dyadicEmbW12
    rw [map_add, map_mul, map_natCast, map_pow, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    congr 2
    have h2i := two_mul_inv2ModThreePow (b + 1)
    have hc := congrArg (ZMod.castHom h3dvd_b (ZMod (3 ^ b))) h2i
    rw [map_mul, map_ofNat, map_one] at hc
    have h2ib := two_mul_inv2ModThreePow b
    calc ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1))
        = (inv2ModThreePow b * 2) * ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1)) := by
            rw [mul_comm (inv2ModThreePow b) 2, h2ib, one_mul]
      _ = inv2ModThreePow b * (2 * ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1))) := by ring
      _ = inv2ModThreePow b := by rw [hc, mul_one]
  -- Uniqueness of (s, c) hitting any x!
  have huniq : ∀ (n₁ e₁ : ℕ) (c₁ : Fin 3) (n₂ e₂ : ℕ) (c₂ : Fin 3),
      n₁ ≤ B_m → e₁ ≤ B_e → n₁ % 2 = 1 → n₂ ≤ B_m → e₂ ≤ B_e → n₂ % 2 = 1 →
      dyadicEmbW12 (b + 1) n₁ e₁ + ((c₁.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
      dyadicEmbW12 (b + 1) n₂ e₂ + ((c₂.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) →
      n₁ = n₂ ∧ e₁ = e₂ ∧ c₁ = c₂ := by
    intro n₁ e₁ c₁ n₂ e₂ c₂ hn₁ he₁ ho₁ hn₂ he₂ ho₂ hEq
    have hcast := congrArg (ZMod.castHom h3dvd_b (ZMod (3 ^ b))) hEq
    rw [hemb_cast, hemb_cast] at hcast
    obtain ⟨hn, he⟩ := dyadicEmb_inj_w12 b B_m B_e hbound hn₁ he₁ ho₁ hn₂ he₂ ho₂ hcast
    subst hn; subst he
    have hc_eq : ((c₁.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) = ((c₂.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) :=
      add_left_cancel hEq
    have hv := congrArg ZMod.val hc_eq
    have hlt1 : c₁.val * 3 ^ b < 3 ^ (b + 1) := by
      rw [h3p]; exact Nat.mul_lt_mul_of_pos_right c₁.isLt (by positivity)
    have hlt2 : c₂.val * 3 ^ b < 3 ^ (b + 1) := by
      rw [h3p]; exact Nat.mul_lt_mul_of_pos_right c₂.isLt (by positivity)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hpos : 0 < 3 ^ b := by positivity
    exact ⟨rfl, rfl, Fin.ext (Nat.eq_of_mul_eq_mul_right hpos hv)⟩
  have hs_bounds : ∀ s ∈ folnerIdxW12 H M, s.1 ≤ B_m ∧ s.2 ≤ B_e ∧ s.1 % 2 = 1 ∧ s.1 % 3 ≠ 0 := by
    intro ⟨m, e⟩ hs; unfold folnerIdxW12 at hs
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_image] at hs
    rcases hs with ⟨⟨⟨a, ha, rfl⟩, ho, h3⟩, ⟨j, hj, rfl⟩⟩
    rw [Finset.mem_range] at ha hj; exact ⟨by omega, by omega, ho, h3⟩
  have heval : ∀ (n e : ℕ) (c : Fin 3), n ≤ B_m → e ≤ B_e → n % 2 = 1 →
      folnerTripoleW12 b H M (dyadicEmbW12 (b + 1) n e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
        if (n, e) ∈ folnerIdxW12 H M then tripoleWeightW12 c else 0 := by
    intro n e c hn he ho
    unfold folnerTripoleW12
    have hinner : ∀ s ∈ folnerIdxW12 H M,
        ∑ c' : Fin 3,
          (if dyadicEmbW12 (b + 1) n e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
              dyadicEmbW12 (b + 1) s.1 s.2 + ((c'.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) then
            tripoleWeightW12 c' else 0) =
        if s = (n, e) then tripoleWeightW12 c else 0 := by
      intro s hs
      obtain ⟨hsm, hse, hso, _⟩ := hs_bounds s hs
      by_cases hseq : s = (n, e)
      · subst hseq; simp only [↓reduceIte]
        rw [Finset.sum_eq_single c]
        · simp only [↓reduceIte]
        · intro c' _ hne
          have hfalse : dyadicEmbW12 (b + 1) n e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) ≠
              dyadicEmbW12 (b + 1) n e + ((c'.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) :=
            fun h => hne (huniq n e c n e c' hn he ho hn he ho h).2.2.symm
          simp only [hfalse, ↓reduceIte]
        · intro h; exact absurd (Finset.mem_univ c) h
      · simp only [hseq, ↓reduceIte]
        refine Finset.sum_eq_zero fun c' _ => ?_
        have hfalse : dyadicEmbW12 (b + 1) n e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) ≠
            dyadicEmbW12 (b + 1) s.1 s.2 + ((c'.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
          intro h; obtain ⟨hm', he', _⟩ := huniq n e c s.1 s.2 c' hn he ho hsm hse hso h
          exact hseq (Prod.ext hm'.symm he'.symm)
        simp only [hfalse, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner]
    by_cases hmem : (n, e) ∈ folnerIdxW12 H M
    · rw [Finset.sum_eq_single (n, e)]
      · simp only [hmem, ↓reduceIte]
      · intro s _ hne; simp only [hne, ↓reduceIte]
      · intro h; exact absurd hmem h
    · simp only [hmem, ↓reduceIte]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hne : s ≠ (n, e) := fun h => hmem (h ▸ hs)
      simp only [hne, ↓reduceIte]
  -- Pure shell & zero-support on 3 ∣ w!
  have hshell : IsZeroSupportPureShell b (folnerTripoleW12 b H M) := by
    refine ⟨?_, ?_⟩
    · intro x
      unfold folnerTripoleW12
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hshift : ∀ (c : Fin 3) (k : ℕ),
          (x + ((k * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
            dyadicEmbW12 (b + 1) s.1 s.2 + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) ↔
          (x = dyadicEmbW12 (b + 1) s.1 s.2 + ((((c.val + (3 - k % 3)) % 3) * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) := by
        intro c k
        have hadd : ((k * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) +
            ((((c.val + (3 - k % 3)) % 3) * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) =
            ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
          have hdvd3 : 3 ∣ (k + (c.val + (3 - k % 3)) % 3 - c.val) := by omega
          have hge : c.val ≤ k + (c.val + (3 - k % 3)) % 3 := by
            have : (c.val + (3 - k % 3)) % 3 + k % 3 ≥ c.val := by omega
            omega
          obtain ⟨t, ht⟩ := hdvd3
          have hadd_nat : k + (c.val + (3 - k % 3)) % 3 = c.val + 3 * t := by omega
          have heq_nat : k * 3 ^ b + ((c.val + (3 - k % 3)) % 3) * 3 ^ b =
              c.val * 3 ^ b + t * 3 ^ (b + 1) := by
            calc k * 3 ^ b + ((c.val + (3 - k % 3)) % 3) * 3 ^ b
                = (k + (c.val + (3 - k % 3)) % 3) * 3 ^ b := by ring
              _ = (c.val + 3 * t) * 3 ^ b := by rw [hadd_nat]
              _ = c.val * 3 ^ b + t * 3 ^ (b + 1) := by rw [h3p]; ring
          rw [← Nat.cast_add, heq_nat, Nat.cast_add, Nat.cast_mul t (3 ^ (b + 1)), ZMod.natCast_self, mul_zero, add_zero]
        constructor
        · intro h; rw [← hadd] at h
          linear_combination h
        · intro h; rw [h, add_assoc, add_comm (((((c.val + (3 - k % 3)) % 3) * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))), hadd]
      rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
      have h10 := hshift ⟨0, by decide⟩ 1; have h11 := hshift ⟨1, by decide⟩ 1; have h12 := hshift ⟨2, by decide⟩ 1
      have h20 := hshift ⟨0, by decide⟩ 2; have h21 := hshift ⟨1, by decide⟩ 2; have h22 := hshift ⟨2, by decide⟩ 2
      simp only [zero_mul, one_mul, Nat.cast_zero, add_zero] at h10 h11 h12 h20 h21 h22
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, Nat.cast_zero, add_zero,
        h10, h11, h12, h20, h21, h22]
      norm_num [tripoleWeightW12]
      split_ifs <;> ring
    · intro w hw0
      unfold folnerTripoleW12
      refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun c _ => ?_
      obtain ⟨_, _, _, hs3⟩ := hs_bounds s hs
      have hne : w ≠ dyadicEmbW12 (b + 1) s.1 s.2 + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
        intro hEq
        have hcast := congrArg (ZMod.castHom h3dvd3 (ZMod 3)) hEq
        rw [ZMod.castHom_apply, ZMod.cast_eq_val] at hcast
        have hwz : ((w.val : ℕ) : ZMod 3) = 0 := by
          apply ZMod.val_injective; rw [ZMod.val_natCast, hw0]; decide
        rw [hwz] at hcast
        unfold dyadicEmbW12 at hcast
        rw [map_add, map_mul, map_natCast, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow,
          show ((3 : ℕ) : ZMod 3) = 0 by decide, zero_pow (by omega : b ≠ 0), mul_zero, add_zero] at hcast
        have hinv3 : ZMod.castHom h3dvd3 (ZMod 3) (inv2ModThreePow (b + 1)) = 2 := by
          have hc := congrArg (ZMod.castHom h3dvd3 (ZMod 3)) (two_mul_inv2ModThreePow (b + 1))
          rw [map_mul, map_ofNat, map_one] at hc
          have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
          rcases hcases (ZMod.castHom h3dvd3 (ZMod 3) (inv2ModThreePow (b + 1))) with h0 | h1 | h2
          · rw [h0] at hc; exact absurd hc (by decide)
          · rw [h1] at hc; exact absurd hc (by decide)
          · exact h2
        rw [hinv3] at hcast
        have hmul := congrArg (· * (2 : ZMod 3) ^ s.2) hcast.symm
        rw [zero_mul, mul_assoc, ← mul_pow, show (2 : ZMod 3) * 2 = 1 by decide, one_pow, mul_one] at hmul
        have hv := congrArg ZMod.val hmul
        rw [ZMod.val_natCast, show (0 : ZMod 3).val = 0 by decide] at hv
        exact hs3 hv
      simp only [hne, ↓reduceIte]
  -- Exact L^2 norm squared = 3^(b+1) * 6 * |S|!
  have hnorm : norm2SqThreePow (b + 1) (folnerTripoleW12 b H M) =
      ((3 ^ (b + 1) : ℕ) : ℝ) * (6 * (folnerIdxW12 H M).card) := by
    unfold norm2SqThreePow; congr 1
    let emb_sc : (ℕ × ℕ) × Fin 3 → ZMod (3 ^ (b + 1)) := fun p =>
      dyadicEmbW12 (b + 1) p.1.1 p.1.2 + ((p.2.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
    have hinj_sc : Set.InjOn emb_sc (↑(folnerIdxW12 H M ×ˢ (Finset.univ : Finset (Fin 3))) : Set _) := by
      intro ⟨s₁, c₁⟩ h₁ ⟨s₂, c₂⟩ h₂ hEq
      have hs₁ := hs_bounds s₁ (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).1
      have hs₂ := hs_bounds s₂ (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).1
      obtain ⟨hm', he', hc'⟩ := huniq s₁.1 s₁.2 c₁ s₂.1 s₂.2 c₂ hs₁.1 hs₁.2.1 hs₁.2.2.1 hs₂.1 hs₂.2.1 hs₂.2.2.1 hEq
      exact Prod.ext (Prod.ext hm' he') hc'
    have hsupp : ∀ x : ZMod (3 ^ (b + 1)),
        x ∉ (folnerIdxW12 H M ×ˢ (Finset.univ : Finset (Fin 3))).image emb_sc →
        folnerTripoleW12 b H M x = 0 := by
      intro x hx; unfold folnerTripoleW12
      refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun c _ => ?_
      have hne : x ≠ emb_sc (s, c) := fun h => hx (Finset.mem_image.mpr ⟨(s, c), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, h.symm⟩)
      dsimp only [emb_sc] at hne; simp only [hne, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.subset_univ ((folnerIdxW12 H M ×ˢ (Finset.univ : Finset (Fin 3))).image emb_sc))
      (fun x _ hx => by rw [hsupp x hx, sq, mul_zero])]
    rw [Finset.sum_image hinj_sc, Finset.sum_product]
    have hterm : ∀ s ∈ folnerIdxW12 H M,
        ∑ c : Fin 3, (folnerTripoleW12 b H M (emb_sc (s, c))) ^ 2 = 6 := by
      intro s hs
      obtain ⟨hsm, hse, hso, _⟩ := hs_bounds s hs
      have hev : ∀ c : Fin 3, folnerTripoleW12 b H M (emb_sc (s, c)) = tripoleWeightW12 c := by
        intro c; dsimp only [emb_sc]; rw [heval s.1 s.2 c hsm hse hso]; simp only [hs, ↓reduceIte]
      simp_rw [hev]; rw [Fin.sum_univ_three]; norm_num [tripoleWeightW12]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  exact ⟨hshell, heval, hnorm⟩

private theorem folnerTripole_dirichlet4_exact_w12 (b H M B_m B_e : ℕ) (hb : 1 ≤ b) (hM_pos : 1 ≤ M)
    (hH : H ≤ B_m) (hM : 2 * M + 2 ≤ B_e) (hbound : B_m * 2 ^ B_e < 3 ^ b) :
    dirichlet4Energy (b + 1) (folnerTripoleW12 b H M) ≤
      (2 / (M : ℝ)) * norm2SqThreePow (b + 1) (folnerTripoleW12 b H M) := by
  have hprop := folnerTripole_eval_and_shell_w12 b H M B_m B_e hb hH (by omega) hbound
  have heval := hprop.2.1
  have hnorm := hprop.2.2
  have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
  have h2i := two_mul_inv2ModThreePow (b + 1)
  have h4_emb : ∀ (m e : ℕ) (c : Fin 3), 2 ≤ e →
      (4 : ZMod (3 ^ (b + 1))) * (dyadicEmbW12 (b + 1) m e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) =
      dyadicEmbW12 (b + 1) m (e - 2) + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
    intro m e c he
    rw [mul_add]; congr 1
    · unfold dyadicEmbW12
      have heq : e = 2 + (e - 2) := by omega
      conv_lhs => rw [heq, pow_add (inv2ModThreePow (b + 1)) 2 (e - 2)]
      calc (4 : ZMod (3 ^ (b + 1))) * ((m : ZMod (3 ^ (b + 1))) *
            ((inv2ModThreePow (b + 1)) ^ 2 * (inv2ModThreePow (b + 1)) ^ (e - 2)))
          = ((2 : ZMod (3 ^ (b + 1))) * inv2ModThreePow (b + 1)) ^ 2 *
              ((m : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ (e - 2)) := by ring
        _ = (m : ZMod (3 ^ (b + 1))) * (inv2ModThreePow (b + 1)) ^ (e - 2) := by rw [h2i, one_pow, one_mul]
    · have h4c : 4 * (c.val * 3 ^ b) = c.val * 3 ^ b + c.val * 3 ^ (b + 1) := by rw [h3p]; ring
      calc (4 : ZMod (3 ^ (b + 1))) * ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
          = ((4 * (c.val * 3 ^ b) : ℕ) : ZMod (3 ^ (b + 1))) := by push_cast; rfl
        _ = ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
            rw [h4c, Nat.cast_add, Nat.cast_mul c.val (3 ^ (b + 1)), ZMod.natCast_self, mul_zero, add_zero]
  -- Support of g(x) - g(4 x) is contained in 2 boundary bands:
  -- Band 1: x = emb(m, e) + c*3^b with e ∈ {1, 2} (where g(x) = ψ(c), g(4x) = 0? Actually |g(x) - g(4x)|^2 ≤ 2 g(x)^2 + 2 g(4x)^2,
  -- BETTER: g(x) - g(4x) = 0 whenever x ∉ Band1 ∪ Band2, and on Band1: |g(x) - g(4x)| = |ψ(c)| (if g(4x)=0)!)
  -- Even cleaner: use exact identity ∑_x (g(x) - g(4x))^2 = 2 ∑_x g(x)^2 - 2 ∑_x g(x) g(4x)!
  -- And on the interior e ∈ {3, ..., 2M} (size (2M - 2) / (2M) of |S|), g(x) * g(4x) = ψ(c)^2!
  -- Wait: could g(x) * g(4x) be NEGATIVE outside e ∈ {3, ..., 2M}? Check!
  -- For ANY x = emb(m, e) + c*3^b in S (1 ≤ e ≤ 2M):
  --   * If e ≥ 3: 4 x = emb(m, e - 2) + c*3^b ∈ S with SAME c, so g(x) * g(4x) = ψ(c)^2!
  --   * If e ∈ {1, 2}: 4 x = 2^{2-e} * m + c*3^b. Can 4 x hit S?
  --     If 2^{2-e} * m = m' * 2^{-e'} mod 3^b (with 1 ≤ e' ≤ 2M): m * 2^{2 - e + e'} = m' mod 3^b,
  --     and m * 2^{2 - e + e'} ≤ H * 2^{2M + 1} ≤ B_m * 2^B_e < 3^b ⇒ m * 2^{2 - e + e'} = m' in ℕ,
  --     contradicting m' odd since 2 - e + e' ≥ 1!
  --     SO g(4 x) = 0 FOR ALL e ∈ {1, 2}!!
  have h4_eq_g : ∀ (m e : ℕ) (c : Fin 3), (m, e) ∈ folnerIdxW12 H M →
      folnerTripoleW12 b H M ((4 : ZMod (3 ^ (b + 1))) *
        (dyadicEmbW12 (b + 1) m e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))))) =
      if 3 ≤ e then tripoleWeightW12 c else 0 := by
    intro m e c hs
    have hsb : m ≤ B_m ∧ e ≤ 2 * M ∧ m % 2 = 1 ∧ 1 ≤ e := by
      unfold folnerIdxW12 at hs; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_image] at hs
      rcases hs with ⟨⟨⟨a, ha, rfl⟩, ho, _⟩, ⟨j, hj, rfl⟩⟩
      rw [Finset.mem_range] at ha hj; exact ⟨by omega, by omega, ho, by omega⟩
    by_cases he3 : 3 ≤ e
    · simp only [he3, ↓reduceIte]
      rw [h4_emb m e c (by omega), heval m (e - 2) c hsb.1 (by omega) hsb.2.2.1]
      have hmem : (m, e - 2) ∈ folnerIdxW12 H M := by
        unfold folnerIdxW12 at hs ⊢
        rw [Finset.mem_product] at hs ⊢
        refine ⟨hs.1, Finset.mem_image.mpr ⟨e - 3, Finset.mem_range.mpr (by omega), by omega⟩⟩
      simp only [hmem, ↓reduceIte]
    · simp only [he3, ↓reduceIte]
      -- Show 4 * (emb(m, e) + c*3^b) is NOT equal to any emb(m', e') + c'*3^b for (m', e') ∈ S!
      unfold folnerTripoleW12
      refine Finset.sum_eq_zero fun s' hs' => Finset.sum_eq_zero fun c' _ => ?_
      have hsb' : s'.1 ≤ B_m ∧ s'.2 ≤ 2 * M ∧ s'.1 % 2 = 1 ∧ 1 ≤ s'.2 := by
        unfold folnerIdxW12 at hs'; rw [Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_image] at hs'
        rcases hs' with ⟨⟨⟨a, ha, ha_eq⟩, ho, _⟩, ⟨j, hj, hj_eq⟩⟩
        rw [Finset.mem_range] at ha hj; exact ⟨by omega, by omega, ho, by omega⟩
      have hne : (4 : ZMod (3 ^ (b + 1))) *
            (dyadicEmbW12 (b + 1) m e + ((c.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))) ≠
          dyadicEmbW12 (b + 1) s'.1 s'.2 + ((c'.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) := by
        intro hEq
        have h3dvd_b : 3 ^ b ∣ 3 ^ (b + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ b)
        have hcast := congrArg (ZMod.castHom h3dvd_b (ZMod (3 ^ b))) hEq
        have h2ib := two_mul_inv2ModThreePow b
        have hinv_cast : ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1)) = inv2ModThreePow b := by
          have hc := congrArg (ZMod.castHom h3dvd_b (ZMod (3 ^ b))) (two_mul_inv2ModThreePow (b + 1))
          rw [map_mul, map_ofNat, map_one] at hc
          calc ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1))
              = (inv2ModThreePow b * 2) * ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1)) := by
                  rw [mul_comm (inv2ModThreePow b) 2, h2ib, one_mul]
            _ = inv2ModThreePow b * (2 * ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1))) := by ring
            _ = inv2ModThreePow b := by rw [hc, mul_one]
        unfold dyadicEmbW12 at hcast
        rw [map_mul, map_add, map_mul, map_natCast, map_pow, hinv_cast, map_natCast, Nat.cast_mul,
          ZMod.natCast_self, mul_zero, add_zero, map_ofNat, map_add, map_mul, map_natCast, map_pow,
          hinv_cast, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hcast
        -- Multiply both sides by 2^(e + s'.2):
        have hmul := congrArg ((2 : ZMod (3 ^ b)) ^ (e + s'.2) * ·) hcast
        have hL : (2 : ZMod (3 ^ b)) ^ (e + s'.2) *
            ((4 : ZMod (3 ^ b)) * ((m : ZMod (3 ^ b)) * (inv2ModThreePow b) ^ e)) =
            ((m * 2 ^ (s'.2 + 2) : ℕ) : ZMod (3 ^ b)) := by
          rw [pow_add]; push_cast
          calc (2 : ZMod (3 ^ b)) ^ e * (2 : ZMod (3 ^ b)) ^ s'.2 *
                ((4 : ZMod (3 ^ b)) * ((m : ZMod (3 ^ b)) * (inv2ModThreePow b) ^ e))
              = ((2 : ZMod (3 ^ b)) * inv2ModThreePow b) ^ e *
                  ((m : ZMod (3 ^ b)) * ((2 : ZMod (3 ^ b)) ^ s'.2 * (2 : ZMod (3 ^ b)) ^ 2)) := by
                    rw [mul_pow]; ring
            _ = (m : ZMod (3 ^ b)) * (2 : ZMod (3 ^ b)) ^ (s'.2 + 2) := by rw [h2ib, one_pow, one_mul, pow_add]
        have hR : (2 : ZMod (3 ^ b)) ^ (e + s'.2) *
            ((s'.1 : ZMod (3 ^ b)) * (inv2ModThreePow b) ^ s'.2) =
            ((s'.1 * 2 ^ e : ℕ) : ZMod (3 ^ b)) := by
          rw [pow_add]; push_cast
          calc (2 : ZMod (3 ^ b)) ^ e * (2 : ZMod (3 ^ b)) ^ s'.2 *
                ((s'.1 : ZMod (3 ^ b)) * (inv2ModThreePow b) ^ s'.2)
              = ((2 : ZMod (3 ^ b)) * inv2ModThreePow b) ^ s'.2 *
                  ((s'.1 : ZMod (3 ^ b)) * (2 : ZMod (3 ^ b)) ^ e) := by rw [mul_pow]; ring
            _ = (s'.1 : ZMod (3 ^ b)) * (2 : ZMod (3 ^ b)) ^ e := by rw [h2ib, one_pow, one_mul]
        rw [hL, hR] at hmul
        have hltL : m * 2 ^ (s'.2 + 2) < 3 ^ b := by
          have : m * 2 ^ (s'.2 + 2) ≤ B_m * 2 ^ B_e :=
            Nat.mul_le_mul hsb.1 (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        have hltR : s'.1 * 2 ^ e < 3 ^ b := by
          have : s'.1 * 2 ^ e ≤ B_m * 2 ^ B_e :=
            Nat.mul_le_mul hsb'.1 (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        have hv := congrArg ZMod.val hmul
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hltL, Nat.mod_eq_of_lt hltR] at hv
        -- Cancel 2^e from both sides: s'.2 + 2 - e ≥ 1 since e ≤ 2 and s'.2 ≥ 1!
        have hdiv_pow : m * 2 ^ (s'.2 + 2 - e) = s'.1 := by
          have heq1 : m * 2 ^ (s'.2 + 2) = (m * 2 ^ (s'.2 + 2 - e)) * 2 ^ e := by
            rw [mul_assoc, ← pow_add, show s'.2 + 2 - e + e = s'.2 + 2 by omega]
          rw [heq1] at hv
          exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2 ^ e) hv
        have h2dvd : 2 ∣ s'.1 := by
          rw [← hdiv_pow]
          exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) m
        omega
      simp only [hne, ↓reduceIte]
  -- Now expand Dir_4(g) = 2 ‖g‖_2^2 - 2 * 3^(b+1) ∑_x g(x) g(4x)!
  have h4bij : ∑ x : ZMod (3 ^ (b + 1)), (folnerTripoleW12 b H M (4 * x)) ^ 2 =
      ∑ x : ZMod (3 ^ (b + 1)), (folnerTripoleW12 b H M x) ^ 2 := by
    rw [show (∑ x : ZMod (3 ^ (b + 1)), (folnerTripoleW12 b H M (4 * x)) ^ 2) =
        ∑ x : ZMod (3 ^ (b + 1)), (folnerTripoleW12 b H M ((2 : ZMod (3 ^ (b + 1))) ^ 2 * x)) ^ 2 by
        refine Finset.sum_congr rfl fun x _ => by rw [show (4 : ZMod (3 ^ (b + 1))) = 2 ^ 2 by norm_num]]
    exact Fintype.sum_bijective _ (zmod_mul_two_pow_bijective_w12 (b + 1) 2) _
      (fun y => (folnerTripoleW12 b H M y) ^ 2) (fun _ => rfl)
  have hdir_exp : dirichlet4Energy (b + 1) (folnerTripoleW12 b H M) =
      2 * norm2SqThreePow (b + 1) (folnerTripoleW12 b H M) -
      2 * (((3 ^ (b + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (b + 1)),
        folnerTripoleW12 b H M x * folnerTripoleW12 b H M (4 * x)) := by
    unfold dirichlet4Energy norm2SqThreePow
    have hpt : ∀ x : ZMod (3 ^ (b + 1)),
        (folnerTripoleW12 b H M x - folnerTripoleW12 b H M (4 * x)) ^ 2 =
        (folnerTripoleW12 b H M x) ^ 2 + (folnerTripoleW12 b H M (4 * x)) ^ 2 -
        2 * (folnerTripoleW12 b H M x * folnerTripoleW12 b H M (4 * x)) := fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h4bij]; ring
  -- Evaluate ∑_x g(x) g(4x) = 6 * #{s ∈ S : 3 ≤ s.2} = 6 * (|S| * (2M - 2) / (2M))!
  let emb_sc : (ℕ × ℕ) × Fin 3 → ZMod (3 ^ (b + 1)) := fun p =>
    dyadicEmbW12 (b + 1) p.1.1 p.1.2 + ((p.2.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1)))
  have h3dvd_b : 3 ^ b ∣ 3 ^ (b + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ b)
  have hs_bounds : ∀ s ∈ folnerIdxW12 H M, s.1 ≤ B_m ∧ s.2 ≤ B_e ∧ s.1 % 2 = 1 := by
    intro ⟨m, e⟩ hs; unfold folnerIdxW12 at hs
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_image, Finset.mem_image] at hs
    rcases hs with ⟨⟨⟨a, ha, rfl⟩, ho, _⟩, ⟨j, hj, rfl⟩⟩
    rw [Finset.mem_range] at ha hj; exact ⟨by omega, by omega, ho⟩
  have hinj_sc : Set.InjOn emb_sc (↑(folnerIdxW12 H M ×ˢ (Finset.univ : Finset (Fin 3))) : Set _) := by
    intro ⟨s₁, c₁⟩ h₁ ⟨s₂, c₂⟩ h₂ hEq
    have hs₁ := hs_bounds s₁ (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).1
    have hs₂ := hs_bounds s₂ (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).1
    have h2ib := two_mul_inv2ModThreePow b
    have hinv_cast : ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1)) = inv2ModThreePow b := by
      have hc := congrArg (ZMod.castHom h3dvd_b (ZMod (3 ^ b))) (two_mul_inv2ModThreePow (b + 1))
      rw [map_mul, map_ofNat, map_one] at hc
      calc ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1))
          = (inv2ModThreePow b * 2) * ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1)) := by
              rw [mul_comm (inv2ModThreePow b) 2, h2ib, one_mul]
        _ = inv2ModThreePow b * (2 * ZMod.castHom h3dvd_b (ZMod (3 ^ b)) (inv2ModThreePow (b + 1))) := by ring
        _ = inv2ModThreePow b := by rw [hc, mul_one]
    have hcast := congrArg (ZMod.castHom h3dvd_b (ZMod (3 ^ b))) hEq
    dsimp only [emb_sc, dyadicEmbW12] at hcast
    rw [map_add, map_mul, map_natCast, map_pow, hinv_cast, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      map_add, map_mul, map_natCast, map_pow, hinv_cast, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hcast
    obtain ⟨hm', he'⟩ := dyadicEmb_inj_w12 b B_m B_e hbound hs₁.1 hs₁.2.1 hs₁.2.2 hs₂.1 hs₂.2.1 hs₂.2.2 hcast
    have hs_eq : s₁ = s₂ := Prod.ext hm' he'
    subst hs_eq
    have hc_eq : ((c₁.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) = ((c₂.val * 3 ^ b : ℕ) : ZMod (3 ^ (b + 1))) :=
      add_left_cancel hEq
    have hv := congrArg ZMod.val hc_eq
    have hlt1 : c₁.val * 3 ^ b < 3 ^ (b + 1) := by
      rw [h3p]; exact Nat.mul_lt_mul_of_pos_right c₁.isLt (by positivity)
    have hlt2 : c₂.val * 3 ^ b < 3 ^ (b + 1) := by
      rw [h3p]; exact Nat.mul_lt_mul_of_pos_right c₂.isLt (by positivity)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    have hpos : 0 < 3 ^ b := by positivity
    exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_right hpos hv))
  have hcross : ∑ x : ZMod (3 ^ (b + 1)),
      folnerTripoleW12 b H M x * folnerTripoleW12 b H M (4 * x) =
      6 * (((folnerIdxW12 H M).filter (fun s => 3 ≤ s.2)).card : ℝ) := by
    have hsupp : ∀ x : ZMod (3 ^ (b + 1)),
        x ∉ (folnerIdxW12 H M ×ˢ (Finset.univ : Finset (Fin 3))).image emb_sc →
        folnerTripoleW12 b H M x = 0 := by
      intro x hx; unfold folnerTripoleW12
      refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun c _ => ?_
      have hne : x ≠ emb_sc (s, c) := fun h =>
        hx (Finset.mem_image.mpr ⟨(s, c), Finset.mem_product.mpr ⟨hs, Finset.mem_univ _⟩, h.symm⟩)
      dsimp only [emb_sc] at hne; simp only [hne, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.subset_univ ((folnerIdxW12 H M ×ˢ (Finset.univ : Finset (Fin 3))).image emb_sc))
      (fun x _ hx => by rw [hsupp x hx, zero_mul])]
    rw [Finset.sum_image hinj_sc, Finset.sum_product]
    have hterm : ∀ s ∈ folnerIdxW12 H M,
        ∑ c : Fin 3, folnerTripoleW12 b H M (emb_sc (s, c)) * folnerTripoleW12 b H M (4 * emb_sc (s, c)) =
        if 3 ≤ s.2 then 6 else 0 := by
      intro s hs
      obtain ⟨hsm, hse, hso⟩ := hs_bounds s hs
      have hpt : ∀ c : Fin 3,
          folnerTripoleW12 b H M (emb_sc (s, c)) * folnerTripoleW12 b H M (4 * emb_sc (s, c)) =
          if 3 ≤ s.2 then (tripoleWeightW12 c) ^ 2 else 0 := by
        intro c; dsimp only [emb_sc]
        rw [heval s.1 s.2 c hsm hse hso, h4_eq_g s.1 s.2 c hs]
        simp only [hs, ↓reduceIte]; split_ifs <;> ring
      simp_rw [hpt]; split_ifs
      · rw [Fin.sum_univ_three]; norm_num [tripoleWeightW12]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    ring
  -- Relate card of {s ∈ S : 3 ≤ s.2} to |S|!
  have hcard_ratio : ((folnerIdxW12 H M).filter (fun s => 3 ≤ s.2)).card * M =
      (folnerIdxW12 H M).card * (M - 1) := by
    unfold folnerIdxW12
    have hfilt : (((Finset.range H).image (· + 1) |>.filter (fun m => m % 2 = 1 ∧ m % 3 ≠ 0)) ×ˢ
        ((Finset.range (2 * M)).image (· + 1))).filter (fun s => 3 ≤ s.2) =
      ((Finset.range H).image (· + 1) |>.filter (fun m => m % 2 = 1 ∧ m % 3 ≠ 0)) ×ˢ
        (((Finset.range (2 * M)).image (· + 1)).filter (fun e => 3 ≤ e)) := by
      ext ⟨m, e⟩; simp only [Finset.mem_filter, Finset.mem_product]; tauto
    rw [hfilt, Finset.card_product, Finset.card_product]
    have hE1 : ((Finset.range (2 * M)).image (· + 1)).card = 2 * M := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    have hE2 : (((Finset.range (2 * M)).image (· + 1)).filter (fun e => 3 ≤ e)).card = 2 * (M - 1) := by
      have heq : ((Finset.range (2 * M)).image (· + 1)).filter (fun e => 3 ≤ e) =
          (Finset.range (2 * (M - 1))).image (· + 3) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨⟨j, hj, rfl⟩, h3⟩; exact ⟨j - 2, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j + 2, by omega, by omega⟩, by omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    rw [hE1, hE2]; ring
  rw [hdir_exp, hcross, hnorm]
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by positivity
  have hratio_r : (((folnerIdxW12 H M).filter (fun s => 3 ≤ s.2)).card : ℝ) =
      ((folnerIdxW12 H M).card : ℝ) * ((M : ℝ) - 1) / (M : ℝ) := by
    have h1 : (((folnerIdxW12 H M).filter (fun s => 3 ≤ s.2)).card : ℝ) * (M : ℝ) =
        ((folnerIdxW12 H M).card : ℝ) * (((M - 1 : ℕ) : ℝ)) := by exact_mod_cast hcard_ratio
    rw [Nat.cast_sub hM_pos, Nat.cast_one] at h1
    rw [eq_div_iff hM_pos_r.ne']; exact h1
  rw [hratio_r]
  have heq : 2 * (((3 ^ (b + 1) : ℕ) : ℝ) * (6 * ↑(folnerIdxW12 H M).card)) -
      2 * (((3 ^ (b + 1) : ℕ) : ℝ) * (6 * (↑(folnerIdxW12 H M).card * ((M : ℝ) - 1) / (M : ℝ)))) =
      2 / (M : ℝ) * (((3 ^ (b + 1) : ℕ) : ℝ) * (6 * ↑(folnerIdxW12 H M).card)) := by
    field_simp [hM_pos_r.ne']; ring
  exact le_of_eq heq

private theorem rawTruncIter_folner_interior_eq_w12 (v_min V_cap b H M B_m B_e : ℕ) {p : ℝ}
    (hb : 1 ≤ b) (hH : H ≤ B_m) (hM : 2 * M ≤ B_e) (hbound : B_m * 2 ^ B_e < 3 ^ b) :
    ∀ (d : ℕ) (n e : ℕ) (c : Fin 3),
      d * (v_min + V_cap) + 1 ≤ e → e ≤ 2 * M →
      n % 2 = 1 → (2 * 3 ^ d - 1) * 2 ^ e < n → n ≤ 3 ^ d * H →
      rawTruncIterW12 v_min V_cap p (b + 1) d (folnerTripoleW12 b H M)
        (dyadicEmbW12 (b + 1 + d) n e + ((c.val * 3 ^ (b + d) : ℕ) : ZMod (3 ^ (b + 1 + d)))) =
      tripoleWeightW12 c *
        rawTruncIterW12 v_min V_cap p 1 d (fun u => 3 * unitSupportBase u)
          (dyadicEmbW12 (1 + d) n e) := by
  intro d
  induction d with
  | zero =>
      intro n e c he1 he2 hn_odd hn_gt hn_le
      simp only [rawTruncIterW12, add_zero, pow_zero, one_mul] at hn_gt hn_le ⊢
      have hn_pos : 1 ≤ n := by
        have h2p : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
        omega
      have heval := (folnerTripole_eval_and_shell_w12 b H M B_m B_e hb hH hM hbound).2.1
        n e c (by omega) (by omega) hn_odd
      rw [heval]
      have he_mem : e ∈ (Finset.range (2 * M)).image (· + 1) :=
        Finset.mem_image.mpr ⟨e - 1, Finset.mem_range.mpr (by omega), by omega⟩
      have hn_mem : n ∈ (Finset.range H).image (· + 1) :=
        Finset.mem_image.mpr ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      have h3nz_iff : (dyadicEmbW12 1 n e = 0) ↔ n % 3 = 0 := by
        unfold dyadicEmbW12
        have hinv1 : inv2ModThreePow 1 = 2 := by
          have h := two_mul_inv2ModThreePow 1
          have hcases : ∀ z : ZMod (3 ^ 1), z = 0 ∨ z = 1 ∨ z = 2 := by decide
          rcases hcases (inv2ModThreePow 1) with h0 | h1 | h2
          · rw [h0] at h; exact absurd h (by decide)
          · rw [h1] at h; exact absurd h (by decide)
          · exact h2
        rw [hinv1]
        have hunit : (2 : ZMod (3 ^ 1)) ^ e * (2 : ZMod (3 ^ 1)) ^ e = 1 := by
          rw [← mul_pow, show (2 : ZMod (3 ^ 1)) * 2 = 1 by decide, one_pow]
        constructor
        · intro h0
          have h1 := congrArg (· * (2 : ZMod (3 ^ 1)) ^ e) h0
          rw [zero_mul, mul_assoc, hunit, mul_one] at h1
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast, show (0 : ZMod (3 ^ 1)).val = 0 by decide, pow_one] at hv
          exact hv
        · intro h0
          have hn0 : (n : ZMod (3 ^ 1)) = 0 := by
            apply ZMod.val_injective; rw [ZMod.val_natCast, pow_one, h0]; decide
          rw [hn0, zero_mul]
      unfold unitSupportBase
      by_cases h3 : n % 3 = 0
      · have hnot : (n, e) ∉ folnerIdxW12 H M := by
          unfold folnerIdxW12; simp [h3]
        simp only [hnot, h3nz_iff.mpr h3, ↓reduceIte, mul_zero]
      · have hmem : (n, e) ∈ folnerIdxW12 H M := by
          unfold folnerIdxW12
          exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hn_mem, hn_odd, h3⟩, he_mem⟩
        have hne0 : dyadicEmbW12 1 n e ≠ 0 := fun h => h3 (h3nz_iff.mp h)
        simp only [hmem, hne0, ↓reduceIte]; ring
  | succ d ih =>
      intro n e c he1 he2 hn_odd hn_gt hn_le
      dsimp only [rawTruncIterW12]; unfold rawTruncOpW12
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < V_cap := Finset.mem_range.mp hj
      have hv_le : v_min + j + 1 ≤ e := by
        have h1 : (d + 1) * (v_min + V_cap) = d * (v_min + V_cap) + (v_min + V_cap) := by ring
        omega
      have he'_gt : 2 ^ (e - (v_min + j)) < n := by
        have h1 : 1 ≤ 2 * 3 ^ (d + 1) - 1 := by
          have : 1 ≤ 3 ^ (d + 1) := Nat.one_le_pow (d + 1) 3 (by decide)
          omega
        have h2 : 2 ^ (e - (v_min + j)) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
        nlinarith
      have hstep_hi := dyadicEmb_lift_step_w12 (b + 1 + d) n e (v_min + j) (by omega) c hv_le hn_odd he'_gt
      have hstep_lo := dyadicEmb_lift_step_w12 (1 + d) n e (v_min + j) (by omega) ⟨0, by decide⟩ hv_le hn_odd he'_gt
      dsimp only at hstep_hi hstep_lo
      simp only [zero_mul, Nat.cast_zero, add_zero] at hstep_lo
      have hidx_hi : b + 1 + d - 1 = b + d := by omega
      have hbd_eq : b + (d + 1) = b + 1 + d := by omega
      have hite_t : ∀ {P : Prop} [Decidable P] {a c0 : ℝ}, P → (if P then a else c0) = a := by
        intro P _ a c0 h; split_ifs; rfl
      have hite_f : ∀ {P : Prop} [Decidable P] {a c0 : ℝ}, ¬ P → (if P then a else c0) = c0 := by
        intro P _ a c0 h; split_ifs; rfl
      rw [hbd_eq]
      have hhi_iff : ((2 : ZMod (3 ^ (b + 1 + (d + 1)))) ^ (v_min + j) *
            (dyadicEmbW12 (b + 1 + (d + 1)) n e + ((c.val * 3 ^ (b + 1 + d) : ℕ) : ZMod (3 ^ (b + 1 + (d + 1)))))).val % 3 = 1 ↔
            3 ∣ (n - 2 ^ (e - (v_min + j))) := hstep_hi.1
      have hlo_iff : ((2 : ZMod (3 ^ (1 + (d + 1)))) ^ (v_min + j) *
            dyadicEmbW12 (1 + (d + 1)) n e).val % 3 = 1 ↔
            3 ∣ (n - 2 ^ (e - (v_min + j))) := hstep_lo.1
      by_cases hdvd : 3 ∣ (n - 2 ^ (e - (v_min + j)))
      · have hhi1 := hhi_iff.mpr hdvd
        have hlo1 := hlo_iff.mpr hdvd
        have hhi2 := hstep_hi.2 hdvd
        have hlo2 := hstep_lo.2 hdvd
        rw [hidx_hi] at hhi2
        simp only [mul_zero, Nat.zero_mod, zero_mul, Nat.cast_zero, add_zero] at hlo2
        have hhi_div : (((((2 : ZMod (3 ^ (b + 1 + (d + 1)))) ^ (v_min + j) *
            (dyadicEmbW12 (b + 1 + (d + 1)) n e + ((c.val * 3 ^ (b + 1 + d) : ℕ) : ZMod (3 ^ (b + 1 + (d + 1)))))).val / 3 : ℕ) :
            ZMod (3 ^ (b + 1 + d)))) =
            dyadicEmbW12 (b + 1 + d) ((n - 2 ^ (e - (v_min + j))) / 3) (e - (v_min + j)) +
              ((((2 ^ (v_min + j) * c.val) % 3) * 3 ^ (b + d) : ℕ) : ZMod (3 ^ (b + 1 + d))) := hhi2.2.2
        have hlo_div : (((((2 : ZMod (3 ^ (1 + (d + 1)))) ^ (v_min + j) *
            dyadicEmbW12 (1 + (d + 1)) n e).val / 3 : ℕ) : ZMod (3 ^ (1 + d)))) =
            dyadicEmbW12 (1 + d) ((n - 2 ^ (e - (v_min + j))) / 3) (e - (v_min + j)) := hlo2.2.2
        rw [hite_t hhi1, hite_t hlo1, hhi_div, hlo_div]
        set n' := (n - 2 ^ (e - (v_min + j))) / 3
        set e' := e - (v_min + j)
        have h3n' : 3 * n' + 2 ^ e' = n := hhi2.2.1
        have he1' : d * (v_min + V_cap) + 1 ≤ e' := by
          have h1 : (d + 1) * (v_min + V_cap) = d * (v_min + V_cap) + (v_min + V_cap) := by ring
          omega
        have hn'_gt : (2 * 3 ^ d - 1) * 2 ^ e' < n' := by
          have h2le : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          have h3p : 3 ^ (d + 1) = 3 * 3 ^ d := pow_succ' 3 d
          have h3pos : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by decide)
          have h2pos : 1 ≤ 2 ^ e' := Nat.one_le_pow e' 2 (by decide)
          have hmul_le : (2 * 3 ^ (d + 1) - 1) * 2 ^ e' ≤ (2 * 3 ^ (d + 1) - 1) * 2 ^ e :=
            Nat.mul_le_mul_left _ h2le
          have hcoeff : 3 * (2 * 3 ^ d - 1) + 1 ≤ 2 * 3 ^ (d + 1) - 1 := by omega
          have h3mul : (3 * (2 * 3 ^ d - 1) + 1) * 2 ^ e' < 3 * n' + 2 ^ e' := by
            calc (3 * (2 * 3 ^ d - 1) + 1) * 2 ^ e'
                ≤ (2 * 3 ^ (d + 1) - 1) * 2 ^ e' := Nat.mul_le_mul_right _ hcoeff
              _ ≤ (2 * 3 ^ (d + 1) - 1) * 2 ^ e := hmul_le
              _ < n := hn_gt
              _ = 3 * n' + 2 ^ e' := h3n'.symm
          nlinarith
        have hn'_le : n' ≤ 3 ^ d * H := by
          have h3p : 3 ^ (d + 1) = 3 * 3 ^ d := pow_succ' 3 d
          have h3n_le : 3 * n' ≤ 3 ^ (d + 1) * H := le_trans (by rw [← h3n']; exact Nat.le_add_right _ _) hn_le
          rw [h3p, mul_assoc] at h3n_le
          exact Nat.le_of_mul_le_mul_left h3n_le (by decide)
        let c' : Fin 3 := ⟨(2 ^ (v_min + j) * c.val) % 3, Nat.mod_lt _ (by decide)⟩
        have hih := ih n' e' c' he1' (by omega) hhi2.1 hn'_gt hn'_le
        rw [tripoleWeight_mul_two_pow_w12] at hih
        rw [hih]; ring
      · have hhi0 : ¬(((2 : ZMod (3 ^ (b + 1 + (d + 1)))) ^ (v_min + j) *
            (dyadicEmbW12 (b + 1 + (d + 1)) n e + ((c.val * 3 ^ (b + 1 + d) : ℕ) : ZMod (3 ^ (b + 1 + (d + 1)))))).val % 3 = 1) :=
          fun h => hdvd (hhi_iff.mp h)
        have hlo0 : ¬(((2 : ZMod (3 ^ (1 + (d + 1)))) ^ (v_min + j) *
            dyadicEmbW12 (1 + (d + 1)) n e).val % 3 = 1) :=
          fun h => hdvd (hlo_iff.mp h)
        rw [hite_f hhi0, hite_f hlo0]; ring

private theorem rawTruncIter_smul_w12 (v_min V_cap b d : ℕ) (p c : ℝ) (f : ZMod (3 ^ b) → ℝ) :
    rawTruncIterW12 v_min V_cap p b d (fun u => c * f u) =
      fun x => c * rawTruncIterW12 v_min V_cap p b d f x := by
  induction d with
  | zero => rfl
  | succ d ih =>
      funext x
      dsimp only [rawTruncIterW12]
      rw [ih]
      unfold rawTruncOpW12
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring

private theorem rawTruncIter_folner_norm_lb_w12 (v_min V_cap b d K_min R M : ℕ) {p : ℝ}
    (hb : 1 ≤ b) (hM_gt : d * (v_min + V_cap) < 2 * M) (hR : 1 ≤ R)
    (hKmin : (2 * 3 ^ d - 1) * 2 ^ (2 * M) < K_min * (2 * 3 ^ (d + 1)))
    (hbound : (6 * (K_min + R)) * 2 ^ (2 * M + 2) < 3 ^ b) :
    ((2 * M - d * (v_min + V_cap) : ℕ) : ℝ) / (2 * M : ℝ) *
      ((R : ℝ) / ((K_min + R : ℕ) : ℝ)) *
      ((3 / 2 : ℝ) * norm2SqThreePow (1 + d) (rawTruncIterW12 v_min V_cap p 1 d unitSupportBase)) *
      norm2SqThreePow (b + 1) (folnerTripoleW12 b (6 * (K_min + R)) M) ≤
    norm2SqThreePow (b + 1 + d)
      (rawTruncIterW12 v_min V_cap p (b + 1) d (folnerTripoleW12 b (6 * (K_min + R)) M)) := by
  set H := 6 * (K_min + R)
  set V_tot := d * (v_min + V_cap)
  set L0 := 2 * 3 ^ (d + 1)
  set g := folnerTripoleW12 b H M
  set Td := rawTruncIterW12 v_min V_cap p (b + 1) d g
  set Tu := rawTruncIterW12 v_min V_cap p 1 d unitSupportBase
  have hM_pos : 1 ≤ M := by omega
  have hKR_pos : 1 ≤ K_min + R := by omega
  have h3dH : 3 ^ d * H = (K_min + R) * L0 := by
    dsimp only [H, L0]; rw [pow_succ']; ring
  -- Index set I = range R × range (3^(1+d)) × [V_tot+1..2M] × Fin 3!
  set eSet : Finset ℕ := (Finset.range (2 * M - V_tot)).image (· + (V_tot + 1))
  set dom := ((Finset.range R ×ˢ Finset.range (3 ^ (1 + d))) ×ˢ eSet) ×ˢ (Finset.univ : Finset (Fin 3))
  let nOf : ℕ × ℕ → ℕ := fun kt => (K_min + kt.1) * L0 + (2 * kt.2 + 1)
  let emb : ((ℕ × ℕ) × ℕ) × Fin 3 → ZMod (3 ^ (b + 1 + d)) := fun q =>
    dyadicEmbW12 (b + 1 + d) (nOf q.1.1) q.1.2 +
      ((q.2.val * 3 ^ (b + d) : ℕ) : ZMod (3 ^ (b + 1 + d)))
  have hbound_d : (3 ^ d * H) * 2 ^ (2 * M) < 3 ^ (b + d) := by
    have h2le : 2 ^ (2 * M) ≤ 2 ^ (2 * M + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3p : 3 ^ (b + d) = 3 ^ b * 3 ^ d := pow_add 3 b d
    have h1 : H * 2 ^ (2 * M) < 3 ^ b := lt_of_le_of_lt (Nat.mul_le_mul_left H h2le) hbound
    rw [h3p, mul_comm (3 ^ d) H, mul_assoc, mul_comm (3 ^ b) (3 ^ d)]
    have h3pos : 0 < 3 ^ d := by positivity
    nlinarith
  have hmem_props : ∀ q ∈ dom,
      q.1.1.1 < R ∧ q.1.1.2 < 3 ^ (1 + d) ∧
      V_tot + 1 ≤ q.1.2 ∧ q.1.2 ≤ 2 * M ∧
      nOf q.1.1 % 2 = 1 ∧ (2 * 3 ^ d - 1) * 2 ^ q.1.2 < nOf q.1.1 ∧ nOf q.1.1 ≤ 3 ^ d * H := by
    intro ⟨⟨⟨k, t⟩, e⟩, c⟩ hq
    dsimp only [dom, eSet] at hq
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_range,
      Finset.mem_image] at hq
    rcases hq with ⟨⟨⟨hk, ht⟩, ⟨j, hj, rfl⟩⟩, _⟩
    rw [Finset.mem_range] at hj
    have he1 : V_tot + 1 ≤ j + (V_tot + 1) := by omega
    have he2 : j + (V_tot + 1) ≤ 2 * M := by omega
    have hn_odd : nOf (k, t) % 2 = 1 := by
      dsimp only [nOf, L0]
      rw [show (K_min + k) * (2 * 3 ^ (d + 1)) + (2 * t + 1) = 2 * ((K_min + k) * 3 ^ (d + 1) + t) + 1 by ring]
      omega
    have hn_gt : (2 * 3 ^ d - 1) * 2 ^ (j + (V_tot + 1)) < nOf (k, t) := by
      have h2le : 2 ^ (j + (V_tot + 1)) ≤ 2 ^ (2 * M) := Nat.pow_le_pow_right (by decide) he2
      have h1 : (2 * 3 ^ d - 1) * 2 ^ (j + (V_tot + 1)) ≤ (2 * 3 ^ d - 1) * 2 ^ (2 * M) :=
        Nat.mul_le_mul_left _ h2le
      have h2 : K_min * L0 ≤ (K_min + k) * L0 := Nat.mul_le_mul_right L0 (by omega)
      calc (2 * 3 ^ d - 1) * 2 ^ (j + (V_tot + 1))
          ≤ (2 * 3 ^ d - 1) * 2 ^ (2 * M) := h1
        _ < K_min * L0 := hKmin
        _ ≤ (K_min + k) * L0 := h2
        _ < nOf (k, t) := by dsimp only [nOf]; omega
    have hn_le : nOf (k, t) ≤ 3 ^ d * H := by
      rw [h3dH]
      dsimp only at hk ht
      have ht' : t < 3 ^ (d + 1) := by rwa [show 1 + d = d + 1 by omega] at ht
      have h2 : 2 * t + 1 ≤ L0 := by dsimp only [L0]; omega
      have h3 : K_min + k + 1 ≤ K_min + R := by omega
      have h4 : (K_min + k + 1) * L0 ≤ (K_min + R) * L0 := Nat.mul_le_mul_right L0 h3
      dsimp only [nOf]; nlinarith
    exact ⟨hk, ht, he1, he2, hn_odd, hn_gt, hn_le⟩
  have h3dvd_bd : 3 ^ (b + d) ∣ 3 ^ (b + 1 + d) := Nat.pow_dvd_pow 3 (by omega)
  have h2ibd := two_mul_inv2ModThreePow (b + d)
  have hinv_cast : ZMod.castHom h3dvd_bd (ZMod (3 ^ (b + d))) (inv2ModThreePow (b + 1 + d)) =
      inv2ModThreePow (b + d) := by
    have hc := congrArg (ZMod.castHom h3dvd_bd (ZMod (3 ^ (b + d)))) (two_mul_inv2ModThreePow (b + 1 + d))
    rw [map_mul, map_ofNat, map_one] at hc
    calc ZMod.castHom h3dvd_bd (ZMod (3 ^ (b + d))) (inv2ModThreePow (b + 1 + d))
        = (inv2ModThreePow (b + d) * 2) *
            ZMod.castHom h3dvd_bd (ZMod (3 ^ (b + d))) (inv2ModThreePow (b + 1 + d)) := by
            rw [mul_comm (inv2ModThreePow (b + d)) 2, h2ibd, one_mul]
      _ = inv2ModThreePow (b + d) *
            (2 * ZMod.castHom h3dvd_bd (ZMod (3 ^ (b + d))) (inv2ModThreePow (b + 1 + d))) := by ring
      _ = inv2ModThreePow (b + d) := by rw [hc, mul_one]
  have hinj : Set.InjOn emb (↑dom : Set _) := by
    intro q₁ h₁ q₂ h₂ hEq
    obtain ⟨hk₁, ht₁, _, he2₁, ho₁, _, hle₁⟩ := hmem_props q₁ (Finset.mem_coe.mp h₁)
    obtain ⟨hk₂, ht₂, _, he2₂, ho₂, _, hle₂⟩ := hmem_props q₂ (Finset.mem_coe.mp h₂)
    have hcast := congrArg (ZMod.castHom h3dvd_bd (ZMod (3 ^ (b + d)))) hEq
    dsimp only [emb, dyadicEmbW12] at hcast
    rw [map_add, map_mul, map_natCast, map_pow, hinv_cast, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      map_add, map_mul, map_natCast, map_pow, hinv_cast, map_natCast, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hcast
    obtain ⟨hn_eq, he_eq⟩ := dyadicEmb_inj_w12 (b + d) (3 ^ d * H) (2 * M) hbound_d
      hle₁ he2₁ ho₁ hle₂ he2₂ ho₂ hcast
    -- Recover k₁ = k₂ and t₁ = t₂ from nOf (k₁, t₁) = nOf (k₂, t₂)!
    have h1d : 1 + d = d + 1 := add_comm 1 d
    have hlt1 : 2 * q₁.1.1.2 + 1 < L0 := by dsimp only [L0]; rw [← h1d]; omega
    have hlt2 : 2 * q₂.1.1.2 + 1 < L0 := by dsimp only [L0]; rw [← h1d]; omega
    have hL0_pos : 0 < L0 := by dsimp only [L0]; positivity
    have hdiv1 : nOf q₁.1.1 / L0 = K_min + q₁.1.1.1 := by
      dsimp only [nOf]
      rw [mul_comm (K_min + q₁.1.1.1) L0, Nat.mul_add_div hL0_pos, Nat.div_eq_of_lt hlt1, add_zero]
    have hdiv2 : nOf q₂.1.1 / L0 = K_min + q₂.1.1.1 := by
      dsimp only [nOf]
      rw [mul_comm (K_min + q₂.1.1.1) L0, Nat.mul_add_div hL0_pos, Nat.div_eq_of_lt hlt2, add_zero]
    have hk_eq : q₁.1.1.1 = q₂.1.1.1 := by
      have := congrArg (· / L0) hn_eq; rw [hdiv1, hdiv2] at this; omega
    have ht_eq : q₁.1.1.2 = q₂.1.1.2 := by
      dsimp only [nOf] at hn_eq; rw [hk_eq] at hn_eq; omega
    have hq1_eq : q₁.1 = q₂.1 := Prod.ext (Prod.ext hk_eq ht_eq) he_eq
    have hc_eq : ((q₁.2.val * 3 ^ (b + d) : ℕ) : ZMod (3 ^ (b + 1 + d))) =
        ((q₂.2.val * 3 ^ (b + d) : ℕ) : ZMod (3 ^ (b + 1 + d))) := by
      dsimp only [emb] at hEq
      rw [hq1_eq] at hEq
      exact add_left_cancel hEq
    have h3p_bd : 3 ^ (b + 1 + d) = 3 * 3 ^ (b + d) := by
      rw [show b + 1 + d = (b + d) + 1 by omega, pow_succ']
    have hv := congrArg ZMod.val hc_eq
    have hc1 : q₁.2.val * 3 ^ (b + d) < 3 ^ (b + 1 + d) := by
      rw [h3p_bd]; exact Nat.mul_lt_mul_of_pos_right q₁.2.isLt (by positivity)
    have hc2 : q₂.2.val * 3 ^ (b + d) < 3 ^ (b + 1 + d) := by
      rw [h3p_bd]; exact Nat.mul_lt_mul_of_pos_right q₂.2.isLt (by positivity)
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hv
    have h3pos : 0 < 3 ^ (b + d) := by positivity
    exact Prod.ext hq1_eq (Fin.ext (Nat.eq_of_mul_eq_mul_right h3pos hv))
  -- Lower bound ∑_x (Td x)^2 by restricting to dom.image emb!
  have hsum_ge : ∑ q ∈ dom, (Td (emb q)) ^ 2 ≤ ∑ x : ZMod (3 ^ (b + 1 + d)), (Td x) ^ 2 := by
    rw [← Finset.sum_image (f := fun x => (Td x) ^ 2) hinj]
    exact Finset.sum_le_univ_sum_of_nonneg fun x => sq_nonneg (Td x)
  -- Evaluate ∑_{q ∈ dom} (Td (emb q))^2 EXACTLY!
  have heval_dom : ∑ q ∈ dom, (Td (emb q)) ^ 2 =
      (R : ℝ) * ((2 * M - V_tot : ℕ) : ℝ) * 54 * ∑ y : ZMod (3 ^ (1 + d)), (Tu y) ^ 2 := by
    have hpt : ∀ q ∈ dom, (Td (emb q)) ^ 2 =
        (tripoleWeightW12 q.2) ^ 2 * 9 * (Tu (dyadicEmbW12 (1 + d) (nOf q.1.1) q.1.2)) ^ 2 := by
      intro q hq
      obtain ⟨_, _, he1, he2, ho, hgt, hle⟩ := hmem_props q hq
      have heq := rawTruncIter_folner_interior_eq_w12 v_min V_cap b H M H (2 * M + 2) (p := p)
        hb le_rfl (by omega) hbound d (nOf q.1.1) q.1.2 q.2 he1 he2 ho hgt hle
      dsimp only [Td, g, emb]
      rw [heq, rawTruncIter_smul_w12]
      dsimp only [Tu]; ring
    rw [Finset.sum_congr rfl hpt]
    dsimp only [dom]
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    -- Innermost sum over c : Fin 3 gives 6!
    have hc_sum : ∀ (k t e : ℕ),
        ∑ c : Fin 3, (tripoleWeightW12 c) ^ 2 * 9 * (Tu (dyadicEmbW12 (1 + d) (nOf (k, t)) e)) ^ 2 =
        54 * (Tu (dyadicEmbW12 (1 + d) (nOf (k, t)) e)) ^ 2 := by
      intro k t e
      rw [Fin.sum_univ_three]; norm_num [tripoleWeightW12]; ring
    simp_rw [hc_sum]
    -- Pull e-sum inside? No, sum order is k -> t -> e, wait: Finset.sum_product gives:
    -- ∑ k ∈ range R, ∑ t ∈ range (3^(1+d)), ∑ e ∈ eSet, 54 * (Tu (dyadicEmbW12 (1+d) (nOf (k, t)) e))^2!
    -- Swap t and e sums!
    have hswap : ∀ k : ℕ,
        ∑ t ∈ Finset.range (3 ^ (1 + d)), ∑ e ∈ eSet, 54 * (Tu (dyadicEmbW12 (1 + d) (nOf (k, t)) e)) ^ 2 =
        ∑ e ∈ eSet, ∑ t ∈ Finset.range (3 ^ (1 + d)), 54 * (Tu (dyadicEmbW12 (1 + d) (nOf (k, t)) e)) ^ 2 :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    -- For each fixed k and e, t ↦ dyadicEmbW12 (1+d) (nOf (k, t)) e is a bijection range (3^(1+d)) → ZMod (3^(1+d))!
    have ht_sum : ∀ (k e : ℕ),
        ∑ t ∈ Finset.range (3 ^ (1 + d)), 54 * (Tu (dyadicEmbW12 (1 + d) (nOf (k, t)) e)) ^ 2 =
        54 * ∑ y : ZMod (3 ^ (1 + d)), (Tu y) ^ 2 := by
      intro k e
      rw [← Finset.mul_sum]
      congr 1
      -- First rewrite dyadicEmbW12 (1+d) (nOf (k, t)) e using L0 ≡ 0 (mod 3^(1+d))!
      have hmod : ∀ t : ℕ, dyadicEmbW12 (1 + d) (nOf (k, t)) e =
          (((2 * t + 1 : ℕ) : ZMod (3 ^ (1 + d))) * (inv2ModThreePow (1 + d)) ^ e) := by
        intro t; unfold dyadicEmbW12; dsimp only [nOf, L0]
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, show d + 1 = 1 + d by omega, ZMod.natCast_self,
          mul_zero, mul_zero, zero_add]
      simp_rw [hmod]
      -- Reindex range (3^(1+d)) as Finset.univ : Finset (ZMod (3^(1+d))) via val, then apply bijection y ↦ (2*y + 1) * inv2^e!
      have hcast_eq : ∑ t ∈ Finset.range (3 ^ (1 + d)),
            (Tu (((2 * t + 1 : ℕ) : ZMod (3 ^ (1 + d))) * (inv2ModThreePow (1 + d)) ^ e)) ^ 2 =
          ∑ z : ZMod (3 ^ (1 + d)),
            (Tu (((2 : ZMod (3 ^ (1 + d))) * z + 1) * (inv2ModThreePow (1 + d)) ^ e)) ^ 2 := by
        refine (Finset.sum_bij (fun (z : ZMod (3 ^ (1 + d))) _ => z.val)
          (fun z _ => Finset.mem_range.mpr z.val_lt)
          (fun z₁ _ z₂ _ h => ZMod.val_injective _ h)
          (fun t ht => ⟨(t : ZMod (3 ^ (1 + d))), Finset.mem_univ _, by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ht)]⟩)
          (fun z _ => by push_cast; rw [ZMod.natCast_zmod_val])).symm
      rw [hcast_eq]
      let φ : ZMod (3 ^ (1 + d)) → ZMod (3 ^ (1 + d)) :=
        fun z => ((2 : ZMod (3 ^ (1 + d))) * z + 1) * (inv2ModThreePow (1 + d)) ^ e
      have hφ_bij : Function.Bijective φ := by
        have h2i := two_mul_inv2ModThreePow (1 + d)
        let ψ : ZMod (3 ^ (1 + d)) → ZMod (3 ^ (1 + d)) :=
          fun w => (w * (2 : ZMod (3 ^ (1 + d))) ^ e - 1) * inv2ModThreePow (1 + d)
        refine Function.bijective_iff_has_inverse.mpr ⟨ψ, ?_, ?_⟩
        · intro z; dsimp only [φ, ψ]
          calc ((2 * z + 1) * (inv2ModThreePow (1 + d)) ^ e * 2 ^ e - 1) * inv2ModThreePow (1 + d)
              = ((2 * z + 1) * (2 * inv2ModThreePow (1 + d)) ^ e - 1) * inv2ModThreePow (1 + d) := by
                  rw [mul_pow]; ring
            _ = (2 * inv2ModThreePow (1 + d)) * z := by
                  conv_lhs => rw [h2i, one_pow, mul_one]
                  ring
            _ = z := by rw [h2i, one_mul]
        · intro w; dsimp only [φ, ψ]
          calc (2 * ((w * 2 ^ e - 1) * inv2ModThreePow (1 + d)) + 1) * (inv2ModThreePow (1 + d)) ^ e
              = ((2 * inv2ModThreePow (1 + d)) * (w * 2 ^ e - 1) + 1) * (inv2ModThreePow (1 + d)) ^ e := by ring
            _ = (w * 2 ^ e) * (inv2ModThreePow (1 + d)) ^ e := by rw [h2i, one_mul]; ring
            _ = w * (2 * inv2ModThreePow (1 + d)) ^ e := by rw [mul_pow]; ring
            _ = w := by rw [h2i, one_pow, mul_one]
      exact Fintype.sum_bijective φ hφ_bij _ (fun y => (Tu y) ^ 2) (fun _ => rfl)
    simp_rw [ht_sum]
    rw [Finset.sum_const, Finset.sum_const, Finset.card_range]
    have heCard : eSet.card = 2 * M - V_tot := by
      dsimp only [eSet]
      rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
    rw [heCard, nsmul_eq_mul, nsmul_eq_mul]
    ring
  -- Now compare norm2SqThreePow (b + 1 + d) Td with the LHS!
  have hnorm_g : norm2SqThreePow (b + 1) g =
      ((3 ^ (b + 1) : ℕ) : ℝ) * (24 * ((K_min + R : ℕ) : ℝ) * (M : ℝ)) := by
    have h1 := (folnerTripole_eval_and_shell_w12 b H M H (2 * M + 2) hb le_rfl (by omega) hbound).2.2
    have hcard : (folnerIdxW12 H M).card = 4 * (K_min + R) * M := folnerIdx_card_w12 (K_min + R) M
    dsimp only [g]; rw [h1, hcard]; push_cast; ring
  have hnorm_Td : ((3 ^ (b + 1 + d) : ℕ) : ℝ) * ((R : ℝ) * ((2 * M - V_tot : ℕ) : ℝ) * 54 *
      ∑ y : ZMod (3 ^ (1 + d)), (Tu y) ^ 2) ≤ norm2SqThreePow (b + 1 + d) Td := by
    unfold norm2SqThreePow
    rw [← heval_dom]
    exact mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hnorm_Tu : norm2SqThreePow (1 + d) Tu = ((3 ^ (1 + d) : ℕ) : ℝ) * ∑ y : ZMod (3 ^ (1 + d)), (Tu y) ^ 2 := rfl
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hKR_ne : ((K_min + R : ℕ) : ℝ) ≠ 0 := by positivity
  have h3pow_eq : ((3 ^ (b + 1 + d) : ℕ) : ℝ) = ((3 ^ b : ℕ) : ℝ) * ((3 ^ (1 + d) : ℕ) : ℝ) := by
    rw [show b + 1 + d = b + (1 + d) by omega, pow_add]; push_cast; rfl
  have h3b1_eq : ((3 ^ (b + 1) : ℕ) : ℝ) = ((3 ^ b : ℕ) : ℝ) * 3 := by
    rw [pow_succ]; push_cast; rfl
  have hlhs_eq :
      ((2 * M - V_tot : ℕ) : ℝ) / (2 * M : ℝ) * ((R : ℝ) / ((K_min + R : ℕ) : ℝ)) *
        ((3 / 2 : ℝ) * norm2SqThreePow (1 + d) Tu) * norm2SqThreePow (b + 1) g =
      ((3 ^ (b + 1 + d) : ℕ) : ℝ) * ((R : ℝ) * ((2 * M - V_tot : ℕ) : ℝ) * 54 *
        ∑ y : ZMod (3 ^ (1 + d)), (Tu y) ^ 2) := by
    rw [hnorm_Tu, hnorm_g, h3pow_eq, h3b1_eq]
    field_simp [hM_ne, hKR_ne]
    ring
  rw [hlhs_eq]
  exact hnorm_Td

/-- **GRAND AMENABILITY BARRIER #17 (`[JO1A]`, ALL `v_min : ℕ`, ALL `p ∈ (0, 1)`, ALL `d ≥ 1`)**:
No finite-step (`d`-step) pure-shell `L²` contraction — even with an arbitrarily large `×4`-Dirichlet
energy penalty — can EVER hold on `ZMod (3^(b+1))`!
Specifically, for EVERY `v_min : ℕ`, EVERY `p ∈ (0, 1)`, EVERY step count `d ≥ 1`, and EVERY `ε > 0`,
there exist a resolution `b ≥ 1` and a nonzero zero-support pure-shell test function
`g : ZMod (3^(b+1)) → ℝ` (`IsZeroSupportPureShell b g`) simultaneously satisfying:
1. **Arbitrarily small `×4`-Dirichlet energy**: `Dir_4(g) ≤ ε · ‖g‖_2^2`, AND
2. **Exact `L²` amplification up to `(3 / 2) E[(P_p^d 1_{3 ∤ u})^2] - ε`**:
   `((3 / 2) E[(P_p^d 1_{3 ∤ u})^2] - ε) · ‖g‖_2^2 ≤ ‖P_p^d g‖_2^2`!
In particular, since `(3 / 2) E[(P_p^d 1_{3 ∤ u})^2] ≥ 1 + p^2 / (2 - p)^2 > 1` for EVERY `d ≥ 1`,
`sup_{g ∈ Shell_b, Dir_4(g)/‖g‖_2^2 ≤ ε} ‖P_p^d g‖_2^2 / ‖g‖_2^2 ≥ (3 / 2) E[(P_p^d 1_{3 ∤ u})^2] > 1`! -/
theorem grand_amenability_barrier_seventeen (v_min d : ℕ) (hd : 1 ≤ d) {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε : 0 < ε) :
    ∃ (b : ℕ) (g : ZMod (3 ^ (b + 1)) → ℝ),
      1 ≤ b ∧
      IsZeroSupportPureShell b g ∧
      0 < norm2SqThreePow (b + 1) g ∧
      dirichlet4Energy (b + 1) g ≤ ε * norm2SqThreePow (b + 1) g ∧
      ((3 / 2 : ℝ) * norm2SqThreePow (1 + d) (vMinMarkovIter v_min p 1 d unitSupportBase) - ε) *
        norm2SqThreePow (b + 1) g ≤
      norm2SqThreePow (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g) := by
  set S : ℝ := (Real.sqrt 3) ^ d
  have hS_pos : 0 < S := by positivity
  have hS_ge1 : 1 ≤ S := one_le_pow₀ (by
    have : (1 : ℝ) ≤ 3 := by norm_num
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_one] at this)
  have hunit_norm : norm2W12 1 unitSupportBase ≤ 1 := by
    have hsq : norm2SqThreePow 1 unitSupportBase ≤ 1 := by
      unfold norm2SqThreePow
      have h3 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
      rw [h3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
        show (1 : ZMod 3) ≠ 2 by decide, or_self, not_false_eq_true]
      unfold unitSupportBase
      simp only [↓reduceIte, show (1 : ZMod (3 ^ 1)) ≠ 0 by decide, show (2 : ZMod (3 ^ 1)) ≠ 0 by decide]
      norm_num
    unfold norm2W12
    calc Real.sqrt (norm2SqThreePow 1 unitSupportBase) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
      _ = 1 := Real.sqrt_one
  -- Step 1: Choose V_cap so that 5 * d * S^2 * (1 - p)^V_cap ≤ ε / 2!
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hdenom_pos : 0 < 10 * (d : ℝ) * S ^ 2 + 1 := by positivity
  obtain ⟨V_cap, hV_cap⟩ := exists_pow_lt_of_lt_one (div_pos hε hdenom_pos) hr1
  set δ_V : ℝ := (d : ℝ) * S * (1 - p) ^ V_cap
  have hδ_nonneg : 0 ≤ δ_V := by positivity
  have h5Sδ : 5 * S * δ_V ≤ ε / 2 := by
    have h1 : (1 - p) ^ V_cap * (10 * (d : ℝ) * S ^ 2 + 1) < ε := (lt_div_iff₀ hdenom_pos).mp hV_cap
    have h2 : 10 * S * δ_V ≤ (1 - p) ^ V_cap * (10 * (d : ℝ) * S ^ 2 + 1) := by
      dsimp only [δ_V]
      have hnonneg : 0 ≤ (1 - p) ^ V_cap := by positivity
      nlinarith
    linarith
  -- Step 2: Choose M ≥ 1 with 2 * M > V_tot, 2 / M ≤ ε, and (V_tot / (2 * M)) * (3 / 2 * S^2) ≤ ε / 4!
  set V_tot : ℕ := d * (v_min + V_cap)
  obtain ⟨M0, hM0⟩ := exists_nat_gt (max (2 / ε) (max ((V_tot : ℝ) + 1) (3 * (V_tot : ℝ) * S ^ 2 / ε)))
  set M : ℕ := M0 + 1
  have hM_pos : 1 ≤ M := by omega
  have hM_gt_V : V_tot < 2 * M := by
    have h1 : (V_tot : ℝ) + 1 < (M0 : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hM0
    have h2 : (V_tot : ℝ) < (M : ℝ) := by dsimp only [M]; push_cast; linarith
    have h3 : V_tot < M := by exact_mod_cast h2
    omega
  have h2M_eps : 2 / (M : ℝ) ≤ ε := by
    have h1 : 2 / ε < (M : ℝ) := by
      have : 2 / ε < (M0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM0
      dsimp only [M]; push_cast; linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ))]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hVtot_bound : ((V_tot : ℝ) / (2 * M : ℝ)) * ((3 / 2 : ℝ) * S ^ 2) ≤ ε / 4 := by
    have h1 : 3 * (V_tot : ℝ) * S ^ 2 / ε < (M : ℝ) := by
      have : 3 * (V_tot : ℝ) * S ^ 2 / ε < (M0 : ℝ) :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hM0
      dsimp only [M]; push_cast; linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    have hMpos_r : (0 : ℝ) < (M : ℝ) := by positivity
    rw [show (V_tot : ℝ) / (2 * (M : ℝ)) * (3 / 2 * S ^ 2) = (3 * (V_tot : ℝ) * S ^ 2) / (4 * (M : ℝ)) by ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (M : ℝ))]
    linarith
  -- Step 3: Choose K_min and R ≥ 1 so that (K_min / (K_min + R)) * (3 / 2 * S^2) ≤ ε / 4!
  obtain ⟨K_min, hKmin⟩ : ∃ K_min : ℕ, (2 * 3 ^ d - 1) * 2 ^ (2 * M) < K_min * (2 * 3 ^ (d + 1)) := by
    refine ⟨(2 * 3 ^ d - 1) * 2 ^ (2 * M) + 1, ?_⟩
    have hL : 1 ≤ 2 * 3 ^ (d + 1) := by have := Nat.one_le_pow (d + 1) 3 (by decide); omega
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ hL)
  obtain ⟨R0, hR0⟩ := exists_nat_gt (6 * (K_min : ℝ) * S ^ 2 / ε)
  obtain ⟨R, hR_pos, hR_gt⟩ : ∃ R : ℕ, 1 ≤ R ∧ 6 * (K_min : ℝ) * S ^ 2 / ε < (R : ℝ) :=
    ⟨R0 + 1, by omega, by push_cast; linarith⟩
  have hKR_bound : ((K_min : ℝ) / ((K_min + R : ℕ) : ℝ)) * ((3 / 2 : ℝ) * S ^ 2) ≤ ε / 4 := by
    have h2 := (div_lt_iff₀ hε).mp hR_gt
    have hKR_pos : (0 : ℝ) < ((K_min + R : ℕ) : ℝ) := by positivity
    rw [show (K_min : ℝ) / ((K_min + R : ℕ) : ℝ) * (3 / 2 * S ^ 2) =
        (3 * (K_min : ℝ) * S ^ 2) / (2 * ((K_min + R : ℕ) : ℝ)) by ring,
      div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((K_min + R : ℕ) : ℝ))]
    have hR_le : (R : ℝ) ≤ ((K_min + R : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  -- Step 4: Set H = 6 * (K_min + R) and opaque b ≥ 1 with H * 2^(2 * M + 2) < 3 ^ b!
  set H : ℕ := 6 * (K_min + R)
  obtain ⟨b, hb, hbound⟩ : ∃ b : ℕ, 1 ≤ b ∧ H * 2 ^ (2 * M + 2) < 3 ^ b := by
    refine ⟨H * 2 ^ (2 * M + 2) + 1, by omega, ?_⟩
    have h1 := Nat.lt_pow_self (n := H * 2 ^ (2 * M + 2) + 1) (by decide : 1 < 3)
    omega
  set g : ZMod (3 ^ (b + 1)) → ℝ := folnerTripoleW12 b H M
  have hshell_info := folnerTripole_eval_and_shell_w12 b H M H (2 * M + 2) hb le_rfl (by omega) hbound
  have hg_pos : 0 < norm2SqThreePow (b + 1) g := by
    dsimp only [g]; rw [hshell_info.2.2, folnerIdx_card_w12 (K_min + R) M]
    have hKR1 : 1 ≤ K_min + R := by omega
    positivity
  have hdir_le : dirichlet4Energy (b + 1) g ≤ ε * norm2SqThreePow (b + 1) g := by
    have h1 := folnerTripole_dirichlet4_exact_w12 b H M H (2 * M + 2) hb hM_pos le_rfl (by omega) hbound
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2M_eps hg_pos.le)
  -- Step 5: Assemble the L² amplification lower bound via rawTruncIter + norm2_iter_trunc_error_w12!
  set C : ℝ := (3 / 2 : ℝ) * norm2SqThreePow (1 + d) (vMinMarkovIter v_min p 1 d unitSupportBase)
  set C_V : ℝ := (3 / 2 : ℝ) * norm2SqThreePow (1 + d) (rawTruncIterW12 v_min V_cap p 1 d unitSupportBase)
  have herr_u := norm2_iter_trunc_error_w12 v_min V_cap 1 d hp0 hp1 unitSupportBase
  have herr_g := norm2_iter_trunc_error_w12 v_min V_cap (b + 1) d hp0 hp1 g
  have hnorm2_sq : ∀ (k : ℕ) (f : ZMod (3 ^ k) → ℝ), (norm2W12 k f) ^ 2 = norm2SqThreePow k f := by
    intro k f; unfold norm2W12
    exact Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hC_sub_CV : C - C_V ≤ 3 * S * δ_V := by
    set a := norm2W12 (1 + d) (vMinMarkovIter v_min p 1 d unitSupportBase)
    set c := norm2W12 (1 + d) (rawTruncIterW12 v_min V_cap p 1 d unitSupportBase)
    have hS_unit : S * norm2W12 1 unitSupportBase ≤ S := by
      have := mul_le_mul_of_nonneg_left hunit_norm hS_pos.le; linarith
    have ha_le : a ≤ S := le_trans herr_u.1 hS_unit
    have hc_le : c ≤ S := le_trans herr_u.2.1 hS_unit
    have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
    have htri : a - c ≤ δ_V := by
      have hdecomp : vMinMarkovIter v_min p 1 d unitSupportBase =
          fun x => rawTruncIterW12 v_min V_cap p 1 d unitSupportBase x +
            (vMinMarkovIter v_min p 1 d unitSupportBase x - rawTruncIterW12 v_min V_cap p 1 d unitSupportBase x) := by
        funext x; ring
      have hle := norm2_add_le_w12 (1 + d)
        (rawTruncIterW12 v_min V_cap p 1 d unitSupportBase)
        (fun x => vMinMarkovIter v_min p 1 d unitSupportBase x - rawTruncIterW12 v_min V_cap p 1 d unitSupportBase x)
      rw [← hdecomp] at hle
      have hδ_unit : δ_V * norm2W12 1 unitSupportBase ≤ δ_V := by
        have := mul_le_mul_of_nonneg_left hunit_norm hδ_nonneg; linarith
      have hdiff_le : norm2W12 (1 + d)
          (fun x => vMinMarkovIter v_min p 1 d unitSupportBase x - rawTruncIterW12 v_min V_cap p 1 d unitSupportBase x) ≤ δ_V :=
        le_trans herr_u.2.2 hδ_unit
      linarith
    have hsq_diff : a ^ 2 - c ^ 2 ≤ 2 * S * δ_V := by
      have hfac : a ^ 2 - c ^ 2 = (a + c) * (a - c) := by ring
      rw [hfac]
      by_cases hsign : 0 ≤ a - c
      · exact mul_le_mul (by linarith) htri hsign (by linarith)
      · have hneg : (a + c) * (a - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        exact le_trans hneg (by positivity)
    dsimp only [C, C_V]
    rw [← hnorm2_sq (1 + d) (vMinMarkovIter v_min p 1 d unitSupportBase),
      ← hnorm2_sq (1 + d) (rawTruncIterW12 v_min V_cap p 1 d unitSupportBase)]
    linarith
  have hCV_nonneg : 0 ≤ C_V := by
    dsimp only [C_V]; rw [← hnorm2_sq]; positivity
  have hCV_le : C_V ≤ (3 / 2 : ℝ) * S ^ 2 := by
    dsimp only [C_V]; rw [← hnorm2_sq]
    have hS_unit : S * norm2W12 1 unitSupportBase ≤ S := by
      have := mul_le_mul_of_nonneg_left hunit_norm hS_pos.le; linarith
    have hc_le : norm2W12 (1 + d) (rawTruncIterW12 v_min V_cap p 1 d unitSupportBase) ≤ S :=
      le_trans herr_u.2.1 hS_unit
    have hsq : (norm2W12 (1 + d) (rawTruncIterW12 v_min V_cap p 1 d unitSupportBase)) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hc_le 2
    linarith
  have htrunc_to_full :
      norm2SqThreePow (b + 1 + d) (rawTruncIterW12 v_min V_cap p (b + 1) d g) -
        norm2SqThreePow (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g) ≤
      2 * S * δ_V * norm2SqThreePow (b + 1) g := by
    set a := norm2W12 (b + 1 + d) (rawTruncIterW12 v_min V_cap p (b + 1) d g)
    set c := norm2W12 (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g)
    set ng := norm2W12 (b + 1) g
    have ha_le : a ≤ S * ng := herr_g.2.1
    have hc_le : c ≤ S * ng := herr_g.1
    have ha_nonneg : 0 ≤ a := Real.sqrt_nonneg _
    have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
    have hng_nonneg : 0 ≤ ng := Real.sqrt_nonneg _
    have hneg_norm : norm2W12 (b + 1 + d)
        (fun x => rawTruncIterW12 v_min V_cap p (b + 1) d g x - vMinMarkovIter v_min p (b + 1) d g x) =
        norm2W12 (b + 1 + d)
        (fun x => vMinMarkovIter v_min p (b + 1) d g x - rawTruncIterW12 v_min V_cap p (b + 1) d g x) := by
      unfold norm2W12 norm2SqThreePow; congr 2; refine Finset.sum_congr rfl fun x _ => by ring
    have htri : a - c ≤ δ_V * ng := by
      have hdecomp : rawTruncIterW12 v_min V_cap p (b + 1) d g =
          fun x => vMinMarkovIter v_min p (b + 1) d g x +
            (rawTruncIterW12 v_min V_cap p (b + 1) d g x - vMinMarkovIter v_min p (b + 1) d g x) := by
        funext x; ring
      have hle := norm2_add_le_w12 (b + 1 + d)
        (vMinMarkovIter v_min p (b + 1) d g)
        (fun x => rawTruncIterW12 v_min V_cap p (b + 1) d g x - vMinMarkovIter v_min p (b + 1) d g x)
      rw [← hdecomp, hneg_norm] at hle
      have hdiff_le := herr_g.2.2
      dsimp only [δ_V]; linarith
    have hsq_diff : a ^ 2 - c ^ 2 ≤ 2 * S * δ_V * ng ^ 2 := by
      have hfac : a ^ 2 - c ^ 2 = (a + c) * (a - c) := by ring
      rw [hfac]
      by_cases hsign : 0 ≤ a - c
      · calc (a + c) * (a - c) ≤ (2 * S * ng) * (δ_V * ng) :=
              mul_le_mul (by linarith) htri hsign (by positivity)
          _ = 2 * S * δ_V * ng ^ 2 := by ring
      · have hneg : (a + c) * (a - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        exact le_trans hneg (by positivity)
    rw [← hnorm2_sq (b + 1 + d) (rawTruncIterW12 v_min V_cap p (b + 1) d g),
      ← hnorm2_sq (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g),
      ← hnorm2_sq (b + 1) g]
    exact hsq_diff
  have hfolner_lb := rawTruncIter_folner_norm_lb_w12 v_min V_cap b d K_min R M (p := p)
    hb hM_gt_V hR_pos hKmin hbound
  -- Compare the Følner interior factor ((2M - V_tot)/(2M)) * (R/(K_min + R)) * C_V ≥ C_V - ε/2!
  have hratio_lb : C_V - ε / 2 ≤
      ((2 * M - V_tot : ℕ) : ℝ) / (2 * M : ℝ) * ((R : ℝ) / ((K_min + R : ℕ) : ℝ)) * C_V := by
    have h1 : ((2 * M - V_tot : ℕ) : ℝ) / (2 * M : ℝ) = 1 - (V_tot : ℝ) / (2 * M : ℝ) := by
      rw [Nat.cast_sub hM_gt_V.le]
      have hM_ne : (2 * (M : ℝ)) ≠ 0 := by positivity
      field_simp [hM_ne]; push_cast; ring
    have h2 : (R : ℝ) / ((K_min + R : ℕ) : ℝ) = 1 - (K_min : ℝ) / ((K_min + R : ℕ) : ℝ) := by
      have hKR_ne : ((K_min + R : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hKR_ne]; push_cast; ring
    rw [h1, h2]
    have hprod_ge : 1 - (V_tot : ℝ) / (2 * M : ℝ) - (K_min : ℝ) / ((K_min + R : ℕ) : ℝ) ≤
        (1 - (V_tot : ℝ) / (2 * M : ℝ)) * (1 - (K_min : ℝ) / ((K_min + R : ℕ) : ℝ)) := by
      have hnonneg : 0 ≤ ((V_tot : ℝ) / (2 * M : ℝ)) * ((K_min : ℝ) / ((K_min + R : ℕ) : ℝ)) := by positivity
      nlinarith
    have hterm1 : ((V_tot : ℝ) / (2 * M : ℝ)) * C_V ≤ ε / 4 :=
      le_trans (mul_le_mul_of_nonneg_left hCV_le (by positivity)) hVtot_bound
    have hterm2 : ((K_min : ℝ) / ((K_min + R : ℕ) : ℝ)) * C_V ≤ ε / 4 :=
      le_trans (mul_le_mul_of_nonneg_left hCV_le (by positivity)) hKR_bound
    calc C_V - ε / 2
        ≤ (1 - (V_tot : ℝ) / (2 * M : ℝ) - (K_min : ℝ) / ((K_min + R : ℕ) : ℝ)) * C_V := by linarith
      _ ≤ (1 - (V_tot : ℝ) / (2 * M : ℝ)) * (1 - (K_min : ℝ) / ((K_min + R : ℕ) : ℝ)) * C_V :=
          mul_le_mul_of_nonneg_right hprod_ge hCV_nonneg
  have hfinal_lb : (C - ε) * norm2SqThreePow (b + 1) g ≤
      norm2SqThreePow (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g) := by
    have hcoeff : C - ε ≤
        ((2 * M - V_tot : ℕ) : ℝ) / (2 * M : ℝ) * ((R : ℝ) / ((K_min + R : ℕ) : ℝ)) * C_V - 2 * S * δ_V := by
      linarith
    have hfolner_lb' : ((2 * M - V_tot : ℕ) : ℝ) / (2 * M : ℝ) * ((R : ℝ) / ((K_min + R : ℕ) : ℝ)) * C_V *
        norm2SqThreePow (b + 1) g ≤
        norm2SqThreePow (b + 1 + d) (rawTruncIterW12 v_min V_cap p (b + 1) d g) := hfolner_lb
    calc (C - ε) * norm2SqThreePow (b + 1) g
        ≤ (((2 * M - V_tot : ℕ) : ℝ) / (2 * M : ℝ) * ((R : ℝ) / ((K_min + R : ℕ) : ℝ)) * C_V -
            2 * S * δ_V) * norm2SqThreePow (b + 1) g :=
          mul_le_mul_of_nonneg_right hcoeff hg_pos.le
      _ = ((2 * M - V_tot : ℕ) : ℝ) / (2 * M : ℝ) * ((R : ℝ) / ((K_min + R : ℕ) : ℝ)) * C_V *
            norm2SqThreePow (b + 1) g - 2 * S * δ_V * norm2SqThreePow (b + 1) g := by ring
      _ ≤ norm2SqThreePow (b + 1 + d) (rawTruncIterW12 v_min V_cap p (b + 1) d g) -
            2 * S * δ_V * norm2SqThreePow (b + 1) g := by linarith [hfolner_lb']
      _ ≤ norm2SqThreePow (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g) := by linarith [htrunc_to_full]
  exact ⟨b, g, hb, hshell_info.1, hg_pos, hdir_le, hfinal_lb⟩

/-- **NO PENALIZED PURE-SHELL CONTRACTION COROLLARY (`[JO1A]`, ALL `v_min`, ALL `p ∈ (0, 1)`, ALL `d ≥ 1`, ALL `μ ≥ 0`)**:
For EVERY penalty weight `μ ≥ 0` on the `×4`-Dirichlet energy `Dir_4(g)`, EVERY `d ≥ 1`, and EVERY `p ∈ (0, 1)`,
there exist `b ≥ 1` and a nonzero zero-support pure-shell test function `g` with
`‖g‖_2^2 < ‖P_p^d g‖_2^2 - μ · Dir_4(g)` (strictly exceeding `1`, defeating ANY finite-step pure-shell
Dirichlet-penalized `L²` contraction)! -/
theorem grand_amenability_barrier_seventeen_no_penalized_contraction
    (v_min d : ℕ) (hd : 1 ≤ d) {p μ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hμ : 0 ≤ μ) :
    ∃ (b : ℕ) (g : ZMod (3 ^ (b + 1)) → ℝ),
      1 ≤ b ∧
      IsZeroSupportPureShell b g ∧
      0 < norm2SqThreePow (b + 1) g ∧
      norm2SqThreePow (b + 1) g <
        norm2SqThreePow (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g) -
          μ * dirichlet4Energy (b + 1) g := by
  have hgap := (barrier_fifteen_and_sixteen_exact_constants).2.2.2.2 v_min hp0 hp1 d hd
  set C : ℝ := (3 / 2 : ℝ) * norm2SqThreePow (1 + d) (vMinMarkovIter v_min p 1 d unitSupportBase)
  have hC_gt1 : 1 < C := lt_of_lt_of_le hgap.1 (le_trans hgap.2.1.le (le_trans hgap.2.2.1 hgap.2.2.2))
  set ε : ℝ := (C - 1) / (2 * (μ + 1))
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  obtain ⟨b, g, hb, hsh, hg_pos, hdir, hamp⟩ :=
    grand_amenability_barrier_seventeen v_min d hd hp0 hp1 hε_pos
  refine ⟨b, g, hb, hsh, hg_pos, ?_⟩
  have hμ_dir : μ * dirichlet4Energy (b + 1) g ≤ μ * ε * norm2SqThreePow (b + 1) g := by
    calc μ * dirichlet4Energy (b + 1) g ≤ μ * (ε * norm2SqThreePow (b + 1) g) :=
          mul_le_mul_of_nonneg_left hdir hμ
      _ = μ * ε * norm2SqThreePow (b + 1) g := by ring
  have hstrict : 1 < C - (μ + 1) * ε := by
    dsimp only [ε]
    have hμ1 : (μ + 1 : ℝ) ≠ 0 := by linarith
    have heq : (μ + 1) * ((C - 1) / (2 * (μ + 1))) = (C - 1) / 2 := by field_simp [hμ1]
    rw [heq]; linarith
  have hlt : norm2SqThreePow (b + 1) g < (C - (μ + 1) * ε) * norm2SqThreePow (b + 1) g := by
    nlinarith
  have hbound : (C - (μ + 1) * ε) * norm2SqThreePow (b + 1) g ≤
      norm2SqThreePow (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g) -
        μ * dirichlet4Energy (b + 1) g := by
    have hamp' : (C - ε) * norm2SqThreePow (b + 1) g ≤
        norm2SqThreePow (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g) := hamp
    have hlin : (C - (μ + 1) * ε) * norm2SqThreePow (b + 1) g =
        (C - ε) * norm2SqThreePow (b + 1) g - μ * ε * norm2SqThreePow (b + 1) g := by ring
    linarith
  exact lt_of_lt_of_le hlt hbound


-- ============================================================================
-- §3. `[JN1C]` + `[JO1B]` + `[JP1A]` + `[JQ1]` EXACT SHARP `L^q = 2` CRITICALITY,
--     UNIQUE-`3x+1` `L^q` WINDOW, `L^∞` `p = 1 / 3` PHASE TRANSITION, &
--     RIGOROUS `SHIFT` `L^q` BLOWUP STRICTLY BELOW `q = 2`
-- ============================================================================

/-- Probability-density `L^q` moment `E[h_N^q] = 3^{-N} ∑_{x ∈ ZMod (3^N)} (3^N μ_N(x))^q`
(specializing at `q = 2` to `vMinSyrL2P v_min p N`). -/
noncomputable def vMinSyrLqP (v_min : ℕ) (p q : ℝ) (N : ℕ) : ℝ :=
  ((3 ^ N : ℕ) : ℝ)⁻¹ *
    ∑ x : ZMod (3 ^ N), (((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N x) ^ q

/-- Exact `1`-step superadditivity growth factor `Λ_q(m, p) = m^{q - 1} p^q / (1 - (1 - p)^q)`. -/
noncomputable def lqCriticalLambda (m p q : ℝ) : ℝ :=
  m ^ (q - 1) * p ^ q / (1 - (1 - p) ^ q)

/-- Explicit zero-choice nilpotent-series fixed point `x^*_N = (2^{v_min} - 3)^{-1} ∈ ZMod (3^N)`:
`x^*_N = (2^{-1})^{v_min} ∑_{k < N} (3 · (2^{-1})^{v_min})^k`. -/
def fixedPointUnitThreePow (v_min N : ℕ) : ZMod (3 ^ N) :=
  (inv2ModThreePow N) ^ v_min * ∑ k ∈ Finset.range N, ((3 : ZMod (3 ^ N)) * (inv2ModThreePow N) ^ v_min) ^ k

private theorem fixedPointUnitThreePow_mul_eq_one_w12 (v_min N : ℕ) :
    ((2 : ZMod (3 ^ N)) ^ v_min - 3) * fixedPointUnitThreePow v_min N = 1 := by
  unfold fixedPointUnitThreePow
  have h2i : (2 : ZMod (3 ^ N)) ^ v_min * (inv2ModThreePow N) ^ v_min = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  set a : ZMod (3 ^ N) := 3 * (inv2ModThreePow N) ^ v_min
  have hfac : ((2 : ZMod (3 ^ N)) ^ v_min - 3) * (inv2ModThreePow N) ^ v_min = 1 - a := by
    rw [sub_mul, h2i]
  rw [← mul_assoc, hfac]
  have hgeom : (1 - a) * ∑ k ∈ Finset.range N, a ^ k = 1 - a ^ N := by
    have h := geom_sum_mul_neg a N
    rw [mul_comm] at h; exact h
  rw [hgeom]
  have haN : a ^ N = 0 := by
    dsimp only [a]; rw [mul_pow]
    have h3N : (3 : ZMod (3 ^ N)) ^ N = 0 := by
      rw [show (3 : ZMod (3 ^ N)) ^ N = ((3 ^ N : ℕ) : ZMod (3 ^ N)) by push_cast; rfl]
      exact ZMod.natCast_self (3 ^ N)
    rw [h3N, zero_mul]
  rw [haN, sub_zero]

private theorem exists_pow_gt_of_one_lt_w12 {a : ℝ} (ha : 1 < a) (B : ℝ) :
    ∃ N : ℕ, B < a ^ N := by
  have hpos : 0 < a - 1 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((max B 0) / (a - 1))
  refine ⟨N, ?_⟩
  have hbern : 1 + (N : ℝ) * (a - 1) ≤ a ^ N := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ a - 1) N
    rwa [add_sub_cancel] at h
  have hmul := (div_lt_iff₀ hpos).mp hN
  have hB : B ≤ max B 0 := le_max_left B 0
  linarith

private theorem fixedPointUnitThreePow_step_w12 (v_min N : ℕ) :
    (((2 : ZMod (3 ^ (N + 1))) ^ v_min * fixedPointUnitThreePow v_min (N + 1)).val % 3 = 1) ∧
    (((((2 : ZMod (3 ^ (N + 1))) ^ v_min * fixedPointUnitThreePow v_min (N + 1)).val / 3 : ℕ) : ZMod (3 ^ N)) =
      fixedPointUnitThreePow v_min N) := by
  set x := fixedPointUnitThreePow v_min (N + 1)
  set y := (2 : ZMod (3 ^ (N + 1))) ^ v_min * x
  have hmul : ((2 : ZMod (3 ^ (N + 1))) ^ v_min - 3) * x = 1 :=
    fixedPointUnitThreePow_mul_eq_one_w12 v_min (N + 1)
  have hy_eq : y = 3 * x + 1 := by
    dsimp only [y]; linear_combination hmul
  have h3p : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N
  have h3dvd : 3 ^ N ∣ 3 ^ (N + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ N)
  have h3dvd3 : 3 ∣ 3 ^ (N + 1) := by rw [h3p]; exact dvd_mul_right 3 _
  -- Show x projects to fixedPointUnitThreePow v_min N under castHom!
  have hcast_x : ZMod.castHom h3dvd (ZMod (3 ^ N)) x = fixedPointUnitThreePow v_min N := by
    have hc := congrArg (ZMod.castHom h3dvd (ZMod (3 ^ N))) hmul
    rw [map_mul, map_sub, map_pow, map_ofNat, map_ofNat, map_one] at hc
    have hmulN := fixedPointUnitThreePow_mul_eq_one_w12 v_min N
    calc ZMod.castHom h3dvd (ZMod (3 ^ N)) x
        = (fixedPointUnitThreePow v_min N * ((2 : ZMod (3 ^ N)) ^ v_min - 3)) *
            ZMod.castHom h3dvd (ZMod (3 ^ N)) x := by
              rw [mul_comm (fixedPointUnitThreePow v_min N) _, hmulN, one_mul]
      _ = fixedPointUnitThreePow v_min N *
            (((2 : ZMod (3 ^ N)) ^ v_min - 3) * ZMod.castHom h3dvd (ZMod (3 ^ N)) x) := by ring
      _ = fixedPointUnitThreePow v_min N := by rw [hc, mul_one]
  -- Compute y.val % 3 = 1!
  have hy_mod3 : y.val % 3 = 1 := by
    have h1 := congrArg (ZMod.castHom h3dvd3 (ZMod 3)) hy_eq
    conv_rhs at h1 =>
      rw [map_add, map_mul, map_ofNat, map_one, show (3 : ZMod 3) = 0 by decide, zero_mul, zero_add]
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast, show (1 : ZMod 3).val = 1 by decide] at hv
    exact hv
  -- Compute (y.val / 3 : ZMod (3^N)) = fixedPointUnitThreePow v_min N!
  have hy_div3 : ((y.val / 3 : ℕ) : ZMod (3 ^ N)) = fixedPointUnitThreePow v_min N := by
    set q := y.val / 3
    have hdm : 3 * q + 1 = y.val := by dsimp only [q]; omega
    have h3z : (((3 * ((q : ℤ) - (x.val : ℤ))) : ℤ) : ZMod (3 ^ (N + 1))) = 0 := by
      have h1 : ((3 * q + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
          3 * ((x.val : ℕ) : ZMod (3 ^ (N + 1))) + 1 := by
        rw [hdm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact hy_eq
      push_cast at h1 ⊢
      linear_combination h1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3z
    have hdvd1 : 3 ^ (N + 1) ∣ Int.natAbs (3 * ((q : ℤ) - (x.val : ℤ))) :=
      Int.natCast_dvd.mp h3z
    rw [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide] at hdvd1
    have hdvd1' : 3 * 3 ^ N ∣ 3 * Int.natAbs ((q : ℤ) - (x.val : ℤ)) := by
      rwa [← h3p]
    have hdvdN : 3 ^ N ∣ Int.natAbs ((q : ℤ) - (x.val : ℤ)) :=
      (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd1'
    have hzN : ((((q : ℤ) - (x.val : ℤ)) : ℤ) : ZMod (3 ^ N)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact Int.natCast_dvd.mpr hdvdN
    push_cast at hzN
    have heq_x : (q : ZMod (3 ^ N)) = ((x.val : ℕ) : ZMod (3 ^ N)) := sub_eq_zero.mp hzN
    rw [heq_x]
    have hx_cast : ZMod.castHom h3dvd (ZMod (3 ^ N)) x = ((x.val : ℕ) : ZMod (3 ^ N)) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    rw [← hx_cast, hcast_x]
  exact ⟨hy_mod3, hy_div3⟩

private theorem vMinSyrLqP_eq_three_pow_mul_sum_w12 (v_min N : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    vMinSyrLqP v_min p q N =
      ((3 ^ N : ℕ) : ℝ) ^ (q - 1) * ∑ x : ZMod (3 ^ N), (vMinSyrMeasureP v_min p N x) ^ q := by
  have hnn := (vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).1 v_min N
  have h3pos : (0 : ℝ) < ((3 ^ N : ℕ) : ℝ) := by positivity
  unfold vMinSyrLqP
  have hpt : ∀ x : ZMod (3 ^ N),
      (((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N x) ^ q =
      ((3 ^ N : ℕ) : ℝ) ^ q * (vMinSyrMeasureP v_min p N x) ^ q := fun x =>
    Real.mul_rpow h3pos.le (hnn x)
  simp_rw [hpt, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [← Real.rpow_neg_one, ← Real.rpow_add h3pos, show (-1 : ℝ) + q = q - 1 by ring]

/-- **`L^∞` `p = 1 / 3` PHASE TRANSITION & `[JO1B]` UNIVERSAL `L^q` CEILING (`ALL v_min : ℕ`)**:
1. **Exact fixed-point density lower bound**: For EVERY `v_min, N : ℕ` and `p ∈ (0, 1)`,
   `(3 p)^N ≤ 3^N μ_N(x^*_N)` where `x^*_N = fixedPointUnitThreePow v_min N = (2^{v_min} - 3)^{-1} mod 3^N`.
2. **`L^∞` exponential blowup for ALL `p > 1 / 3`**: For EVERY `v_min : ℕ`, EVERY `p ∈ (1 / 3, 1)`, and EVERY `B : ℝ`,
   `∃ N, B < 3^N μ_N(x^*_N)` (sharp `L^∞` phase transition at `p = 1 / 3`!).
3. **`[JO1B]` Universal `L^q` ceiling**: For EVERY `v_min, N : ℕ`, `p ∈ (0, 1)`, and `q > 0`,
   `(3^{q - 1} p^q)^N ≤ vMinSyrLqP v_min p q N` (forcing `L^q` blowup whenever `p > 3^{-(q - 1) / q}`)! -/
theorem linf_phase_transition_p_one_third_and_universal_lq_ceiling :
    (∀ (v_min N : ℕ) {p : ℝ}, 0 < p → p < 1 →
      (3 * p) ^ N ≤ ((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N)) ∧
    (∀ (v_min : ℕ) {p : ℝ}, 1 / 3 < p → p < 1 → ∀ B : ℝ,
      ∃ N : ℕ, B < ((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N)) ∧
    (∀ (v_min N : ℕ) {p q : ℝ}, 0 < p → p < 1 → 0 < q →
      ((3 : ℝ) ^ (q - 1) * p ^ q) ^ N ≤ vMinSyrLqP v_min p q N) := by
  have hmu_lb : ∀ (v_min N : ℕ) {p : ℝ}, 0 < p → p < 1 →
      p ^ N ≤ vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N) := by
    intro v_min N p hp0 hp1
    have hnn := (vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).1 v_min
    induction N with
    | zero => dsimp only [vMinSyrMeasureP]; norm_num
    | succ N ih =>
        dsimp only [vMinSyrMeasureP]; unfold vMinMarkovOpP
        have hr0 : 0 < 1 - p := by linarith
        have hr1 : 1 - p < 1 := by linarith
        have hrpow_pos : 0 < (1 - p) ^ (2 * 3 ^ N) := pow_pos hr0 _
        have hrpow_lt1 : (1 - p) ^ (2 * 3 ^ N) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
        have hden_pos : 0 < 1 - (1 - p) ^ (2 * 3 ^ N) := by linarith
        have hinv_ge1 : 1 ≤ (1 - (1 - p) ^ (2 * 3 ^ N))⁻¹ := by
          rw [one_le_inv₀ hden_pos]; linarith
        have h0_mem : 0 ∈ Finset.range (2 * 3 ^ N) := Finset.mem_range.mpr (by positivity)
        have hterm_ge : p * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N) ≤
            ∑ j ∈ Finset.range (2 * 3 ^ N), p * (1 - p) ^ j *
              (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * fixedPointUnitThreePow v_min (N + 1)).val % 3 = 1 then
                vMinSyrMeasureP v_min p N
                  (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * fixedPointUnitThreePow v_min (N + 1)).val / 3 : ℕ) : ZMod (3 ^ N)))
               else 0) := by
          have hsingle := Finset.single_le_sum (f := fun j => p * (1 - p) ^ j *
              (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * fixedPointUnitThreePow v_min (N + 1)).val % 3 = 1 then
                vMinSyrMeasureP v_min p N
                  (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * fixedPointUnitThreePow v_min (N + 1)).val / 3 : ℕ) : ZMod (3 ^ N)))
               else 0))
            (fun j _ => mul_nonneg (mul_nonneg hp0.le (pow_nonneg hr0.le j)) (by split_ifs; exact hnn N _; exact le_rfl))
            h0_mem
          have hstep := fixedPointUnitThreePow_step_w12 v_min N
          simp only [add_zero, pow_zero, mul_one, hstep.1, ↓reduceIte, hstep.2] at hsingle
          exact hsingle
        have hsum_nn : 0 ≤ p * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N) :=
          mul_nonneg hp0.le (hnn N _)
        calc p ^ (N + 1) = p * p ^ N := by rw [pow_succ']
          _ ≤ p * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N) :=
              mul_le_mul_of_nonneg_left ih hp0.le
          _ ≤ 1 * (∑ j ∈ Finset.range (2 * 3 ^ N), p * (1 - p) ^ j *
                (if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * fixedPointUnitThreePow v_min (N + 1)).val % 3 = 1 then
                  vMinSyrMeasureP v_min p N
                    (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * fixedPointUnitThreePow v_min (N + 1)).val / 3 : ℕ) : ZMod (3 ^ N)))
                 else 0)) := by rw [one_mul]; exact hterm_ge
          _ ≤ _ := mul_le_mul_of_nonneg_right hinv_ge1 (le_trans hsum_nn hterm_ge)
  have h1 : ∀ (v_min N : ℕ) {p : ℝ}, 0 < p → p < 1 →
      (3 * p) ^ N ≤ ((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N) := by
    intro v_min N p hp0 hp1
    rw [mul_pow, show (3 : ℝ) ^ N = ((3 ^ N : ℕ) : ℝ) by push_cast; rfl]
    exact mul_le_mul_of_nonneg_left (hmu_lb v_min N hp0 hp1) (by positivity)
  refine ⟨h1, ?_, ?_⟩
  · intro v_min p hp3 hp1 B
    have hgt1 : 1 < 3 * p := by linarith
    obtain ⟨N, hN⟩ := exists_pow_gt_of_one_lt_w12 hgt1 B
    exact ⟨N, lt_of_lt_of_le hN (h1 v_min N (by linarith) hp1)⟩
  · intro v_min N p q hp0 hp1 hq0
    have hnn := (vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).1 v_min N
    unfold vMinSyrLqP
    have hsingle : (((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N)) ^ q ≤
        ∑ x : ZMod (3 ^ N), (((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N x) ^ q :=
      Finset.single_le_sum (f := fun x : ZMod (3 ^ N) => (((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N x) ^ q)
        (fun x _ => Real.rpow_nonneg (mul_nonneg (by positivity) (hnn x)) q)
        (Finset.mem_univ (fixedPointUnitThreePow v_min N))
    have hrpow_le : ((3 * p) ^ N) ^ q ≤
        (((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N)) ^ q :=
      Real.rpow_le_rpow (by positivity) (h1 v_min N hp0 hp1) hq0.le
    have h3pos : (0 : ℝ) < 3 := by norm_num
    have hlhs_eq : ((3 : ℝ) ^ (q - 1) * p ^ q) ^ N = ((3 ^ N : ℕ) : ℝ)⁻¹ * ((3 * p) ^ N) ^ q := by
      have h3N : ((3 ^ N : ℕ) : ℝ) = (3 : ℝ) ^ N := by push_cast; rfl
      rw [h3N, mul_pow, mul_pow, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (3 : ℝ) N, ← Real.rpow_natCast p N,
        ← Real.rpow_mul h3pos.le, ← Real.rpow_mul hp0.le,
        ← Real.rpow_natCast ((3 : ℝ) ^ (q - 1)) N, ← Real.rpow_natCast (p ^ q) N,
        ← Real.rpow_mul h3pos.le, ← Real.rpow_mul hp0.le,
        ← Real.rpow_neg h3pos.le, ← mul_assoc, ← Real.rpow_add h3pos]
      congr 1
      · congr 1; ring
      · congr 1; ring
    rw [hlhs_eq]
    exact mul_le_mul_of_nonneg_left (le_trans hrpow_le hsingle) (by positivity)

private theorem finset_sum_rpow_le_rpow_sum_w12 {ι : Type*} (s : Finset ι) (a : ι → ℝ) {q : ℝ}
    (hq : 1 ≤ q) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i) ^ q ≤ (∑ i ∈ s, a i) ^ q := by
  have hS_nn : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha
  by_cases hS0 : ∑ i ∈ s, a i = 0
  · have hall0 : ∀ i ∈ s, a i = 0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hS0
    have hsum0 : ∑ i ∈ s, (a i) ^ q = 0 := Finset.sum_eq_zero fun i hi => by
      rw [hall0 i hi, Real.zero_rpow (by linarith)]
    rw [hsum0, hS0, Real.zero_rpow (by linarith)]
  · have hS_pos : 0 < ∑ i ∈ s, a i := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hpt : ∀ i ∈ s, (a i) ^ q ≤ a i * (∑ j ∈ s, a j) ^ (q - 1) := by
      intro i hi
      have hai : 0 ≤ a i := ha i hi
      have hleS : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum ha hi
      have hdiv_le1 : a i / (∑ j ∈ s, a j) ≤ 1 := (div_le_one hS_pos).mpr hleS
      have hdiv_nn : 0 ≤ a i / (∑ j ∈ s, a j) := div_nonneg hai hS_pos.le
      have hrpow_le : (a i / (∑ j ∈ s, a j)) ^ q ≤ a i / (∑ j ∈ s, a j) := by
        calc (a i / (∑ j ∈ s, a j)) ^ q ≤ (a i / (∑ j ∈ s, a j)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' hdiv_nn hdiv_le1 (by norm_num) hq
          _ = a i / (∑ j ∈ s, a j) := Real.rpow_one _
      have hmul := mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hS_pos.le q)
      rw [Real.div_rpow hai hS_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS_pos q).ne'] at hmul
      have hEqR : a i / (∑ j ∈ s, a j) * (∑ j ∈ s, a j) ^ q = a i * (∑ j ∈ s, a j) ^ (q - 1) := by
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hS_pos,
          show (-1 : ℝ) + q = q - 1 by ring]
      rw [hEqR] at hmul; exact hmul
    calc ∑ i ∈ s, (a i) ^ q
        ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) ^ (q - 1) := Finset.sum_le_sum hpt
      _ = (∑ i ∈ s, a i) * (∑ j ∈ s, a j) ^ (q - 1) := (Finset.sum_mul _ _ _).symm
      _ = (∑ j ∈ s, a j) ^ (1 : ℝ) * (∑ j ∈ s, a j) ^ (q - 1) := by rw [Real.rpow_one]
      _ = (∑ j ∈ s, a j) ^ q := by rw [← Real.rpow_add hS_pos, show (1 : ℝ) + (q - 1) = q by ring]

private theorem vMinSyrLqP_step_superadd_w12 (v_min N : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    lqCriticalLambda 3 p q * vMinSyrLqP v_min p q N ≤ vMinSyrLqP v_min p q (N + 1) := by
  have hnn := (vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).1 v_min N
  set r : ℝ := 1 - p
  set M : ℕ := 2 * 3 ^ N
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hq0 : 0 < q := by linarith
  have hrM_pos : 0 < r ^ M := pow_pos hr0 M
  have hrM_lt1 : r ^ M < 1 := pow_lt_one₀ hr0.le hr1 (by dsimp only [M]; positivity)
  have hden_pos : 0 < 1 - r ^ M := by linarith
  have hrq_lt1 : r ^ q < 1 := Real.rpow_lt_one hr0.le hr1 hq0
  have hden_q_pos : 0 < 1 - r ^ q := by linarith
  -- Pointwise superadditivity on μ_{N+1}(x)^q!
  let T : ℕ → ZMod (3 ^ (N + 1)) → ℝ := fun j x =>
    if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * x).val % 3 = 1 then
      vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ N)))
    else 0
  have hT_nn : ∀ j x, 0 ≤ T j x := fun j x => by
    dsimp only [T]; split_ifs
    · exact hnn _
    · exact le_rfl
  have hpt_ge : ∀ x : ZMod (3 ^ (N + 1)),
      (1 - r ^ M)⁻¹ ^ q * ∑ j ∈ Finset.range M, (p * r ^ j) ^ q * (T j x) ^ q ≤
      (vMinSyrMeasureP v_min p (N + 1) x) ^ q := by
    intro x
    have hmu : vMinSyrMeasureP v_min p (N + 1) x =
        (1 - r ^ M)⁻¹ * ∑ j ∈ Finset.range M, (p * r ^ j) * T j x := rfl
    rw [hmu, Real.mul_rpow (inv_nonneg.mpr hden_pos.le)
      (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg hp0.le (pow_nonneg hr0.le j)) (hT_nn j x))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (inv_nonneg.mpr hden_pos.le) q)
    have h1 := finset_sum_rpow_le_rpow_sum_w12 (Finset.range M) (fun j => (p * r ^ j) * T j x) hq
      (fun j _ => mul_nonneg (mul_nonneg hp0.le (pow_nonneg hr0.le j)) (hT_nn j x))
    have hprod : ∀ j ∈ Finset.range M, ((p * r ^ j) * T j x) ^ q = (p * r ^ j) ^ q * (T j x) ^ q :=
      fun j _ => Real.mul_rpow (mul_nonneg hp0.le (pow_nonneg hr0.le j)) (hT_nn j x)
    rw [Finset.sum_congr rfl hprod] at h1
    exact h1
  -- Sum over x : ZMod (3^(N+1)) and swap sums!
  have hT_sum : ∀ j : ℕ, ∑ x : ZMod (3 ^ (N + 1)), (T j x) ^ q =
      ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP v_min p N u) ^ q := by
    intro j
    have hite : ∀ x : ZMod (3 ^ (N + 1)), (T j x) ^ q =
        if ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * x).val % 3 = 1 then
          (vMinSyrMeasureP v_min p N (((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + j) * x).val / 3 : ℕ) : ZMod (3 ^ N)))) ^ q
        else 0 := fun x => by
          dsimp only [T]; split_ifs
          · rfl
          · exact Real.zero_rpow hq0.ne'
    simp_rw [hite]
    rw [Fintype.sum_bijective _ (zmod_mul_two_pow_bijective_w12 (N + 1) (v_min + j)) _
      (fun y => if y.val % 3 = 1 then (vMinSyrMeasureP v_min p N ((y.val / 3 : ℕ) : ZMod (3 ^ N))) ^ q else 0)
      (fun _ => rfl)]
    exact sum_mod3_eq_one_div3_w12 N (fun u => (vMinSyrMeasureP v_min p N u) ^ q)
  have hsum_x : (1 - r ^ M)⁻¹ ^ q * (∑ j ∈ Finset.range M, (p * r ^ j) ^ q) *
      ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP v_min p N u) ^ q ≤
      ∑ x : ZMod (3 ^ (N + 1)), (vMinSyrMeasureP v_min p (N + 1) x) ^ q := by
    calc (1 - r ^ M)⁻¹ ^ q * (∑ j ∈ Finset.range M, (p * r ^ j) ^ q) *
          ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP v_min p N u) ^ q
        = (1 - r ^ M)⁻¹ ^ q * ∑ j ∈ Finset.range M, (p * r ^ j) ^ q *
            ∑ x : ZMod (3 ^ (N + 1)), (T j x) ^ q := by
            simp_rw [hT_sum, ← Finset.sum_mul, mul_assoc]
      _ = ∑ x : ZMod (3 ^ (N + 1)), (1 - r ^ M)⁻¹ ^ q *
            ∑ j ∈ Finset.range M, (p * r ^ j) ^ q * (T j x) ^ q := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ x : ZMod (3 ^ (N + 1)), (vMinSyrMeasureP v_min p (N + 1) x) ^ q :=
            Finset.sum_le_sum fun x _ => hpt_ge x
  -- Evaluate the finite geometric sum ∑_{j < M} (p * r^j)^q = p^q * (1 - (r^M)^q) / (1 - r^q)
  -- and prove (1 - r^M)^{-q} * (1 - (r^M)^q) ≥ 1!
  have hgeom_q : ∑ j ∈ Finset.range M, (p * r ^ j) ^ q = p ^ q * ((1 - (r ^ M) ^ q) / (1 - r ^ q)) := by
    have hterm : ∀ j ∈ Finset.range M, (p * r ^ j) ^ q = p ^ q * (r ^ q) ^ j := by
      intro j _
      rw [Real.mul_rpow hp0.le (pow_nonneg hr0.le j), ← Real.rpow_natCast r j,
        ← Real.rpow_mul hr0.le, mul_comm (j : ℝ) q, Real.rpow_mul hr0.le, Real.rpow_natCast]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hrq_lt1.ne]
    have hpowM : (r ^ q) ^ M = (r ^ M) ^ q := by
      rw [← Real.rpow_natCast (r ^ q) M, ← Real.rpow_mul hr0.le, mul_comm q (M : ℝ),
        Real.rpow_mul hr0.le, Real.rpow_natCast]
    rw [hpowM, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hpref_ge1 : 1 ≤ (1 - r ^ M)⁻¹ ^ q * (1 - (r ^ M) ^ q) := by
    have h1 : (1 - r ^ M) ^ q ≤ 1 - r ^ M := by
      calc (1 - r ^ M) ^ q ≤ (1 - r ^ M) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hden_pos.le (by linarith) (by norm_num) hq
        _ = 1 - r ^ M := Real.rpow_one _
    have h2 : (r ^ M) ^ q ≤ r ^ M := by
      calc (r ^ M) ^ q ≤ (r ^ M) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' hrM_pos.le hrM_lt1.le (by norm_num) hq
        _ = r ^ M := Real.rpow_one _
    have h3 : (1 - r ^ M) ^ q ≤ 1 - (r ^ M) ^ q := by linarith
    rw [Real.inv_rpow hden_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hden_pos q)]
    exact h3
  have hcoeff_ge : p ^ q / (1 - r ^ q) ≤ (1 - r ^ M)⁻¹ ^ q * ∑ j ∈ Finset.range M, (p * r ^ j) ^ q := by
    rw [hgeom_q]
    have hrearr : (1 - r ^ M)⁻¹ ^ q * (p ^ q * ((1 - (r ^ M) ^ q) / (1 - r ^ q))) =
        ((1 - r ^ M)⁻¹ ^ q * (1 - (r ^ M) ^ q)) * (p ^ q / (1 - r ^ q)) := by ring
    rw [hrearr]
    have hfrac_nn : 0 ≤ p ^ q / (1 - r ^ q) := div_nonneg (Real.rpow_nonneg hp0.le q) hden_q_pos.le
    calc p ^ q / (1 - r ^ q) = 1 * (p ^ q / (1 - r ^ q)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hpref_ge1 hfrac_nn
  -- Multiply by (3^(N+1))^(q - 1) = 3^(q - 1) * (3^N)^(q - 1)!
  rw [vMinSyrLqP_eq_three_pow_mul_sum_w12 v_min N hp0 hp1,
    vMinSyrLqP_eq_three_pow_mul_sum_w12 v_min (N + 1) hp0 hp1]
  have h3pow : ((3 ^ (N + 1) : ℕ) : ℝ) ^ (q - 1) = (3 : ℝ) ^ (q - 1) * ((3 ^ N : ℕ) : ℝ) ^ (q - 1) := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity)]
  rw [h3pow]
  have hsum_nn : 0 ≤ ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP v_min p N u) ^ q :=
    Finset.sum_nonneg fun u _ => Real.rpow_nonneg (hnn u) q
  unfold lqCriticalLambda
  have hlhs_rearr : (3 : ℝ) ^ (q - 1) * p ^ q / (1 - (1 - p) ^ q) *
      (((3 ^ N : ℕ) : ℝ) ^ (q - 1) * ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP v_min p N u) ^ q) =
      ((3 : ℝ) ^ (q - 1) * ((3 ^ N : ℕ) : ℝ) ^ (q - 1)) *
        (p ^ q / (1 - r ^ q) * ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP v_min p N u) ^ q) := by
    dsimp only [r]; ring
  rw [hlhs_rearr]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact le_trans (mul_le_mul_of_nonneg_right hcoeff_ge hsum_nn) hsum_x

private theorem lqCriticalLambda_half_eq_w12 (m q : ℝ) (hm : 0 < m) :
    lqCriticalLambda m (1 / 2) q = m ^ (q - 1) / ((2 : ℝ) ^ q - 1) := by
  unfold lqCriticalLambda
  have h1m : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1m]
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hhalf : ((1 / 2 : ℝ)) ^ q = ((2 : ℝ) ^ q)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num)]
  rw [hhalf]
  have hne : (2 : ℝ) ^ q ≠ 0 := h2q_pos.ne'
  by_cases h1 : (2 : ℝ) ^ q - 1 = 0
  · have h2 : (1 : ℝ) - ((2 : ℝ) ^ q)⁻¹ = 0 := by
      have h2q1 : (2 : ℝ) ^ q = 1 := by linarith
      rw [h2q1]; norm_num
    rw [h1, h2, div_zero, div_zero]
  · have h2 : (1 : ℝ) - ((2 : ℝ) ^ q)⁻¹ ≠ 0 := by
      intro h0
      have : ((2 : ℝ) ^ q)⁻¹ = 1 := by linarith
      have h2q1 : (2 : ℝ) ^ q = 1 := inv_eq_one.mp this
      exact h1 (by linarith)
    field_simp [hne, h1, h2]

/-- **EXACT SHARP `L^q = 2` CRITICALITY, EXACT `L^3` CURVE, & `[JQ1]` UNIQUE-`3x+1` `L^q` WINDOW THEOREM**:
1. **Universal `1`-step superadditivity**: For EVERY `v_min, N : ℕ`, `p ∈ (0, 1)`, `q ≥ 1`:
   `(Λ_q(3, p))^N ≤ E[h_N^q]`.
2. **Exact sharp `q = 2` wall at critical `p = 1 / 2` (`[JP1A]`)**:
   - `∀ q ∈ (1, 2)`, `Λ_q(3, 1 / 2) < 1`;
   - `Λ_2(3, 1 / 2) = 1`;
   - `∀ q > 2`, `1 < Λ_q(3, 1 / 2)` AND for EVERY `v_min : ℕ`, `E[h_N^q] → +∞` exponentially!
3. **Exact `L^3` critical curve (`[JN1C]`)**:
   For EVERY `v_min : ℕ` and EVERY `p ∈ ((-3 + √105) / 16, 1)`, `1 < Λ_3(3, p)` AND `E[h_N^3] → +∞` exponentially!
4. **UNIQUE-`3x+1` `L^q` WINDOW THEOREM (`[JQ1]`)**:
   For EVERY `m ≥ 4` and EVERY `q > 1`, **`1 < Λ_q(m, 1 / 2)`** — proving `m = 3` (`3x + 1`) is the
   UNIQUE integer `m ≥ 3` possessing ANY open `L^q` criticality window `(1, 2)` at `p = 1 / 2`! -/
theorem exact_sharp_lq_two_criticality_and_unique_three_x_plus_one_window :
    (∀ (v_min N : ℕ) {p q : ℝ}, 0 < p → p < 1 → 1 ≤ q →
      (lqCriticalLambda 3 p q) ^ N ≤ vMinSyrLqP v_min p q N) ∧
    (∀ {q : ℝ}, 1 < q → q < 2 → lqCriticalLambda 3 (1 / 2) q < 1) ∧
    (lqCriticalLambda 3 (1 / 2) 2 = 1) ∧
    (∀ {q : ℝ}, 2 < q →
      1 < lqCriticalLambda 3 (1 / 2) q ∧
      ∀ (v_min : ℕ) (B : ℝ), ∃ N : ℕ, B < vMinSyrLqP v_min (1 / 2) q N) ∧
    (∀ {p : ℝ}, (-3 + Real.sqrt 105) / 16 < p → p < 1 →
      1 < lqCriticalLambda 3 p 3 ∧
      ∀ (v_min : ℕ) (B : ℝ), ∃ N : ℕ, B < vMinSyrLqP v_min p 3 N) ∧
    (∀ {m q : ℝ}, 4 ≤ m → 1 < q → 1 < lqCriticalLambda m (1 / 2) q) := by
  have hsuper : ∀ (v_min N : ℕ) {p q : ℝ}, 0 < p → p < 1 → 1 ≤ q →
      (lqCriticalLambda 3 p q) ^ N ≤ vMinSyrLqP v_min p q N := by
    intro v_min N p q hp0 hp1 hq
    have hlam_nn : 0 ≤ lqCriticalLambda 3 p q := by
      unfold lqCriticalLambda
      have hr1 : 1 - p < 1 := by linarith
      have hrq : (1 - p) ^ q < 1 := Real.rpow_lt_one (by linarith) hr1 (by linarith)
      exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hp0.le _)) (by linarith)
    induction N with
    | zero =>
        rw [pow_zero]; unfold vMinSyrLqP vMinSyrMeasureP
        have h1 : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by decide
        rw [h1]; simp
    | succ N ih =>
        calc (lqCriticalLambda 3 p q) ^ (N + 1)
            = lqCriticalLambda 3 p q * (lqCriticalLambda 3 p q) ^ N := by rw [pow_succ']
          _ ≤ lqCriticalLambda 3 p q * vMinSyrLqP v_min p q N := mul_le_mul_of_nonneg_left ih hlam_nn
          _ ≤ vMinSyrLqP v_min p q (N + 1) := vMinSyrLqP_step_superadd_w12 v_min N hp0 hp1 hq
  -- Strict convexity helper for φ(t) = (3/2)^t + (1/2)^t!
  have hphi_lt : ∀ t : ℝ, 0 < t → t < 1 → (3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t < 2 := by
    intro t ht0 ht1
    have hlog1 : Real.log (3 / 2 : ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hlog2 : Real.log (1 / 2 : ℝ) ≠ 0 := ne_of_lt (Real.log_neg (by norm_num) (by norm_num))
    have he1 := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (3 / 2 : ℝ)))
      hlog1.symm (by linarith : 0 < 1 - t) ht0 (by ring : (1 - t) + t = 1)
    have he2 := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 / 2 : ℝ)))
      hlog2.symm (by linarith : 0 < 1 - t) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at he1 he2
    have hr1 : (3 / 2 : ℝ) ^ t = Real.exp (t * Real.log (3 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hr2 : (1 / 2 : ℝ) ^ t = Real.exp (t * Real.log (1 / 2 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hr1, hr2]; linarith
  have hphi_gt : ∀ t : ℝ, 1 < t → 2 < (3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t := by
    intro t ht1
    have ht0 : 0 < t := by linarith
    have hlog1 : t * Real.log (3 / 2 : ℝ) ≠ 0 :=
      mul_ne_zero ht0.ne' (ne_of_gt (Real.log_pos (by norm_num)))
    have hlog2 : t * Real.log (1 / 2 : ℝ) ≠ 0 :=
      mul_ne_zero ht0.ne' (ne_of_lt (Real.log_neg (by norm_num) (by norm_num)))
    have ha : 0 < 1 - 1 / t := sub_pos.mpr ((div_lt_one ht0).mpr ht1)
    have hb : 0 < 1 / t := div_pos zero_lt_one ht0
    have hab : (1 - 1 / t) + 1 / t = 1 := by ring
    have he1 := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * Real.log (3 / 2 : ℝ)))
      hlog1.symm ha hb hab
    have he2 := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * Real.log (1 / 2 : ℝ)))
      hlog2.symm ha hb hab
    have harg1 : (1 - 1 / t) • (0 : ℝ) + (1 / t) • (t * Real.log (3 / 2 : ℝ)) = Real.log (3 / 2 : ℝ) := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [ht0.ne']
    have harg2 : (1 - 1 / t) • (0 : ℝ) + (1 / t) • (t * Real.log (1 / 2 : ℝ)) = Real.log (1 / 2 : ℝ) := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [ht0.ne']
    rw [harg1, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), Real.exp_zero] at he1
    rw [harg2, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2), Real.exp_zero] at he2
    simp only [smul_eq_mul, mul_one] at he1 he2
    have hr1 : Real.exp (t * Real.log (3 / 2 : ℝ)) = (3 / 2 : ℝ) ^ t := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    have hr2 : Real.exp (t * Real.log (1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ t := by
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
    rw [hr1] at he1; rw [hr2] at he2
    have hsum : 2 < 2 * (1 - 1 / t) + (1 / t) * ((3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t) := by linarith
    have h2t_eq : 2 * (1 - 1 / t) = 2 - 2 / t := by ring
    have hstep : 2 / t < (1 / t) * ((3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t) := by linarith
    have hmul := mul_lt_mul_of_pos_left hstep ht0
    have hL : t * (2 / t) = 2 := by field_simp [ht0.ne']
    have hR : t * ((1 / t) * ((3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t)) = (3 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ t := by
      field_simp [ht0.ne']
    rw [hL, hR] at hmul; exact hmul
  have hbridge : ∀ {q : ℝ}, 1 < q →
      (lqCriticalLambda 3 (1 / 2) q < 1 ↔ (3 / 2 : ℝ) ^ (q - 1) + (1 / 2 : ℝ) ^ (q - 1) < 2) ∧
      (1 < lqCriticalLambda 3 (1 / 2) q ↔ 2 < (3 / 2 : ℝ) ^ (q - 1) + (1 / 2 : ℝ) ^ (q - 1)) := by
    intro q hq1
    rw [lqCriticalLambda_half_eq_w12 3 q (by norm_num)]
    have h2q_gt1 : (1 : ℝ) < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) (by linarith)
    have hden_pos : 0 < (2 : ℝ) ^ q - 1 := by linarith
    have h2qm1_pos : (0 : ℝ) < (2 : ℝ) ^ (q - 1) := Real.rpow_pos_of_pos (by norm_num) _
    have hscale : ((3 / 2 : ℝ) ^ (q - 1) + (1 / 2 : ℝ) ^ (q - 1)) * (2 : ℝ) ^ (q - 1) =
        (3 : ℝ) ^ (q - 1) + 1 := by
      rw [add_mul, ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h2q_eq : (2 : ℝ) * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ q := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (q - 1) by rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num), show (1 : ℝ) + (q - 1) = q by ring]
    constructor
    · rw [div_lt_one hden_pos]
      constructor
      · intro h
        have : ((3 / 2 : ℝ) ^ (q - 1) + (1 / 2 : ℝ) ^ (q - 1)) * (2 : ℝ) ^ (q - 1) <
            2 * (2 : ℝ) ^ (q - 1) := by rw [hscale, h2q_eq]; linarith
        exact lt_of_mul_lt_mul_right this h2qm1_pos.le
      · intro h
        have := mul_lt_mul_of_pos_right h h2qm1_pos
        rw [hscale, h2q_eq] at this; linarith
    · rw [one_lt_div hden_pos]
      constructor
      · intro h
        have : 2 * (2 : ℝ) ^ (q - 1) <
            ((3 / 2 : ℝ) ^ (q - 1) + (1 / 2 : ℝ) ^ (q - 1)) * (2 : ℝ) ^ (q - 1) := by rw [hscale, h2q_eq]; linarith
        exact lt_of_mul_lt_mul_right this h2qm1_pos.le
      · intro h
        have := mul_lt_mul_of_pos_right h h2qm1_pos
        rw [hscale, h2q_eq] at this; linarith
  refine ⟨hsuper, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq1 hq2
    exact (hbridge hq1).1.mpr (hphi_lt (q - 1) (by linarith) (by linarith))
  · rw [lqCriticalLambda_half_eq_w12 3 2 (by norm_num)]; norm_num
  · intro q hq2
    have hgt : 1 < lqCriticalLambda 3 (1 / 2) q :=
      (hbridge (by linarith)).2.mpr (hphi_gt (q - 1) (by linarith))
    refine ⟨hgt, fun v_min B => ?_⟩
    obtain ⟨N, hN⟩ := exists_pow_gt_of_one_lt_w12 hgt B
    exact ⟨N, lt_of_lt_of_le hN (hsuper v_min N (by norm_num) (by norm_num) (by linarith))⟩
  · intro p hp_lo hp1
    have hsqrt_gt : (10 : ℝ) < Real.sqrt 105 := by
      have : (100 : ℝ) < 105 := by norm_num
      have h10 : (10 : ℝ) = Real.sqrt 100 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h10]; exact Real.sqrt_lt_sqrt (by norm_num) this
    have hp0 : 0 < p := by linarith
    have hlam3 : lqCriticalLambda 3 p 3 = 9 * p ^ 3 / (1 - (1 - p) ^ 3) := by
      unfold lqCriticalLambda
      rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two,
        show p ^ (3 : ℝ) = p ^ (3 : ℕ) from Real.rpow_natCast p 3,
        show (1 - p) ^ (3 : ℝ) = (1 - p) ^ (3 : ℕ) from Real.rpow_natCast (1 - p) 3]
      norm_num
    have hden3 : 1 - (1 - p) ^ 3 = p * (3 - 3 * p + p ^ 2) := by ring
    have hden_pos : 0 < 1 - (1 - p) ^ 3 := by
      rw [hden3]
      have hq_pos : 0 < 3 - 3 * p + p ^ 2 := by nlinarith
      exact mul_pos hp0 hq_pos
    have hquad_pos : 0 < 8 * p ^ 2 + 3 * p - 3 := by
      have hsq : (Real.sqrt 105) ^ 2 = 105 := Real.sq_sqrt (by norm_num)
      have hfac : 8 * p ^ 2 + 3 * p - 3 =
          ((16 * p + 3) ^ 2 - (Real.sqrt 105) ^ 2) / 32 := by rw [hsq]; ring
      rw [hfac]
      have hgt_16 : Real.sqrt 105 < 16 * p + 3 := by linarith
      have hpos_sq : (Real.sqrt 105) ^ 2 < (16 * p + 3) ^ 2 := by nlinarith [Real.sqrt_nonneg 105]
      linarith
    have hgt1 : 1 < lqCriticalLambda 3 p 3 := by
      rw [hlam3, one_lt_div hden_pos, hden3]
      nlinarith
    refine ⟨hgt1, fun v_min B => ?_⟩
    obtain ⟨N, hN⟩ := exists_pow_gt_of_one_lt_w12 hgt1 B
    exact ⟨N, lt_of_lt_of_le hN (hsuper v_min N hp0 hp1 (by norm_num))⟩
  · -- [JQ1] UNIQUE-3x+1 L^q WINDOW THEOREM: ∀ m ≥ 4, ∀ q > 1, 1 < Λ_q(m, 1 / 2)!
    intro m q hm4 hq1
    have hm_pos : 0 < m := by linarith
    rw [lqCriticalLambda_half_eq_w12 m q hm_pos]
    set u : ℝ := (2 : ℝ) ^ (q - 1)
    have hu_gt1 : 1 < u := Real.one_lt_rpow (by norm_num) (by linarith)
    have h2q : (2 : ℝ) ^ q = 2 * u := by
      dsimp only [u]
      rw [show (2 : ℝ) * (2 : ℝ) ^ (q - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (q - 1) by rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num), show (1 : ℝ) + (q - 1) = q by ring]
    have hden_pos : 0 < (2 : ℝ) ^ q - 1 := by linarith
    have hm_ge : u ^ 2 ≤ m ^ (q - 1) := by
      have h4_eq : u ^ 2 = (4 : ℝ) ^ (q - 1) := by
        dsimp only [u]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (q - 1)) 2, ← Real.rpow_mul (by norm_num),
          Nat.cast_ofNat, mul_comm (q - 1) 2, Real.rpow_mul (by norm_num),
          show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      rw [h4_eq]
      exact Real.rpow_le_rpow (by norm_num) hm4 (by linarith)
    rw [one_lt_div hden_pos, h2q]
    have hsq : 0 < (u - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith

-- --- `4`-step `(2, 1, 0, 1) ~ (0, 4, 0, 0)` (`S_4 = 4, W_4 = 55`) collision superadditivity for `SHIFT` ---

private noncomputable def shiftStepTermW12 (m j : ℕ) (f : ZMod (3 ^ m) → ℝ)
    (x : ZMod (3 ^ (m + 1))) : ℝ :=
  if ((2 : ZMod (3 ^ (m + 1))) ^ j * x).val % 3 = 1 then
    f (((((2 : ZMod (3 ^ (m + 1))) ^ j * x).val / 3 : ℕ) : ZMod (3 ^ m)))
  else 0

private theorem shiftStepTerm_smul_w12 (m j : ℕ) (c : ℝ) (f : ZMod (3 ^ m) → ℝ)
    (x : ZMod (3 ^ (m + 1))) :
    shiftStepTermW12 m j (fun u => c * f u) x = c * shiftStepTermW12 m j f x := by
  unfold shiftStepTermW12; split_ifs <;> ring

private theorem shiftStepTerm_sum_w12 {ι : Type*} (m j : ℕ) (s : Finset ι)
    (F : ι → ZMod (3 ^ m) → ℝ) (x : ZMod (3 ^ (m + 1))) :
    shiftStepTermW12 m j (fun u => ∑ i ∈ s, F i u) x = ∑ i ∈ s, shiftStepTermW12 m j (F i) x := by
  unfold shiftStepTermW12; split_ifs
  · rfl
  · simp

private theorem sum_shiftStepTerm_rpow_w12 (m j : ℕ) {q : ℝ} (hq : 0 < q)
    (f : ZMod (3 ^ m) → ℝ) :
    ∑ x : ZMod (3 ^ (m + 1)), (shiftStepTermW12 m j f x) ^ q = ∑ u : ZMod (3 ^ m), (f u) ^ q := by
  have hite : ∀ x : ZMod (3 ^ (m + 1)), (shiftStepTermW12 m j f x) ^ q =
      if ((2 : ZMod (3 ^ (m + 1))) ^ j * x).val % 3 = 1 then
        (f (((((2 : ZMod (3 ^ (m + 1))) ^ j * x).val / 3 : ℕ) : ZMod (3 ^ m)))) ^ q
      else 0 := fun x => by
        unfold shiftStepTermW12; split_ifs
        · rfl
        · exact Real.zero_rpow hq.ne'
  simp_rw [hite]
  rw [Fintype.sum_bijective _ (zmod_mul_two_pow_bijective_w12 (m + 1) j) _
    (fun y => if y.val % 3 = 1 then (f ((y.val / 3 : ℕ) : ZMod (3 ^ m))) ^ q else 0) (fun _ => rfl)]
  exact sum_mod3_eq_one_div3_w12 m (fun u => (f u) ^ q)

private theorem shiftStepTerm_eval_of_eq_w12 (m j : ℕ) (f : ZMod (3 ^ m) → ℝ)
    (x : ZMod (3 ^ (m + 1))) (u : ZMod (3 ^ m))
    (heq : (2 : ZMod (3 ^ (m + 1))) ^ j * x = ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (m + 1)))) :
    shiftStepTermW12 m j f x = f u := by
  unfold shiftStepTermW12
  have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  have hlt : 3 * u.val + 1 < 3 ^ (m + 1) := by have := u.val_lt; omega
  have hval : ((2 : ZMod (3 ^ (m + 1))) ^ j * x).val = 3 * u.val + 1 := by
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [hval]
  have hmod : (3 * u.val + 1) % 3 = 1 := by omega
  have hdiv : (3 * u.val + 1) / 3 = u.val := by omega
  simp only [hmod, ↓reduceIte, hdiv, ZMod.natCast_zmod_val]

private theorem zmod_lift_mul_three_pow_w12 (k a : ℕ) (A B : ℕ)
    (h : (A : ZMod (3 ^ k)) = (B : ZMod (3 ^ k))) :
    ((3 ^ a * A : ℕ) : ZMod (3 ^ (k + a))) = ((3 ^ a * B : ℕ) : ZMod (3 ^ (k + a))) := by
  have hz : (((A : ℤ) - (B : ℤ) : ℤ) : ZMod (3 ^ k)) = 0 := by
    push_cast; exact sub_eq_zero.mpr h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  have hdvd : ((3 ^ k : ℕ) : ℤ) ∣ (A : ℤ) - (B : ℤ) := hz
  have hdvd2 : ((3 ^ (k + a) : ℕ) : ℤ) ∣ ((3 ^ a : ℕ) : ℤ) * ((A : ℤ) - (B : ℤ)) := by
    rw [pow_add, Nat.cast_mul, mul_comm ((3 ^ k : ℕ) : ℤ)]
    exact mul_dvd_mul_left _ hdvd
  have hz2 : (((((3 ^ a : ℕ) : ℤ) * ((A : ℤ) - (B : ℤ))) : ℤ) : ZMod (3 ^ (k + a))) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd2
  push_cast at hz2 ⊢
  linear_combination hz2

private theorem shift_four_step_collision_eval_w12 (N j0 j1 j2 j3 : ℕ)
    (f : ZMod (3 ^ N) → ℝ) (u : ZMod (3 ^ N)) :
    let W : ℕ := 27 + 9 * 2 ^ j3 + 3 * 2 ^ (j2 + j3) + 2 ^ (j1 + j2 + j3)
    let x : ZMod (3 ^ (N + 4)) :=
      (inv2ModThreePow (N + 4)) ^ (j0 + j1 + j2 + j3) * (81 * (u.val : ZMod (3 ^ (N + 4))) + (W : ZMod (3 ^ (N + 4))))
    shiftStepTermW12 (N + 3) j0
      (shiftStepTermW12 (N + 2) j1
        (shiftStepTermW12 (N + 1) j2
          (shiftStepTermW12 N j3 f))) x = f u := by
  dsimp only
  let u3 : ZMod (3 ^ (N + 1)) := (inv2ModThreePow (N + 1)) ^ j3 * ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))
  let u2 : ZMod (3 ^ (N + 2)) := (inv2ModThreePow (N + 2)) ^ j2 * ((3 * u3.val + 1 : ℕ) : ZMod (3 ^ (N + 2)))
  let u1 : ZMod (3 ^ (N + 3)) := (inv2ModThreePow (N + 3)) ^ j1 * ((3 * u2.val + 1 : ℕ) : ZMod (3 ^ (N + 3)))
  let u0 : ZMod (3 ^ (N + 4)) := (inv2ModThreePow (N + 4)) ^ j0 * ((3 * u1.val + 1 : ℕ) : ZMod (3 ^ (N + 4)))
  have h2i_pow : ∀ k j : ℕ, (2 : ZMod (3 ^ k)) ^ j * (inv2ModThreePow k) ^ j = 1 := fun k j => by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  have heq3 : (2 : ZMod (3 ^ (N + 1))) ^ j3 * u3 = ((3 * u.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    dsimp only [u3]; rw [← mul_assoc, h2i_pow, one_mul]
  have heq2 : (2 : ZMod (3 ^ (N + 2))) ^ j2 * u2 = ((3 * u3.val + 1 : ℕ) : ZMod (3 ^ (N + 2))) := by
    dsimp only [u2]; rw [← mul_assoc, h2i_pow, one_mul]
  have heq1 : (2 : ZMod (3 ^ (N + 3))) ^ j1 * u1 = ((3 * u2.val + 1 : ℕ) : ZMod (3 ^ (N + 3))) := by
    dsimp only [u1]; rw [← mul_assoc, h2i_pow, one_mul]
  have heq0 : (2 : ZMod (3 ^ (N + 4))) ^ j0 * u0 = ((3 * u1.val + 1 : ℕ) : ZMod (3 ^ (N + 4))) := by
    dsimp only [u0]; rw [← mul_assoc, h2i_pow, one_mul]
  -- Show u0 equals x = inv2^(j0+j1+j2+j3) * (81 * u.val + W)!
  have hlift3 : ((27 * (2 ^ j3 * u3.val) : ℕ) : ZMod (3 ^ (N + 4))) =
      ((27 * (3 * u.val + 1) : ℕ) : ZMod (3 ^ (N + 4))) := by
    have h := zmod_lift_mul_three_pow_w12 (N + 1) 3 (2 ^ j3 * u3.val) (3 * u.val + 1)
      (by
        have heq3' := heq3
        push_cast at heq3' ⊢; rw [ZMod.natCast_zmod_val]; exact heq3')
    simpa only [show N + 1 + 3 = N + 4 by omega, show (3 ^ 3 : ℕ) = 27 by decide] using h
  have hlift2 : ((9 * (2 ^ j2 * u2.val) : ℕ) : ZMod (3 ^ (N + 4))) =
      ((9 * (3 * u3.val + 1) : ℕ) : ZMod (3 ^ (N + 4))) := by
    have h := zmod_lift_mul_three_pow_w12 (N + 2) 2 (2 ^ j2 * u2.val) (3 * u3.val + 1)
      (by
        have heq2' := heq2
        push_cast at heq2' ⊢; rw [ZMod.natCast_zmod_val]; exact heq2')
    simpa only [show N + 2 + 2 = N + 4 by omega, show (3 ^ 2 : ℕ) = 9 by decide] using h
  have hlift1 : ((3 * (2 ^ j1 * u1.val) : ℕ) : ZMod (3 ^ (N + 4))) =
      ((3 * (3 * u2.val + 1) : ℕ) : ZMod (3 ^ (N + 4))) := by
    have h := zmod_lift_mul_three_pow_w12 (N + 3) 1 (2 ^ j1 * u1.val) (3 * u2.val + 1)
      (by
        have heq1' := heq1
        push_cast at heq1' ⊢; rw [ZMod.natCast_zmod_val]; exact heq1')
    simpa only [show N + 3 + 1 = N + 4 by omega, show (3 ^ 1 : ℕ) = 3 by decide] using h
  have hprod_u0 : (2 : ZMod (3 ^ (N + 4))) ^ (j0 + j1 + j2 + j3) * u0 =
      81 * (u.val : ZMod (3 ^ (N + 4))) +
        ((27 + 9 * 2 ^ j3 + 3 * 2 ^ (j2 + j3) + 2 ^ (j1 + j2 + j3) : ℕ) : ZMod (3 ^ (N + 4))) := by
    have heq0' := heq0
    push_cast at heq0' hlift1 hlift2 hlift3 ⊢
    rw [pow_add (2 : ZMod (3 ^ (N + 4))), pow_add (2 : ZMod (3 ^ (N + 4))), pow_add (2 : ZMod (3 ^ (N + 4))),
      pow_add (2 : ZMod (3 ^ (N + 4))), pow_add (2 : ZMod (3 ^ (N + 4))), pow_add (2 : ZMod (3 ^ (N + 4)))]
    linear_combination
      (2 : ZMod (3 ^ (N + 4))) ^ j1 * (2 : ZMod (3 ^ (N + 4))) ^ j2 * (2 : ZMod (3 ^ (N + 4))) ^ j3 * heq0' +
      (2 : ZMod (3 ^ (N + 4))) ^ j2 * (2 : ZMod (3 ^ (N + 4))) ^ j3 * hlift1 +
      (2 : ZMod (3 ^ (N + 4))) ^ j3 * hlift2 + hlift3
  have hu0_eq : (inv2ModThreePow (N + 4)) ^ (j0 + j1 + j2 + j3) *
      (81 * (u.val : ZMod (3 ^ (N + 4))) +
        ((27 + 9 * 2 ^ j3 + 3 * 2 ^ (j2 + j3) + 2 ^ (j1 + j2 + j3) : ℕ) : ZMod (3 ^ (N + 4)))) = u0 := by
    have hmul := congrArg ((inv2ModThreePow (N + 4)) ^ (j0 + j1 + j2 + j3) * ·) hprod_u0
    rw [← mul_assoc, mul_comm ((inv2ModThreePow (N + 4)) ^ _), h2i_pow, one_mul] at hmul
    exact hmul.symm
  rw [hu0_eq]
  rw [shiftStepTerm_eval_of_eq_w12 (N + 3) j0 _ u0 u1 heq0,
    shiftStepTerm_eval_of_eq_w12 (N + 2) j1 _ u1 u2 heq1,
    shiftStepTerm_eval_of_eq_w12 (N + 1) j2 _ u2 u3 heq2,
    shiftStepTerm_eval_of_eq_w12 N j3 _ u3 u heq3]

private theorem shift_four_step_collision_superadd_w12 (N : ℕ) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 ≤ q) :
    ((lqCriticalLambda 3 p q) ^ 4 +
      (81 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q - 2) * (p ^ 4 * (1 - p) ^ 4) ^ q) *
      vMinSyrLqP 0 p q N ≤
    vMinSyrLqP 0 p q (N + 4) := by
  have hnn := (vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).1 0 N
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hq0 : 0 < q := by linarith
  set M0 : ℕ := 2 * 3 ^ (N + 3)
  set M1 : ℕ := 2 * 3 ^ (N + 2)
  set M2 : ℕ := 2 * 3 ^ (N + 1)
  set M3 : ℕ := 2 * 3 ^ N
  set d0 : ℝ := 1 - r ^ M0
  set d1 : ℝ := 1 - r ^ M1
  set d2 : ℝ := 1 - r ^ M2
  set d3 : ℝ := 1 - r ^ M3
  have hd_pos : 0 < d0 ∧ 0 < d1 ∧ 0 < d2 ∧ 0 < d3 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlt : r ^ M0 < 1 := pow_lt_one₀ hr0.le hr1 (by dsimp only [M0]; positivity)
      dsimp only [d0]; linarith
    · have hlt : r ^ M1 < 1 := pow_lt_one₀ hr0.le hr1 (by dsimp only [M1]; positivity)
      dsimp only [d1]; linarith
    · have hlt : r ^ M2 < 1 := pow_lt_one₀ hr0.le hr1 (by dsimp only [M2]; positivity)
      dsimp only [d2]; linarith
    · have hlt : r ^ M3 < 1 := pow_lt_one₀ hr0.le hr1 (by dsimp only [M3]; positivity)
      dsimp only [d3]; linarith
  have hd_lt1 : d0 < 1 ∧ d1 < 1 ∧ d2 < 1 ∧ d3 < 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hpos : 0 < r ^ M0 := pow_pos hr0 M0; dsimp only [d0]; linarith
    · have hpos : 0 < r ^ M1 := pow_pos hr0 M1; dsimp only [d1]; linarith
    · have hpos : 0 < r ^ M2 := pow_pos hr0 M2; dsimp only [d2]; linarith
    · have hpos : 0 < r ^ M3 := pow_pos hr0 M3; dsimp only [d3]; linarith
  set C4 : ℝ := d0⁻¹ * d1⁻¹ * d2⁻¹ * d3⁻¹
  have hC4_ge1 : 1 ≤ C4 := by
    have h0 : 1 ≤ d0⁻¹ := (one_le_inv₀ hd_pos.1).mpr hd_lt1.1.le
    have h1 : 1 ≤ d1⁻¹ := (one_le_inv₀ hd_pos.2.1).mpr hd_lt1.2.1.le
    have h2 : 1 ≤ d2⁻¹ := (one_le_inv₀ hd_pos.2.2.1).mpr hd_lt1.2.2.1.le
    have h3 : 1 ≤ d3⁻¹ := (one_le_inv₀ hd_pos.2.2.2).mpr hd_lt1.2.2.2.le
    dsimp only [C4]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h0 h1) h2) h3
  set I4 : Finset (((ℕ × ℕ) × ℕ) × ℕ) :=
    ((Finset.range M0 ×ˢ Finset.range M1) ×ˢ Finset.range M2) ×ˢ Finset.range M3
  let W4 : (((ℕ × ℕ) × ℕ) × ℕ) → ℝ := fun J => p ^ 4 * r ^ (J.1.1.1 + J.1.1.2 + J.1.2 + J.2)
  let T4 : (((ℕ × ℕ) × ℕ) × ℕ) → ZMod (3 ^ (N + 4)) → ℝ := fun J x =>
    shiftStepTermW12 (N + 3) J.1.1.1
      (shiftStepTermW12 (N + 2) J.1.1.2
        (shiftStepTermW12 (N + 1) J.1.2
          (shiftStepTermW12 N J.2 (vMinSyrMeasureP 0 p N)))) x
  have hW4_nn : ∀ J, 0 ≤ W4 J := fun J => by dsimp only [W4]; positivity
  have hT4_nn : ∀ J x, 0 ≤ T4 J x := by
    intro J x; dsimp only [T4]
    have hstep : ∀ (m j : ℕ) (f : ZMod (3 ^ m) → ℝ), (∀ u, 0 ≤ f u) → ∀ y, 0 ≤ shiftStepTermW12 m j f y := by
      intro m j f hf y; unfold shiftStepTermW12; split_ifs
      · exact hf _
      · exact le_rfl
    exact hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ hnn))) x
  -- Expand vMinSyrMeasureP 0 p (N + 4) x = C4 * ∑ J ∈ I4, W4 J * T4 J x!
  have hexp4 : ∀ x : ZMod (3 ^ (N + 4)),
      vMinSyrMeasureP 0 p (N + 4) x = C4 * ∑ J ∈ I4, W4 J * T4 J x := by
    intro x
    have hstep_eq : ∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
        vMinMarkovOpP 0 p m f = fun y => (1 - r ^ (2 * 3 ^ m))⁻¹ *
          ∑ j ∈ Finset.range (2 * 3 ^ m), p * r ^ j * shiftStepTermW12 m j f y := by
      intro m f; funext y; unfold vMinMarkovOpP shiftStepTermW12
      congr 1; refine Finset.sum_congr rfl fun j _ => by simp only [zero_add]; rfl
    change vMinMarkovOpP 0 p (N + 3)
      (vMinMarkovOpP 0 p (N + 2)
        (vMinMarkovOpP 0 p (N + 1)
          (vMinMarkovOpP 0 p N (vMinSyrMeasureP 0 p N)))) x = _
    rw [hstep_eq (N + 3)]
    have h1 : ∀ j0 : ℕ, shiftStepTermW12 (N + 3) j0
        (vMinMarkovOpP 0 p (N + 2) (vMinMarkovOpP 0 p (N + 1) (vMinMarkovOpP 0 p N (vMinSyrMeasureP 0 p N)))) x =
        d1⁻¹ * ∑ j1 ∈ Finset.range M1, p * r ^ j1 *
          (d2⁻¹ * ∑ j2 ∈ Finset.range M2, p * r ^ j2 *
            (d3⁻¹ * ∑ j3 ∈ Finset.range M3, p * r ^ j3 * T4 (((j0, j1), j2), j3) x)) := by
      have hsmul_fn : ∀ (m j : ℕ) (c : ℝ) (f : ZMod (3 ^ m) → ℝ),
          shiftStepTermW12 m j (fun u => c * f u) = fun y => c * shiftStepTermW12 m j f y :=
        fun m j c f => funext fun y => shiftStepTerm_smul_w12 m j c f y
      have hsum_fn : ∀ (m j : ℕ) (s : Finset ℕ) (F : ℕ → ZMod (3 ^ m) → ℝ),
          shiftStepTermW12 m j (fun u => ∑ i ∈ s, F i u) = fun y => ∑ i ∈ s, shiftStepTermW12 m j (F i) y :=
        fun m j s F => funext fun y => shiftStepTerm_sum_w12 m j s F y
      intro j0
      rw [hstep_eq (N + 2), shiftStepTerm_smul_w12, shiftStepTerm_sum_w12]
      congr 1; refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [shiftStepTerm_smul_w12]; congr 1
      rw [hstep_eq (N + 1), hsmul_fn, shiftStepTerm_smul_w12]
      rw [hsum_fn (N + 2) j1 (Finset.range (2 * 3 ^ (N + 1)))
        (fun j2 y => p * r ^ j2 * shiftStepTermW12 (N + 1) j2 (vMinMarkovOpP 0 p N (vMinSyrMeasureP 0 p N)) y),
        shiftStepTerm_sum_w12]
      congr 1; refine Finset.sum_congr rfl fun j2 _ => ?_
      rw [hsmul_fn, shiftStepTerm_smul_w12]; congr 1
      rw [hstep_eq N, hsmul_fn, hsmul_fn, shiftStepTerm_smul_w12]
      rw [hsum_fn (N + 1) j2 (Finset.range (2 * 3 ^ N)) (fun j3 y => p * r ^ j3 * shiftStepTermW12 N j3 (vMinSyrMeasureP 0 p N) y),
        hsum_fn (N + 2) j1 (Finset.range (2 * 3 ^ N)) (fun j3 y => shiftStepTermW12 (N + 1) j2 (fun z => p * r ^ j3 * shiftStepTermW12 N j3 (vMinSyrMeasureP 0 p N) z) y),
        shiftStepTerm_sum_w12]
      congr 1; refine Finset.sum_congr rfl fun j3 _ => ?_
      rw [hsmul_fn, hsmul_fn, shiftStepTerm_smul_w12]
    simp_rw [h1]
    dsimp only [I4, C4, W4]
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j0 _ => Finset.sum_congr rfl fun j1 _ =>
      Finset.sum_congr rfl fun j2 _ => Finset.sum_congr rfl fun j3 _ => ?_
    rw [pow_add, pow_add, pow_add]; ring
  -- Collision pair jA = (((2, 1), 0), 1) and jB = (((0, 4), 0), 0) inside I4!
  let jA : (((ℕ × ℕ) × ℕ) × ℕ) := (((2, 1), 0), 1)
  let jB : (((ℕ × ℕ) × ℕ) × ℕ) := (((0, 4), 0), 0)
  have h3N : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by decide)
  have h3N1 : 3 ≤ 3 ^ (N + 1) := by rw [pow_succ']; omega
  have h3N2 : 9 ≤ 3 ^ (N + 2) := by rw [pow_succ']; omega
  have h3N3 : 27 ≤ 3 ^ (N + 3) := by rw [pow_succ']; omega
  have hM3 : 2 ≤ M3 := by dsimp only [M3]; omega
  have hM2 : 6 ≤ M2 := by dsimp only [M2]; omega
  have hM1 : 18 ≤ M1 := by dsimp only [M1]; omega
  have hM0 : 54 ≤ M0 := by dsimp only [M0]; omega
  have hjA_mem : jA ∈ I4 := by
    dsimp only [I4, jA]
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    dsimp only
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hjB_mem : jB ∈ I4 := by
    dsimp only [I4, jB]
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product,
      Finset.mem_range, Finset.mem_range, Finset.mem_range, Finset.mem_range]
    dsimp only
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hjAB_ne : jA ≠ jB := by decide
  -- Pointwise superadditivity keeping the (jA, jB) pair grouped!
  let bonus : ZMod (3 ^ (N + 4)) → ℝ := fun x =>
    (W4 jA * T4 jA x + W4 jB * T4 jB x) ^ q - (W4 jA * T4 jA x) ^ q - (W4 jB * T4 jB x) ^ q
  have hbonus_nn : ∀ x, 0 ≤ bonus x := by
    intro x; dsimp only [bonus]
    have hpair := finset_sum_rpow_le_rpow_sum_w12 ({0, 1} : Finset ℕ)
      (fun i => if i = 0 then W4 jA * T4 jA x else W4 jB * T4 jB x) hq
      (fun i _ => by split_ifs; exact mul_nonneg (hW4_nn _) (hT4_nn _ _); exact mul_nonneg (hW4_nn _) (hT4_nn _ _))
    simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), ↓reduceIte,
      show (1 : ℕ) ≠ 0 by decide] at hpair
    linarith
  have hpt_super : ∀ x : ZMod (3 ^ (N + 4)),
      C4 ^ q * (∑ J ∈ I4, (W4 J) ^ q * (T4 J x) ^ q) + bonus x ≤
      (vMinSyrMeasureP 0 p (N + 4) x) ^ q := by
    intro x
    set rest := I4.erase jB |>.erase jA
    have hjA_not_rest : jA ∉ rest := Finset.notMem_erase _ _
    have hjB_not_rest : jB ∉ rest := fun h => Finset.notMem_erase jB I4 (Finset.mem_of_mem_erase h)
    have hjA_in_eraseB : jA ∈ I4.erase jB := Finset.mem_erase.mpr ⟨hjAB_ne, hjA_mem⟩
    have hsum_split : ∀ F : (((ℕ × ℕ) × ℕ) × ℕ) → ℝ,
        ∑ J ∈ I4, F J = F jA + F jB + ∑ J ∈ rest, F J := by
      intro F
      rw [← Finset.add_sum_erase I4 F hjB_mem, ← Finset.add_sum_erase (I4.erase jB) F hjA_in_eraseB]
      ring
    -- Apply finset_sum_rpow_le_rpow_sum_w12 on Option (((ℕ × ℕ) × ℕ) × ℕ) with None = paired, Some J = rest!
    let S_opt : Finset (Option (((ℕ × ℕ) × ℕ) × ℕ)) := insert none (rest.image some)
    let a_opt : Option (((ℕ × ℕ) × ℕ) × ℕ) → ℝ := fun o =>
      match o with
      | none => W4 jA * T4 jA x + W4 jB * T4 jB x
      | some J => W4 J * T4 J x
    have hnone_not : none ∉ rest.image some := by simp
    have hsum_opt : ∑ o ∈ S_opt, a_opt o = ∑ J ∈ I4, W4 J * T4 J x := by
      dsimp only [S_opt]
      rw [Finset.sum_insert hnone_not, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h), hsum_split]
    have hsum_opt_q : ∑ o ∈ S_opt, (a_opt o) ^ q =
        (∑ J ∈ I4, (W4 J) ^ q * (T4 J x) ^ q) + bonus x := by
      dsimp only [S_opt, bonus]
      rw [Finset.sum_insert hnone_not, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h),
        hsum_split (fun J => (W4 J) ^ q * (T4 J x) ^ q)]
      have hterm : ∀ J ∈ rest, (a_opt (some J)) ^ q = (W4 J) ^ q * (T4 J x) ^ q := fun J _ =>
        Real.mul_rpow (hW4_nn J) (hT4_nn J x)
      rw [Finset.sum_congr rfl hterm, Real.mul_rpow (hW4_nn jA) (hT4_nn jA x),
        Real.mul_rpow (hW4_nn jB) (hT4_nn jB x)]
      dsimp only [a_opt]; ring
    have ha_nn : ∀ o ∈ S_opt, 0 ≤ a_opt o := by
      intro o _
      cases o with
      | none => exact add_nonneg (mul_nonneg (hW4_nn _) (hT4_nn _ _)) (mul_nonneg (hW4_nn _) (hT4_nn _ _))
      | some J => exact mul_nonneg (hW4_nn J) (hT4_nn J x)
    have hsuper_opt := finset_sum_rpow_le_rpow_sum_w12 S_opt a_opt hq ha_nn
    rw [hsum_opt, hsum_opt_q] at hsuper_opt
    have hC4q_ge1 : 1 ≤ C4 ^ q := Real.one_le_rpow hC4_ge1 hq0.le
    rw [hexp4 x, Real.mul_rpow (by linarith)
      (Finset.sum_nonneg fun J _ => mul_nonneg (hW4_nn J) (hT4_nn J x))]
    have h1 := mul_le_mul_of_nonneg_left hsuper_opt (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ C4) q)
    rw [mul_add] at h1
    have h2 : bonus x ≤ C4 ^ q * bonus x := by
      calc bonus x = 1 * bonus x := (one_mul _).symm
        _ ≤ C4 ^ q * bonus x := mul_le_mul_of_nonneg_right hC4q_ge1 (hbonus_nn x)
    exact le_trans (add_le_add le_rfl h2) h1
  -- Sum hpt_super over x : ZMod (3^(N+4))!
  have hT4_sum : ∀ J : (((ℕ × ℕ) × ℕ) × ℕ),
      ∑ x : ZMod (3 ^ (N + 4)), (T4 J x) ^ q = ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP 0 p N u) ^ q := by
    intro J; dsimp only [T4]
    rw [sum_shiftStepTerm_rpow_w12 (N + 3) J.1.1.1 hq0,
      sum_shiftStepTerm_rpow_w12 (N + 2) J.1.1.2 hq0,
      sum_shiftStepTerm_rpow_w12 (N + 1) J.1.2 hq0,
      sum_shiftStepTerm_rpow_w12 N J.2 hq0]
  have hmain_ge : (p ^ q / (1 - r ^ q)) ^ 4 * ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP 0 p N u) ^ q ≤
      C4 ^ q * ∑ x : ZMod (3 ^ (N + 4)), ∑ J ∈ I4, (W4 J) ^ q * (T4 J x) ^ q := by
    have hswap : ∑ x : ZMod (3 ^ (N + 4)), ∑ J ∈ I4, (W4 J) ^ q * (T4 J x) ^ q =
        (∑ J ∈ I4, (W4 J) ^ q) * ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP 0 p N u) ^ q := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hT4_sum, ← Finset.sum_mul]
    rw [hswap, ← mul_assoc]
    have hsum_nn : 0 ≤ ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP 0 p N u) ^ q :=
      Finset.sum_nonneg fun u _ => Real.rpow_nonneg (hnn u) q
    refine mul_le_mul_of_nonneg_right ?_ hsum_nn
    -- Factor ∑_{J ∈ I4} (W4 J)^q into 4 geometric sums!
    have hfactor : ∑ J ∈ I4, (W4 J) ^ q =
        (∑ j0 ∈ Finset.range M0, (p * r ^ j0) ^ q) *
        (∑ j1 ∈ Finset.range M1, (p * r ^ j1) ^ q) *
        (∑ j2 ∈ Finset.range M2, (p * r ^ j2) ^ q) *
        (∑ j3 ∈ Finset.range M3, (p * r ^ j3) ^ q) := by
      dsimp only [I4, W4]
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
      have hterm : ∀ j0 j1 j2 j3 : ℕ,
          (p ^ 4 * r ^ (j0 + j1 + j2 + j3)) ^ q =
          (p * r ^ j0) ^ q * (p * r ^ j1) ^ q * (p * r ^ j2) ^ q * (p * r ^ j3) ^ q := by
        intro j0 j1 j2 j3
        rw [← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1; rw [pow_add, pow_add, pow_add]; ring
      simp_rw [hterm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
    have hC4_fac : C4 ^ q = d0⁻¹ ^ q * d1⁻¹ ^ q * d2⁻¹ ^ q * d3⁻¹ ^ q := by
      have h0 : 0 ≤ d0⁻¹ := inv_nonneg.mpr hd_pos.1.le
      have h1 : 0 ≤ d1⁻¹ := inv_nonneg.mpr hd_pos.2.1.le
      have h2 : 0 ≤ d2⁻¹ := inv_nonneg.mpr hd_pos.2.2.1.le
      have h3 : 0 ≤ d3⁻¹ := inv_nonneg.mpr hd_pos.2.2.2.le
      dsimp only [C4]
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg h0 h1) h2) h3,
        Real.mul_rpow (mul_nonneg h0 h1) h2, Real.mul_rpow h0 h1]
    have hone_step : ∀ M : ℕ, 0 < M →
        p ^ q / (1 - r ^ q) ≤ (1 - r ^ M)⁻¹ ^ q * ∑ j ∈ Finset.range M, (p * r ^ j) ^ q := by
      intro M hM_pos
      have hrM_pos : 0 < r ^ M := pow_pos hr0 M
      have hrM_lt1 : r ^ M < 1 := pow_lt_one₀ hr0.le hr1 hM_pos.ne'
      have hden_pos : 0 < 1 - r ^ M := by linarith
      have hrq_lt1 : r ^ q < 1 := Real.rpow_lt_one hr0.le hr1 hq0
      have hden_q_pos : 0 < 1 - r ^ q := by linarith
      have hgeom : ∑ j ∈ Finset.range M, (p * r ^ j) ^ q = p ^ q * ((1 - (r ^ M) ^ q) / (1 - r ^ q)) := by
        have ht : ∀ j ∈ Finset.range M, (p * r ^ j) ^ q = p ^ q * (r ^ q) ^ j := fun j _ => by
          rw [Real.mul_rpow hp0.le (pow_nonneg hr0.le j), ← Real.rpow_natCast r j,
            ← Real.rpow_mul hr0.le, mul_comm (j : ℝ) q, Real.rpow_mul hr0.le, Real.rpow_natCast]
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum, geom_sum_eq hrq_lt1.ne]
        have hpowM : (r ^ q) ^ M = (r ^ M) ^ q := by
          rw [← Real.rpow_natCast (r ^ q) M, ← Real.rpow_mul hr0.le, mul_comm q (M : ℝ),
            Real.rpow_mul hr0.le, Real.rpow_natCast]
        rw [hpowM, ← neg_div_neg_eq, neg_sub, neg_sub]
      have hpref : 1 ≤ (1 - r ^ M)⁻¹ ^ q * (1 - (r ^ M) ^ q) := by
        have h1 : (1 - r ^ M) ^ q ≤ 1 - r ^ M := by
          calc (1 - r ^ M) ^ q ≤ (1 - r ^ M) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge' hden_pos.le (by linarith) (by norm_num) hq
            _ = 1 - r ^ M := Real.rpow_one _
        have h2 : (r ^ M) ^ q ≤ r ^ M := by
          calc (r ^ M) ^ q ≤ (r ^ M) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge' hrM_pos.le hrM_lt1.le (by norm_num) hq
            _ = r ^ M := Real.rpow_one _
        rw [Real.inv_rpow hden_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hden_pos q)]
        linarith
      rw [hgeom]
      have hre : (1 - r ^ M)⁻¹ ^ q * (p ^ q * ((1 - (r ^ M) ^ q) / (1 - r ^ q))) =
          ((1 - r ^ M)⁻¹ ^ q * (1 - (r ^ M) ^ q)) * (p ^ q / (1 - r ^ q)) := by ring
      rw [hre]
      have hfn : 0 ≤ p ^ q / (1 - r ^ q) := div_nonneg (Real.rpow_nonneg hp0.le q) hden_q_pos.le
      calc p ^ q / (1 - r ^ q) = 1 * (p ^ q / (1 - r ^ q)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hpref hfn
    have h0 := hone_step M0 (by dsimp only [M0]; positivity)
    have h1 := hone_step M1 (by dsimp only [M1]; positivity)
    have h2 := hone_step M2 (by dsimp only [M2]; positivity)
    have h3 := hone_step M3 (by dsimp only [M3]; positivity)
    have hfn : 0 ≤ p ^ q / (1 - r ^ q) :=
      div_nonneg (Real.rpow_nonneg hp0.le q) (by have := Real.rpow_lt_one hr0.le hr1 hq0; linarith)
    rw [hC4_fac, hfactor]
    have hrearr :
        d0⁻¹ ^ q * d1⁻¹ ^ q * d2⁻¹ ^ q * d3⁻¹ ^ q *
          ((∑ j0 ∈ Finset.range M0, (p * r ^ j0) ^ q) * (∑ j1 ∈ Finset.range M1, (p * r ^ j1) ^ q) *
            (∑ j2 ∈ Finset.range M2, (p * r ^ j2) ^ q) * (∑ j3 ∈ Finset.range M3, (p * r ^ j3) ^ q)) =
        (d0⁻¹ ^ q * ∑ j0 ∈ Finset.range M0, (p * r ^ j0) ^ q) *
        (d1⁻¹ ^ q * ∑ j1 ∈ Finset.range M1, (p * r ^ j1) ^ q) *
        (d2⁻¹ ^ q * ∑ j2 ∈ Finset.range M2, (p * r ^ j2) ^ q) *
        (d3⁻¹ ^ q * ∑ j3 ∈ Finset.range M3, (p * r ^ j3) ^ q) := by ring
    rw [hrearr]
    have h01 := mul_le_mul h0 h1 hfn (le_trans hfn h0)
    have h012 := mul_le_mul h01 h2 hfn (le_trans (mul_nonneg hfn hfn) h01)
    have h0123 := mul_le_mul h012 h3 hfn (le_trans (mul_nonneg (mul_nonneg hfn hfn) hfn) h012)
    have hpow4 : (p ^ q / (1 - r ^ q)) ^ 4 =
        (p ^ q / (1 - r ^ q)) * (p ^ q / (1 - r ^ q)) * (p ^ q / (1 - r ^ q)) * (p ^ q / (1 - r ^ q)) := by ring
    rw [hpow4]; exact h0123
  -- Lower bound ∑ x, bonus x by restricting to the 3^N collision points x_u = inv2^4 * (81 * u.val + 55)!
  let xOf : ZMod (3 ^ N) → ZMod (3 ^ (N + 4)) := fun u =>
    (inv2ModThreePow (N + 4)) ^ 4 * (81 * (u.val : ZMod (3 ^ (N + 4))) + 55)
  have hxOf_inj : Function.Injective xOf := by
    intro u₁ u₂ hEq
    have hmul := congrArg ((2 : ZMod (3 ^ (N + 4))) ^ 4 * ·) hEq
    have h2i4 : (2 : ZMod (3 ^ (N + 4))) ^ 4 * (inv2ModThreePow (N + 4)) ^ 4 = 1 := by
      rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
    dsimp only [xOf] at hmul
    rw [← mul_assoc, h2i4, one_mul, ← mul_assoc, h2i4, one_mul] at hmul
    have hnat : ((81 * u₁.val + 55 : ℕ) : ZMod (3 ^ (N + 4))) =
        ((81 * u₂.val + 55 : ℕ) : ZMod (3 ^ (N + 4))) := by push_cast; exact hmul
    have h3p4 : 3 ^ (N + 4) = 81 * 3 ^ N := by rw [pow_add, show (3 ^ 4 : ℕ) = 81 by decide]; ring
    have hlt1 : 81 * u₁.val + 55 < 3 ^ (N + 4) := by have := u₁.val_lt; omega
    have hlt2 : 81 * u₂.val + 55 < 3 ^ (N + 4) := by have := u₂.val_lt; omega
    have hv := congrArg ZMod.val hnat
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
    exact ZMod.val_injective _ (by omega)
  have hbonus_sum_ge : ((2 : ℝ) ^ q - 2) * (p ^ 4 * r ^ 4) ^ q *
      ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP 0 p N u) ^ q ≤
      ∑ x : ZMod (3 ^ (N + 4)), bonus x := by
    have hsub : ∑ u : ZMod (3 ^ N), bonus (xOf u) ≤ ∑ x : ZMod (3 ^ (N + 4)), bonus x := by
      rw [← Finset.sum_image (fun u₁ _ u₂ _ h => hxOf_inj h)]
      exact Finset.sum_le_univ_sum_of_nonneg hbonus_nn
    have heval_u : ∀ u : ZMod (3 ^ N),
        bonus (xOf u) = ((2 : ℝ) ^ q - 2) * (p ^ 4 * r ^ 4) ^ q * (vMinSyrMeasureP 0 p N u) ^ q := by
      intro u
      have hA := shift_four_step_collision_eval_w12 N 2 1 0 1 (vMinSyrMeasureP 0 p N) u
      have hB := shift_four_step_collision_eval_w12 N 0 4 0 0 (vMinSyrMeasureP 0 p N) u
      dsimp only at hA hB
      have hTA : T4 jA (xOf u) = vMinSyrMeasureP 0 p N u := by
        have h55 : ((27 + 9 * 2 ^ 1 + 3 * 2 ^ (0 + 1) + 2 ^ (1 + 0 + 1) : ℕ) : ZMod (3 ^ (N + 4))) = 55 := by
          norm_num
        rw [show 2 + 1 + 0 + 1 = 4 by decide, h55] at hA
        exact hA
      have hTB : T4 jB (xOf u) = vMinSyrMeasureP 0 p N u := by
        have h55 : ((27 + 9 * 2 ^ 0 + 3 * 2 ^ (0 + 0) + 2 ^ (4 + 0 + 0) : ℕ) : ZMod (3 ^ (N + 4))) = 55 := by
          norm_num
        rw [show 0 + 4 + 0 + 0 = 4 by decide, h55] at hB
        exact hB
      have hWA : W4 jA = p ^ 4 * r ^ 4 := rfl
      have hWB : W4 jB = p ^ 4 * r ^ 4 := rfl
      dsimp only [bonus]
      rw [hTA, hTB, hWA, hWB]
      set z : ℝ := p ^ 4 * r ^ 4 * vMinSyrMeasureP 0 p N u
      have hz_nn : 0 ≤ z := mul_nonneg (by positivity) (hnn u)
      rw [show z + z = 2 * z by ring, Real.mul_rpow (by norm_num) hz_nn,
        Real.mul_rpow (by positivity) (hnn u)]
      ring
    rw [Finset.sum_congr rfl (fun u _ => heval_u u), ← Finset.mul_sum] at hsub
    exact hsub
  -- Combine main sum + bonus sum and multiply by (3^(N+4))^(q - 1) = 81^(q - 1) * (3^N)^(q - 1)!
  have hcomb : ((p ^ q / (1 - r ^ q)) ^ 4 + ((2 : ℝ) ^ q - 2) * (p ^ 4 * r ^ 4) ^ q) *
      ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP 0 p N u) ^ q ≤
      ∑ x : ZMod (3 ^ (N + 4)), (vMinSyrMeasureP 0 p (N + 4) x) ^ q := by
    have hsum_all := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt_super x)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
    linarith [hmain_ge, hbonus_sum_ge]
  rw [vMinSyrLqP_eq_three_pow_mul_sum_w12 0 N hp0 hp1,
    vMinSyrLqP_eq_three_pow_mul_sum_w12 0 (N + 4) hp0 hp1]
  have h3p4 : ((3 ^ (N + 4) : ℕ) : ℝ) ^ (q - 1) = (81 : ℝ) ^ (q - 1) * ((3 ^ N : ℕ) : ℝ) ^ (q - 1) := by
    rw [pow_add, show (3 ^ 4 : ℕ) = 81 by decide, Nat.cast_mul, Nat.cast_ofNat, mul_comm,
      Real.mul_rpow (by norm_num) (by positivity)]
  rw [h3p4]
  have h81_eq : (81 : ℝ) ^ (q - 1) = ((3 : ℝ) ^ (q - 1)) ^ 4 := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (q - 1)) 4, ← Real.rpow_mul (by norm_num),
      Nat.cast_ofNat, mul_comm (q - 1) 4, Real.rpow_mul (by norm_num),
      show (3 : ℝ) ^ (4 : ℝ) = 81 by norm_num]
  have hlhs_eq :
      ((lqCriticalLambda 3 p q) ^ 4 +
        (81 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q - 2) * (p ^ 4 * (1 - p) ^ 4) ^ q) *
        (((3 ^ N : ℕ) : ℝ) ^ (q - 1) * ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP 0 p N u) ^ q) =
      ((81 : ℝ) ^ (q - 1) * ((3 ^ N : ℕ) : ℝ) ^ (q - 1)) *
        (((p ^ q / (1 - r ^ q)) ^ 4 + ((2 : ℝ) ^ q - 2) * (p ^ 4 * r ^ 4) ^ q) *
          ∑ u : ZMod (3 ^ N), (vMinSyrMeasureP 0 p N u) ^ q) := by
    unfold lqCriticalLambda; dsimp only [r]
    rw [mul_div_assoc, mul_pow, ← h81_eq]; ring
  rw [hlhs_eq]
  exact mul_le_mul_of_nonneg_left hcomb (by positivity)

private theorem rpow_le_one_add_mul_sub_one_w12 {a t : ℝ} (ha : 0 < a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a ^ t ≤ 1 + t * (a - 1) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log a))
    (by linarith : 0 ≤ 1 - t) ht0 (by ring : (1 - t) + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_log ha] at hconv
  rw [Real.rpow_def_of_pos ha, mul_comm]
  linarith

/-- **RIGOROUS `SHIFT` (`v_min = 0`) `L^q` BLOWUP STRICTLY BELOW `q = 2` (`[JP1A]`)**:
Using the single exact `4`-step affine collision `(2, 1, 0, 1) ~ (0, 4, 0, 0)` (`S_4 = 4, W_4 = 55`):
1. **Exact `4`-step collision superadditivity (`∀ N, p ∈ (0, 1), q ≥ 1`)**:
   `((Λ_q(3, p))^4 + 81^{q - 1} (2^q - 2) (p^4 (1 - p)^4)^q) · E[(h_N^{(SHIFT, p)})^q] ≤ E[(h_{N+4}^{(SHIFT, p)})^q]`.
2. **Strict sub-`2` exponential blowup at critical `p = 1 / 2`**:
   For EVERY `q ∈ [1999 / 1000, 2]`, the `4`-step growth factor exceeds **`1001 / 1000 > 1`**,
   and therefore for **EVERY `q ≥ 1999 / 1000` (strictly below `2`!)**, `vMinSyrLqP 0 (1 / 2) q N → +∞` exponentially!
   This rigorously proves that `SHIFT` (`v_min = 0`) violates Tao's `L^q` boundedness STRICTLY INSIDE `(1, 2)`! -/
theorem shift_rigorous_lq_blowup_strictly_below_two :
    (∀ (N : ℕ) {p q : ℝ}, 0 < p → p < 1 → 1 ≤ q →
      ((lqCriticalLambda 3 p q) ^ 4 +
        (81 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q - 2) * (p ^ 4 * (1 - p) ^ 4) ^ q) *
        vMinSyrLqP 0 p q N ≤
      vMinSyrLqP 0 p q (N + 4)) ∧
    (∀ {q : ℝ}, 1999 / 1000 ≤ q → q ≤ 2 →
      1001 / 1000 < (lqCriticalLambda 3 (1 / 2) q) ^ 4 +
        (81 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q - 2) * ((1 / 2 : ℝ) ^ 4 * (1 - 1 / 2) ^ 4) ^ q) ∧
    (∀ {q : ℝ}, 1999 / 1000 ≤ q → ∀ B : ℝ, ∃ N : ℕ, B < vMinSyrLqP 0 (1 / 2) q N) := by
  have hsuper4 : ∀ (N : ℕ) {p q : ℝ}, 0 < p → p < 1 → 1 ≤ q →
      ((lqCriticalLambda 3 p q) ^ 4 +
        (81 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q - 2) * (p ^ 4 * (1 - p) ^ 4) ^ q) *
        vMinSyrLqP 0 p q N ≤
      vMinSyrLqP 0 p q (N + 4) := fun N {_p _q} hp0 hp1 hq =>
    shift_four_step_collision_superadd_w12 N hp0 hp1 hq
  have hgt : ∀ {q : ℝ}, 1999 / 1000 ≤ q → q ≤ 2 →
      1001 / 1000 < (lqCriticalLambda 3 (1 / 2) q) ^ 4 +
        (81 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q - 2) * ((1 / 2 : ℝ) ^ 4 * (1 - 1 / 2) ^ 4) ^ q := by
    intro q hq_lo hq_hi
    set t : ℝ := 2 - q
    have ht0 : 0 ≤ t := by dsimp only [t]; linarith
    have ht_le : t ≤ 1 / 1000 := by dsimp only [t]; linarith
    have ht1 : t ≤ 1 := by linarith
    -- Bound 1: lqCriticalLambda 3 (1/2) q ≥ 3000 / 3001!
    have hlam_ge : 3000 / 3001 ≤ lqCriticalLambda 3 (1 / 2) q := by
      rw [lqCriticalLambda_half_eq_w12 3 q (by norm_num)]
      have h3_eq : (3 : ℝ) ^ (q - 1) = 3 * ((3 : ℝ) ^ t)⁻¹ := by
        rw [← Real.rpow_neg (by norm_num), show (3 : ℝ) * (3 : ℝ) ^ (-t) = (3 : ℝ) ^ (1 : ℝ) * (3 : ℝ) ^ (-t) by rw [Real.rpow_one],
          ← Real.rpow_add (by norm_num), show (1 : ℝ) + -t = q - 1 by dsimp only [t]; ring]
      have h2_eq : (2 : ℝ) ^ q = 4 * ((2 : ℝ) ^ t)⁻¹ := by
        rw [← Real.rpow_neg (by norm_num),
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num), show (2 : ℝ) + -t = q by dsimp only [t]; ring]
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
      have h3t_pos : (0 : ℝ) < (3 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
      have h32_bound : (3 / 2 : ℝ) ^ t ≤ 1 + t / 2 := by
        have h := rpow_le_one_add_mul_sub_one_w12 (by norm_num : (0 : ℝ) < 3 / 2) ht0 ht1
        linarith
      have hhalf_bound : (1 / 2 : ℝ) ^ t ≤ 1 - t / 2 := by
        have h := rpow_le_one_add_mul_sub_one_w12 (by norm_num : (0 : ℝ) < 1 / 2) ht0 ht1
        linarith
      have h2t_ge : 1 + t / 2 ≤ (2 : ℝ) ^ t := by
        have hinv : (1 / 2 : ℝ) ^ t = ((2 : ℝ) ^ t)⁻¹ := by rw [one_div, Real.inv_rpow (by norm_num)]
        rw [hinv] at hhalf_bound
        have h1mt_pos : 0 < 1 - t / 2 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hhalf_bound h2t_pos.le
        rw [mul_inv_cancel₀ h2t_pos.ne'] at hmul
        have hsq : (1 + t / 2) * (1 - t / 2) ≤ 1 := by nlinarith
        nlinarith
      have h23_eq : (2 : ℝ) ^ t / (3 : ℝ) ^ t = ((3 / 2 : ℝ) ^ t)⁻¹ := by
        rw [Real.div_rpow (by norm_num) (by norm_num), inv_div]
      have h4m2_pos : 0 < 4 - (2 : ℝ) ^ t := by
        have h2t_le : (2 : ℝ) ^ t ≤ 1 + t := by
          have := rpow_le_one_add_mul_sub_one_w12 (by norm_num : (0 : ℝ) < 2) ht0 ht1; linarith
        linarith
      have hrew : (3 : ℝ) ^ (q - 1) / ((2 : ℝ) ^ q - 1) =
          3 * ((3 / 2 : ℝ) ^ t)⁻¹ / (4 - (2 : ℝ) ^ t) := by
        rw [h3_eq, h2_eq, ← h23_eq]
        have hne1 : 4 * ((2 : ℝ) ^ t)⁻¹ - 1 ≠ 0 := by
          intro h0
          have : 4 - (2 : ℝ) ^ t = 0 := by
            have := congrArg (· * (2 : ℝ) ^ t) h0
            simp only [sub_mul, mul_assoc, inv_mul_cancel₀ h2t_pos.ne', mul_one, one_mul, zero_mul] at this
            exact this
          linarith
        field_simp [h2t_pos.ne', h3t_pos.ne', h4m2_pos.ne', hne1]
      rw [hrew]
      have h32_pos : 0 < (3 / 2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
      have hprod_le : (3 / 2 : ℝ) ^ t * (4 - (2 : ℝ) ^ t) ≤ 3001 / 1000 := by
        have h1 : 4 - (2 : ℝ) ^ t ≤ 3 - t / 2 := by linarith
        have h2 : (3 / 2 : ℝ) ^ t * (4 - (2 : ℝ) ^ t) ≤ (1 + t / 2) * (3 - t / 2) :=
          mul_le_mul h32_bound h1 h4m2_pos.le (by linarith)
        nlinarith
      conv_rhs => rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
      have hden_pos : 0 < (3 / 2 : ℝ) ^ t * (4 - (2 : ℝ) ^ t) := mul_pos h32_pos h4m2_pos
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3001) hden_pos]
      linarith
    -- Bound 2: bonus ≥ (81 / 65536) * (1998 / 1001)!
    have hbonus_ge : (81 / 65536 : ℝ) * (1998 / 1001) ≤
        (81 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q - 2) * ((1 / 2 : ℝ) ^ 4 * (1 - 1 / 2) ^ 4) ^ q := by
      have h256 : (1 / 2 : ℝ) ^ 4 * (1 - 1 / 2) ^ 4 = (256 : ℝ)⁻¹ := by norm_num
      rw [h256]
      have h81_eq : (81 : ℝ) ^ (q - 1) = 81 * ((81 : ℝ) ^ t)⁻¹ := by
        rw [← Real.rpow_neg (by norm_num),
          show (81 : ℝ) * (81 : ℝ) ^ (-t) = (81 : ℝ) ^ (1 : ℝ) * (81 : ℝ) ^ (-t) by rw [Real.rpow_one],
          ← Real.rpow_add (by norm_num), show (1 : ℝ) + -t = q - 1 by dsimp only [t]; ring]
      have h256_eq : ((256 : ℝ)⁻¹) ^ q = (65536 : ℝ)⁻¹ * (256 : ℝ) ^ t := by
        rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
          show (65536 : ℝ)⁻¹ = (256 : ℝ) ^ (-2 : ℝ) by
            rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num,
          ← Real.rpow_add (by norm_num), show (-2 : ℝ) + t = -q by dsimp only [t]; ring]
      have h2q_eq : (2 : ℝ) ^ q = 4 * ((2 : ℝ) ^ t)⁻¹ := by
        rw [← Real.rpow_neg (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num), show (2 : ℝ) + -t = q by dsimp only [t]; ring]
      rw [h81_eq, h256_eq, h2q_eq]
      have hratio_ge1 : 1 ≤ ((81 : ℝ) ^ t)⁻¹ * (256 : ℝ) ^ t := by
        rw [← Real.inv_rpow (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
        exact Real.one_le_rpow (by norm_num) ht0
      have h2t_le : (2 : ℝ) ^ t ≤ 1001 / 1000 := by
        have h := rpow_le_one_add_mul_sub_one_w12 (by norm_num : (0 : ℝ) < 2) ht0 ht1
        linarith
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
      have h4_ge : 1998 / 1001 ≤ 4 * ((2 : ℝ) ^ t)⁻¹ - 2 := by
        have hinv : 1000 / 1001 ≤ ((2 : ℝ) ^ t)⁻¹ := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1001)]
          rw [le_inv_mul_iff₀ h2t_pos]
          -- Wait: 1000 ≤ 1001 * ((2)^t)⁻¹ ↔ 1000 * 2^t ≤ 1001!
          linarith
        linarith
      have hrearr :
          81 * ((81 : ℝ) ^ t)⁻¹ * (4 * ((2 : ℝ) ^ t)⁻¹ - 2) * ((65536 : ℝ)⁻¹ * (256 : ℝ) ^ t) =
          (81 / 65536 : ℝ) * (((81 : ℝ) ^ t)⁻¹ * (256 : ℝ) ^ t) * (4 * ((2 : ℝ) ^ t)⁻¹ - 2) := by ring
      rw [hrearr]
      calc (81 / 65536 : ℝ) * (1998 / 1001)
          = (81 / 65536 : ℝ) * 1 * (1998 / 1001) := by ring
        _ ≤ (81 / 65536 : ℝ) * (((81 : ℝ) ^ t)⁻¹ * (256 : ℝ) ^ t) * (4 * ((2 : ℝ) ^ t)⁻¹ - 2) := by
            have hstep1 : (81 / 65536 : ℝ) * 1 ≤ (81 / 65536 : ℝ) * (((81 : ℝ) ^ t)⁻¹ * (256 : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left hratio_ge1 (by norm_num)
            exact mul_le_mul hstep1 h4_ge (by norm_num) (by positivity)
    have hpow4_ge : (3000 / 3001 : ℝ) ^ 4 ≤ (lqCriticalLambda 3 (1 / 2) q) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hlam_ge 4
    have hnum : (1001 / 1000 : ℝ) < (3000 / 3001 : ℝ) ^ 4 + (81 / 65536 : ℝ) * (1998 / 1001) := by norm_num
    linarith
  refine ⟨hsuper4, hgt, ?_⟩
  intro q hq_lo B
  by_cases hq2 : q ≤ 2
  · set C : ℝ := (lqCriticalLambda 3 (1 / 2) q) ^ 4 +
        (81 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q - 2) * ((1 / 2 : ℝ) ^ 4 * (1 - 1 / 2) ^ 4) ^ q
    have hC_gt1 : 1 < C := lt_trans (by norm_num : (1 : ℝ) < 1001 / 1000) (hgt hq_lo hq2)
    have hstep_k : ∀ k : ℕ, C ^ k ≤ vMinSyrLqP 0 (1 / 2) q (4 * k) := by
      intro k
      induction k with
      | zero =>
          rw [pow_zero, mul_zero]; unfold vMinSyrLqP vMinSyrMeasureP
          have h1 : (Finset.univ : Finset (ZMod (3 ^ 0))) = {0} := by decide
          rw [h1]; simp
      | succ k ih =>
          rw [show 4 * (k + 1) = 4 * k + 4 by ring, pow_succ']
          exact le_trans (mul_le_mul_of_nonneg_left ih (by linarith))
            (hsuper4 (4 * k) (by norm_num) (by norm_num) (by linarith))
    obtain ⟨k, hk⟩ := exists_pow_gt_of_one_lt_w12 hC_gt1 B
    exact ⟨4 * k, lt_of_lt_of_le hk (hstep_k k)⟩
  · exact (exact_sharp_lq_two_criticality_and_unique_three_x_plus_one_window.2.2.2.1 (by linarith)).2 0 B

-- ============================================================================
-- §4. MASTER CAPSTONE
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 12 MASTER CAPSTONE**:
Unifies all four Pillar 1 breakthroughs from Reports `JM`–`JQ`:
1. **`[JN1A]` Exact Universal `×4`-Dirichlet Energy Identity** (`∀ v_min, p ∈ (0, 1), N`, critical `4/9` & `5/3`);
2. **`[JM1C]` + `[JN1B]` + `[JO1A]` Barriers #15–#16 & GRAND AMENABILITY BARRIER #17** (destroying ALL
   finite-step `d ≥ 1` pure-shell and `×4`-Dirichlet-penalized `L^2` contractions for ALL `v_min, p ∈ (0, 1), μ ≥ 0`);
3. **`[JN1C]` + `[JO1B]` + `[JP1A]` + `[JQ1]` `L^∞` `p = 1/3` Transition, Sharp `L^q = 2` Criticality,
   Exact `L^3` Critical Curve, & Unique-`3x+1` `L^q` Window (`∀ m ≥ 4, q > 1, 1 < Λ_q(m, 1/2)`)**;
4. **`[JP1A]` Rigorous `SHIFT` (`v_min = 0`) `L^q` Blowup Strictly Below `q = 2` (`∀ q ≥ 1999 / 1000`)**! -/
theorem wall_one_dirichlet_energy_amenability_barrier_seventeen_sharp_lq_two_and_shift_sub_two_master :
    (∀ (v_min N : ℕ),
      vMinShellL2P v_min (1 / 2) (N + 1) +
        (4 / 9 : ℝ) * dirichlet4Energy (N + 2)
          (fun x => vMinSyrMeasureP v_min (1 / 2) (N + 2) x - lift3 (N + 1) (vMinSyrMeasureP v_min (1 / 2) (N + 1)) x) =
      (5 / 3 : ℝ) * vMinShellL2P v_min (1 / 2) N) ∧
    (∀ (v_min d : ℕ), 1 ≤ d → ∀ {p μ : ℝ}, 0 < p → p < 1 → 0 ≤ μ →
      ∃ (b : ℕ) (g : ZMod (3 ^ (b + 1)) → ℝ),
        1 ≤ b ∧ IsZeroSupportPureShell b g ∧ 0 < norm2SqThreePow (b + 1) g ∧
        norm2SqThreePow (b + 1) g <
          norm2SqThreePow (b + 1 + d) (vMinMarkovIter v_min p (b + 1) d g) -
            μ * dirichlet4Energy (b + 1) g) ∧
    (∀ (v_min : ℕ) {p : ℝ}, 1 / 3 < p → p < 1 → ∀ B : ℝ,
      ∃ N : ℕ, B < ((3 ^ N : ℕ) : ℝ) * vMinSyrMeasureP v_min p N (fixedPointUnitThreePow v_min N)) ∧
    (∀ {m q : ℝ}, 4 ≤ m → 1 < q → 1 < lqCriticalLambda m (1 / 2) q) ∧
    (∀ {q : ℝ}, 1999 / 1000 ≤ q → ∀ B : ℝ, ∃ N : ℕ, B < vMinSyrLqP 0 (1 / 2) q N) :=
  ⟨fun v_min N => exact_universal_dirichlet4_energy_identity.2.2.2.2.2 v_min N,
   fun v_min d hd {_p _μ} hp0 hp1 hμ => grand_amenability_barrier_seventeen_no_penalized_contraction v_min d hd hp0 hp1 hμ,
   linf_phase_transition_p_one_third_and_universal_lq_ceiling.2.1,
   exact_sharp_lq_two_criticality_and_unique_three_x_plus_one_window.2.2.2.2.2,
   shift_rigorous_lq_blowup_strictly_below_two.2.2⟩

end WallOneDirichletEnergyAmenabilityBarrierSeventeenSharpLqTwoCriticalityAndShiftSubTwoBlowup

end
