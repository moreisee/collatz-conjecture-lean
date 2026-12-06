module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Collatz.WallOnePositiveDisplacedCollisionDualAffineWalkTwoAdicTrapAndBellmanBarrier

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 10 — `3`-Line Exact Dual-Walk `SHIFT` Blowup (`p ≥ 0.498344`, `5.35×` Wave 6, ZERO Fourier!), All-`m ≥ 1` Haar-Stationary `Aff(ℤ/3^m ℤ)` Fractional-Moment Contraction (`TRUE: 8 < 9 ⇒ 0.9473 < 1` vs `SHIFT: > 1 ∀ γ > 0`) & Archimedean Drift Sign-Flip, `4`-Line Dyadic Integrality & Hard Integral Floor on `Ω_{≥1}`, and Barrier #13 (`3^M`-Well Diagonal Drift-Flip & `(3^M - 1)/2` Jump Obstruction) (`[JI1A–B]` + `[JJ1A–C]`)

Pure deep Wall-1 `3`-adic, `2`-adic, and Archimedean dual-walk theory (ZERO prime tables, ZERO `4ℤ` witness ladders):

1. **§1 `[JI1A]` `3`-Line Exact Dual-Walk `SHIFT` Blowup (ZERO Fourier, ZERO `L = 4` Search!)**:
   - `vMinSyrL2P_mono`: Unconditional monotonicity `vMinSyrL2P v_min p N ≤ vMinSyrL2P v_min p (N + 1)` via
     Wave 9's `displacedCorrA_telescoping` at `d = 0`.
   - `shift_three_step_dual_walk_lower_bound`: Traces the exact 3-step `SHIFT` path
     `(4, 1) →^{(1, 4)} (1/2, 1/2) →^{(0, 0)} (1/2, 0) →^{(k + 1, k)} (1, 0)` directly inside Wave 9's
     untruncated finite-periodic dual affine walk, proving for EVERY `p ∈ (0, 1)` and EVERY `N : ℕ`:
     * Single-path (`k = 0`): `27 p^6 (1 - p)^6 · E_N ≤ A_1^{(SHIFT)}(N + 3)`,
     * Summed-`k` (`0 ≤ k < 2·3^N`): `(27 p^6 (1 - p)^6 / (1 - (1 - p)^2)) · E_N ≤ A_1^{(SHIFT)}(N + 3)`
       (via exact positive periodic excess `r^{M - 1}(1 + r^2) / ((1 - r^2)(1 - r^M)) > 0`!).
   - `shift_three_line_subcritical_blowup`: Fuses with Wave 9's positive displaced-collision identity to prove
     `E_{N + 4} ≥ Λ(3, p) (1 + 54 p^6 (1 - p)^8 / (1 - (1 - p)^2)) E_N`, yielding:
     * Critical `p = 1 / 2`: `(1 + 27 / 8192) E_N ≤ E_{N + 4}` (single) & **`(1 + 9 / 2048) E_N ≤ E_{N + 4}`** (summed),
     * **Subcritical Blowup (`5.35×` Wave 6!)**: For **EVERY `p ∈ [498344 / 1000000, 1)`**,
       `vMinSyrL2P 0 p N` grows exponentially to `+∞` (`∀ M, ∃ N, M < vMinSyrL2P 0 p N`)!

2. **§2 `[JI1B]` + `[JJ1A]` All-`m ≥ 1` Haar-Stationary `Aff(ℤ/3^m ℤ)` Fractional-Moment Contraction & Archimedean Drift Sign-Flip**:
   - `fracMomentPhi`, `fracDualWalkWeight`, `fracDualWalkLiftOp`, `fracDualWalkAvgOp`:
     Exact `(2^V / 3)^{-γ}`-weighted dual-walk transfer operator on `Aff(ℤ/3^m ℤ)`.
   - **`haar_stationary_frac_moment_contraction_and_phase_separation`**:
     * Exact series `HasSum (fun j => p (1 - p)^j (2^{v_min + j} / 3)^{-γ}) (fracMomentPhi v_min p γ)`,
     * **ALL-`m ≥ 1` Exact Haar Left-Eigenvector Theorem**:
       `∑_{α ∈ U_m, β} (fracDualWalkAvgOp v_min p γ m φ)(α, β) = fracMomentPhi v_min p γ · ∑_{α ∈ U_m, β} φ(α, β)`,
     * **Exact Critical `p = 1 / 2` Phase Separation**:
       - **`TRUE (v_min = 1)`**: strictly **`< 1`** for **ALL `γ ∈ (0, 1)`** (and `= 1` at `γ = 1`), with `1`-line integer
         certificate `8 < 9` giving **`fracMomentPhi 1 (1/2) (1/2) < 9473 / 10000 < 1`**,
       - **`SHIFT (v_min = 0)`**: strictly **`> 1`** for **ALL `γ > 0`**,
       - **`V ≥ 2 (v_min = 2)`**: strictly **`< 1`** for **ALL `γ > 0`**!
   - **`archimedean_drift_sign_flip_and_step1_parity_lock`**:
     * Exact Haar-stationary drift `archimedeanDrift v_min p = (v_min + (1 - p) / p) log 2 - log 3`,
     * **`SHIFT = log(2 / 3) < 0`** at `p = 1/2` vs **`TRUE = log(4 / 3) > 0`** on `100%` of `(0, 1/2]` & **`V ≥ 2 = log(8 / 3) > 0`**,
     * Exact Step-1 parity lock at `T_4 = (4, 1)` (`weight = 2 / 3`, `V` forced odd for BOTH `SHIFT` and `TRUE`).

3. **§3 `[JJ1B]` `4`-Line Dyadic Integrality & Hard Adelic Integral Floor on `Ω_{≥1}`**:
   - `IsDyadicRat`, `ValidThreeAdicRat`, `IsValidDualStepQ`, `ReachableFromT4`:
   - **`dyadic_integrality_and_hard_integral_floor_on_omega`**:
     * `IsDyadicRat q ↔ ∃ n : ℕ, q.den = 2 ^ n`,
     * Every `3`-adic-valid step `(V, V')` (`V, V' ≥ 1`) preserves `InTwoAdicTrap k β ∧ IsDyadicRat β`,
     * **Hard Adelic Product & Archimedean Floor**: Every `(k, β) ∈ Ω_{≥1}` with `IsDyadicRat β` satisfies
       `∃ m v : ℤ, Odd m ∧ m ≠ 0 ∧ β = m · 2^v ∧ |β| · 2^{-v} = |m| ≥ 1` AND **`min 1 (2^k) ≤ |β|`**!
     * Holds unconditionally for EVERY `n`-step `3`-adic-valid trajectory from `T_4^d` (`d ≥ 1`) under `v_min ≥ 1`!

4. **§4 `[JJ1C]` Barrier #13 (`3^M`-Well Diagonal Drift-Flip & `(3^M - 1) / 2` Jump Obstruction) & Master Capstone**:
   - **`barrier_thirteen_diagonal_drift_flip_and_half_three_pow_jump`**:
     * Exact `V = V'` self-loop fractional-moment series `HasSum ... (3^{1 + γ} / (2^{2 + γ} - 1))`,
     * Local diagonal Archimedean drift `(4 / 3) log 2 - log 3 < 0` (`16 < 27`),
     * **Universal `∀ γ > 0` Diagonal Obstruction**: **`1 < 3^{1 + γ} / (2^{2 + γ} - 1)`** (4-line proof via `Real.add_one_lt_exp`!),
     * Exact `1`-step rational jump `dualAffineStepQ 1 1 1 ((3^M - 1) / 2) = (1, 3^{M - 1})` AND finite-`ZMod`
       lower bound `3 p^2 B_N(2, 3^{M - 1}) ≤ B_{N + 1}(2, (3^M - 1) / 2)` (`1 ≤ M ≤ N`) AND
       **`9 p^4 (1 - p) E_{N - 1} ≤ B_{N + 1}(2, (3^{N + 1} - 1) / 2)`** (`v_3 = 0`, `|β| = (3^{N + 1} - 1) / 2 → ∞`!),
       unconditionally refuting ALL decaying `|β|_∞^{-γ}` majorants on `v_3(β) = 0`!
   - Master Capstone: `wall_one_three_line_shift_blowup_frac_moment_dyadic_floor_and_barrier_thirteen_master`.
-/

namespace WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen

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

-- ============================================================================
-- §1. `[JI1A]` `3`-LINE EXACT DUAL-WALK `SHIFT` BLOWUP (ZERO FOURIER!)
-- ============================================================================

private theorem mul_two_pow_bijective_w10 (N k : ℕ) :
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

/-- Unconditional monotonicity of `vMinSyrL2P`: for EVERY `v_min, p ∈ (0, 1), N : ℕ`,
`vMinSyrL2P v_min p N ≤ vMinSyrL2P v_min p (N + 1)` and `1 ≤ vMinSyrL2P v_min p N`. -/
theorem vMinSyrL2P_mono (v_min : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ N : ℕ, vMinSyrL2P v_min p N ≤ vMinSyrL2P v_min p (N + 1)) ∧
    (∀ a b : ℕ, a ≤ b → vMinSyrL2P v_min p a ≤ vMinSyrL2P v_min p b) ∧
    (∀ N : ℕ, 1 ≤ vMinSyrL2P v_min p N) := by
  have hstep : ∀ N : ℕ, vMinSyrL2P v_min p N ≤ vMinSyrL2P v_min p (N + 1) := by
    intro N
    have htel := displacedCorrA_telescoping v_min hp0 hp1 N 0
    dsimp only at htel
    have hA0 : ∀ k : ℕ, displacedCorrA v_min p k 0 = vMinSyrL2P v_min p k := by
      intro k; unfold displacedCorrA vMinSyrL2P; congr 1
      refine Finset.sum_congr rfl fun u _ => by dsimp only [tFourIter]; rw [sq]
    rw [hA0 (N + 1), hA0 N] at htel
    have hnn : 0 ≤ ((3 ^ (N + 1) : ℕ) : ℝ) * ∑ u : ZMod (3 ^ (N + 1)),
        shellDiff3 N (vMinSyrMeasureP v_min p (N + 1)) (vMinSyrMeasureP v_min p N) u *
        shellDiff3 N (vMinSyrMeasureP v_min p (N + 1)) (vMinSyrMeasureP v_min p N) (tFourIter (N + 1) 0 u) := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => ?_)
      dsimp only [tFourIter]; exact mul_self_nonneg _
    linarith
  have hle : ∀ a b : ℕ, a ≤ b → vMinSyrL2P v_min p a ≤ vMinSyrL2P v_min p b := by
    intro a b hab
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero => simp
    | succ k ihk => exact le_trans ihk (hstep (a + k))
  have hge1 : ∀ N : ℕ, 1 ≤ vMinSyrL2P v_min p N := by
    intro N
    have h0 : vMinSyrL2P v_min p 0 = 1 := by
      unfold vMinSyrL2P vMinSyrMeasureP
      simp only [pow_zero, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one]
    rw [← h0]; exact hle 0 N (Nat.zero_le N)
  exact ⟨hstep, hle, hge1⟩

/-- **EXACT `3`-STEP `SHIFT` DUAL-WALK LOWER BOUND (`[JI1A]`, ALL `p ∈ (0, 1)`, ALL `N : ℕ`)**:
Tracing the single positive dual-walk path `(4, 1) →^{(1, 4)} (1/2, 1/2) →^{(0, 0)} (1/2, 0) →^{(k + 1, k)} (1, 0)`
proves BOTH:
1. Single-path (`k = 0`): `27 * p^6 * (1 - p)^6 * E_N ≤ A_1^{(SHIFT)}(N + 3)`,
2. Summed-`k` (`0 ≤ k < 2·3^N`): `27 * p^6 * (1 - p)^6 / (1 - (1 - p)^2) * E_N ≤ A_1^{(SHIFT)}(N + 3)`! -/
theorem shift_three_step_dual_walk_lower_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) :
    (27 * p ^ 6 * (1 - p) ^ 6 * vMinSyrL2P 0 p N ≤ displacedCorrA 0 p (N + 3) 1) ∧
    (27 * p ^ 6 * (1 - p) ^ 6 / (1 - (1 - p) ^ 2) * vMinSyrL2P 0 p N ≤ displacedCorrA 0 p (N + 3) 1) := by
  set r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have h1mr2_pos : 0 < 1 - r ^ 2 := by
    have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
  have hrec := exact_dual_affine_walk_recursion hp0 hp1
  have hBnn := hrec.1
  have hB10 := hrec.2.1
  have hBt4 := hrec.2.2.1
  have hw_pos := fun m j => (hrec.2.2.2.1 m).1 j
  have hstep := hrec.2.2.2.2.1
  have hw_ge : ∀ m j : ℕ, p * r ^ j ≤ dualWalkWeight p m j := by
    intro m j; unfold dualWalkWeight
    have hlt1 : r ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
    have hden_pos : 0 < 1 - r ^ (2 * 3 ^ m) := by linarith
    have hden_le1 : 1 - r ^ (2 * 3 ^ m) ≤ 1 := by
      have : 0 ≤ r ^ (2 * 3 ^ m) := pow_nonneg hr0.le _; linarith
    have hinv_ge1 : 1 ≤ (1 - r ^ (2 * 3 ^ m))⁻¹ := (one_le_inv₀ hden_pos).mpr hden_le1
    have hpr_nn : 0 ≤ p * r ^ j := by positivity
    have := mul_le_mul_of_nonneg_right hinv_ge1 hpr_nn
    simpa [r] using this
  -- Helper: inv2ModThreePow (m + 1) reduces to inv2ModThreePow m mod 3^m, and has exact val (3^(m+1)+1)/2!
  have hinv2_val : ∀ m : ℕ, 1 ≤ m → (inv2ModThreePow m).val = (3 ^ m + 1) / 2 := by
    intro m hm
    have h3odd : Odd (3 ^ m) := Odd.pow ⟨1, rfl⟩
    have h2div : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by rcases h3odd with ⟨q, hq⟩; omega
    have hlt : (3 ^ m + 1) / 2 < 3 ^ m := by
      have hge3 : 3 ≤ 3 ^ m := by
        have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm; simpa using this
      omega
    have hprod : (2 : ZMod (3 ^ m)) * (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m)) = 1 := by
      have hc : (2 : ZMod (3 ^ m)) * (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m)) =
          ((2 * ((3 ^ m + 1) / 2) : ℕ) : ZMod (3 ^ m)) := by push_cast; rfl
      rw [hc, h2div, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have heq : inv2ModThreePow m = (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m)) := by
      have h := congrArg (inv2ModThreePow m * ·) hprod
      rw [← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul, mul_one] at h
      exact h.symm
    rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hinv2_proj : ∀ m : ℕ,
      (((inv2ModThreePow (m + 1)).val : ℕ) : ZMod (3 ^ m)) = inv2ModThreePow m := by
    intro m
    have h3dvd : 3 ^ m ∣ 3 ^ (m + 1) := Nat.pow_dvd_pow 3 (by omega)
    have hmul : (2 : ZMod (3 ^ m)) * (((inv2ModThreePow (m + 1)).val : ℕ) : ZMod (3 ^ m)) = 1 := by
      have h2i := two_mul_inv2ModThreePow (m + 1)
      have hc : (2 : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) =
          ((2 * (inv2ModThreePow (m + 1)).val : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have hv := congrArg ZMod.val (hc.symm.trans h2i)
      have hgt1 : 1 < 3 ^ (m + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      rw [ZMod.val_natCast, @ZMod.val_one (3 ^ (m + 1)) ⟨hgt1⟩] at hv
      have hmod : (2 * (inv2ModThreePow (m + 1)).val) % 3 ^ m = 1 % 3 ^ m := by
        rw [← Nat.mod_mod_of_dvd (2 * (inv2ModThreePow (m + 1)).val) h3dvd, hv]
      apply ZMod.val_injective
      have hL : (2 : ZMod (3 ^ m)) * (((inv2ModThreePow (m + 1)).val : ℕ) : ZMod (3 ^ m)) =
          ((2 * (inv2ModThreePow (m + 1)).val : ℕ) : ZMod (3 ^ m)) := by push_cast; rfl
      rw [hL, ZMod.val_natCast, hmod, ← ZMod.val_natCast, Nat.cast_one]
    have h := congrArg (inv2ModThreePow m * ·) hmul
    rw [← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul, mul_one] at h
    exact h
  -- Step 1: B_{N+3}(4, 1) ≥ 3 * w_{N+2}(4) * w_{N+2}(1) * B_{N+2}(inv2, inv2)!
  have hstep1 :
      3 * (p * r ^ 4) * (p * r ^ 1) * affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) ≤
        displacedCorrA 0 p (N + 3) 1 := by
    have hA1_eq : displacedCorrA 0 p (N + 3) 1 = affineCorrB 0 p (N + 3) 4 1 := by
      have h := hBt4 0 (N + 3) 1
      rw [pow_one] at h; dsimp only [tFourIter] at h; rw [mul_zero, zero_add] at h
      exact h.symm
    rw [hA1_eq, hstep 0 (N + 2) 4 1]
    have hterm_nn : ∀ j j' : ℕ,
        0 ≤ (let α' := (4 : ZMod (3 ^ (N + 3))) * (2 : ZMod (3 ^ (N + 3))) ^ j' * (inv2ModThreePow (N + 3)) ^ j
             let c := α' + (2 : ZMod (3 ^ (N + 3))) ^ (0 + j') * (1 : ZMod (3 ^ (N + 3)))
             if c.val % 3 = 1 then
               dualWalkWeight p (N + 2) j * dualWalkWeight p (N + 2) j' *
                 affineCorrB 0 p (N + 2) ((α'.val : ℕ) : ZMod (3 ^ (N + 2))) ((c.val / 3 : ℕ) : ZMod (3 ^ (N + 2)))
             else 0) := by
      intro j j'; dsimp only; split_ifs
      · exact mul_nonneg (mul_nonneg (hw_pos _ _).le (hw_pos _ _).le) (hBnn _ _ _ _)
      · exact le_rfl
    have h18 : 18 ≤ 2 * 3 ^ (N + 2) := by
      have : 3 ^ 2 ≤ 3 ^ (N + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
    have hj4 : 4 ∈ Finset.range (2 * 3 ^ (N + 2)) := Finset.mem_range.mpr (by omega)
    have hj1 : 1 ∈ Finset.range (2 * 3 ^ (N + 2)) := Finset.mem_range.mpr (by omega)
    have hpick :
        (let α' := (4 : ZMod (3 ^ (N + 3))) * (2 : ZMod (3 ^ (N + 3))) ^ 1 * (inv2ModThreePow (N + 3)) ^ 4
         let c := α' + (2 : ZMod (3 ^ (N + 3))) ^ (0 + 1) * (1 : ZMod (3 ^ (N + 3)))
         if c.val % 3 = 1 then
           dualWalkWeight p (N + 2) 4 * dualWalkWeight p (N + 2) 1 *
             affineCorrB 0 p (N + 2) ((α'.val : ℕ) : ZMod (3 ^ (N + 2))) ((c.val / 3 : ℕ) : ZMod (3 ^ (N + 2)))
         else 0) ≤
        ∑ j ∈ Finset.range (2 * 3 ^ (N + 2)), ∑ j' ∈ Finset.range (2 * 3 ^ (N + 2)),
          let α' := (4 : ZMod (3 ^ (N + 3))) * (2 : ZMod (3 ^ (N + 3))) ^ j' * (inv2ModThreePow (N + 3)) ^ j
          let c := α' + (2 : ZMod (3 ^ (N + 3))) ^ (0 + j') * (1 : ZMod (3 ^ (N + 3)))
          if c.val % 3 = 1 then
            dualWalkWeight p (N + 2) j * dualWalkWeight p (N + 2) j' *
              affineCorrB 0 p (N + 2) ((α'.val : ℕ) : ZMod (3 ^ (N + 2))) ((c.val / 3 : ℕ) : ZMod (3 ^ (N + 2)))
          else 0 :=
      le_trans (Finset.single_le_sum (fun j' _ => hterm_nn 4 j') hj1)
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun j' _ => hterm_nn j j') hj4)
    have hα'_eq : (4 : ZMod (3 ^ (N + 3))) * (2 : ZMod (3 ^ (N + 3))) ^ 1 * (inv2ModThreePow (N + 3)) ^ 4 =
        inv2ModThreePow (N + 3) := by
      have h2i := two_mul_inv2ModThreePow (N + 3)
      calc (4 : ZMod (3 ^ (N + 3))) * (2 : ZMod (3 ^ (N + 3))) ^ 1 * (inv2ModThreePow (N + 3)) ^ 4
          = ((2 : ZMod (3 ^ (N + 3))) * inv2ModThreePow (N + 3)) ^ 3 * inv2ModThreePow (N + 3) := by ring
        _ = inv2ModThreePow (N + 3) := by rw [h2i, one_pow, one_mul]
    have hc_val : (inv2ModThreePow (N + 3) + (2 : ZMod (3 ^ (N + 3))) ^ (0 + 1) * 1).val =
        (3 ^ (N + 3) + 5) / 2 := by
      have hv := hinv2_val (N + 3) (by omega)
      have h3ge : 27 ≤ 3 ^ (N + 3) := by
        have : 3 ^ 3 ≤ 3 ^ (N + 3) := Nat.pow_le_pow_right (by decide) (by omega); omega
      have hodd : Odd (3 ^ (N + 3)) := Odd.pow ⟨1, rfl⟩
      have hlt : (3 ^ (N + 3) + 1) / 2 + 2 < 3 ^ (N + 3) := by omega
      have hsum : (3 ^ (N + 3) + 1) / 2 + 2 = (3 ^ (N + 3) + 5) / 2 := by rcases hodd with ⟨q, hq⟩; omega
      have hc : inv2ModThreePow (N + 3) + (2 : ZMod (3 ^ (N + 3))) ^ (0 + 1) * 1 =
          (((inv2ModThreePow (N + 3)).val + 2 : ℕ) : ZMod (3 ^ (N + 3))) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hc, hv, hsum, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hc_mod3 : ((3 ^ (N + 3) + 5) / 2) % 3 = 1 := by
      have h3p : 3 ^ (N + 3) = 3 * 3 ^ (N + 2) := pow_succ' 3 (N + 2)
      have hodd : Odd (3 ^ (N + 2)) := Odd.pow ⟨1, rfl⟩
      rcases hodd with ⟨q, hq⟩; omega
    have hc_div3 : (((3 ^ (N + 3) + 5) / 2 / 3 : ℕ) : ZMod (3 ^ (N + 2))) = inv2ModThreePow (N + 2) := by
      have h3p : 3 ^ (N + 3) = 3 * 3 ^ (N + 2) := pow_succ' 3 (N + 2)
      have hodd : Odd (3 ^ (N + 2)) := Odd.pow ⟨1, rfl⟩
      have hq : (3 ^ (N + 3) + 5) / 2 / 3 = (3 ^ (N + 2) + 1) / 2 := by rcases hodd with ⟨q, hq⟩; omega
      rw [hq, ← hinv2_val (N + 2) (by omega), ZMod.natCast_zmod_val]
    have hval_eval :
        (let α' := (4 : ZMod (3 ^ (N + 3))) * (2 : ZMod (3 ^ (N + 3))) ^ 1 * (inv2ModThreePow (N + 3)) ^ 4
         let c := α' + (2 : ZMod (3 ^ (N + 3))) ^ (0 + 1) * (1 : ZMod (3 ^ (N + 3)))
         if c.val % 3 = 1 then
           dualWalkWeight p (N + 2) 4 * dualWalkWeight p (N + 2) 1 *
             affineCorrB 0 p (N + 2) ((α'.val : ℕ) : ZMod (3 ^ (N + 2))) ((c.val / 3 : ℕ) : ZMod (3 ^ (N + 2)))
         else 0) =
        dualWalkWeight p (N + 2) 4 * dualWalkWeight p (N + 2) 1 *
          affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) := by
      dsimp only; rw [hα'_eq, hc_val, hc_mod3, hc_div3, hinv2_proj (N + 2)]
      simp only [↓reduceIte]
    rw [hval_eval] at hpick
    have hw41 : (p * r ^ 4) * (p * r ^ 1) ≤ dualWalkWeight p (N + 2) 4 * dualWalkWeight p (N + 2) 1 :=
      mul_le_mul (hw_ge (N + 2) 4) (hw_ge (N + 2) 1) (by positivity) (hw_pos _ _).le
    have hB2_nn := hBnn 0 (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2))
    have h1 := mul_le_mul_of_nonneg_right hw41 hB2_nn
    linarith
  -- Step 2: B_{N+2}(inv2, inv2) ≥ 3 * p^2 * B_{N+1}(inv2, 0)!
  have hstep2 :
      3 * p ^ 2 * affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0 ≤
        affineCorrB 0 p (N + 2) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2)) := by
    rw [hstep 0 (N + 1) (inv2ModThreePow (N + 2)) (inv2ModThreePow (N + 2))]
    have hterm_nn : ∀ j j' : ℕ,
        0 ≤ (let α' := inv2ModThreePow (N + 2) * (2 : ZMod (3 ^ (N + 2))) ^ j' * (inv2ModThreePow (N + 2)) ^ j
             let c := α' + (2 : ZMod (3 ^ (N + 2))) ^ (0 + j') * inv2ModThreePow (N + 2)
             if c.val % 3 = 1 then
               dualWalkWeight p (N + 1) j * dualWalkWeight p (N + 1) j' *
                 affineCorrB 0 p (N + 1) ((α'.val : ℕ) : ZMod (3 ^ (N + 1))) ((c.val / 3 : ℕ) : ZMod (3 ^ (N + 1)))
             else 0) := by
      intro j j'; dsimp only; split_ifs
      · exact mul_nonneg (mul_nonneg (hw_pos _ _).le (hw_pos _ _).le) (hBnn _ _ _ _)
      · exact le_rfl
    have h0mem : 0 ∈ Finset.range (2 * 3 ^ (N + 1)) := Finset.mem_range.mpr (by positivity)
    have hpick := le_trans (Finset.single_le_sum (fun j' _ => hterm_nn 0 j') h0mem)
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun j' _ => hterm_nn j j') h0mem)
    have hc_eq : inv2ModThreePow (N + 2) * (2 : ZMod (3 ^ (N + 2))) ^ 0 * (inv2ModThreePow (N + 2)) ^ 0 +
        (2 : ZMod (3 ^ (N + 2))) ^ (0 + 0) * inv2ModThreePow (N + 2) = 1 := by
      calc inv2ModThreePow (N + 2) * (2 : ZMod (3 ^ (N + 2))) ^ 0 * (inv2ModThreePow (N + 2)) ^ 0 +
            (2 : ZMod (3 ^ (N + 2))) ^ (0 + 0) * inv2ModThreePow (N + 2)
          = 2 * inv2ModThreePow (N + 2) := by ring
        _ = 1 := two_mul_inv2ModThreePow (N + 2)
    have h1val : (1 : ZMod (3 ^ (N + 2))).val = 1 := by
      have hgt1 : 1 < 3 ^ (N + 2) := by
        have : 3 ^ 2 ≤ 3 ^ (N + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega
      exact @ZMod.val_one (3 ^ (N + 2)) ⟨hgt1⟩
    have hval_eval :
        (let α' := inv2ModThreePow (N + 2) * (2 : ZMod (3 ^ (N + 2))) ^ 0 * (inv2ModThreePow (N + 2)) ^ 0
         let c := α' + (2 : ZMod (3 ^ (N + 2))) ^ (0 + 0) * inv2ModThreePow (N + 2)
         if c.val % 3 = 1 then
           dualWalkWeight p (N + 1) 0 * dualWalkWeight p (N + 1) 0 *
             affineCorrB 0 p (N + 1) ((α'.val : ℕ) : ZMod (3 ^ (N + 1))) ((c.val / 3 : ℕ) : ZMod (3 ^ (N + 1)))
         else 0) =
        dualWalkWeight p (N + 1) 0 * dualWalkWeight p (N + 1) 0 *
          affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0 := by
      dsimp only; rw [hc_eq, h1val, show (1 : ℕ) % 3 = 1 by decide, show (1 : ℕ) / 3 = 0 by decide,
        Nat.cast_zero, pow_zero, pow_zero, mul_one, mul_one, hinv2_proj (N + 1)]
      simp only [↓reduceIte]
    rw [hval_eval] at hpick
    have hw0 : p ≤ dualWalkWeight p (N + 1) 0 := by
      simpa using hw_ge (N + 1) 0
    have hw00 : p ^ 2 ≤ dualWalkWeight p (N + 1) 0 * dualWalkWeight p (N + 1) 0 := by
      rw [sq]; exact mul_le_mul hw0 hw0 hp0.le (hw_pos _ _).le
    have h1 := mul_le_mul_of_nonneg_right hw00 (hBnn 0 (N + 1) (inv2ModThreePow (N + 1)) 0)
    linarith
  -- Step 3 (Summed-k): B_{N+1}(inv2, 0) ≥ (3 * p^2 * r / (1 - r^2)) * E_N!
  have hstep3 :
      3 * p ^ 2 * r / (1 - r ^ 2) * vMinSyrL2P 0 p N ≤
        affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0 := by
    rw [hstep 0 N (inv2ModThreePow (N + 1)) 0]
    set M : ℕ := 2 * 3 ^ N
    have hM_ge2 : 2 ≤ M := by
      have : 1 ≤ 3 ^ N := Nat.one_le_pow _ _ (by decide); dsimp only [M]; omega
    have h2ord : (2 : ZMod (3 ^ (N + 1))) ^ M = 1 := by
      dsimp only [M]
      calc (2 : ZMod (3 ^ (N + 1))) ^ (2 * 3 ^ N)
          = ((2 : ZMod (3 ^ (N + 1))) ^ (3 ^ N)) ^ 2 := by rw [mul_comm, pow_mul]
        _ = (-1) ^ 2 := by rw [two_pow_three_pow_eq_neg_one N]
        _ = 1 := by norm_num
    have hterm_nn : ∀ j j' : ℕ,
        0 ≤ (let α' := inv2ModThreePow (N + 1) * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ j
             let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (0 + j') * (0 : ZMod (3 ^ (N + 1)))
             if c.val % 3 = 1 then
               dualWalkWeight p N j * dualWalkWeight p N j' *
                 affineCorrB 0 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
             else 0) := by
      intro j j'; dsimp only; split_ifs
      · exact mul_nonneg (mul_nonneg (hw_pos _ _).le (hw_pos _ _).le) (hBnn _ _ _ _)
      · exact le_rfl
    have h1val : (1 : ZMod (3 ^ (N + 1))).val = 1 := by
      have hgt1 : 1 < 3 ^ (N + 1) := by
        have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
      exact @ZMod.val_one (3 ^ (N + 1)) ⟨hgt1⟩
    have hdiag_le : ∀ k ∈ Finset.range M,
        dualWalkWeight p N k * dualWalkWeight p N ((k + 1) % M) * vMinSyrL2P 0 p N ≤
        ∑ j' ∈ Finset.range M,
          let α' := inv2ModThreePow (N + 1) * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ k
          let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (0 + j') * (0 : ZMod (3 ^ (N + 1)))
          if c.val % 3 = 1 then
            dualWalkWeight p N k * dualWalkWeight p N j' *
              affineCorrB 0 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
          else 0 := by
      intro k hk
      have hmem : (k + 1) % M ∈ Finset.range M := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      have hsingle := Finset.single_le_sum (fun j' _ => hterm_nn k j') hmem
      have h2mod : (2 : ZMod (3 ^ (N + 1))) ^ ((k + 1) % M) = (2 : ZMod (3 ^ (N + 1))) ^ (k + 1) := by
        have hdm := Nat.div_add_mod (k + 1) M
        conv_rhs => rw [← hdm]
        rw [pow_add (2 : ZMod (3 ^ (N + 1))), pow_mul, h2ord, one_pow, one_mul]
      have hα'_eq : inv2ModThreePow (N + 1) * (2 : ZMod (3 ^ (N + 1))) ^ ((k + 1) % M) * (inv2ModThreePow (N + 1)) ^ k = 1 := by
        rw [h2mod, pow_succ' (2 : ZMod (3 ^ (N + 1))) k]
        calc inv2ModThreePow (N + 1) * (2 * (2 : ZMod (3 ^ (N + 1))) ^ k) * (inv2ModThreePow (N + 1)) ^ k
            = ((2 : ZMod (3 ^ (N + 1))) * inv2ModThreePow (N + 1)) *
              ((2 : ZMod (3 ^ (N + 1))) * inv2ModThreePow (N + 1)) ^ k := by rw [mul_pow]; ring
          _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow, mul_one]
      have hval_eval :
          (let α' := inv2ModThreePow (N + 1) * (2 : ZMod (3 ^ (N + 1))) ^ ((k + 1) % M) * (inv2ModThreePow (N + 1)) ^ k
           let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (0 + (k + 1) % M) * (0 : ZMod (3 ^ (N + 1)))
           if c.val % 3 = 1 then
             dualWalkWeight p N k * dualWalkWeight p N ((k + 1) % M) *
               affineCorrB 0 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
           else 0) =
          dualWalkWeight p N k * dualWalkWeight p N ((k + 1) % M) * vMinSyrL2P 0 p N := by
        dsimp only; rw [hα'_eq, mul_zero, add_zero, h1val, show (1 : ℕ) % 3 = 1 by decide,
          show (1 : ℕ) / 3 = 0 by decide, Nat.cast_one, Nat.cast_zero, hB10]
        simp only [↓reduceIte]
      rwa [hval_eval] at hsingle
    have hsum_ge := Finset.sum_le_sum hdiag_le
    rw [← Finset.sum_mul] at hsum_ge
    -- Exact periodic weight sum ≥ p^2 * r / (1 - r^2)!
    have hweight_sum_ge : p ^ 2 * r / (1 - r ^ 2) ≤
        ∑ k ∈ Finset.range M, dualWalkWeight p N k * dualWalkWeight p N ((k + 1) % M) := by
      have h1mrM_pos : 0 < 1 - r ^ M := by
        have : r ^ M < 1 := pow_lt_one₀ hr0.le hr1 (by omega); linarith
      have hsplit :
          ∑ k ∈ Finset.range M, dualWalkWeight p N k * dualWalkWeight p N ((k + 1) % M) =
          (p / (1 - r ^ M)) ^ 2 * (r ^ (M - 1) + ∑ k ∈ Finset.range (M - 1), r ^ (2 * k + 1)) := by
        have hM_eq : M = (M - 1) + 1 := by omega
        have hrange_split :
            ∑ k ∈ Finset.range M, dualWalkWeight p N k * dualWalkWeight p N ((k + 1) % M) =
            (∑ k ∈ Finset.range (M - 1), dualWalkWeight p N k * dualWalkWeight p N ((k + 1) % M)) +
            dualWalkWeight p N (M - 1) * dualWalkWeight p N ((M - 1 + 1) % M) := by
          conv_lhs => arg 1; rw [hM_eq]
          exact Finset.sum_range_succ _ (M - 1)
        have hlast : dualWalkWeight p N (M - 1) * dualWalkWeight p N ((M - 1 + 1) % M) =
            (p / (1 - r ^ M)) ^ 2 * r ^ (M - 1) := by
          rw [show M - 1 + 1 = M by omega, Nat.mod_self]
          unfold dualWalkWeight; dsimp only [M, r]; rw [pow_zero]; ring
        have hrest :
            ∑ k ∈ Finset.range (M - 1), dualWalkWeight p N k * dualWalkWeight p N ((k + 1) % M) =
            (p / (1 - r ^ M)) ^ 2 * ∑ k ∈ Finset.range (M - 1), r ^ (2 * k + 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
          have hklt : k + 1 < M := by have := Finset.mem_range.mp hk; omega
          rw [Nat.mod_eq_of_lt hklt]
          unfold dualWalkWeight; dsimp only [M, r]
          rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]; ring
        rw [hrange_split, hlast, hrest]; ring
      have hgeom2 : (1 - r ^ 2) * ∑ k ∈ Finset.range (M - 1), r ^ (2 * k + 1) =
          r - r ^ (2 * (M - 1) + 1) := by
        have hgen : ∀ n : ℕ, (1 - r ^ 2) * ∑ k ∈ Finset.range n, r ^ (2 * k + 1) = r - r ^ (2 * n + 1) := by
          intro n; induction n with
          | zero => simp
          | succ n ihn =>
              rw [Finset.sum_range_succ, mul_add, ihn,
                show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; ring
        exact hgen (M - 1)
      have hsum_exact :
          (p / (1 - r ^ M)) ^ 2 * (r ^ (M - 1) + ∑ k ∈ Finset.range (M - 1), r ^ (2 * k + 1)) -
          p ^ 2 * r / (1 - r ^ 2) =
          p ^ 2 * r ^ (M - 1) * (1 + r ^ 2) / ((1 - r ^ 2) * (1 - r ^ M)) := by
        have hS_val : ∑ k ∈ Finset.range (M - 1), r ^ (2 * k + 1) =
            (r - r ^ (2 * (M - 1) + 1)) / (1 - r ^ 2) :=
          eq_div_of_mul_eq h1mr2_pos.ne' (by linarith [hgeom2])
        have hpow_rel1 : r ^ (2 * (M - 1) + 1) = r ^ (M - 1) * r ^ M := by
          rw [← pow_add, show (M - 1) + M = 2 * (M - 1) + 1 by omega]
        have hpow_rel2 : r ^ M = r * r ^ (M - 1) := by
          rw [← pow_succ', show (M - 1) + 1 = M by omega]
        have halg : ∀ (x y a : ℝ), 1 - y ^ 2 ≠ 0 → 1 - y * a ≠ 0 →
            (x / (1 - y * a)) ^ 2 * (a + (y - a * (y * a)) / (1 - y ^ 2)) - x ^ 2 * y / (1 - y ^ 2) =
            x ^ 2 * a * (1 + y ^ 2) / ((1 - y ^ 2) * (1 - y * a)) := by
          intro x y a h1 h2; field_simp [h1, h2]; ring
        rw [hS_val, hpow_rel1, hpow_rel2]
        exact halg p r (r ^ (M - 1)) h1mr2_pos.ne' (by rw [← hpow_rel2]; exact h1mrM_pos.ne')
      have hexcess_nn : 0 ≤ p ^ 2 * r ^ (M - 1) * (1 + r ^ 2) / ((1 - r ^ 2) * (1 - r ^ M)) := by positivity
      rw [hsplit]; linarith
    have hE_nn : 0 ≤ vMinSyrL2P 0 p N := le_trans (by norm_num) ((vMinSyrL2P_mono 0 hp0 hp1).2.2 N)
    have hmul := mul_le_mul_of_nonneg_right hweight_sum_ge hE_nn
    have h3le := le_trans hmul hsum_ge
    calc 3 * p ^ 2 * r / (1 - r ^ 2) * vMinSyrL2P 0 p N
        = 3 * (p ^ 2 * r / (1 - r ^ 2) * vMinSyrL2P 0 p N) := by ring
      _ ≤ 3 * _ := mul_le_mul_of_nonneg_left h3le (by norm_num)
  -- Combine Steps 1, 2, 3!
  have hsummed : 27 * p ^ 6 * r ^ 6 / (1 - r ^ 2) * vMinSyrL2P 0 p N ≤ displacedCorrA 0 p (N + 3) 1 := by
    have h12 : 3 * (p * r ^ 4) * (p * r ^ 1) * (3 * p ^ 2 * affineCorrB 0 p (N + 1) (inv2ModThreePow (N + 1)) 0) ≤
        displacedCorrA 0 p (N + 3) 1 :=
      le_trans (mul_le_mul_of_nonneg_left hstep2 (by positivity)) hstep1
    have h123 : 3 * (p * r ^ 4) * (p * r ^ 1) * (3 * p ^ 2 * (3 * p ^ 2 * r / (1 - r ^ 2) * vMinSyrL2P 0 p N)) ≤
        displacedCorrA 0 p (N + 3) 1 :=
      le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep3 (by positivity)) (by positivity)) h12
    have heq : 3 * (p * r ^ 4) * (p * r ^ 1) * (3 * p ^ 2 * (3 * p ^ 2 * r / (1 - r ^ 2) * vMinSyrL2P 0 p N)) =
        27 * p ^ 6 * r ^ 6 / (1 - r ^ 2) * vMinSyrL2P 0 p N := by ring
    rwa [heq] at h123
  have hsingle : 27 * p ^ 6 * r ^ 6 * vMinSyrL2P 0 p N ≤ displacedCorrA 0 p (N + 3) 1 := by
    refine le_trans ?_ hsummed
    have h1le : 1 ≤ (1 - r ^ 2)⁻¹ := (one_le_inv₀ h1mr2_pos).mpr (by nlinarith)
    have hE_nn : 0 ≤ vMinSyrL2P 0 p N := le_trans (by norm_num) ((vMinSyrL2P_mono 0 hp0 hp1).2.2 N)
    have hcoeff_nn : 0 ≤ 27 * p ^ 6 * r ^ 6 * vMinSyrL2P 0 p N := by positivity
    have h := mul_le_mul_of_nonneg_left h1le hcoeff_nn
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h
  exact ⟨hsingle, hsummed⟩

/-- **EXACT `3`-LINE SUBCRITICAL `SHIFT` BLOWUP THEOREM (`[JI1A]`, `5.35×` WAVE 6, ZERO FOURIER!)**:
1. Exact `4`-step growth inequality for ALL `p ∈ (0, 1)` and ALL `N : ℕ`:
   `apCriticalityLambda 3 p * (1 + 54 * p^6 * (1 - p)^8 / (1 - (1 - p)^2)) * E_N ≤ E_{N + 4}`,
2. At critical `p = 1 / 2`: `(1 + 27 / 8192) * E_N ≤ E_{N + 4}` (single) AND
   **`(1 + 9 / 2048) * E_N ≤ E_{N + 4}`** (summed),
3. **Subcritical Blowup (`p ≥ 498344 / 1000000`, `> 0.49834305`, `5.35×` `[IY1B]`!)**:
   For **EVERY `p ∈ [498344 / 1000000, 1)`**, the `4`-step growth factor is strictly `> 1`, whence
   **`∀ M : ℝ, ∃ N : ℕ, M < vMinSyrL2P 0 p N`** (unbounded exponential `SHIFT` `L^2` explosion)! -/
theorem shift_three_line_subcritical_blowup :
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
      apCriticalityLambda 3 p * (1 + 54 * p ^ 6 * (1 - p) ^ 8 / (1 - (1 - p) ^ 2)) * vMinSyrL2P 0 p N ≤
        vMinSyrL2P 0 p (N + 4)) ∧
    (∀ N : ℕ,
      (1 + 27 / 8192 : ℝ) * vMinSyrL2P 0 (1 / 2) N ≤ vMinSyrL2P 0 (1 / 2) (N + 4) ∧
      (1 + 9 / 2048 : ℝ) * vMinSyrL2P 0 (1 / 2) N ≤ vMinSyrL2P 0 (1 / 2) (N + 4)) ∧
    (∀ {p : ℝ}, (498344 / 1000000 : ℝ) ≤ p → p < 1 →
      1 < apCriticalityLambda 3 p * (1 + 54 * p ^ 6 * (1 - p) ^ 8 / (1 - (1 - p) ^ 2)) ∧
      ∀ M : ℝ, ∃ N : ℕ, M < vMinSyrL2P 0 p N) := by
  have h4step : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ,
      apCriticalityLambda 3 p * (1 + 54 * p ^ 6 * (1 - p) ^ 8 / (1 - (1 - p) ^ 2)) * vMinSyrL2P 0 p N ≤
        vMinSyrL2P 0 p (N + 4) := by
    intro p hp0 hp1 N
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hlam_pos : 0 < apCriticalityLambda 3 p := by
      unfold apCriticalityLambda; exact div_pos (by linarith) (by linarith)
    have hfin := exact_positive_displaced_collision_identity.1 0 hp0 hp1 (N + 3)
    unfold vMinShellL2P at hfin
    have hE_eq : vMinSyrL2P 0 p (N + 4) =
        apCriticalityLambda 3 p * vMinSyrL2P 0 p (N + 3) +
        2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ (N + 3)))⁻¹ *
          ∑ d ∈ Finset.range (3 ^ (N + 3)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 3) (d + 1) := by
      dsimp only [r]; linarith
    have hAnn : ∀ d : ℕ, 0 ≤ r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 3) (d + 1) := fun d =>
      mul_nonneg (pow_nonneg hr0.le _) ((vMinSyrMeasureP_nonneg_and_specializations hp0 hp1).2.1 0 (N + 3) (d + 1))
    have h0mem : 0 ∈ Finset.range (3 ^ (N + 3)) := Finset.mem_range.mpr (by positivity)
    have hsum_ge : r ^ 2 * displacedCorrA 0 p (N + 3) 1 ≤
        ∑ d ∈ Finset.range (3 ^ (N + 3)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 3) (d + 1) := by
      simpa using Finset.single_le_sum (fun d _ => hAnn d) h0mem
    have hinv_ge1 : 1 ≤ (1 - r ^ (2 * 3 ^ (N + 3)))⁻¹ := by
      have hlt1 : r ^ (2 * 3 ^ (N + 3)) < 1 := pow_lt_one₀ hr0.le hr1 (by positivity)
      exact (one_le_inv₀ (by linarith)).mpr (by linarith [pow_nonneg hr0.le (2 * 3 ^ (N + 3))])
    have hE_mono : vMinSyrL2P 0 p N ≤ vMinSyrL2P 0 p (N + 3) :=
      (vMinSyrL2P_mono 0 hp0 hp1).2.1 N (N + 3) (by omega)
    have hA1_lb := (shift_three_step_dual_walk_lower_bound hp0 hp1 N).2
    have hterm2_ge :
        2 * apCriticalityLambda 3 p * r ^ 2 * (27 * p ^ 6 * r ^ 6 / (1 - r ^ 2) * vMinSyrL2P 0 p N) ≤
        2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ (N + 3)))⁻¹ *
          ∑ d ∈ Finset.range (3 ^ (N + 3)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 3) (d + 1) := by
      have h1 : 2 * apCriticalityLambda 3 p * 1 ≤ 2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ (N + 3)))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_ge1 (by positivity)
      have h2 : r ^ 2 * (27 * p ^ 6 * r ^ 6 / (1 - r ^ 2) * vMinSyrL2P 0 p N) ≤
          ∑ d ∈ Finset.range (3 ^ (N + 3)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 3) (d + 1) :=
        le_trans (mul_le_mul_of_nonneg_left hA1_lb (pow_nonneg hr0.le 2)) hsum_ge
      have hE_nn : 0 ≤ vMinSyrL2P 0 p N := le_trans (by norm_num) ((vMinSyrL2P_mono 0 hp0 hp1).2.2 N)
      have h1mr2_pos : 0 < 1 - r ^ 2 := by
        have : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 (by decide); linarith
      have h2_nn : 0 ≤ r ^ 2 * (27 * p ^ 6 * r ^ 6 / (1 - r ^ 2) * vMinSyrL2P 0 p N) := by positivity
      calc 2 * apCriticalityLambda 3 p * r ^ 2 * (27 * p ^ 6 * r ^ 6 / (1 - r ^ 2) * vMinSyrL2P 0 p N)
          = (2 * apCriticalityLambda 3 p * 1) * (r ^ 2 * (27 * p ^ 6 * r ^ 6 / (1 - r ^ 2) * vMinSyrL2P 0 p N)) := by ring
        _ ≤ (2 * apCriticalityLambda 3 p * (1 - r ^ (2 * 3 ^ (N + 3)))⁻¹) *
            ∑ d ∈ Finset.range (3 ^ (N + 3)), r ^ (2 * (d + 1)) * displacedCorrA 0 p (N + 3) (d + 1) :=
            mul_le_mul h1 h2 h2_nn (by positivity)
    have hterm1_ge : apCriticalityLambda 3 p * vMinSyrL2P 0 p N ≤ apCriticalityLambda 3 p * vMinSyrL2P 0 p (N + 3) :=
      mul_le_mul_of_nonneg_left hE_mono hlam_pos.le
    rw [hE_eq]
    have hcomb :
        apCriticalityLambda 3 p * (1 + 54 * p ^ 6 * r ^ 8 / (1 - r ^ 2)) * vMinSyrL2P 0 p N =
        apCriticalityLambda 3 p * vMinSyrL2P 0 p N +
          2 * apCriticalityLambda 3 p * r ^ 2 * (27 * p ^ 6 * r ^ 6 / (1 - r ^ 2) * vMinSyrL2P 0 p N) := by ring
    linarith
  refine ⟨h4step, ?_, ?_⟩
  · intro N
    have h := h4step (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) N
    have hlam : apCriticalityLambda 3 (1 / 2) = 1 := by unfold apCriticalityLambda; norm_num
    rw [hlam] at h
    have hcoeff : (1 : ℝ) * (1 + 54 * (1 / 2 : ℝ) ^ 6 * (1 - 1 / 2) ^ 8 / (1 - (1 - 1 / 2) ^ 2)) = 1 + 9 / 2048 := by
      norm_num
    rw [hcoeff] at h
    have hE_nn : 0 ≤ vMinSyrL2P 0 (1 / 2) N :=
      le_trans (by norm_num) ((vMinSyrL2P_mono 0 (by norm_num) (by norm_num)).2.2 N)
    exact ⟨by nlinarith, h⟩
  · intro p hp_lo hp1
    have hp0 : 0 < p := by linarith
    set g : ℝ → ℝ := fun x => apCriticalityLambda 3 x * (1 + 54 * x ^ 6 * (1 - x) ^ 8 / (1 - (1 - x) ^ 2))
    have hg_gt1 : 1 < g p := by
      by_cases hp_half : p ≤ 1 / 2
      · -- On [p0, 1/2], prove g(p0) > 1 and g(p) ≥ g(p0) purely algebraically!
        set p0 : ℝ := 498344 / 1000000
        have hg_p0 : (1 : ℝ) < g p0 := by
          dsimp only [g, p0]; unfold apCriticalityLambda; norm_num
        have hg_split : ∀ x : ℝ, 0 < x → x < 1 →
            g x = 3 * x / (2 - x) + 162 * x ^ 6 * (1 - x) ^ 8 / (2 - x) ^ 2 := by
          intro x hx0 hx1; dsimp only [g]; unfold apCriticalityLambda
          have h2mx : 2 - x ≠ 0 := by linarith
          have h1m : 1 - (1 - x) ^ 2 = x * (2 - x) := by ring
          rw [h1m]; field_simp [hx0.ne', h2mx]; ring
        have hdiff_lam : 6 * (p - p0) / ((2 - p) * (2 - p0)) = 3 * p / (2 - p) - 3 * p0 / (2 - p0) := by
          have h1 : 2 - p ≠ 0 := by linarith
          have h2 : 2 - p0 ≠ 0 := by dsimp only [p0]; norm_num
          field_simp [h1, h2]; ring
        have hlam_gain : (25 / 10 : ℝ) * (p - p0) ≤ 3 * p / (2 - p) - 3 * p0 / (2 - p0) := by
          rw [← hdiff_lam]
          have hden_pos : 0 < (2 - p) * (2 - p0) := by
            have : 0 < 2 - p := by linarith
            have : 0 < 2 - p0 := by dsimp only [p0]; norm_num
            positivity
          have hden_le : (2 - p) * (2 - p0) ≤ 24 / 10 := by
            have hp_lo' : (498344 / 1000000 : ℝ) ≤ p := hp_lo
            dsimp only [p0]; nlinarith
          rw [le_div_iff₀ hden_pos]
          have hsub : 0 ≤ p - p0 := sub_nonneg.mpr hp_lo
          have hmul := mul_le_mul_of_nonneg_left hden_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 25 / 10) hsub)
          linarith
        have hsec_mono1 : p0 ^ 6 / (2 - p0) ^ 2 ≤ p ^ 6 / (2 - p) ^ 2 := by
          have h2p : 0 < 2 - p := by linarith
          have h2p0 : 0 < 2 - p0 := by dsimp only [p0]; norm_num
          have hle_num : p0 ^ 6 ≤ p ^ 6 := pow_le_pow_left₀ (by dsimp only [p0]; norm_num) hp_lo 6
          have hle_den : (2 - p) ^ 2 ≤ (2 - p0) ^ 2 := by nlinarith
          exact div_le_div₀ (by positivity) hle_num (sq_pos_of_pos h2p) hle_den
        have hr8_diff : (1 - p0) ^ 8 - (1 - p) ^ 8 ≤ 8 * (1 - p0) ^ 7 * (p - p0) := by
          have hfac : (1 - p0) ^ 8 - (1 - p) ^ 8 =
              (p - p0) * ((1 - p0) ^ 7 + (1 - p0) ^ 6 * (1 - p) + (1 - p0) ^ 5 * (1 - p) ^ 2 +
                (1 - p0) ^ 4 * (1 - p) ^ 3 + (1 - p0) ^ 3 * (1 - p) ^ 4 + (1 - p0) ^ 2 * (1 - p) ^ 5 +
                (1 - p0) * (1 - p) ^ 6 + (1 - p) ^ 7) := by ring
          rw [hfac]
          have h1mp_le : 1 - p ≤ 1 - p0 := by linarith
          have h1mp_nn : 0 ≤ 1 - p := by linarith
          have hpow_le : ∀ k : ℕ, (1 - p) ^ k ≤ (1 - p0) ^ k := fun k => pow_le_pow_left₀ h1mp_nn h1mp_le k
          have hterm_le : ∀ a b : ℕ, a + b = 7 → (1 - p0) ^ a * (1 - p) ^ b ≤ (1 - p0) ^ 7 := by
            intro a b hab
            calc (1 - p0) ^ a * (1 - p) ^ b
                ≤ (1 - p0) ^ a * (1 - p0) ^ b := mul_le_mul_of_nonneg_left (hpow_le b) (by dsimp only [p0]; positivity)
              _ = (1 - p0) ^ 7 := by rw [← pow_add, hab]
          have hsum_le : (1 - p0) ^ 7 + (1 - p0) ^ 6 * (1 - p) + (1 - p0) ^ 5 * (1 - p) ^ 2 +
              (1 - p0) ^ 4 * (1 - p) ^ 3 + (1 - p0) ^ 3 * (1 - p) ^ 4 + (1 - p0) ^ 2 * (1 - p) ^ 5 +
              (1 - p0) * (1 - p) ^ 6 + (1 - p) ^ 7 ≤ 8 * (1 - p0) ^ 7 := by
            have h61 := hterm_le 6 1 (by decide)
            have h52 := hterm_le 5 2 (by decide)
            have h43 := hterm_le 4 3 (by decide)
            have h34 := hterm_le 3 4 (by decide)
            have h25 := hterm_le 2 5 (by decide)
            have h16 := hterm_le 1 6 (by decide)
            have h07 := hterm_le 0 7 (by decide)
            simp only [pow_one, pow_zero, one_mul] at h61 h16 h07
            linarith
          nlinarith
        have hsec_drop :
            162 * p0 ^ 6 * (1 - p0) ^ 8 / (2 - p0) ^ 2 - 162 * p ^ 6 * (1 - p) ^ 8 / (2 - p) ^ 2 ≤
              (25 / 10 : ℝ) * (p - p0) := by
          have h1 : 162 * (p0 ^ 6 / (2 - p0) ^ 2) * (1 - p) ^ 8 ≤ 162 * (p ^ 6 / (2 - p) ^ 2) * (1 - p) ^ 8 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsec_mono1 (by norm_num)) (by positivity)
          have h2 : 162 * (p0 ^ 6 / (2 - p0) ^ 2) * ((1 - p0) ^ 8 - (1 - p) ^ 8) ≤
              162 * (p0 ^ 6 / (2 - p0) ^ 2) * (8 * (1 - p0) ^ 7 * (p - p0)) :=
            mul_le_mul_of_nonneg_left hr8_diff (by dsimp only [p0]; positivity)
          have hconst_lt : 162 * (p0 ^ 6 / (2 - p0) ^ 2) * (8 * (1 - p0) ^ 7) ≤ 25 / 10 := by
            dsimp only [p0]; norm_num
          have h3 : 162 * (p0 ^ 6 / (2 - p0) ^ 2) * (8 * (1 - p0) ^ 7 * (p - p0)) ≤ (25 / 10 : ℝ) * (p - p0) := by
            have := mul_le_mul_of_nonneg_right hconst_lt (by linarith : 0 ≤ p - p0)
            linarith
          have heqL : 162 * p0 ^ 6 * (1 - p0) ^ 8 / (2 - p0) ^ 2 = 162 * (p0 ^ 6 / (2 - p0) ^ 2) * (1 - p0) ^ 8 := by ring
          have heqR : 162 * p ^ 6 * (1 - p) ^ 8 / (2 - p) ^ 2 = 162 * (p ^ 6 / (2 - p) ^ 2) * (1 - p) ^ 8 := by ring
          rw [heqL, heqR]; linarith
        rw [hg_split p hp0 hp1, hg_split p0 (by dsimp only [p0]; norm_num) (by dsimp only [p0]; norm_num)] at *
        linarith
      · -- For p > 1/2, Λ(3, p) > 1 and the correction term is > 0!
        have hlam_gt1 : 1 < apCriticalityLambda 3 p := by
          unfold apCriticalityLambda
          have h2mp : 0 < 2 - p := by linarith
          rw [one_lt_div h2mp]; linarith
        have hcorr_pos : 0 < 54 * p ^ 6 * (1 - p) ^ 8 / (1 - (1 - p) ^ 2) := by
          have : 0 < 1 - p := by linarith
          have : (1 - p) ^ 2 < 1 := pow_lt_one₀ (by linarith) (by linarith) (by decide)
          have : 0 < 1 - (1 - p) ^ 2 := by linarith
          positivity
        dsimp only [g]; nlinarith
    refine ⟨hg_gt1, ?_⟩
    have hpow : ∀ k : ℕ, (g p) ^ k ≤ vMinSyrL2P 0 p (4 * k) := by
      intro k; induction k with
      | zero => simpa using (vMinSyrL2P_mono 0 hp0 hp1).2.2 0
      | succ k ihk =>
          rw [pow_succ', show 4 * (k + 1) = 4 * k + 4 by ring]
          exact le_trans (mul_le_mul_of_nonneg_left ihk (by linarith)) (h4step hp0 hp1 (4 * k))
    intro M
    have hge_lin : ∀ k : ℕ, 1 + (k : ℝ) * (g p - 1) ≤ (g p) ^ k := by
      intro k
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ g p - 1) k
      simpa [add_sub_cancel] using h
    have hpos_d : 0 < g p - 1 := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt ((M - 1) / (g p - 1))
    refine ⟨4 * k, ?_⟩
    have h1 : M < 1 + (k : ℝ) * (g p - 1) := by
      have := (div_lt_iff₀ hpos_d).mp hk; linarith
    exact lt_of_lt_of_le h1 (le_trans (hge_lin k) (hpow k))

-- ============================================================================
-- §2. `[JI1B]` + `[JJ1A]` ALL-`m ≥ 1` HAAR-STATIONARY `Aff(ℤ/3^m ℤ)` FRACTIONAL-
--     MOMENT CONTRACTION & ARCHIMEDEAN DRIFT SIGN-FLIP
-- ============================================================================

/-- Exact fractional-moment transfer factor `Φ_{v_min, p}(γ) = 3^γ p 2^{-γ v_min} / (1 - (1 - p) 2^{-γ})`. -/
noncomputable def fracMomentPhi (v_min : ℕ) (p γ : ℝ) : ℝ :=
  (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - (1 - p) * (2 : ℝ) ^ (-γ))

/-- Exact period-`2·3^m` `(2^V / 3)^{-γ}`-weighted dual-walk transition weight at level `m`. -/
noncomputable def fracDualWalkWeight (v_min : ℕ) (p γ : ℝ) (m j : ℕ) : ℝ :=
  (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) * ((1 - p) * (2 : ℝ) ^ (-γ)) ^ j /
    (1 - ((1 - p) * (2 : ℝ) ^ (-γ)) ^ (2 * 3 ^ m))

/-- Exact `(2^V / 3)^{-γ}`-weighted `1`-step dual-walk lift operator at level `m`. -/
noncomputable def fracDualWalkLiftOp (v_min : ℕ) (p γ : ℝ) (m : ℕ)
    (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (α_u β_u : ZMod (3 ^ (m + 1))) : ℝ :=
  3 * ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
    let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
    let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
    if c.val % 3 = 1 then
      dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
        φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
    else 0

/-- Exact `9`-lift average `(2^V / 3)^{-γ}`-weighted dual-walk operator `M_m(γ)` on `Aff(ℤ/3^m ℤ)`. -/
noncomputable def fracDualWalkAvgOp (v_min : ℕ) (p γ : ℝ) (m : ℕ)
    (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) (α β : ZMod (3 ^ m)) : ℝ :=
  (1 / 9 : ℝ) * ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
    fracDualWalkLiftOp v_min p γ m φ
      ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
      ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))

private theorem fracDualWalkAvgOp_haar_eig_w10 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (v_min m : ℕ) (hm : 1 ≤ m) {γ : ℝ} (hγ0 : 0 ≤ γ) (φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ) :
    ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => α.val % 3 ≠ 0),
      ∑ β : ZMod (3 ^ m), fracDualWalkAvgOp v_min p γ m φ α β =
    fracMomentPhi v_min p γ *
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
  have havg_collapse :
      ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), fracDualWalkAvgOp v_min p γ m φ α β =
      (1 / 9 : ℝ) * ∑ α_u ∈ Um1, ∑ β_u : ZMod (3 ^ (m + 1)), fracDualWalkLiftOp v_min p γ m φ α_u β_u := by
    unfold fracDualWalkAvgOp
    simp_rw [← Finset.mul_sum]
    congr 1
    have hswap : ∀ α : ZMod (3 ^ m),
        ∑ β : ZMod (3 ^ m), ∑ ℓ₁ : Fin 3, ∑ ℓ₂ : Fin 3,
          fracDualWalkLiftOp v_min p γ m φ
            ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
            ((β.val + ℓ₂.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
        ∑ ℓ₁ : Fin 3, ∑ β_u : ZMod (3 ^ (m + 1)),
          fracDualWalkLiftOp v_min p γ m φ ((α.val + ℓ₁.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) β_u := by
      intro α; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ℓ₁ _ => hfib_all _
    simp_rw [hswap]
    exact hfib_U (fun α_u => ∑ β_u : ZMod (3 ^ (m + 1)), fracDualWalkLiftOp v_min p γ m φ α_u β_u)
  change ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), fracDualWalkAvgOp v_min p γ m φ α β =
    fracMomentPhi v_min p γ * ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β
  rw [havg_collapse]
  unfold fracDualWalkLiftOp
  simp_rw [← Finset.mul_sum]
  have hinner_eval : ∀ (j j' : ℕ),
      ∑ α_u ∈ Um1, ∑ β_u : ZMod (3 ^ (m + 1)),
        (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
         let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
         if c.val % 3 = 1 then
           dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
             φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
         else 0) =
      3 * (dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j') *
        ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β := by
    intro j j'
    have hβ_sum : ∀ α_u : ZMod (3 ^ (m + 1)),
        ∑ β_u : ZMod (3 ^ (m + 1)),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) =
        dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
          ∑ β' : ZMod (3 ^ m),
            φ (((α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j).val : ℕ) : ZMod (3 ^ m)) β' := by
      intro α_u
      set α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
      let eβ : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ (m + 1)) :=
        (Equiv.ofBijective _ (mul_two_pow_bijective_w10 (m + 1) (v_min + j'))).trans (Equiv.addLeft α')
      have hreidx_c :
          ∑ β_u : ZMod (3 ^ (m + 1)),
            (if (α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val % 3 = 1 then
              dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
                φ ((α'.val : ℕ) : ZMod (3 ^ m)) (((α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u).val / 3 : ℕ) : ZMod (3 ^ m))
            else 0) =
          ∑ c : ZMod (3 ^ (m + 1)),
            if c.val % 3 = 1 then
              dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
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
  have hbig_swap :
      ∑ α_u ∈ Um1, ∑ β_u : ZMod (3 ^ (m + 1)),
        ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) =
      ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
        3 * (dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j') *
          ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β := by
    have h1 : ∀ α_u ∈ Um1,
        ∑ β_u : ZMod (3 ^ (m + 1)), ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) =
        ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m), ∑ β_u : ZMod (3 ^ (m + 1)),
          (let α' := α_u * (2 : ZMod (3 ^ (m + 1))) ^ j' * (inv2ModThreePow (m + 1)) ^ j
           let c := α' + (2 : ZMod (3 ^ (m + 1))) ^ (v_min + j') * β_u
           if c.val % 3 = 1 then
             dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' *
               φ ((α'.val : ℕ) : ZMod (3 ^ m)) ((c.val / 3 : ℕ) : ZMod (3 ^ m))
           else 0) := by
      intro α_u _; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ => hinner_eval j j'
  rw [hbig_swap]
  have hw_frac_sum : ∑ j' ∈ Finset.range (2 * 3 ^ m), fracDualWalkWeight v_min p γ m j' =
      fracMomentPhi v_min p γ := by
    set q : ℝ := (1 - p) * (2 : ℝ) ^ (-γ)
    have h2ng_le1 : (2 : ℝ) ^ (-γ) ≤ 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hq_nn : 0 ≤ q := mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
    have hq_lt1 : q < 1 := by
      calc q = (1 - p) * (2 : ℝ) ^ (-γ) := rfl
        _ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left h2ng_le1 (by linarith)
        _ < 1 := by linarith
    have h1mq_ne : 1 - q ≠ 0 := by linarith
    have h1mqM_ne : 1 - q ^ (2 * 3 ^ m) ≠ 0 := by
      have : q ^ (2 * 3 ^ m) < 1 := pow_lt_one₀ hq_nn hq_lt1 (by positivity); linarith
    have hgeom : ∀ K : ℕ, (1 - q) * ∑ j ∈ Finset.range K, q ^ j = 1 - q ^ K := by
      intro K; induction K with
      | zero => simp
      | succ K ihK => rw [Finset.sum_range_succ, mul_add, ihK, pow_succ]; ring
    have hsum_q : ∑ j ∈ Finset.range (2 * 3 ^ m), q ^ j = (1 - q ^ (2 * 3 ^ m)) / (1 - q) :=
      eq_div_of_mul_eq h1mq_ne (by linarith [hgeom (2 * 3 ^ m)])
    unfold fracDualWalkWeight fracMomentPhi
    have hpull_f :
        ∑ j' ∈ Finset.range (2 * 3 ^ m),
          (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) * q ^ j' / (1 - q ^ (2 * 3 ^ m)) =
        ((3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - q ^ (2 * 3 ^ m))) *
          ∑ j' ∈ Finset.range (2 * 3 ^ m), q ^ j' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
    change ∑ j' ∈ Finset.range (2 * 3 ^ m),
      (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) * q ^ j' / (1 - q ^ (2 * 3 ^ m)) =
      (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (1 - q)
    rw [hpull_f, hsum_q]; field_simp [h1mq_ne, h1mqM_ne]
  have hwsum : ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
      dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' = fracMomentPhi v_min p γ := by
    have h1 := (hrec_all.2.2.2.1 m).2
    have hfac : ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
        dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' =
        (∑ j ∈ Finset.range (2 * 3 ^ m), dualWalkWeight p m j) *
        (∑ j' ∈ Finset.range (2 * 3 ^ m), fracDualWalkWeight v_min p γ m j') := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [hfac, h1, one_mul, hw_frac_sum]
  set C : ℝ := ∑ α ∈ Um, ∑ β : ZMod (3 ^ m), φ α β
  have h1 :
      ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
        3 * (dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j') * C =
      (3 * C) * ∑ j ∈ Finset.range (2 * 3 ^ m), ∑ j' ∈ Finset.range (2 * 3 ^ m),
        dualWalkWeight p m j * fracDualWalkWeight v_min p γ m j' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ => by ring
  rw [h1, hwsum]; ring

/-- **ALL-`m ≥ 1` HAAR-STATIONARY `Aff(ℤ/3^m ℤ)` FRACTIONAL-MOMENT CONTRACTION & PHASE SEPARATION (`[JJ1A]`)**:
1. Exact fractional-moment series `HasSum (fun j => p (1 - p)^j (2^{v_min + j} / 3)^{-γ}) (fracMomentPhi v_min p γ)`,
2. **ALL-`m ≥ 1` Exact Haar Left-Eigenvector Identity**:
   `∑_{α ∈ U_m, β} (fracDualWalkAvgOp v_min p γ m φ)(α, β) = fracMomentPhi v_min p γ * ∑_{α ∈ U_m, β} φ(α, β)`,
3. **Exact Critical `p = 1 / 2` Phase Separation**:
   - **`TRUE (v_min = 1)`**: `fracMomentPhi 1 (1 / 2) γ < 1` STRICTLY for **ALL `γ ∈ (0, 1)`**,
     `fracMomentPhi 1 (1 / 2) 1 = 1`, AND `fracMomentPhi 1 (1 / 2) (1 / 2) < 9473 / 10000 < 1` (`8 < 9`!),
   - **`SHIFT (v_min = 0)`**: `1 < fracMomentPhi 0 (1 / 2) γ` STRICTLY for **ALL `γ > 0`**,
   - **`V ≥ 2 (v_min = 2)`**: `fracMomentPhi 2 (1 / 2) γ < 1` STRICTLY for **ALL `γ > 0`**! -/
theorem haar_stationary_frac_moment_contraction_and_phase_separation :
    (∀ (v_min : ℕ) {p γ : ℝ}, 0 < p → p < 1 → 0 ≤ γ →
      HasSum (fun j : ℕ => p * (1 - p) ^ j * (((2 : ℝ) ^ (v_min + j) / 3) ^ (-γ)))
        (fracMomentPhi v_min p γ)) ∧
    (∀ (v_min m : ℕ), 1 ≤ m → ∀ {p γ : ℝ}, 0 < p → p < 1 → 0 ≤ γ →
      ∀ φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ,
        ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => α.val % 3 ≠ 0),
          ∑ β : ZMod (3 ^ m), fracDualWalkAvgOp v_min p γ m φ α β =
        fracMomentPhi v_min p γ *
          ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => α.val % 3 ≠ 0),
            ∑ β : ZMod (3 ^ m), φ α β) ∧
    (∀ {γ : ℝ}, 0 < γ → γ < 1 → fracMomentPhi 1 (1 / 2) γ < 1) ∧
    (fracMomentPhi 1 (1 / 2) 1 = 1 ∧ fracMomentPhi 1 (1 / 2) (1 / 2) < 9473 / 10000) ∧
    (∀ {γ : ℝ}, 0 < γ → 1 < fracMomentPhi 0 (1 / 2) γ) ∧
    (∀ {γ : ℝ}, 0 < γ → fracMomentPhi 2 (1 / 2) γ < 1) := by
  have hhas : ∀ (v_min : ℕ) {p γ : ℝ}, 0 < p → p < 1 → 0 ≤ γ →
      HasSum (fun j : ℕ => p * (1 - p) ^ j * (((2 : ℝ) ^ (v_min + j) / 3) ^ (-γ)))
        (fracMomentPhi v_min p γ) := by
    intro v_min p γ hp0 hp1 hγ0
    set q : ℝ := (1 - p) * (2 : ℝ) ^ (-γ)
    have h2ng_le1 : (2 : ℝ) ^ (-γ) ≤ 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hq_nn : 0 ≤ q := mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)
    have hq_lt1 : q < 1 := by
      calc q = (1 - p) * (2 : ℝ) ^ (-γ) := rfl
        _ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left h2ng_le1 (by linarith)
        _ < 1 := by linarith
    have hgeom := (hasSum_geometric_of_lt_one hq_nn hq_lt1).mul_left ((3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)))
    have hpt : ∀ j : ℕ, (3 : ℝ) ^ γ * p * (2 : ℝ) ^ (-γ * (v_min : ℝ)) * q ^ j =
        p * (1 - p) ^ j * (((2 : ℝ) ^ (v_min + j) / 3) ^ (-γ)) := by
      intro j
      have hdiv : ((2 : ℝ) ^ (v_min + j) / 3) ^ (-γ) = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ * (v_min : ℝ)) * ((2 : ℝ) ^ (-γ)) ^ j := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          div_inv_eq_mul, ← Real.rpow_natCast (2 : ℝ) (v_min + j), ← Real.rpow_mul (by norm_num),
          Nat.cast_add, mul_comm ((v_min : ℝ) + (j : ℝ)) (-γ), mul_add,
          Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) j,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        ring
      rw [hdiv]; dsimp only [q]; rw [mul_pow]; ring
    simp_rw [hpt] at hgeom
    convert hgeom using 1
    unfold fracMomentPhi; dsimp only [q]; rw [div_eq_mul_inv]
  have hden_pos : ∀ {γ : ℝ}, 0 < γ → 0 < 2 - (2 : ℝ) ^ (-γ) := by
    intro γ hγ0
    have hlt1 : (2 : ℝ) ^ (-γ) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  have hphi_half : ∀ (v_min : ℕ) (γ : ℝ),
      fracMomentPhi v_min (1 / 2) γ = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ * (v_min : ℝ)) / (2 - (2 : ℝ) ^ (-γ)) := by
    intro v_min γ; unfold fracMomentPhi
    have h1 : (1 - (1 / 2 : ℝ)) * (2 : ℝ) ^ (-γ) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ) := by norm_num
    have h2 : 1 - (1 / 2 : ℝ) * (2 : ℝ) ^ (-γ) = (1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (-γ)) := by ring
    rw [h1, h2, show (3 : ℝ) ^ γ * (1 / 2) * (2 : ℝ) ^ (-γ * (v_min : ℝ)) =
      (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ * (v_min : ℝ)) * (1 / 2) by ring,
      show (1 / 2 : ℝ) * (2 - (2 : ℝ) ^ (-γ)) = (2 - (2 : ℝ) ^ (-γ)) * (1 / 2) by ring,
      mul_div_mul_right _ _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  -- TRUE (v_min = 1) < 1 for ALL γ ∈ (0, 1) via strictConvexOn_exp!
  have htrue_lt1 : ∀ {γ : ℝ}, 0 < γ → γ < 1 → fracMomentPhi 1 (1 / 2) γ < 1 := by
    intro γ hγ0 hγ1
    rw [hphi_half 1 γ, Nat.cast_one, mul_one, div_lt_one (hden_pos hγ0)]
    have h32 : (3 / 2 : ℝ) ^ γ < (1 - γ) * 1 + γ * (3 / 2) := by
      have hne : (0 : ℝ) ≠ Real.log (3 / 2) := (Real.log_pos (by norm_num : (1 : ℝ) < 3 / 2)).ne
      have hc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (3 / 2)))
        hne (by linarith : 0 < 1 - γ) hγ0 (by ring : (1 - γ) + γ = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hc
      have heq : (3 / 2 : ℝ) ^ γ = Real.exp (γ * Real.log (3 / 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_comm]
      rwa [heq]
    have h12 : (1 / 2 : ℝ) ^ γ < (1 - γ) * 1 + γ * (1 / 2) := by
      have hne : (0 : ℝ) ≠ Real.log (1 / 2) :=
        (Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).ne'
      have hc := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 / 2)))
        hne (by linarith : 0 < 1 - γ) hγ0 (by ring : (1 - γ) + γ = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)] at hc
      have heq : (1 / 2 : ℝ) ^ γ = Real.exp (γ * Real.log (1 / 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_comm]
      rwa [heq]
    have h32_eq : (3 / 2 : ℝ) ^ γ = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
    have h12_eq : (1 / 2 : ℝ) ^ γ = (2 : ℝ) ^ (-γ) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    linarith
  -- TRUE at γ = 1 and γ = 1/2 (8 < 9 certificate!)
  have htrue_1 : fracMomentPhi 1 (1 / 2) 1 = 1 := by
    rw [hphi_half 1 1]; norm_num
  have htrue_half : fracMomentPhi 1 (1 / 2) (1 / 2) < 9473 / 10000 := by
    rw [hphi_half 1 (1 / 2), Nat.cast_one, mul_one]
    have hden : 0 < 2 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) := hden_pos (by norm_num)
    rw [div_lt_iff₀ hden]
    have hs2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
    have hs3 : (3 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 3 := (Real.sqrt_eq_rpow 3).symm
    rw [hs2, hs3]
    have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_hi : Real.sqrt 2 < 141422 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsqrt2_lo : (141421 / 100000 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrt3_hi : Real.sqrt 3 < 173206 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hgoal : Real.sqrt 3 < (9473 / 10000 : ℝ) * (2 * Real.sqrt 2 - 1) := by linarith
    calc Real.sqrt 3 * (Real.sqrt 2)⁻¹
        = Real.sqrt 3 / Real.sqrt 2 := by rw [div_eq_mul_inv]
      _ < (9473 / 10000 : ℝ) * (2 - (Real.sqrt 2)⁻¹) := by
          rw [div_lt_iff₀ h2pos]
          have : (9473 / 10000 : ℝ) * (2 - (Real.sqrt 2)⁻¹) * Real.sqrt 2 =
              (9473 / 10000 : ℝ) * (2 * Real.sqrt 2 - 1) := by
            field_simp [h2pos.ne']
          linarith
  -- SHIFT (v_min = 0) > 1 for ALL γ > 0!
  have hshift_gt1 : ∀ {γ : ℝ}, 0 < γ → 1 < fracMomentPhi 0 (1 / 2) γ := by
    intro γ hγ0
    rw [hphi_half 0 γ, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, one_lt_div (hden_pos hγ0)]
    have h32_gt1 : (1 : ℝ) < (3 / 2 : ℝ) ^ (γ / 2) :=
      Real.one_lt_rpow (by norm_num) (by linarith)
    have hsq : 0 ≤ ((3 : ℝ) ^ (γ / 2) - (2 : ℝ) ^ (-(γ / 2))) ^ 2 := sq_nonneg _
    have h3sq : ((3 : ℝ) ^ (γ / 2)) ^ 2 = (3 : ℝ) ^ γ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have h2sq : ((2 : ℝ) ^ (-(γ / 2))) ^ 2 = (2 : ℝ) ^ (-γ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    have hprod : (3 : ℝ) ^ (γ / 2) * (2 : ℝ) ^ (-(γ / 2)) = (3 / 2 : ℝ) ^ (γ / 2) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
      rfl
    nlinarith
  -- V ≥ 2 (v_min = 2) < 1 for ALL γ > 0!
  have hv2_lt1 : ∀ {γ : ℝ}, 0 < γ → fracMomentPhi 2 (1 / 2) γ < 1 := by
    intro γ hγ0
    rw [hphi_half 2 γ, Nat.cast_ofNat, div_lt_one (hden_pos hγ0)]
    have h34_lt1 : (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ * 2) < 1 := by
      have heq : (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ * 2) = (3 / 4 : ℝ) ^ γ := by
        rw [Real.div_rpow (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, ← Real.rpow_neg (by norm_num)]
        congr 2; ring
      rw [heq]; exact Real.rpow_lt_one (by norm_num) (by norm_num) hγ0
    have h2ng_lt1 : (2 : ℝ) ^ (-γ) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  exact ⟨hhas, fun v_min m hm _ _ hp0 hp1 hγ0 φ => fracDualWalkAvgOp_haar_eig_w10 hp0 hp1 v_min m hm hγ0 φ,
    htrue_lt1, ⟨htrue_1, htrue_half⟩, hshift_gt1, hv2_lt1⟩

/-- Exact Haar-stationary Archimedean Lyapunov exponent `λ_∞(v_min, p) = (v_min + (1 - p) / p) log 2 - log 3`. -/
noncomputable def archimedeanDrift (v_min : ℕ) (p : ℝ) : ℝ :=
  ((v_min : ℝ) + (1 - p) / p) * Real.log 2 - Real.log 3

/-- **EXACT ARCHIMEDEAN DRIFT SIGN-FLIP & STEP-`1` PARITY LOCK (`[JI1B]`)**:
1. Exact marginal expectation series:
   `HasSum (fun j : ℕ => p * (1 - p)^j * Real.log ((2 : ℝ) ^ (v_min + j) / 3)) (archimedeanDrift v_min p)`,
2. **Exact Critical `p = 1 / 2` Sign-Flip**:
   - `SHIFT (v_min = 0)`: `archimedeanDrift 0 (1 / 2) = Real.log (2 / 3) < 0` (CONTRACTIVE in `ℝ`!),
   - `TRUE (v_min = 1)`: `archimedeanDrift 1 (1 / 2) = Real.log (4 / 3) > 0` AND
     **`0 < archimedeanDrift 1 p` FOR ALL `p ∈ (0, 1 / 2]`** (EXPANSIVE on `100%` of `(0, 1 / 2]`!),
   - `V ≥ 2 (v_min = 2)`: `archimedeanDrift 2 (1 / 2) = Real.log (8 / 3) > 0`,
3. **Exact Step-`1` Parity Lock at `T_4 = (4, 1)`**: in `ZMod 3`, at `(α, β) = (1, 1)` with `p = 1 / 2`,
   the total valid `3`-adic transition weight is EXACTLY `2 / 3` for BOTH `SHIFT` (`v_min = 0`) and `TRUE` (`v_min = 1`)! -/
theorem archimedean_drift_sign_flip_and_step1_parity_lock :
    (∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 →
      HasSum (fun j : ℕ => p * (1 - p) ^ j * Real.log ((2 : ℝ) ^ (v_min + j) / 3))
        (archimedeanDrift v_min p)) ∧
    (archimedeanDrift 0 (1 / 2) = Real.log (2 / 3) ∧ archimedeanDrift 0 (1 / 2) < 0) ∧
    (archimedeanDrift 1 (1 / 2) = Real.log (4 / 3) ∧
      ∀ {p : ℝ}, 0 < p → p ≤ 1 / 2 → 0 < archimedeanDrift 1 p) ∧
    (archimedeanDrift 2 (1 / 2) = Real.log (8 / 3) ∧ 0 < archimedeanDrift 2 (1 / 2)) ∧
    (∀ v_min : ℕ, v_min = 0 ∨ v_min = 1 →
      3 * ∑ j ∈ Finset.range 2, ∑ j' ∈ Finset.range 2,
        (let a : ZMod 3 := (1 : ZMod 3) * (2 : ZMod 3) ^ j' * (2 : ZMod 3) ^ j
         let c : ZMod 3 := a + (2 : ZMod 3) ^ (v_min + j') * 1
         if c.val % 3 = 1 then dualWalkWeight (1 / 2) 0 j * dualWalkWeight (1 / 2) 0 j' else 0) =
      2 / 3) := by
  have hhas : ∀ (v_min : ℕ) {p : ℝ}, 0 < p → p < 1 →
      HasSum (fun j : ℕ => p * (1 - p) ^ j * Real.log ((2 : ℝ) ^ (v_min + j) / 3))
        (archimedeanDrift v_min p) := by
    intro v_min p hp0 hp1
    set r : ℝ := 1 - p
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    have hgeom : HasSum (fun j : ℕ => p * r ^ j) 1 := by
      have h := (hasSum_geometric_of_lt_one hr0.le hr1).mul_left p
      have h1 : p * (1 - r)⁻¹ = 1 := by dsimp only [r]; field_simp [hp0.ne']; ring
      rwa [h1] at h
    have hmean : HasSum (fun j : ℕ => p * r ^ j * (j : ℝ)) (r / p) := by
      -- Prove via exact partial sum formula ∑_{j < n} p * r^j * j = (r/p) - (r^n / p) * (r + n * p)!
      have hpart : ∀ n : ℕ, ∑ j ∈ Finset.range n, p * r ^ j * (j : ℝ) =
          r / p - r ^ n * (r / p + (n : ℝ)) := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
            rw [Finset.sum_range_succ, ihn, pow_succ, Nat.cast_succ]
            have hp_eq : p = 1 - r := by dsimp only [r]; ring
            field_simp [hp0.ne']; rw [hp_eq]; ring
      have hnn : ∀ j : ℕ, 0 ≤ p * r ^ j * (j : ℝ) := fun j => by positivity
      refine (hasSum_iff_tendsto_nat_of_nonneg hnn (r / p)).mpr ?_
      simp_rw [hpart]
      have hpow0 : Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
      -- Show n * r^n → 0 via r^n ≤ 1 / (1 + n * (1/r - 1))? Even simpler: r^n * n ≤ (2/(1-r))^2 / n using binomial!
      -- Actually: choose s = (1 + r) / 2 ∈ (r, 1), or just use (r / √r)^n * n! Better: HasSum.tendsto_sum_nat on ∑_{k} r^k!
      -- Even simpler: prove n * r^n → 0 directly from (1 + t)^n ≥ n(n-1)/2 * t^2 with t = 1/r - 1 > 0!
      have hnr0 : Filter.Tendsto (fun n : ℕ => r ^ n * (n : ℝ)) Filter.atTop (nhds 0) := by
        set t : ℝ := r⁻¹ - 1
        have ht0 : 0 < t := by
          have : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1; linarith
        have hbound : ∀ n : ℕ, 2 ≤ n → r ^ n * (n : ℝ) ≤ 2 / (t ^ 2 * ((n : ℝ) - 1)) := by
          intro n hn
          -- (1 + t)^n ≥ (n*(n-1)/2) * t^2 by simple induction!
          have hbin : ∀ m : ℕ, (m : ℝ) * ((m : ℝ) - 1) / 2 * t ^ 2 ≤ (1 + t) ^ m := by
            intro m; induction m with
            | zero => simp
            | succ m ihm =>
                have hlin : 1 + (m : ℝ) * t ≤ (1 + t) ^ m := one_add_mul_le_pow (by linarith) m
                rw [pow_succ, Nat.cast_succ]
                calc ((m : ℝ) + 1) * ((m : ℝ) + 1 - 1) / 2 * t ^ 2
                    = (m : ℝ) * ((m : ℝ) - 1) / 2 * t ^ 2 + (m : ℝ) * t ^ 2 := by ring
                  _ ≤ (1 + t) ^ m + (1 + (m : ℝ) * t) * t := by nlinarith
                  _ ≤ (1 + t) ^ m + (1 + t) ^ m * t := by nlinarith
                  _ = (1 + t) ^ m * (1 + t) := by ring
          have h1pt : 1 + t = r⁻¹ := by dsimp only [t]; ring
          have hb := hbin n
          rw [h1pt, inv_pow] at hb
          have hnm1 : 0 < (n : ℝ) - 1 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          have hrn_pos : 0 < r ^ n := pow_pos hr0 n
          have hmul := mul_le_mul_of_nonneg_left hb hrn_pos.le
          rw [mul_inv_cancel₀ hrn_pos.ne'] at hmul
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hhi : Filter.Tendsto (fun n : ℕ => 2 / (t ^ 2 * ((n : ℝ) - 1))) Filter.atTop (nhds 0) := by
          have hden : Filter.Tendsto (fun n : ℕ => t ^ 2 * ((n : ℝ) - 1)) Filter.atTop Filter.atTop :=
            Filter.Tendsto.const_mul_atTop (sq_pos_of_pos ht0)
              (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
          simpa using tendsto_const_nhds.div_atTop hden
        refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity)
          (Filter.eventually_atTop.mpr ⟨2, hbound⟩) hhi
      have htail : Filter.Tendsto (fun n : ℕ => r ^ n * (r / p + (n : ℝ))) Filter.atTop (nhds 0) := by
        have h1 : (fun n : ℕ => r ^ n * (r / p + (n : ℝ))) =
            fun (n : ℕ) => r ^ n * (r / p) + r ^ n * (n : ℝ) := by funext n; ring
        rw [h1]
        simpa using (hpow0.mul_const (r / p)).add hnr0
      simpa using tendsto_const_nhds.sub htail
    have hcomb := ((hgeom.mul_right ((v_min : ℝ) * Real.log 2 - Real.log 3)).add
      (hmean.mul_right (Real.log 2)))
    have hpt : ∀ j : ℕ, p * r ^ j * ((v_min : ℝ) * Real.log 2 - Real.log 3) + p * r ^ j * (j : ℝ) * Real.log 2 =
        p * (1 - p) ^ j * Real.log ((2 : ℝ) ^ (v_min + j) / 3) := by
      intro j
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Nat.cast_add]
      dsimp only [r]; ring
    simp_rw [hpt] at hcomb
    convert hcomb using 1
    unfold archimedeanDrift; dsimp only [r]; ring
  have hsh : archimedeanDrift 0 (1 / 2) = Real.log (2 / 3) ∧ archimedeanDrift 0 (1 / 2) < 0 := by
    have heq : archimedeanDrift 0 (1 / 2) = Real.log (2 / 3) := by
      unfold archimedeanDrift; rw [Real.log_div (by norm_num) (by norm_num)]; norm_num
    exact ⟨heq, heq.symm ▸ Real.log_neg (by norm_num) (by norm_num)⟩
  have htr : archimedeanDrift 1 (1 / 2) = Real.log (4 / 3) ∧
      ∀ {p : ℝ}, 0 < p → p ≤ 1 / 2 → 0 < archimedeanDrift 1 p := by
    have heq : archimedeanDrift 1 (1 / 2) = Real.log (4 / 3) := by
      unfold archimedeanDrift
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have hpos_half : 0 < archimedeanDrift 1 (1 / 2) := heq.symm ▸ Real.log_pos (by norm_num)
    refine ⟨heq, fun {p} hp0 hp_le => ?_⟩
    have hge : archimedeanDrift 1 (1 / 2) ≤ archimedeanDrift 1 p := by
      unfold archimedeanDrift
      have hrat : (1 : ℝ) ≤ (1 - p) / p := by rw [le_div_iff₀ hp0]; linarith
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h12 : (1 - (1 / 2 : ℝ)) / (1 / 2) = 1 := by norm_num
      rw [h12]; nlinarith
    linarith
  have hv2 : archimedeanDrift 2 (1 / 2) = Real.log (8 / 3) ∧ 0 < archimedeanDrift 2 (1 / 2) := by
    have heq : archimedeanDrift 2 (1 / 2) = Real.log (8 / 3) := by
      unfold archimedeanDrift
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num
    exact ⟨heq, heq.symm ▸ Real.log_pos (by norm_num)⟩
  have hpar : ∀ v_min : ℕ, v_min = 0 ∨ v_min = 1 →
      3 * ∑ j ∈ Finset.range 2, ∑ j' ∈ Finset.range 2,
        (let a : ZMod 3 := (1 : ZMod 3) * (2 : ZMod 3) ^ j' * (2 : ZMod 3) ^ j
         let c : ZMod 3 := a + (2 : ZMod 3) ^ (v_min + j') * 1
         if c.val % 3 = 1 then dualWalkWeight (1 / 2) 0 j * dualWalkWeight (1 / 2) 0 j' else 0) =
      2 / 3 := by
    intro v_min hv
    have hw0 : dualWalkWeight (1 / 2) 0 0 = 2 / 3 := by unfold dualWalkWeight; norm_num
    have hw1 : dualWalkWeight (1 / 2) 0 1 = 1 / 3 := by unfold dualWalkWeight; norm_num
    rcases hv with rfl | rfl <;> (
      rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
        Finset.sum_range_succ, Finset.sum_range_one]
      dsimp only
      simp only [show (((1 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ (0 + 0) * 1 : ZMod 3).val % 3) = 2 by decide,
        show (((1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ (0 + 1) * 1 : ZMod 3).val % 3) = 1 by decide,
        show (((1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ (0 + 0) * 1 : ZMod 3).val % 3) = 0 by decide,
        show (((1 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ (0 + 1) * 1 : ZMod 3).val % 3) = 0 by decide,
        show (((1 : ZMod 3) * 2 ^ 0 * 2 ^ 0 + 2 ^ (1 + 0) * 1 : ZMod 3).val % 3) = 0 by decide,
        show (((1 : ZMod 3) * 2 ^ 1 * 2 ^ 0 + 2 ^ (1 + 1) * 1 : ZMod 3).val % 3) = 0 by decide,
        show (((1 : ZMod 3) * 2 ^ 0 * 2 ^ 1 + 2 ^ (1 + 0) * 1 : ZMod 3).val % 3) = 1 by decide,
        show (((1 : ZMod 3) * 2 ^ 1 * 2 ^ 1 + 2 ^ (1 + 1) * 1 : ZMod 3).val % 3) = 2 by decide,
        show ¬((0 : ℕ) = 1) by decide, show ¬((2 : ℕ) = 1) by decide, ↓reduceIte, hw0, hw1]
      norm_num)
  exact ⟨hhas, hsh, htr, hv2, hpar⟩

-- ============================================================================
-- §3. `[JJ1B]` `4`-LINE DYADIC INTEGRALITY & HARD INTEGRAL FLOOR ON `Ω_{≥1}`
-- ============================================================================

/-- Dyadic rational ring `ℤ[1/2]`: `β = a · 2^e` for integers `a, e : ℤ`. -/
def IsDyadicRat (β : ℚ) : Prop :=
  ∃ (a e : ℤ), β = (a : ℚ) * (2 : ℚ) ^ e

/-- `3`-adic integrality and divisibility by `3` on `ℚ`: `3 ∤ q.den` and `3 ∣ q.num`. -/
def ValidThreeAdicRat (q : ℚ) : Prop :=
  q.den % 3 ≠ 0 ∧ (3 : ℤ) ∣ q.num

/-- Valid `v_min ≥ 1` `3`-adic rational dual-walk transition `(k, β) →^{(V, V')} (k', β')`. -/
def IsValidDualStepQ (V V' : ℕ) (k : ℤ) (β : ℚ) : Prop :=
  1 ≤ V ∧ 1 ≤ V' ∧ ValidThreeAdicRat ((2 : ℚ) ^ (k + (V : ℤ) - (V' : ℤ)) + (2 : ℚ) ^ V * β - 1)

/-- Reachability in `n` valid `v_min ≥ 1` dual-walk steps from `T_4^d` (`d ≥ 1`). -/
inductive ReachableFromT4 : ℕ → ℤ → ℚ → Prop
  | base (d : ℕ) (hd : 1 ≤ d) : ReachableFromT4 0 (2 * (d : ℤ)) (((4 ^ d - 1 : ℕ) : ℚ) / 3)
  | step {n V V' : ℕ} {k : ℤ} {β : ℚ} :
      ReachableFromT4 n k β → IsValidDualStepQ V V' k β →
      ReachableFromT4 (n + 1) (dualAffineStepQ V V' k β).1 (dualAffineStepQ V V' k β).2

/-- **`4`-LINE DYADIC INTEGRALITY & HARD ADELIC INTEGRAL FLOOR ON `Ω_{≥1}` (`[JJ1B]`)**:
1. `IsDyadicRat q ↔ ∃ n : ℕ, q.den = 2 ^ n`,
2. **Dyadic Closure**: Every `3`-adic-valid step `IsValidDualStepQ V V' k β` preserves
   `InTwoAdicTrap k β ∧ IsDyadicRat β` (ZERO `3` ever enters the denominator!),
3. **Hard Adelic Product & Archimedean Integral Floor**: Every `(k, β) ∈ Ω_{≥1}` with `IsDyadicRat β` has
   exact representation `β = m · 2^v` (`m : ℤ` odd, `m ≠ 0`) satisfying:
   - **`|β| · 2^{-v} = |m| ≥ 1`** (`|β|_∞ · |β|_2 = |m(β)| ∈ 2ℕ + 1 ≥ 1`), AND
   - **`min (1 : ℚ) ((2 : ℚ) ^ k) ≤ |β|`** ALWAYS!
4. **Universal `n`-Step Trajectory Floor**: Every `ReachableFromT4 n k β` satisfies
   `InTwoAdicTrap k β ∧ IsDyadicRat β ∧ min (1 : ℚ) ((2 : ℚ) ^ k) ≤ |β|`! -/
theorem dyadic_integrality_and_hard_integral_floor_on_omega :
    (∀ q : ℚ, IsDyadicRat q ↔ ∃ n : ℕ, q.den = 2 ^ n) ∧
    (∀ {V V' : ℕ} {k : ℤ} {β : ℚ}, IsValidDualStepQ V V' k β →
      InTwoAdicTrap k β → IsDyadicRat β →
      InTwoAdicTrap (dualAffineStepQ V V' k β).1 (dualAffineStepQ V V' k β).2 ∧
      IsDyadicRat (dualAffineStepQ V V' k β).2) ∧
    (∀ {k : ℤ} {β : ℚ}, InTwoAdicTrap k β → IsDyadicRat β →
      (∃ (m v : ℤ), Odd m ∧ m ≠ 0 ∧ β = (m : ℚ) * (2 : ℚ) ^ v ∧
        (0 ≤ k → 0 ≤ v) ∧ (k < 0 → v = k) ∧
        (1 : ℚ) ≤ |β| * (2 : ℚ) ^ (-v)) ∧
      min (1 : ℚ) ((2 : ℚ) ^ k) ≤ |β|) ∧
    (∀ {n : ℕ} {k : ℤ} {β : ℚ}, ReachableFromT4 n k β →
      InTwoAdicTrap k β ∧ IsDyadicRat β ∧ min (1 : ℚ) ((2 : ℚ) ^ k) ≤ |β|) := by
  have hdyad_iff : ∀ q : ℚ, IsDyadicRat q ↔ ∃ n : ℕ, q.den = 2 ^ n := by
    intro q; constructor
    · rintro ⟨a, e, hq⟩
      by_cases he : 0 ≤ e
      · set m : ℕ := e.toNat
        have he_eq : e = (m : ℤ) := by dsimp only [m]; omega
        have hq_int : q = ((a * (2 : ℤ) ^ m : ℤ) : ℚ) := by
          rw [hq, he_eq, zpow_natCast]; push_cast; rfl
        refine ⟨0, ?_⟩
        rw [hq_int, Rat.den_intCast, pow_zero]
      · set m : ℕ := (-e).toNat
        have he_eq : e = -(m : ℤ) := by dsimp only [m]; omega
        have hq_div : q = (a : ℚ) / ((2 ^ m : ℕ) : ℚ) := by
          rw [hq, he_eq, zpow_neg, zpow_natCast, div_eq_mul_inv]; push_cast; rfl
        have hdvd : q.den ∣ 2 ^ m := by
          have hmul : (q.num : ℚ) * ((2 ^ m : ℕ) : ℚ) = (a : ℚ) * (q.den : ℚ) := by
            have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / ((2 ^ m : ℕ) : ℚ) :=
              (Rat.num_div_den q).trans hq_div
            have h2m : ((2 ^ m : ℕ) : ℚ) ≠ 0 := by positivity
            have hqd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
            field_simp [h2m, hqd] at h1
            linarith
          have hmul_int : q.num * ((2 ^ m : ℕ) : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hmul
          have hmul_nat : q.num.natAbs * 2 ^ m = a.natAbs * q.den := by
            have h := congrArg Int.natAbs hmul_int
            rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
            exact h
          exact q.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩
        obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
        exact ⟨k, hk⟩
    · rintro ⟨n, hn⟩
      refine ⟨q.num, -(n : ℤ), ?_⟩
      conv_lhs => rw [← Rat.num_div_den q]
      rw [hn, zpow_neg, zpow_natCast, div_eq_mul_inv]; push_cast; rfl
  have hdyad_add : ∀ {x y : ℚ}, IsDyadicRat x → IsDyadicRat y → IsDyadicRat (x + y) := by
    rintro x y ⟨a₁, e₁, rfl⟩ ⟨a₂, e₂, rfl⟩
    set e := min e₁ e₂
    set d₁ := (e₁ - e).toNat
    set d₂ := (e₂ - e).toNat
    have he1 : e₁ = e + (d₁ : ℤ) := by dsimp only [e, d₁]; omega
    have he2 : e₂ = e + (d₂ : ℤ) := by dsimp only [e, d₂]; omega
    refine ⟨a₁ * (2 : ℤ) ^ d₁ + a₂ * (2 : ℤ) ^ d₂, e, ?_⟩
    rw [he1, he2, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast, zpow_natCast]
    push_cast; ring
  have hdyad_sub : ∀ {x y : ℚ}, IsDyadicRat x → IsDyadicRat y → IsDyadicRat (x - y) := by
    rintro x y hx ⟨a₂, e₂, rfl⟩
    rw [sub_eq_add_neg]
    exact hdyad_add hx ⟨-a₂, e₂, by push_cast; ring⟩
  have hdyad_zpow : ∀ e : ℤ, IsDyadicRat ((2 : ℚ) ^ e) := fun e => ⟨1, e, by simp⟩
  have hdyad_mul_zpow : ∀ {x : ℚ}, IsDyadicRat x → ∀ e : ℤ, IsDyadicRat ((2 : ℚ) ^ e * x) := by
    rintro x ⟨a, e₀, rfl⟩ e
    exact ⟨a, e + e₀, by rw [zpow_add₀ (by norm_num)]; ring⟩
  have hdyad_div3 : ∀ {q : ℚ}, IsDyadicRat q → ValidThreeAdicRat q → IsDyadicRat (q / 3) := by
    intro q hq ⟨_, ⟨m, hm⟩⟩
    obtain ⟨n, hn⟩ := (hdyad_iff q).mp hq
    refine ⟨m, -(n : ℤ), ?_⟩
    rw [← Rat.num_div_den q, hm, hn, zpow_neg, zpow_natCast]
    push_cast; ring
  have hpres : ∀ {V V' : ℕ} {k : ℤ} {β : ℚ}, IsValidDualStepQ V V' k β →
      InTwoAdicTrap k β → IsDyadicRat β →
      InTwoAdicTrap (dualAffineStepQ V V' k β).1 (dualAffineStepQ V V' k β).2 ∧
      IsDyadicRat (dualAffineStepQ V V' k β).2 := by
    intro V V' k β ⟨hV, hV', hval3⟩ htr hdy
    refine ⟨two_adic_trap_omega_invariance_and_shift_step2_shattering.2.2.1 hV hV' htr, ?_⟩
    dsimp only [dualAffineStepQ]
    have hnum_dy : IsDyadicRat ((2 : ℚ) ^ (k + (V : ℤ) - (V' : ℤ)) + (2 : ℚ) ^ V * β - 1) := by
      have h1 : IsDyadicRat ((2 : ℚ) ^ V * β) := by
        rw [← zpow_natCast (2 : ℚ) V]; exact hdyad_mul_zpow hdy (V : ℤ)
      exact hdyad_sub (hdyad_add (hdyad_zpow _) h1) ⟨1, 0, by simp⟩
    exact hdyad_div3 hnum_dy hval3
  have hfloor : ∀ {k : ℤ} {β : ℚ}, InTwoAdicTrap k β → IsDyadicRat β →
      (∃ (m v : ℤ), Odd m ∧ m ≠ 0 ∧ β = (m : ℚ) * (2 : ℚ) ^ v ∧
        (0 ≤ k → 0 ≤ v) ∧ (k < 0 → v = k) ∧
        (1 : ℚ) ≤ |β| * (2 : ℚ) ^ (-v)) ∧
      min (1 : ℚ) ((2 : ℚ) ^ k) ≤ |β| := by
    intro k β ⟨v, ⟨a, b, ha, hb, hβ_val⟩, hpos, hneg⟩ hdy
    obtain ⟨n, hn⟩ := (hdyad_iff β).mp hdy
    -- Show b ∣ a using β.den = 2^n and Odd b!
    have hbdvd : (b : ℤ) ∣ a := by
      have hb_ne : (b : ℚ) ≠ 0 := by
        intro h0; have : b = 0 := Nat.cast_eq_zero.mp h0; rcases hb with ⟨q, hq⟩; omega
      have hqd_ne : (β.den : ℚ) ≠ 0 := by exact_mod_cast β.pos.ne'
      have heq_q : (β.num : ℚ) / (β.den : ℚ) = (2 : ℚ) ^ v * ((a : ℚ) / (b : ℚ)) := by
        rw [Rat.num_div_den]; exact hβ_val
      have hcop_b2 : ∀ s : ℕ, IsCoprime (b : ℤ) ((2 : ℤ) ^ s) := fun s =>
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h => by
          rcases hb with ⟨q, hq⟩; rcases h with ⟨t, ht⟩; omega)).symm.pow_right s |>.isCoprime
      by_cases hv : 0 ≤ v
      · set s : ℕ := v.toNat
        have hv_eq : v = (s : ℤ) := by dsimp only [s]; omega
        rw [hv_eq, zpow_natCast, hn] at heq_q
        have h2n : ((2 ^ n : ℕ) : ℚ) ≠ 0 := by positivity
        have hcross_q : (β.num : ℚ) * (b : ℚ) = ((2 : ℚ) ^ s * (a : ℚ)) * ((2 ^ n : ℕ) : ℚ) := by
          field_simp [hb_ne, h2n] at heq_q; linarith
        have hcross : β.num * (b : ℤ) = (2 : ℤ) ^ (s + n) * a := by
          have : β.num * (b : ℤ) = (2 : ℤ) ^ s * a * ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hcross_q
          rw [this, pow_add]; push_cast; ring
        exact (hcop_b2 (s + n)).dvd_of_dvd_mul_left ⟨β.num, by linarith⟩
      · set s : ℕ := (-v).toNat
        have hv_eq : v = -(s : ℤ) := by dsimp only [s]; omega
        rw [hv_eq, zpow_neg, zpow_natCast, hn] at heq_q
        have h2n : ((2 ^ n : ℕ) : ℚ) ≠ 0 := by positivity
        have h2s : ((2 : ℚ) ^ s) ≠ 0 := by positivity
        have hcross_q : (β.num : ℚ) * ((2 : ℚ) ^ s * (b : ℚ)) = (a : ℚ) * ((2 ^ n : ℕ) : ℚ) := by
          field_simp [hb_ne, h2n, h2s] at heq_q; linarith
        have hcross : β.num * (2 : ℤ) ^ s * (b : ℤ) = (2 : ℤ) ^ n * a := by
          have : β.num * ((2 : ℤ) ^ s * (b : ℤ)) = a * ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast hcross_q
          push_cast at this ⊢; linarith
        exact (hcop_b2 n).dvd_of_dvd_mul_left ⟨β.num * (2 : ℤ) ^ s, by linarith⟩
    rcases hbdvd with ⟨m, hm⟩
    have hm_odd : Odd m := by
      rcases Int.even_or_odd m with ⟨t, ht⟩ | hodd
      · exfalso; rcases ha with ⟨u, hu⟩
        have h2eq : 2 * ((b : ℤ) * t) = 2 * u + 1 := by rw [← hu, hm, ht]; ring
        omega
      · exact hodd
    have hm_ne : m ≠ 0 := by rintro rfl; rcases hm_odd with ⟨t, ht⟩; omega
    have hβ_eq : β = (m : ℚ) * (2 : ℚ) ^ v := by
      have hb_ne : (b : ℚ) ≠ 0 := by
        intro h0; have : b = 0 := Nat.cast_eq_zero.mp h0; rcases hb with ⟨q, hq⟩; omega
      rw [hβ_val, hm]; push_cast; field_simp [hb_ne]
    have hm_abs_ge1 : (1 : ℚ) ≤ |(m : ℚ)| := by
      have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
      exact_mod_cast h1
    have h2v_pos : (0 : ℚ) < (2 : ℚ) ^ v := zpow_pos (by norm_num) v
    have hβ_abs : |β| = |(m : ℚ)| * (2 : ℚ) ^ v := by
      rw [hβ_eq, abs_mul, abs_of_pos h2v_pos]
    have hprod_ge1 : (1 : ℚ) ≤ |β| * (2 : ℚ) ^ (-v) := by
      rw [hβ_abs, mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
      exact hm_abs_ge1
    have hmin_le : min (1 : ℚ) ((2 : ℚ) ^ k) ≤ |β| := by
      have h2v_le : (2 : ℚ) ^ v ≤ |β| := by
        rw [hβ_abs]; nlinarith
      by_cases hk : 0 ≤ k
      · have hv_nn := hpos hk
        have h1_le : (1 : ℚ) ≤ (2 : ℚ) ^ v := one_le_zpow₀ (by norm_num) hv_nn
        exact le_trans (min_le_left _ _) (le_trans h1_le h2v_le)
      · have hv_eq := hneg (by omega)
        rw [hv_eq] at h2v_le
        exact le_trans (min_le_right _ _) h2v_le
    exact ⟨⟨m, v, hm_odd, hm_ne, hβ_eq, hpos, hneg, hprod_ge1⟩, hmin_le⟩
  have hreach : ∀ {n : ℕ} {k : ℤ} {β : ℚ}, ReachableFromT4 n k β →
      InTwoAdicTrap k β ∧ IsDyadicRat β ∧ min (1 : ℚ) ((2 : ℚ) ^ k) ≤ |β| := by
    intro n k β hr
    induction hr with
    | base d hd =>
        have htr := two_adic_trap_omega_invariance_and_shift_step2_shattering.1 d hd
        have h3dvd : 3 ∣ (4 ^ d - 1) := by
          clear htr hd
          induction d with
          | zero => decide
          | succ k ihk =>
              have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
              have h2 : 4 ^ (k + 1) - 1 = 4 * (4 ^ k - 1) + 3 := by
                rw [pow_succ']; omega
              rw [h2]; exact dvd_add (dvd_mul_of_dvd_right ihk 4) dvd_rfl
        have hdy : IsDyadicRat (((4 ^ d - 1 : ℕ) : ℚ) / 3) := by
          rcases h3dvd with ⟨m, hm⟩
          refine ⟨(m : ℤ), 0, ?_⟩
          rw [hm]; push_cast; ring
        exact ⟨htr, hdy, (hfloor htr hdy).2⟩
    | step _ hstep ih =>
        rcases hpres hstep ih.1 ih.2.1 with ⟨htr', hdy'⟩
        exact ⟨htr', hdy', (hfloor htr' hdy').2⟩
  exact ⟨hdyad_iff, hpres, hfloor, hreach⟩

-- ============================================================================
-- §4. `[JJ1C]` BARRIER #13 (`3^M`-WELL DIAGONAL DRIFT-FLIP & `(3^M - 1) / 2`
--     JUMP OBSTRUCTION) & WAVE 10 MASTER CAPSTONE
-- ============================================================================

/-- **BARRIER #13 — `3^M`-WELL DIAGONAL DRIFT-FLIP & `1`-STEP `(3^M - 1) / 2` JUMP OBSTRUCTION (`[JJ1C]`)**:
1. **Local Diagonal Archimedean Drift-Flip**: Along the `V = V'` self-loop (`Geom(3/4)`, `E[V | V = V'] = 4/3 < log_2 3`),
   `(4 / 3 : ℝ) * Real.log 2 - Real.log 3 < 0` (`16 < 27`),
2. **Exact Diagonal Fractional-Moment Series & Universal `∀ γ > 0` Obstruction**:
   `HasSum (fun j : ℕ => 3 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 * (((2 : ℝ) ^ (j + 1) / 3) ^ (-γ))) ((3 : ℝ) ^ (1 + γ) / ((2 : ℝ) ^ (2 + γ) - 1))`
   AND **`1 < (3 : ℝ) ^ (1 + γ) / ((2 : ℝ) ^ (2 + γ) - 1)` STRICTLY FOR EVERY `γ > 0`**
   (with exact `γ = 1` value `9 / 7` and `γ = 1 / 2` value `> 111 / 100 > 1`!),
3. **Exact `1`-Step `(3^M - 1) / 2` → `3^{M - 1}` Jump Spike (ALL `p ∈ (0, 1)`, ALL `M ≥ 1`)**:
   - In `ℚ`: `dualAffineStepQ 1 1 1 (((3 ^ M - 1) / 2 : ℕ) : ℚ) = (1, (3 ^ (M - 1) : ℕ))` AND `((3 ^ M - 1) / 2) % 3 = 1` (`v_3 = 0`!),
   - In `ZMod (3^(N+1))` (`1 ≤ M ≤ N`):
     `3 * p^2 * affineCorrB 1 p N 2 ((3 ^ (M - 1) : ℕ) : ZMod (3 ^ N)) ≤ affineCorrB 1 p (N + 1) 2 (((3 ^ M - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))`,
   - **Refutation of ALL Decaying `|β|_∞^{-γ}` Majorants at `v_3(β) = 0`**:
     For EVERY `p ∈ (0, 1)` and EVERY `N ≥ 1`:
     **`9 * p ^ 4 * (1 - p) * vMinSyrL2P 1 p (N - 1) ≤ affineCorrB 1 p (N + 1) 2 (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))`**
     (at `p = 1/2`: **`9 / 32 ≤ B_{N + 1}(2, (3^{N + 1} - 1) / 2)`** despite `v_3 = 0` and `|β| = (3^{N + 1} - 1) / 2 → ∞`!)! -/
theorem barrier_thirteen_diagonal_drift_flip_and_half_three_pow_jump :
    ((4 / 3 : ℝ) * Real.log 2 - Real.log 3 < 0) ∧
    (∀ {γ : ℝ}, 0 < γ →
      HasSum (fun j : ℕ => 3 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 * (((2 : ℝ) ^ (j + 1) / 3) ^ (-γ)))
        ((3 : ℝ) ^ (1 + γ) / ((2 : ℝ) ^ (2 + γ) - 1)) ∧
      1 < (3 : ℝ) ^ (1 + γ) / ((2 : ℝ) ^ (2 + γ) - 1)) ∧
    ((3 : ℝ) ^ (1 + (1 : ℝ)) / ((2 : ℝ) ^ (2 + (1 : ℝ)) - 1) = 9 / 7 ∧
      (111 / 100 : ℝ) < (3 : ℝ) ^ (1 + (1 / 2 : ℝ)) / ((2 : ℝ) ^ (2 + (1 / 2 : ℝ)) - 1)) ∧
    (∀ M : ℕ, 1 ≤ M →
      ((3 ^ M - 1) / 2) % 3 = 1 ∧
      dualAffineStepQ 1 1 1 (((3 ^ M - 1) / 2 : ℕ) : ℚ) = (1, ((3 ^ (M - 1) : ℕ) : ℚ))) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ {N M : ℕ}, 1 ≤ M → M ≤ N →
      3 * p ^ 2 * affineCorrB 1 p N 2 ((3 ^ (M - 1) : ℕ) : ZMod (3 ^ N)) ≤
        affineCorrB 1 p (N + 1) 2 (((3 ^ M - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ, 1 ≤ N →
      9 * p ^ 4 * (1 - p) * vMinSyrL2P 1 p (N - 1) ≤
        affineCorrB 1 p (N + 1) 2 (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))) := by
  have hdrift_neg : (4 / 3 : ℝ) * Real.log 2 - Real.log 3 < 0 := by
    have h16_27 : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
    have h27 : Real.log 27 = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hdiag : ∀ {γ : ℝ}, 0 < γ →
      HasSum (fun j : ℕ => 3 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 * (((2 : ℝ) ^ (j + 1) / 3) ^ (-γ)))
        ((3 : ℝ) ^ (1 + γ) / ((2 : ℝ) ^ (2 + γ) - 1)) ∧
      1 < (3 : ℝ) ^ (1 + γ) / ((2 : ℝ) ^ (2 + γ) - 1) := by
    intro γ hγ0
    set q : ℝ := (2 : ℝ) ^ (-(2 + γ))
    have hq_pos : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : q < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hgeom := (hasSum_geometric_of_lt_one hq_pos.le hq_lt1).mul_left ((3 : ℝ) ^ (1 + γ) * q)
    have hpt : ∀ j : ℕ, (3 : ℝ) ^ (1 + γ) * q * q ^ j =
        3 * ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 * (((2 : ℝ) ^ (j + 1) / 3) ^ (-γ)) := by
      intro j
      have h3p : (3 : ℝ) ^ (1 + γ) = 3 * (3 : ℝ) ^ γ := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
      have h2p : ((2 : ℝ) ^ (j + 1) / 3) ^ (-γ) = (3 : ℝ) ^ γ * ((2 : ℝ) ^ (-γ)) ^ (j + 1) := by
        rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3),
          div_inv_eq_mul, mul_comm, ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) (j + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; ring
      have hq_pow : q * q ^ j = ((1 / 2 : ℝ) ^ (j + 1)) ^ 2 * ((2 : ℝ) ^ (-γ)) ^ (j + 1) := by
        rw [← pow_succ' q j]
        dsimp only [q]
        have h1 : (2 : ℝ) ^ (-(2 + γ)) = ((1 / 2 : ℝ) ^ 2) * (2 : ℝ) ^ (-γ) := by
          rw [show -(2 + γ) = (-2 : ℝ) + (-γ) by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        rw [h1, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (j + 1)]
      rw [h2p, h3p, mul_assoc, hq_pow]; ring
    simp_rw [hpt] at hgeom
    have hsum_val : (3 : ℝ) ^ (1 + γ) * q * (1 - q)⁻¹ = (3 : ℝ) ^ (1 + γ) / ((2 : ℝ) ^ (2 + γ) - 1) := by
      have h2g : (2 : ℝ) ^ (2 + γ) > 1 := Real.one_lt_rpow (by norm_num) (by linarith)
      have h1mq : 1 - q ≠ 0 := by linarith
      have h2g1 : (2 : ℝ) ^ (2 + γ) - 1 ≠ 0 := by linarith
      have hq_inv : q = ((2 : ℝ) ^ (2 + γ))⁻¹ := Real.rpow_neg (by norm_num) (2 + γ)
      rw [hq_inv] at h1mq ⊢
      field_simp [h1mq, h2g1, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (2 + γ)).ne']
    rw [hsum_val] at hgeom
    refine ⟨hgeom, ?_⟩
    have hden_pos : 0 < (2 : ℝ) ^ (2 + γ) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (2 + γ) := Real.one_lt_rpow (by norm_num) (by linarith); linarith
    rw [one_lt_div hden_pos]
    -- 4-line proof via Real.add_one_lt_exp: 3 * (3/2)^γ + (1/2)^γ > 4!
    have hlog32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h32_gt : 1 + γ * Real.log (3 / 2) < (3 / 2 : ℝ) ^ γ := by
      have h := Real.add_one_lt_exp (mul_pos hγ0 hlog32).ne'
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3 / 2), mul_comm (Real.log (3 / 2)) γ]; linarith
    have h12_gt : 1 - γ * Real.log 2 < (1 / 2 : ℝ) ^ γ := by
      have hne : -(γ * Real.log 2) ≠ 0 := neg_ne_zero.mpr (mul_pos hγ0 hlog2).ne'
      have h := Real.add_one_lt_exp hne
      have heq : (1 / 2 : ℝ) ^ γ = Real.exp (-(γ * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv]; ring_nf
      rw [heq]; linarith
    have hlog_drift : 0 < 3 * Real.log (3 / 2) - Real.log 2 := by
      have h27_16 : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h27 : Real.log 27 = 3 * Real.log 3 := by
        rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [Real.log_div (by norm_num) (by norm_num)]; linarith
    have hcomb : (4 : ℝ) < 3 * (3 / 2 : ℝ) ^ γ + (1 / 2 : ℝ) ^ γ := by
      have : 0 < γ * (3 * Real.log (3 / 2) - Real.log 2) := mul_pos hγ0 hlog_drift
      linarith
    have h2g_pos : 0 < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
    have hmul := mul_lt_mul_of_pos_right hcomb h2g_pos
    have hL : (4 : ℝ) * (2 : ℝ) ^ γ = (2 : ℝ) ^ (2 + γ) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have hR : (3 * (3 / 2 : ℝ) ^ γ + (1 / 2 : ℝ) ^ γ) * (2 : ℝ) ^ γ = (3 : ℝ) ^ (1 + γ) + 1 := by
      rw [add_mul, mul_assoc, Real.div_rpow (by norm_num) (by norm_num),
        Real.div_rpow (by norm_num) (by norm_num), Real.one_rpow,
        div_mul_cancel₀ _ h2g_pos.ne', div_mul_cancel₀ _ h2g_pos.ne',
        Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    linarith
  have hdiag_vals : (3 : ℝ) ^ (1 + (1 : ℝ)) / ((2 : ℝ) ^ (2 + (1 : ℝ)) - 1) = 9 / 7 ∧
      (111 / 100 : ℝ) < (3 : ℝ) ^ (1 + (1 / 2 : ℝ)) / ((2 : ℝ) ^ (2 + (1 / 2 : ℝ)) - 1) := by
    refine ⟨by norm_num, ?_⟩
    have h3h : (3 : ℝ) ^ (1 + (1 / 2 : ℝ)) = 3 * Real.sqrt 3 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, ← Real.sqrt_eq_rpow]
    have h2h : (2 : ℝ) ^ (2 + (1 / 2 : ℝ)) = 4 * Real.sqrt 2 := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]; norm_num
    rw [h3h, h2h]
    have hs2_lo : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2_hi : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs3_lo : (1732 / 1000 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hhalf_3_props : ∀ M : ℕ, 1 ≤ M →
      ((3 ^ M - 1) / 2) % 3 = 1 ∧
      dualAffineStepQ 1 1 1 (((3 ^ M - 1) / 2 : ℕ) : ℚ) = (1, ((3 ^ (M - 1) : ℕ) : ℚ)) := by
    intro M hM
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hodd : Odd (3 ^ m) := Odd.pow ⟨1, rfl⟩
    have h2mul : 2 * ((3 ^ (m + 1) - 1) / 2) = 3 ^ (m + 1) - 1 := by
      rcases hodd with ⟨q, hq⟩; omega
    refine ⟨by rcases hodd with ⟨q, hq⟩; omega, ?_⟩
    unfold dualAffineStepQ; norm_num
    have hq_cast : (2 : ℚ) * (((3 ^ (m + 1) - 1) / 2 : ℕ) : ℚ) = ((3 ^ (m + 1) : ℕ) : ℚ) - 1 := by
      have hge1 : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      have hnat : 2 * ((3 ^ (m + 1) - 1) / 2) + 1 = 3 ^ (m + 1) := by omega
      have hq := congrArg (fun n : ℕ => (n : ℚ)) hnat
      push_cast at hq ⊢; linarith
    rw [hq_cast, h3p]; push_cast; ring
  have hjump_MN : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ {N M : ℕ}, 1 ≤ M → M ≤ N →
      3 * p ^ 2 * affineCorrB 1 p N 2 ((3 ^ (M - 1) : ℕ) : ZMod (3 ^ N)) ≤
        affineCorrB 1 p (N + 1) 2 (((3 ^ M - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro p hp0 hp1 N M hM hMN
    have hrec := exact_dual_affine_walk_recursion hp0 hp1
    have hBnn := hrec.1
    have hw_pos := fun m j => (hrec.2.2.2.1 m).1 j
    rw [hrec.2.2.2.2.1 1 N 2 (((3 ^ M - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))]
    have hterm_nn : ∀ j j' : ℕ,
        0 ≤ (let α' := (2 : ZMod (3 ^ (N + 1))) * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ j
             let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (1 + j') * (((3 ^ M - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))
             if c.val % 3 = 1 then
               dualWalkWeight p N j * dualWalkWeight p N j' *
                 affineCorrB 1 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
             else 0) := by
      intro j j'; dsimp only; split_ifs
      · exact mul_nonneg (mul_nonneg (hw_pos _ _).le (hw_pos _ _).le) (hBnn _ _ _ _)
      · exact le_rfl
    have h0mem : 0 ∈ Finset.range (2 * 3 ^ N) := Finset.mem_range.mpr (by positivity)
    have hpick := le_trans (Finset.single_le_sum (fun j' _ => hterm_nn 0 j') h0mem)
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun j' _ => hterm_nn j j') h0mem)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hodd : Odd (3 ^ m) := Odd.pow ⟨1, rfl⟩
    have h2mul : 2 * ((3 ^ (m + 1) - 1) / 2) = 3 ^ (m + 1) - 1 := by rcases hodd with ⟨q, hq⟩; omega
    have h3le : 3 ^ (m + 1) ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hMN
    have h3N_ge : 3 ≤ 3 ^ N := by
      have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
    have hlt_c : 3 ^ (m + 1) + 1 < 3 ^ (N + 1) := by
      have : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N; omega
    have hc_eq : (2 : ZMod (3 ^ (N + 1))) * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ 0 +
        (2 : ZMod (3 ^ (N + 1))) ^ (1 + 0) * (((3 ^ (m + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1))) =
        ((3 ^ (m + 1) + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      have hnat : 2 + 2 * ((3 ^ (m + 1) - 1) / 2) = 3 ^ (m + 1) + 1 := by
        have : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by decide); omega
      calc (2 : ZMod (3 ^ (N + 1))) * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ 0 +
            (2 : ZMod (3 ^ (N + 1))) ^ (1 + 0) * (((3 ^ (m + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))
          = ((2 + 2 * ((3 ^ (m + 1) - 1) / 2) : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
        _ = ((3 ^ (m + 1) + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by rw [hnat]
    have h2val : (2 : ZMod (3 ^ (N + 1))).val = 2 := by
      have hlt2 : 2 < 3 ^ (N + 1) := by
        have : 3 ^ (N + 1) = 3 * 3 ^ N := pow_succ' 3 N; omega
      rw [show (2 : ZMod (3 ^ (N + 1))) = ((2 : ℕ) : ZMod (3 ^ (N + 1))) by norm_num,
        ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
    have hval_eval :
        (let α' := (2 : ZMod (3 ^ (N + 1))) * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ 0
         let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (1 + 0) * (((3 ^ (m + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))
         if c.val % 3 = 1 then
           dualWalkWeight p N 0 * dualWalkWeight p N 0 *
             affineCorrB 1 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
         else 0) =
        dualWalkWeight p N 0 * dualWalkWeight p N 0 *
          affineCorrB 1 p N 2 ((3 ^ m : ℕ) : ZMod (3 ^ N)) := by
      dsimp only
      rw [hc_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hlt_c,
        show (3 ^ (m + 1) + 1) % 3 = 1 by omega, show (3 ^ (m + 1) + 1) / 3 = 3 ^ m by omega,
        pow_zero, pow_zero, mul_one, mul_one, h2val, Nat.cast_ofNat]
      simp only [↓reduceIte]
    rw [hval_eval] at hpick
    have hw0 : p ≤ dualWalkWeight p N 0 := by
      unfold dualWalkWeight
      have hlt1 : (1 - p) ^ (2 * 3 ^ N) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
      have hinv_ge1 : 1 ≤ (1 - (1 - p) ^ (2 * 3 ^ N))⁻¹ :=
        (one_le_inv₀ (by linarith)).mpr (by linarith [pow_nonneg (by linarith : 0 ≤ 1 - p) (2 * 3 ^ N)])
      rw [pow_zero, mul_one]; nlinarith
    have hw00 : p ^ 2 ≤ dualWalkWeight p N 0 * dualWalkWeight p N 0 := by
      rw [sq]; exact mul_le_mul hw0 hw0 hp0.le (hw_pos _ _).le
    have hmul := mul_le_mul_of_nonneg_right hw00 (hBnn 1 N 2 ((3 ^ m : ℕ) : ZMod (3 ^ N)))
    simpa only [Nat.succ_sub_one] using (by linarith : 3 * p ^ 2 * affineCorrB 1 p N 2 ((3 ^ m : ℕ) : ZMod (3 ^ N)) ≤ _)
  have hrefute : ∀ {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ, 1 ≤ N →
      9 * p ^ 4 * (1 - p) * vMinSyrL2P 1 p (N - 1) ≤
        affineCorrB 1 p (N + 1) 2 (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1))) := by
    intro p hp0 hp1 N hN
    have hrec := exact_dual_affine_walk_recursion hp0 hp1
    have hBnn := hrec.1
    have hw_pos := fun m j => (hrec.2.2.2.1 m).1 j
    -- Step A: (2, (3^(N+1) - 1)/2) jumps in 1 step (j=0, j'=0) to (2, 0) at level N!
    have hjump0 : 3 * p ^ 2 * affineCorrB 1 p N 2 0 ≤
        affineCorrB 1 p (N + 1) 2 (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1))) := by
      rw [hrec.2.2.2.2.1 1 N 2 (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))]
      have hterm_nn : ∀ j j' : ℕ,
          0 ≤ (let α' := (2 : ZMod (3 ^ (N + 1))) * (2 : ZMod (3 ^ (N + 1))) ^ j' * (inv2ModThreePow (N + 1)) ^ j
               let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (1 + j') * (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))
               if c.val % 3 = 1 then
                 dualWalkWeight p N j * dualWalkWeight p N j' *
                   affineCorrB 1 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
               else 0) := by
        intro j j'; dsimp only; split_ifs
        · exact mul_nonneg (mul_nonneg (hw_pos _ _).le (hw_pos _ _).le) (hBnn _ _ _ _)
        · exact le_rfl
      have h0mem : 0 ∈ Finset.range (2 * 3 ^ N) := Finset.mem_range.mpr (by positivity)
      have hpick := le_trans (Finset.single_le_sum (fun j' _ => hterm_nn 0 j') h0mem)
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun j' _ => hterm_nn j j') h0mem)
      have hodd : Odd (3 ^ (N + 1)) := Odd.pow ⟨1, rfl⟩
      have hc_eq : (2 : ZMod (3 ^ (N + 1))) * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ 0 +
          (2 : ZMod (3 ^ (N + 1))) ^ (1 + 0) * (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1))) = 1 := by
        have hnat : 2 + 2 * ((3 ^ (N + 1) - 1) / 2) = 3 ^ (N + 1) + 1 := by
          rcases hodd with ⟨q, hq⟩; omega
        calc (2 : ZMod (3 ^ (N + 1))) * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ 0 +
              (2 : ZMod (3 ^ (N + 1))) ^ (1 + 0) * (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))
            = ((2 + 2 * ((3 ^ (N + 1) - 1) / 2) : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; ring
          _ = ((3 ^ (N + 1) + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by rw [hnat]
          _ = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
      have h1val : (1 : ZMod (3 ^ (N + 1))).val = 1 := by
        have hgt1 : 1 < 3 ^ (N + 1) := by
          have : 3 ^ 2 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        exact @ZMod.val_one (3 ^ (N + 1)) ⟨hgt1⟩
      have h2val : (2 : ZMod (3 ^ (N + 1))).val = 2 := by
        have hlt2 : 2 < 3 ^ (N + 1) := by
          have : 3 ^ 2 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
        rw [show (2 : ZMod (3 ^ (N + 1))) = ((2 : ℕ) : ZMod (3 ^ (N + 1))) by norm_num,
          ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
      have hval_eval :
          (let α' := (2 : ZMod (3 ^ (N + 1))) * (2 : ZMod (3 ^ (N + 1))) ^ 0 * (inv2ModThreePow (N + 1)) ^ 0
           let c := α' + (2 : ZMod (3 ^ (N + 1))) ^ (1 + 0) * (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1)))
           if c.val % 3 = 1 then
             dualWalkWeight p N 0 * dualWalkWeight p N 0 *
               affineCorrB 1 p N ((α'.val : ℕ) : ZMod (3 ^ N)) ((c.val / 3 : ℕ) : ZMod (3 ^ N))
           else 0) =
          dualWalkWeight p N 0 * dualWalkWeight p N 0 * affineCorrB 1 p N 2 0 := by
        dsimp only
        rw [hc_eq, h1val, show (1 : ℕ) % 3 = 1 by decide, show (1 : ℕ) / 3 = 0 by decide,
          Nat.cast_zero, pow_zero, pow_zero, mul_one, mul_one, h2val, Nat.cast_ofNat]
        simp only [↓reduceIte]
      rw [hval_eval] at hpick
      have hw0 : p ≤ dualWalkWeight p N 0 := by
        unfold dualWalkWeight
        have hlt1 : (1 - p) ^ (2 * 3 ^ N) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
        have hinv_ge1 : 1 ≤ (1 - (1 - p) ^ (2 * 3 ^ N))⁻¹ :=
          (one_le_inv₀ (by linarith)).mpr (by linarith [pow_nonneg (by linarith : 0 ≤ 1 - p) (2 * 3 ^ N)])
        rw [pow_zero, mul_one]; nlinarith
      have hw00 : p ^ 2 ≤ dualWalkWeight p N 0 * dualWalkWeight p N 0 := by
        rw [sq]; exact mul_le_mul hw0 hw0 hp0.le (hw_pos _ _).le
      have hmul := mul_le_mul_of_nonneg_right hw00 (hBnn 1 N 2 0)
      linarith
    -- Step B: By Wave 9's {β = 0} 1-step jump at k = 1, B_N(2, 0) ≥ 3 * p^2 * (1 - p) * E_{N - 1}!
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hjump_b0 := hrec.2.2.2.2.2 1 M 1
    rw [pow_one] at hjump_b0
    have h1mod : 1 % (2 * 3 ^ M) = 1 := Nat.mod_eq_of_lt (by have : 1 ≤ 3 ^ M := Nat.one_le_pow _ _ (by decide); omega)
    rw [h1mod] at hjump_b0
    have hw_ge : ∀ j : ℕ, p * (1 - p) ^ j ≤ dualWalkWeight p M j := by
      intro j; unfold dualWalkWeight
      have hlt1 : (1 - p) ^ (2 * 3 ^ M) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by positivity)
      have hinv_ge1 : 1 ≤ (1 - (1 - p) ^ (2 * 3 ^ M))⁻¹ :=
        (one_le_inv₀ (by linarith)).mpr (by linarith [pow_nonneg (by linarith : 0 ≤ 1 - p) (2 * 3 ^ M)])
      have hpr_nn : 0 ≤ p * (1 - p) ^ j := by positivity
      have := mul_le_mul_of_nonneg_right hinv_ge1 hpr_nn
      simpa using this
    have hw10 : p ^ 2 * (1 - p) ≤ dualWalkWeight p M 1 * dualWalkWeight p M 0 := by
      have h1 := hw_ge 1; rw [pow_one] at h1
      have h0 := hw_ge 0; rw [pow_zero, mul_one] at h0
      have := mul_le_mul h1 h0 hp0.le (hw_pos _ _).le
      linarith
    have hE_nn : 0 ≤ vMinSyrL2P 1 p M := le_trans (by norm_num) ((vMinSyrL2P_mono 1 hp0 hp1).2.2 M)
    have hB20 : 3 * p ^ 2 * (1 - p) * vMinSyrL2P 1 p M ≤ affineCorrB 1 p (M + 1) 2 0 := by
      have h1 := mul_le_mul_of_nonneg_right hw10 hE_nn
      linarith
    have hcomb := le_trans (mul_le_mul_of_nonneg_left hB20 (by positivity)) hjump0
    have heq : 3 * p ^ 2 * (3 * p ^ 2 * (1 - p) * vMinSyrL2P 1 p M) = 9 * p ^ 4 * (1 - p) * vMinSyrL2P 1 p M := by ring
    simpa only [Nat.succ_sub_one] using (by linarith : 9 * p ^ 4 * (1 - p) * vMinSyrL2P 1 p M ≤ _)
  exact ⟨hdrift_neg, hdiag, hdiag_vals, hhalf_3_props, hjump_MN, hrefute⟩

/-- **WAVE 10 MASTER CAPSTONE (`[JI1A–B]` + `[JJ1A–C]`)**:
Bundles:
1. `3`-Line Exact Dual-Walk `SHIFT` Blowup (`p ≥ 498344 / 1000000`, `5.35×` Wave 6, ZERO Fourier; critical `(1 + 9/2048) E_N ≤ E_{N+4}`),
2. All-`m ≥ 1` Haar-Stationary `Aff(ℤ/3^m ℤ)` Fractional-Moment Contraction (`TRUE < 1` ∀ `γ ∈ (0, 1)` & `< 9473/10000` at `γ = 1/2`, `SHIFT > 1` ∀ `γ > 0`, `V ≥ 2 < 1` ∀ `γ > 0`) & Archimedean Drift Sign-Flip (`SHIFT = log(2/3) < 0` vs `TRUE = log(4/3) > 0` on `(0, 1/2]`),
3. `4`-Line Dyadic Integrality (`β ∈ ℤ[1/2] \ {0}`) & Hard Adelic Integral Floor (`min 1 (2^k) ≤ |β|`) on ALL `n`-step `Ω_{≥1}` trajectories from `T_4^d`,
4. Barrier #13 (`3^M`-well diagonal obstruction `1 < 3^{1+γ}/(2^{2+γ}-1)` ∀ `γ > 0` & `(3^{N+1}-1)/2` `v_3 = 0` jump spike `9 p^4 (1 - p) E_{N-1} ≤ B_{N+1}(2, (3^{N+1}-1)/2)` refuting all decaying `|β|_∞^{-γ}` majorants)! -/
theorem wall_one_three_line_shift_blowup_frac_moment_dyadic_floor_and_barrier_thirteen_master :
    (∀ {p : ℝ}, (498344 / 1000000 : ℝ) ≤ p → p < 1 →
      1 < apCriticalityLambda 3 p * (1 + 54 * p ^ 6 * (1 - p) ^ 8 / (1 - (1 - p) ^ 2)) ∧
      ∀ M : ℝ, ∃ N : ℕ, M < vMinSyrL2P 0 p N) ∧
    (∀ N : ℕ, (1 + 9 / 2048 : ℝ) * vMinSyrL2P 0 (1 / 2) N ≤ vMinSyrL2P 0 (1 / 2) (N + 4)) ∧
    (∀ (v_min m : ℕ), 1 ≤ m → ∀ {p γ : ℝ}, 0 < p → p < 1 → 0 ≤ γ →
      ∀ φ : ZMod (3 ^ m) → ZMod (3 ^ m) → ℝ,
        ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => α.val % 3 ≠ 0),
          ∑ β : ZMod (3 ^ m), fracDualWalkAvgOp v_min p γ m φ α β =
        fracMomentPhi v_min p γ *
          ∑ α ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun α => α.val % 3 ≠ 0),
            ∑ β : ZMod (3 ^ m), φ α β) ∧
    ((∀ {γ : ℝ}, 0 < γ → γ < 1 → fracMomentPhi 1 (1 / 2) γ < 1) ∧
      (∀ {γ : ℝ}, 0 < γ → 1 < fracMomentPhi 0 (1 / 2) γ) ∧
      (∀ {γ : ℝ}, 0 < γ → fracMomentPhi 2 (1 / 2) γ < 1)) ∧
    (archimedeanDrift 0 (1 / 2) < 0 ∧ ∀ {p : ℝ}, 0 < p → p ≤ 1 / 2 → 0 < archimedeanDrift 1 p) ∧
    (∀ {n : ℕ} {k : ℤ} {β : ℚ}, ReachableFromT4 n k β →
      InTwoAdicTrap k β ∧ IsDyadicRat β ∧ min (1 : ℚ) ((2 : ℚ) ^ k) ≤ |β|) ∧
    ((∀ {γ : ℝ}, 0 < γ → 1 < (3 : ℝ) ^ (1 + γ) / ((2 : ℝ) ^ (2 + γ) - 1)) ∧
      (∀ {p : ℝ}, 0 < p → p < 1 → ∀ N : ℕ, 1 ≤ N →
        9 * p ^ 4 * (1 - p) * vMinSyrL2P 1 p (N - 1) ≤
          affineCorrB 1 p (N + 1) 2 (((3 ^ (N + 1) - 1) / 2 : ℕ) : ZMod (3 ^ (N + 1))))) :=
  ⟨shift_three_line_subcritical_blowup.2.2,
    fun N => (shift_three_line_subcritical_blowup.2.1 N).2,
    haar_stationary_frac_moment_contraction_and_phase_separation.2.1,
    ⟨haar_stationary_frac_moment_contraction_and_phase_separation.2.2.1,
      haar_stationary_frac_moment_contraction_and_phase_separation.2.2.2.2.1,
      haar_stationary_frac_moment_contraction_and_phase_separation.2.2.2.2.2⟩,
    ⟨archimedean_drift_sign_flip_and_step1_parity_lock.2.1.2,
      archimedean_drift_sign_flip_and_step1_parity_lock.2.2.1.2⟩,
    dyadic_integrality_and_hard_integral_floor_on_omega.2.2.2,
    ⟨fun hγ => (barrier_thirteen_diagonal_drift_flip_and_half_three_pow_jump.2.1 hγ).2,
      barrier_thirteen_diagonal_drift_flip_and_half_three_pow_jump.2.2.2.2.2⟩⟩

end WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen
end
