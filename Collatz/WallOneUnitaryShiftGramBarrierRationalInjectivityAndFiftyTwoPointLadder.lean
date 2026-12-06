module

public import Collatz.AnalyticSurvivorInjectivityAndFourZCrossingLadder
public import Collatz.CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder
public import Collatz.Coalescence
public import Collatz.Core
public import Collatz.CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder
public import Collatz.KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder
public import Collatz.LogDensity
public import Collatz.TaoFourier
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
public import Collatz.ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
public import Collatz.ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade
public import Collatz.TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier
public import Collatz.UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
public import Collatz.UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
public import Collatz.UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
public import Collatz.WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
public import Collatz.WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
public import Collatz.WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder
public import Collatz.WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wall 1 Unitary-Shift `L^2` Phase-Transition & 1-Step Gram-Matrix Barrier Theorem, `100%` Rational Injectivity of `V ≥ 1` Collatz vs Exponential `L^2` Blowup `≥ (1 + 81/32768)^q → +∞` of `V ≥ 0` (`T · A_m`), and `52`-Point `{4..208}` Tight `4ℤ` Witness Ladder

This module establishes four Phase 24 Wave 5C Wall-1 pillars (`[IP1]` + `[IP4B]`):

1. **§1 Exact 1-Step Unitary-Shift Operator `shiftedShellOp` (`Ã_m = T · A_m`) & Exact 1-Step Hermitian Gram Indistinguishability (`[IP1]`)**:
   - Defines `shiftedShellOp n f t := shellOp n f (t + 1)` (`Ã_{n+2} = T · A_{n+2}`).
   - Proves exact functional equation `2 · shiftedShellOp n f t - shiftedShellOp n f (t - 1) = shellLift n f t`
     and uniqueness `shiftedShellOp_eq_unique`.
   - Proves **EXACT 1-STEP HERMITIAN GRAM-MATRIX INDISTINGUISHABILITY (`shiftedShellOp_gram_indistinguishable`)**:
     - Identical Hermitian inner product `⟨Ã f, Ã g⟩ = ⟨A f, A g⟩` for EVERY `f, g` (hence IDENTICAL
       1-step Hermitian Gram matrix `Ã^* Ã = A^* A = H_{n+1}` entry-by-entry!),
     - Identical `L^2` norm `‖Ã f‖_2^2 = ‖A f‖_2^2` (hence identical `[3/5, 5/3]` spectral envelope
       and identical exact top singular value `maxSingValSq (1/2) n`),
     - Identical Gram trace `Tr(Ã^* Ã) = shellOpGramTrace n`,
     - Identical pointwise DFT modulus `‖dftL L (Ã f) k‖ = ‖dftL L (A f) k‖` for EVERY `k`.
2. **§2 `100%` Rational Injectivity of True Collatz `V ≥ 1` vs Exact `L = 4` Affine-Map Collision of Shifted `V ≥ 0` (`[IP1]`)**:
   - Defines `affineStep v x := (3 x + 1) / 2^v`, `affineCompose l x`, `syrWordRat l`, and `syrWordNum l`,
     proving `affineCompose l x = 3^{l.length} · x / 2^{l.sum} + syrWordRat l` and
     `syrWordRat l = syrWordNum l / 2^{l.sum}`.
   - Proves **TRUE COLLATZ `V ≥ 1` `100%` RATIONAL INJECTIVITY (`collatz_v_ge_one_rational_injective`)**:
     by 5-line `2`-adic valuation descent (`syrWordNum (a :: rest)` is ALWAYS odd when `1 ≤ a`),
     any two equal-length words `u, v` with all entries `≥ 1` satisfy `syrWordRat u = syrWordRat v → u = v`,
     so `3^n · P_ℚ^{(B)}(X_n = X'_n) = (1 - 4^{-B})^n ≤ 1` (`collatz_v_ge_one_rational_collision_le_one`)!
   - Proves **SHIFTED `V ≥ 0` EXACT `L = 4` AFFINE-MAP COLLISION (`shifted_v_ge_zero_four_step_collision`)**:
     `w_1 = [0, 0, 4, 0] ≠ [1, 0, 1, 2] = w_2` YET for EVERY `x : ℚ`,
     `affineCompose [0, 0, 4, 0] x = (81 * x + 55) / 16 = affineCompose [1, 0, 1, 2] x`!
3. **§3 Exact `V ≥ 0` Shifted `3`-Adic Syracuse Measure `shiftedSyrMeasure`, Exact `shiftedShellOp` Factorization, & PROVEN Exponential `L^2` Blowup `≥ (1 + 81/32768)^q → +∞` (`[IP1]`)**:
   - Defines `shiftedSyrMeasure m : ZMod (3^m) → ℝ` constructively by finite sum (zero `tsum`!),
     proving nonnegativity, probability mass `= 1`, exact 1-step recurrence, and exact Fourier factorization
     **`shiftedShellCharVec (n + 1) = shiftedShellOp n (shiftedShellCharVec n)`**!
   - Proves the exact finite-word pushforward lower bound `shiftedSyrMeasure_ge_wordProb_sum`,
     the `q`-block independent collision inequality `shiftedSyrMeasure_l2_ge_pow_trunc`, and taking `B → ∞`:
     - **`((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 ≥ (1 + 81 / 32768) ^ q`** (`∀ q : ℕ`),
     - **EXACT FOURIER `L^2` EQUIVALENCE**:
       `∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2 ≥ (1 + 81 / 32768) ^ q`,
     - **UNCONDITIONAL EXPONENTIAL `L^2` BLOWUP (`shiftedSyrMeasure_l2_tendsto_atTop`)**:
       both `3^{4q} ∑_z μ̃_{4q}(z)^2 → +∞` and `∑_ξ ‖F̃_{4q}(ξ)‖^2 → +∞` exponentially!
   - Together with §1 (`Ã^* Ã = A^* A` identically!), this establishes the **Unconditional 1-Step Gram-Matrix Wall-1 Barrier**:
     NO proof relying solely on 1-step Hermitian Gram matrices `H_{m-1} = A_m^* A_m`, singular values,
     or 1-step Dirichlet modulus bounds can distinguish bounded Collatz from exponentially blowing-up `T · A_m`!
4. **§4 `52`-Point `{4, 8, ..., 208}` Tight `4ℤ` Witness Ladder (`[IP4B]`)**:
   - Certifies `d = +208 (S_{1406}, o = 888 = MIN_O[1406] tight)`, extending `four_z_witness_51pt_204` to
     **`four_z_witness_52pt_208`**.
5. **§5 Master Capstone**:
   - `wall_one_unitary_shift_gram_barrier_rational_injectivity_and_52pt_ladder_master`.
-/

@[expose] public section

namespace WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder

/-!
## §1. Exact 1-Step Unitary-Shift Operator `shiftedShellOp` (`Ã_m = T · A_m`) & 1-Step Hermitian Gram Indistinguishability (`[IP1]`)
-/

section UnitaryShiftGramIndistinguishability

open scoped BigOperators
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder
open WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder

/-- 1-step unitary-shifted shell operator `Ã_{n+2} = T · A_{n+2}` (`V ≥ 0` counterpart of `shellOp`):
`(shiftedShellOp n f)(t) = (shellOp n f)(t + 1)`. -/
noncomputable def shiftedShellOp (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ)
    (t : ZMod (2 * 3 ^ (n + 1))) : ℂ :=
  shellOp n f (t + 1)

/-- Exact DFT of `shiftedShellOp n f`: multiplied pointwise by the unimodular phase `e_L(k)`. -/
theorem dftL_shiftedShellOp (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (k : ZMod (2 * 3 ^ (n + 1))) :
    dftL (2 * 3 ^ (n + 1)) (shiftedShellOp n f) k =
      eL (2 * 3 ^ (n + 1)) k * dftL (2 * 3 ^ (n + 1)) (shellOp n f) k :=
  dftL_shift (2 * 3 ^ (n + 1)) (shellOp n f) k

/-- Exact functional equation of `shiftedShellOp n f`:
`2 · ũ(t) - ũ(t - 1) = shellLift n f t` for every `t : ZMod (2 · 3^(n+1))`. -/
theorem shiftedShellOp_recurrence (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ)
    (t : ZMod (2 * 3 ^ (n + 1))) :
    2 * shiftedShellOp n f t - shiftedShellOp n f (t - 1) = shellLift n f t := by
  unfold shiftedShellOp
  have hsub : t - 1 + 1 = t := sub_add_cancel t 1
  rw [hsub]
  exact shellOp_recurrence n f t

/-- Uniqueness of the shifted resolvent equation `2 · ũ(t) - ũ(t - 1) = shellLift n f t`. -/
theorem shiftedShellOp_eq_unique (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ)
    (u : ZMod (2 * 3 ^ (n + 1)) → ℂ)
    (h : ∀ t : ZMod (2 * 3 ^ (n + 1)), 2 * u t - u (t - 1) = shellLift n f t) :
    u = shiftedShellOp n f := by
  have hback : (fun t => u (t - 1)) = shellOp n f := by
    refine shellOp_eq_unique n f (fun t => u (t - 1)) fun t => ?_
    have hadd : t + 1 - 1 = t := add_sub_cancel_right t 1
    rw [hadd]
    exact h t
  funext t
  unfold shiftedShellOp
  have h1 := congrFun hback (t + 1)
  have hadd : t + 1 - 1 = t := add_sub_cancel_right t 1
  simpa [hadd] using h1

/-- **EXACT 1-STEP HERMITIAN GRAM-MATRIX & SPECTRAL INDISTINGUISHABILITY (`[IP1]`, ALL `n : ℕ, f, g`)**:
1. Identical Hermitian inner product `⟨Ã f, Ã g⟩ = ⟨A f, A g⟩` (hence IDENTICAL Gram matrix `Ã^* Ã = A^* A`!);
2. Identical `L^2` norm `∑ t, ‖Ã f t‖^2 = ∑ t, ‖A f t‖^2`;
3. Identical Gram trace `∑ a, ∑ t, ‖Ã δ_a t‖^2 = shellOpGramTrace n`;
4. Identical pointwise DFT modulus `‖dftL L (Ã f) k‖ = ‖dftL L (A f) k‖`;
5. Identical sharp `[3/5, 5/3]` envelope and identical finite-`n` top singular value `maxSingValSq (1/2) n`. -/
theorem shiftedShellOp_gram_indistinguishable (n : ℕ) :
    (∀ f g : ZMod (2 * 3 ^ n) → ℂ,
      ∑ t : ZMod (2 * 3 ^ (n + 1)),
          starRingEnd ℂ (shiftedShellOp n f t) * shiftedShellOp n g t =
        ∑ t : ZMod (2 * 3 ^ (n + 1)),
          starRingEnd ℂ (shellOp n f t) * shellOp n g t) ∧
    (∀ f : ZMod (2 * 3 ^ n) → ℂ,
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shiftedShellOp n f t‖ ^ 2 =
        ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOp n f t‖ ^ 2) ∧
    (∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 1)),
        ‖shiftedShellOp n (deltaMode n a) t‖ ^ 2 = shellOpGramTrace n) ∧
    (∀ (f : ZMod (2 * 3 ^ n) → ℂ) (k : ZMod (2 * 3 ^ (n + 1))),
      ‖dftL (2 * 3 ^ (n + 1)) (shiftedShellOp n f) k‖ =
        ‖dftL (2 * 3 ^ (n + 1)) (shellOp n f) k‖) ∧
    (∀ f : ZMod (2 * 3 ^ n) → ℂ,
      (3 / 5 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 ≤
        ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shiftedShellOp n f t‖ ^ 2 ∧
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shiftedShellOp n f t‖ ^ 2 ≤
        maxSingValSq (1 / 2) n * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2) := by
  have hinner : ∀ f g : ZMod (2 * 3 ^ n) → ℂ,
      ∑ t : ZMod (2 * 3 ^ (n + 1)),
          starRingEnd ℂ (shiftedShellOp n f t) * shiftedShellOp n g t =
        ∑ t : ZMod (2 * 3 ^ (n + 1)),
          starRingEnd ℂ (shellOp n f t) * shellOp n g t := by
    intro f g
    unfold shiftedShellOp
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 * 3 ^ (n + 1)))) _ _ fun _ => rfl
  have hnorm : ∀ f : ZMod (2 * 3 ^ n) → ℂ,
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shiftedShellOp n f t‖ ^ 2 =
        ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOp n f t‖ ^ 2 := by
    intro f
    unfold shiftedShellOp
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod (2 * 3 ^ (n + 1)))) _ _ fun _ => rfl
  have htr :
      ∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 1)),
          ‖shiftedShellOp n (deltaMode n a) t‖ ^ 2 = shellOpGramTrace n := by
    unfold shellOpGramTrace
    refine Finset.sum_congr rfl fun a _ => hnorm (deltaMode n a)
  have hdft : ∀ (f : ZMod (2 * 3 ^ n) → ℂ) (k : ZMod (2 * 3 ^ (n + 1))),
      ‖dftL (2 * 3 ^ (n + 1)) (shiftedShellOp n f) k‖ =
        ‖dftL (2 * 3 ^ (n + 1)) (shellOp n f) k‖ := by
    intro f k
    rw [dftL_shiftedShellOp, norm_mul, eL_norm, one_mul]
  have henv : ∀ f : ZMod (2 * 3 ^ n) → ℂ,
      (3 / 5 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 ≤
        ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shiftedShellOp n f t‖ ^ 2 ∧
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shiftedShellOp n f t‖ ^ 2 ≤
        maxSingValSq (1 / 2) n * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by
    intro f
    rw [hnorm f]
    refine ⟨(shellOp_sharp_l2_envelope n f).1, ?_⟩
    rw [← shellOpP_half_eq_shellOp n f]
    exact (shellOpP_exact_top_singular_value (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) n).1 f
  exact ⟨hinner, hnorm, htr, hdft, henv⟩

end UnitaryShiftGramIndistinguishability

/-!
## §2. `100%` Rational Injectivity of `V ≥ 1` Collatz vs Exact `L = 4` Affine-Map Collision of `V ≥ 0` (`[IP1]`)
-/

section RationalInjectivityVsFourStepCollision

open scoped BigOperators

/-- Single affine Syracuse inverse branch `f_v(x) = (3 x + 1) / 2^v` on `ℚ`. -/
def affineStep (v : ℕ) (x : ℚ) : ℚ :=
  (3 * x + 1) / (2 : ℚ) ^ v

/-- Left-to-right composition `f_{v_n} ∘ ⋯ ∘ f_{v_1}(x)` along a word `l = [v_1, ..., v_n]`. -/
def affineCompose : List ℕ → ℚ → ℚ
  | [], x => x
  | a :: rest, x => affineCompose rest (affineStep a x)

/-- Exact rational constant term `X_n(l) = affineCompose l 0 = ∑_{j=1}^n 3^{n-j} / 2^{v_j + ⋯ + v_n}`. -/
def syrWordRat : List ℕ → ℚ
  | [] => 0
  | a :: rest => (3 : ℚ) ^ rest.length / (2 : ℚ) ^ (a + rest.sum) + syrWordRat rest

/-- Exact integer numerator of `syrWordRat l` over denominator `2^(l.sum)`:
`syrWordNum (a :: rest) = 3^(rest.length) + 2^a · syrWordNum rest`. -/
def syrWordNum : List ℕ → ℕ
  | [] => 0
  | a :: rest => 3 ^ rest.length + 2 ^ a * syrWordNum rest

/-- Exact affine formula for `affineCompose l x`:
`affineCompose l x = 3^{l.length} · x / 2^{l.sum} + syrWordRat l`. -/
theorem affineCompose_eq (l : List ℕ) (x : ℚ) :
    affineCompose l x = (3 : ℚ) ^ l.length * x / (2 : ℚ) ^ l.sum + syrWordRat l := by
  induction l generalizing x with
  | nil => simp [affineCompose, syrWordRat]
  | cons a rest ih =>
      simp only [affineCompose, affineStep, syrWordRat, List.length_cons, List.sum_cons]
      rw [ih]
      have h2a : (2 : ℚ) ^ a ≠ 0 := by positivity
      have h2r : (2 : ℚ) ^ rest.sum ≠ 0 := by positivity
      rw [pow_succ (3 : ℚ) rest.length, pow_add (2 : ℚ) a rest.sum]
      field_simp [h2a, h2r]
      ring

theorem affineCompose_append (l₁ l₂ : List ℕ) (x : ℚ) :
    affineCompose (l₁ ++ l₂) x = affineCompose l₂ (affineCompose l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons a rest ih => exact ih (affineStep a x)

/-- Exact numerator-over-power-of-two formula `syrWordRat l = syrWordNum l / 2^(l.sum)`. -/
theorem syrWordRat_eq_num_div_pow (l : List ℕ) :
    syrWordRat l = (syrWordNum l : ℚ) / (2 : ℚ) ^ l.sum := by
  induction l with
  | nil => simp [syrWordRat, syrWordNum]
  | cons a rest ih =>
      simp only [syrWordRat, syrWordNum, List.sum_cons]
      rw [ih, pow_add (2 : ℚ) a rest.sum]
      have h2a : (2 : ℚ) ^ a ≠ 0 := by positivity
      have h2r : (2 : ℚ) ^ rest.sum ≠ 0 := by positivity
      push_cast
      field_simp [h2a, h2r]

/-- When `1 ≤ a`, the numerator `syrWordNum (a :: rest)` is ALWAYS ODD! -/
theorem syrWordNum_odd_of_pos {a : ℕ} (ha : 1 ≤ a) (rest : List ℕ) :
    syrWordNum (a :: rest) % 2 = 1 := by
  unfold syrWordNum
  have h3odd : 3 ^ rest.length % 2 = 1 := by
    induction rest.length with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have h2even : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
  obtain ⟨q, hq⟩ := h2even
  rw [hq, mul_assoc]
  omega

private theorem odd_mul_pow_two_eq_imp_exp_eq {n₁ n₂ e₁ e₂ : ℕ}
    (ho₁ : n₁ % 2 = 1) (ho₂ : n₂ % 2 = 1)
    (heq : n₁ * 2 ^ e₁ = n₂ * 2 ^ e₂) : e₁ = e₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmul : n₁ * 2 ^ e₁ = (n₂ * 2 ^ (e₂ - e₁)) * 2 ^ e₁ := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]; exact heq
    have hcancel : n₁ = n₂ * 2 ^ (e₂ - e₁) := Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    have hdvd : 2 ∣ 2 ^ (e₂ - e₁) := dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hcancel' : n₁ = 2 * (n₂ * q) := by rw [hcancel, hq]; ring
    omega
  · have hmul : (n₁ * 2 ^ (e₁ - e₂)) * 2 ^ e₂ = n₂ * 2 ^ e₂ := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le]; exact heq
    have hcancel : n₁ * 2 ^ (e₁ - e₂) = n₂ := Nat.eq_of_mul_eq_mul_right (by positivity) hmul
    have hdvd : 2 ∣ 2 ^ (e₁ - e₂) := dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    have hcancel' : n₂ = 2 * (n₁ * q) := by rw [← hcancel, hq]; ring
    omega

/-- **TRUE COLLATZ `V ≥ 1` `100%` RATIONAL INJECTIVITY THEOREM (`[IP1]`)**:
by `2`-adic valuation descent, for ANY two equal-length words `u, v : List ℕ` with all entries `≥ 1`,
**`syrWordRat u = syrWordRat v → u = v`**! -/
theorem collatz_v_ge_one_rational_injective :
    ∀ (u v : List ℕ),
      u.length = v.length →
      (∀ x ∈ u, 1 ≤ x) →
      (∀ x ∈ v, 1 ≤ x) →
      syrWordRat u = syrWordRat v →
      u = v := by
  intro u
  induction u with
  | nil =>
      intro v hlen _ _ _
      cases v with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons a us ih =>
      intro v hlen hu hv heq
      cases v with
      | nil => simp at hlen
      | cons b vs =>
          have hlen' : us.length = vs.length := by simpa using hlen
          have ha : 1 ≤ a := hu a (List.mem_cons_self ..)
          have hb : 1 ≤ b := hv b (List.mem_cons_self ..)
          have hus : ∀ x ∈ us, 1 ≤ x := fun x hx => hu x (List.mem_cons_of_mem a hx)
          have hvs : ∀ x ∈ vs, 1 ≤ x := fun x hx => hv x (List.mem_cons_of_mem b hx)
          have hrat := heq
          rw [syrWordRat_eq_num_div_pow, syrWordRat_eq_num_div_pow] at hrat
          have h2u : (2 : ℚ) ^ (a :: us).sum ≠ 0 := by positivity
          have h2v : (2 : ℚ) ^ (b :: vs).sum ≠ 0 := by positivity
          have hcrossQ : (syrWordNum (a :: us) : ℚ) * (2 : ℚ) ^ (b :: vs).sum =
              (syrWordNum (b :: vs) : ℚ) * (2 : ℚ) ^ (a :: us).sum := by
            exact (div_eq_div_iff h2u h2v).mp hrat
          have hcrossN : syrWordNum (a :: us) * 2 ^ (b :: vs).sum =
              syrWordNum (b :: vs) * 2 ^ (a :: us).sum := by exact_mod_cast hcrossQ
          have hsum_eq : (a :: us).sum = (b :: vs).sum :=
            (odd_mul_pow_two_eq_imp_exp_eq
              (syrWordNum_odd_of_pos ha us) (syrWordNum_odd_of_pos hb vs) hcrossN).symm
          have htail_rat : syrWordRat us = syrWordRat vs := by
            unfold syrWordRat at heq
            simp only [List.sum_cons] at hsum_eq
            rw [hlen', hsum_eq] at heq
            linarith
          have htail : us = vs := ih vs hlen' hus hvs htail_rat
          have hab : a = b := by
            simp only [List.sum_cons, htail] at hsum_eq
            omega
          rw [hab, htail]

/-- **EXACT `L = 4` AFFINE-MAP COLLISION FOR SHIFTED `V ≥ 0` (`[IP1]`)**:
`w_1 = [0, 0, 4, 0] ≠ [1, 0, 1, 2] = w_2`, YET for EVERY `x : ℚ`:
`affineCompose [0, 0, 4, 0] x = (81 * x + 55) / 16 = affineCompose [1, 0, 1, 2] x`! -/
theorem shifted_v_ge_zero_four_step_collision :
    ([0, 0, 4, 0] : List ℕ) ≠ [1, 0, 1, 2] ∧
    (∀ x : ℚ,
      affineCompose [0, 0, 4, 0] x = (81 * x + 55) / 16 ∧
      affineCompose [1, 0, 1, 2] x = (81 * x + 55) / 16) ∧
    syrWordRat [0, 0, 4, 0] = 55 / 16 ∧
    syrWordRat [1, 0, 1, 2] = 55 / 16 := by
  refine ⟨by decide, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [affineCompose, affineStep]; ring
  · simp only [affineCompose, affineStep]; ring
  · norm_num [syrWordRat]
  · norm_num [syrWordRat]

/-- Finite-word probability weight `∏_{i < n} 2^{-(w_i + 1)}` on `Fin n → Fin B`. -/
noncomputable def wordProb {n B : ℕ} (w : Fin n → Fin B) : ℝ :=
  ∏ i : Fin n, (1 / 2 : ℝ) ^ ((w i).val + 1)

/-- Convert a finite word `w : Fin n → Fin B` into a `List ℕ` of length `n` (entries in `0..B-1`). -/
def wordToList {n B : ℕ} (w : Fin n → Fin B) : List ℕ :=
  List.ofFn fun i : Fin n => (w i).val

/-- Shifted `+1` word `v_i = w_i + 1 ∈ {1..B}` representing a `V ≥ 1` true Collatz word. -/
def wordPlusOneList {n B : ℕ} (w : Fin n → Fin B) : List ℕ :=
  List.ofFn fun i : Fin n => (w i).val + 1

private theorem sum_sq_wordProb (n B : ℕ) :
    ∑ w : Fin n → Fin B, (wordProb w) ^ 2 = ((1 - (1 / 4 : ℝ) ^ B) / 3) ^ n := by
  have h1 : ∀ w : Fin n → Fin B,
      (wordProb w) ^ 2 = ∏ i : Fin n, (1 / 4 : ℝ) ^ ((w i).val + 1) := by
    intro w
    unfold wordProb
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (v : Fin B) => (1 / 4 : ℝ) ^ (v.val + 1))]
  have hrow : ∑ v : Fin B, (1 / 4 : ℝ) ^ (v.val + 1) = (1 - (1 / 4 : ℝ) ^ B) / 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 4 : ℝ) ^ (k + 1))]
    have hge : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (k + 1) = (1 - (1 / 4 : ℝ) ^ N) / 3 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    exact hge B
  simp_rw [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **TRUE COLLATZ `V ≥ 1` RATIONAL COLLISION PROBABILITY `3^n · P_ℚ^{(B)}(X_n = X'_n) = (1 - 4^{-B})^n ≤ 1`**:
exact quantitative contrast against the exponential blowup `(1 + 81 / 32768)^q → +∞` of `V ≥ 0`! -/
theorem collatz_v_ge_one_rational_collision_le_one (n B : ℕ) :
    ((3 ^ n : ℕ) : ℝ) *
      ∑ w₁ : Fin n → Fin B, ∑ w₂ : Fin n → Fin B,
        (if syrWordRat (wordPlusOneList w₁) = syrWordRat (wordPlusOneList w₂) then
          wordProb w₁ * wordProb w₂
        else 0) = (1 - (1 / 4 : ℝ) ^ B) ^ n ∧
    (1 - (1 / 4 : ℝ) ^ B) ^ n ≤ 1 := by
  have hinj : Function.Injective (fun w : Fin n → Fin B => syrWordRat (wordPlusOneList w)) := by
    intro w₁ w₂ heq
    have hlist : wordPlusOneList w₁ = wordPlusOneList w₂ :=
      collatz_v_ge_one_rational_injective _ _
        (by simp [wordPlusOneList])
        (fun x hx => by
          rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; omega)
        (fun x hx => by
          rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; omega)
        heq
    funext i
    have hi := congrArg (fun l => l.getD i.val 0) hlist
    simp only [wordPlusOneList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some, Fin.eta] at hi
    exact Fin.ext (by omega)
  have hdiag : ∀ w₁ : Fin n → Fin B,
      ∑ w₂ : Fin n → Fin B,
        (if syrWordRat (wordPlusOneList w₁) = syrWordRat (wordPlusOneList w₂) then
          wordProb w₁ * wordProb w₂
        else 0) = (wordProb w₁) ^ 2 := by
    intro w₁
    rw [Finset.sum_eq_single w₁]
    · simp [sq]
    · intro w₂ _ hne
      have hne' : syrWordRat (wordPlusOneList w₁) ≠ syrWordRat (wordPlusOneList w₂) :=
        fun h => hne (hinj h).symm
      simp [hne']
    · intro hw; exact absurd (Finset.mem_univ w₁) hw
  simp_rw [hdiag, sum_sq_wordProb]
  have heq : ((3 ^ n : ℕ) : ℝ) * ((1 - (1 / 4 : ℝ) ^ B) / 3) ^ n = (1 - (1 / 4 : ℝ) ^ B) ^ n := by
    rw [div_pow, Nat.cast_pow, Nat.cast_ofNat]
    have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h3ne]
  refine ⟨heq, ?_⟩
  have h0 : 0 ≤ 1 - (1 / 4 : ℝ) ^ B := by
    have : (1 / 4 : ℝ) ^ B ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h1 : 1 - (1 / 4 : ℝ) ^ B ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ B := by positivity
    linarith
  exact pow_le_one₀ h0 h1

end RationalInjectivityVsFourStepCollision

/-!
## §3. Exact `V ≥ 0` Shifted `3`-Adic Syracuse Measure `shiftedSyrMeasure`, `shiftedShellOp` Factorization, & PROVEN Exponential `L^2` Blowup `≥ (1 + 81 / 32768)^q → +∞` (`[IP1]`)
-/

section ShiftedSyracuseMeasureExponentialBlowup

open scoped BigOperators
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder

/-- Constructive finite-sum `V ≥ 0` shifted `3`-adic Syracuse measure `μ̃_m` on `ZMod (3^m)`
(zero `tsum`!): the exact probability law of `X̃_m = f_{v_m} ∘ ⋯ ∘ f_{v_1}(0) mod 3^m` (`v_j ≥ 0`),
whose Fourier vector satisfies `shiftedShellCharVec (n+1) = shiftedShellOp n (shiftedShellCharVec n)`. -/
noncomputable def shiftedSyrMeasure : (m : ℕ) → ZMod (3 ^ m) → ℝ
  | 0, _ => 1
  | m + 1, x =>
      (1 - (1 / 2 : ℝ) ^ (2 * 3 ^ m))⁻¹ *
        ∑ k ∈ Finset.range (2 * 3 ^ m),
          (1 / 2 : ℝ) ^ (k + 1) *
            if ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 1 then
              shiftedSyrMeasure m
                ((((2 : ZMod (3 ^ (m + 1))) ^ k * x).val / 3 : ℕ) : ZMod (3 ^ m))
            else 0

/-- Characteristic function (discrete Fourier transform) of the shifted `V ≥ 0` measure `shiftedSyrMeasure m`. -/
noncomputable def shiftedSyrCharFun (m : ℕ) (ξ : ZMod (3 ^ m)) : ℂ :=
  dft3 m (fun x => (shiftedSyrMeasure m x : ℂ)) ξ

/-- Primitive shell Fourier vector of `shiftedSyrMeasure (m + 1)` on `S_{m+1} ≅ ZMod (2 · 3^m)`. -/
noncomputable def shiftedShellCharVec (m : ℕ) (t : ZMod (2 * 3 ^ m)) : ℂ :=
  shiftedSyrCharFun (m + 1) (twoPowMod m t)

private theorem two_pow_period_succ (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have hord := two_primitive_root_three_pow m
  rw [← hord]
  exact pow_orderOf_eq_one _

/-- Pointwise nonnegativity of `shiftedSyrMeasure m x` for all `m, x`. -/
theorem shiftedSyrMeasure_nonneg (m : ℕ) (x : ZMod (3 ^ m)) :
    0 ≤ shiftedSyrMeasure m x := by
  induction m with
  | zero => simp [shiftedSyrMeasure]
  | succ m ih =>
      unfold shiftedSyrMeasure
      have hlt : (1 / 2 : ℝ) ^ (2 * 3 ^ m) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
      refine mul_nonneg (inv_nonneg.mpr (by linarith)) (Finset.sum_nonneg fun k _ => ?_)
      refine mul_nonneg (by positivity) ?_
      split_ifs
      · exact ih _
      · exact le_rfl

/-- **Exact 1-Step Pointwise Recurrence of `shiftedSyrMeasure`** (`∀ m, x`):
`μ̃_{m+1}(x) = (1 / 2) · μ̃_{m+1}(2 * x) + (1 / 2) · 1_{x.val % 3 = 1} · μ̃_m(⌊x.val / 3⌋)`. -/
theorem shiftedSyrMeasure_step_eq (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    shiftedSyrMeasure (m + 1) x =
      (1 / 2 : ℝ) * shiftedSyrMeasure (m + 1) (2 * x) +
      (1 / 2 : ℝ) *
        if x.val % 3 = 1 then shiftedSyrMeasure m ((x.val / 3 : ℕ) : ZMod (3 ^ m)) else 0 := by
  let L := 2 * 3 ^ m
  have hden_lt : (1 / 2 : ℝ) ^ L < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have hden_ne : 1 - (1 / 2 : ℝ) ^ L ≠ 0 := by linarith
  let g : ZMod (3 ^ (m + 1)) → ℝ := fun z =>
    if z.val % 3 = 1 then shiftedSyrMeasure m ((z.val / 3 : ℕ) : ZMod (3 ^ m)) else 0
  let f : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ (k + 1) * g ((2 : ZMod (3 ^ (m + 1))) ^ k * x)
  have hcur : shiftedSyrMeasure (m + 1) x = (1 - (1 / 2 : ℝ) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f k := rfl
  have hnext :
      (1 / 2 : ℝ) * shiftedSyrMeasure (m + 1) (2 * x) =
        (1 - (1 / 2 : ℝ) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f (k + 1) := by
    change (1 / 2 : ℝ) * ((1 - (1 / 2 : ℝ) ^ L)⁻¹ *
      ∑ k ∈ Finset.range L, (1 / 2 : ℝ) ^ (k + 1) * g ((2 : ZMod (3 ^ (m + 1))) ^ k * (2 * x))) = _
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    have hp : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1 + 1) :=
      (pow_succ' (1 / 2 : ℝ) (k + 1)).symm
    have h2p : (2 : ZMod (3 ^ (m + 1))) ^ k * (2 * x) =
        (2 : ZMod (3 ^ (m + 1))) ^ (k + 1) * x := by
      rw [pow_succ (2 : ZMod (3 ^ (m + 1))) k]; ring
    rw [← mul_assoc, hp, h2p]
  have htele :
      (∑ k ∈ Finset.range L, f k) - (∑ k ∈ Finset.range L, f (k + 1)) = f 0 - f L := by
    have h1 := Finset.sum_range_succ f L
    have h2 := Finset.sum_range_succ' f L
    linarith
  have hfL : f L = (1 / 2 : ℝ) ^ L * f 0 := by
    dsimp only [f]
    rw [two_pow_period_succ m, pow_zero, one_mul, zero_add, pow_one, pow_add, pow_one]
    ring
  have hdiff :
      shiftedSyrMeasure (m + 1) x - (1 / 2 : ℝ) * shiftedSyrMeasure (m + 1) (2 * x) = f 0 := by
    rw [hcur, hnext, ← mul_sub, htele, hfL]
    have hfac : f 0 - (1 / 2 : ℝ) ^ L * f 0 = (1 - (1 / 2 : ℝ) ^ L) * f 0 := by ring
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  have hf0 : f 0 = (1 / 2 : ℝ) * g x := by
    dsimp only [f]; rw [zero_add, pow_one, pow_zero, one_mul]
  change shiftedSyrMeasure (m + 1) x = (1 / 2 : ℝ) * shiftedSyrMeasure (m + 1) (2 * x) + (1 / 2 : ℝ) * g x
  linarith

private def zmodThreeEquivW5c (n : ℕ) : Fin 3 × ZMod (3 ^ n) ≃ ZMod (3 ^ (n + 1)) where
  toFun p := ((3 * p.2.val + p.1.val : ℕ) : ZMod (3 ^ (n + 1)))
  invFun z := (⟨z.val % 3, Nat.mod_lt _ (by decide)⟩, ((z.val / 3 : ℕ) : ZMod (3 ^ n)))
  left_inv := by
    rintro ⟨r, j⟩
    have hlt : 3 * j.val + r.val < 3 ^ (n + 1) := by
      have hj := ZMod.val_lt j; have hr := r.isLt
      have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      omega
    have hval := ZMod.val_natCast_of_lt hlt
    apply Prod.ext
    · apply Fin.ext; dsimp only; rw [hval]; have := r.isLt; omega
    · dsimp only; rw [hval]; have := r.isLt
      rw [show (3 * j.val + r.val) / 3 = j.val by omega, ZMod.natCast_zmod_val]
  right_inv := by
    intro z
    have hlt : z.val / 3 < 3 ^ n := by
      have hz : z.val < 3 * 3 ^ n := by simpa [pow_succ'] using ZMod.val_lt z
      omega
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt, Nat.div_add_mod, ZMod.natCast_zmod_val]

private def mulTwoEquivW5c (m : ℕ) : ZMod (3 ^ m) ≃ ZMod (3 ^ m) where
  toFun x := 2 * x
  invFun x := inv2ModThreePow m * x
  left_inv x := by
    dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul]
  right_inv x := by
    dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]

/-- Exact `3`-adic DFT functional equation of `shiftedSyrCharFun`:
`2 · F̃_{m+1}(ξ) - F̃_{m+1}(2⁻¹ ξ) = e3 (m+1) ξ · F̃_m (projThree m ξ)`. -/
theorem shiftedSyrCharFun_step_eq (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    2 * shiftedSyrCharFun (m + 1) ξ -
      shiftedSyrCharFun (m + 1) (inv2ModThreePow (m + 1) * ξ) =
      e3 (m + 1) ξ * shiftedSyrCharFun m (projThree m ξ) := by
  have h1 :
      shiftedSyrCharFun (m + 1) ξ =
        (1 / 2 : ℂ) * shiftedSyrCharFun (m + 1) (inv2ModThreePow (m + 1) * ξ) +
        (1 / 2 : ℂ) * e3 (m + 1) ξ * shiftedSyrCharFun m (projThree m ξ) := by
    unfold shiftedSyrCharFun dft3
    have hpt : ∀ x : ZMod (3 ^ (m + 1)),
        (shiftedSyrMeasure (m + 1) x : ℂ) * e3 (m + 1) (ξ * x) =
          (1 / 2 : ℂ) * ((shiftedSyrMeasure (m + 1) (2 * x) : ℂ) * e3 (m + 1) (ξ * x)) +
          (1 / 2 : ℂ) *
            if x.val % 3 = 1 then
              (shiftedSyrMeasure m ((x.val / 3 : ℕ) : ZMod (3 ^ m)) : ℂ) * e3 (m + 1) (ξ * x)
            else 0 := by
      intro x
      rw [shiftedSyrMeasure_step_eq m x]
      by_cases hx : x.val % 3 = 1
      · simp only [hx, ↓reduceIte]; push_cast; ring
      · simp only [hx, ↓reduceIte, mul_zero, add_zero]; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA :
        ∑ x : ZMod (3 ^ (m + 1)),
            (shiftedSyrMeasure (m + 1) (2 * x) : ℂ) * e3 (m + 1) (ξ * x) =
          ∑ y : ZMod (3 ^ (m + 1)),
            (shiftedSyrMeasure (m + 1) y : ℂ) * e3 (m + 1) (inv2ModThreePow (m + 1) * ξ * y) := by
      refine Fintype.sum_equiv (mulTwoEquivW5c (m + 1)) _ _ fun x => ?_
      dsimp only [mulTwoEquivW5c, Equiv.coe_fn_mk]
      congr 2
      calc ξ * x = (inv2ModThreePow (m + 1) * 2) * (ξ * x) := by
            rw [mul_comm (inv2ModThreePow (m + 1)) 2, two_mul_inv2ModThreePow, one_mul]
        _ = inv2ModThreePow (m + 1) * ξ * (2 * x) := by ring
    have hB :
        ∑ x : ZMod (3 ^ (m + 1)),
            (if x.val % 3 = 1 then
              (shiftedSyrMeasure m ((x.val / 3 : ℕ) : ZMod (3 ^ m)) : ℂ) * e3 (m + 1) (ξ * x)
            else 0) =
          e3 (m + 1) ξ * ∑ j : ZMod (3 ^ m),
            (shiftedSyrMeasure m j : ℂ) * e3 m (projThree m ξ * j) := by
      have hsplit := (Fintype.sum_equiv (zmodThreeEquivW5c m)
        (fun p => if (zmodThreeEquivW5c m p).val % 3 = 1 then
          (shiftedSyrMeasure m (((zmodThreeEquivW5c m p).val / 3 : ℕ) : ZMod (3 ^ m)) : ℂ) *
            e3 (m + 1) (ξ * zmodThreeEquivW5c m p) else 0)
        (fun x => if x.val % 3 = 1 then
          (shiftedSyrMeasure m ((x.val / 3 : ℕ) : ZMod (3 ^ m)) : ℂ) * e3 (m + 1) (ξ * x) else 0)
        (fun _ => rfl)).symm
      rw [hsplit, Fintype.sum_prod_type, Fin.sum_univ_three]
      have hval_eq : ∀ (r : Fin 3) (j : ZMod (3 ^ m)),
          (zmodThreeEquivW5c m (r, j)).val = 3 * j.val + r.val := by
        intro r j
        dsimp only [zmodThreeEquivW5c, Equiv.coe_fn_mk]
        have hlt : 3 * j.val + r.val < 3 ^ (m + 1) := by
          have hj := ZMod.val_lt j; have hr := r.isLt
          have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
          omega
        exact ZMod.val_natCast_of_lt hlt
      have hr0 :
          ∑ j : ZMod (3 ^ m),
            (if (zmodThreeEquivW5c m (0, j)).val % 3 = 1 then
              (shiftedSyrMeasure m (((zmodThreeEquivW5c m (0, j)).val / 3 : ℕ) : ZMod (3 ^ m)) : ℂ) *
                e3 (m + 1) (ξ * zmodThreeEquivW5c m (0, j)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hval_eq 0 j]; simp
      have hr2 :
          ∑ j : ZMod (3 ^ m),
            (if (zmodThreeEquivW5c m (2, j)).val % 3 = 1 then
              (shiftedSyrMeasure m (((zmodThreeEquivW5c m (2, j)).val / 3 : ℕ) : ZMod (3 ^ m)) : ℂ) *
                e3 (m + 1) (ξ * zmodThreeEquivW5c m (2, j)) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hval_eq 2 j]; simp
      rw [hr0, hr2, zero_add, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv1 := hval_eq 1 j
      have hmod1 : (zmodThreeEquivW5c m (1, j)).val % 3 = 1 := by rw [hv1]; omega
      have hdiv1 : (zmodThreeEquivW5c m (1, j)).val / 3 = j.val := by rw [hv1]; omega
      simp only [hmod1, ↓reduceIte, hdiv1, ZMod.natCast_zmod_val]
      have hx1 : zmodThreeEquivW5c m (1, j) = 3 * (j.val : ZMod (3 ^ (m + 1))) + 1 := by
        dsimp only [zmodThreeEquivW5c, Equiv.coe_fn_mk]; simp
      have he :
          e3 (m + 1) (ξ * zmodThreeEquivW5c m (1, j)) =
            e3 (m + 1) ξ * e3 m (projThree m ξ * j) := by
        rw [hx1, mul_add, mul_one, e3_add,
          show ξ * (3 * (j.val : ZMod (3 ^ (m + 1)))) = 3 * (ξ * (j.val : ZMod (3 ^ (m + 1)))) by ring,
          e3_three_mul, map_mul]
        have hpj : projThree m (j.val : ZMod (3 ^ (m + 1))) = j := by
          rw [map_natCast, ZMod.natCast_zmod_val]
        rw [hpj, mul_comm]
      rw [he]; ring
    rw [hA, hB]; ring
  linear_combination 2 * h1

/-- Exact probability normalization `∑ x : ZMod (3^m), shiftedSyrMeasure m x = 1` (`∀ m : ℕ`). -/
theorem shiftedSyrMeasure_sum_eq_one (m : ℕ) :
    ∑ x : ZMod (3 ^ m), shiftedSyrMeasure m x = 1 := by
  induction m with
  | zero =>
      change ∑ x : Fin 1, shiftedSyrMeasure 0 x = 1
      simp [shiftedSyrMeasure]
  | succ m ih =>
      have h0 := shiftedSyrCharFun_step_eq m 0
      have hhat0 : ∀ k : ℕ, shiftedSyrCharFun k 0 = ((∑ x : ZMod (3 ^ k), shiftedSyrMeasure k x : ℝ) : ℂ) := by
        intro k; unfold shiftedSyrCharFun dft3; simp [Complex.ofReal_sum]
      rw [mul_zero, e3_zero, map_zero, hhat0 (m + 1), hhat0 m, ih] at h0
      have hC : ((∑ x : ZMod (3 ^ (m + 1)), shiftedSyrMeasure (m + 1) x : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        push_cast at h0 ⊢; linear_combination h0
      exact Complex.ofReal_injective hC

/-- **EXACT SHELL-TO-SHELL FACTORIZATION OF THE SHIFTED `V ≥ 0` SYSTEM (`[IP1]`, ALL `n : ℕ`)**:
`shiftedShellCharVec (n + 1) = shiftedShellOp n (shiftedShellCharVec n)`
— using `Ã = T · A` which has the IDENTICAL 1-step Hermitian Gram matrix `H_{n+1}` as `shellOp`! -/
theorem shiftedShellCharVec_succ_eq_shiftedShellOp (n : ℕ) :
    shiftedShellCharVec (n + 1) = shiftedShellOp n (shiftedShellCharVec n) := by
  refine shiftedShellOp_eq_unique n (shiftedShellCharVec n) (shiftedShellCharVec (n + 1)) fun t => ?_
  unfold shiftedShellCharVec shellLift
  have hstep := shiftedSyrCharFun_step_eq (n + 1) (twoPowMod (n + 1) t)
  have hback : inv2ModThreePow (n + 2) * twoPowMod (n + 1) t = twoPowMod (n + 1) (t - 1) := by
    have ht : twoPowMod (n + 1) t = 2 * twoPowMod (n + 1) (t - 1) := by
      have hsub : t - 1 + 1 = t := sub_add_cancel t 1
      conv_lhs => rw [← hsub]
      exact twoPowMod_add_one (n + 1) (t - 1)
    rw [ht, ← mul_assoc, mul_comm (inv2ModThreePow (n + 2)) 2, two_mul_inv2ModThreePow, one_mul]
  rw [hback, projThree_twoPowMod] at hstep
  exact hstep

/-- Exact `3`-adic reduction `syrWordZMod m l = syrWordNum l · 2^{-l.sum} ∈ ZMod (3^m)`. -/
def syrWordZMod (m : ℕ) (l : List ℕ) : ZMod (3 ^ m) :=
  (syrWordNum l : ZMod (3 ^ m)) * (inv2ModThreePow m) ^ l.sum

/-- Single `3`-adic branch map `y ↦ (3 y + 1) · 2^{-v}` from `ZMod (3^m)` to `ZMod (3^(m+1))`. -/
def stepZMod (m v : ℕ) (y : ZMod (3 ^ m)) : ZMod (3 ^ (m + 1)) :=
  (inv2ModThreePow (m + 1)) ^ v * (3 * (y.val : ZMod (3 ^ (m + 1))) + 1)

private theorem syrWordZMod_eq_of_rat_eq (m : ℕ) {l₁ l₂ : List ℕ}
    (heq : syrWordRat l₁ = syrWordRat l₂) :
    syrWordZMod m l₁ = syrWordZMod m l₂ := by
  rw [syrWordRat_eq_num_div_pow, syrWordRat_eq_num_div_pow] at heq
  have h2₁ : (2 : ℚ) ^ l₁.sum ≠ 0 := by positivity
  have h2₂ : (2 : ℚ) ^ l₂.sum ≠ 0 := by positivity
  have hcrossQ : (syrWordNum l₁ : ℚ) * (2 : ℚ) ^ l₂.sum =
      (syrWordNum l₂ : ℚ) * (2 : ℚ) ^ l₁.sum := (div_eq_div_iff h2₁ h2₂).mp heq
  have hcrossN : syrWordNum l₁ * 2 ^ l₂.sum = syrWordNum l₂ * 2 ^ l₁.sum := by
    exact_mod_cast hcrossQ
  have hcrossZ : ((syrWordNum l₁ * 2 ^ l₂.sum : ℕ) : ZMod (3 ^ m)) =
      ((syrWordNum l₂ * 2 ^ l₁.sum : ℕ) : ZMod (3 ^ m)) := by rw [hcrossN]
  push_cast at hcrossZ
  unfold syrWordZMod
  have hinv_pow : ∀ k : ℕ, (2 : ZMod (3 ^ m)) ^ k * (inv2ModThreePow m) ^ k = 1 := fun k => by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  calc (syrWordNum l₁ : ZMod (3 ^ m)) * inv2ModThreePow m ^ l₁.sum
      = ((syrWordNum l₁ : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ l₂.sum) *
          (inv2ModThreePow m ^ l₁.sum * inv2ModThreePow m ^ l₂.sum) := by
          calc (syrWordNum l₁ : ZMod (3 ^ m)) * inv2ModThreePow m ^ l₁.sum
              = (syrWordNum l₁ : ZMod (3 ^ m)) * inv2ModThreePow m ^ l₁.sum *
                  ((2 : ZMod (3 ^ m)) ^ l₂.sum * inv2ModThreePow m ^ l₂.sum) := by
                  rw [hinv_pow l₂.sum, mul_one]
            _ = _ := by ring
    _ = ((syrWordNum l₂ : ZMod (3 ^ m)) * (2 : ZMod (3 ^ m)) ^ l₁.sum) *
          (inv2ModThreePow m ^ l₁.sum * inv2ModThreePow m ^ l₂.sum) := by rw [hcrossZ]
    _ = (syrWordNum l₂ : ZMod (3 ^ m)) * inv2ModThreePow m ^ l₂.sum *
          ((2 : ZMod (3 ^ m)) ^ l₁.sum * inv2ModThreePow m ^ l₁.sum) := by ring
    _ = (syrWordNum l₂ : ZMod (3 ^ m)) * inv2ModThreePow m ^ l₂.sum := by rw [hinv_pow l₁.sum, mul_one]

private theorem syrWordZMod_append_singleton (m v : ℕ) (l : List ℕ) :
    syrWordZMod (m + 1) (l ++ [v]) = stepZMod m v (syrWordZMod m l) := by
  have hrat_app : syrWordRat (l ++ [v]) = (3 * syrWordRat l + 1) / (2 : ℚ) ^ v := by
    have h1 := affineCompose_eq (l ++ [v]) 0
    have h2 := affineCompose_append l [v] 0
    have h3 := affineCompose_eq l 0
    simp only [mul_zero, zero_div, zero_add] at h1 h3
    rw [← h1, h2, h3]
    rfl
  -- Compute syrWordZMod (m + 1) (l ++ [v]) directly from hrat_app
  have h2l : (2 : ℚ) ^ l.sum ≠ 0 := by positivity
  have h2v : (2 : ℚ) ^ v ≠ 0 := by positivity
  have h2lv : (2 : ℚ) ^ (l ++ [v]).sum ≠ 0 := by positivity
  have hsum_app : (l ++ [v]).sum = l.sum + v := by simp
  rw [syrWordRat_eq_num_div_pow, syrWordRat_eq_num_div_pow] at hrat_app
  have hnum_eq_Q : (syrWordNum (l ++ [v]) : ℚ) = 3 * (syrWordNum l : ℚ) + (2 : ℚ) ^ l.sum := by
    rw [hsum_app, pow_add] at hrat_app
    have h1 : (syrWordNum (l ++ [v]) : ℚ) / ((2 : ℚ) ^ l.sum * (2 : ℚ) ^ v) =
        (3 * (syrWordNum l : ℚ) + (2 : ℚ) ^ l.sum) / ((2 : ℚ) ^ l.sum * (2 : ℚ) ^ v) := by
      rw [hrat_app]; field_simp [h2l, h2v]
    exact (div_left_inj₀ (mul_ne_zero h2l h2v)).mp h1
  have hnum_eq_N : syrWordNum (l ++ [v]) = 3 * syrWordNum l + 2 ^ l.sum := by
    exact_mod_cast hnum_eq_Q
  -- Also relate 3 * (y.val : ZMod (3^(m+1))) to 3 * syrWordZMod (m + 1) l
  have hproj : projThree m (syrWordZMod (m + 1) l) = syrWordZMod m l := by
    unfold syrWordZMod
    rw [map_mul, map_pow, map_natCast]
    congr 2
    have h2 : (2 : ZMod (3 ^ m)) * projThree m (inv2ModThreePow (m + 1)) = 1 := by
      have h := congrArg (projThree m) (two_mul_inv2ModThreePow (m + 1))
      simpa only [map_mul, map_ofNat, map_one] using h
    calc projThree m (inv2ModThreePow (m + 1))
        = inv2ModThreePow m * (2 * projThree m (inv2ModThreePow (m + 1))) := by
            rw [← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul]
      _ = inv2ModThreePow m := by rw [h2, mul_one]
  have h3eq : (3 : ZMod (3 ^ (m + 1))) * ((syrWordZMod m l).val : ZMod (3 ^ (m + 1))) =
      3 * syrWordZMod (m + 1) l := by
    set y' := syrWordZMod (m + 1) l
    have hmod : y'.val % 3 ^ m = (syrWordZMod m l).val := by
      have h1 : projThree m y' = ((y'.val : ℕ) : ZMod (3 ^ m)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y']
        exact map_natCast (projThree m) y'.val
      rw [h1] at hproj
      have hv := congrArg ZMod.val hproj
      rwa [ZMod.val_natCast] at hv
    have hdiv : y'.val = 3 ^ m * (y'.val / 3 ^ m) + (syrWordZMod m l).val := by
      rw [← hmod]; exact (Nat.div_add_mod y'.val (3 ^ m)).symm
    have h3zero : ((3 * (3 ^ m * (y'.val / 3 ^ m)) : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      generalize y'.val / 3 ^ m = k
      exact ⟨k, by rw [pow_succ' 3 m]; ring⟩
    have hcast : ((3 * y'.val : ℕ) : ZMod (3 ^ (m + 1))) =
        ((3 * (syrWordZMod m l).val : ℕ) : ZMod (3 ^ (m + 1))) := by
      conv_lhs => rw [hdiv, mul_add]
      rw [Nat.cast_add, h3zero, zero_add]
    push_cast at hcast
    rw [ZMod.natCast_zmod_val] at hcast
    exact hcast.symm
  unfold stepZMod
  rw [h3eq]
  unfold syrWordZMod
  rw [hnum_eq_N, hsum_app, pow_add (inv2ModThreePow (m + 1)) l.sum v]
  have hinv_pow : (2 : ZMod (3 ^ (m + 1))) ^ l.sum * inv2ModThreePow (m + 1) ^ l.sum = 1 := by
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  push_cast
  calc (3 * (syrWordNum l : ZMod (3 ^ (m + 1))) + (2 : ZMod (3 ^ (m + 1))) ^ l.sum) *
        (inv2ModThreePow (m + 1) ^ l.sum * inv2ModThreePow (m + 1) ^ v)
      = inv2ModThreePow (m + 1) ^ v *
          (3 * ((syrWordNum l : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) ^ l.sum) +
            (2 : ZMod (3 ^ (m + 1))) ^ l.sum * inv2ModThreePow (m + 1) ^ l.sum) := by ring
    _ = inv2ModThreePow (m + 1) ^ v *
          (3 * ((syrWordNum l : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) ^ l.sum) + 1) := by
          rw [hinv_pow]

private theorem shiftedSyrMeasure_ge_unroll (m B : ℕ) (x : ZMod (3 ^ (m + 1))) :
    ∑ v : Fin B, (1 / 2 : ℝ) ^ (v.val + 1) *
        (if ((2 : ZMod (3 ^ (m + 1))) ^ v.val * x).val % 3 = 1 then
          shiftedSyrMeasure m ((((2 : ZMod (3 ^ (m + 1))) ^ v.val * x).val / 3 : ℕ) : ZMod (3 ^ m))
        else 0) ≤
      shiftedSyrMeasure (m + 1) x := by
  have hunroll : ∀ N : ℕ,
      shiftedSyrMeasure (m + 1) x =
        (1 / 2 : ℝ) ^ N * shiftedSyrMeasure (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ N * x) +
        ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) *
          if ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 1 then
            shiftedSyrMeasure m ((((2 : ZMod (3 ^ (m + 1))) ^ k * x).val / 3 : ℕ) : ZMod (3 ^ m))
          else 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hst := shiftedSyrMeasure_step_eq m ((2 : ZMod (3 ^ (m + 1))) ^ N * x)
        have h2p : (2 : ZMod (3 ^ (m + 1))) * ((2 : ZMod (3 ^ (m + 1))) ^ N * x) =
            (2 : ZMod (3 ^ (m + 1))) ^ (N + 1) * x := by
          rw [pow_succ' (2 : ZMod (3 ^ (m + 1))) N, mul_assoc]
        rw [h2p] at hst
        rw [hst, pow_succ (1 / 2 : ℝ) N]
        ring
  have hB := hunroll B
  rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1) *
    if ((2 : ZMod (3 ^ (m + 1))) ^ k * x).val % 3 = 1 then
      shiftedSyrMeasure m ((((2 : ZMod (3 ^ (m + 1))) ^ k * x).val / 3 : ℕ) : ZMod (3 ^ m))
    else 0)]
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ B * shiftedSyrMeasure (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ B * x) :=
    mul_nonneg (by positivity) (shiftedSyrMeasure_nonneg _ _)
  linarith

/-- **EXACT FINITE-WORD PUSHFORWARD LOWER BOUND ON `shiftedSyrMeasure` (`∀ m, B, z`)**:
for EVERY truncation `B : ℕ`, EVERY level `m : ℕ`, and EVERY residue `z : ZMod (3^m)`,
`shiftedSyrMeasure m z ≥ ∑_{w : Fin m → Fin B, syrWordZMod m (wordToList w) = z} wordProb w`! -/
theorem shiftedSyrMeasure_ge_wordProb_sum (m B : ℕ) (z : ZMod (3 ^ m)) :
    ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter (fun w => syrWordZMod m (wordToList w) = z),
        wordProb w ≤ shiftedSyrMeasure m z := by
  induction m with
  | zero =>
      have hz : z = 0 := Subsingleton.elim (α := ZMod 1) z 0
      subst hz
      have huniq : (Finset.univ : Finset (Fin 0 → Fin B)).filter
          (fun w => syrWordZMod 0 (wordToList w) = 0) = {Fin.elim0} := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro _; funext i; exact i.elim0
        · rintro rfl; exact Subsingleton.elim (α := ZMod 1) _ _
      rw [huniq, Finset.sum_singleton]
      simp [wordProb, shiftedSyrMeasure]
  | succ m ih =>
      refine le_trans ?_ (shiftedSyrMeasure_ge_unroll m B z)
      -- Split `Fin (m + 1) → Fin B` into `(Fin m → Fin B) × Fin B`
      let eSnoc : (Fin m → Fin B) × Fin B ≃ (Fin (m + 1) → Fin B) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun w => (Fin.init w, w (Fin.last m))
          left_inv := fun ⟨w, v⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun w => Fin.snoc_init_self w }
      have hstep_iff : ∀ (v : Fin B) (y : ZMod (3 ^ m)),
          stepZMod m v.val y = z ↔
            ((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val % 3 = 1 ∧
            ((((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val / 3 : ℕ) : ZMod (3 ^ m)) = y := by
        intro v y
        have hinv : (2 : ZMod (3 ^ (m + 1))) ^ v.val * inv2ModThreePow (m + 1) ^ v.val = 1 := by
          rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
        constructor
        · intro heq
          have h2z : (2 : ZMod (3 ^ (m + 1))) ^ v.val * z =
              ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) := by
            rw [← heq]
            unfold stepZMod
            rw [← mul_assoc, hinv, one_mul]
            push_cast; rfl
          have hlt : 3 * y.val + 1 < 3 ^ (m + 1) := by
            have := ZMod.val_lt y; have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m; omega
          have hval : ((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val = 3 * y.val + 1 := by
            rw [h2z, ZMod.val_natCast_of_lt hlt]
          refine ⟨by rw [hval]; omega, ?_⟩
          rw [hval, show (3 * y.val + 1) / 3 = y.val by omega, ZMod.natCast_zmod_val]
        · rintro ⟨hmod, hdiv⟩
          have hqlt : ((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val / 3 < 3 ^ m := by
            have hlt := ZMod.val_lt ((2 : ZMod (3 ^ (m + 1))) ^ v.val * z)
            have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            omega
          have hyval : y.val = ((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val / 3 := by
            rw [← hdiv, ZMod.val_natCast_of_lt hqlt]
          have h2z : 3 * (y.val : ZMod (3 ^ (m + 1))) + 1 =
              (2 : ZMod (3 ^ (m + 1))) ^ v.val * z := by
            have hnat : 3 * y.val + 1 = ((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val := by omega
            have hcast : ((3 * y.val + 1 : ℕ) : ZMod (3 ^ (m + 1))) =
                (2 : ZMod (3 ^ (m + 1))) ^ v.val * z := by rw [hnat, ZMod.natCast_zmod_val]
            simpa [Nat.cast_add, Nat.cast_mul] using hcast
          unfold stepZMod
          rw [h2z, ← mul_assoc, mul_comm (inv2ModThreePow (m + 1) ^ v.val), hinv, one_mul]
      have hlist_snoc : ∀ (w : Fin m → Fin B) (v : Fin B),
          wordToList (Fin.snoc w v) = wordToList w ++ [v.val] := by
        intro w v
        unfold wordToList
        rw [List.ofFn_succ', List.concat_eq_append]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
      have hprob_snoc : ∀ (w : Fin m → Fin B) (v : Fin B),
          wordProb (Fin.snoc w v) = (1 / 2 : ℝ) ^ (v.val + 1) * wordProb w := by
        intro w v
        unfold wordProb
        rw [Fin.prod_univ_castSucc, Fin.snoc_last, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.snoc_castSucc]
      have hrew :
          ∑ w ∈ (Finset.univ : Finset (Fin (m + 1) → Fin B)).filter
              (fun w => syrWordZMod (m + 1) (wordToList w) = z), wordProb w =
            ∑ v : Fin B, (1 / 2 : ℝ) ^ (v.val + 1) *
              if ((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val % 3 = 1 then
                ∑ w ∈ (Finset.univ : Finset (Fin m → Fin B)).filter
                    (fun w => syrWordZMod m (wordToList w) =
                      ((((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val / 3 : ℕ) : ZMod (3 ^ m))),
                  wordProb w
              else 0 := by
        rw [Finset.sum_filter, ← Fintype.sum_equiv eSnoc _ _ (fun _ => rfl), Fintype.sum_prod_type,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [eSnoc, Equiv.coe_fn_mk]
        simp_rw [hlist_snoc, syrWordZMod_append_singleton, hprob_snoc, hstep_iff v]
        by_cases hmod : ((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val % 3 = 1
        · simp only [hmod, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases hcond : syrWordZMod m (wordToList w) =
              ((((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val / 3 : ℕ) : ZMod (3 ^ m))
          · rw [hcond]
            simp only [↓reduceIte]
          · have hsym : ((((2 : ZMod (3 ^ (m + 1))) ^ v.val * z).val / 3 : ℕ) : ZMod (3 ^ m)) ≠
                syrWordZMod m (wordToList w) := fun h => hcond h.symm
            simp only [hcond, hsym, ↓reduceIte, mul_zero]
        · simp only [hmod, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      rw [hrew]
      refine Finset.sum_le_sum fun v _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs
      · exact ih _
      · exact le_rfl

/-- Canonical `4`-step collision blocks `w1Block = (0, 0, 4, 0)` and `w2Block = (1, 0, 1, 2)` in `Fin 4 → Fin B` (`B ≥ 5`). -/
def w1Block {B : ℕ} (hB : 5 ≤ B) : Fin 4 → Fin B :=
  ![⟨0, by omega⟩, ⟨0, by omega⟩, ⟨4, by omega⟩, ⟨0, by omega⟩]

def w2Block {B : ℕ} (hB : 5 ≤ B) : Fin 4 → Fin B :=
  ![⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]

private theorem w1Block_ne_w2Block {B : ℕ} (hB : 5 ≤ B) : w1Block hB ≠ w2Block hB := by
  intro heq
  have h0 := congrArg (fun f => (f 0).val) heq
  simp [w1Block, w2Block] at h0

private theorem wordToList_w1Block {B : ℕ} (hB : 5 ≤ B) :
    wordToList (w1Block hB) = [0, 0, 4, 0] := by
  unfold wordToList w1Block
  simp [List.ofFn_succ]

private theorem wordToList_w2Block {B : ℕ} (hB : 5 ≤ B) :
    wordToList (w2Block hB) = [1, 0, 1, 2] := by
  unfold wordToList w2Block
  simp [List.ofFn_succ]

private theorem wordProb_w1Block {B : ℕ} (hB : 5 ≤ B) :
    wordProb (w1Block hB) = 1 / 256 := by
  unfold wordProb w1Block
  simp [Fin.prod_univ_four]; norm_num

private theorem wordProb_w2Block {B : ℕ} (hB : 5 ≤ B) :
    wordProb (w2Block hB) = 1 / 256 := by
  unfold wordProb w2Block
  simp [Fin.prod_univ_four]; norm_num

/-- **EXACT FINITE-TRUNCATION `q`-BLOCK EXPONENTIAL LOWER BOUND ON `shiftedSyrMeasure` (`∀ B ≥ 5, ∀ q : ℕ`)**:
`3^(4q) · ∑ z : ZMod (3^(4q)), (shiftedSyrMeasure (4q) z)^2 ≥ ((1 - 4^{-B})^4 + 81 / 32768)^q`! -/
theorem shiftedSyrMeasure_l2_ge_pow_trunc {B : ℕ} (hB : 5 ≤ B) (q : ℕ) :
    (((1 - (1 / 4 : ℝ) ^ B) ^ 4 + 81 / 32768 : ℝ) ^ q) ≤
      ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 := by
  -- Step 1: Lower bound `∑_z μ̃_{4q}(z)^2` by the exact collision sum over `Fin (4 * q) → Fin B`
  have hcoll_le :
      ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
        (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
          wordProb w₁ * wordProb w₂
        else 0) ≤
      ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 := by
    have hsq_le : ∀ z : ZMod (3 ^ (4 * q)),
        (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
            (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProb w) ^ 2 ≤
          (shiftedSyrMeasure (4 * q) z) ^ 2 := fun z => by
      have h1 := shiftedSyrMeasure_ge_wordProb_sum (4 * q) B z
      have hnn : 0 ≤ ∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
          (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProb w :=
        Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun _ _ => by positivity
      nlinarith
    have hsum_sq :
        ∑ z : ZMod (3 ^ (4 * q)),
          (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
              (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProb w) ^ 2 =
        ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
          (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
            wordProb w₁ * wordProb w₂
          else 0) := by
      have hfib : ∀ z : ZMod (3 ^ (4 * q)),
          (∑ w ∈ (Finset.univ : Finset (Fin (4 * q) → Fin B)).filter
              (fun w => syrWordZMod (4 * q) (wordToList w) = z), wordProb w) ^ 2 =
          ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
            (if syrWordZMod (4 * q) (wordToList w₁) = z ∧ syrWordZMod (4 * q) (wordToList w₂) = z then
              wordProb w₁ * wordProb w₂
            else 0) := by
        intro z
        rw [sq, Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => ?_
        by_cases h1 : syrWordZMod (4 * q) (wordToList w₁) = z <;>
          by_cases h2 : syrWordZMod (4 * q) (wordToList w₂) = z <;>
          simp [h1, h2]
      simp_rw [hfib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      rw [Finset.sum_eq_single (syrWordZMod (4 * q) (wordToList w₁))]
      · by_cases h12 : syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂)
        · simp [h12]
        · have h21 : syrWordZMod (4 * q) (wordToList w₂) ≠ syrWordZMod (4 * q) (wordToList w₁) :=
            fun h => h12 h.symm
          simp [h12, h21]
      · intro z _ hzne
        have : ¬ (syrWordZMod (4 * q) (wordToList w₁) = z ∧ syrWordZMod (4 * q) (wordToList w₂) = z) :=
          fun h => hzne h.1.symm
        simp [this]
      · intro hz; exact absurd (Finset.mem_univ _) hz
    rw [← hsum_sq]
    exact Finset.sum_le_sum fun z _ => hsq_le z
  -- Step 2: Reindex `Fin (4 * q) → Fin B` as `Fin q → (Fin 4 → Fin B)` and restrict to blockwise collisions!
  let Block := Fin 4 → Fin B
  let eBlock : (Fin q → Block) ≃ (Fin (4 * q) → Fin B) :=
    { toFun := fun W idx =>
        W ⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
          ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩
      invFun := fun w i j =>
        w ⟨4 * i.val + j.val, by have hi := i.isLt; have hj := j.isLt; omega⟩
      left_inv := fun W => by
        funext i j
        have hj := j.isLt
        have hdiv : (4 * i.val + j.val) / 4 = i.val := by omega
        have hmod : (4 * i.val + j.val) % 4 = j.val := by omega
        simp [hdiv, hmod]
      right_inv := fun w => by
        funext idx
        have hrec : 4 * (idx.val / 4) + idx.val % 4 = idx.val := Nat.div_add_mod idx.val 4
        simp [hrec] }
  let goodPair1 : Block → Block → Prop :=
    fun b₁ b₂ => b₁ = b₂ ∨ (b₁ = w1Block hB ∧ b₂ = w2Block hB) ∨ (b₁ = w2Block hB ∧ b₂ = w1Block hB)
  have hdec1 : DecidableRel goodPair1 := fun b₁ b₂ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))
  -- Prove that blockwise good pairs yield identical `affineCompose` on `ℚ` (hence identical `syrWordRat`)!
  have hlist_blocks : ∀ (k : ℕ) (W : Fin k → Block),
      wordToList (fun idx : Fin (4 * k) =>
        W ⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩
          ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩) =
      (List.ofFn fun i : Fin k => wordToList (W i)).flatten := by
    intro k
    induction k with
    | zero => intro W; simp [wordToList]
    | succ k ih =>
        intro W
        have hsplit_fl :
            (List.ofFn fun i : Fin (k + 1) => wordToList (W i)).flatten =
              (List.ofFn fun i : Fin k => wordToList (W i.castSucc)).flatten ++
                wordToList (W (Fin.last k)) := by
          simp only [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
            List.flatten_singleton]
        rw [hsplit_fl, ← ih (fun i => W i.castSucc)]
        refine List.ext_getElem (by simp [wordToList]) fun idx h1 h2 => ?_
        simp only [wordToList] at h1 h2 ⊢
        rw [List.getElem_ofFn]
        by_cases hlt : idx < 4 * k
        · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          rfl
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          have hdiv : idx / 4 = k := by simp only [List.length_ofFn] at h1; omega
          have hmod : idx % 4 = idx - 4 * k := by simp only [List.length_ofFn] at h1; omega
          simp [hdiv, hmod, Fin.last]
  have hcomp_good : ∀ (k : ℕ) (W₁ W₂ : Fin k → Block),
      (∀ i : Fin k, goodPair1 (W₁ i) (W₂ i)) →
      ∀ x : ℚ,
        affineCompose (List.ofFn fun i : Fin k => wordToList (W₁ i)).flatten x =
          affineCompose (List.ofFn fun i : Fin k => wordToList (W₂ i)).flatten x := by
    intro k
    induction k with
    | zero => intro _ _ _ x; simp
    | succ k ih =>
        intro W₁ W₂ hgood x
        simp only [List.ofFn_succ', List.concat_eq_append, List.flatten_append,
          List.flatten_singleton]
        rw [affineCompose_append, affineCompose_append,
          ih (fun i => W₁ i.castSucc) (fun i => W₂ i.castSucc) (fun i => hgood i.castSucc) x]
        set y := affineCompose (List.ofFn fun i : Fin k => wordToList (W₂ i.castSucc)).flatten x
        rcases hgood (Fin.last k) with heq | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [heq]
        · rw [h1, h2, wordToList_w1Block, wordToList_w2Block,
            (shifted_v_ge_zero_four_step_collision.2.1 y).1,
            (shifted_v_ge_zero_four_step_collision.2.1 y).2]
        · rw [h1, h2, wordToList_w1Block, wordToList_w2Block,
            (shifted_v_ge_zero_four_step_collision.2.1 y).1,
            (shifted_v_ge_zero_four_step_collision.2.1 y).2]
  have hprob_blocks : ∀ W : Fin q → Block, wordProb (eBlock W) = ∏ i : Fin q, wordProb (W i) := by
    intro W
    unfold wordProb
    let eFin : Fin q × Fin 4 ≃ Fin (4 * q) :=
      { toFun := fun p => ⟨4 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
        invFun := fun idx =>
          (⟨idx.val / 4, Nat.div_lt_of_lt_mul (by have := idx.isLt; omega)⟩,
            ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨i, j⟩ => by
          have hj := j.isLt
          apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
        right_inv := fun idx => by
          apply Fin.ext; dsimp only; exact Nat.div_add_mod idx.val 4 }
    rw [← Fintype.prod_equiv eFin _ _ (fun _ => rfl), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    dsimp only [eBlock, eFin, Equiv.coe_fn_mk]
    have hj := j.isLt
    have hdiv : (4 * i.val + j.val) / 4 = i.val := by omega
    have hmod : (4 * i.val + j.val) % 4 = j.val := by omega
    simp [hdiv, hmod]
  -- Step 3: Exact evaluation of the 1-block good-pair sum and its `q`-th power!
  have hgood1_sum :
      ∑ b₁ : Block, ∑ b₂ : Block,
        (if goodPair1 b₁ b₂ then wordProb b₁ * wordProb b₂ else 0) =
      ((1 - (1 / 4 : ℝ) ^ B) / 3) ^ 4 + 1 / 32768 := by
    have hsplit : ∀ b₁ b₂ : Block,
        (if goodPair1 b₁ b₂ then wordProb b₁ * wordProb b₂ else 0) =
          (if b₁ = b₂ then wordProb b₁ * wordProb b₂ else 0) +
          (if b₁ = w1Block hB ∧ b₂ = w2Block hB then wordProb b₁ * wordProb b₂ else 0) +
          (if b₁ = w2Block hB ∧ b₂ = w1Block hB then wordProb b₁ * wordProb b₂ else 0) := by
      intro b₁ b₂
      have hne := w1Block_ne_w2Block hB
      by_cases h1 : b₁ = b₂
      · subst h1
        have ha : ¬ (b₁ = w1Block hB ∧ b₁ = w2Block hB) := fun ⟨x, y⟩ => hne (x.symm.trans y)
        have hb : ¬ (b₁ = w2Block hB ∧ b₁ = w1Block hB) := fun ⟨x, y⟩ => hne (y.symm.trans x)
        have hg : goodPair1 b₁ b₁ := Or.inl rfl
        simp [hg, ha, hb]
      · by_cases h2 : b₁ = w1Block hB ∧ b₂ = w2Block hB
        · rcases h2 with ⟨rfl, rfl⟩
          dsimp only [goodPair1]
          simp [hne]
        · by_cases h3 : b₁ = w2Block hB ∧ b₂ = w1Block hB
          · rcases h3 with ⟨rfl, rfl⟩
            dsimp only [goodPair1]
            simp [hne.symm]
          · have hg : ¬ goodPair1 b₁ b₂ := by
              rintro (rfl | ha | hb)
              · exact h1 rfl
              · exact h2 ha
              · exact h3 hb
            simp [h1, h2, h3, hg]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hdiag :
        ∑ b₁ : Block, ∑ b₂ : Block, (if b₁ = b₂ then wordProb b₁ * wordProb b₂ else 0) =
          ((1 - (1 / 4 : ℝ) ^ B) / 3) ^ 4 := by
      have hi : ∀ b₁ : Block,
          ∑ b₂ : Block, (if b₁ = b₂ then wordProb b₁ * wordProb b₂ else 0) = (wordProb b₁) ^ 2 := by
        intro b₁
        rw [Finset.sum_eq_single b₁]
        · simp [sq]
        · intro b₂ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      simp_rw [hi]
      exact sum_sq_wordProb 4 B
    have hoff1 :
        ∑ b₁ : Block, ∑ b₂ : Block,
          (if b₁ = w1Block hB ∧ b₂ = w2Block hB then wordProb b₁ * wordProb b₂ else 0) =
          1 / 65536 := by
      rw [Finset.sum_eq_single (w1Block hB)]
      · rw [Finset.sum_eq_single (w2Block hB)]
        · simp only [true_and, ↓reduceIte, wordProb_w1Block, wordProb_w2Block]; norm_num
        · intro b₂ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₁ _ hne; exact Finset.sum_eq_zero fun b₂ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hoff2 :
        ∑ b₁ : Block, ∑ b₂ : Block,
          (if b₁ = w2Block hB ∧ b₂ = w1Block hB then wordProb b₁ * wordProb b₂ else 0) =
          1 / 65536 := by
      rw [Finset.sum_eq_single (w2Block hB)]
      · rw [Finset.sum_eq_single (w1Block hB)]
        · simp only [true_and, ↓reduceIte, wordProb_w1Block, wordProb_w2Block]; norm_num
        · intro b₂ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b₁ _ hne; exact Finset.sum_eq_zero fun b₂ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, hoff1, hoff2]
    ring
  have hprod_good :
      (((1 - (1 / 4 : ℝ) ^ B) / 3) ^ 4 + 1 / 32768) ^ q =
        ∑ W₁ : Fin q → Block, ∑ W₂ : Fin q → Block,
          (if ∀ i : Fin q, goodPair1 (W₁ i) (W₂ i) then
            wordProb (eBlock W₁) * wordProb (eBlock W₂)
          else 0) := by
    rw [← hgood1_sum]
    have hpair_prod :
        (∑ b₁ : Block, ∑ b₂ : Block, (if goodPair1 b₁ b₂ then wordProb b₁ * wordProb b₂ else 0)) ^ q =
          ∑ P : Fin q → Block × Block,
            ∏ i : Fin q, (if goodPair1 (P i).1 (P i).2 then wordProb (P i).1 * wordProb (P i).2 else 0) := by
      have h1 :
          ∑ b₁ : Block, ∑ b₂ : Block, (if goodPair1 b₁ b₂ then wordProb b₁ * wordProb b₂ else 0) =
            ∑ p : Block × Block, (if goodPair1 p.1 p.2 then wordProb p.1 * wordProb p.2 else 0) :=
        (Fintype.sum_prod_type (fun p : Block × Block =>
          if goodPair1 p.1 p.2 then wordProb p.1 * wordProb p.2 else 0)).symm
      rw [h1]
      have h2 := Fintype.prod_sum
        (fun (_ : Fin q) (p : Block × Block) =>
          if goodPair1 p.1 p.2 then wordProb p.1 * wordProb p.2 else 0)
      simpa [Finset.prod_const] using h2
    rw [hpair_prod]
    let ePair : (Fin q → Block) × (Fin q → Block) ≃ (Fin q → Block × Block) :=
      { toFun := fun W i => (W.1 i, W.2 i)
        invFun := fun P => (fun i => (P i).1, fun i => (P i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_equiv ePair _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun W₁ _ => Finset.sum_congr rfl fun W₂ _ => ?_
    dsimp only [ePair, Equiv.coe_fn_mk]
    by_cases hall : ∀ i : Fin q, goodPair1 (W₁ i) (W₂ i)
    · split_ifs
      rw [hprob_blocks, hprob_blocks, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        have hi := hall i
        split_ifs
        rfl
    · split_ifs
      have hex : ∃ i : Fin q, ¬ goodPair1 (W₁ i) (W₂ i) := Classical.not_forall.mp hall
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  -- Step 4: Every blockwise good pair `(W₁, W₂)` has `syrWordZMod (4*q) (wordToList (eBlock W₁)) = ...`!
  have hgood_le_coll :
      (((1 - (1 / 4 : ℝ) ^ B) / 3) ^ 4 + 1 / 32768) ^ q ≤
        ∑ w₁ : Fin (4 * q) → Fin B, ∑ w₂ : Fin (4 * q) → Fin B,
          (if syrWordZMod (4 * q) (wordToList w₁) = syrWordZMod (4 * q) (wordToList w₂) then
            wordProb w₁ * wordProb w₂
          else 0) := by
    rw [hprod_good]
    rw [← Fintype.sum_equiv eBlock _ _ (fun _ => rfl)]
    refine Finset.sum_le_sum fun W₁ _ => ?_
    rw [← Fintype.sum_equiv eBlock _ _ (fun _ => rfl)]
    refine Finset.sum_le_sum fun W₂ _ => ?_
    by_cases hall : ∀ i : Fin q, goodPair1 (W₁ i) (W₂ i)
    · have hrat_eq : syrWordRat (wordToList (eBlock W₁)) = syrWordRat (wordToList (eBlock W₂)) := by
        have h1 := affineCompose_eq (wordToList (eBlock W₁)) 0
        have h2 := affineCompose_eq (wordToList (eBlock W₂)) 0
        simp only [mul_zero, zero_div, zero_add] at h1 h2
        rw [← h1, ← h2]
        dsimp only [eBlock, Equiv.coe_fn_mk]
        rw [hlist_blocks q W₁, hlist_blocks q W₂]
        exact hcomp_good q W₁ W₂ hall 0
      have hz_eq := syrWordZMod_eq_of_rat_eq (4 * q) hrat_eq
      split_ifs
      exact le_rfl
    · split_ifs
      · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
          (Finset.prod_nonneg fun _ _ => by positivity)
      · exact le_rfl
  -- Step 5: Multiply by `3 ^ (4 * q)`!
  have hmul := mul_le_mul_of_nonneg_left (le_trans hgood_le_coll hcoll_le)
    (by positivity : (0 : ℝ) ≤ ((3 ^ (4 * q) : ℕ) : ℝ))
  have halg :
      ((3 ^ (4 * q) : ℕ) : ℝ) * (((1 - (1 / 4 : ℝ) ^ B) / 3) ^ 4 + 1 / 32768) ^ q =
        ((1 - (1 / 4 : ℝ) ^ B) ^ 4 + 81 / 32768) ^ q := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← mul_pow]
    congr 1
    ring
  rwa [halg] at hmul

/-- **EXACT UNCONDITIONAL EXPONENTIAL `L^2` LOWER BOUND FOR SHIFTED `V ≥ 0` (`[IP1]`, ALL `q : ℕ`)**:
1. `3^(4q) · ∑ z : ZMod (3^(4q)), (shiftedSyrMeasure (4q) z)^2 ≥ (1 + 81 / 32768)^q`;
2. `∑ ξ : ZMod (3^(4q)), ‖shiftedSyrCharFun (4q) ξ‖^2 ≥ (1 + 81 / 32768)^q`;
3. **UNCONDITIONAL EXPONENTIAL BLOWUP**: BOTH diverge to `+∞` as `q → ∞`, despite `shiftedShellOp`
   having the EXACT SAME 1-step Hermitian Gram matrix `H_{n+1}` as true Collatz `shellOp`! -/
theorem shiftedSyrMeasure_l2_and_fourier_exponential_blowup :
    (∀ q : ℕ,
      (1 + 81 / 32768 : ℝ) ^ q ≤
        ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2) ∧
    (∀ q : ℕ,
      (1 + 81 / 32768 : ℝ) ^ q ≤
        ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2) ∧
    Filter.Tendsto
      (fun q : ℕ => ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2)
      Filter.atTop Filter.atTop ∧
    Filter.Tendsto
      (fun q : ℕ => ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2)
      Filter.atTop Filter.atTop := by
  have h1 : ∀ q : ℕ,
      (1 + 81 / 32768 : ℝ) ^ q ≤
        ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 := by
    intro q
    have hlim :
        Filter.Tendsto
          (fun B : ℕ => ((1 - (1 / 4 : ℝ) ^ B) ^ 4 + 81 / 32768) ^ q)
          Filter.atTop
          (nhds (((1 - (0 : ℝ)) ^ 4 + 81 / 32768) ^ q)) := by
      have h0 : Filter.Tendsto (fun B : ℕ => (1 / 4 : ℝ) ^ B) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact (((tendsto_const_nhds.sub h0).pow 4).add tendsto_const_nhds).pow q
    have hsimp : (((1 - (0 : ℝ)) ^ 4 + 81 / 32768) ^ q) = (1 + 81 / 32768 : ℝ) ^ q := by ring
    rw [hsimp] at hlim
    refine le_of_tendsto hlim ?_
    rw [Filter.eventually_atTop]
    exact ⟨5, fun B hB => shiftedSyrMeasure_l2_ge_pow_trunc hB q⟩
  have hpl : ∀ q : ℕ,
      ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2 =
        ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 := by
    intro q
    have h := dft3_plancherel (4 * q) (fun z => (shiftedSyrMeasure (4 * q) z : ℂ))
    have hnorm : ∀ z : ZMod (3 ^ (4 * q)),
        ‖(shiftedSyrMeasure (4 * q) z : ℂ)‖ ^ 2 = (shiftedSyrMeasure (4 * q) z) ^ 2 := fun z => by
      rw [Complex.norm_real, Real.norm_of_nonneg (shiftedSyrMeasure_nonneg _ _)]
    simp_rw [hnorm] at h
    exact h
  have h2 : ∀ q : ℕ,
      (1 + 81 / 32768 : ℝ) ^ q ≤
        ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2 := fun q => by
    rw [hpl q]; exact h1 q
  have hbase : (1 : ℝ) < 1 + 81 / 32768 := by norm_num
  have ht1 :
      Filter.Tendsto
        (fun q : ℕ => ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2)
        Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono h1 (tendsto_pow_atTop_atTop_of_one_lt hbase)
  have ht2 :
      Filter.Tendsto
        (fun q : ℕ => ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2)
        Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono h2 (tendsto_pow_atTop_atTop_of_one_lt hbase)
  exact ⟨h1, h2, ht1, ht2⟩

end ShiftedSyracuseMeasureExponentialBlowup

/-!
## §4. `52`-Point `{4, 8, ..., 208}` Tight `4ℤ` Witness Ladder (`[IP4B]`)
-/

section FiftyTwoPointLadder208

open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder
open WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder

private def fastPow12W5cAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, cur, acc =>
      if e == 0 then acc
      else fastPow12W5cAux fuel (e / 2) (cur * cur) (if e % 2 == 1 then acc * cur else acc)

private def fastPow12W5c (b e : ℕ) : ℕ := fastPow12W5cAux 12 e b 1

private theorem fastPow12W5c_eq (b e : ℕ) (he : e < 4096) : fastPow12W5c b e = b ^ e := by
  have haux : ∀ fuel e cur acc : ℕ, e < 2 ^ fuel →
      fastPow12W5cAux fuel e cur acc = acc * cur ^ e := by
    intro fuel
    induction fuel with
    | zero =>
        intro e cur acc hlt
        have he0 : e = 0 := by omega
        subst he0; simp [fastPow12W5cAux]
    | succ fuel ih =>
        intro e cur acc hlt
        unfold fastPow12W5cAux
        by_cases he0 : e = 0
        · subst he0; simp
        · have hbe : (e == 0) = false := Bool.eq_false_iff.mpr fun ht => he0 (beq_iff_eq.mp ht)
          simp only [hbe, Bool.false_eq_true, ↓reduceIte]
          have hdiv : e / 2 < 2 ^ fuel := by
            have h2p : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := pow_succ' 2 fuel
            omega
          by_cases hodd : e % 2 = 1
          · have hbo : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
            simp only [hbo, ↓reduceIte]
            rw [ih (e / 2) (cur * cur) (acc * cur) hdiv]
            have heq : e = 2 * (e / 2) + 1 := by omega
            calc acc * cur * (cur * cur) ^ (e / 2)
                = acc * cur * (cur ^ 2) ^ (e / 2) := by ring
              _ = acc * cur * cur ^ (2 * (e / 2)) := by rw [← pow_mul]
              _ = acc * cur ^ (2 * (e / 2) + 1) := by rw [pow_succ']; ring
              _ = acc * cur ^ e := by rw [← heq]
          · have hbo : (e % 2 == 1) = false := Bool.eq_false_iff.mpr fun ht => hodd (beq_iff_eq.mp ht)
            simp only [hbo, Bool.false_eq_true, ↓reduceIte]
            rw [ih (e / 2) (cur * cur) acc hdiv]
            have heq : e = 2 * (e / 2) := by omega
            calc acc * (cur * cur) ^ (e / 2)
                = acc * (cur ^ 2) ^ (e / 2) := by ring
              _ = acc * cur ^ (2 * (e / 2)) := by rw [← pow_mul]
              _ = acc * cur ^ e := by rw [← heq]
  unfold fastPow12W5c
  rw [haux 12 e b 1 he, one_mul]

private def chunksLen20 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen20 rest

private def chunksLast20 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast20 mid oNext rest

private def trajCheckLoop20 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o, _ => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o, p3o =>
      let odd := Nat.beq (cur % 2) 1
      let cur' := if odd then (Nat.add (Nat.mul 3 cur) 1) / 2 else cur / 2
      let o' := if odd then Nat.add o 1 else o
      let p2' := Nat.mul 2 p2t
      let p3' := if odd then Nat.mul 3 p3o else p3o
      let survHere := Nat.ble p2' p3'
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop20 rem (Nat.add t 1) r0 p2' cur' o' p3'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private def trajCheckChunks20 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop20 k t r0 (fastPow12W5c 2 t) cur o (fastPow12W5c 3 o)
      res.1 && res.2.1 && Nat.beq res.2.2.1 mid && Nat.beq res.2.2.2 oNext &&
        trajCheckChunks20 r0 (Nat.add t k) mid oNext rest

private theorem trajCheckLoop20_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop20 rem t r₀ (2 ^ t) cur o (3 ^ o)
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop20, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
      exact ⟨fun _ h1 h0 => by omega, fun _ h1 h0 => by omega⟩
  | succ rem ih =>
      have hpow : Nat.mul 2 (2 ^ t) = 2 ^ (t + 1) := by change 2 * 2 ^ t = _; rw [pow_succ']
      have hpow3 : Nat.mul 3 (3 ^ o) = 3 ^ (o + 1) := by change 3 * 3 ^ o = _; rw [pow_succ']
      have hadd1 : Nat.add t 1 = t + 1 := rfl
      have haddo : Nat.add o 1 = o + 1 := rfl
      have ih_spec := ih (t + 1) (_root_.compStep cur)
      by_cases hodd : cur % 2 = 1
      · have hbo : Nat.beq (cur % 2) 1 = true := Nat.beq_eq.mpr hodd
        have hstep : (Nat.add (Nat.mul 3 cur) 1) / 2 = _root_.compStep cur := (compStep_odd hodd).symm
        have ih' := ih_spec (o + 1)
        dsimp only at ih'
        simp only [trajCheckLoop20, hbo, ↓reduceIte, hstep, hpow, hpow3, hadd1, haddo]
        rw [ih'.1, ih'.2.1, compIter_succ]
        have hodd_step : o + compOddCount (rem + 1) cur = o + 1 + compOddCount rem (_root_.compStep cur) := by
          simp only [compOddCount, show ¬ cur % 2 = 0 by omega, ↓reduceIte]; omega
        refine ⟨rfl, hodd_step.symm, ?_, ?_⟩
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simp only [compOddCount, show ¬ cur % 2 = 0 by omega, ↓reduceIte]
              simpa [Nat.add_comm 1 (compOddCount _ _)] using h.1
            · have hsub := ih'.2.2.1.mp h.2 (j - 1) (by omega) (by omega)
              rw [show t + 1 + (j - 1) = t + j by omega] at hsub
              have hjo : compOddCount j cur = 1 + compOddCount (j - 1) (_root_.compStep cur) := by
                rw [show j = (j - 1) + 1 by omega]; simp [compOddCount, show ¬ cur % 2 = 0 by omega]
              rwa [hjo, ← Nat.add_assoc]
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compOddCount, show ¬ cur % 2 = 0 by omega] using h 1 le_rfl (by omega),
              ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rw [show t + (j + 1) = t + 1 + j by omega] at h1
            have hjo : compOddCount (j + 1) cur = 1 + compOddCount j (_root_.compStep cur) := by
              simp [compOddCount, show ¬ cur % 2 = 0 by omega]
            rwa [hjo, ← Nat.add_assoc] at h1
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compIter_succ] using h.1
            · have hsub := ih'.2.2.2.mp h.2 (j - 1) (by omega) (by omega)
              rwa [← compIter_succ, show j - 1 + 1 = j by omega] at hsub
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compIter_succ] using h 1 le_rfl (by omega),
              ih'.2.2.2.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rwa [compIter_succ] at h1
      · have hev : cur % 2 = 0 := by omega
        have hbo : Nat.beq (cur % 2) 1 = false := Bool.eq_false_iff.mpr fun ht => hodd (Nat.beq_eq.mp ht)
        have hstep : cur / 2 = _root_.compStep cur := (compStep_even hev).symm
        have ih' := ih_spec o
        dsimp only at ih'
        simp only [trajCheckLoop20, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow, hadd1]
        rw [ih'.1, ih'.2.1, compIter_succ]
        have hev_step : o + compOddCount (rem + 1) cur = o + compOddCount rem (_root_.compStep cur) := by
          simp only [compOddCount, hev, ↓reduceIte, zero_add]
        refine ⟨rfl, hev_step.symm, ?_, ?_⟩
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compOddCount, hev] using h.1
            · have hsub := ih'.2.2.1.mp h.2 (j - 1) (by omega) (by omega)
              rw [show t + 1 + (j - 1) = t + j by omega] at hsub
              have hjo : compOddCount j cur = compOddCount (j - 1) (_root_.compStep cur) := by
                rw [show j = (j - 1) + 1 by omega]; simp [compOddCount, hev]
              rwa [hjo]
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compOddCount, hev] using h 1 le_rfl (by omega),
              ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rw [show t + (j + 1) = t + 1 + j by omega] at h1
            have hjo : compOddCount (j + 1) cur = compOddCount j (_root_.compStep cur) := by
              simp [compOddCount, hev]
            rwa [hjo] at h1
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compIter_succ] using h.1
            · have hsub := ih'.2.2.2.mp h.2 (j - 1) (by omega) (by omega)
              rwa [← compIter_succ, show j - 1 + 1 = j by omega] at hsub
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compIter_succ] using h 1 le_rfl (by omega),
              ih'.2.2.2.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rwa [compIter_succ] at h1

private theorem trajCheckChunks20_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen20 chunks < 4096 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks20 r₀ t cur o chunks = true →
      let K := t + chunksLen20 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast20 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast20 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen20, chunksLast20] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen20] at hlt
      dsimp only [trajCheckChunks20] at hchk
      have ho_lt : o < 4096 := by have := compOddCount_le t r₀; omega
      rw [fastPow12W5c_eq 2 t (by omega), fastPow12W5c_eq 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid_b⟩, hoNext_b⟩, hrest⟩
      have hmid := Nat.eq_of_beq_eq_true hmid_b
      have hoNext := Nat.eq_of_beq_eq_true hoNext_b
      have s := trajCheckLoop20_sound k t r₀ cur o
      have hcur_next : compIter (t + k) r₀ = mid := by
        rw [add_comm t k, compIter_add, hcur, ← s.1, hmid]
      have ho_next : compOddCount (t + k) r₀ = oNext := by
        rw [compOddCount_add_right, ho, hcur, ← s.2.1, hoNext]
      have hsurv_next : IsCoeffSurv (t + k) r₀ := by
        intro j hj1 hjle
        by_cases hjt : j ≤ t
        · exact hsurv j hj1 hjt
        · have hj := s.2.2.1.mp hs (j - t) (by omega) (by omega)
          rw [show t + (j - t) = j by omega, ← ho, ← hcur, ← compOddCount_add_right,
            show t + (j - t) = j by omega] at hj
          exact hj
      have hnd_next : ∀ j ≤ t + k, r₀ ≤ compIter j r₀ := by
        intro j hjle
        by_cases hjt : j ≤ t
        · exact hnd j hjt
        · have hj := s.2.2.2.mp hnd_k (j - t) (by omega) (by omega)
          rw [← hcur, ← compIter_add, show j - t + t = j by omega] at hj
          exact hj
      have hrec := ih (t + k) mid oNext (by omega) hcur_next ho_next hsurv_next hnd_next hrest
      have hlen_eq : t + (k + chunksLen20 rest) = t + k + chunksLen20 rest := by omega
      simpa only [chunksLen20, chunksLast20, hlen_eq] using hrec

private theorem trajCheckChunks20_sound {r₀ K endVal oEnd : ℕ} {chunks : List (ℕ × ℕ × ℕ)}
    (hK : chunksLen20 chunks = K) (hKlt : K < 4096)
    (hEnd : chunksLast20 r₀ 0 chunks = (endVal, oEnd))
    (hchk : trajCheckChunks20 r₀ 0 r₀ 0 chunks = true) :
    IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
      compIter K r₀ = endVal ∧ compOddCount K r₀ = oEnd := by
  have h := trajCheckChunks20_aux r₀ chunks 0 r₀ 0 (by omega) rfl rfl
    (fun j hj1 hj0 => by omega)
    (fun j hj0 => by
      have hj : j = 0 := Nat.le_zero.mp hj0
      rw [hj, compIter_zero])
    hchk
  rw [Nat.zero_add, hK, hEnd] at h
  exact h

private theorem witness_pair_from_chunks20 {d K oEnd oLo r₁ endVal : ℕ}
    {ca cb : List (ℕ × ℕ × ℕ)}
    (hrpos : 0 < r₁) (hKlt : K < 4096) (hoLolt : oLo < 4096)
    (hca_len : chunksLen20 ca = K) (hcb_len : chunksLen20 cb = K)
    (hca_last : chunksLast20 r₁ 0 ca = (endVal, oEnd))
    (hcb_last : chunksLast20 (r₁ + d) 0 cb = (endVal, oEnd))
    (hchkA : trajCheckChunks20 r₁ 0 r₁ 0 ca = true)
    (hchkB : trajCheckChunks20 (r₁ + d) 0 (r₁ + d) 0 cb = true)
    (hchkR : Nat.ble (r₁ + d + 1) (fastPow12W5c 2 K) = true)
    (hchkO : Nat.ble (fastPow12W5c 3 oLo + 1) (fastPow12W5c 2 K) = true) :
    0 < r₁ ∧ r₁ + d < 2 ^ K ∧
    IsCoeffSurv K r₁ ∧ IsCoeffSurv K (r₁ + d) ∧
    (∀ t ≤ K, r₁ ≤ compIter t r₁ ∧ r₁ + d ≤ compIter t (r₁ + d)) ∧
    compOddCount K r₁ = oEnd ∧ compOddCount K (r₁ + d) = oEnd ∧
    3 ^ oLo < 2 ^ K ∧
    compIter K r₁ = endVal ∧ compIter K (r₁ + d) = endVal ∧
    ∀ q : ℕ, compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + (r₁ + d)) := by
  have ⟨hsA, hndA, hendA, hoA⟩ := trajCheckChunks20_sound hca_len hKlt hca_last hchkA
  have ⟨hsB, hndB, hendB, hoB⟩ := trajCheckChunks20_sound hcb_len hKlt hcb_last hchkB
  have hR : r₁ + d < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkR)
    rwa [fastPow12W5c_eq 2 K hKlt] at h
  have hO : 3 ^ oLo < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkO)
    rwa [fastPow12W5c_eq 3 oLo hoLolt, fastPow12W5c_eq 2 K hKlt] at h
  refine ⟨hrpos, hR, hsA, hsB, fun t ht => ⟨hndA t ht, hndB t ht⟩, hoA, hoB, hO, hendA, hendB, ?_⟩
  intro q
  rw [add_comm (2 ^ K * q) r₁, add_comm (2 ^ K * q) (r₁ + d)]
  change _root_.compStep^[K] (r₁ + 2 ^ K * q) = _root_.compStep^[K] ((r₁ + d) + 2 ^ K * q)
  rw [compIter_add_pow_two, compIter_add_pow_two, hoA, hoB]
  change compIter K r₁ + 3 ^ oEnd * q = compIter K (r₁ + d) + 3 ^ oEnd * q
  rw [hendA, hendB]

def w208R1 : ℕ := 1380352864904258386424607592459789142484394583297541425323646645587765062023761055377406869323207489606802370460151413383099283411379772725345834374131394621488739393062339643198511408170577457934267170472861569347169279102159988196237638420589427990842185385629782750860389073749519081534195029101863897772131706169611173840680894060026183181892537656126657852588535629912588666980021791696863607849654852705774155363362031
def w208End : ℕ := 3762620423045761118538435298801060759242897122715231568438740602468349850296606047407727748707865288359683836159768079751460447959305523017908997699172041096156003580174914858513670945644936867304747493831814650617272889983794044013169303061940616936000285311570303646915713831239241050793631870748063203629464668221168219598807805257749539313352145776230126852820395989441387923604761113401349697846421155070385656687877566
private def w208ChunksA : List (ℕ × ℕ × ℕ) := [(80, 2459090197118971168771376614603986273855497010381385284916025678219603990957680849899052406125619273533787357225875820083744918712899111260975618710851418474543404365119109309544525432316411550265074395443772098944915036904989721047131592288828744498610974727186517314954621135063393008488709119047704057999903522501286519051639840094882972229317227269126111157755214012716697955753381473220018956163885996467706931082062497, 51), (80, 1460284721710403744075720913219485843709065527787808037210094304591570772085197970103595046916327070871575614819893922782969507804129448848649195119132531039646324624876562628624515785062054384986162228797174228199817646989893305492572723128661906062481089979296402921220501056275280198133558616407310870012499605754172409149819666155378872695531288160294912311175976770220925668626979621766127370998129774382175350805276539, 101), (80, 2601488311765650871246998291906817497687175982838119854460157890494129275009786194403769893055790162692194938363469283555290899608132798423496481470460583637895492013558946439799420941558750845051006103847750772038297715241397939469423937194866755370544861619450125078906740208079684098284897344641608200133157871535145737446687103367525816188536376983770033442360801845425041052875886976544930790032109015295402606329815713, 152), (80, 1544845178851233288150559430793729451733027771373445505303069770337638686243053794855040895807185311053255390045945226783275353709459242559952302330676977946736291405180834427929635512381191894662472972085836260304848560330659732430499925843411853438543975720433792146867124738881813058656438972873697137371021192913008486442457805034674702456327956565804103917491469796643536724327329938471454737891008568035324790823274363, 202), (80, 2752132249635360534498429576127431120572596011211297790663991984243832542403357473364777277425268565733739005529170406550344288894385238750055728429722907760250150005966202484094708194128408401730477599791231311138293836060862757956234347744097251627829096801428280407008357848940628396661259272945237011039054193634686983187216175523754513693956416115034131206898046287541272569185201459630625692030722718779294150472196769, 253), (80, 4902906791679465607327462399362387267877173160456976176677565889506113126155934019603333368155859391630914473257394868129166619122154465129280288064579892120596097000100248698941022189285646367985246694608362940959910446001833752872398663295326776507578847812643037138889380361449407437814884797718138971381979501369455007488785018353297440593688820575686304766532084555961561652322899750126486492344211359880629961273538162, 304), (80, 2911499500200444416261696905273782774051729238383137175695784553198300473528301827813081956000102141742194102000828850244605453252181157432331345188352413227698037270144405895207028478621128337768336013069236398977875548397981288255152203264326874712327315066364258789369586856003582465516928112209287708942996599460320072918418719758212458589803625016534284651534074188213670830314359468208704723357352588333312223658069750, 354), (80, 1728939525028935572738564569421707645297521016380399760398312796758465546152720882654123479558681938840090493961594414035186462067372749345945549109541287690571776255170951636334732505916238971558460157548447203162465219546571222535299344713070551102794289358249730201139419836086066164693659501191481186741562864671849401167053386935727318412820199641119432440710986102059702429877906085966509621057491410568934769011518571, 404), (80, 3080095202834297626483273908202601728426228489119160701877453956357046654408174639657551988244437119686672993048251590708403186567526243430704463018173293529353320729786179931792480037306818770942835390084176663332349890089004319277250674713391063790461763636210026928029033022706391867366458776266642900921407921234542628567744715394217595518866446773968283440889195003241503724941250633776469264583156044632586482719936246, 455), (80, 1829056929827949227611119225705075124163371158425738452991464316287078336385402364120990926598934825000777770911676366073240011399011791637696739536934109821333837612897316627651285488813326079844577843032517462962914361037732721047508256093470485440756798897377012884652933275846810393877738290870627085687931349460893076240511628461116146033600327919349231886313823604409820659119720810217894611869000594138269900743136439, 505), (80, 3258453747929448099860170345205002343753421401614753851610590362085418456948804735070360285503087435213437249462145526012413716110814858963983656098305571841681313676347505816450676938754420278223935457103587519307871770513298411502438950149308881473994439114331842986878578555520632879842317362634220590610359026473065722265909521866102741238829521023641366797171396891306478194931563703628683092921911097891768628501303030, 556), (80, 1934971816030207341809897574688423735836928503100330042476520493169095852336626431037736374926320767503134957730098919605091432137939348024603002442533024931362584927283583641879084619245028199569905274073576980401697572651447572169290967415020361471302597345336916890534414328700638253214636617292438987719152887378510262228304422767982721139377697494686063953267195363581529118871119281634712757098652819776641982533586937, 606), (80, 3447140470731308968235297956102537869430559721822132007721738529489338389308852308511572707273866645904544290850698845582291999649858357570431493447748139745721532032318132358330088842456847496806255160954883333717336124186432047703515425556061951728993586839735258218464129634642962979287221637826341750998212772364365153232537515401499617860954173984398107775663179355577301913465120158722041689751453085809975071980771542, 657), (80, 2047019897397851864851730363812953591088601108548128449154183663335932318770717634054111638416555405280896820230376779666326044513835068207299383080915220791685907317597743090873596035927996267077355807124025161234212115739708562844200523946436154471254696459187711986086502089759372568657271905291770489204370143759957794155043289065809399555458491876005322509815236513491796055797190174246136596801066232989767103219075577, 707), (80, 3646753443256471770626373637514383379021169351790360421626721411283158951053891362438421020183421628527866992070976334284856183353086075792352005201925216405365615985966153198241141384532462580566632126446505268041784189264987656195934289106226044047942276806861300137457278259197663027473229100534989643833920801346025822679626534240423640105386493559676170600833000616556173643907415899143723231601096676799073083783239894, 758), (80, 2165556327812320071423493421792210820157785196002347490600098988366221049044916661630399586283687469095037758252589474238469119888179471064027588904621218401744188450641942916005949982262632919381403651400967826263850470867098083707179582022843748739532071169859789786389138739587668692919544313876580705700834282716284093687351240043985294915657223470604142479661716283460507095374821726214793738596192768085575895432923641, 808), (80, 3857925369975305199079521654240291010752288528161334368441119741374878277629268920463338601094122901677723606937591342397579984464910987182327242349175779246910983023643481666327379840019908007100233714528023421621930852995342609358952392475670076121950515334175357047025952923198949612287198547822657203696126318065714156370697791754483570921092248584685929504013031508282747551164056133889757450865717761557438980129791986, 859), (46, w208End, 888)]
private def w208ChunksB : List (ℕ × ℕ × ℕ) := [(80, 5378030261099189946103000656138917980921971961704089618111348158266273928224448018729227612196729351218392950252990418523150137225110356327753678120632052203826425346515492059973877120475992060429717702835529580392529185711212519930076792335668464218462201728356913367805756422383640509564806843357328774845789003710313617165936330287509060265516776037578805102010653045811418429232645281932181457130418674274875058276471455795, 58), (80, 258685057596832892051781732614092258755529831051026830367656575775482987562576564809941551776086591623687005438499748739234699398978119475191658967768970476080227468323008439972947097776387748137143680344733023002913096711318629388092780184073070673250337646562419888285448100615997061258765508220705898690104267660534379763663104400426901161395281103731762831187890756914326319420263559057004165390205695142479216869102358104552, 112), (80, 17068364813494435366251555793200629602325561623400904365113095919531982173339207221483134268339039257423490990602721969406263592328959290456560414927691889248232323100960247591524000797566964294379651047345092815343271309698811880858890451935520781986144837085212270642707122505210807368847211478193591401073648795142091183387714085194336880012987169390515189415329220907833694347918694453111290913400667249353136500129923056169, 160), (80, 2462982200081634809664064363381351120675356035539425758351306105454015123167084255374673366125999106674359293224221531800791911752126187975910834508751911510974444321982123487640060279006119005073957896274806724038007071252058416587791933270445916409699747002529164796969634915068268841116309752548911441144778621348646429130398655096297675644280156695862496370046752600594113400939721649493625132078606453215783126479735543236340, 215), (80, 13163363233906190740329419211300643099333988971147289782514363076886739491506444291022055409829459366578935917536850650247693673108888870999115297351783346407135899723886161529147982356562159404816420714995865833003814130770188684559172241995237087521106107299230620910028358332389708461750506603459607321452453997474705165287976163828676602608269025629308683504525941553874992918963173840168034135586493811517081763589853948111868, 267), (80, 7816817064830780645471141834938639356083738344699247628929106881655054797632307193936045265518354212843174455747149558340297311698690673308309536707985207345385131157490828806441747319888459574345342465888089029120027302000981594380781254060995272301892631381196484900385533566007103614479340575352376479270631704561853615904542196816084235379651741486689916474291732645514304858216402498320910323933700087918965601747511969653436, 317), (80, 13925611852974219429202792185320439521023425343580155234100490948626322017571188265073308790007852540786520381852802365025590300136131658382960421764188753543269653623945318920192465795362019584567480332093752549982810433845544164304457078494974247615945465815653192497532263475072598821511036135925544623955375502324127638846536265623217684848814454541707970925463279285926152957597841591298720221971793352067994033077615495823022, 368), (80, 306276450040300849903918497779347244241519955488738676355279917007371896104316046199530012033381829419705510733814565663091176195848880428386216188107910490521718448274768569521788859225543985094666541529234776698621226247016452358460673017886308916206699976945864955941244805703138362876987699657567317787707636788024105868540006335503287274875859905825384098574629055021570106345581429410709279841471430908055087526083505823843, 415), (80, 2245389402866202969706306679079696660022720568567868151668663934184287011063559312310355399430194660251584611932175409626425923007726631460983553540248330982898570812014125170276717947196670884017326999371364787569283069874884148753115741866062085503246625690797109630533165073552959671310148447898382674771706374579981576225885897522384627133253639698222878628408223157363056215482171712023046093881120756537155545902833690697, 461), (80, 444460833948191662309501971846333255171699191497454444076925828857760035741652774481400795163541162475188998331537356955797322769959865367960307707474988686584122539934047940519262373781638237402232415856901743499988189732169051214544506230713327962103902132062614130970662786030774925712290404681562381822167317918997017526444325716051223486164879684401863348374259135871586420166092156882948390684167144375599585880582183913, 510), (80, 577225306084457942545929596142030550188887341031848800551261250872345623393109912403509113496015429885754768430470693496521052567882519820892812726846537135038319673823931612866788067669529289026535494419529218282831560531119273702422552702099620426473692905786542989596579555374813552765426993838564274964853270462624173502239074070014502302234933160774997204018521445104268692797541715406710323861837785258233137233120360801295, 567), (80, 27764730635838554338347431978729746162116654256635847448801642240077491659263985352702392734334908545071105716918120498213933686244102876445662193968679219168803114401193904304044290446677319848006010776491267249124781112101364628432944347378157569858104138166686304129007491501992889136019271860323798837956266899775717551259552929986466643235864619225383325861483332422862548244473635558083301323322159136262796579670064684922247, 621), (80, 1831951778905917569387934981089088827868046089124875656315648445850343482952685779687698711126330964166156922473986245195098842585920375405587683309364719134605996704787180578643300744524109490550213048993024153754074827173761633863603941272939119688808080783695745362878795517164290888675380354428068886492241193958090581399052969722488358415643347176442514794406215699907356906193816922271400557643201979375938962228533282039663, 669), (80, 120874477921445754767629826252791096600190806858658436794105391136323467491092105573261238136859180126431676337783518462516886602497446942572821271544962872528261141196829131772994972325512251574650783054866561745718991222314050927387196738513108485373118571218575205066421861898201190806643248735573755617028852618881747787061151176046979234350268486786238288882079900885177065298768282599060119904506159991812757677983197525014, 717), (80, 23926349341205711287079637435731869349757892117096554726292919179428805877864581228958480313423429304771335334977675729242941418979597743273621506129831344835603806483923931133660128623917486991097673381615521063622146065767584012301524870825949074998549278129816990201857202658595867123251856128610067053194354377631275422601029691151419502731440784245035355312065317045225055277676555714281968122534795296478718502701837480287, 766), (80, 14208215066776631988609540340378695191055228670971401885827249462670776302783698216957051685607273484732542731895239540478595895586345509651085010803219813933843620424661787471915037833625134584061389356841749908117122939359030527202805237651877835480069918945450080788499139270434694294245130243344246010103173728901539938682711485928587519941627043190633778809060520535784387052754205345695261718929620751409463449935412202390, 816), (80, 937475864903999163376323761980390715612806112343204251531192097154095421463912347672591280065871865107686836485834696202611936224973369885305519890849714356999368874745366044917553301124837645725356792630309691454129197277868254074225431371587828497633975226204611762427306560337344755785789247120905700498158695289968539998079563396339507733825416406078680869475166656512707654932865640535211060560369416058457672171539457309, 864), (46, w208End, 888)]

private theorem w208_chkA : trajCheckChunks20 w208R1 0 w208R1 0 w208ChunksA = true := by decide +kernel
private theorem w208_chkB : trajCheckChunks20 (w208R1 + 208) 0 (w208R1 + 208) 0 w208ChunksB = true := by decide +kernel
private theorem w208_chkR : Nat.ble (w208R1 + 208 + 1) (fastPow12W5c 2 1406) = true := by decide +kernel
private theorem w208_chkO : Nat.ble (fastPow12W5c 3 887 + 1) (fastPow12W5c 2 1406) = true := by decide +kernel

/-- Explicit `d = +208` non-dropping `S_{1406}` collision witness (`o = 888 = MIN_O[1406]` tight!). -/
theorem witness_d208_s1406 :
    0 < w208R1 ∧ w208R1 + 208 < 2 ^ 1406 ∧
    IsCoeffSurv 1406 w208R1 ∧ IsCoeffSurv 1406 (w208R1 + 208) ∧
    (∀ t ≤ 1406, w208R1 ≤ compIter t w208R1 ∧ w208R1 + 208 ≤ compIter t (w208R1 + 208)) ∧
    compOddCount 1406 w208R1 = 888 ∧ compOddCount 1406 (w208R1 + 208) = 888 ∧
    3 ^ 887 < 2 ^ 1406 ∧
    compIter 1406 w208R1 = w208End ∧ compIter 1406 (w208R1 + 208) = w208End ∧
    ∀ q : ℕ, compIter 1406 (2 ^ 1406 * q + w208R1) = compIter 1406 (2 ^ 1406 * q + (w208R1 + 208)) :=
  witness_pair_from_chunks20 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w208_chkA w208_chkB w208_chkR w208_chkO

/-- **Complete `52`-Point `{4, 8, ..., 208}` `4ℤ` Witness Ladder**:
extends `four_z_witness_51pt_204` (`d = 4..204`, `51` points) with the new TIGHT certified
witness `d = +208 (S_{1406}, o = 888 = MIN_O[1406])`. -/
theorem four_z_witness_52pt_208 :
    (IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463) ∧
    (IsCoeffSurv 67 143295685806159055079 ∧ IsCoeffSurv 67 143295685806159055087 ∧ compIter 67 143295685806159055079 = compIter 67 143295685806159055087) ∧
    (IsCoeffSurv 94 2395435434099759426724095835 ∧ IsCoeffSurv 94 2395435434099759426724095847 ∧ compIter 94 2395435434099759426724095835 = compIter 94 2395435434099759426724095847) ∧
    (IsCoeffSurv 119 28902872408205883882443300800295215 ∧ IsCoeffSurv 119 28902872408205883882443300800295231 ∧ compIter 119 28902872408205883882443300800295215 = compIter 119 28902872408205883882443300800295231) ∧
    (IsCoeffSurv 151 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w20R1 ∧ IsCoeffSurv 151 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w20R1 + 20) ∧ compIter 151 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w20R1 = compIter 151 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w20R1 + 20)) ∧
    (IsCoeffSurv 171 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w24R1 ∧ IsCoeffSurv 171 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w24R1 + 24) ∧ compIter 171 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w24R1 = compIter 171 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w24R1 + 24)) ∧
    (IsCoeffSurv 206 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w28R1 ∧ IsCoeffSurv 206 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w28R1 + 28) ∧ compIter 206 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w28R1 = compIter 206 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w28R1 + 28)) ∧
    (IsCoeffSurv 228 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w32R1 ∧ IsCoeffSurv 228 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w32R1 + 32) ∧ compIter 228 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w32R1 = compIter 228 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w32R1 + 32)) ∧
    (IsCoeffSurv 249 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w36R1 ∧ IsCoeffSurv 249 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w36R1 + 36) ∧ compIter 249 UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w36R1 = compIter 249 (UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder.w36R1 + 36)) ∧
    (IsCoeffSurv 279 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w40R1 ∧ IsCoeffSurv 279 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w40R1 + 40) ∧ compIter 279 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w40R1 = compIter 279 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w40R1 + 40)) ∧
    (IsCoeffSurv 308 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w44R1 ∧ IsCoeffSurv 308 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w44R1 + 44) ∧ compIter 308 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w44R1 = compIter 308 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w44R1 + 44)) ∧
    (IsCoeffSurv 330 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w48R1 ∧ IsCoeffSurv 330 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w48R1 + 48) ∧ compIter 330 UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w48R1 = compIter 330 (UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.w48R1 + 48)) ∧
    (IsCoeffSurv 363 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w52R1 ∧ IsCoeffSurv 363 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w52R1 + 52) ∧ compIter 363 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w52R1 = compIter 363 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w52R1 + 52)) ∧
    (IsCoeffSurv 387 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w56R1 ∧ IsCoeffSurv 387 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w56R1 + 56) ∧ compIter 387 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w56R1 = compIter 387 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w56R1 + 56)) ∧
    (IsCoeffSurv 421 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w60R1 ∧ IsCoeffSurv 421 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w60R1 + 60) ∧ compIter 421 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w60R1 = compIter 421 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w60R1 + 60)) ∧
    (IsCoeffSurv 443 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w64R1 ∧ IsCoeffSurv 443 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w64R1 + 64) ∧ compIter 443 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w64R1 = compIter 443 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w64R1 + 64)) ∧
    (IsCoeffSurv 468 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w68R1 ∧ IsCoeffSurv 468 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w68R1 + 68) ∧ compIter 468 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w68R1 = compIter 468 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w68R1 + 68)) ∧
    (IsCoeffSurv 497 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w72R1 ∧ IsCoeffSurv 497 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w72R1 + 72) ∧ compIter 497 CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w72R1 = compIter 497 (CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder.w72R1 + 72)) ∧
    (IsCoeffSurv 523 UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w76R1 ∧ IsCoeffSurv 523 (UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w76R1 + 76) ∧ compIter 523 UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w76R1 = compIter 523 (UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w76R1 + 76)) ∧
    (IsCoeffSurv 550 UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w80R1 ∧ IsCoeffSurv 550 (UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w80R1 + 80) ∧ compIter 550 UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w80R1 = compIter 550 (UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w80R1 + 80)) ∧
    (IsCoeffSurv 574 UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w84R1 ∧ IsCoeffSurv 574 (UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w84R1 + 84) ∧ compIter 574 UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w84R1 = compIter 574 (UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w84R1 + 84)) ∧
    (IsCoeffSurv 600 UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w88R1 ∧ IsCoeffSurv 600 (UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w88R1 + 88) ∧ compIter 600 UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w88R1 = compIter 600 (UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder.w88R1 + 88)) ∧
    (IsCoeffSurv 633 CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w92R1 ∧ IsCoeffSurv 633 (CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w92R1 + 92) ∧ compIter 633 CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w92R1 = compIter 633 (CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w92R1 + 92)) ∧
    (IsCoeffSurv 659 CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w96R1 ∧ IsCoeffSurv 659 (CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w96R1 + 96) ∧ compIter 659 CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w96R1 = compIter 659 (CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w96R1 + 96)) ∧
    (IsCoeffSurv 699 CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w100R1 ∧ IsCoeffSurv 699 (CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w100R1 + 100) ∧ compIter 699 CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w100R1 = compIter 699 (CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder.w100R1 + 100)) ∧
    (IsCoeffSurv 731 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w104R1 ∧ IsCoeffSurv 731 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w104R1 + 104) ∧ compIter 731 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w104R1 = compIter 731 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w104R1 + 104)) ∧
    (IsCoeffSurv 741 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w108R1 ∧ IsCoeffSurv 741 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w108R1 + 108) ∧ compIter 741 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w108R1 = compIter 741 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w108R1 + 108)) ∧
    (IsCoeffSurv 761 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w112R1 ∧ IsCoeffSurv 761 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w112R1 + 112) ∧ compIter 761 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w112R1 = compIter 761 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w112R1 + 112)) ∧
    (IsCoeffSurv 786 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w116R1 ∧ IsCoeffSurv 786 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w116R1 + 116) ∧ compIter 786 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w116R1 = compIter 786 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w116R1 + 116)) ∧
    (IsCoeffSurv 820 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w120R1 ∧ IsCoeffSurv 820 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w120R1 + 120) ∧ compIter 820 KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w120R1 = compIter 820 (KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder.w120R1 + 120)) ∧
    (IsCoeffSurv 845 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w124R1 ∧ IsCoeffSurv 845 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w124R1 + 124) ∧ compIter 845 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w124R1 = compIter 845 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w124R1 + 124)) ∧
    (IsCoeffSurv 871 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w128R1 ∧ IsCoeffSurv 871 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w128R1 + 128) ∧ compIter 871 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w128R1 = compIter 871 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w128R1 + 128)) ∧
    (IsCoeffSurv 896 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w132R1 ∧ IsCoeffSurv 896 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w132R1 + 132) ∧ compIter 896 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w132R1 = compIter 896 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w132R1 + 132)) ∧
    (IsCoeffSurv 925 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w136R1 ∧ IsCoeffSurv 925 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w136R1 + 136) ∧ compIter 925 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w136R1 = compIter 925 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w136R1 + 136)) ∧
    (IsCoeffSurv 953 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w140R1 ∧ IsCoeffSurv 953 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w140R1 + 140) ∧ compIter 953 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w140R1 = compIter 953 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w140R1 + 140)) ∧
    (IsCoeffSurv 978 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w144R1 ∧ IsCoeffSurv 978 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w144R1 + 144) ∧ compIter 978 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w144R1 = compIter 978 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w144R1 + 144)) ∧
    (IsCoeffSurv 1013 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w148R1 ∧ IsCoeffSurv 1013 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w148R1 + 148) ∧ compIter 1013 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w148R1 = compIter 1013 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w148R1 + 148)) ∧
    (IsCoeffSurv 1029 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w152R1 ∧ IsCoeffSurv 1029 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w152R1 + 152) ∧ compIter 1029 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w152R1 = compIter 1029 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w152R1 + 152)) ∧
    (IsCoeffSurv 1064 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w156R1 ∧ IsCoeffSurv 1064 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w156R1 + 156) ∧ compIter 1064 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w156R1 = compIter 1064 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w156R1 + 156)) ∧
    (IsCoeffSurv 1083 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w160R1 ∧ IsCoeffSurv 1083 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w160R1 + 160) ∧ compIter 1083 TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w160R1 = compIter 1083 (TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder.w160R1 + 160)) ∧
    (IsCoeffSurv 1103 TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w164R1 ∧ IsCoeffSurv 1103 (TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w164R1 + 164) ∧ compIter 1103 TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w164R1 = compIter 1103 (TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w164R1 + 164)) ∧
    (IsCoeffSurv 1134 TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w168R1 ∧ IsCoeffSurv 1134 (TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w168R1 + 168) ∧ compIter 1134 TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w168R1 = compIter 1134 (TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w168R1 + 168)) ∧
    (IsCoeffSurv 1166 ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder.w172R1 ∧ IsCoeffSurv 1166 (ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder.w172R1 + 172) ∧ compIter 1166 ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder.w172R1 = compIter 1166 (ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder.w172R1 + 172)) ∧
    (IsCoeffSurv 1193 ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder.w176R1 ∧ IsCoeffSurv 1193 (ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder.w176R1 + 176) ∧ compIter 1193 ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder.w176R1 = compIter 1193 (ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder.w176R1 + 176)) ∧
    (IsCoeffSurv 1217 ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade.w180R1 ∧ IsCoeffSurv 1217 (ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade.w180R1 + 180) ∧ compIter 1217 ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade.w180R1 = compIter 1217 (ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade.w180R1 + 180)) ∧
    (IsCoeffSurv 1230 ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade.w184R1 ∧ IsCoeffSurv 1230 (ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade.w184R1 + 184) ∧ compIter 1230 ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade.w184R1 = compIter 1230 (ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade.w184R1 + 184)) ∧
    (IsCoeffSurv 1279 WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder.w188R1 ∧ IsCoeffSurv 1279 (WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder.w188R1 + 188) ∧ compIter 1279 WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder.w188R1 = compIter 1279 (WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder.w188R1 + 188)) ∧
    (IsCoeffSurv 1301 WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder.w192R1 ∧ IsCoeffSurv 1301 (WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder.w192R1 + 192) ∧ compIter 1301 WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder.w192R1 = compIter 1301 (WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder.w192R1 + 192)) ∧
    (IsCoeffSurv 1335 WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder.w196R1 ∧ IsCoeffSurv 1335 (WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder.w196R1 + 196) ∧ compIter 1335 WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder.w196R1 = compIter 1335 (WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder.w196R1 + 196)) ∧
    (IsCoeffSurv 1354 WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder.w200R1 ∧ IsCoeffSurv 1354 (WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder.w200R1 + 200) ∧ compIter 1354 WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder.w200R1 = compIter 1354 (WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder.w200R1 + 200)) ∧
    (IsCoeffSurv 1379 WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder.w204R1 ∧ IsCoeffSurv 1379 (WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder.w204R1 + 204) ∧ compIter 1379 WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder.w204R1 = compIter 1379 (WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder.w204R1 + 204)) ∧
    (IsCoeffSurv 1406 w208R1 ∧ IsCoeffSurv 1406 (w208R1 + 208) ∧ compIter 1406 w208R1 = compIter 1406 (w208R1 + 208)) := by
  rcases four_z_witness_51pt_204 with
    ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51⟩
  have h208 := witness_d208_s1406
  exact ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51,
    ⟨h208.2.2.1, h208.2.2.2.1, h208.2.2.2.2.2.2.2.2.1.trans h208.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end FiftyTwoPointLadder208

/-!
## §5. Master Capstone
-/

section MasterCapstone

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder

/-- **PHASE 24 WALL 1 WAVE 5C MASTER CAPSTONE — UNITARY-SHIFT `L^2` PHASE-TRANSITION & 1-STEP GRAM-MATRIX BARRIER**:
synthesizes:
1. Exact 1-step Hermitian Gram-matrix indistinguishability `⟨Ã f, Ã g⟩ = ⟨A f, A g⟩`, `Tr(Ã^* Ã) = Tr(A^* A)`,
   and identical DFT modulus `‖dftL (Ã f)‖ = ‖dftL (A f)‖` between `shiftedShellOp` (`Ã = T · A`) and `shellOp` (`A`);
2. `100%` rational injectivity of true Collatz `V ≥ 1` (`syrWordRat u = syrWordRat v → u = v`,
   `3^n · P_ℚ^{(B)}(X_n = X'_n) = (1 - 4^{-B})^n ≤ 1`) vs exact `L = 4` affine-map collision of shifted `V ≥ 0`
   (`affineCompose [0,0,4,0] x = (81x + 55)/16 = affineCompose [1,0,1,2] x`);
3. Exact `shiftedShellOp` factorization `shiftedShellCharVec (n+1) = shiftedShellOp n (shiftedShellCharVec n)`
   AND **PROVEN exponential `L^2` blowup** `3^{4q} ∑_z μ̃_{4q}(z)^2 = ∑_ξ ‖F̃_{4q}(ξ)‖^2 ≥ (1 + 81/32768)^q → +∞`;
4. Certified `52`-pt `{4, 8, ..., 208}` tight `4ℤ` witness ladder (`d = +208 (S_{1406}, o = 888 tight)`). -/
theorem wall_one_unitary_shift_gram_barrier_rational_injectivity_and_52pt_ladder_master :
    (∀ (n : ℕ) (f g : ZMod (2 * 3 ^ n) → ℂ),
      ∑ t : ZMod (2 * 3 ^ (n + 1)),
          starRingEnd ℂ (shiftedShellOp n f t) * shiftedShellOp n g t =
        ∑ t : ZMod (2 * 3 ^ (n + 1)),
          starRingEnd ℂ (shellOp n f t) * shellOp n g t) ∧
    (∀ n : ℕ,
      ∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 1)),
          ‖shiftedShellOp n (deltaMode n a) t‖ ^ 2 = shellOpGramTrace n) ∧
    (∀ (u v : List ℕ), u.length = v.length → (∀ x ∈ u, 1 ≤ x) → (∀ x ∈ v, 1 ≤ x) →
      syrWordRat u = syrWordRat v → u = v) ∧
    (∀ n B : ℕ,
      ((3 ^ n : ℕ) : ℝ) *
        ∑ w₁ : Fin n → Fin B, ∑ w₂ : Fin n → Fin B,
          (if syrWordRat (wordPlusOneList w₁) = syrWordRat (wordPlusOneList w₂) then
            wordProb w₁ * wordProb w₂
          else 0) = (1 - (1 / 4 : ℝ) ^ B) ^ n) ∧
    (([0, 0, 4, 0] : List ℕ) ≠ [1, 0, 1, 2] ∧
      ∀ x : ℚ, affineCompose [0, 0, 4, 0] x = (81 * x + 55) / 16 ∧
        affineCompose [1, 0, 1, 2] x = (81 * x + 55) / 16) ∧
    (∀ n : ℕ, shiftedShellCharVec (n + 1) = shiftedShellOp n (shiftedShellCharVec n)) ∧
    (∀ q : ℕ,
      (1 + 81 / 32768 : ℝ) ^ q ≤
        ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2 ∧
      (1 + 81 / 32768 : ℝ) ^ q ≤
        ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2) ∧
    (Filter.Tendsto
        (fun q : ℕ => ((3 ^ (4 * q) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ (4 * q)), (shiftedSyrMeasure (4 * q) z) ^ 2)
        Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun q : ℕ => ∑ ξ : ZMod (3 ^ (4 * q)), ‖shiftedSyrCharFun (4 * q) ξ‖ ^ 2)
        Filter.atTop Filter.atTop) ∧
    (IsCoeffSurv 1406 w208R1 ∧ IsCoeffSurv 1406 (w208R1 + 208) ∧
      compIter 1406 w208R1 = compIter 1406 (w208R1 + 208)) :=
  ⟨fun n => (shiftedShellOp_gram_indistinguishable n).1,
    fun n => (shiftedShellOp_gram_indistinguishable n).2.2.1,
    collatz_v_ge_one_rational_injective,
    fun n B => (collatz_v_ge_one_rational_collision_le_one n B).1,
    ⟨shifted_v_ge_zero_four_step_collision.1, shifted_v_ge_zero_four_step_collision.2.1⟩,
    shiftedShellCharVec_succ_eq_shiftedShellOp,
    fun q => ⟨shiftedSyrMeasure_l2_and_fourier_exponential_blowup.1 q,
      shiftedSyrMeasure_l2_and_fourier_exponential_blowup.2.1 q⟩,
    ⟨shiftedSyrMeasure_l2_and_fourier_exponential_blowup.2.2.1,
      shiftedSyrMeasure_l2_and_fourier_exponential_blowup.2.2.2⟩,
    ⟨witness_d208_s1406.2.2.1, witness_d208_s1406.2.2.2.1,
      witness_d208_s1406.2.2.2.2.2.2.2.2.1.trans witness_d208_s1406.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end MasterCapstone

end WallOneUnitaryShiftGramBarrierRationalInjectivityAndFiftyTwoPointLadder
end
