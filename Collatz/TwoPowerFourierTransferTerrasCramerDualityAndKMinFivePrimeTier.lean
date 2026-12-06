module

public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.AnalyticSurvivorInjectivityAndFourZCrossingLadder
public import Collatz.CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder
public import Collatz.Coalescence
public import Collatz.Core
public import Collatz.CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder
public import Collatz.LogDensity
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.TaoFourier
public import Collatz.TerrasCramerBallotSurvivalLaw
public import Collatz.TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
public import Collatz.UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
public import Collatz.UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
public import Collatz.UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exact 1D `2`-Power Fourier Transfer Recurrence, Wall 0 ↔ Wall 1 Terras–Cramér Duality, Opening `k_min = 5` Prime Tier (`5 ≤ p ≤ 127`), and `42`-Point `4ℤ` Ladder

This module establishes four major Phase 23 pillars:

1. **§1 Exact 1D `2`-Power Fourier Transfer Recurrence & Wall 0 ↔ Wall 1 Terras–Cramér Duality (`[IF2]`)**:
   - Defines the exact `2`-power unit orbit `twoZPow3 m e : ZMod (3^m)` (`e : ℤ`) and its
     `3`-adic Syracuse characteristic value `twoPowChar m e := syrCharFun m (twoZPow3 m e)`.
   - Proves exact conjugate symmetry linking `+2^e` and `-2^e` (`syrCharFun_neg_twoZPow3`),
     the exact 1D two-term recurrence (`twoPowChar_step_eq`), exact finite `N`-step unrolling
     (`twoPowChar_finite_unroll`), exact closed finite-period transfer (`twoPowChar_period_transfer`),
     and the exact infinite `2`-power transfer series (`twoPowChar_tsum_transfer`):
     `twoPowChar (m + 1) e = ∑' j : ℕ, (1/2)^(j+1) * e3 (m+1) (2^(e-(j+1))) * twoPowChar m (e-(j+1))`.
   - Defines the Wall 1 Cramér–Fourier rate
     `cramerFourierRate := (log₂ 3)^(log₂ 3) / (3 · (log₂ (3/2))^(log₂ (3/2)))`
     and proves the **exact Wall 0 ↔ Wall 1 Terras–Cramér Duality Identity**:
     `cramerFourierRate = terrasBallotRate ^ (log₂ 3) = rhoCramer ^ (log₂ 3)`
     (simultaneously proving `terrasBallotRate = TerrasCramerBallotSurvivalLaw.rhoCramer`),
     the global saddle-point optimality theorem (`cramerFourierRate_saddle_min`),
     the universal constructive-cone `m`-fold `Geom(1/2)` lower-tail bound
     `geom_sum_lower_tail_le_cramerFourierRate` (`≤ cramerFourierRate ^ m` whenever `2^S ≤ 3^m`),
     and the 6-digit rigorous enclosure `946503 / 1000000 < cramerFourierRate < 946506 / 1000000`.
2. **§2 Opening the `k_min = 5` Prime Tier (`p = 89, 97, 101, 103, 107, 109, 113, 127` → ALL `29/29` Primes `5 ≤ p ≤ 127`)**:
   - Introduces **Zero-Data Binary-Tree + Kronecker-Packed Upper-Envelope Certification**:
     computes fixed-point ceiling envelopes `U₁, U₂, U₃` (`S = 2^{22}`) inside the kernel with
     `O(L log p)` binary-tree accumulation and `O(p^2)` Horner column packing (`0` stored matrices!),
     certifying strict `k = 5` Frobenius contraction `< 1` for all `8` opening `k_min = 5` primes
     (`89, 97, 101, 103, 107, 109, 113, 127`, including `L = 100` and `L = 106`!) and assembling
     **`all_primes_le_127_chiSq_tv_kl_contraction`** covering EVERY prime `5 ≤ p ≤ 127` (`29/29` primes).
3. **§3 Complete `42`-Point `{4, 8, ..., 168}` `4ℤ` Witness Ladder (`Reports IE3 + IF3`)**:
   - Certifies `d = +164 (S_{1103}, o = 697)` and `d = +168 (S_{1134}, o = 716)` and extends
     `four_z_witness_quadragesimal` into **`four_z_witness_42pt_168`**.
4. **§4 Master Capstone**:
   - Synthesizes all three pillars in
     `two_power_fourier_transfer_terras_cramer_duality_and_kmin5_tier_master`.
-/

@[expose] public section

namespace TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier

/-!
## §1. Exact 1D `2`-Power Fourier Transfer Recurrence & Wall 0 ↔ Wall 1 Terras–Cramér Duality
-/

section TwoPowerFourierAndTerrasCramerDuality

open scoped BigOperators
open TerrasCramerBallotSurvivalLaw
open KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

/-- The canonical unit `2 ∈ (ZMod (3^m))ˣ` with explicit inverse `inv2ModThreePow m`. -/
def twoUnit3 (m : ℕ) : (ZMod (3 ^ m))ˣ where
  val := (2 : ZMod (3 ^ m))
  inv := inv2ModThreePow m
  val_inv := two_mul_inv2ModThreePow m
  inv_val := by rw [mul_comm]; exact two_mul_inv2ModThreePow m

/-- Integer power `2^e` in `ZMod (3^m)` for any `e : ℤ` (using `inv2ModThreePow m` for `e < 0`). -/
def twoZPow3 (m : ℕ) (e : ℤ) : ZMod (3 ^ m) :=
  ((twoUnit3 m ^ e : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m))

/-- Restriction of Tao's `3`-adic Syracuse characteristic function `syrCharFun m` to the
1D `2`-power resonance orbit `ξ = 2^e (mod 3^m)`. -/
noncomputable def twoPowChar (m : ℕ) (e : ℤ) : ℂ :=
  syrCharFun m (twoZPow3 m e)

theorem twoZPow3_zero (m : ℕ) : twoZPow3 m 0 = 1 := by
  simp [twoZPow3]

theorem twoZPow3_one (m : ℕ) : twoZPow3 m 1 = (2 : ZMod (3 ^ m)) := by
  simp [twoZPow3, twoUnit3]

theorem twoZPow3_neg_one (m : ℕ) : twoZPow3 m (-1) = inv2ModThreePow m := by
  simp [twoZPow3, twoUnit3]

theorem twoZPow3_add (m : ℕ) (e₁ e₂ : ℤ) :
    twoZPow3 m (e₁ + e₂) = twoZPow3 m e₁ * twoZPow3 m e₂ := by
  simp [twoZPow3, zpow_add]

theorem twoZPow3_add_one (m : ℕ) (e : ℤ) :
    twoZPow3 m (e + 1) = 2 * twoZPow3 m e := by
  rw [twoZPow3_add, twoZPow3_one, mul_comm]

theorem twoZPow3_sub_one (m : ℕ) (e : ℤ) :
    twoZPow3 m (e - 1) = inv2ModThreePow m * twoZPow3 m e := by
  rw [sub_eq_add_neg, twoZPow3_add, twoZPow3_neg_one, mul_comm]

theorem twoZPow3_ne_zero {m : ℕ} (hm : 1 ≤ m) (e : ℤ) : twoZPow3 m e ≠ 0 := by
  intro h0
  have h1 : twoZPow3 m e * twoZPow3 m (-e) = 1 := by
    rw [← twoZPow3_add, add_neg_cancel, twoZPow3_zero]
  rw [h0, zero_mul] at h1
  have hlt : 1 < 3 ^ m := lt_of_lt_of_le (by decide : 1 < 3 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
  have : Nontrivial (ZMod (3 ^ m)) := ZMod.nontrivial_iff.mpr (by omega)
  exact zero_ne_one h1

/-- Exact `3`-adic projection compatibility of the `2`-power orbit:
`projThree m (twoZPow3 (m + 1) e) = twoZPow3 m e` for ALL `m : ℕ` and ALL `e : ℤ`. -/
theorem projThree_twoZPow3 (m : ℕ) (e : ℤ) :
    projThree m (twoZPow3 (m + 1) e) = twoZPow3 m e := by
  have hu : Units.map (projThree m).toMonoidHom (twoUnit3 (m + 1)) = twoUnit3 m := by
    apply Units.ext
    change (projThree m) (2 : ZMod (3 ^ (m + 1))) = (2 : ZMod (3 ^ m))
    exact map_ofNat (projThree m) 2
  calc projThree m (twoZPow3 (m + 1) e)
      = ((Units.map (projThree m).toMonoidHom (twoUnit3 (m + 1) ^ e) : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m)) := rfl
    _ = ((Units.map (projThree m).toMonoidHom (twoUnit3 (m + 1)) ^ e : (ZMod (3 ^ m))ˣ) : ZMod (3 ^ m)) := by
        rw [map_zpow]
    _ = twoZPow3 m e := by rw [hu]; rfl

/-- Exact Euler periodicity of `twoZPow3 m` with period `syrPeriod m`:
`twoZPow3 m (e + syrPeriod m) = twoZPow3 m e` and `twoZPow3 m (e - syrPeriod m) = twoZPow3 m e`. -/
theorem twoZPow3_add_syrPeriod (m : ℕ) (e : ℤ) :
    twoZPow3 m (e + (syrPeriod m : ℤ)) = twoZPow3 m e ∧
    twoZPow3 m (e - (syrPeriod m : ℤ)) = twoZPow3 m e := by
  have hinvP : twoUnit3 m ^ (-(syrPeriod m : ℤ)) = 1 := by
    apply Units.ext
    simp only [zpow_neg, zpow_natCast, Units.val_one]
    change inv2ModThreePow m ^ syrPeriod m = 1
    exact inv2ModThreePow_pow_syrPeriod_eq_one m
  have hposP : twoUnit3 m ^ (syrPeriod m : ℤ) = 1 := by
    have := congrArg (·⁻¹) hinvP
    simpa [zpow_neg] using this
  constructor
  · rw [twoZPow3_add]
    unfold twoZPow3
    rw [hposP, Units.val_one, mul_one]
  · rw [sub_eq_add_neg, twoZPow3_add]
    unfold twoZPow3
    rw [hinvP, Units.val_one, mul_one]

/-- Base case `m = 0`: `twoPowChar 0 e = 1` for all `e : ℤ`. -/
theorem twoPowChar_zero (e : ℤ) : twoPowChar 0 e = 1 := by
  unfold twoPowChar
  have hz : twoZPow3 0 e = 0 := Subsingleton.elim (α := ZMod 1) (twoZPow3 0 e) 0
  rw [hz, syrCharFun_zero]

/-- Universal unit-disk bound `‖twoPowChar m e‖ ≤ 1`. -/
theorem norm_twoPowChar_le_one (m : ℕ) (e : ℤ) : ‖twoPowChar m e‖ ≤ 1 :=
  norm_syrCharFun_le_one m (twoZPow3 m e)

/-- Exact `m = 1` modulus: `‖twoPowChar 1 e‖ = 1 / √3` for every `e : ℤ`. -/
theorem norm_twoPowChar_one (e : ℤ) : ‖twoPowChar 1 e‖ = 1 / Real.sqrt 3 :=
  norm_syrCharFun_one (twoZPow3 1 e) (twoZPow3_ne_zero (by decide) e)

/-- **Exact Conjugate Symmetry Between `+2^e` and `-2^e` Resonance Orbits**:
`syrCharFun m (-twoZPow3 m e) = starRingEnd ℂ (twoPowChar m e)` and hence
`‖syrCharFun m (-twoZPow3 m e)‖ = ‖twoPowChar m e‖`. -/
theorem syrCharFun_neg_twoZPow3 (m : ℕ) (e : ℤ) :
    syrCharFun m (-(twoZPow3 m e)) = starRingEnd ℂ (twoPowChar m e) ∧
    ‖syrCharFun m (-(twoZPow3 m e))‖ = ‖twoPowChar m e‖ := by
  have hconj : syrCharFun m (-(twoZPow3 m e)) = starRingEnd ℂ (twoPowChar m e) := by
    unfold twoPowChar syrCharFun
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, e3_conj, neg_mul]
  exact ⟨hconj, by rw [hconj, Complex.norm_conj]⟩

/-- **Exact 1D Two-Term `2`-Power Fourier Recurrence (`∀ m : ℕ, ∀ e : ℤ`)**:
`g(m + 1, e + 1) = (1/2) g(m + 1, e) + (1/2) e_{3^(m+1)}(2^e) g(m, e)`. -/
theorem twoPowChar_step_eq (m : ℕ) (e : ℤ) :
    twoPowChar (m + 1) (e + 1) =
      (1 / 2 : ℂ) * twoPowChar (m + 1) e +
      (1 / 2 : ℂ) * e3 (m + 1) (twoZPow3 (m + 1) e) * twoPowChar m e := by
  unfold twoPowChar
  rw [twoZPow3_add_one, syrCharFun_two_mul, syrCharFun_three_mul, projThree_twoZPow3]

/-- **Exact Finite `N`-Step Unrolling of the 1D `2`-Power Fourier Transfer Recurrence**:
for EVERY `m N : ℕ` and EVERY `e : ℤ`,
`g(m + 1, e) = (1/2)^N g(m + 1, e - N) + ∑_{j=1}^N (1/2)^j e_{3^(m+1)}(2^{e - j}) g(m, e - j)`. -/
theorem twoPowChar_finite_unroll (m N : ℕ) (e : ℤ) :
    twoPowChar (m + 1) e =
      (1 / 2 : ℂ) ^ N * twoPowChar (m + 1) (e - (N : ℤ)) +
      ∑ j ∈ Finset.Icc 1 N,
        (1 / 2 : ℂ) ^ j * e3 (m + 1) (twoZPow3 (m + 1) (e - (j : ℤ))) * twoPowChar m (e - (j : ℤ)) := by
  induction N generalizing e with
  | zero =>
      simp
  | succ N ih =>
      have hstep : twoPowChar (m + 1) e =
          (1 / 2 : ℂ) * twoPowChar (m + 1) (e - 1) +
          (1 / 2 : ℂ) * e3 (m + 1) (twoZPow3 (m + 1) (e - 1)) * twoPowChar m (e - 1) := by
        have h := twoPowChar_step_eq m (e - 1)
        rwa [sub_add_cancel] at h
      rw [hstep, ih (e - 1)]
      have hsplit : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift :
          (1 / 2 : ℂ) *
            ∑ j ∈ Finset.Icc 1 N,
              (1 / 2 : ℂ) ^ j * e3 (m + 1) (twoZPow3 (m + 1) (e - 1 - (j : ℤ))) *
                twoPowChar m (e - 1 - (j : ℤ)) =
          ∑ j ∈ Finset.Icc 2 (N + 1),
            (1 / 2 : ℂ) ^ j * e3 (m + 1) (twoZPow3 (m + 1) (e - (j : ℤ))) *
              twoPowChar m (e - (j : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j _
          have heq : e - 1 - (j : ℤ) = e - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [heq, pow_succ']; ring
      have heN : e - 1 - (N : ℤ) = e - ((N + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [mul_add, ← mul_assoc, ← pow_succ', heN, hshift]
      simp only [Nat.cast_one, pow_one]
      ring

/-- **Exact Closed Finite-Period 1D `2`-Power Fourier Transfer Identity (`[IF2C]`)**:
setting `N = syrPeriod (m + 1)` eliminates the remainder term identically via Euler periodicity:
`(1 - (1/2)^(syrPeriod (m + 1))) * g(m + 1, e) = ∑_{j=1}^{syrPeriod(m+1)} (1/2)^j e_{3^(m+1)}(2^{e - j}) g(m, e - j)`. -/
theorem twoPowChar_period_transfer (m : ℕ) (e : ℤ) :
    (1 - (1 / 2 : ℂ) ^ syrPeriod (m + 1)) * twoPowChar (m + 1) e =
      ∑ j ∈ Finset.Icc 1 (syrPeriod (m + 1)),
        (1 / 2 : ℂ) ^ j * e3 (m + 1) (twoZPow3 (m + 1) (e - (j : ℤ))) *
          twoPowChar m (e - (j : ℤ)) := by
  have hu := twoPowChar_finite_unroll m (syrPeriod (m + 1)) e
  have hper : twoPowChar (m + 1) (e - (syrPeriod (m + 1) : ℤ)) = twoPowChar (m + 1) e := by
    unfold twoPowChar
    rw [(twoZPow3_add_syrPeriod (m + 1) e).2]
  rw [hper] at hu
  linear_combination hu

/-- **Exact Infinite 1D `2`-Power Fourier Transfer Identity (`[IF2C]`)**:
for EVERY `m : ℕ` and EVERY `e : ℤ`, the infinite geometric transfer series converges unconditionally
to `twoPowChar (m + 1) e`:
`g(m + 1, e) = ∑' j : ℕ, (1/2)^(j + 1) * e_{3^(m+1)}(2^{e - (j + 1)}) * g(m, e - (j + 1))`. -/
theorem twoPowChar_tsum_transfer (m : ℕ) (e : ℤ) :
    HasSum
      (fun j : ℕ =>
        (1 / 2 : ℂ) ^ (j + 1) *
          e3 (m + 1) (twoZPow3 (m + 1) (e - ((j + 1 : ℕ) : ℤ))) *
          twoPowChar m (e - ((j + 1 : ℕ) : ℤ)))
      (twoPowChar (m + 1) e) ∧
    twoPowChar (m + 1) e =
      ∑' j : ℕ,
        (1 / 2 : ℂ) ^ (j + 1) *
          e3 (m + 1) (twoZPow3 (m + 1) (e - ((j + 1 : ℕ) : ℤ))) *
          twoPowChar m (e - ((j + 1 : ℕ) : ℤ)) := by
  let f : ℕ → ℂ := fun j =>
    (1 / 2 : ℂ) ^ (j + 1) *
      e3 (m + 1) (twoZPow3 (m + 1) (e - ((j + 1 : ℕ) : ℤ))) *
      twoPowChar m (e - ((j + 1 : ℕ) : ℤ))
  have hsumm : Summable f := by
    refine Summable.of_norm_bounded (g := fun j : ℕ => ((1 / 2 : ℝ) ^ (j + 1))) ?_ ?_
    · have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_succ'] using hgeom.mul_left (1 / 2 : ℝ)
    · intro j
      dsimp only [f]
      rw [norm_mul, norm_mul, e3_norm, mul_one, norm_pow]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      have h1 : ‖twoPowChar m (e - ((j + 1 : ℕ) : ℤ))‖ ≤ 1 := norm_twoPowChar_le_one _ _
      exact mul_le_of_le_one_right (by positivity) h1
  have hpart : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, f j =
        twoPowChar (m + 1) e - (1 / 2 : ℂ) ^ N * twoPowChar (m + 1) (e - (N : ℤ)) := by
    intro N
    have hu := twoPowChar_finite_unroll m N e
    have hsum_eq :
        ∑ j ∈ Finset.range N, f j =
          ∑ k ∈ Finset.Icc 1 N,
            (1 / 2 : ℂ) ^ k * e3 (m + 1) (twoZPow3 (m + 1) (e - (k : ℤ))) *
              twoPowChar m (e - (k : ℤ)) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
      · intro j₁ _ j₂ _ h; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j _; rfl
    rw [hsum_eq]
    linear_combination -hu
  have hrem_tend :
      Filter.Tendsto (fun N : ℕ => (1 / 2 : ℂ) ^ N * twoPowChar (m + 1) (e - (N : ℤ)))
        Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ => norm_nonneg _) (fun N => ?_)
    rw [norm_mul, norm_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    exact mul_le_of_le_one_right (by positivity) (norm_twoPowChar_le_one _ _)
  have hpart_tend :
      Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, f j)
        Filter.atTop (nhds (twoPowChar (m + 1) e)) := by
    simp_rw [hpart]
    simpa using (tendsto_const_nhds (x := twoPowChar (m + 1) e)).sub hrem_tend
  have hhas : HasSum f (twoPowChar (m + 1) e) :=
    tendsto_nhds_unique (hsumm.hasSum.tendsto_sum_nat) hpart_tend ▸ hsumm.hasSum
  exact ⟨hhas, hhas.tsum_eq.symm⟩

/-- Exact unifying Wall 1 Cramér–Fourier rate:
`ρ_Cramér = (log₂ 3)^(log₂ 3) / (3 · (log₂ (3/2))^(log₂ (3/2))) ≈ 0.946504576833`. -/
noncomputable def cramerFourierRate : ℝ :=
  ((Real.log 3 / Real.log 2) ^ (Real.log 3 / Real.log 2)) /
    (3 * ((Real.log (3 / 2 : ℝ) / Real.log 2) ^ (Real.log (3 / 2 : ℝ) / Real.log 2)))

/-- Exact identification of Wave 3's `terrasBallotRate = 2 ^ (H₂(log₃ 2) - 1)` with
`TerrasCramerBallotSurvivalLaw.rhoCramer`. -/
theorem terrasBallotRate_eq_rhoCramer :
    terrasBallotRate = rhoCramer := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpos_t : 0 < terrasBallotRate := by
    unfold terrasBallotRate
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hpos_r : 0 < rhoCramer := rhoCramer_pos
  apply Real.log_injOn_pos hpos_t hpos_r
  rw [log_rhoCramer_eq]
  unfold terrasBallotRate binaryEntropy thetaCramer
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  field_simp [hlog2.ne']
  ring

/-- **EXACT WALL 0 ↔ WALL 1 TERRAS–CRAMÉR DUALITY IDENTITY (`[IF2C]`)**:
`cramerFourierRate = terrasBallotRate ^ (log₂ 3) = rhoCramer ^ (log₂ 3)` identically! -/
theorem cramerFourierRate_eq_terrasBallotRate_rpow :
    cramerFourierRate = terrasBallotRate ^ (Real.log 3 / Real.log 2) ∧
    cramerFourierRate = rhoCramer ^ (Real.log 3 / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hα_pos : 0 < Real.log 3 / Real.log 2 := div_pos hlog3 hlog2
  have hα1_eq : Real.log (3 / 2 : ℝ) / Real.log 2 = Real.log 3 / Real.log 2 - 1 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    field_simp [hlog2.ne']
  have hα1_pos : 0 < Real.log 3 / Real.log 2 - 1 := by rw [← hα1_eq]; exact div_pos hlog32 hlog2
  have hθ_eq : thetaCramer = (Real.log 3 / Real.log 2)⁻¹ := by
    unfold thetaCramer; rw [inv_div]
  have h1θ_eq : 1 - thetaCramer = (Real.log 3 / Real.log 2 - 1) / (Real.log 3 / Real.log 2) := by
    rw [hθ_eq]; field_simp [hα_pos.ne']
  have hpos_lhs : 0 < cramerFourierRate := by
    unfold cramerFourierRate
    have h1 : 0 < (Real.log 3 / Real.log 2) ^ (Real.log 3 / Real.log 2) :=
      Real.rpow_pos_of_pos hα_pos _
    have h2 : 0 < (Real.log (3 / 2 : ℝ) / Real.log 2) ^ (Real.log (3 / 2 : ℝ) / Real.log 2) :=
      Real.rpow_pos_of_pos (div_pos hlog32 hlog2) _
    positivity
  have hpos_rhs : 0 < rhoCramer ^ (Real.log 3 / Real.log 2) :=
    Real.rpow_pos_of_pos rhoCramer_pos _
  have heq_rho : cramerFourierRate = rhoCramer ^ (Real.log 3 / Real.log 2) := by
    apply Real.log_injOn_pos hpos_lhs hpos_rhs
    rw [Real.log_rpow rhoCramer_pos, log_rhoCramer_eq]
    unfold cramerFourierRate
    rw [hα1_eq,
      Real.log_div (Real.rpow_pos_of_pos hα_pos _).ne'
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hα1_pos _)).ne',
      Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hα1_pos _).ne',
      Real.log_rpow hα_pos, Real.log_rpow hα1_pos,
      h1θ_eq, hθ_eq, Real.log_inv, Real.log_div hα1_pos.ne' hα_pos.ne']
    have hαne : Real.log 3 / Real.log 2 ≠ 0 := hα_pos.ne'
    have h3 : (Real.log 3 / Real.log 2) * Real.log 2 = Real.log 3 := by
      field_simp [hlog2.ne']
    set α := Real.log 3 / Real.log 2
    have hstep :
        α * (-Real.log 2 - α⁻¹ * -Real.log α - (α - 1) / α * (Real.log (α - 1) - Real.log α)) =
          -(α * Real.log 2) + α * Real.log α - (α - 1) * Real.log (α - 1) := by
      field_simp [hαne]
      ring
    rw [hstep, h3]
    ring
  exact ⟨heq_rho.trans (by rw [terrasBallotRate_eq_rhoCramer]), heq_rho⟩

/-- Auxiliary function `f(α) = α^α / (2^α · (α - 1)^(α - 1))` on `(1, 2)`. -/
private noncomputable def cramerAlphaFn (α : ℝ) : ℝ :=
  (α ^ α) / ((2 : ℝ) ^ α * (α - 1) ^ (α - 1))

private theorem cramerAlphaFn_log2_three :
    cramerAlphaFn (Real.log 3 / Real.log 2) = cramerFourierRate := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2pow : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : Real.log 2 * (Real.log 3 / Real.log 2) = Real.log 3 := by
      field_simp [hlog2.ne']
    rw [hmul, Real.exp_log (by norm_num)]
  have hα1 : Real.log (3 / 2 : ℝ) / Real.log 2 = Real.log 3 / Real.log 2 - 1 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    field_simp [hlog2.ne']
  unfold cramerAlphaFn cramerFourierRate
  rw [h2pow, hα1]

/-- **Global Saddle-Point Optimality of `cramerFourierRate`**:
for EVERY `x > 1`, `(x / 2) ^ (log₂ 3) / (x - 1) ≥ cramerFourierRate`, with exact equality
at the Cramér saddle point `x_* = log 3 / log (3 / 2) = α / (α - 1)`. -/
theorem cramerFourierRate_saddle_min :
    (∀ x : ℝ, 1 < x →
      cramerFourierRate ≤ ((x / 2) ^ (Real.log 3 / Real.log 2)) / (x - 1)) ∧
    (((Real.log 3 / Real.log (3 / 2 : ℝ)) / 2) ^ (Real.log 3 / Real.log 2)) /
      (Real.log 3 / Real.log (3 / 2 : ℝ) - 1) = cramerFourierRate := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  set α := Real.log 3 / Real.log 2
  have hα_pos : 0 < α := div_pos hlog3 hlog2
  have hα1_eq : Real.log (3 / 2 : ℝ) / Real.log 2 = α - 1 := by
    dsimp only [α]; rw [Real.log_div (by norm_num) (by norm_num)]; field_simp [hlog2.ne']
  have hα1_pos : 0 < α - 1 := by rw [← hα1_eq]; exact div_pos hlog32 hlog2
  have h2pow : (2 : ℝ) ^ α = 3 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have : Real.log 2 * α = Real.log 3 := by dsimp only [α]; field_simp [hlog2.ne']
    rw [this, Real.exp_log (by norm_num)]
  have hxstar : Real.log 3 / Real.log (3 / 2 : ℝ) = α / (α - 1) := by
    rw [← hα1_eq]; dsimp only [α]; field_simp [hlog2.ne', hlog32.ne']
  have heq : (((Real.log 3 / Real.log (3 / 2 : ℝ)) / 2) ^ α) /
      (Real.log 3 / Real.log (3 / 2 : ℝ) - 1) = cramerFourierRate := by
    rw [hxstar]
    have hden : α / (α - 1) - 1 = 1 / (α - 1) := by field_simp [hα1_pos.ne']; ring
    rw [hden, ← cramerAlphaFn_log2_three]
    unfold cramerAlphaFn
    have hpos_l : 0 < ((α / (α - 1) / 2) ^ α) / (1 / (α - 1)) := by
      have : 0 < α / (α - 1) / 2 := by positivity
      have : 0 < (α / (α - 1) / 2) ^ α := Real.rpow_pos_of_pos this _
      positivity
    have hpos_r : 0 < (α ^ α) / ((2 : ℝ) ^ α * (α - 1) ^ (α - 1)) := by
      have h1 : 0 < α ^ α := Real.rpow_pos_of_pos hα_pos _
      have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
      have h3 : 0 < (α - 1) ^ (α - 1) := Real.rpow_pos_of_pos hα1_pos _
      positivity
    apply Real.log_injOn_pos hpos_l hpos_r
    rw [Real.log_div (Real.rpow_pos_of_pos (by positivity) _).ne' (by positivity),
      Real.log_rpow (by positivity),
      Real.log_div (div_pos hα_pos hα1_pos).ne' (by norm_num),
      Real.log_div hα_pos.ne' hα1_pos.ne',
      one_div, Real.log_inv,
      Real.log_div (Real.rpow_pos_of_pos hα_pos _).ne'
        (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hα1_pos _)).ne',
      Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hα1_pos _).ne',
      Real.log_rpow hα_pos, Real.log_rpow (by norm_num), Real.log_rpow hα1_pos]
    ring
  refine ⟨?_, heq⟩
  intro x hx1
  have hx0 : 0 < x := by linarith
  have hxm1 : 0 < x - 1 := by linarith
  rw [← cramerAlphaFn_log2_three]
  unfold cramerAlphaFn
  have hpos_l : 0 < (α ^ α) / ((2 : ℝ) ^ α * (α - 1) ^ (α - 1)) := by
    have h1 : 0 < α ^ α := Real.rpow_pos_of_pos hα_pos _
    have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (α - 1) ^ (α - 1) := Real.rpow_pos_of_pos hα1_pos _
    positivity
  have hpos_r : 0 < ((x / 2) ^ α) / (x - 1) := by
    have h1 : 0 < (x / 2) ^ α := Real.rpow_pos_of_pos (by positivity) _
    positivity
  rw [← Real.log_le_log_iff hpos_l hpos_r]
  rw [Real.log_div (Real.rpow_pos_of_pos hα_pos _).ne'
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hα1_pos _)).ne',
    Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hα1_pos _).ne',
    Real.log_rpow hα_pos, Real.log_rpow (by norm_num), Real.log_rpow hα1_pos,
    Real.log_div (Real.rpow_pos_of_pos (by positivity) _).ne' hxm1.ne',
    Real.log_rpow (by positivity), Real.log_div hx0.ne' (by norm_num)]
  -- Equivalent to: α * log (α / x) + (α - 1) * log ((x - 1) / (α - 1)) ≤ log (x - 1) ... wait:
  -- Rearrange: α * log(x / α) - log((x - 1) / (1 / (α - 1))) = α * log(x / α) - log((α - 1) * (x - 1)) ≥ 0!
  -- Using log u ≤ u - 1 on u = (α / x) and u = ((α - 1) * (x - 1) / ...):
  -- Even simpler: let p = 1 / α ∈ (0, 1), 1 - p = (α - 1) / α.
  -- By concavity of log (or log u ≤ u - 1):
  --   log (α / x) ≤ α / x - 1
  --   log ((α - 1) * (x - 1) / ...)? No, check exact Jensen weights:
  --   Target: α * log α - (α - 1) * log (α - 1) ≤ α * log x - log (x - 1)
  --   <=> (α - 1) * log ((x - 1) / (α - 1))? No, divide by α:
  --   log (α / x) + (1 / α) * log (x - 1) + ((1 - α) / α) * log (α - 1) ≤ 0
  --   Let a := α / x > 0, b := (x - 1) * (α - 1) ... wait:
  --   (1 / α) * (x - 1) + ((α - 1) / α) * (1 / (α - 1)) = (x - 1 + 1) / α = x / α !!
  --   SO: (1 / α) * ((x - 1) / (x / α)) + ((α - 1) / α) * ((1 / (α - 1)) / (x / α)) = 1 !!
  --   Applying `log u ≤ u - 1` TWICE with weights `1/α` and `(α - 1)/α` gives the EXACT bound in 3 lines!!
  have h1 : Real.log (α * (x - 1) / x) ≤ α * (x - 1) / x - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (α / ((α - 1) * x)) ≤ α / ((α - 1) * x) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hl1 : Real.log (α * (x - 1) / x) = Real.log α + Real.log (x - 1) - Real.log x := by
    rw [Real.log_div (mul_pos hα_pos hxm1).ne' hx0.ne', Real.log_mul hα_pos.ne' hxm1.ne']
  have hl2 : Real.log (α / ((α - 1) * x)) = Real.log α - Real.log (α - 1) - Real.log x := by
    rw [Real.log_div hα_pos.ne' (mul_pos hα1_pos hx0).ne', Real.log_mul hα1_pos.ne' hx0.ne']; ring
  rw [hl1] at h1
  rw [hl2] at h2
  have hcomb : (1 : ℝ) * (α * (x - 1) / x - 1) + (α - 1) * (α / ((α - 1) * x) - 1) = 0 := by
    field_simp [hx0.ne', hα1_pos.ne']
    ring
  have hmul2 : (α - 1) * (Real.log α - Real.log (α - 1) - Real.log x) ≤
      (α - 1) * (α / ((α - 1) * x) - 1) :=
    mul_le_mul_of_nonneg_left h2 hα1_pos.le
  linarith

/-- **Universal Constructive-Cone `m`-Fold `Geom(1/2)` Lower-Tail Cramér–Chernoff Bound**:
for EVERY `m ≥ 1`, EVERY cutoff `P : ℕ`, and EVERY `S : ℕ` inside the constructive-interference cone
`2 ^ S ≤ 3 ^ m` (`S ≤ m log₂ 3`), the total `m`-fold `Geom(1/2)` path mass with total valuation
`a_1 + ... + a_m ≤ S` satisfies:
`∑_{∑(a_i+1) ≤ S} 2^{-∑(a_i+1)} ≤ cramerFourierRate ^ m = (terrasBallotRate ^ log₂ 3) ^ m`. -/
theorem geom_sum_lower_tail_le_cramerFourierRate {m P S : ℕ} (hcone : 2 ^ S ≤ 3 ^ m) :
    ∑ a ∈ (Finset.univ : Finset (Fin m → Fin P)).filter (fun a => ∑ i : Fin m, ((a i).val + 1) ≤ S),
      ((1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1))) ≤ cramerFourierRate ^ m := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog32 : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  set α := Real.log 3 / Real.log 2
  have hα_pos : 0 < α := div_pos hlog3 hlog2
  have hα1_eq : Real.log (3 / 2 : ℝ) / Real.log 2 = α - 1 := by
    dsimp only [α]; rw [Real.log_div (by norm_num) (by norm_num)]; field_simp [hlog2.ne']
  have hα1_pos : 0 < α - 1 := by rw [← hα1_eq]; exact div_pos hlog32 hlog2
  have hα_lt2 : α < 2 := by
    dsimp only [α]; rw [div_lt_iff₀ hlog2]
    have h34 : (3 : ℝ) < 2 ^ (2 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by norm_num) h34
    rw [Real.log_pow] at hl; push_cast at hl; linarith
  set x := α / (α - 1)
  have hx_gt2 : 2 < x := by
    dsimp only [x]; rw [lt_div_iff₀ hα1_pos]; linarith
  have hx_gt1 : 1 < x := by linarith
  have hx2_gt1 : 1 < x / 2 := by linarith
  have hS_le : (S : ℝ) ≤ (m : ℝ) * α := by
    have hconeR : ((2 : ℝ) ^ S) ≤ ((3 : ℝ) ^ m) := by exact_mod_cast hcone
    have hlog := Real.log_le_log (by positivity) hconeR
    rw [Real.log_pow, Real.log_pow] at hlog
    dsimp only [α]
    rw [← mul_div_assoc, le_div_iff₀ hlog2]
    linarith
  -- Step 1: Multiply each filtered term by (x / 2)^(S - sum a) ≥ 1
  have hfilt_le :
      ∑ a ∈ (Finset.univ : Finset (Fin m → Fin P)).filter (fun a => ∑ i : Fin m, ((a i).val + 1) ≤ S),
        ((1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1))) ≤
      (x / 2) ^ S *
        ∑ a : Fin m → Fin P, (x⁻¹) ^ (∑ i : Fin m, ((a i).val + 1)) := by
    calc ∑ a ∈ (Finset.univ : Finset (Fin m → Fin P)).filter (fun a => ∑ i : Fin m, ((a i).val + 1) ≤ S),
            ((1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1)))
        ≤ ∑ a ∈ (Finset.univ : Finset (Fin m → Fin P)).filter (fun a => ∑ i : Fin m, ((a i).val + 1) ≤ S),
            ((x / 2) ^ S * (x⁻¹) ^ (∑ i : Fin m, ((a i).val + 1))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hle : ∑ i : Fin m, ((a i).val + 1) ≤ S := (Finset.mem_filter.mp ha).2
          have h1 : (1 : ℝ) ≤ (x / 2) ^ (S - ∑ i : Fin m, ((a i).val + 1)) :=
            one_le_pow₀ hx2_gt1.le
          have heq : (1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1)) *
              (x / 2) ^ (S - ∑ i : Fin m, ((a i).val + 1)) =
              (x / 2) ^ S * (x⁻¹) ^ (∑ i : Fin m, ((a i).val + 1)) := by
            have hxne : x ≠ 0 := by linarith
            have hmul : (x / 2) * x⁻¹ = 1 / 2 := by field_simp [hxne]
            set s := ∑ i : Fin m, ((a i).val + 1)
            calc (1 / 2 : ℝ) ^ s * (x / 2) ^ (S - s)
                = ((x / 2) * x⁻¹) ^ s * (x / 2) ^ (S - s) := by rw [hmul]
              _ = (x / 2) ^ s * (x⁻¹) ^ s * (x / 2) ^ (S - s) := by rw [mul_pow]
              _ = ((x / 2) ^ s * (x / 2) ^ (S - s)) * (x⁻¹) ^ s := by ring
              _ = (x / 2) ^ (s + (S - s)) * (x⁻¹) ^ s := by rw [← pow_add]
              _ = (x / 2) ^ S * (x⁻¹) ^ s := by rw [Nat.add_sub_of_le hle]
          calc (1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1))
              = (1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1)) * 1 := (mul_one _).symm
            _ ≤ (1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1)) *
                  (x / 2) ^ (S - ∑ i : Fin m, ((a i).val + 1)) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (x / 2) ^ S * (x⁻¹) ^ (∑ i : Fin m, ((a i).val + 1)) := heq
      _ ≤ ∑ a : Fin m → Fin P, ((x / 2) ^ S * (x⁻¹) ^ (∑ i : Fin m, ((a i).val + 1))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (x / 2) ^ S * ∑ a : Fin m → Fin P, (x⁻¹) ^ (∑ i : Fin m, ((a i).val + 1)) :=
          (Finset.mul_sum _ _ _).symm
  -- Step 2: Factor the m-fold product sum and bound each geometric factor by 1 / (x - 1)
  have hprod_sum :
      ∑ a : Fin m → Fin P, (x⁻¹) ^ (∑ i : Fin m, ((a i).val + 1)) =
        (∑ j : Fin P, (x⁻¹) ^ (j.val + 1)) ^ m := by
    have h1 : ∀ a : Fin m → Fin P,
        (x⁻¹) ^ (∑ i : Fin m, ((a i).val + 1)) = ∏ i : Fin m, (x⁻¹) ^ ((a i).val + 1) :=
      fun a => Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (j : Fin P) => (x⁻¹) ^ (j.val + 1))]
    simp
  have h1d_le : ∑ j : Fin P, (x⁻¹) ^ (j.val + 1) ≤ 1 / (x - 1) := by
    have hgeom : ∑ j : Fin P, (x⁻¹) ^ (j.val + 1) = x⁻¹ * ∑ j ∈ Finset.range P, (x⁻¹) ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (x⁻¹) ^ (j + 1)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [hgeom, geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hx_gt1))]
    have hnum : (x⁻¹) ^ P - 1 ≤ 0 := by
      have : (x⁻¹) ^ P ≤ 1 := pow_le_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hx_gt1).le
      linarith
    have hden_neg : x⁻¹ - 1 < 0 := by linarith [inv_lt_one_of_one_lt₀ hx_gt1]
    have hfrac_le : ((x⁻¹) ^ P - 1) / (x⁻¹ - 1) ≤ (0 - 1) / (x⁻¹ - 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv_neg : (x⁻¹ - 1)⁻¹ ≤ 0 := inv_nonpos.mpr hden_neg.le
      have hpow_nn : (0 : ℝ) ≤ (x⁻¹) ^ P := by positivity
      have hsub_le : (0 : ℝ) - 1 ≤ (x⁻¹) ^ P - 1 := by linarith
      exact mul_le_mul_of_nonpos_right hsub_le hinv_neg
    have hsimp : x⁻¹ * ((0 - 1) / (x⁻¹ - 1)) = 1 / (x - 1) := by
      have hxne : x ≠ 0 := by linarith
      have hxm1 : x - 1 ≠ 0 := by linarith
      have h1mx : 1 - x ≠ 0 := by linarith
      have hinv1 : x⁻¹ - 1 ≠ 0 := by linarith
      field_simp [hxne, hxm1, h1mx, hinv1]
      ring
    calc x⁻¹ * (((x⁻¹) ^ P - 1) / (x⁻¹ - 1))
        ≤ x⁻¹ * ((0 - 1) / (x⁻¹ - 1)) := mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = 1 / (x - 1) := hsimp
  have hpow_le : (x / 2) ^ S ≤ ((x / 2) ^ α) ^ m := by
    rw [← Real.rpow_natCast (x / 2) S, ← Real.rpow_natCast ((x / 2) ^ α) m,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ x / 2), mul_comm α (m : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hx2_gt1.le hS_le
  have hrate_eq : ((x / 2) ^ α) / (x - 1) = cramerFourierRate := by
    have h := cramerFourierRate_saddle_min.2
    have hxstar : Real.log 3 / Real.log (3 / 2 : ℝ) = x := by
      dsimp only [x]; rw [← hα1_eq]; dsimp only [α]; field_simp [hlog2.ne', hlog32.ne']
    rwa [hxstar] at h
  calc ∑ a ∈ (Finset.univ : Finset (Fin m → Fin P)).filter (fun a => ∑ i : Fin m, ((a i).val + 1) ≤ S),
          ((1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1)))
      ≤ (x / 2) ^ S * (∑ j : Fin P, (x⁻¹) ^ (j.val + 1)) ^ m := by rw [← hprod_sum]; exact hfilt_le
    _ ≤ ((x / 2) ^ α) ^ m * (1 / (x - 1)) ^ m := by
        refine mul_le_mul hpow_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h1d_le m)
          (by positivity) (by positivity)
    _ = (((x / 2) ^ α) / (x - 1)) ^ m := by
        rw [← mul_pow]; congr 1; ring
    _ = cramerFourierRate ^ m := by rw [hrate_eq]

private theorem logCramerAlpha_hasDerivAt {α : ℝ} (h1 : 1 < α) :
    HasDerivAt (fun x : ℝ => x * Real.log x - x * Real.log 2 - (x - 1) * Real.log (x - 1))
      (Real.log (α / (2 * (α - 1)))) α := by
  have h0 : 0 < α := by linarith
  have h1p : 0 < α - 1 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log α + α * α⁻¹) α :=
    (hasDerivAt_id α).mul (Real.hasDerivAt_log h0.ne')
  have hd2 : HasDerivAt (fun x : ℝ => x * Real.log 2) (1 * Real.log 2) α :=
    (hasDerivAt_id α).mul_const (Real.log 2)
  have hsub1 : HasDerivAt (fun x : ℝ => x - 1) 1 α := (hasDerivAt_id α).sub_const 1
  have hlogsub : HasDerivAt (fun x : ℝ => Real.log (x - 1)) (1 / (α - 1)) α :=
    hsub1.log h1p.ne'
  have hd3 : HasDerivAt (fun x : ℝ => (x - 1) * Real.log (x - 1))
      (1 * Real.log (α - 1) + (α - 1) * (1 / (α - 1))) α :=
    hsub1.mul hlogsub
  have hall := (hd1.sub hd2).sub hd3
  have hsimp :
      (1 * Real.log α + α * α⁻¹) - 1 * Real.log 2 -
        (1 * Real.log (α - 1) + (α - 1) * (1 / (α - 1))) =
      Real.log (α / (2 * (α - 1))) := by
    rw [mul_inv_cancel₀ h0.ne', mul_div_cancel₀ 1 h1p.ne',
      Real.log_div h0.ne' (mul_pos (by norm_num) h1p).ne',
      Real.log_mul (by norm_num) h1p.ne']
    ring
  rwa [hsimp] at hall

private theorem cramerAlphaFn_strictMonoOn_Ioo_one_two :
    StrictMonoOn cramerAlphaFn (Set.Ioo (1 : ℝ) 2) := by
  let g : ℝ → ℝ := fun x => x * Real.log x - x * Real.log 2 - (x - 1) * Real.log (x - 1)
  have hcont : ContinuousOn g (Set.Ioo (1 : ℝ) 2) := fun x hx =>
    (logCramerAlpha_hasDerivAt hx.1).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ interior (Set.Ioo (1 : ℝ) 2), 0 < deriv g x := by
    intro x hx
    rw [interior_Ioo] at hx
    rw [(logCramerAlpha_hasDerivAt hx.1).deriv]
    refine Real.log_pos ?_
    rw [one_lt_div (by linarith [hx.1])]
    linarith [hx.2]
  have hgmono : StrictMonoOn g (Set.Ioo (1 : ℝ) 2) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 1 2) hcont hderiv
  intro x hx y hy hxy
  have hpx : 0 < cramerAlphaFn x := by
    unfold cramerAlphaFn
    have h1 : 0 < x ^ x := Real.rpow_pos_of_pos (by linarith [hx.1]) _
    have h2 : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (x - 1) ^ (x - 1) := Real.rpow_pos_of_pos (by linarith [hx.1]) _
    positivity
  have hpy : 0 < cramerAlphaFn y := by
    unfold cramerAlphaFn
    have h1 : 0 < y ^ y := Real.rpow_pos_of_pos (by linarith [hy.1]) _
    have h2 : 0 < (2 : ℝ) ^ y := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (y - 1) ^ (y - 1) := Real.rpow_pos_of_pos (by linarith [hy.1]) _
    positivity
  rw [← Real.log_lt_log_iff hpx hpy]
  have hlog_eq : ∀ z : ℝ, 1 < z → Real.log (cramerAlphaFn z) = g z := by
    intro z hz
    unfold cramerAlphaFn; dsimp only [g]
    have h1 : 0 < z ^ z := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < (2 : ℝ) ^ z := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (z - 1) ^ (z - 1) := Real.rpow_pos_of_pos (by linarith) _
    rw [Real.log_div h1.ne' (mul_pos h2 h3).ne', Real.log_mul h2.ne' h3.ne',
      Real.log_rpow (by linarith), Real.log_rpow (by norm_num), Real.log_rpow (by linarith)]
    ring
  rw [hlog_eq x hx.1, hlog_eq y hy.1]
  exact hgmono hx hy hxy

private theorem cramerAlphaFn_rat_pow {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (cramerAlphaFn ((b : ℝ) / (a : ℝ))) ^ a =
      ((b : ℝ) ^ b) / ((2 : ℝ) ^ b * (a : ℝ) ^ a * (((b - a : ℕ) : ℝ) ^ (b - a))) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (lt_trans ha hab)
  have hba_pos : (0 : ℝ) < ((b - a : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hab)
  have hsub : (b : ℝ) / (a : ℝ) - 1 = ((b - a : ℕ) : ℝ) / (a : ℝ) := by
    rw [Nat.cast_sub hab.le]; field_simp [ha_pos.ne']
  have hpos_l : 0 < (cramerAlphaFn ((b : ℝ) / (a : ℝ))) ^ a := by
    unfold cramerAlphaFn
    rw [hsub]
    have h1 : 0 < ((b : ℝ) / (a : ℝ)) ^ ((b : ℝ) / (a : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have h2 : 0 < (2 : ℝ) ^ ((b : ℝ) / (a : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (((b - a : ℕ) : ℝ) / (a : ℝ)) ^ (((b - a : ℕ) : ℝ) / (a : ℝ)) :=
      Real.rpow_pos_of_pos (by positivity) _
    positivity
  have hpos_r : 0 < ((b : ℝ) ^ b) / ((2 : ℝ) ^ b * (a : ℝ) ^ a * (((b - a : ℕ) : ℝ) ^ (b - a))) := by
    positivity
  apply Real.log_injOn_pos hpos_l hpos_r
  rw [Real.log_pow]
  unfold cramerAlphaFn
  rw [hsub,
    Real.log_div (Real.rpow_pos_of_pos (by positivity) _).ne'
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by positivity) _)).ne',
    Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos (by positivity) _).ne',
    Real.log_rpow (by positivity), Real.log_rpow (by norm_num), Real.log_rpow (by positivity),
    Real.log_div hb_pos.ne' ha_pos.ne', Real.log_div hba_pos.ne' ha_pos.ne',
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  have hcast_sub : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
  rw [hcast_sub]
  field_simp [ha_pos.ne']
  ring

private theorem fastPow12_eq_p23 (b e : ℕ) (he : e < 4096) : fastPow12 b e = b ^ e := by
  have haux : ∀ (d e cur acc : ℕ), e < 2 ^ d →
      UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.fastPow10Aux d e cur acc = acc * cur ^ e := by
    intro d
    induction d with
    | zero =>
        intro e cur acc he0
        have : e = 0 := by simpa using he0
        subst this; simp [UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.fastPow10Aux]
    | succ d ih =>
        intro e cur acc hed
        have hdiv : e / 2 < 2 ^ d := by rw [pow_succ'] at hed; omega
        dsimp only [UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder.fastPow10Aux]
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
  unfold fastPow12
  rw [haux 12 e b 1 he, one_mul]

private theorem cramer_a_lo_chk : Nat.ble (fastPow12 2 569 + 1) (fastPow12 3 359) = true := by decide +kernel
private theorem cramer_a_hi_chk : Nat.ble (fastPow12 3 306 + 1) (fastPow12 2 485) = true := by decide +kernel
private theorem cramer_lo_cert_chk :
    Nat.ble (fastPow12 946503 359 * fastPow12 2 569 * fastPow12 359 359 * fastPow12 210 210 + 1)
      (fastPow12 1000000 359 * fastPow12 569 569) = true := by decide +kernel
private theorem cramer_hi_cert_chk :
    Nat.ble (fastPow12 485 485 * fastPow12 500000 306 + 1)
      (fastPow12 473253 306 * fastPow12 2 485 * fastPow12 306 306 * fastPow12 179 179) = true := by decide +kernel

/-- **Rigorous 6-Digit Enclosure on the Unifying Wall 0 ↔ Wall 1 Terras–Cramér Rate**:
`946503 / 1000000 < cramerFourierRate < 946506 / 1000000` (hence `0.9465 < cramerFourierRate < 0.9466`),
proved via `569/359 < log₂ 3 < 485/306`, strict monotonicity of `cramerAlphaFn` on `(1, 2)`,
and pure-integer power certificates. -/
theorem cramerFourierRate_bounds :
    ((946503 : ℝ) / 1000000 < cramerFourierRate ∧ cramerFourierRate < (946506 : ℝ) / 1000000) ∧
    ((9465 : ℝ) / 10000 < cramerFourierRate ∧ cramerFourierRate < (9466 : ℝ) / 10000) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2_569 : 2 ^ 569 < 3 ^ 359 := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp cramer_a_lo_chk)
    rwa [fastPow12_eq_p23 2 569 (by decide), fastPow12_eq_p23 3 359 (by decide)] at h
  have h3_306 : 3 ^ 306 < 2 ^ 485 := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp cramer_a_hi_chk)
    rwa [fastPow12_eq_p23 3 306 (by decide), fastPow12_eq_p23 2 485 (by decide)] at h
  have hα_lo : ((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ) < Real.log 3 / Real.log 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hlog2, mul_comm (Real.log 3), ← Real.log_pow, ← Real.log_pow,
      Real.log_lt_log_iff (by positivity) (by positivity)]
    exact_mod_cast h2_569
  have hα_hi : Real.log 3 / Real.log 2 < ((485 : ℕ) : ℝ) / ((306 : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ hlog2 (by norm_num), mul_comm (Real.log 3), ← Real.log_pow, ← Real.log_pow,
      Real.log_lt_log_iff (by positivity) (by positivity)]
    exact_mod_cast h3_306
  have hα_mem : Real.log 3 / Real.log 2 ∈ Set.Ioo (1 : ℝ) 2 :=
    ⟨lt_trans (by norm_num) hα_lo, lt_trans hα_hi (by norm_num)⟩
  have hlo_mem : ((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hhi_mem : ((485 : ℕ) : ℝ) / ((306 : ℕ) : ℝ) ∈ Set.Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hf_lo : cramerAlphaFn (((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ)) < cramerFourierRate := by
    rw [← cramerAlphaFn_log2_three]
    exact cramerAlphaFn_strictMonoOn_Ioo_one_two hlo_mem hα_mem hα_lo
  have hf_hi : cramerFourierRate < cramerAlphaFn (((485 : ℕ) : ℝ) / ((306 : ℕ) : ℝ)) := by
    rw [← cramerAlphaFn_log2_three]
    exact cramerAlphaFn_strictMonoOn_Ioo_one_two hα_mem hhi_mem hα_hi
  have hcert_lo : 946503 ^ 359 * 2 ^ 569 * 359 ^ 359 * 210 ^ 210 < 1000000 ^ 359 * 569 ^ 569 := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp cramer_lo_cert_chk)
    rwa [fastPow12_eq_p23 946503 359 (by decide), fastPow12_eq_p23 2 569 (by decide),
      fastPow12_eq_p23 359 359 (by decide), fastPow12_eq_p23 210 210 (by decide),
      fastPow12_eq_p23 1000000 359 (by decide), fastPow12_eq_p23 569 569 (by decide)] at h
  have hcert_hi : 485 ^ 485 * 500000 ^ 306 < 473253 ^ 306 * 2 ^ 485 * 306 ^ 306 * 179 ^ 179 := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp cramer_hi_cert_chk)
    rwa [fastPow12_eq_p23 485 485 (by decide), fastPow12_eq_p23 500000 306 (by decide),
      fastPow12_eq_p23 473253 306 (by decide), fastPow12_eq_p23 2 485 (by decide),
      fastPow12_eq_p23 306 306 (by decide), fastPow12_eq_p23 179 179 (by decide)] at h
  have hlower : (946503 : ℝ) / 1000000 < cramerAlphaFn (((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ)) := by
    have hnn : 0 ≤ cramerAlphaFn (((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ)) := by
      unfold cramerAlphaFn
      have h1 : 0 ≤ (((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ)) ^ (((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      have h2 : 0 ≤ (2 : ℝ) ^ (((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ)) :=
        Real.rpow_nonneg (by norm_num) _
      have h3 : 0 ≤ (((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ) - 1) ^ (((569 : ℕ) : ℝ) / ((359 : ℕ) : ℝ) - 1) :=
        Real.rpow_nonneg (by norm_num) _
      positivity
    apply lt_of_pow_lt_pow_left₀ 359 hnn
    rw [cramerAlphaFn_rat_pow (by decide) (by decide),
      show (569 - 359 : ℕ) = 210 from rfl, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hc : (946503 : ℝ) ^ 359 * (2 : ℝ) ^ 569 * (359 : ℝ) ^ 359 * (210 : ℝ) ^ 210 <
        (1000000 : ℝ) ^ 359 * (569 : ℝ) ^ 569 := by exact_mod_cast hcert_lo
    have hreal : ((946503 : ℝ) ^ 359) * ((2 : ℝ) ^ 569 * (359 : ℝ) ^ 359 * (210 : ℝ) ^ 210) <
        ((569 : ℝ) ^ 569) * ((1000000 : ℝ) ^ 359) := by
      rw [← mul_assoc ((946503 : ℝ) ^ 359), ← mul_assoc ((946503 : ℝ) ^ 359),
        mul_comm ((569 : ℝ) ^ 569)]
      exact hc
    simpa using hreal
  have hupper : cramerAlphaFn (((485 : ℕ) : ℝ) / ((306 : ℕ) : ℝ)) < (946506 : ℝ) / 1000000 := by
    rw [show (946506 : ℝ) / 1000000 = (473253 : ℝ) / 500000 by norm_num]
    apply lt_of_pow_lt_pow_left₀ 306 (by positivity)
    rw [cramerAlphaFn_rat_pow (by decide) (by decide),
      show (485 - 306 : ℕ) = 179 from rfl, div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hc : (485 : ℝ) ^ 485 * (500000 : ℝ) ^ 306 <
        (473253 : ℝ) ^ 306 * (2 : ℝ) ^ 485 * (306 : ℝ) ^ 306 * (179 : ℝ) ^ 179 := by
      exact_mod_cast hcert_hi
    have hreal : ((485 : ℝ) ^ 485) * ((500000 : ℝ) ^ 306) <
        ((473253 : ℝ) ^ 306) * ((2 : ℝ) ^ 485 * (306 : ℝ) ^ 306 * (179 : ℝ) ^ 179) := by
      rw [← mul_assoc ((473253 : ℝ) ^ 306), ← mul_assoc ((473253 : ℝ) ^ 306)]
      exact hc
    simpa using hreal
  have h6 : (946503 : ℝ) / 1000000 < cramerFourierRate ∧ cramerFourierRate < (946506 : ℝ) / 1000000 :=
    ⟨lt_trans hlower hf_lo, lt_trans hf_hi hupper⟩
  exact ⟨h6, ⟨by linarith [h6.1], by linarith [h6.2]⟩⟩

end TwoPowerFourierAndTerrasCramerDuality

/-!
## §2. Opening the `k_min = 5` Prime Tier (`p = 89..127` → ALL `29/29` Primes `5 ≤ p ≤ 127`)
-/

section OpeningKMin5PrimeTier89To127

open scoped BigOperators
open SyracusePrimeModulusSpectralGapAndSingularity
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

private inductive BTree5
  | leaf (v : ℕ)
  | node (l r : BTree5)

private def btZero5 : ℕ → BTree5
  | 0 => BTree5.leaf 0
  | d + 1 =>
      let sub := btZero5 d
      BTree5.node sub sub

private def btAdd5 : ℕ → ℕ → ℕ → BTree5 → BTree5
  | 0, _, val, BTree5.leaf v => BTree5.leaf (Nat.add v val)
  | d + 1, idx, val, BTree5.node l r =>
      let half := Nat.pow 2 d
      if Nat.blt idx half then
        BTree5.node (btAdd5 d idx val l) r
      else
        BTree5.node l (btAdd5 d (Nat.sub idx half) val r)
  | _, _, _, t => t

private def btToListAux5 : BTree5 → List ℕ → List ℕ
  | BTree5.leaf v, acc => v :: acc
  | BTree5.node l r, acc => btToListAux5 l (btToListAux5 r acc)

private def syrRowLoopBT5 (p d inv2 : ℕ) : ℕ → ℕ → ℕ → BTree5 → BTree5
  | 0, _, _, acc => acc
  | r + 1, cur, pw, acc =>
      let nxt := Nat.mod (Nat.mul cur inv2) p
      let pw' := Nat.div pw 2
      syrRowLoopBT5 p d inv2 r nxt pw' (btAdd5 d nxt pw' acc)

private def syrRowUpper5 (p d L inv2 S D x : ℕ) : List ℕ :=
  let t := syrRowLoopBT5 p d inv2 L (Nat.mod (Nat.add (Nat.mul 3 x) 1) p) (Nat.pow 2 L) (btZero5 d)
  let raw := (btToListAux5 t []).take p
  let Dm1 := Nat.sub D 1
  raw.map (fun v => Nat.div (Nat.add (Nat.mul S v) Dm1) D)

private def syrMatUpper5 (p d L inv2 S D : ℕ) : List (List ℕ) :=
  (List.range p).map (fun x => syrRowUpper5 p d L inv2 S D x)

private def packFwdAux5 (B : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | a :: as, pw, acc => packFwdAux5 B as (Nat.mul pw B) (Nat.add acc (Nat.mul a pw))

private def packColsStep5 (B : ℕ) : List ℕ → List ℕ → List ℕ
  | [], [] => []
  | acc :: accs, x :: xs => Nat.add (Nat.mul acc B) x :: packColsStep5 B accs xs
  | _, _ => []

private def packCols5 (B : ℕ) : List (List ℕ) → List ℕ → List ℕ
  | [], accs => accs
  | row :: rows, accs => packCols5 B rows (packColsStep5 B accs row)

private def dotPack5 (B Bpow pA pB : ℕ) : ℕ :=
  Nat.mod (Nat.div (Nat.mul pA pB) Bpow) B

private def mulRowCeilPack5 (B Bpow S Sm1 pA : ℕ) : List ℕ → List ℕ
  | [] => []
  | pB :: bs =>
      let v := dotPack5 B Bpow pA pB
      Nat.div (Nat.add v Sm1) S :: mulRowCeilPack5 B Bpow S Sm1 pA bs

private def matMulCeilPack5 (B Bpow S : ℕ) (pBT : List ℕ) (LA : List (List ℕ)) : List (List ℕ) :=
  let Sm1 := Nat.sub S 1
  LA.map (fun rA => mulRowCeilPack5 B Bpow S Sm1 (packFwdAux5 B rA 1 0) pBT)

private def sumSqRowPack5 (B Bpow pA : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | pB :: rest, acc =>
      let v := dotPack5 B Bpow pA pB
      sumSqRowPack5 B Bpow pA rest (Nat.add acc (Nat.mul v v))

private def sumSqMatPack5 (B Bpow : ℕ) (pBT : List ℕ) : List (List ℕ) → ℕ → ℕ
  | [], acc => acc
  | rA :: rsA, acc =>
      sumSqMatPack5 B Bpow pBT rsA (sumSqRowPack5 B Bpow (packFwdAux5 B rA 1 0) pBT acc)

private def certK5Fast (p d L inv2 S B Bpow num den : ℕ) : Bool :=
  let D := Nat.sub (Nat.pow 2 L) 1
  let U1 := syrMatUpper5 p d L inv2 S D
  let pU1T := packCols5 B U1 (List.replicate p 0)
  let U2 := matMulCeilPack5 B Bpow S pU1T U1
  let U3 := matMulCeilPack5 B Bpow S pU1T U2
  let pU2T := packCols5 B U2 (List.replicate p 0)
  let tot5 := sumSqMatPack5 B Bpow pU2T U3 0
  let S4 := Nat.pow S 4
  Nat.blt (Nat.mul den tot5) (Nat.mul (Nat.add num den) S4)

private def btShape5 : ℕ → BTree5 → Prop
  | 0, BTree5.leaf _ => True
  | d + 1, BTree5.node l r => btShape5 d l ∧ btShape5 d r
  | _, _ => False

private def btGet5 : ℕ → ℕ → BTree5 → ℕ
  | 0, _, BTree5.leaf v => v
  | d + 1, idx, BTree5.node l r =>
      if idx < 2 ^ d then btGet5 d idx l else btGet5 d (idx - 2 ^ d) r
  | _, _, _ => 0

private theorem btZero5_spec (d : ℕ) :
    btShape5 d (btZero5 d) ∧ ∀ j : ℕ, btGet5 d j (btZero5 d) = 0 := by
  induction d with
  | zero => exact ⟨trivial, fun _ => rfl⟩
  | succ d ih =>
      refine ⟨⟨ih.1, ih.1⟩, fun j => ?_⟩
      dsimp only [btZero5, btGet5]
      split_ifs <;> exact ih.2 _

private theorem btAdd5_node (d idx val : ℕ) (l r : BTree5) :
    btAdd5 (d + 1) idx val (BTree5.node l r) =
      if idx < 2 ^ d then BTree5.node (btAdd5 d idx val l) r
      else BTree5.node l (btAdd5 d (idx - 2 ^ d) val r) := by
  dsimp only [btAdd5]
  by_cases h : idx < 2 ^ d
  · have hb : Nat.blt idx (Nat.pow 2 d) = true := Nat.blt_eq.mpr h
    simp only [hb, h, ↓reduceIte]
  · have hb : Nat.blt idx (Nat.pow 2 d) = false := Bool.eq_false_iff.mpr fun ht => h (Nat.blt_eq.mp ht)
    simp only [hb, h, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem btAdd5_spec (d idx val : ℕ) (t : BTree5)
    (ht : btShape5 d t) (hidx : idx < 2 ^ d) :
    btShape5 d (btAdd5 d idx val t) ∧
    ∀ j : ℕ, j < 2 ^ d → btGet5 d j (btAdd5 d idx val t) = btGet5 d j t + (if idx = j then val else 0) := by
  induction d generalizing idx t with
  | zero =>
      cases t with
      | leaf v =>
          refine ⟨trivial, fun j hj => ?_⟩
          have h1 : idx = 0 := by simpa using hidx
          have h2 : j = 0 := by simpa using hj
          subst h1; subst h2; rfl
      | node _ _ => exact False.elim ht
  | succ d ih =>
      cases t with
      | leaf _ => exact False.elim ht
      | node l r =>
          rcases ht with ⟨hl, hr⟩
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; ring
          rw [btAdd5_node]
          by_cases hlt : idx < 2 ^ d
          · simp only [hlt, ↓reduceIte]
            have ⟨hsl, hgl⟩ := ih idx l hl hlt
            refine ⟨⟨hsl, hr⟩, fun j hj => ?_⟩
            dsimp only [btGet5]
            by_cases hjlt : j < 2 ^ d
            · simp only [hjlt, ↓reduceIte]; exact hgl j hjlt
            · simp only [hjlt, ↓reduceIte, show idx ≠ j by omega, add_zero]
          · simp only [hlt, ↓reduceIte]
            have ⟨hsr, hgr⟩ := ih (idx - 2 ^ d) r hr (by omega)
            refine ⟨⟨hl, hsr⟩, fun j hj => ?_⟩
            dsimp only [btGet5]
            by_cases hjlt : j < 2 ^ d
            · simp only [hjlt, ↓reduceIte, show idx ≠ j by omega, add_zero]
            · simp only [hjlt, ↓reduceIte]
              have h := hgr (j - 2 ^ d) (by omega)
              have hiff : idx - 2 ^ d = j - 2 ^ d ↔ idx = j := by omega
              simpa [hiff] using h

private theorem btToListAux5_append (t : BTree5) (acc : List ℕ) :
    btToListAux5 t acc = btToListAux5 t [] ++ acc := by
  induction t generalizing acc with
  | leaf v => rfl
  | node l r ihl ihr =>
      dsimp only [btToListAux5]
      rw [ihl (btToListAux5 r acc), ihl (btToListAux5 r []), ihr acc, List.append_assoc]

private theorem btToListAux5_spec (d : ℕ) (t : BTree5) (ht : btShape5 d t) :
    (btToListAux5 t []).length = 2 ^ d ∧
    ∀ j : ℕ, j < 2 ^ d → (btToListAux5 t []).getD j 0 = btGet5 d j t := by
  induction d generalizing t with
  | zero =>
      cases t with
      | leaf v =>
          refine ⟨rfl, fun j hj => ?_⟩
          have : j = 0 := by simpa using hj
          subst this; rfl
      | node _ _ => exact False.elim ht
  | succ d ih =>
      cases t with
      | leaf _ => exact False.elim ht
      | node l r =>
          rcases ht with ⟨hl, hr⟩
          have ⟨hll, hgl⟩ := ih l hl
          have ⟨hlr, hgr⟩ := ih r hr
          have hcat : btToListAux5 (BTree5.node l r) [] = btToListAux5 l [] ++ btToListAux5 r [] := by
            dsimp only [btToListAux5]; exact btToListAux5_append l _
          rw [hcat]
          have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ']; ring
          refine ⟨by rw [List.length_append, hll, hlr, hpow], fun j hj => ?_⟩
          dsimp only [btGet5]
          by_cases hjlt : j < 2 ^ d
          · simp only [hjlt, ↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hll ▸ hjlt),
              ← List.getD_eq_getElem?_getD]
            exact hgl j hjlt
          · simp only [hjlt, ↓reduceIte]
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              hll, ← List.getD_eq_getElem?_getD]
            exact hgr (j - 2 ^ d) (by omega)

private theorem syrRowLoopBT5_spec {p d : ℕ} [NeZero p] (hpd : p ≤ 2 ^ d) (inv2 : ℕ)
    (hinv2 : (2 : ZMod p)⁻¹ = (inv2 : ZMod p))
    (z₀ : ZMod p) (cur₀ : ℕ) (hcur : (cur₀ : ZMod p) = z₀)
    (k : ℕ) (acc : BTree5) (hacc : btShape5 d acc) :
    btShape5 d (syrRowLoopBT5 p d inv2 k (cur₀ % p) (2 ^ k) acc) ∧
    ∀ j : ℕ, j < p →
      (btGet5 d j (syrRowLoopBT5 p d inv2 k (cur₀ % p) (2 ^ k) acc) : ℝ) =
        (btGet5 d j acc : ℝ) +
        ∑ v ∈ Finset.Icc 1 k,
          if z₀ * (2 : ZMod p)⁻¹ ^ v = (j : ZMod p) then ((2 ^ (k - v) : ℕ) : ℝ) else 0 := by
  induction k generalizing z₀ cur₀ acc with
  | zero =>
      refine ⟨hacc, fun j _ => ?_⟩
      have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [hemp, Finset.sum_empty, add_zero]; rfl
  | succ k ih =>
      dsimp only [syrRowLoopBT5]
      let nxt := Nat.mod (Nat.mul (cur₀ % p) inv2) p
      have hpw : Nat.div (2 ^ (k + 1)) 2 = 2 ^ k := by
        change 2 ^ (k + 1) / 2 = 2 ^ k
        rw [pow_succ', Nat.mul_div_right _ (by decide : 0 < 2)]
      have hnxt_lt : nxt < p := Nat.mod_lt _ (NeZero.pos p)
      have ⟨hacc', hget'⟩ := btAdd5_spec d nxt (2 ^ k) acc hacc (lt_of_lt_of_le hnxt_lt hpd)
      have hcast_nxt : (nxt : ZMod p) = z₀ * (2 : ZMod p)⁻¹ := by
        dsimp only [nxt]
        change ((cur₀ % p * inv2) % p : ZMod p) = _
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hcur, ← hinv2]
      have hrec := ih (z₀ * (2 : ZMod p)⁻¹) nxt hcast_nxt (btAdd5 d nxt (2 ^ k) acc) hacc'
      rw [Nat.mod_eq_of_lt hnxt_lt] at hrec
      rw [hpw]
      refine ⟨hrec.1, fun j hj => ?_⟩
      rw [hrec.2 j hj, hget' j (lt_of_lt_of_le hj hpd), Nat.cast_add]
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hcond1 : nxt = j ↔ z₀ * (2 : ZMod p)⁻¹ ^ 1 = (j : ZMod p) := by
        rw [pow_one]
        constructor
        · intro h; have hz := congrArg (fun n : ℕ => (n : ZMod p)) h; rwa [hcast_nxt] at hz
        · intro hz; rw [← hcast_nxt] at hz
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt hnxt_lt, ZMod.val_natCast_of_lt hj] at hv
          exact hv
      have hterm1 : ((if nxt = j then 2 ^ k else 0 : ℕ) : ℝ) =
          if z₀ * (2 : ZMod p)⁻¹ ^ 1 = (j : ZMod p) then ((2 ^ (k + 1 - 1) : ℕ) : ℝ) else 0 := by
        by_cases hc : z₀ * (2 : ZMod p)⁻¹ ^ 1 = (j : ZMod p)
        · simp only [hcond1.mpr hc, hc, ↓reduceIte, Nat.add_sub_cancel]
        · have hne : nxt ≠ j := fun h => hc (hcond1.mp h)
          simp only [hne, hc, ↓reduceIte, Nat.cast_zero]
      have htail :
          ∑ v ∈ Finset.Icc 2 (k + 1),
            (if z₀ * (2 : ZMod p)⁻¹ ^ v = (j : ZMod p) then ((2 ^ (k + 1 - v) : ℕ) : ℝ) else 0) =
          ∑ v ∈ Finset.Icc 1 k,
            (if (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ v = (j : ZMod p) then
              ((2 ^ (k - v) : ℕ) : ℝ) else 0) := by
        refine Finset.sum_bij (fun v _ => v - 1) ?_ ?_ ?_ ?_
        · intro v hv; simp only [Finset.mem_Icc] at hv ⊢; omega
        · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Icc] at hv₁ hv₂; omega
        · intro v hv; simp only [Finset.mem_Icc] at hv
          exact ⟨v + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro v hv; simp only [Finset.mem_Icc] at hv
          have hpowv : z₀ * (2 : ZMod p)⁻¹ ^ v = (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ (v - 1) := by
            conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
            ring
          rw [hpowv, show k + 1 - v = k - (v - 1) by omega]
      rw [hterm1, ← htail]; ring

private def finEquivZMod5 (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := by simp only [Fin.ext_iff, ZMod.val_natCast]; exact Nat.mod_eq_of_lt i.isLt
  right_inv z := ZMod.natCast_zmod_val z

private theorem getD_map_range5 {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem packFwdAux5_eq {p : ℕ} {l : List ℕ} (hl : l.length = p) (B pw acc : ℕ) :
    packFwdAux5 B l pw acc = acc + pw * ∑ i : Fin p, l.getD i.val 0 * B ^ i.val := by
  induction p generalizing l pw acc with
  | zero =>
      have h0 : l = [] := List.length_eq_zero_iff.mp hl
      subst h0; simp [packFwdAux5]
  | succ p ih =>
      cases l with
      | nil => simp at hl
      | cons a as =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          rw [Fin.sum_univ_succ]
          dsimp only [packFwdAux5]
          rw [ih hl]
          simp only [List.getD_cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, List.getD_cons_succ]
          have hpow : ∀ i : Fin p, as.getD i.val 0 * B ^ (i.val + 1) = B * (as.getD i.val 0 * B ^ i.val) := by
            intro i; rw [pow_succ']; ring
          simp_rw [hpow, ← Finset.mul_sum]
          change acc + a * pw + pw * B * _ = acc + pw * (a + B * _)
          ring

private theorem packColsStep5_spec (B : ℕ) :
    ∀ (accs row : List ℕ), accs.length = row.length →
      (packColsStep5 B accs row).length = accs.length ∧
      ∀ j : ℕ, j < accs.length →
        (packColsStep5 B accs row).getD j 0 = accs.getD j 0 * B + row.getD j 0 := by
  intro accs
  induction accs with
  | nil =>
      intro row h
      cases row with
      | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
      | cons _ _ => simp at h
  | cons a as ih =>
      intro row h
      cases row with
      | nil => simp at h
      | cons x xs =>
          simp only [List.length_cons, Nat.succ.injEq] at h
          have ⟨hlen, hget⟩ := ih xs h
          refine ⟨by simp [packColsStep5, hlen], fun j hj => ?_⟩
          cases j with
          | zero => rfl
          | succ j =>
              simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
              simpa [packColsStep5] using hget j hj

private theorem packCols5_spec (B p : ℕ) :
    ∀ (M : List (List ℕ)) (accs : List ℕ),
      accs.length = p →
      (∀ r ∈ M, r.length = p) →
      (packCols5 B M accs).length = p ∧
      ∀ j : Fin p,
        (packCols5 B M accs).getD j.val 0 =
          accs.getD j.val 0 * B ^ M.length +
          ∑ i : Fin M.length, (M.getD i.val []).getD j.val 0 * B ^ (M.length - 1 - i.val) := by
  intro M
  induction M with
  | nil =>
      intro accs ha _
      refine ⟨ha, fun j => by simp [packCols5]⟩
  | cons row rows ih =>
      intro accs ha hrows
      have hrow_len : row.length = p := hrows row List.mem_cons_self
      have ⟨hstep_len, hstep_get⟩ := packColsStep5_spec B accs row (ha.trans hrow_len.symm)
      have ⟨hlen, hget⟩ := ih (packColsStep5 B accs row) (hstep_len.trans ha)
        (fun r hr => hrows r (List.mem_cons_of_mem _ hr))
      refine ⟨hlen, fun j => ?_⟩
      dsimp only [packCols5]
      rw [hget j, hstep_get j.val (ha ▸ j.isLt)]
      conv_rhs => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      simp only [List.getD_cons_zero, Fin.val_zero, Nat.sub_zero, Fin.val_succ, List.getD_cons_succ]
      have hmul : (accs.getD j.val 0 * B + row.getD j.val 0) * B ^ rows.length =
          accs.getD j.val 0 * B ^ (rows.length + 1) + row.getD j.val 0 * B ^ rows.length := by
        rw [pow_succ']; ring
      rw [hmul, Nat.add_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2; omega

private theorem dotPack5_eq_sum {p B : ℕ} (hp : 1 ≤ p) (hB : 0 < B)
    (a b : Fin p → ℕ) (hbound : (∑ i : Fin p, a i) * (∑ j : Fin p, b j) < B) :
    dotPack5 B (B ^ (p - 1))
      (∑ i : Fin p, a i * B ^ i.val)
      (∑ j : Fin p, b j * B ^ (p - 1 - j.val)) =
      ∑ k : Fin p, a k * b k := by
  have hprod :
      (∑ i : Fin p, a i * B ^ i.val) * (∑ j : Fin p, b j * B ^ (p - 1 - j.val)) =
      ∑ ij : Fin p × Fin p, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [pow_add]; ring
  let sLt := (Finset.univ : Finset (Fin p × Fin p)).filter (fun ij => ij.1.val < ij.2.val)
  let sGe := (Finset.univ : Finset (Fin p × Fin p)).filter (fun ij => ¬ ij.1.val < ij.2.val)
  let sEq := sGe.filter (fun ij => ij.1.val = ij.2.val)
  let sGt := sGe.filter (fun ij => ij.1.val ≠ ij.2.val)
  let L := ∑ ij ∈ sLt, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))
  let M := ∑ k : Fin p, a k * b k
  let H := ∑ ij ∈ sGt, a ij.1 * b ij.2 * B ^ (ij.1.val - ij.2.val - 1)
  have hpart1 :
      (∑ ij : Fin p × Fin p, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) =
      L + ∑ ij ∈ sGe, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val)) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hpart2 :
      (∑ ij ∈ sGe, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) =
      (∑ ij ∈ sEq, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) +
      (∑ ij ∈ sGt, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) :=
    (Finset.sum_filter_add_sum_filter_not sGe (fun ij => ij.1.val = ij.2.val) _).symm
  have hEq :
      (∑ ij ∈ sEq, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) = M * B ^ (p - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ij₁ h1 ij₂ h2 heq
      have h1e := (Finset.mem_filter.mp h1).2
      have h2e := (Finset.mem_filter.mp h2).2
      exact Prod.ext heq (Fin.ext (by omega))
    · intro k _; exact ⟨(k, k), by simp [sEq, sGe], rfl⟩
    · intro ij hij
      have heq := (Finset.mem_filter.mp hij).2
      have hsub : ij.1.val + (p - 1 - ij.2.val) = p - 1 := by have := ij.2.isLt; omega
      rw [hsub, Fin.ext heq.symm]
  have hGt :
      (∑ ij ∈ sGt, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val))) = (H * B) * B ^ (p - 1) := by
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have hge : ¬ ij.1.val < ij.2.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hij).1).2
    have hne : ij.1.val ≠ ij.2.val := (Finset.mem_filter.mp hij).2
    have hexp : ij.1.val + (p - 1 - ij.2.val) = (ij.1.val - ij.2.val - 1) + 1 + (p - 1) := by
      have := ij.2.isLt; omega
    rw [hexp, pow_add, pow_add, pow_one]; ring
  have hsum_all : (∑ ij : Fin p × Fin p, a ij.1 * b ij.2) = (∑ i : Fin p, a i) * (∑ j : Fin p, b j) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  have hM_lt : M < B := by
    have hle : M ≤ ∑ ij : Fin p × Fin p, a ij.1 * b ij.2 := by
      have heq_m : M = ∑ ij ∈ sEq, a ij.1 * b ij.2 := by
        symm
        refine Finset.sum_bij (fun ij _ => ij.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ij₁ h1 ij₂ h2 heq
          have h1e := (Finset.mem_filter.mp h1).2
          have h2e := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (Fin.ext (by omega))
        · intro k _; exact ⟨(k, k), by simp [sEq, sGe], rfl⟩
        · intro ij hij; rw [Fin.ext (Finset.mem_filter.mp hij).2.symm]
      rw [heq_m]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact lt_of_le_of_lt (le_trans hle (le_of_eq hsum_all)) hbound
  have hL_lt : L < B ^ (p - 1) := by
    by_cases hp1 : p = 1
    · subst hp1
      have hemp : sLt = ∅ := by
        ext ⟨i, j⟩; simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        have := i.isLt; have := j.isLt; omega
      simp [L, hemp]
    · have hterm : ∀ ij ∈ sLt, a ij.1 * b ij.2 * B ^ (ij.1.val + (p - 1 - ij.2.val)) ≤
          a ij.1 * b ij.2 * B ^ (p - 2) := by
        intro ij hij
        have hlt : ij.1.val < ij.2.val := (Finset.mem_filter.mp hij).2
        have hle_exp : ij.1.val + (p - 1 - ij.2.val) ≤ p - 2 := by have := ij.2.isLt; omega
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB hle_exp)
      have hL_le : L ≤ (∑ ij ∈ sLt, a ij.1 * b ij.2) * B ^ (p - 2) := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      have hsub_le : (∑ ij ∈ sLt, a ij.1 * b ij.2) ≤ (∑ i : Fin p, a i) * (∑ j : Fin p, b j) := by
        rw [← hsum_all]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      calc L ≤ (∑ ij ∈ sLt, a ij.1 * b ij.2) * B ^ (p - 2) := hL_le
        _ ≤ ((∑ i : Fin p, a i) * (∑ j : Fin p, b j)) * B ^ (p - 2) := Nat.mul_le_mul_right _ hsub_le
        _ < B * B ^ (p - 2) := Nat.mul_lt_mul_of_pos_right hbound (pow_pos hB _)
        _ = B ^ (p - 1) := by rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
  have hdecomp :
      (∑ i : Fin p, a i * B ^ i.val) * (∑ j : Fin p, b j * B ^ (p - 1 - j.val)) =
      L + B ^ (p - 1) * (M + B * H) := by
    rw [hprod, hpart1, hpart2, hEq, hGt]; ring
  dsimp only [dotPack5]
  change ((∑ i : Fin p, a i * B ^ i.val) * (∑ j : Fin p, b j * B ^ (p - 1 - j.val)) / B ^ (p - 1)) % B = M
  rw [hdecomp, Nat.add_mul_div_left _ _ (pow_pos hB _), Nat.div_eq_of_lt hL_lt, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hM_lt]

private theorem nat_ceil_div_bounds {a d : ℕ} (hd : 0 < d) :
    a ≤ ((a + (d - 1)) / d) * d ∧ ((a + (d - 1)) / d) * d ≤ a + d := by
  have hdm := Nat.div_add_mod (a + (d - 1)) d
  have hlt := Nat.mod_lt (a + (d - 1)) hd
  rw [Nat.mul_comm]
  constructor <;> omega

private theorem mulRowCeilPack5_spec (B Bpow S Sm1 pA : ℕ) :
    ∀ (pBT : List ℕ),
      (mulRowCeilPack5 B Bpow S Sm1 pA pBT).length = pBT.length ∧
      ∀ j : ℕ, j < pBT.length →
        (mulRowCeilPack5 B Bpow S Sm1 pA pBT).getD j 0 =
          (dotPack5 B Bpow pA (pBT.getD j 0) + Sm1) / S := by
  intro pBT
  induction pBT with
  | nil => exact ⟨rfl, fun j hj => by simp at hj⟩
  | cons pB bs ih =>
      refine ⟨by simp [mulRowCeilPack5, ih.1], fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
          simpa [mulRowCeilPack5] using ih.2 j hj

private theorem sumSqRowPack5_eq (B Bpow pA : ℕ) :
    ∀ (pBT : List ℕ) (acc : ℕ),
      sumSqRowPack5 B Bpow pA pBT acc =
        acc + ∑ y : Fin pBT.length, (dotPack5 B Bpow pA (pBT.getD y.val 0)) ^ 2 := by
  intro pBT
  induction pBT with
  | nil => intro acc; simp [sumSqRowPack5]
  | cons pB rest ih =>
      intro acc
      conv_rhs => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      dsimp only [sumSqRowPack5]
      rw [ih]
      simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
      change acc + dotPack5 B Bpow pA pB * dotPack5 B Bpow pA pB + _ = _
      ring

private theorem sumSqMatPack5_eq (B Bpow : ℕ) (pBT : List ℕ) :
    ∀ (LA : List (List ℕ)) (acc : ℕ),
      sumSqMatPack5 B Bpow pBT LA acc =
        acc + ∑ x : Fin LA.length, ∑ y : Fin pBT.length,
          (dotPack5 B Bpow (packFwdAux5 B (LA.getD x.val []) 1 0) (pBT.getD y.val 0)) ^ 2 := by
  intro LA
  induction LA with
  | nil => intro acc; simp [sumSqMatPack5]
  | cons rA rsA ih =>
      intro acc
      conv_rhs => dsimp only [List.length_cons]; rw [Fin.sum_univ_succ]
      dsimp only [sumSqMatPack5]
      rw [ih, sumSqRowPack5_eq]
      simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ]
      ring

private def MatUpperEnv5 {p : ℕ} [NeZero p] (A : Matrix (ZMod p) (ZMod p) ℝ)
    (U : List (List ℕ)) (S : ℕ) : Prop :=
  U.length = p ∧ (∀ r ∈ U, r.length = p) ∧
  ∀ x y : Fin p, 0 ≤ A (x.val : ZMod p) (y.val : ZMod p) ∧
    A (x.val : ZMod p) (y.val : ZMod p) ≤ ((U.getD x.val []).getD y.val 0 : ℝ) / (S : ℝ)

private theorem syrRowUpper5_eq (p d L inv2 S D x : ℕ) :
    syrRowUpper5 p d L inv2 S D x =
      ((btToListAux5 (syrRowLoopBT5 p d inv2 L ((3 * x + 1) % p) (2 ^ L) (btZero5 d)) []).take p).map
        (fun v => (S * v + (D - 1)) / D) := rfl

private theorem syrMatUpper5_spec {p d L inv2 S : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hpd : p ≤ 2 ^ d) (hL : 0 < L) (hinv2 : (2 * inv2) % p = 1)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p) (hS : 0 < S) :
    let D := 2 ^ L - 1
    let U1 := syrMatUpper5 p d L inv2 S D
    MatUpperEnv5 (syrModMatR p 3 L) U1 S ∧
    (∀ x : Fin p, (∑ y : Fin p, (U1.getD x.val []).getD y.val 0) ≤ S + p) ∧
    (∀ y : Fin p, (∑ x : Fin p, (U1.getD x.val []).getD y.val 0) ≤ S + p) := by
  have hp1 : 1 ≤ p := by omega
  have hDpos : 0 < 2 ^ L - 1 := by
    have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    omega
  have hDRpos : (0 : ℝ) < ((2 ^ L - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hDpos
  have hSRpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hinv_z : (2 : ZMod p)⁻¹ = (inv2 : ZMod p) := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : ((2 * inv2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (2 * inv2) p, hinv2]
    simpa using hmul
  have hDS := syrModMatR_doublyStochastic (p := p) (L := L) hp5 hL hc3 hc2
  -- Entrywise relation between syrModMatR and raw BT counts
  let rawT : Fin p → BTree5 := fun x =>
    syrRowLoopBT5 p d inv2 L ((3 * x.val + 1) % p) (2 ^ L) (btZero5 d)
  have hraw : ∀ x y : Fin p,
      syrModMatR p 3 L (x.val : ZMod p) (y.val : ZMod p) =
        ((btGet5 d y.val (rawT x) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
    intro x y
    have hloop := syrRowLoopBT5_spec (p := p) hpd inv2 hinv_z
      (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1)
      (3 * x.val + 1) (by push_cast; rfl) L (btZero5 d) (btZero5_spec d).1
    have hget := hloop.2 y.val y.isLt
    rw [(btZero5_spec d).2 y.val, Nat.cast_zero, zero_add] at hget
    dsimp only [syrModMatR, Matrix.of_apply, rawT]
    have hterm :
        (∑ v ∈ Finset.Icc 1 L,
          if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
        (∑ v ∈ Finset.Icc 1 L,
          if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
            ((2 ^ (L - v) : ℕ) : ℝ) else 0) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [hterm, ← hget]
  have hshape : ∀ x : Fin p, btShape5 d (rawT x) := fun x =>
    (syrRowLoopBT5_spec (p := p) hpd inv2 hinv_z
      (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1)
      (3 * x.val + 1) (by push_cast; rfl) L (btZero5 d) (btZero5_spec d).1).1
  have hrow_len : ∀ x : ℕ, (syrRowUpper5 p d L inv2 S (2 ^ L - 1) x).length = p := by
    intro x
    rw [syrRowUpper5_eq, List.length_map, List.length_take]
    have hsh : btShape5 d (syrRowLoopBT5 p d inv2 L ((3 * x + 1) % p) (2 ^ L) (btZero5 d)) :=
      (syrRowLoopBT5_spec (p := p) hpd inv2 hinv_z
        (((3 : ℕ) : ZMod p) * (x : ZMod p) + 1)
        (3 * x + 1) (by push_cast; rfl) L (btZero5 d) (btZero5_spec d).1).1
    have hlen := (btToListAux5_spec d _ hsh).1
    rw [hlen]; exact Nat.min_eq_left hpd
  have hU1_len : (syrMatUpper5 p d L inv2 S (2 ^ L - 1)).length = p := by
    simp [syrMatUpper5]
  have hU1_rows : ∀ r ∈ syrMatUpper5 p d L inv2 S (2 ^ L - 1), r.length = p := by
    intro r hr
    simp only [syrMatUpper5, List.mem_map, List.mem_range] at hr
    rcases hr with ⟨x, _, rfl⟩
    exact hrow_len x
  have hU1_entry : ∀ x y : Fin p,
      ((syrMatUpper5 p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0 =
        (S * btGet5 d y.val (rawT x) + (2 ^ L - 1 - 1)) / (2 ^ L - 1) := by
    intro x y
    dsimp only [syrMatUpper5]
    rw [getD_map_range5 _ p x.val [] x.isLt, syrRowUpper5_eq]
    have hlist := btToListAux5_spec d (rawT x) (hshape x)
    have hlt_take : y.val < ((btToListAux5 (rawT x) []).take p).length := by
      rw [List.length_take, hlist.1, Nat.min_eq_left hpd]; exact y.isLt
    change ((((btToListAux5 (rawT x) []).take p).map
        (fun v => (S * v + (2 ^ L - 1 - 1)) / (2 ^ L - 1))).getD y.val 0) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt_take,
      Option.map_some, Option.getD_some]
    have hget_take : ((btToListAux5 (rawT x) []).take p)[y.val]'hlt_take =
        (btToListAux5 (rawT x) []).getD y.val 0 := by
      rw [List.getElem_take, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (hlist.1 ▸ lt_of_lt_of_le y.isLt hpd), Option.getD_some]
    rw [hget_take, hlist.2 y.val (lt_of_lt_of_le y.isLt hpd)]
  have hEnv : MatUpperEnv5 (syrModMatR p 3 L) (syrMatUpper5 p d L inv2 S (2 ^ L - 1)) S := by
    refine ⟨hU1_len, hU1_rows, fun x y => ⟨hDS.2 _ _, ?_⟩⟩
    rw [hraw x y, hU1_entry x y, div_le_div_iff₀ hDRpos hSRpos]
    have hceil := (nat_ceil_div_bounds (a := S * btGet5 d y.val (rawT x)) hDpos).1
    have hceilR : ((S : ℝ) * (btGet5 d y.val (rawT x) : ℝ)) ≤
        (((S * btGet5 d y.val (rawT x) + (2 ^ L - 1 - 1)) / (2 ^ L - 1) : ℕ) : ℝ) * ((2 ^ L - 1 : ℕ) : ℝ) := by
      exact_mod_cast hceil
    linarith
  have hRowSum : ∀ x : Fin p,
      (∑ y : Fin p, ((syrMatUpper5 p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0) ≤ S + p := by
    intro x
    have hsum1 : ∑ y : Fin p, syrModMatR p 3 L (x.val : ZMod p) (y.val : ZMod p) = 1 :=
      (Fintype.sum_equiv (finEquivZMod5 p) _ _ (fun _ => rfl)).trans (hDS.1.1 (x.val : ZMod p))
    have hsum_raw : ∑ y : Fin p, btGet5 d y.val (rawT x) = 2 ^ L - 1 := by
      simp_rw [hraw x _, ← Finset.sum_div] at hsum1
      rw [div_eq_one_iff_eq hDRpos.ne'] at hsum1
      exact_mod_cast hsum1
    have hmul_le :
        (∑ y : Fin p, ((syrMatUpper5 p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0) * (2 ^ L - 1) ≤
        (S + p) * (2 ^ L - 1) := by
      rw [Finset.sum_mul]
      calc ∑ y : Fin p, ((syrMatUpper5 p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0 * (2 ^ L - 1)
          ≤ ∑ y : Fin p, (S * btGet5 d y.val (rawT x) + (2 ^ L - 1)) := by
            refine Finset.sum_le_sum fun y _ => ?_
            rw [hU1_entry x y]
            exact (nat_ceil_div_bounds hDpos).2
        _ = S * (∑ y : Fin p, btGet5 d y.val (rawT x)) + p * (2 ^ L - 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ = (S + p) * (2 ^ L - 1) := by rw [hsum_raw]; ring
    exact Nat.le_of_mul_le_mul_right hmul_le hDpos
  have hColSum : ∀ y : Fin p,
      (∑ x : Fin p, ((syrMatUpper5 p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0) ≤ S + p := by
    intro y
    have hsum1 : ∑ x : Fin p, syrModMatR p 3 L (x.val : ZMod p) (y.val : ZMod p) = 1 :=
      (Fintype.sum_equiv (finEquivZMod5 p) _ _ (fun _ => rfl)).trans (hDS.1.2 (y.val : ZMod p))
    have hsum_raw : ∑ x : Fin p, btGet5 d y.val (rawT x) = 2 ^ L - 1 := by
      simp_rw [hraw _ y, ← Finset.sum_div] at hsum1
      rw [div_eq_one_iff_eq hDRpos.ne'] at hsum1
      exact_mod_cast hsum1
    have hmul_le :
        (∑ x : Fin p, ((syrMatUpper5 p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0) * (2 ^ L - 1) ≤
        (S + p) * (2 ^ L - 1) := by
      rw [Finset.sum_mul]
      calc ∑ x : Fin p, ((syrMatUpper5 p d L inv2 S (2 ^ L - 1)).getD x.val []).getD y.val 0 * (2 ^ L - 1)
          ≤ ∑ x : Fin p, (S * btGet5 d y.val (rawT x) + (2 ^ L - 1)) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [hU1_entry x y]
            exact (nat_ceil_div_bounds hDpos).2
        _ = S * (∑ x : Fin p, btGet5 d y.val (rawT x)) + p * (2 ^ L - 1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
        _ = (S + p) * (2 ^ L - 1) := by rw [hsum_raw]; ring
    exact Nat.le_of_mul_le_mul_right hmul_le hDpos
  exact ⟨hEnv, hRowSum, hColSum⟩

private theorem matMulCeilPack5_spec {p B S RA CB CA RB : ℕ} [NeZero p]
    {A Bmat : Matrix (ZMod p) (ZMod p) ℝ} {LA LB : List (List ℕ)}
    (hp : 1 ≤ p) (hBpos : 0 < B) (hSpos : 0 < S) (hProdLt : RA * CB < B)
    (hA : MatUpperEnv5 A LA S) (hB : MatUpperEnv5 Bmat LB S)
    (hRA : ∀ x : Fin p, (∑ k : Fin p, (LA.getD x.val []).getD k.val 0) ≤ RA)
    (hCB : ∀ y : Fin p, (∑ k : Fin p, (LB.getD k.val []).getD y.val 0) ≤ CB)
    (hCA : ∀ k : Fin p, (∑ x : Fin p, (LA.getD x.val []).getD k.val 0) ≤ CA)
    (hRB : ∀ k : Fin p, (∑ y : Fin p, (LB.getD k.val []).getD y.val 0) ≤ RB) :
    let pBT := packCols5 B LB (List.replicate p 0)
    let LC := matMulCeilPack5 B (B ^ (p - 1)) S pBT LA
    MatUpperEnv5 (A * Bmat) LC S ∧
    (∀ x : Fin p, (∑ y : Fin p, (LC.getD x.val []).getD y.val 0) * S ≤ RA * RB + p * S) ∧
    (∀ y : Fin p, (∑ x : Fin p, (LC.getD x.val []).getD y.val 0) * S ≤ CA * CB + p * S) := by
  have ⟨hLA_len, hLA_rows, hA_ent⟩ := hA
  have ⟨hLB_len, hLB_rows, hB_ent⟩ := hB
  have hSRpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
  have hLA_row_len : ∀ x : Fin p, (LA.getD x.val []).length = p := fun x => by
    have hx : x.val < LA.length := hLA_len ▸ x.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact hLA_rows (LA[x.val]) (List.getElem_mem hx)
  have ⟨hpBT_len, hpBT_get⟩ := packCols5_spec B p LB (List.replicate p 0) (List.length_replicate) hLB_rows
  have hpBT_eq : ∀ y : Fin p,
      (packCols5 B LB (List.replicate p 0)).getD y.val 0 =
        ∑ k : Fin p, (LB.getD k.val []).getD y.val 0 * B ^ (p - 1 - k.val) := by
    intro y
    have h := hpBT_get y
    have hrep0 : (List.replicate p 0).getD y.val 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, y.isLt]
    rw [hrep0, zero_mul, zero_add] at h
    rw [h]
    exact Fintype.sum_equiv (finCongr hLB_len) _ _ fun k => by
      simp [finCongr, hLB_len]
  let pBT := packCols5 B LB (List.replicate p 0)
  let LC := matMulCeilPack5 B (B ^ (p - 1)) S pBT LA
  have hLC_len : LC.length = p := by simp [LC, matMulCeilPack5, hLA_len]
  have hLC_rows : ∀ r ∈ LC, r.length = p := by
    intro r hr
    simp only [LC, matMulCeilPack5, List.mem_map] at hr
    rcases hr with ⟨rA, _, rfl⟩
    exact (mulRowCeilPack5_spec _ _ _ _ _ pBT).1.trans hpBT_len
  have hdot_exact : ∀ x y : Fin p,
      dotPack5 B (B ^ (p - 1)) (packFwdAux5 B (LA.getD x.val []) 1 0) (pBT.getD y.val 0) =
        ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 := by
    intro x y
    rw [packFwdAux5_eq (hLA_row_len x) B 1 0, zero_add, one_mul, hpBT_eq y]
    have hbd : (∑ k : Fin p, (LA.getD x.val []).getD k.val 0) *
        (∑ k : Fin p, (LB.getD k.val []).getD y.val 0) < B :=
      lt_of_le_of_lt (Nat.mul_le_mul (hRA x) (hCB y)) hProdLt
    exact dotPack5_eq_sum hp hBpos _ _ hbd
  have hLC_entry : ∀ x y : Fin p,
      (LC.getD x.val []).getD y.val 0 =
        ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) + (S - 1)) / S := by
    intro x y
    have hx : x.val < LA.length := hLA_len ▸ x.isLt
    have hrow_eq : LC.getD x.val [] =
        mulRowCeilPack5 B (B ^ (p - 1)) S (S - 1) (packFwdAux5 B (LA.getD x.val []) 1 0) pBT := by
      dsimp only [LC, matMulCeilPack5]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hx,
        Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx,
        Option.getD_some]
      rfl
    have hy : y.val < pBT.length := by rw [show pBT.length = p from hpBT_len]; exact y.isLt
    rw [hrow_eq, (mulRowCeilPack5_spec _ _ _ _ _ pBT).2 y.val hy, hdot_exact x y]
  have hEnv : MatUpperEnv5 (A * Bmat) LC S := by
    refine ⟨hLC_len, hLC_rows, fun x y => ?_⟩
    rw [Matrix.mul_apply]
    have hsum_z :
        ∑ k : ZMod p, A (x.val : ZMod p) k * Bmat k (y.val : ZMod p) =
          ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p) :=
      (Fintype.sum_equiv (finEquivZMod5 p) _ _ fun _ => rfl).symm
    rw [hsum_z]
    refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (hA_ent x k).1 (hB_ent k y).1, ?_⟩
    have hstep :
        ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p) ≤
        ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
      calc ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * Bmat (k.val : ZMod p) (y.val : ZMod p)
          ≤ ∑ k : Fin p, (((LA.getD x.val []).getD k.val 0 : ℝ) / (S : ℝ)) *
              (((LB.getD k.val []).getD y.val 0 : ℝ) / (S : ℝ)) :=
            Finset.sum_le_sum fun k _ =>
              mul_le_mul (hA_ent x k).2 (hB_ent k y).2 (hB_ent k y).1 (by positivity)
        _ = ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) / ((S : ℝ) * (S : ℝ)) := by
            simp_rw [div_mul_div_comm, ← Finset.sum_div]; push_cast; rfl
    have hceil := (nat_ceil_div_bounds
      (a := ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) hSpos).1
    have hceilR :
        ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) ≤
        ((LC.getD x.val []).getD y.val 0 : ℝ) * (S : ℝ) := by
      rw [hLC_entry x y]; exact_mod_cast hceil
    have hstep2 :
        ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 : ℕ) : ℝ) / ((S : ℝ) * (S : ℝ)) ≤
        ((LC.getD x.val []).getD y.val 0 : ℝ) / (S : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hSRpos hSRpos) hSRpos]
      nlinarith
    exact hstep.trans hstep2
  have hRowLe : ∀ x : Fin p, (∑ y : Fin p, (LC.getD x.val []).getD y.val 0) * S ≤ RA * RB + p * S := by
    intro x
    rw [Finset.sum_mul]
    calc ∑ y : Fin p, (LC.getD x.val []).getD y.val 0 * S
        ≤ ∑ y : Fin p, ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) + S) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [hLC_entry x y]; exact (nat_ceil_div_bounds hSpos).2
      _ = (∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * ∑ y : Fin p, (LB.getD k.val []).getD y.val 0) + p * S := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ ≤ (∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * RB) + p * S := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hRB k)) _
      _ = (∑ k : Fin p, (LA.getD x.val []).getD k.val 0) * RB + p * S := by rw [Finset.sum_mul]
      _ ≤ RA * RB + p * S := Nat.add_le_add_right (Nat.mul_le_mul_right _ (hRA x)) _
  have hColLe : ∀ y : Fin p, (∑ x : Fin p, (LC.getD x.val []).getD y.val 0) * S ≤ CA * CB + p * S := by
    intro y
    rw [Finset.sum_mul]
    calc ∑ x : Fin p, (LC.getD x.val []).getD y.val 0 * S
        ≤ ∑ x : Fin p, ((∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0) + S) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hLC_entry x y]; exact (nat_ceil_div_bounds hSpos).2
      _ = (∑ k : Fin p, (∑ x : Fin p, (LA.getD x.val []).getD k.val 0) * (LB.getD k.val []).getD y.val 0) + p * S := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ k : Fin p, CA * (LB.getD k.val []).getD y.val 0) + p * S := by
          refine Nat.add_le_add_right (Finset.sum_le_sum fun k _ => Nat.mul_le_mul_right _ (hCA k)) _
      _ = CA * (∑ k : Fin p, (LB.getD k.val []).getD y.val 0) + p * S := by rw [← Finset.mul_sum]
      _ ≤ CA * CB + p * S := Nat.add_le_add_right (Nat.mul_le_mul_left _ (hCB y)) _
  exact ⟨hEnv, hRowLe, hColLe⟩

private theorem trace_gramMat_syrCenteredR_pow5_lt_of_cert
    {p d L inv2 S B num den : ℕ} [Fact p.Prime]
    (hp5 : 5 ≤ p) (hpd : p ≤ 2 ^ d) (hL : 0 < L) (hinv2 : (2 * inv2) % p = 1)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p)
    (hS : 0 < S) (hQuad : (3 * p + 1) * p ≤ S)
    (hB : (S + 5 * p + 2) * (S + 3 * p + 1) < B) (hden : 0 < den)
    (hcert : certK5Fast p d L inv2 S B (B ^ (p - 1)) num den = true) :
    (gramMat (syrCenteredR p 3 L ^ 5)).trace < (num : ℝ) / (den : ℝ) := by
  have hp1 : 1 ≤ p := by omega
  have hBpos : 0 < B := by omega
  have hSRpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hU1 := syrMatUpper5_spec (p := p) (d := d) (L := L) (inv2 := inv2) (S := S)
    hp5 hpd hL hinv2 hc3 hc2 hS
  set D := 2 ^ L - 1
  set U1 := syrMatUpper5 p d L inv2 S D
  set pU1T := packCols5 B U1 (List.replicate p 0)
  set U2 := matMulCeilPack5 B (B ^ (p - 1)) S pU1T U1
  set U3 := matMulCeilPack5 B (B ^ (p - 1)) S pU1T U2
  set pU2T := packCols5 B U2 (List.replicate p 0)
  set tot5 := sumSqMatPack5 B (B ^ (p - 1)) pU2T U3 0
  have hB1 : (S + p) * (S + p) < B := by nlinarith
  have hU2_spec := matMulCeilPack5_spec hp1 hBpos hS hB1 hU1.1 hU1.1 hU1.2.1 hU1.2.2 hU1.2.2 hU1.2.1
  have hU2_R : ∀ x : Fin p, (∑ y : Fin p, (U2.getD x.val []).getD y.val 0) ≤ S + 3 * p + 1 := fun x => by
    have h := hU2_spec.2.1 x
    have hle : (S + p) * (S + p) + p * S ≤ (S + 3 * p + 1) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hU2_C : ∀ y : Fin p, (∑ x : Fin p, (U2.getD x.val []).getD y.val 0) ≤ S + 3 * p + 1 := fun y => by
    have h := hU2_spec.2.2 y
    have hle : (S + p) * (S + p) + p * S ≤ (S + 3 * p + 1) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  have hB2 : (S + 3 * p + 1) * (S + p) < B := by nlinarith
  have hU3_spec := matMulCeilPack5_spec hp1 hBpos hS hB2 hU2_spec.1 hU1.1 hU2_R hU1.2.2 hU2_C hU1.2.1
  have hU3_R : ∀ x : Fin p, (∑ y : Fin p, (U3.getD x.val []).getD y.val 0) ≤ S + 5 * p + 2 := fun x => by
    have h := hU3_spec.2.1 x
    have hle : (S + 3 * p + 1) * (S + p) + p * S ≤ (S + 5 * p + 2) * S := by nlinarith
    exact Nat.le_of_mul_le_mul_right (le_trans h hle) hS
  -- Relate P^5 = (P^2 * P) * (P * P) to U3 * U2
  have hP5_eq : syrModMatR p 3 L ^ 5 =
      (syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
      (syrModMatR p 3 L * syrModMatR p 3 L) := by
    rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, sq]
  have hU3_len : U3.length = p := hU3_spec.1.1
  have hU3_rows : ∀ r ∈ U3, r.length = p := hU3_spec.1.2.1
  have hU2_len : U2.length = p := hU2_spec.1.1
  have hU2_rows : ∀ r ∈ U2, r.length = p := hU2_spec.1.2.1
  have hU3_row_len : ∀ x : Fin p, (U3.getD x.val []).length = p := fun x => by
    have hx : x.val < U3.length := by rw [hU3_len]; exact x.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, Option.getD_some]
    exact hU3_rows (U3[x.val]) (List.getElem_mem hx)
  have ⟨hpU2T_len, hpU2T_get⟩ := packCols5_spec B p U2 (List.replicate p 0) (List.length_replicate) hU2_rows
  have hpU2T_eq : ∀ y : Fin p,
      pU2T.getD y.val 0 = ∑ k : Fin p, (U2.getD k.val []).getD y.val 0 * B ^ (p - 1 - k.val) := by
    intro y
    have h := hpU2T_get y
    have hrep0 : (List.replicate p 0).getD y.val 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, y.isLt]
    rw [hrep0, zero_mul, zero_add] at h
    rw [h]
    exact Fintype.sum_equiv (finCongr hU2_len) _ _ fun k => by simp [finCongr, hU2_len]
  have hdot5 : ∀ x y : Fin p,
      dotPack5 B (B ^ (p - 1)) (packFwdAux5 B (U3.getD x.val []) 1 0) (pU2T.getD y.val 0) =
        ∑ k : Fin p, (U3.getD x.val []).getD k.val 0 * (U2.getD k.val []).getD y.val 0 := by
    intro x y
    rw [packFwdAux5_eq (hU3_row_len x) B 1 0, zero_add, one_mul, hpU2T_eq y]
    have hbd : (∑ k : Fin p, (U3.getD x.val []).getD k.val 0) *
        (∑ k : Fin p, (U2.getD k.val []).getD y.val 0) < B :=
      lt_of_le_of_lt (Nat.mul_le_mul (hU3_R x) (hU2_C y)) hB
    exact dotPack5_eq_sum hp1 hBpos _ _ hbd
  have htot5_eq :
      tot5 = ∑ x : Fin p, ∑ y : Fin p,
        (∑ k : Fin p, (U3.getD x.val []).getD k.val 0 * (U2.getD k.val []).getD y.val 0) ^ 2 := by
    dsimp only [tot5]
    rw [sumSqMatPack5_eq, zero_add]
    refine Fintype.sum_equiv (finCongr hU3_len) _ _ fun x => ?_
    refine Fintype.sum_equiv (finCongr hpU2T_len) _ _ fun y => ?_
    have hdot_xy := hdot5 (finCongr hU3_len x) (finCongr hpU2T_len y)
    exact congrArg (· ^ 2) hdot_xy
  have htrace_le : (gramMat (syrModMatR p 3 L ^ 5)).trace ≤ (tot5 : ℝ) / ((S : ℝ) ^ 4) := by
    rw [hP5_eq]
    have htr : (gramMat ((syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
        (syrModMatR p 3 L * syrModMatR p 3 L))).trace =
        ∑ x : Fin p, ∑ y : Fin p,
          (((syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
            (syrModMatR p 3 L * syrModMatR p 3 L)) (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
      unfold gramMat Matrix.trace Matrix.diag
      have hstep : ∀ y : ZMod p,
          (((syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
            (syrModMatR p 3 L * syrModMatR p 3 L)).transpose *
           ((syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
            (syrModMatR p 3 L * syrModMatR p 3 L))) y y =
          ∑ x : ZMod p, (((syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
            (syrModMatR p 3 L * syrModMatR p 3 L)) x y) ^ 2 := by
        intro y; rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => by rw [Matrix.transpose_apply, sq]
      simp_rw [hstep]
      have hx :
          (∑ y : ZMod p, ∑ x : ZMod p,
            (((syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
              (syrModMatR p 3 L * syrModMatR p 3 L)) x y) ^ 2) =
          ∑ y : Fin p, ∑ x : Fin p,
            (((syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) *
              (syrModMatR p 3 L * syrModMatR p 3 L)) (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
        refine (Fintype.sum_equiv (finEquivZMod5 p) _ _ fun y => ?_).symm
        exact Fintype.sum_equiv (finEquivZMod5 p) _ _ fun _ => rfl
      rw [hx, Finset.sum_comm]
    rw [htr, htot5_eq]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Matrix.mul_apply]
    have hsum_z :
        ∑ k : ZMod p,
          (syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) (x.val : ZMod p) k *
          (syrModMatR p 3 L * syrModMatR p 3 L) k (y.val : ZMod p) =
        ∑ k : Fin p,
          (syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) (x.val : ZMod p) (k.val : ZMod p) *
          (syrModMatR p 3 L * syrModMatR p 3 L) (k.val : ZMod p) (y.val : ZMod p) :=
      (Fintype.sum_equiv (finEquivZMod5 p) _ _ fun _ => rfl).symm
    rw [hsum_z]
    have hnn : 0 ≤ ∑ k : Fin p,
        (syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) (x.val : ZMod p) (k.val : ZMod p) *
        (syrModMatR p 3 L * syrModMatR p 3 L) (k.val : ZMod p) (y.val : ZMod p) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hU3_spec.1.2.2 x k).1 (hU2_spec.1.2.2 k y).1
    have hle :
        ∑ k : Fin p,
          (syrModMatR p 3 L * syrModMatR p 3 L * syrModMatR p 3 L) (x.val : ZMod p) (k.val : ZMod p) *
          (syrModMatR p 3 L * syrModMatR p 3 L) (k.val : ZMod p) (y.val : ZMod p) ≤
        ((∑ k : Fin p, (U3.getD x.val []).getD k.val 0 * (U2.getD k.val []).getD y.val 0 : ℕ) : ℝ) / ((S : ℝ) ^ 2) := by
      calc _ ≤ ∑ k : Fin p, (((U3.getD x.val []).getD k.val 0 : ℝ) / (S : ℝ)) *
                (((U2.getD k.val []).getD y.val 0 : ℝ) / (S : ℝ)) :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul (hU3_spec.1.2.2 x k).2 (hU2_spec.1.2.2 k y).2 (hU2_spec.1.2.2 k y).1 (by positivity)
        _ = _ := by
              simp_rw [div_mul_div_comm, ← sq, ← Finset.sum_div]; push_cast; rfl
    have hsq := pow_le_pow_left₀ hnn hle 2
    rw [div_pow, ← pow_mul] at hsq
    simpa [Nat.cast_sum, Nat.cast_mul] using hsq
  have hblt : den * tot5 < (num + den) * S ^ 4 := by
    dsimp only [certK5Fast] at hcert
    exact Nat.blt_eq.mp hcert
  have hbltR : (den : ℝ) * (tot5 : ℝ) < ((num : ℝ) + (den : ℝ)) * ((S : ℝ) ^ 4) := by
    exact_mod_cast hblt
  rw [trace_gramMat_syrCenteredR_pow (p := p) (L := L) (k := 5) hp5 hL (by decide)]
  have hdiv_lt : (tot5 : ℝ) / ((S : ℝ) ^ 4) - 1 < (num : ℝ) / (den : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (pow_pos hSRpos 4)]
    have h1 : ((num : ℝ) / (den : ℝ) + 1) * (S : ℝ) ^ 4 =
        (((num : ℝ) + (den : ℝ)) * (S : ℝ) ^ 4) / (den : ℝ) := by
      field_simp [hdenR.ne']
    rw [h1, lt_div_iff₀ hdenR]
    linarith
  linarith

private def checkSyrOrder5 (p L : ℕ) : Bool :=
  (2 ^ L % p == 1) && ((List.range L).all fun m => m == 0 || ((2 ^ m) % p != 1))

private theorem syrOrder_eq_of_check5 {p L : ℕ} (hL : 0 < L) (hp1 : 1 < p)
    (hchk : checkSyrOrder5 p L = true) : syrOrder p = L := by
  have : NeZero p := ⟨by omega⟩
  dsimp only [checkSyrOrder5] at hchk
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  have hpow : (2 : ZMod p) ^ L = 1 := by
    have : ((2 ^ L : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (2 ^ L) p, hchk.1]
    simpa using this
  have hmin : ∀ m : ℕ, m < L → 0 < m → (2 : ZMod p) ^ m ≠ 1 := by
    intro m hm hpos hbad
    have hm_chk := hchk.2 m (List.mem_range.mpr hm)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hm_chk
    rcases hm_chk with rfl | hne
    · omega
    · have hmeq : ((2 ^ m : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hbad
      have hval := congrArg ZMod.val hmeq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp1] at hval
      exact hne hval
  change orderOf (2 : ZMod p) = L
  rw [orderOf_eq_iff hL]
  exact ⟨hpow, hmin⟩

private theorem syrOrder_89_chk  : checkSyrOrder5 89  11  = true := by decide +kernel
private theorem syrOrder_97_chk  : checkSyrOrder5 97  48  = true := by decide +kernel
private theorem syrOrder_101_chk : checkSyrOrder5 101 100 = true := by decide +kernel
private theorem syrOrder_103_chk : checkSyrOrder5 103 51  = true := by decide +kernel
private theorem syrOrder_107_chk : checkSyrOrder5 107 106 = true := by decide +kernel
private theorem syrOrder_109_chk : checkSyrOrder5 109 36  = true := by decide +kernel
private theorem syrOrder_113_chk : checkSyrOrder5 113 28  = true := by decide +kernel
private theorem syrOrder_127_chk : checkSyrOrder5 127 7   = true := by decide +kernel

/-- Exact multiplicative orders of `2` modulo the `8` opening `k_min = 5` primes `89..127`. -/
theorem syrOrder_89_to_127 :
    syrOrder 89 = 11 ∧ syrOrder 97 = 48 ∧ syrOrder 101 = 100 ∧ syrOrder 103 = 51 ∧
    syrOrder 107 = 106 ∧ syrOrder 109 = 36 ∧ syrOrder 113 = 28 ∧ syrOrder 127 = 7 :=
  ⟨syrOrder_eq_of_check5 (by decide) (by decide) syrOrder_89_chk,
   syrOrder_eq_of_check5 (by decide) (by decide) syrOrder_97_chk,
   syrOrder_eq_of_check5 (by decide) (by decide) syrOrder_101_chk,
   syrOrder_eq_of_check5 (by decide) (by decide) syrOrder_103_chk,
   syrOrder_eq_of_check5 (by decide) (by decide) syrOrder_107_chk,
   syrOrder_eq_of_check5 (by decide) (by decide) syrOrder_109_chk,
   syrOrder_eq_of_check5 (by decide) (by decide) syrOrder_113_chk,
   syrOrder_eq_of_check5 (by decide) (by decide) syrOrder_127_chk⟩

private theorem chk_k5_89  : certK5Fast 89  7 11  45 4194304 (16 ^ 12) ((16 ^ 12) ^ 88)  33 100 = true := by decide +kernel
private theorem chk_k5_97  : certK5Fast 97  7 48  49 4194304 (16 ^ 12) ((16 ^ 12) ^ 96)  37 100 = true := by decide +kernel
private theorem chk_k5_101 : certK5Fast 101 7 100 51 4194304 (16 ^ 12) ((16 ^ 12) ^ 100) 38 100 = true := by decide +kernel
private theorem chk_k5_103 : certK5Fast 103 7 51  52 4194304 (16 ^ 12) ((16 ^ 12) ^ 102) 41 100 = true := by decide +kernel
private theorem chk_k5_107 : certK5Fast 107 7 106 54 4194304 (16 ^ 12) ((16 ^ 12) ^ 106) 40 100 = true := by decide +kernel
private theorem chk_k5_109 : certK5Fast 109 7 36  55 4194304 (16 ^ 12) ((16 ^ 12) ^ 108) 40 100 = true := by decide +kernel
private theorem chk_k5_113 : certK5Fast 113 7 28  57 4194304 (16 ^ 12) ((16 ^ 12) ^ 112) 44 100 = true := by decide +kernel
private theorem chk_k5_127 : certK5Fast 127 7 7   64 4194304 (16 ^ 12) ((16 ^ 12) ^ 126) 51 100 = true := by decide +kernel

/-- **Strict `k = 5` Frobenius Contraction Bounds for All `8` Opening `k_min = 5` Primes (`89..127`)**:
proves `(gramMat (syrCenteredR p 3 L ^ 5)).trace < r_p < 1` for `p ∈ {89, 97, 101, 103, 107, 109, 113, 127}`
with explicit rates `33/100, 37/100, 38/100, 41/100, 40/100, 40/100, 44/100, 51/100`. -/
theorem syrCent_gram_trace_lt_k5_89_to_127 :
    (gramMat (syrCenteredR 89  3 11  ^ 5)).trace < (33 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 97  3 48  ^ 5)).trace < (37 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 101 3 100 ^ 5)).trace < (38 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 103 3 51  ^ 5)).trace < (41 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 107 3 106 ^ 5)).trace < (40 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 109 3 36  ^ 5)).trace < (40 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 113 3 28  ^ 5)).trace < (44 : ℝ) / 100 ∧
    (gramMat (syrCenteredR 127 3 7   ^ 5)).trace < (51 : ℝ) / 100 := by
  have hp89  : Fact (Nat.Prime 89)  := ⟨by decide⟩
  have hp97  : Fact (Nat.Prime 97)  := ⟨by decide⟩
  have hp101 : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hp103 : Fact (Nat.Prime 103) := ⟨by decide⟩
  have hp107 : Fact (Nat.Prime 107) := ⟨by decide⟩
  have hp109 : Fact (Nat.Prime 109) := ⟨by decide⟩
  have hp113 : Fact (Nat.Prime 113) := ⟨by decide⟩
  have hp127 : Fact (Nat.Prime 127) := ⟨by decide⟩
  exact ⟨
    @trace_gramMat_syrCenteredR_pow5_lt_of_cert 89  7 11  45 4194304 (16 ^ 12) 33 100 hp89  (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_89,
    @trace_gramMat_syrCenteredR_pow5_lt_of_cert 97  7 48  49 4194304 (16 ^ 12) 37 100 hp97  (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_97,
    @trace_gramMat_syrCenteredR_pow5_lt_of_cert 101 7 100 51 4194304 (16 ^ 12) 38 100 hp101 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_101,
    @trace_gramMat_syrCenteredR_pow5_lt_of_cert 103 7 51  52 4194304 (16 ^ 12) 41 100 hp103 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_103,
    @trace_gramMat_syrCenteredR_pow5_lt_of_cert 107 7 106 54 4194304 (16 ^ 12) 40 100 hp107 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_107,
    @trace_gramMat_syrCenteredR_pow5_lt_of_cert 109 7 36  55 4194304 (16 ^ 12) 40 100 hp109 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_109,
    @trace_gramMat_syrCenteredR_pow5_lt_of_cert 113 7 28  57 4194304 (16 ^ 12) 44 100 hp113 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_113,
    @trace_gramMat_syrCenteredR_pow5_lt_of_cert 127 7 7   64 4194304 (16 ^ 12) 51 100 hp127 (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by decide) chk_k5_127⟩

private theorem syr_prime_contraction_of_trace_lt5 {p L k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p) (hc6 : Nat.Coprime p 6)
    (hL : syrOrder p = L) (hL_pos : 0 < L)
    (r : ℝ) (hr_nonneg : 0 ≤ r) (hr_lt1 : r < 1)
    (htrace : (gramMat (syrCenteredR p 3 L ^ k)).trace < r) :
    ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
        tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
        klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
      Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro μ hnn hsum1
  have htr_le : (gramMat (syrCenteredR p 3 L ^ k)).trace ≤ r := by linarith
  subst hL
  have hDS := (syrModMatR_doublyStochastic (p := p) (L := syrOrder p) hp5 hL_pos hc3 hc2).1
  have hPnonneg := (syrModMatR_doublyStochastic (p := p) (L := syrOrder p) hp5 hL_pos hc3 hc2).2
  have hadj := syrAdj_eq_vecMul_syrModMatR hc6 μ
  have hchi_nonneg : 0 ≤ chiSqDist p μ := by unfold chiSqDist; positivity
  have hvec_nonneg : ∀ m : ℕ, ∀ y : ZMod p, 0 ≤ Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ m) y := by
    intro m; induction m with
    | zero => simpa using hnn
    | succ m ih =>
        intro y; rw [pow_succ, ← Matrix.vecMul_vecMul]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (hPnonneg x y)
  have hchi : ∀ t : ℕ, chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ := by
    intro t
    have h1 := (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).2.2 t
    change chiSqDist p (Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ (k * t))) ≤
      (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace ^ t * chiSqDist p μ at h1
    rw [← hadj.2 (k * t)] at h1
    have hpow_le : (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace ^ t ≤ r ^ t := by
      have htnn : 0 ≤ (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace := by
        unfold gramMat Matrix.trace Matrix.diag
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact pow_le_pow_left₀ htnn htr_le t
    exact h1.trans (mul_le_mul_of_nonneg_right hpow_le hchi_nonneg)
  have htv : ∀ t : ℕ, tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) := by
    intro t
    exact (four_mul_tvDist_sq_le_chiSqDist (syrAdjIter p (k * t) μ)).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hchi t)) (by norm_num))
  have hkl : ∀ t : ℕ, klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ := by
    intro t
    have hstep_nn : ∀ y : ZMod p, 0 ≤ syrAdjIter p (k * t) μ y := by
      rw [hadj.2 (k * t)]; exact hvec_nonneg (k * t)
    have hstep_sum : ∑ x : ZMod p, syrAdjIter p (k * t) μ x = 1 := by
      rw [hadj.2 (k * t)]; exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t)
    exact (klUnifDist_nonneg_and_le_chiSqDist (p := p) (syrAdjIter p (k * t) μ) hstep_nn hstep_sum).2.trans (hchi t)
  have hr_tend : Filter.Tendsto (fun t : ℕ => r ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1
  have hr_chi_tend : Filter.Tendsto (fun t : ℕ => r ^ t * chiSqDist p μ) Filter.atTop (nhds 0) := by
    simpa using hr_tend.mul_const (chiSqDist p μ)
  refine ⟨fun t => ⟨hchi t, htv t, hkl t⟩, ?_, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_chi_tend (fun _ => ?_) hchi
    unfold chiSqDist; positivity
  · have hsqrt_tend : Filter.Tendsto (fun t : ℕ => (1 / 2 : ℝ) * Real.sqrt (r ^ t * chiSqDist p μ))
        Filter.atTop (nhds 0) := by
      have hs := (Real.continuous_sqrt.tendsto 0).comp hr_chi_tend
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsqrt_tend (fun _ => ?_) htv
    unfold tvDist; positivity
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_chi_tend (fun t_idx => ?_) hkl
    have hstep_nn : ∀ y : ZMod p, 0 ≤ syrAdjIter p (k * t_idx) μ y := by
      rw [hadj.2 (k * t_idx)]; exact hvec_nonneg (k * t_idx)
    have hstep_sum : ∑ x : ZMod p, syrAdjIter p (k * t_idx) μ x = 1 := by
      rw [hadj.2 (k * t_idx)]; exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t_idx)
    exact (klUnifDist_nonneg_and_le_chiSqDist (p := p) (syrAdjIter p (k * t_idx) μ) hstep_nn hstep_sum).1

/-- Exponential `χ²`, total-variation, and KL-divergence contraction on all `8` opening `k_min = 5`
primes `ZMod 89, 97, 101, 103, 107, 109, 113, 127` at step `k = 5`. -/
theorem syr_prime_chiSq_tv_kl_contraction_89_to_127 :
    (∀ (μ : ZMod 89 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 89 (syrAdjIter 89 (5 * t) μ) ≤ ((33 : ℝ) / 100) ^ t * chiSqDist 89 μ ∧
        tvDist 89 (syrAdjIter 89 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((33 : ℝ) / 100) ^ t * chiSqDist 89 μ) ∧
        klUnifDist 89 (syrAdjIter 89 (5 * t) μ) ≤ ((33 : ℝ) / 100) ^ t * chiSqDist 89 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 89 (syrAdjIter 89 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 89 (syrAdjIter 89 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 89 (syrAdjIter 89 (5 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 97 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 97 (syrAdjIter 97 (5 * t) μ) ≤ ((37 : ℝ) / 100) ^ t * chiSqDist 97 μ ∧
        tvDist 97 (syrAdjIter 97 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((37 : ℝ) / 100) ^ t * chiSqDist 97 μ) ∧
        klUnifDist 97 (syrAdjIter 97 (5 * t) μ) ≤ ((37 : ℝ) / 100) ^ t * chiSqDist 97 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 97 (syrAdjIter 97 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 97 (syrAdjIter 97 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 97 (syrAdjIter 97 (5 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 101 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 101 (syrAdjIter 101 (5 * t) μ) ≤ ((38 : ℝ) / 100) ^ t * chiSqDist 101 μ ∧
        tvDist 101 (syrAdjIter 101 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((38 : ℝ) / 100) ^ t * chiSqDist 101 μ) ∧
        klUnifDist 101 (syrAdjIter 101 (5 * t) μ) ≤ ((38 : ℝ) / 100) ^ t * chiSqDist 101 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 101 (syrAdjIter 101 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 101 (syrAdjIter 101 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 101 (syrAdjIter 101 (5 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 103 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 103 (syrAdjIter 103 (5 * t) μ) ≤ ((41 : ℝ) / 100) ^ t * chiSqDist 103 μ ∧
        tvDist 103 (syrAdjIter 103 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((41 : ℝ) / 100) ^ t * chiSqDist 103 μ) ∧
        klUnifDist 103 (syrAdjIter 103 (5 * t) μ) ≤ ((41 : ℝ) / 100) ^ t * chiSqDist 103 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 103 (syrAdjIter 103 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 103 (syrAdjIter 103 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 103 (syrAdjIter 103 (5 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 107 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 107 (syrAdjIter 107 (5 * t) μ) ≤ ((40 : ℝ) / 100) ^ t * chiSqDist 107 μ ∧
        tvDist 107 (syrAdjIter 107 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((40 : ℝ) / 100) ^ t * chiSqDist 107 μ) ∧
        klUnifDist 107 (syrAdjIter 107 (5 * t) μ) ≤ ((40 : ℝ) / 100) ^ t * chiSqDist 107 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 107 (syrAdjIter 107 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 107 (syrAdjIter 107 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 107 (syrAdjIter 107 (5 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 109 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 109 (syrAdjIter 109 (5 * t) μ) ≤ ((40 : ℝ) / 100) ^ t * chiSqDist 109 μ ∧
        tvDist 109 (syrAdjIter 109 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((40 : ℝ) / 100) ^ t * chiSqDist 109 μ) ∧
        klUnifDist 109 (syrAdjIter 109 (5 * t) μ) ≤ ((40 : ℝ) / 100) ^ t * chiSqDist 109 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 109 (syrAdjIter 109 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 109 (syrAdjIter 109 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 109 (syrAdjIter 109 (5 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 113 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 113 (syrAdjIter 113 (5 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 113 μ ∧
        tvDist 113 (syrAdjIter 113 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((44 : ℝ) / 100) ^ t * chiSqDist 113 μ) ∧
        klUnifDist 113 (syrAdjIter 113 (5 * t) μ) ≤ ((44 : ℝ) / 100) ^ t * chiSqDist 113 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 113 (syrAdjIter 113 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 113 (syrAdjIter 113 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 113 (syrAdjIter 113 (5 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 127 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 127 (syrAdjIter 127 (5 * t) μ) ≤ ((51 : ℝ) / 100) ^ t * chiSqDist 127 μ ∧
        tvDist 127 (syrAdjIter 127 (5 * t) μ) ≤ (1 / 2) * Real.sqrt (((51 : ℝ) / 100) ^ t * chiSqDist 127 μ) ∧
        klUnifDist 127 (syrAdjIter 127 (5 * t) μ) ≤ ((51 : ℝ) / 100) ^ t * chiSqDist 127 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 127 (syrAdjIter 127 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 127 (syrAdjIter 127 (5 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 127 (syrAdjIter 127 (5 * t) μ)) Filter.atTop (nhds 0)) := by
  have hp89  : Fact (Nat.Prime 89)  := ⟨by decide⟩
  have hp97  : Fact (Nat.Prime 97)  := ⟨by decide⟩
  have hp101 : Fact (Nat.Prime 101) := ⟨by decide⟩
  have hp103 : Fact (Nat.Prime 103) := ⟨by decide⟩
  have hp107 : Fact (Nat.Prime 107) := ⟨by decide⟩
  have hp109 : Fact (Nat.Prime 109) := ⟨by decide⟩
  have hp113 : Fact (Nat.Prime 113) := ⟨by decide⟩
  have hp127 : Fact (Nat.Prime 127) := ⟨by decide⟩
  have htr := syrCent_gram_trace_lt_k5_89_to_127
  have ho := syrOrder_89_to_127
  exact ⟨
    @syr_prime_contraction_of_trace_lt5 89  11  5 hp89  (by decide) (by decide) (by decide) (by decide) ho.1                 (by decide) ((33 : ℝ) / 100) (by norm_num) (by norm_num) htr.1,
    @syr_prime_contraction_of_trace_lt5 97  48  5 hp97  (by decide) (by decide) (by decide) (by decide) ho.2.1               (by decide) ((37 : ℝ) / 100) (by norm_num) (by norm_num) htr.2.1,
    @syr_prime_contraction_of_trace_lt5 101 100 5 hp101 (by decide) (by decide) (by decide) (by decide) ho.2.2.1             (by decide) ((38 : ℝ) / 100) (by norm_num) (by norm_num) htr.2.2.1,
    @syr_prime_contraction_of_trace_lt5 103 51  5 hp103 (by decide) (by decide) (by decide) (by decide) ho.2.2.2.1           (by decide) ((41 : ℝ) / 100) (by norm_num) (by norm_num) htr.2.2.2.1,
    @syr_prime_contraction_of_trace_lt5 107 106 5 hp107 (by decide) (by decide) (by decide) (by decide) ho.2.2.2.2.1         (by decide) ((40 : ℝ) / 100) (by norm_num) (by norm_num) htr.2.2.2.2.1,
    @syr_prime_contraction_of_trace_lt5 109 36  5 hp109 (by decide) (by decide) (by decide) (by decide) ho.2.2.2.2.2.1       (by decide) ((40 : ℝ) / 100) (by norm_num) (by norm_num) htr.2.2.2.2.2.1,
    @syr_prime_contraction_of_trace_lt5 113 28  5 hp113 (by decide) (by decide) (by decide) (by decide) ho.2.2.2.2.2.2.1     (by decide) ((44 : ℝ) / 100) (by norm_num) (by norm_num) htr.2.2.2.2.2.2.1,
    @syr_prime_contraction_of_trace_lt5 127 7   5 hp127 (by decide) (by decide) (by decide) (by decide) ho.2.2.2.2.2.2.2     (by decide) ((51 : ℝ) / 100) (by norm_num) (by norm_num) htr.2.2.2.2.2.2.2⟩

/-- **UNIFIED `5 ≤ p ≤ 127` PRIME CONTRACTION THEOREM (ALL `29/29` PRIMES, `1 ≤ k ≤ 5`)**:
Combines `all_primes_le_83_chiSq_tv_kl_contraction` (`21` primes `5 ≤ p ≤ 83`) with the `8`
opening `k_min = 5` primes (`89, 97, 101, 103, 107, 109, 113, 127`) to establish unconditional
exponential `χ²`, total-variation, and KL convergence to uniform on `ZMod p` for EVERY prime
`5 ≤ p ≤ 127`, uniformly with stride `1 ≤ k ≤ 5` and contraction rate `0 < r ≤ 97/100 < 1`. -/
theorem all_primes_le_127_chiSq_tv_kl_contraction :
    ∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p ≤ 127 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 5 ∧ 0 < r ∧ r ≤ (97 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro p _ hp h5 h127
  by_cases h83 : p ≤ 83
  · obtain ⟨k, r, hk1, hk4, hr0, hr97, hconv⟩ := all_primes_le_83_chiSq_tv_kl_contraction p hp h5 h83
    exact ⟨k, r, hk1, by omega, hr0, hr97, hconv⟩
  · have h84 : 84 ≤ p := by omega
    interval_cases p
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨5, (33 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, syr_prime_chiSq_tv_kl_contraction_89_to_127.1⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨5, (37 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, syr_prime_chiSq_tv_kl_contraction_89_to_127.2.1⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨5, (38 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, syr_prime_chiSq_tv_kl_contraction_89_to_127.2.2.1⟩
    · exact absurd hp (by decide)
    · exact ⟨5, (41 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, syr_prime_chiSq_tv_kl_contraction_89_to_127.2.2.2.1⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨5, (40 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, syr_prime_chiSq_tv_kl_contraction_89_to_127.2.2.2.2.1⟩
    · exact absurd hp (by decide)
    · exact ⟨5, (40 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, syr_prime_chiSq_tv_kl_contraction_89_to_127.2.2.2.2.2.1⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨5, (44 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, syr_prime_chiSq_tv_kl_contraction_89_to_127.2.2.2.2.2.2.1⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨5, (51 : ℝ) / 100, by decide, by decide, by norm_num, by norm_num, syr_prime_chiSq_tv_kl_contraction_89_to_127.2.2.2.2.2.2.2⟩

end OpeningKMin5PrimeTier89To127

/-!
## §3. Complete `42`-Point `{4, 8, ..., 168}` `4ℤ` Witness Ladder (`Reports IE3 + IF3`)
-/

section FortyTwoPointWitnessLadder168

open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
open UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
open CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder
open UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
open CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder
open KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

private def chunksLen14 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen14 rest

private def chunksLast14 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast14 mid oNext rest

private def trajCheckLoop14 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o, _ => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o, p3o =>
      let odd := Nat.beq (cur % 2) 1
      let cur' := if odd then (Nat.add (Nat.mul 3 cur) 1) / 2 else cur / 2
      let o' := if odd then Nat.add o 1 else o
      let p2' := Nat.mul 2 p2t
      let p3' := if odd then Nat.mul 3 p3o else p3o
      let survHere := Nat.ble p2' p3'
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop14 rem (Nat.add t 1) r0 p2' cur' o' p3'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private def trajCheckChunks14 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop14 k t r0 (fastPow12 2 t) cur o (fastPow12 3 o)
      res.1 && res.2.1 && Nat.beq res.2.2.1 mid && Nat.beq res.2.2.2 oNext &&
        trajCheckChunks14 r0 (Nat.add t k) mid oNext rest

private theorem trajCheckLoop14_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop14 rem t r₀ (2 ^ t) cur o (3 ^ o)
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop14, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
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
        simp only [trajCheckLoop14, hbo, ↓reduceIte, hstep, hpow, hpow3, hadd1, haddo]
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
        simp only [trajCheckLoop14, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow, hadd1]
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

private theorem trajCheckChunks14_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen14 chunks < 4096 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks14 r₀ t cur o chunks = true →
      let K := t + chunksLen14 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast14 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast14 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen14, chunksLast14] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen14] at hlt
      dsimp only [trajCheckChunks14] at hchk
      have ho_lt : o < 4096 := by have := compOddCount_le t r₀; omega
      rw [fastPow12_eq_p23 2 t (by omega), fastPow12_eq_p23 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid_b⟩, hoNext_b⟩, hrest⟩
      have hmid := Nat.eq_of_beq_eq_true hmid_b
      have hoNext := Nat.eq_of_beq_eq_true hoNext_b
      have s := trajCheckLoop14_sound k t r₀ cur o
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
      have hlen_eq : t + (k + chunksLen14 rest) = t + k + chunksLen14 rest := by omega
      simpa only [chunksLen14, chunksLast14, hlen_eq] using hrec

private theorem trajCheckChunks14_sound {r₀ K endVal oEnd : ℕ} {chunks : List (ℕ × ℕ × ℕ)}
    (hK : chunksLen14 chunks = K) (hKlt : K < 4096)
    (hEnd : chunksLast14 r₀ 0 chunks = (endVal, oEnd))
    (hchk : trajCheckChunks14 r₀ 0 r₀ 0 chunks = true) :
    IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
      compIter K r₀ = endVal ∧ compOddCount K r₀ = oEnd := by
  have h := trajCheckChunks14_aux r₀ chunks 0 r₀ 0 (by omega) rfl rfl
    (fun j hj1 hj0 => by omega)
    (fun j hj0 => by
      have hj : j = 0 := Nat.le_zero.mp hj0
      rw [hj, compIter_zero])
    hchk
  rw [Nat.zero_add, hK, hEnd] at h
  exact h

private theorem witness_pair_from_chunks14 {d K oEnd oLo r₁ endVal : ℕ}
    {ca cb : List (ℕ × ℕ × ℕ)}
    (hrpos : 0 < r₁) (hKlt : K < 4096) (hoLolt : oLo < 4096)
    (hca_len : chunksLen14 ca = K) (hcb_len : chunksLen14 cb = K)
    (hca_last : chunksLast14 r₁ 0 ca = (endVal, oEnd))
    (hcb_last : chunksLast14 (r₁ + d) 0 cb = (endVal, oEnd))
    (hchkA : trajCheckChunks14 r₁ 0 r₁ 0 ca = true)
    (hchkB : trajCheckChunks14 (r₁ + d) 0 (r₁ + d) 0 cb = true)
    (hchkR : Nat.ble (r₁ + d + 1) (fastPow12 2 K) = true)
    (hchkO : Nat.ble (fastPow12 3 oLo + 1) (fastPow12 2 K) = true) :
    0 < r₁ ∧ r₁ + d < 2 ^ K ∧
    IsCoeffSurv K r₁ ∧ IsCoeffSurv K (r₁ + d) ∧
    (∀ t ≤ K, r₁ ≤ compIter t r₁ ∧ r₁ + d ≤ compIter t (r₁ + d)) ∧
    compOddCount K r₁ = oEnd ∧ compOddCount K (r₁ + d) = oEnd ∧
    3 ^ oLo < 2 ^ K ∧
    compIter K r₁ = endVal ∧ compIter K (r₁ + d) = endVal ∧
    ∀ q : ℕ, compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + (r₁ + d)) := by
  have ⟨hsA, hndA, hendA, hoA⟩ := trajCheckChunks14_sound hca_len hKlt hca_last hchkA
  have ⟨hsB, hndB, hendB, hoB⟩ := trajCheckChunks14_sound hcb_len hKlt hcb_last hchkB
  have hR : r₁ + d < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkR)
    rwa [fastPow12_eq_p23 2 K hKlt] at h
  have hO : 3 ^ oLo < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkO)
    rwa [fastPow12_eq_p23 3 oLo hoLolt, fastPow12_eq_p23 2 K hKlt] at h
  refine ⟨hrpos, hR, hsA, hsB, fun t ht => ⟨hndA t ht, hndB t ht⟩, hoA, hoB, hO, hendA, hendB, ?_⟩
  intro q
  rw [add_comm (2 ^ K * q) r₁, add_comm (2 ^ K * q) (r₁ + d)]
  change _root_.compStep^[K] (r₁ + 2 ^ K * q) = _root_.compStep^[K] ((r₁ + d) + 2 ^ K * q)
  rw [compIter_add_pow_two, compIter_add_pow_two, hoA, hoB]
  change compIter K r₁ + 3 ^ oEnd * q = compIter K (r₁ + d) + 3 ^ oEnd * q
  rw [hendA, hendB]


def w164R1 : ℕ := 74118372412872009855695705312167759476621319824996735627002336854173221399787619320724517984559090666006804810885410916387459877422214139260895689740084337818841877488399917169466386282140137185498550345935399895877887267628966174483096296927537846009282545155841344108508700407258431364835021464848760107395625495974298815281197595
def w164End : ℕ := 243980544489915567546686270915496884864805827878638380684757483064195127256189999492509345363213807044215054880215525216497377275638293414081586114817416691306382389525414957730749580818114175854254123739351805732735522654247436657367234319349945117600028524653435319070367246924444548628817719060803973559792533826299915409266400764
private def w164ChunksA : List (ℕ × ℕ × ℕ) := [(80, 132041427710985049314233484358284394639968042093124732209266600925118688175974435391839636091618903084098770854347371388183420061509483294677094580855109944531049347783805334263676059540933115258768015264679582902826060870576666922488276942363376720769582892150827748933651908943168781917696734030423214035086696065122365249140157241, 51), (80, 78410332303012969602819587788493034235229255505928929691481159519611784801464373597629909081152110315209432355760454780524633976533040286189436144142514731277711632391756313255547293016133745713487663692751068215665333458236933708138693569195359280208607164687085211778107531852119383119702326358862950370583140591369368499256233927, 101), (80, 139687528038386116091226475787883974328615350722831341484470352484572150419578727112097257489433233473166639467298985057669164437927335929850109075079527310377578634580486201309469627121860063768454150019490174871671869644098204818675307713095387329735526154118429465630346560680883880645376820100858372777050814776198925405692846753, 152), (80, 82950825979027776600268395568779792721074382576418241034249661290929038926950300126833979638397499954272817312574071194555060533683961355572710042710173389566253587661271907859929170469652849253917002350468074601197216062251358786988518096731559896765764467069621966652265380103908266672274879919604886792854734025428042605162538875, 202), (80, 147776389787184771592641432290252400551645615022609621079251780734067065642316018233058505221606066686140878577969351877028816786930609920057778829226608753201114431153036856118726076051970032225772675490023446477229004628025748777887688145295063358036649655331740466878540573525019675255497869008290497813224740299697291088156385953, 253), (80, 87754245244265450190828453465741312466036382587848834907250027631198829119272757472945834872366460961807829218173205828971026123292287691033309140010796136277786909025353641149966161540515253896752371182250406449504440322255007185458167559552931014016811101736357718078403738306190608784535226202693572412809921654338661680988694395, 303), (80, 156333651867136813772115903364159923647093341631711550164900683644005284735855278399347434354443607089756950892085205399991381536883684704643179510231646950840592475067103249894896495828456319577169864183195063132856155644537946447077508731127382161861593327820767129468207801387233704330695396522743260720044986233401865508118023926, 354), (80, 92835815285765314012634571688689206523500841026282389894528763876389357557038221710491660443790342018307770168006533121142148241138434423113464858091425532941535134285914012362216413310678322426445270448160157666866875081446259108365170547356061822779846439170514008991862046923778978549812856129840205245578616299652182025951224043, 404), (80, 165386437855951700584402900189244876719074368118763673598328082706632909806258223558336145081338421149188324776512989695508659998291518402797371821248606232106317113583717427029172191942746908158571789935781010692369499960717006156800104605392091076334185306929534133558316530249065485737445105044245055805974824012122577090300890870, 455), (80, 98211642932863539044438341712587980215661333714924032802602804943053808644253011572763724397358248224238559257238465494537660355077123546604785391849867990504918369154255598260820321386365303121198638495716726847827546363452340235940807903033318607460032282847130954768734889776772947401167143789225975764612517797278202253495561323, 505), (80, 174963441971705324928391091663575671167007963048209548236110021250280325545814791114414567099005489597920158505765607752144410405004692948932702830374019915961481807367039617268962228085368005693214062640499927706433915298544548071302617682347519296789235991624320882748455553841923415509063766207536613710472428100441513243431423734, 556), (80, 103898767710302545983409516857953037112531361505184806974583743950185372524572145727991249408713918941302596443542702083315609140253283873277733744270289448330295712956553556478832330383111980810800122356896979650613906577827466320199046317826226779959237694044845843451111926081867152919632679078754783122007343802372248579921006585, 606), (80, 185095020023642563629682931212872038986029166568923593725642146284217325091098384487244515362311214797977657537554545645891483273525699618281810943909817244826041040086707755576887995327402133473484988441793567774018773851474277070784658200266416102190144081548729917199166407751075625744400675558855501189262811041237930697552419030, 657), (63, w164End, 697)]
private def w164ChunksB : List (ℕ × ℕ × ℕ) := [(80, 866323807211772908550685890874703913232830324172991368024998168669703713122568270605859852397111623134772035575373103677871419023563719896376417544990376346068214770809546798103978626648062169212776948151562743425441785371853511678445585018846114664969233355401580860753690174576130378162008271973606707284203812883267838399608573454062, 59), (80, 375034188685009640208228400985140739463040236977937386917533950066358058740075253521882328607969027922226943465199226641151128046104259164595201204913179541744625128669166301855571780530084205601494377324853883992412604305410048581082419041960758381100081601876223268293123203515199593760659516202324366871037673371161357081519090647831774, 115), (80, 74235679588247955921637489519188847201173670603492210949848408594753508191131338315180078617441887030213152045140839918032758418056541333895471816969339073354370767140088167310105848107268434149171041940507878023976170075529194067041624206355125737901977754870852273644057006554809610414059702651220274487008662055477933116526812301202595, 164), (80, 544240369248401242274360943326764220042969024083880079425712027729785424399720919132157740407525997199983954387798481107475752161500470453912550590221447608944189788645604987468995287451392343954949452421421037458454934584431165001431667232655764482680180668443789723205513158861742137636795487152527662247919909940833387532471418424737, 210), (80, 8726048040543473577773883935307114000174121921470075515108738400565926159113118560643871674830616631749932739150512258986674602451465585169491782087002020267772606045155673316954656064792778432899650715010394491033895494280292439585490097291528196228706125497683942828710942326078886804161893667070545605373107689956825341464546446570921, 263), (80, 139908611540573025344592192414861086514788523596606918015831585803055810837926300512539422291215913140012343702605560036862573281965729988431298528029432528378810058158028893219137500565758901138431930680399014761793267807898569820941222078049107633060324326153615046159914883267540729969186555445157024449908352721710178107218938391153133, 316), (80, 27694037427307685149289015933250837994311644190032805977061661405484604175102555002609199953586621665129174579680217880992273265114334094373425320699005562400558435180712139409131229546523551644136909930460455848796069403962963599260439439193022367827295673243465434683904607392344289021069697407814400406773809176288440269166583614967292, 365), (80, 49336758511282404244188529412808680604055810455848539567938260803232236569469949584045398517908383152551499685855559968432904403418850728253842877648965276651982373300040428643788652906240198348632500972240682350637398960158881386808694600857452851159944371479217135452644158079220024139491094074498408515915545424903455268053544503072929, 416), (80, 263679401761814483130826985038417459585384803802211656382307223805087100661043029758197157834514715621837377522664519270312453334456128494503114234168541633790439819480133119413430896574736078856098651845784188310090618285870219406928013174782534821094347321099815648417095885456280832417380692209455910107749199343479303474339787439524483, 468), (80, 156581081195651796159946070274238406381373824552378828749944111785224377359131394169723379372369394383612692510678202022647766270287624844193581260290257084225772969065120248185985837253674089168098776922406579098208957200818425441985856678387789622201501049285686365199753715673573975819471004187470125358964323212109975251399803911835478, 518), (80, 382645047592119545618391317468239992842246415186434281992372616474363071968696948167224658245525005750651386652109384153939825555745263479315821090027981556207760712711715642967220392822699828451059154994773341893970972757916926631938824871294024702078059113682389770570872296252286509718322456695882574184803200255665589463384523879273, 563), (80, 227226604982431668065716613368343292165106087611839172853414648019055409711239282707116862456857340724628778422027889456211237189733931830858403698719123023498356724235982628019206306547865902033219867594533694495892613685708668842275314297085957967770852836876077859627581782341043463435236669145236710687830060895788107644287241467922, 613), (80, 404802808791706286658116570562551149262445787286235899477979373923583289974232166873603755097374626763177137034631791327564673919200705065182320534330770314434551754669629861446654045781028465906511669722202532721779058413174243953806047483982652015489845106347072328914576933751602393503004277447216981100917767747187354435547140471039, 664), (63, w164End, 697)]
private theorem w164_chkA : trajCheckChunks14 w164R1 0 w164R1 0 w164ChunksA = true := by decide +kernel
private theorem w164_chkB : trajCheckChunks14 (w164R1 + 164) 0 (w164R1 + 164) 0 w164ChunksB = true := by decide +kernel
private theorem w164_chkR : Nat.ble (w164R1 + 164 + 1) (fastPow12 2 1103) = true := by decide +kernel
private theorem w164_chkO : Nat.ble (fastPow12 3 695 + 1) (fastPow12 2 1103) = true := by decide +kernel

/-- Explicit `d = +164` non-dropping `S_{1103}` collision witness (`o = 697`). -/
theorem witness_d164_s1103 :
    0 < w164R1 ∧ w164R1 + 164 < 2 ^ 1103 ∧
    IsCoeffSurv 1103 w164R1 ∧ IsCoeffSurv 1103 (w164R1 + 164) ∧
    (∀ t ≤ 1103, w164R1 ≤ compIter t w164R1 ∧ w164R1 + 164 ≤ compIter t (w164R1 + 164)) ∧
    compOddCount 1103 w164R1 = 697 ∧ compOddCount 1103 (w164R1 + 164) = 697 ∧
    3 ^ 695 < 2 ^ 1103 ∧
    compIter 1103 w164R1 = w164End ∧ compIter 1103 (w164R1 + 164) = w164End ∧
    ∀ q : ℕ, compIter 1103 (2 ^ 1103 * q + w164R1) = compIter 1103 (2 ^ 1103 * q + (w164R1 + 164)) :=
  witness_pair_from_chunks14 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w164_chkA w164_chkB w164_chkR w164_chkO


def w168R1 : ℕ := 101070310695645934912752952910976212487085529994829438331111625022830879412410906963262179395055275781391427873713546392983423638241257669816309277637325020149864143834832049072542189152187114702015758914492439950554812986136173628489922617640202517122375492268507748599769674731674916616776544344915685231068643678056382671544855983634794567
def w168End : ℕ := 180064001491562089947601641469450831124746458951611578600335698669681029621511412665883329619258338071479289995594900222880730099167847901847666196206401591870303615979682851173952691160214174513767104782250991090490916221536751036023300580334701634331967918416841669831373003423471818389699295521353036035823373365593024986002500810507055681
private def w168ChunksA : List (ℕ × ℕ × ℕ) := [(80, 180056141129297752139830959210937032906307657421662552089856087858362823892224207552197833738856302420730935019164505425686462129910089348294307677949364702293960518105513788117451423450255721164616440013148773855482099596184757663725724060681387887828942032561035655846861988370193907803536754520138507692465912070466005585016677354390362785, 51), (80, 106922971857353550655930401621338598997809142098024165042504937201870545200526477910416182837393195483365079130433815852551719950615636165749481789918808246039639379453715746045958179925422925453689025218798900245720842972763143528099017347143690266355782487675287493923385528417247973840708778820379733007749706586608145099274093829228046203, 101), (80, 190482621238651801709397377442763061200516746965752824001164127047429731610240791532015357683880467323364217566820834682063282373351550087074135091535717518319967164394649350267804529878203890478186196785468823608339224129747953241103503987893925050739165848879380061718740427327667580619153675074241449678576380490641479096115164945232217363, 152), (80, 113114542066020654674675532024144202408919578762531091690309457659087185994371716524153467657082441038241436663844666850955633380957898889838652347002858632155394517481463228070309411346056782870985459825660443694406894886766448694927418172707914441788314831105180505448858851005968702853123952654005463014273808669385533630938327481978955643, 202), (80, 201512865744981849193522215600511358969545170260084415071805817175717750295449161713251833513425896813489886730774829243726862765107323057823362243705123743819766813065524956378414105164734409915731919141881243102149476618848428736290008086990962074275397091451792939655417649507638545491071790720217867516828947233569256462484102878415250081, 253), (80, 119664646469752946704609941597759023082413317355009913917339518058200762156299826493687987346860407253675821560984547293365684898639578995414657587815869894205920659456125041010344959955790777295300212210885029523307512957218879268669101440381193790588193215573221396815913173259359187436659156528103144414371136182614286362602456223900379003, 303), (80, 213181836729760505215282747913222133195456492914564370618556401409184903353956882477846590923483491914461111294180769998245362806826382173154549923542543779904886181450767581485869371391811632819972477585661976632911492093297334746365833885981516136909399443654761423029976914390867655418960228409188766938316928336400642266215685676349738742, 354), (80, 126594046646744452475981204084257210329655312798931554304840417059195098090956966979081316528318408982659019174845579315800331624994426935445894792509947664493207491509987708952324775398673147160049127007212771804332089418057054784172298531837209173022920310222613154237322560249645598935772008964170817915801585479002909891765079647299365995, 404), (80, 225526520817720996104870655582946974412506811890255208467643782692859452466669209478469394496892636220727475567075890395644036152814837748237474169234434679225605750904110770539666658471658554551722025018830080181204209894812798701290770209941446845906717770561159061873722343359629643040098720760096163384590490884813667240567390497028198134, 455), (80, 133924706412339905961116556983079964718121684810540115871222952790772730510929892943713127081316408067108332146371288661006503827949446454630556990587961685992430658441338447952789473724828701858879317286337526549791769383375050321659656118398183942295543239519515952901840947501457055324388129203217960941937027614160002271502223293094457451, 505), (80, 238586046411736823895501740870059034756100047126296355478330430896882704782702818101195580529469181489940607423551830604669503784149273673389092115319088763337174529111833451241974935051411053921695731672206453019529293119260777570446210744184489614998587270271595803714661044395612043059489516415975202303321283672079566144571529814842758902, 556), (80, 141679861436775416073235881432219124387754593815203745037593630513023342467848450503995573767089641590355948805358842656204072610132135767880864383653061164319893182112620848001260613133368783304172447317231029112859457828319958154668127995503555713547394391972799901751613707541821257947516096466963760367601513264048592912034548953265328121, 606), (80, 252401807716401513031165884237789356987232676677074930469192623573060510237197303840258947383581095670436106173910166936010012299830973102257359628617313392896667753699073467241033438351188795561881873310101676807052354058354419138098700357041974073798768516267390656494861235008676675979040615329928061149401832402005435953985792013255694550, 657), (80, 149884092894261712223822856974825098671332926051069659289127678047251637927086469802257403469081370266885977101449313887704002537456994361828591320359990025971805844851451701144847883552758676788780178059868934513367025929668146571874498638835733962144742283967969004649556230660476668825729475070967237840315508267127781403783212583414499833, 707), (14, w168End, 716)]
private def w168ChunksB : List (ℕ × ℕ × ℕ) := [(80, 131260926883258061309936769264773096988698282260392000473505088048746498617431447305552220795626244464712851628970924455325430892704455134906550297225086867972297217698919551537622087695236420729005384769585456140646450605618688336856052840236731770227298741736994993112362389521871358788778294045180972107807649899369718071477157791350574674762, 57), (80, 233840539452032215284519788345867516008208593768378848947958297660490882353551407190080191865378918522119428058258755269530611531996396294494116674552433634088691322865276336602510539496899937967217898153513194837391483581432994895952550938203250612520096300545853749210444150648521318789630099280170476087948608304912013332112443204521737383169, 108), (80, 138861830882977163446150688155774271615176708538033808696848648617576274343865537026839195751548860678732514606212388483224132850173280013477044481729538070855256062843699376345229502281210636158597737456606772410479294390586257912764454407174671361988851903833068064992961771521869666271363029129122016815682181377677638261067955245074286641103, 158), (80, 2226433531485484545961638496831230336014764068782899477740361055103813081927218496344912703894353686955706197854454577627359731837394323848694194146057266456714630287587640718107900143524435657249606805748474513237010912056224009662256371893409879957719400820643267888749888764350481978258038760088789528509951376039515458457759099827791786604536, 211), (80, 440708637384275304186233085518318342066395287358804615762039322163294719896147316666881759893862436331102382280204551556030648867289715527459693226983105627733830020174303079599591647995274154485705707163294278664400905365421513646266247686249234056440293439005071159026398399473205498988974006305116476259304907599815963883452732995094152405316, 260), (80, 261706581829349694442981942274298983481237925055406681737221525993285066835827720541695628327583710663789021753873204930590752873324759262971856144553307458628348482230545464689624427423314429944821564105205559567473530837437688960579324850113670820016378562458635194836402109918218542923973575326961576834229674831377444275011571761670129133228, 310), (80, 4196058092351876024152410327175951247686170150037370506885045648936986452715933317811454449146925571352338053603360095875463476126763680314201006145087889219867874709495458306386366837105028368795518276318584686065596898872371439812718708377774182122787709249456669089499035605955448061611394175778062499646892100445373841725923341167591911232789, 363), (80, 1816486202087798001343774031153026875099663425407778572085604794223603957363019060184908756302403716880138878851075956963542589056203907615008147909509535612680236427380103206899975635991448911996859038857684391832583348175384799791993383609568653563252792399795425447127997346024061482088691529830053398387770780490763206766317193706691405155649210, 419), (80, 3236059073247042525056151283988736921776439880679766192567833146988049847515157086570075843982224226116050019256744213229289479861377895069548930769247164409783048938388251364172016693410590735017086026846866069322642355789148630974542041700820296237358823965029409191033287648689393302425573815005589159462294186790539023563848113474541393390531943, 470), (80, 23724359966826777321293914719881666509921102099132749906239532418027016891819697745299949323073957739864039714733234672431319133609760591098439279211685648788501113850907782039492796901932230048194894419322833815715962570956740039331043102405883090825828598251163692508702418327040612979549383923962452126981318630765601922389804349701803865805758, 516), (80, 4696089151522215904735160765545371981104317227586891164879977871343342278237939568685832611561541899266500975917770681791709842983410153713317500105825624128765606256508217820795792646616923774340737086504039614783395076466409884919092766077783309092017193240755820204515673336838831843539932151615639906936272826517542100423601421345550025226629, 565), (80, 25098162413940454631125516688073321227917563030581897822174598864490546048151949461431303906118628738806785263022902900018582850667077454872791482970988826075776117531704445360879313834736879855984236524905525114255714375913395627224994870019468383987780274354805584195593113449911010381628633940833229257839505270186416088588184243424093087154648, 617), (80, 4968024781281930980992438099452407913579700775034865856425118409788550022998754531487816861351026706081193877821073815801485072097573043571731609570074579512385111396058863055705261167066449063044520912362731304593211484930590031895196719127657175694581160705691050291788353688675783013295456431538974027603676267168672995882302344196911836519653, 666), (80, 36421834573305596070388954244882498977133901030409927207258025765482148016282012161948549042986772974853292435652183274712072616602049629924347690847477576311148820298902763378198035703320358459673583268548151086748187300909359616965503169237083352801172375004216468129842164050495830524652262442245038795196668508912050881119320657769723460186, 712), (14, w168End, 716)]
private theorem w168_chkA : trajCheckChunks14 w168R1 0 w168R1 0 w168ChunksA = true := by decide +kernel
private theorem w168_chkB : trajCheckChunks14 (w168R1 + 168) 0 (w168R1 + 168) 0 w168ChunksB = true := by decide +kernel
private theorem w168_chkR : Nat.ble (w168R1 + 168 + 1) (fastPow12 2 1134) = true := by decide +kernel
private theorem w168_chkO : Nat.ble (fastPow12 3 715 + 1) (fastPow12 2 1134) = true := by decide +kernel

/-- Explicit `d = +168` non-dropping `S_{1134}` collision witness (`o = 716`). -/
theorem witness_d168_s1134 :
    0 < w168R1 ∧ w168R1 + 168 < 2 ^ 1134 ∧
    IsCoeffSurv 1134 w168R1 ∧ IsCoeffSurv 1134 (w168R1 + 168) ∧
    (∀ t ≤ 1134, w168R1 ≤ compIter t w168R1 ∧ w168R1 + 168 ≤ compIter t (w168R1 + 168)) ∧
    compOddCount 1134 w168R1 = 716 ∧ compOddCount 1134 (w168R1 + 168) = 716 ∧
    3 ^ 715 < 2 ^ 1134 ∧
    compIter 1134 w168R1 = w168End ∧ compIter 1134 (w168R1 + 168) = w168End ∧
    ∀ q : ℕ, compIter 1134 (2 ^ 1134 * q + w168R1) = compIter 1134 (2 ^ 1134 * q + (w168R1 + 168)) :=
  witness_pair_from_chunks14 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w168_chkA w168_chkB w168_chkR w168_chkO


/-- **Complete `42`-Point `{4, 8, ..., 168}` `4ℤ` Witness Ladder**:
Extends `four_z_witness_quadragesimal` (`d = 4..160`, `40` points) with the `2` new certified
witnesses `d = +164 (S_{1103})` and `d = +168 (S_{1134})`. -/
theorem four_z_witness_42pt_168 :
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
    (IsCoeffSurv 1103 w164R1 ∧ IsCoeffSurv 1103 (w164R1 + 164) ∧ compIter 1103 w164R1 = compIter 1103 (w164R1 + 164)) ∧
    (IsCoeffSurv 1134 w168R1 ∧ IsCoeffSurv 1134 (w168R1 + 168) ∧ compIter 1134 w168R1 = compIter 1134 (w168R1 + 168)) := by
  have hq := four_z_witness_quadragesimal
  have h164 := witness_d164_s1103
  have h168 := witness_d168_s1134
  exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1, hq.2.2.2.2.2.1, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ⟨h164.2.2.1, h164.2.2.2.1, h164.2.2.2.2.2.2.2.2.1.trans h164.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h168.2.2.1, h168.2.2.2.1, h168.2.2.2.2.2.2.2.2.1.trans h168.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end FortyTwoPointWitnessLadder168

/-!
## §4. Master Capstone
-/

section MasterCapstone

open scoped BigOperators
open SyracusePrimeModulusSpectralGapAndSingularity
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open TerrasCramerBallotSurvivalLaw
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder

/-- **Phase 23 Wave 1 Master Capstone**:
synthesizes:
1. **Exact 1D `2`-Power Fourier Transfer & Wall 0 ↔ Wall 1 Terras–Cramér Duality (`[IF2]`)**:
   exact 1D two-term recurrence (`twoPowChar_step_eq`), closed finite-period transfer
   (`twoPowChar_period_transfer`), exact infinite transfer series (`twoPowChar_tsum_transfer`),
   conjugate `±2^e` orbit symmetry (`syrCharFun_neg_twoZPow3`), exact Wall 0 ↔ Wall 1 duality
   `cramerFourierRate = terrasBallotRate ^ (log₂ 3) = rhoCramer ^ (log₂ 3)`, saddle-point
   optimality (`cramerFourierRate_saddle_min`), universal constructive-cone `m`-fold `Geom(1/2)`
   Cramér–Chernoff bound (`geom_sum_lower_tail_le_cramerFourierRate`), and 6-digit enclosure
   `946503/1000000 < cramerFourierRate < 946506/1000000`.
2. **Opening `k_min = 5` Prime Tier (`89..127`) → ALL `29/29` Primes `5 ≤ p ≤ 127`**:
   exact orders `syrOrder_89_to_127`, strict `k = 5` Frobenius contraction bounds
   `syrCent_gram_trace_lt_k5_89_to_127`, and unified **`all_primes_le_127_chiSq_tv_kl_contraction`**.
3. **Complete `42`-Point `{4..168}` `4ℤ` Witness Ladder (`IE3` + `IF3`)**:
   `witness_d164_s1103`, `witness_d168_s1134`, and **`four_z_witness_42pt_168`**. -/
theorem two_power_fourier_transfer_terras_cramer_duality_and_kmin5_tier_master :
    (∀ (m : ℕ) (e : ℤ),
      twoPowChar (m + 1) (e + 1) =
        (1 / 2 : ℂ) * twoPowChar (m + 1) e +
        (1 / 2 : ℂ) * e3 (m + 1) (twoZPow3 (m + 1) e) * twoPowChar m e) ∧
    (∀ (m : ℕ) (e : ℤ),
      HasSum
        (fun j : ℕ =>
          (1 / 2 : ℂ) ^ (j + 1) *
            e3 (m + 1) (twoZPow3 (m + 1) (e - ((j + 1 : ℕ) : ℤ))) *
            twoPowChar m (e - ((j + 1 : ℕ) : ℤ)))
        (twoPowChar (m + 1) e)) ∧
    (cramerFourierRate = terrasBallotRate ^ (Real.log 3 / Real.log 2) ∧
      cramerFourierRate = rhoCramer ^ (Real.log 3 / Real.log 2)) ∧
    ((946503 : ℝ) / 1000000 < cramerFourierRate ∧ cramerFourierRate < (946506 : ℝ) / 1000000) ∧
    (∀ {m P S : ℕ}, 2 ^ S ≤ 3 ^ m →
      ∑ a ∈ (Finset.univ : Finset (Fin m → Fin P)).filter (fun a => ∑ i : Fin m, ((a i).val + 1) ≤ S),
        ((1 / 2 : ℝ) ^ (∑ i : Fin m, ((a i).val + 1))) ≤ cramerFourierRate ^ m) ∧
    (syrOrder 89 = 11 ∧ syrOrder 97 = 48 ∧ syrOrder 101 = 100 ∧ syrOrder 103 = 51 ∧
      syrOrder 107 = 106 ∧ syrOrder 109 = 36 ∧ syrOrder 113 = 28 ∧ syrOrder 127 = 7) ∧
    ((gramMat (syrCenteredR 89  3 11  ^ 5)).trace < (33 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 97  3 48  ^ 5)).trace < (37 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 101 3 100 ^ 5)).trace < (38 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 103 3 51  ^ 5)).trace < (41 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 107 3 106 ^ 5)).trace < (40 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 109 3 36  ^ 5)).trace < (40 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 113 3 28  ^ 5)).trace < (44 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 127 3 7   ^ 5)).trace < (51 : ℝ) / 100) ∧
    (∀ (p : ℕ) [NeZero p], Nat.Prime p → 5 ≤ p → p ≤ 127 →
      ∃ (k : ℕ) (r : ℝ), 1 ≤ k ∧ k ≤ 5 ∧ 0 < r ∧ r ≤ (97 : ℝ) / 100 ∧
        ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
          (∀ t : ℕ,
            chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
            tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
            klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
          Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
          Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0)) ∧
    ((IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463) ∧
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
    (IsCoeffSurv 1103 w164R1 ∧ IsCoeffSurv 1103 (w164R1 + 164) ∧ compIter 1103 w164R1 = compIter 1103 (w164R1 + 164)) ∧
    (IsCoeffSurv 1134 w168R1 ∧ IsCoeffSurv 1134 (w168R1 + 168) ∧ compIter 1134 w168R1 = compIter 1134 (w168R1 + 168))) :=
  ⟨
    twoPowChar_step_eq,
    fun m e => (twoPowChar_tsum_transfer m e).1,
    cramerFourierRate_eq_terrasBallotRate_rpow,
    cramerFourierRate_bounds.1,
    fun hcone => geom_sum_lower_tail_le_cramerFourierRate hcone,
    syrOrder_89_to_127,
    syrCent_gram_trace_lt_k5_89_to_127,
    all_primes_le_127_chiSq_tv_kl_contraction,
    four_z_witness_42pt_168
  ⟩

end MasterCapstone

end TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier
end
