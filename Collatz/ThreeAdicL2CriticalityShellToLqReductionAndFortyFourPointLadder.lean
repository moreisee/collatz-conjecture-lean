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
public import Collatz.TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier
public import Collatz.UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
public import Collatz.UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
public import Collatz.UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 3-Adic Syracuse `L^2` Criticality (`q_c = 2`), Unconditional `L^2`-Shell `⇒ L^q (∀ q ∈ (1, 2))` Reduction, Sharp `a = 4` Constructive-Cone Phase Transition, and `44`-Point `4ℤ` Ladder

This module establishes four major Phase 23 Wave 2A pillars:

1. **§1 Exact `3`-Adic Syracuse Density Functional Equation, `L^2` Criticality (`q_c = 2`), and Parseval Shell-Energy Identity (`[IG3A]`)**:
   - Derives the exact pointwise functional equation of Tao's `syrMeasure` (`syrMeasure_inv2_mul_eq`)
     directly from `syrCharFun_two_mul` and `dft3_inversion`.
   - Defines the normalized `3`-adic density `syrDens n i := (3/2) · 3^n · syrMeasure (n+1) (3i + 2)`
     on `ZMod (3^n)` (`E[h_n] = 1`), the source `syrDensRhs n i := (3/4) · 3^(n+1) · syrMeasure (n+1) (2i + 1)`,
     the `L^q` moments `syrDensMoment n q`, the cross-correlation `syrDensCross n`, the primitive
     `L^2` Fourier shell energy `shellL2 n := ∑_{3 ∤ ξ} ‖syrCharFun (n+2) ξ‖^2`, and the exact
     `L^q` Lyapunov function `lyapunovPhi q := (1/3)(3/4)^q + (1/3)(3/2)^q + (1/4)^q`.
   - Proves exact criticality at `q_c = 2` (`lyapunovPhi_criticality`: `Φ(1) = Φ(2) = 1`, `Φ(q) < 1`
     for all `q ∈ (1, 2)`, `Φ(q) > 1` for all `q > 2`), exact `L^q` source moments (`syrDensRhs_moment_eq`),
     exact Parseval bridge (`syrCharFun_sum_norm_sq_eq`: `∑ |F_{n+1}|^2 = (5/3) E[h_n^2]`), and the
     **Exact `L^2` Criticality & Shell-Energy Identity (`syrDens_l2_increment_eq_shell`)**:
     `E[h_{n+1}^2] - E[h_n^2] = (8/15) E[rhs_n(i) · h_{n+1}(4i + 2)] = (3/5) shellL2 n`
     (plus exact rational `k = 2` witness `h_2 = (8/7, 2/7, 11/7)`, `E[h_2^2] = 9/7`, `Δ = 2/7`, `shellL2 = 10/21`).
2. **§2 Sharp Sub-Parallelogram Lemma & Unconditional `L^2`-Shell `⇒ L^q (∀ q ∈ (1, 2))` Reduction (`[IH1A]`)**:
   - Proves the sharp sub-parallelogram inequality (`sub_parallelogram_rpow_le`):
     `∀ x y ≥ 0, ∀ q ∈ [1, 2], (x + y)^q ≤ x^q + y^q + (2^q - 2)(x y)^(q/2)`
     via strict concavity of `q ↦ log(sinh(q u))` on `[1, 2]`.
   - Proves the unconditional `∀ q ∈ (1, 2)` contraction (`syrDens_lq_contraction_of_shellL2`):
     `E[h_{n+1}^q] ≤ κ_q E[h_n^q] + ((1 - 2^(1-q)) / (1 - 4^(-q))) ((9/8) shellL2 n)^(q/2)` with `κ_q < 1`,
     and the uniform boundedness corollary (`syrDens_lq_uniform_bound_of_shellL2_bound`):
     uniformly bounded `L^2` Fourier shell energy (`∀ n, shellL2 n ≤ C`) unconditionally implies
     `∀ q ∈ (1, 2), ∀ n, E[h_n^q] ≤ max 1 (((1 - 2^(1-q)) / (1 - Φ(q))) ((9/8) C)^(q/2))`.
3. **§3 Sharp `a = 4` (`log₂ a = 2`) Constructive-Cone Fourier Mixing Phase Transition (`[IH1B]`)**:
   - Proves the exact negative-binomial / Binomial `(2m, 1/2)` coupling identity and the sharp
     central-binomial lower bound `C(2m, m) / 4^m ≥ 1 / (2 √m)` (`∀ m ≥ 1`).
   - Proves `cone_mass_phase_transition_at_four`: for `a = 3`, `constructiveConeMass 3 m ≤ cramerFourierRate^m < (946506/1000000)^m → 0`
     exponentially; whereas for EVERY `a ≥ 4`, `constructiveConeMass a m ≥ 1/2 + 1/(4 √m) > 1/2`
     for all `m ≥ 1`, with the exact CLT peak `geomPeakMass m ≥ 1/(4 √m)` inside the cone and
     vanishing zero-phase ratio `(2^(2m) / a^m) = (4/a)^m → 0` for every `a ≥ 5`.
4. **§4 Complete `44`-Point `{4, 8, ..., 176}` `4ℤ` Witness Ladder (`Reports IG4B + IH4A`)**:
   - Certifies `d = +172 (S_{1166}, o = 737)` and `d = +176 (S_{1193}, o = 754)`, assembling
     **`four_z_witness_44pt_176`**.
5. **§5 Master Capstone**:
   - `three_adic_l2_criticality_shell_to_lq_reduction_and_44pt_ladder_master`.
-/

@[expose] public section

namespace ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder

/-!
## §1. Exact `3`-Adic Syracuse Density, `L^2` Criticality (`q_c = 2`), and Parseval Shell-Energy Identity
-/

section ThreeAdicL2Criticality

open scoped BigOperators

private theorem three_pow_pos_w2 (n : ℕ) : 0 < 3 ^ n := Nat.pow_pos (by decide)

private def zmodThreeEquiv (n : ℕ) : Fin 3 × ZMod (3 ^ n) ≃ ZMod (3 ^ (n + 1)) where
  toFun p := ((3 * p.2.val + p.1.val : ℕ) : ZMod (3 ^ (n + 1)))
  invFun z := (⟨z.val % 3, Nat.mod_lt _ (by decide)⟩, ((z.val / 3 : ℕ) : ZMod (3 ^ n)))
  left_inv := by
    rintro ⟨r, j⟩
    have hlt : 3 * j.val + r.val < 3 ^ (n + 1) := by
      have hj := ZMod.val_lt j
      have hr := r.isLt
      rw [pow_succ']
      omega
    have hval : (((3 * j.val + r.val : ℕ) : ZMod (3 ^ (n + 1))).val) = 3 * j.val + r.val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    apply Prod.ext
    · apply Fin.ext
      dsimp only
      rw [hval]
      have hr := r.isLt
      omega
    · dsimp only
      rw [hval]
      have hr := r.isLt
      have hdiv : (3 * j.val + r.val) / 3 = j.val := by omega
      rw [hdiv, ZMod.natCast_zmod_val]
  right_inv := by
    intro z
    have hlt : z.val / 3 < 3 ^ n := by
      have hz : z.val < 3 * 3 ^ n := by simpa [pow_succ'] using ZMod.val_lt z
      omega
    have hval : (((z.val / 3 : ℕ) : ZMod (3 ^ n)).val) = z.val / 3 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    dsimp only
    rw [hval, Nat.div_add_mod, ZMod.natCast_zmod_val]

private def mulTwoEquiv3 (m : ℕ) : ZMod (3 ^ m) ≃ ZMod (3 ^ m) where
  toFun x := 2 * x
  invFun x := inv2ModThreePow m * x
  left_inv x := by dsimp only; rw [← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]

private def affineTwoAddOneEquiv3 (m : ℕ) : ZMod (3 ^ m) ≃ ZMod (3 ^ m) where
  toFun i := 2 * i + 1
  invFun x := inv2ModThreePow m * (x - 1)
  left_inv i := by
    dsimp only
    have : (2 * i + 1) - 1 = 2 * i := by ring
    rw [this, ← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]; ring

private def affineFourAddTwoEquiv3 (m : ℕ) : ZMod (3 ^ m) ≃ ZMod (3 ^ m) where
  toFun i := 4 * i + 2
  invFun x := inv2ModThreePow m ^ 2 * (x - 2)
  left_inv i := by
    have h4 : inv2ModThreePow m ^ 2 * (4 : ZMod (3 ^ m)) = 1 := by
      calc inv2ModThreePow m ^ 2 * (4 : ZMod (3 ^ m))
          = (2 * inv2ModThreePow m) ^ 2 := by ring
        _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]
    calc inv2ModThreePow m ^ 2 * (4 * i + 2 - 2)
        = (inv2ModThreePow m ^ 2 * 4) * i := by ring
      _ = i := by rw [h4, one_mul]
  right_inv x := by
    have h4 : (4 : ZMod (3 ^ m)) * inv2ModThreePow m ^ 2 = 1 := by
      calc (4 : ZMod (3 ^ m)) * inv2ModThreePow m ^ 2
          = (2 * inv2ModThreePow m) ^ 2 := by ring
        _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]
    calc 4 * (inv2ModThreePow m ^ 2 * (x - 2)) + 2
        = (4 * inv2ModThreePow m ^ 2) * (x - 2) + 2 := by ring
      _ = x := by rw [h4, one_mul]; ring

private theorem three_mul_cast_mod3_eq (n : ℕ) (j : ZMod (3 ^ n)) (r : Fin 3) :
    (((3 * j.val + r.val : ℕ) : ZMod (3 ^ (n + 1))).val) = 3 * j.val + r.val := by
  have hlt : 3 * j.val + r.val < 3 ^ (n + 1) := by
    have hj := ZMod.val_lt j
    have hr := r.isLt
    rw [pow_succ']
    omega
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem three_mul_zmod_eq (n : ℕ) (j : ZMod (3 ^ n)) (r : ℕ) :
    ((3 * j.val + r : ℕ) : ZMod (3 ^ (n + 1))) = 3 * (j.val : ZMod (3 ^ (n + 1))) + (r : ZMod (3 ^ (n + 1))) := by
  push_cast; rfl

private theorem three_mul_two_mul_val (n : ℕ) (j : ZMod (3 ^ n)) :
    (3 : ZMod (3 ^ (n + 1))) * (((2 * j : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) =
      2 * (3 * (j.val : ZMod (3 ^ (n + 1)))) := by
  have hmod : (3 * ((2 * j : ZMod (3 ^ n)).val) : ℕ) % 3 ^ (n + 1) = (3 * (2 * j.val)) % 3 ^ (n + 1) := by
    have h1 : (2 * j : ZMod (3 ^ n)).val = (2 * j.val) % (3 ^ n) := by
      have h2 : (2 * j : ZMod (3 ^ n)) = ((2 * j.val : ℕ) : ZMod (3 ^ n)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h2, ZMod.val_natCast]
    rw [h1, ← Nat.mul_mod_mul_left 3 (2 * j.val) (3 ^ n), ← pow_succ', Nat.mod_mod]
  have hz : ((3 * (2 * j : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) =
      ((3 * (2 * j.val) : ℕ) : ZMod (3 ^ (n + 1))) := by
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (3 * (2 * j.val)), hmod]
  push_cast at hz
  rw [hz]; ring

private theorem three_mul_val_of_mod3 (n : ℕ) (a : ℕ) :
    (3 : ZMod (3 ^ (n + 1))) * ((((a : ZMod (3 ^ n)).val : ℕ)) : ZMod (3 ^ (n + 1))) =
      (3 : ZMod (3 ^ (n + 1))) * (a : ZMod (3 ^ (n + 1))) := by
  have hmod : (3 * (a : ZMod (3 ^ n)).val) % 3 ^ (n + 1) = (3 * a) % 3 ^ (n + 1) := by
    rw [ZMod.val_natCast, ← Nat.mul_mod_mul_left 3 a (3 ^ n), ← pow_succ', Nat.mod_mod]
  have hz : ((3 * (a : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) =
      ((3 * a : ℕ) : ZMod (3 ^ (n + 1))) := by
    rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (3 * a), hmod]
  push_cast at hz
  exact hz

/-- **Exact Pointwise Functional Equation of Tao's `3`-Adic Syracuse Measure `syrMeasure`**
(derived directly from `syrCharFun_two_mul`, `syrCharFun_three_mul`, and `dft3_inversion`):
for every `n : ℕ` and every `z : ZMod (3^(n + 1))`,
`μ_{n+1}(2⁻¹ z) = (1/2) μ_{n+1}(z) + (1/2) · 1_{z.val % 3 = 1} · μ_n(⌊z.val / 3⌋)`. -/
theorem syrMeasure_inv2_mul_eq (n : ℕ) (z : ZMod (3 ^ (n + 1))) :
    syrMeasure (n + 1) (inv2ModThreePow (n + 1) * z) =
      (1 / 2 : ℝ) * syrMeasure (n + 1) z +
      if z.val % 3 = 1 then (1 / 2 : ℝ) * syrMeasure n ((z.val / 3 : ℕ) : ZMod (3 ^ n)) else 0 := by
  let fL : ZMod (3 ^ (n + 1)) → ℂ := fun x => (syrMeasure (n + 1) (inv2ModThreePow (n + 1) * x) : ℂ)
  let fR : ZMod (3 ^ (n + 1)) → ℂ := fun x =>
    ((1 / 2 : ℝ) * syrMeasure (n + 1) x +
      if x.val % 3 = 1 then (1 / 2 : ℝ) * syrMeasure n ((x.val / 3 : ℕ) : ZMod (3 ^ n)) else 0 : ℝ)
  have hdft_eq : ∀ ξ : ZMod (3 ^ (n + 1)), dft3 (n + 1) fL ξ = dft3 (n + 1) fR ξ := by
    intro ξ
    have hL : dft3 (n + 1) fL ξ = syrCharFun (n + 1) (2 * ξ) := by
      unfold dft3 syrCharFun
      dsimp only [fL]
      refine (Fintype.sum_equiv (mulTwoEquiv3 (n + 1)) _ _ fun y => ?_).symm
      dsimp only [mulTwoEquiv3, Equiv.coe_fn_mk]
      have hinv : inv2ModThreePow (n + 1) * (2 * y) = y := by
        rw [← mul_assoc, mul_comm (inv2ModThreePow (n + 1)) 2, two_mul_inv2ModThreePow, one_mul]
      rw [hinv]
      congr 2; ring
    have hR : dft3 (n + 1) fR ξ =
        (1 / 2 : ℂ) * syrCharFun (n + 1) ξ +
        (1 / 2 : ℂ) * e3 (n + 1) ξ * syrCharFun (n + 1) (3 * ξ) := by
      unfold dft3
      have hsplit : ∀ x : ZMod (3 ^ (n + 1)),
          fR x * e3 (n + 1) (ξ * x) =
            (1 / 2 : ℂ) * ((syrMeasure (n + 1) x : ℂ) * e3 (n + 1) (ξ * x)) +
            (if x.val % 3 = 1 then
              (1 / 2 : ℂ) * (syrMeasure n ((x.val / 3 : ℕ) : ZMod (3 ^ n)) : ℂ) * e3 (n + 1) (ξ * x)
            else 0) := by
        intro x
        dsimp only [fR]
        by_cases h1 : x.val % 3 = 1
        · simp only [h1, ↓reduceIte]; push_cast; ring
        · simp only [h1, ↓reduceIte, add_zero]; push_cast; ring
      simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [syrCharFun_three_mul]
      unfold syrCharFun
      rw [Finset.mul_sum]
      -- Reindex LHS via zmodThreeEquiv n
      have hsum_ind :
          ∑ x : ZMod (3 ^ (n + 1)),
            (if x.val % 3 = 1 then
              (1 / 2 : ℂ) * (syrMeasure n ((x.val / 3 : ℕ) : ZMod (3 ^ n)) : ℂ) * e3 (n + 1) (ξ * x)
            else 0) =
          ∑ p : Fin 3 × ZMod (3 ^ n),
            (if (zmodThreeEquiv n p).val % 3 = 1 then
              (1 / 2 : ℂ) * (syrMeasure n (((zmodThreeEquiv n p).val / 3 : ℕ) : ZMod (3 ^ n)) : ℂ) *
                e3 (n + 1) (ξ * zmodThreeEquiv n p)
            else 0) :=
        (Fintype.sum_equiv (zmodThreeEquiv n) _ _ fun _ => rfl).symm
      rw [hsum_ind, Fintype.sum_prod_type, Fin.sum_univ_three]
      have hr0 : ∀ j : ZMod (3 ^ n), (zmodThreeEquiv n (0, j)).val % 3 ≠ 1 := by
        intro j; dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]
        rw [three_mul_cast_mod3_eq n j 0]; simp
      have hr2 : ∀ j : ZMod (3 ^ n), (zmodThreeEquiv n (2, j)).val % 3 ≠ 1 := by
        intro j; dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]
        rw [three_mul_cast_mod3_eq n j 2]; simp
      have h0 : ∑ j : ZMod (3 ^ n),
          (if (zmodThreeEquiv n (0, j)).val % 3 = 1 then
            (1 / 2 : ℂ) * (syrMeasure n (((zmodThreeEquiv n (0, j)).val / 3 : ℕ) : ZMod (3 ^ n)) : ℂ) *
              e3 (n + 1) (ξ * zmodThreeEquiv n (0, j))
          else 0) = 0 := Finset.sum_eq_zero fun j _ => by simp [hr0 j]
      have h2 : ∑ j : ZMod (3 ^ n),
          (if (zmodThreeEquiv n (2, j)).val % 3 = 1 then
            (1 / 2 : ℂ) * (syrMeasure n (((zmodThreeEquiv n (2, j)).val / 3 : ℕ) : ZMod (3 ^ n)) : ℂ) *
              e3 (n + 1) (ξ * zmodThreeEquiv n (2, j))
          else 0) = 0 := Finset.sum_eq_zero fun j _ => by simp [hr2 j]
      rw [h0, h2, zero_add, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv1 : (zmodThreeEquiv n (1, j)).val = 3 * j.val + 1 := three_mul_cast_mod3_eq n j 1
      have hmod1 : (zmodThreeEquiv n (1, j)).val % 3 = 1 := by rw [hv1]; omega
      have hdiv1 : (zmodThreeEquiv n (1, j)).val / 3 = j.val := by rw [hv1]; omega
      simp only [hmod1, ↓reduceIte, hdiv1, ZMod.natCast_zmod_val]
      have he : e3 (n + 1) (ξ * zmodThreeEquiv n (1, j)) =
          e3 (n + 1) ξ * e3 n (projThree n ξ * j) := by
        have hx : zmodThreeEquiv n (1, j) = 3 * (j.val : ZMod (3 ^ (n + 1))) + 1 := by
          dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]; simp
        rw [hx, mul_add, mul_one, e3_add, mul_comm (e3 (n + 1) (ξ * _))]
        congr 1
        have h3 : ξ * (3 * (j.val : ZMod (3 ^ (n + 1)))) = 3 * (ξ * (j.val : ZMod (3 ^ (n + 1)))) := by ring
        rw [h3, e3_three_mul, map_mul]
        have hpj : projThree n (j.val : ZMod (3 ^ (n + 1))) = j := by
          simp [projThree]
        rw [hpj]
      rw [he]; ring
    rw [hL, hR]
    exact syrCharFun_two_mul (n + 1) ξ
  have hC : fL z = fR z := by
    rw [dft3_inversion (n + 1) fL z, dft3_inversion (n + 1) fR z]
    congr 1
    refine Finset.sum_congr rfl fun ξ _ => by rw [hdft_eq ξ]
  exact Complex.ofReal_injective hC

/-- Exact half-weight relation linking the `3j + 1` and `3(2j) + 2` fibers of `syrMeasure`:
`μ_{n+1}(3j + 1) = (1/2) · μ_{n+1}(3(2j) + 2)`. -/
theorem syrMeasure_three_mul_add_one_eq_half (n : ℕ) (j : ZMod (3 ^ n)) :
    syrMeasure (n + 1) (3 * (j.val : ZMod (3 ^ (n + 1))) + 1) =
      (1 / 2 : ℝ) * syrMeasure (n + 1) (3 * (((2 * j : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) + 2) := by
  let z : ZMod (3 ^ (n + 1)) := 3 * (((2 * j : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) + 2
  have hz_eq : z = 2 * (3 * (j.val : ZMod (3 ^ (n + 1))) + 1) := by
    dsimp only [z]
    rw [three_mul_two_mul_val n j]; ring
  have hinv : inv2ModThreePow (n + 1) * z = 3 * (j.val : ZMod (3 ^ (n + 1))) + 1 := by
    rw [hz_eq, ← mul_assoc, mul_comm (inv2ModThreePow (n + 1)) 2, two_mul_inv2ModThreePow, one_mul]
  have hval : z.val = 3 * (2 * j : ZMod (3 ^ n)).val + 2 := by
    have h := three_mul_cast_mod3_eq n (2 * j) 2
    simpa [z, three_mul_zmod_eq] using h
  have hne1 : z.val % 3 ≠ 1 := by rw [hval]; omega
  have h := syrMeasure_inv2_mul_eq n z
  rw [hinv] at h
  simp only [hne1, ↓reduceIte, add_zero] at h
  exact h

/-- Normalized `3`-adic Syracuse density on `ZMod (3^n)` (representing level `k = n + 1`):
`h_n(i) = (3/2) · 3^n · μ_{n+1}(3i + 2)` with exact unit mean `E[h_n] = 1`. -/
noncomputable def syrDens (n : ℕ) (i : ZMod (3 ^ n)) : ℝ :=
  (3 / 2 : ℝ) * ((3 ^ n : ℕ) : ℝ) * syrMeasure (n + 1) (3 * (i.val : ZMod (3 ^ (n + 1))) + 2)

/-- Source term `rhs_n(i) = (3/4) · 3^(n+1) · μ_{n+1}(2i + 1)` on `ZMod (3^(n+1))` in the exact
`3`-adic functional equation `h_{n+1}(i) = rhs_n(i) + (1/4) h_{n+1}(4i + 2)`. -/
noncomputable def syrDensRhs (n : ℕ) (i : ZMod (3 ^ (n + 1))) : ℝ :=
  (3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (2 * i + 1)

/-- Normalized `L^q` moment `E[h_n^q] = 3^{-n} ∑_{i ∈ ZMod (3^n)} h_n(i)^q`. -/
noncomputable def syrDensMoment (n : ℕ) (q : ℝ) : ℝ :=
  (((3 ^ n : ℕ) : ℝ)⁻¹) * ∑ i : ZMod (3 ^ n), (syrDens n i) ^ q

/-- Exact cross-correlation `E[rhs_n(i) · h_{n+1}(4i + 2)]` on `ZMod (3^(n+1))`. -/
noncomputable def syrDensCross (n : ℕ) : ℝ :=
  (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) * ∑ i : ZMod (3 ^ (n + 1)), syrDensRhs n i * syrDens (n + 1) (4 * i + 2)

/-- Exact primitive `L^2` Fourier shell energy at level `k = n + 2`:
`shellL2 n = ∑_{ξ ∈ ZMod (3^(n+2)), ξ.val % 3 ≠ 0} ‖syrCharFun (n+2) ξ‖^2`
(equivalently `¬ (3 ∣ ξ)` by `zmod_three_dvd_iff_val_mod3`). -/
noncomputable def shellL2 (n : ℕ) : ℝ :=
  ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 2)))).filter (fun ξ => ξ.val % 3 ≠ 0),
    ‖syrCharFun (n + 2) ξ‖ ^ 2

/-- Exact `L^q` Lyapunov function `Φ(q) = (1/3)(3/4)^q + (1/3)(3/2)^q + (1/4)^q` with critical
roots `q = 1` and `q_c = 2`. -/
noncomputable def lyapunovPhi (q : ℝ) : ℝ :=
  (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ q + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q + (1 / 4 : ℝ) ^ q

theorem syrDens_nonneg (n : ℕ) (i : ZMod (3 ^ n)) : 0 ≤ syrDens n i := by
  unfold syrDens
  exact mul_nonneg (by positivity) (syrMeasure_nonneg _ _)

theorem syrDensRhs_nonneg (n : ℕ) (i : ZMod (3 ^ (n + 1))) : 0 ≤ syrDensRhs n i := by
  unfold syrDensRhs
  exact mul_nonneg (by positivity) (syrMeasure_nonneg _ _)

theorem syrDens_zero_eval (i : ZMod (3 ^ 0)) : syrDens 0 i = 1 := by
  have hi : i = 0 := Subsingleton.elim (α := ZMod 1) i 0
  subst hi
  unfold syrDens
  have h2 : (3 * ((0 : ZMod (3 ^ 0)).val : ZMod (3 ^ 1)) + 2) = (2 : ZMod 3) := by decide
  rw [h2, syrMeasure_one_eval.2.2]
  norm_num

theorem syrDensMoment_zero (q : ℝ) : syrDensMoment 0 q = 1 := by
  unfold syrDensMoment
  have hsum : ∑ i : ZMod (3 ^ 0), (syrDens 0 i) ^ q = 1 := by
    change ∑ i : Fin 1, (syrDens 0 i) ^ q = 1
    rw [Fin.sum_univ_one]
    change (syrDens 0 0) ^ q = 1
    rw [syrDens_zero_eval, Real.one_rpow]
  rw [hsum]; norm_num

/-- Exact unit mean of `syrDens n`: `E[h_n] = 3^{-n} ∑_i h_n(i) = 1` for EVERY `n : ℕ`. -/
theorem syrDens_mean_eq_one (n : ℕ) :
    (((3 ^ n : ℕ) : ℝ)⁻¹) * ∑ i : ZMod (3 ^ n), syrDens n i = 1 := by
  have hsum1 := syrMeasure_sum_eq_one (n + 1)
  have hsplit : ∑ x : ZMod (3 ^ (n + 1)), syrMeasure (n + 1) x =
      ∑ p : Fin 3 × ZMod (3 ^ n), syrMeasure (n + 1) (zmodThreeEquiv n p) :=
    (Fintype.sum_equiv (zmodThreeEquiv n) _ _ fun _ => rfl).symm
  rw [hsplit, Fintype.sum_prod_type, Fin.sum_univ_three] at hsum1
  have hr0 : ∑ j : ZMod (3 ^ n), syrMeasure (n + 1) (zmodThreeEquiv n (0, j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => syrMeasure_zero_of_three_dvd (by omega) ?_
    refine ⟨(j.val : ZMod (3 ^ (n + 1))), ?_⟩
    dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]; simp
  have hr1 : ∑ j : ZMod (3 ^ n), syrMeasure (n + 1) (zmodThreeEquiv n (1, j)) =
      (1 / 2 : ℝ) * ∑ j : ZMod (3 ^ n), syrMeasure (n + 1) (zmodThreeEquiv n (2, j)) := by
    have hterm : ∀ j : ZMod (3 ^ n),
        syrMeasure (n + 1) (zmodThreeEquiv n (1, j)) =
          (1 / 2 : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (2, 2 * j)) := by
      intro j
      dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]
      simpa [three_mul_zmod_eq] using syrMeasure_three_mul_add_one_eq_half n j
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (mulTwoEquiv3 n) _ _ fun _ => rfl
  rw [hr0, zero_add, hr1] at hsum1
  have hS2 : ∑ j : ZMod (3 ^ n), syrMeasure (n + 1) (zmodThreeEquiv n (2, j)) = 2 / 3 := by linarith
  have h3ne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_w2 n).ne'
  unfold syrDens
  rw [← Finset.mul_sum]
  have hcongr : ∑ i : ZMod (3 ^ n), syrMeasure (n + 1) (3 * (i.val : ZMod (3 ^ (n + 1))) + 2) =
      ∑ j : ZMod (3 ^ n), syrMeasure (n + 1) (zmodThreeEquiv n (2, j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]; push_cast; rfl
  rw [hcongr, hS2]
  field_simp [h3ne]

/-- **Exact `3`-Adic Functional Equation for `syrDens`**:
for EVERY `n : ℕ` and EVERY `i : ZMod (3^(n + 1))`,
`h_{n+1}(i) = rhs_n(i) + (1/4) · h_{n+1}(4i + 2)`. -/
theorem syrDens_recurrence (n : ℕ) (i : ZMod (3 ^ (n + 1))) :
    syrDens (n + 1) i = syrDensRhs n i + (1 / 4 : ℝ) * syrDens (n + 1) (4 * i + 2) := by
  let j : ZMod (3 ^ (n + 1)) := 2 * i + 1
  let z : ZMod (3 ^ (n + 2)) := 3 * (j.val : ZMod (3 ^ (n + 2))) + 1
  have hz_eq : z = 2 * (3 * (i.val : ZMod (3 ^ (n + 2))) + 2) := by
    dsimp only [z, j]
    have h2i : (2 * i + 1 : ZMod (3 ^ (n + 1))) = (((2 * i.val + 1 : ℕ) : ZMod (3 ^ (n + 1)))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2i, three_mul_val_of_mod3 (n + 1) (2 * i.val + 1)]
    push_cast; ring
  have hinv : inv2ModThreePow (n + 2) * z = 3 * (i.val : ZMod (3 ^ (n + 2))) + 2 := by
    rw [hz_eq, ← mul_assoc, mul_comm (inv2ModThreePow (n + 2)) 2, two_mul_inv2ModThreePow, one_mul]
  have hval : z.val = 3 * j.val + 1 := by
    have h := three_mul_cast_mod3_eq (n + 1) j 1
    simpa [z, three_mul_zmod_eq] using h
  have hmod1 : z.val % 3 = 1 := by rw [hval]; omega
  have hdiv1 : z.val / 3 = j.val := by rw [hval]; omega
  have hstep := syrMeasure_inv2_mul_eq (n + 1) z
  rw [hinv] at hstep
  simp only [hmod1, ↓reduceIte, hdiv1, ZMod.natCast_zmod_val] at hstep
  have hhalf := syrMeasure_three_mul_add_one_eq_half (n + 1) j
  have h2j : (2 * j : ZMod (3 ^ (n + 1))) = 4 * i + 2 := by dsimp only [j]; ring
  rw [h2j] at hhalf
  dsimp only [z] at hstep
  rw [hhalf] at hstep
  unfold syrDens syrDensRhs
  dsimp only [j] at hstep
  rw [hstep]
  ring

/-- Explicit 3-fiber evaluation of `syrDensRhs n` at `i = 3q + r (mod 3^(n+1))`:
- `r = 0`: `rhs_n(3q) = (3/4) · h_n(4q)`
- `r = 1`: `rhs_n(3q + 1) = 0`
- `r = 2`: `rhs_n(3q + 2) = (3/2) · h_n(2q + 1)`. -/
theorem syrDensRhs_fibers (n : ℕ) (q : ZMod (3 ^ n)) :
    syrDensRhs n (3 * (q.val : ZMod (3 ^ (n + 1)))) = (3 / 4 : ℝ) * syrDens n (4 * q) ∧
    syrDensRhs n (3 * (q.val : ZMod (3 ^ (n + 1))) + 1) = 0 ∧
    syrDensRhs n (3 * (q.val : ZMod (3 ^ (n + 1))) + 2) = (3 / 2 : ℝ) * syrDens n (2 * q + 1) := by
  have hpow : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by push_cast [pow_succ]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold syrDensRhs syrDens
    have harg : 2 * (3 * (q.val : ZMod (3 ^ (n + 1)))) + 1 =
        3 * (((2 * q : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) + 1 := by
      rw [three_mul_two_mul_val n q]
    rw [harg, syrMeasure_three_mul_add_one_eq_half n (2 * q)]
    have h4 : 2 * (2 * q : ZMod (3 ^ n)) = 4 * q := by ring
    rw [h4, hpow]; ring
  · unfold syrDensRhs
    have hdvd : (3 : ZMod (3 ^ (n + 1))) ∣ 2 * (3 * (q.val : ZMod (3 ^ (n + 1))) + 1) + 1 := by
      refine ⟨2 * (q.val : ZMod (3 ^ (n + 1))) + 1, ?_⟩; ring
    rw [syrMeasure_zero_of_three_dvd (by omega) hdvd, mul_zero]
  · unfold syrDensRhs syrDens
    have harg : 2 * (3 * (q.val : ZMod (3 ^ (n + 1))) + 2) + 1 =
        3 * (((2 * q + 1 : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) + 2 := by
      have h2q : (2 * q + 1 : ZMod (3 ^ n)) = (((2 * q.val + 1 : ℕ) : ZMod (3 ^ n))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h2q, three_mul_val_of_mod3 n (2 * q.val + 1)]
      push_cast; ring
    rw [harg, hpow]; ring

/-- **Exact `L^q` Moment Identity for `syrDensRhs`** (`∀ n : ℕ, ∀ q > 0`):
`E[rhs_n^q] = ((1/3)(3/4)^q + (1/3)(3/2)^q) · E[h_n^q]`. -/
theorem syrDensRhs_moment_eq (n : ℕ) {q : ℝ} (hq : 0 < q) :
    (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) * ∑ i : ZMod (3 ^ (n + 1)), (syrDensRhs n i) ^ q =
      ((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ q + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q) * syrDensMoment n q := by
  have hsum_x :
      ∑ i : ZMod (3 ^ (n + 1)), (syrDensRhs n i) ^ q =
        ∑ x : ZMod (3 ^ (n + 1)),
          ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) x) ^ q := by
    unfold syrDensRhs
    exact Fintype.sum_equiv (affineTwoAddOneEquiv3 (n + 1)) _ _ fun _ => rfl
  rw [hsum_x]
  have hsplit :
      ∑ x : ZMod (3 ^ (n + 1)),
          ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) x) ^ q =
        ∑ p : Fin 3 × ZMod (3 ^ n),
          ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n p)) ^ q :=
    (Fintype.sum_equiv (zmodThreeEquiv n) _ _ fun _ => rfl).symm
  rw [hsplit, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hpow : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by push_cast [pow_succ]; ring
  have hr0 :
      ∑ j : ZMod (3 ^ n),
        ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (0, j))) ^ q = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : syrMeasure (n + 1) (zmodThreeEquiv n (0, j)) = 0 := by
      refine syrMeasure_zero_of_three_dvd (by omega) ⟨(j.val : ZMod (3 ^ (n + 1))), ?_⟩
      dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]; simp
    rw [hz, mul_zero, Real.zero_rpow hq.ne']
  have hr1 :
      ∑ j : ZMod (3 ^ n),
        ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (1, j))) ^ q =
      (3 / 4 : ℝ) ^ q * ∑ j : ZMod (3 ^ n), (syrDens n j) ^ q := by
    have hterm : ∀ j : ZMod (3 ^ n),
        ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (1, j))) ^ q =
          (3 / 4 : ℝ) ^ q * (syrDens n (2 * j)) ^ q := by
      intro j
      have h1 : syrMeasure (n + 1) (zmodThreeEquiv n (1, j)) =
          (1 / 2 : ℝ) * syrMeasure (n + 1) (3 * (((2 * j : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) + 2) := by
        dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]
        simpa [three_mul_zmod_eq] using syrMeasure_three_mul_add_one_eq_half n j
      have heq : (3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (1, j)) =
          (3 / 4 : ℝ) * syrDens n (2 * j) := by
        rw [h1, hpow]; unfold syrDens; ring
      rw [heq, Real.mul_rpow (by norm_num) (syrDens_nonneg n (2 * j))]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (mulTwoEquiv3 n) _ _ fun _ => rfl
  have hr2 :
      ∑ j : ZMod (3 ^ n),
        ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (2, j))) ^ q =
      (3 / 2 : ℝ) ^ q * ∑ j : ZMod (3 ^ n), (syrDens n j) ^ q := by
    have hterm : ∀ j : ZMod (3 ^ n),
        ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (2, j))) ^ q =
          (3 / 2 : ℝ) ^ q * (syrDens n j) ^ q := by
      intro j
      have heq : (3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (2, j)) =
          (3 / 2 : ℝ) * syrDens n j := by
        have harg : zmodThreeEquiv n (2, j) = 3 * (j.val : ZMod (3 ^ (n + 1))) + 2 := by
          dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]; push_cast; rfl
        rw [harg, hpow]; unfold syrDens; ring
      rw [heq, Real.mul_rpow (by norm_num) (syrDens_nonneg n j)]
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hr0, zero_add, hr1, hr2]
  unfold syrDensMoment
  rw [hpow, mul_inv]
  ring

/-- **Exact Parseval Bridge Between `syrCharFun` and `syrDensMoment n 2`**:
for EVERY `n : ℕ`, `∑ ξ : ZMod (3^(n+1)), ‖syrCharFun (n+1) ξ‖^2 = (5/3) · E[h_n^2]`. -/
theorem syrCharFun_sum_norm_sq_eq (n : ℕ) :
    ∑ ξ : ZMod (3 ^ (n + 1)), ‖syrCharFun (n + 1) ξ‖ ^ 2 =
      (5 / 3 : ℝ) * syrDensMoment n 2 := by
  have hpl := dft3_plancherel (n + 1) (fun x => (syrMeasure (n + 1) x : ℂ))
  have hdft : ∀ ξ : ZMod (3 ^ (n + 1)),
      dft3 (n + 1) (fun x => (syrMeasure (n + 1) x : ℂ)) ξ = syrCharFun (n + 1) ξ := fun _ => rfl
  simp_rw [hdft] at hpl
  rw [hpl]
  have hnorm : ∀ x : ZMod (3 ^ (n + 1)), ‖(syrMeasure (n + 1) x : ℂ)‖ ^ 2 = (syrMeasure (n + 1) x) ^ 2 := by
    intro x
    rw [Complex.norm_real, Real.norm_of_nonneg (syrMeasure_nonneg _ _)]
  simp_rw [hnorm]
  have hsplit : ∑ x : ZMod (3 ^ (n + 1)), (syrMeasure (n + 1) x) ^ 2 =
      ∑ p : Fin 3 × ZMod (3 ^ n), (syrMeasure (n + 1) (zmodThreeEquiv n p)) ^ 2 :=
    (Fintype.sum_equiv (zmodThreeEquiv n) _ _ fun _ => rfl).symm
  rw [hsplit, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hr0 : ∑ j : ZMod (3 ^ n), (syrMeasure (n + 1) (zmodThreeEquiv n (0, j))) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : syrMeasure (n + 1) (zmodThreeEquiv n (0, j)) = 0 := by
      refine syrMeasure_zero_of_three_dvd (by omega) ⟨(j.val : ZMod (3 ^ (n + 1))), ?_⟩
      dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]; simp
    rw [hz]; norm_num
  have hr1 : ∑ j : ZMod (3 ^ n), (syrMeasure (n + 1) (zmodThreeEquiv n (1, j))) ^ 2 =
      (1 / 4 : ℝ) * ∑ j : ZMod (3 ^ n), (syrMeasure (n + 1) (zmodThreeEquiv n (2, j))) ^ 2 := by
    have hterm : ∀ j : ZMod (3 ^ n),
        (syrMeasure (n + 1) (zmodThreeEquiv n (1, j))) ^ 2 =
          (1 / 4 : ℝ) * (syrMeasure (n + 1) (zmodThreeEquiv n (2, 2 * j))) ^ 2 := by
      intro j
      have h1 : syrMeasure (n + 1) (zmodThreeEquiv n (1, j)) =
          (1 / 2 : ℝ) * syrMeasure (n + 1) (zmodThreeEquiv n (2, 2 * j)) := by
        dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]
        simpa [three_mul_zmod_eq] using syrMeasure_three_mul_add_one_eq_half n j
      rw [h1]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (mulTwoEquiv3 n) _ _ fun _ => rfl
  rw [hr0, zero_add, hr1]
  have hpow : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by push_cast [pow_succ]; ring
  have h3ne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_w2 n).ne'
  have hsum_dens :
      ∑ i : ZMod (3 ^ n), (syrDens n i) ^ (2 : ℝ) =
        ((3 / 2 : ℝ) * ((3 ^ n : ℕ) : ℝ)) ^ 2 *
          ∑ j : ZMod (3 ^ n), (syrMeasure (n + 1) (zmodThreeEquiv n (2, j))) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have harg : zmodThreeEquiv n (2, j) = 3 * (j.val : ZMod (3 ^ (n + 1))) + 2 := by
      dsimp only [zmodThreeEquiv, Equiv.coe_fn_mk]; push_cast; rfl
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, harg]
    unfold syrDens; ring
  unfold syrDensMoment
  rw [hsum_dens, hpow]
  field_simp [h3ne]
  ring

/-- Divisibility by `3` in `ZMod (3^(m+1))` coincides with `ξ.val % 3 = 0`. -/
theorem zmod_three_dvd_iff_val_mod3 (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    ((3 : ZMod (3 ^ (m + 1))) ∣ ξ) ↔ ξ.val % 3 = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    have hnat : (3 * w : ZMod (3 ^ (m + 1))) = ((3 * w.val : ℕ) : ZMod (3 ^ (m + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hnat, ZMod.val_natCast]
    have h3 : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hm := Nat.mod_mod_of_dvd (3 * w.val) h3
    rw [hm]; omega
  · intro hmod
    refine ⟨((ξ.val / 3 : ℕ) : ZMod (3 ^ (m + 1))), ?_⟩
    have hnat : 3 * (ξ.val / 3) = ξ.val := by omega
    have hz : ((3 * (ξ.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) = ξ := by
      rw [hnat, ZMod.natCast_zmod_val]
    push_cast at hz
    exact hz.symm

/-- Exact Fourier shell decomposition:
`∑_{ξ ∈ ZMod (3^(n+2))} ‖F_{n+2}(ξ)‖^2 = ∑_{η ∈ ZMod (3^(n+1))} ‖F_{n+1}(η)‖^2 + shellL2 n`. -/
theorem syrCharFun_sum_norm_sq_succ (n : ℕ) :
    ∑ ξ : ZMod (3 ^ (n + 2)), ‖syrCharFun (n + 2) ξ‖ ^ 2 =
      ∑ η : ZMod (3 ^ (n + 1)), ‖syrCharFun (n + 1) η‖ ^ 2 + shellL2 n := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (3 ^ (n + 2))))
    (fun ξ => ξ.val % 3 = 0) (fun ξ => ‖syrCharFun (n + 2) ξ‖ ^ 2)).symm
  rw [hpart]
  congr 1
  refine Finset.sum_bij (fun ξ _ => projThree (n + 1) ((ξ.val / 3 : ℕ) : ZMod (3 ^ (n + 2)))) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro ξ₁ h₁ ξ₂ h₂ heq
    have hd₁ : ξ₁.val % 3 = 0 := (Finset.mem_filter.mp h₁).2
    have hd₂ : ξ₂.val % 3 = 0 := (Finset.mem_filter.mp h₂).2
    have hlt₁ : ξ₁.val / 3 < 3 ^ (n + 1) := by
      have h₁_lt : ξ₁.val < 3 * 3 ^ (n + 1) := by simpa [pow_succ'] using ZMod.val_lt ξ₁
      omega
    have hlt₂ : ξ₂.val / 3 < 3 ^ (n + 1) := by
      have h₂_lt : ξ₂.val < 3 * 3 ^ (n + 1) := by simpa [pow_succ'] using ZMod.val_lt ξ₂
      omega
    have hp₁ : projThree (n + 1) ((ξ₁.val / 3 : ℕ) : ZMod (3 ^ (n + 2))) = ((ξ₁.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) := by
      simp [projThree]
    have hp₂ : projThree (n + 1) ((ξ₂.val / 3 : ℕ) : ZMod (3 ^ (n + 2))) = ((ξ₂.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) := by
      simp [projThree]
    rw [hp₁, hp₂] at heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    have hveq : ξ₁.val = ξ₂.val := by omega
    rw [← ZMod.natCast_zmod_val ξ₁, ← ZMod.natCast_zmod_val ξ₂, hveq]
  · intro η _
    have hlt : 3 * η.val < 3 ^ (n + 2) := by
      have hη : η.val < 3 ^ (n + 1) := ZMod.val_lt η
      have hp : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1)
      omega
    refine ⟨((3 * η.val : ℕ) : ZMod (3 ^ (n + 2))), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [ZMod.val_natCast_of_lt hlt]; omega
    · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 3)]
      simp [projThree]
  · intro ξ hξ
    have hd : ξ.val % 3 = 0 := (Finset.mem_filter.mp hξ).2
    have h3 : ξ = 3 * ((ξ.val / 3 : ℕ) : ZMod (3 ^ (n + 2))) := by
      have hnat : 3 * (ξ.val / 3) = ξ.val := by omega
      have hz : ((3 * (ξ.val / 3) : ℕ) : ZMod (3 ^ (n + 2))) = ξ := by
        rw [hnat, ZMod.natCast_zmod_val]
      push_cast at hz; exact hz.symm
    conv_lhs => rw [h3]
    rw [syrCharFun_three_mul]

/-- **EXACT `L^2` CRITICALITY & PARSEVAL SHELL-ENERGY IDENTITY (`[IG3A]`, ALL `n : ℕ`)**:
For EVERY level `k = n + 2 ≥ 2`:
1. `E[h_{n+1}^2] - E[h_n^2] = (8 / 15) · E[rhs_n(i) · h_{n+1}(4i + 2)]`,
2. `E[h_{n+1}^2] - E[h_n^2] = (3 / 5) · shellL2 n`,
3. `E[rhs_n(i) · h_{n+1}(4i + 2)] = (9 / 8) · shellL2 n`. -/
theorem syrDens_l2_increment_eq_shell (n : ℕ) :
    (syrDensMoment (n + 1) 2 - syrDensMoment n 2 = (8 / 15 : ℝ) * syrDensCross n) ∧
    (syrDensMoment (n + 1) 2 - syrDensMoment n 2 = (3 / 5 : ℝ) * shellL2 n) ∧
    (syrDensCross n = (9 / 8 : ℝ) * shellL2 n) := by
  have hsq_step :
      syrDensMoment (n + 1) 2 =
        (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) * ∑ i : ZMod (3 ^ (n + 1)), (syrDensRhs n i) ^ (2 : ℝ) +
        (1 / 2 : ℝ) * syrDensCross n +
        (1 / 16 : ℝ) * syrDensMoment (n + 1) 2 := by
    have h2r : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x => by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hpoint : ∀ i : ZMod (3 ^ (n + 1)),
        (syrDens (n + 1) i) ^ (2 : ℝ) =
          (syrDensRhs n i) ^ (2 : ℝ) +
          (1 / 2 : ℝ) * (syrDensRhs n i * syrDens (n + 1) (4 * i + 2)) +
          (1 / 16 : ℝ) * (syrDens (n + 1) (4 * i + 2)) ^ (2 : ℝ) := by
      intro i
      rw [h2r, h2r, h2r, syrDens_recurrence n i]
      ring
    have hshift :
        ∑ i : ZMod (3 ^ (n + 1)), (syrDens (n + 1) (4 * i + 2)) ^ (2 : ℝ) =
          ∑ i : ZMod (3 ^ (n + 1)), (syrDens (n + 1) i) ^ (2 : ℝ) :=
      Fintype.sum_equiv (affineFourAddTwoEquiv3 (n + 1)) _ _ fun _ => rfl
    unfold syrDensMoment syrDensCross
    have hsum_pt :
        ∑ i : ZMod (3 ^ (n + 1)), (syrDens (n + 1) i) ^ (2 : ℝ) =
          ∑ i : ZMod (3 ^ (n + 1)),
            ((syrDensRhs n i) ^ (2 : ℝ) +
             (1 / 2 : ℝ) * (syrDensRhs n i * syrDens (n + 1) (4 * i + 2)) +
             (1 / 16 : ℝ) * (syrDens (n + 1) (4 * i + 2)) ^ (2 : ℝ)) :=
      Finset.sum_congr rfl fun i _ => hpoint i
    conv_lhs =>
      rw [hsum_pt, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hshift]
    ring
  have hrhs2 := syrDensRhs_moment_eq n (by norm_num : (0 : ℝ) < 2)
  have hcoeff2 : (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ (2 : ℝ) + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ (2 : ℝ) = 15 / 16 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  rw [hcoeff2] at hrhs2
  rw [hrhs2] at hsq_step
  have h1 : syrDensMoment (n + 1) 2 - syrDensMoment n 2 = (8 / 15 : ℝ) * syrDensCross n := by linarith
  have hparseval := syrCharFun_sum_norm_sq_succ n
  rw [syrCharFun_sum_norm_sq_eq (n + 1), syrCharFun_sum_norm_sq_eq n] at hparseval
  have h2 : syrDensMoment (n + 1) 2 - syrDensMoment n 2 = (3 / 5 : ℝ) * shellL2 n := by linarith
  have h3 : syrDensCross n = (9 / 8 : ℝ) * shellL2 n := by linarith
  exact ⟨h1, h2, h3⟩

/-- **Exact `L^q` Lyapunov Criticality Theorem (`q_c = 2`, `[IG3A]`)**:
`Φ(q) = (1/3)(3/4)^q + (1/3)(3/2)^q + (1/4)^q` is strictly convex on `ℝ` with exact roots
`Φ(1) = 1` and `Φ(2) = 1`, hence `Φ(q) < 1` for EVERY `q ∈ (1, 2)` and `Φ(q) > 1` for EVERY `q > 2`. -/
theorem lyapunovPhi_criticality :
    lyapunovPhi 1 = 1 ∧
    lyapunovPhi 2 = 1 ∧
    (∀ q : ℝ, 1 < q → q < 2 → lyapunovPhi q < 1) ∧
    (∀ q : ℝ, 2 < q → 1 < lyapunovPhi q) := by
  have h1 : lyapunovPhi 1 = 1 := by
    unfold lyapunovPhi; simp only [Real.rpow_one]; norm_num
  have h2 : lyapunovPhi 2 = 1 := by
    unfold lyapunovPhi
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hpow_strict : ∀ c : ℝ, 0 < c → c ≠ 1 → StrictConvexOn ℝ Set.univ (fun q : ℝ => c ^ q) := by
    intro c hc hne
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hlogne : Real.log c ≠ 0 := by
      intro h0; exact hne ((Real.log_eq_zero.mp h0).resolve_left hc.ne' |>.resolve_right (by linarith))
    have hne_mul : Real.log c * x ≠ Real.log c * y := fun heq => hxy (mul_left_cancel₀ hlogne heq)
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (Real.log c * x)) (Set.mem_univ (Real.log c * y))
      hne_mul ha hb hab
    simp only [smul_eq_mul] at hexp ⊢
    rw [Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hc, Real.rpow_def_of_pos hc]
    have hlin : Real.log c * (a * x + b * y) = a * (Real.log c * x) + b * (Real.log c * y) := by ring
    rwa [hlin]
  have hsmul_strict : ∀ {f : ℝ → ℝ} {w : ℝ}, 0 < w →
      StrictConvexOn ℝ Set.univ f → StrictConvexOn ℝ Set.univ (fun q => w * f q) := by
    intro f w hw hf
    refine ⟨convex_univ, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hlt := hf.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    nlinarith
  have hsc : StrictConvexOn ℝ Set.univ lyapunovPhi := by
    have hA : StrictConvexOn ℝ Set.univ (fun q : ℝ => (1 / 3 : ℝ) * (3 / 4 : ℝ) ^ q) :=
      hsmul_strict (by norm_num) (hpow_strict (3 / 4) (by norm_num) (by norm_num))
    have hB : StrictConvexOn ℝ Set.univ (fun q : ℝ => (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q) :=
      hsmul_strict (by norm_num) (hpow_strict (3 / 2) (by norm_num) (by norm_num))
    have hC : StrictConvexOn ℝ Set.univ (fun q : ℝ => (1 / 4 : ℝ) ^ q) :=
      hpow_strict (1 / 4) (by norm_num) (by norm_num)
    exact (hA.add hB).add hC
  refine ⟨h1, h2, ?_, ?_⟩
  · intro q hq1 hq2
    have hlt := hsc.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num)
      (by linarith : (0 : ℝ) < 2 - q) (by linarith : (0 : ℝ) < q - 1) (by linarith)
    simp only [smul_eq_mul] at hlt
    have hq_eq : (2 - q) * 1 + (q - 1) * 2 = q := by ring
    rw [hq_eq, h1, h2] at hlt
    linarith
  · intro q hq2
    have hq1 : 0 < q - 1 := by linarith
    have hlt := hsc.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ q) (by linarith)
      (div_pos (by linarith : (0 : ℝ) < q - 2) hq1) (div_pos (by norm_num : (0 : ℝ) < 1) hq1)
      (by field_simp [hq1.ne']; ring)
    simp only [smul_eq_mul] at hlt
    have h2_eq : (q - 2) / (q - 1) * 1 + 1 / (q - 1) * q = 2 := by field_simp [hq1.ne']; ring
    rw [h2_eq, h1, h2] at hlt
    have hmul : (q - 1) * 1 < (q - 1) * ((q - 2) / (q - 1) * 1 + 1 / (q - 1) * lyapunovPhi q) :=
      mul_lt_mul_of_pos_left hlt hq1
    have hrhs : (q - 1) * ((q - 2) / (q - 1) * 1 + 1 / (q - 1) * lyapunovPhi q) =
        (q - 2) + lyapunovPhi q := by field_simp [hq1.ne']
    rw [hrhs] at hmul
    linarith

/-- **Exact Rational `k = 2` (`n = 1`) Witness (`[IH1A]`)**:
`h_2(0) = 8/7`, `h_2(1) = 2/7`, `h_2(2) = 11/7`, `E[h_2^2] = 9/7`, `ΔE[h_2^2] = 2/7`,
`E[rhs_1 · h_2(4i + 2)] = 15/28`, and `shellL2 0 = 10/21`. -/
theorem syrDens_one_exact :
    syrDens 1 0 = 8 / 7 ∧ syrDens 1 1 = 2 / 7 ∧ syrDens 1 2 = 11 / 7 ∧
    syrDensMoment 1 2 = 9 / 7 ∧
    syrDensMoment 1 2 - syrDensMoment 0 2 = 2 / 7 ∧
    syrDensCross 0 = 15 / 28 ∧
    shellL2 0 = 10 / 21 := by
  have hr := syrDensRhs_fibers 0 (0 : ZMod (3 ^ 0))
  have h00 : syrDens 0 0 = 1 := syrDens_zero_eval 0
  have h40 : (4 : ZMod (3 ^ 0)) * 0 = 0 := Subsingleton.elim (α := ZMod 1) _ _
  have h20 : (2 : ZMod (3 ^ 0)) * 0 + 1 = 0 := Subsingleton.elim (α := ZMod 1) _ _
  have hr0 : syrDensRhs 0 0 = 3 / 4 := by
    have h := hr.1
    rw [h40, h00] at h
    simpa using h
  have hr1 : syrDensRhs 0 1 = 0 := by simpa using hr.2.1
  have hr2 : syrDensRhs 0 2 = 3 / 2 := by
    have h := hr.2.2
    rw [h20, h00] at h
    simpa using h
  have heq0 : syrDens 1 0 = 3 / 4 + (1 / 4 : ℝ) * syrDens 1 2 := by
    have h := syrDens_recurrence 0 0
    rw [hr0] at h; simpa using h
  have heq1 : syrDens 1 1 = (1 / 4 : ℝ) * syrDens 1 0 := by
    have h := syrDens_recurrence 0 1
    rw [hr1] at h
    have h41 : (4 : ZMod (3 ^ 1)) * 1 + 2 = 0 := by decide
    rw [h41] at h; linarith
  have heq2 : syrDens 1 2 = 3 / 2 + (1 / 4 : ℝ) * syrDens 1 1 := by
    have h := syrDens_recurrence 0 2
    rw [hr2] at h
    have h42 : (4 : ZMod (3 ^ 1)) * 2 + 2 = 1 := by decide
    rw [h42] at h; exact h
  have hv0 : syrDens 1 0 = 8 / 7 := by linarith
  have hv1 : syrDens 1 1 = 2 / 7 := by linarith
  have hv2 : syrDens 1 2 = 11 / 7 := by linarith
  have hm1 : syrDensMoment 1 2 = 9 / 7 := by
    unfold syrDensMoment
    have hsum : ∑ i : ZMod (3 ^ 1), (syrDens 1 i) ^ (2 : ℝ) =
        (syrDens 1 0) ^ (2 : ℝ) + (syrDens 1 1) ^ (2 : ℝ) + (syrDens 1 2) ^ (2 : ℝ) := by
      change ∑ i : Fin 3, (syrDens 1 i) ^ (2 : ℝ) = _
      rw [Fin.sum_univ_three]; rfl
    rw [hsum, hv0, hv1, hv2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
    norm_num
  have hinc := syrDens_l2_increment_eq_shell 0
  have hm0 : syrDensMoment 0 2 = 1 := syrDensMoment_zero 2
  rw [hm1, hm0] at hinc
  exact ⟨hv0, hv1, hv2, hm1, by linarith, by linarith [hinc.1], by linarith [hinc.2.1]⟩

end ThreeAdicL2Criticality

/-!
## §2. Sharp Sub-Parallelogram Lemma & Unconditional `L^2`-Shell `⇒ L^q (∀ q ∈ (1, 2))` Reduction (`[IH1A]`)
-/

section SubParallelogramAndShellToLqReduction

open scoped BigOperators

private theorem sinh_two_mul_w2 (u : ℝ) : Real.sinh (2 * u) = 2 * Real.sinh u * Real.cosh u := by
  rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [two_mul, Real.exp_add]
  have h2 : Real.exp (-(2 * u)) = Real.exp (-u) * Real.exp (-u) := by
    rw [show -(2 * u) = (-u) + (-u) by ring, Real.exp_add]
  rw [h1, h2]; ring

private theorem cosh_sq_sub_sinh_sq_w2 (u : ℝ) : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have hprod : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

private theorem log_sinh_mul_concaveOn {u : ℝ} (hu : 0 < u) :
    ConcaveOn ℝ (Set.Icc (1 : ℝ) 2) (fun q : ℝ => Real.log (Real.sinh (q * u))) := by
  let f : ℝ → ℝ := fun q => Real.log (Real.sinh (q * u))
  let f' : ℝ → ℝ := fun q => u * Real.cosh (q * u) / Real.sinh (q * u)
  let f'' : ℝ → ℝ := fun q => -(u ^ 2 / Real.sinh (q * u) ^ 2)
  have hpos_on : ∀ q ∈ Set.Icc (1 : ℝ) 2, 0 < Real.sinh (q * u) := fun q hq =>
    Real.sinh_pos_iff.mpr (mul_pos (by linarith [hq.1]) hu)
  have hderiv1 : ∀ q ∈ Set.Icc (1 : ℝ) 2, HasDerivAt f (f' q) q := by
    intro q hq
    have hmul : HasDerivAt (fun t : ℝ => t * u) (1 * u) q := (hasDerivAt_id q).mul_const u
    have hsh : HasDerivAt (fun t : ℝ => Real.sinh (t * u)) (Real.cosh (q * u) * (1 * u)) q :=
      hmul.sinh
    have hlog := hsh.log (hpos_on q hq).ne'
    have heq : Real.cosh (q * u) * (1 * u) / Real.sinh (q * u) = f' q := by
      dsimp only [f']; ring
    rwa [heq] at hlog
  have hderiv2 : ∀ q ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt f' (f'' q) q := by
    intro q hq
    have hspos : 0 < Real.sinh (q * u) := hpos_on q ⟨hq.1.le, hq.2.le⟩
    have hmul : HasDerivAt (fun t : ℝ => t * u) (1 * u) q := (hasDerivAt_id q).mul_const u
    have hch : HasDerivAt (fun t : ℝ => Real.cosh (t * u)) (Real.sinh (q * u) * (1 * u)) q :=
      hmul.cosh
    have hsh : HasDerivAt (fun t : ℝ => Real.sinh (t * u)) (Real.cosh (q * u) * (1 * u)) q :=
      hmul.sinh
    have hnum : HasDerivAt (fun t : ℝ => u * Real.cosh (t * u)) (u * (Real.sinh (q * u) * (1 * u))) q :=
      hch.const_mul u
    have hq_div := hnum.div hsh hspos.ne'
    have hsimp :
        (u * (Real.sinh (q * u) * (1 * u)) * Real.sinh (q * u) -
          u * Real.cosh (q * u) * (Real.cosh (q * u) * (1 * u))) / Real.sinh (q * u) ^ 2 = f'' q := by
      dsimp only [f'']
      have hid := cosh_sq_sub_sinh_sq_w2 (q * u)
      have hnum_eq :
          u * (Real.sinh (q * u) * (1 * u)) * Real.sinh (q * u) -
            u * Real.cosh (q * u) * (Real.cosh (q * u) * (1 * u)) =
          -(u ^ 2) := by nlinarith
      rw [hnum_eq, neg_div]
    rwa [hsimp] at hq_div
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 1 2)
    (fun q hq => (hderiv1 q hq).continuousAt.continuousWithinAt)
    (fun q hq => (hderiv1 q (by rw [interior_Icc] at hq; exact ⟨hq.1.le, hq.2.le⟩)).hasDerivWithinAt)
    (fun q hq => (hderiv2 q (by rwa [interior_Icc] at hq)).hasDerivWithinAt)
    (fun q _ => by dsimp only [f'']; exact neg_nonpos.mpr (by positivity))

private theorem sinh_q_mul_ge {q u : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hu : 0 ≤ u) :
    (2 : ℝ) ^ (q - 1) * (Real.cosh u) ^ (q - 1) * Real.sinh u ≤ Real.sinh (q * u) := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp
  have hconc := log_sinh_mul_concaveOn hupos
  have h1 : (1 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hineq := hconc.2 h1 h2 (by linarith : (0 : ℝ) ≤ 2 - q) (by linarith : (0 : ℝ) ≤ q - 1) (by linarith)
  simp only [smul_eq_mul] at hineq
  have hq_eq : (2 - q) * 1 + (q - 1) * 2 = q := by ring
  rw [hq_eq, one_mul] at hineq
  have hs1 : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hupos
  have hs2 : 0 < Real.sinh (2 * u) := Real.sinh_pos_iff.mpr (by linarith)
  have hsq : 0 < Real.sinh (q * u) := Real.sinh_pos_iff.mpr (mul_pos (by linarith) hupos)
  have hch : 0 < Real.cosh u := Real.cosh_pos u
  have hlhs_pos : 0 < (2 : ℝ) ^ (q - 1) * (Real.cosh u) ^ (q - 1) * Real.sinh u :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hch _)) hs1
  rw [← Real.log_le_log_iff hlhs_pos hsq]
  have hlog_lhs :
      Real.log ((2 : ℝ) ^ (q - 1) * (Real.cosh u) ^ (q - 1) * Real.sinh u) =
        (2 - q) * Real.log (Real.sinh u) + (q - 1) * Real.log (Real.sinh (2 * u)) := by
    rw [sinh_two_mul_w2,
      Real.log_mul (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hch _)).ne' hs1.ne',
      Real.log_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (Real.rpow_pos_of_pos hch _).ne',
      Real.log_rpow (by norm_num), Real.log_rpow hch,
      Real.log_mul (mul_pos (by norm_num) hs1).ne' hch.ne',
      Real.log_mul (by norm_num) hs1.ne']
    ring
  rw [hlog_lhs]
  exact hineq

private theorem cosh_sub_parallelogram {q u : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (2 * Real.cosh u) ^ q ≤ 2 * Real.cosh (q * u) + (2 : ℝ) ^ q - 2 := by
  suffices hnn : ∀ v : ℝ, 0 ≤ v → (2 * Real.cosh v) ^ q ≤ 2 * Real.cosh (q * v) + (2 : ℝ) ^ q - 2 by
    rcases le_total 0 u with hu | hu
    · exact hnn u hu
    · have := hnn (-u) (by linarith)
      simpa [Real.cosh_neg, mul_neg] using this
  intro v hv
  let g : ℝ → ℝ := fun t => 2 * Real.cosh (q * t) + (2 : ℝ) ^ q - 2 - (2 * Real.cosh t) ^ q
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (2 * q * (Real.sinh (q * t) - (2 : ℝ) ^ (q - 1) * (Real.cosh t) ^ (q - 1) * Real.sinh t)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => q * x) (q * 1) t := (hasDerivAt_id t).const_mul q
    have h2 : HasDerivAt (fun x : ℝ => 2 * Real.cosh (q * x)) (2 * (Real.sinh (q * t) * (q * 1))) t :=
      h1.cosh.const_mul 2
    have h3 : HasDerivAt (fun x : ℝ => 2 * Real.cosh (q * x) + (2 : ℝ) ^ q - 2)
        (2 * (Real.sinh (q * t) * (q * 1))) t :=
      (h2.add_const ((2 : ℝ) ^ q)).sub_const 2
    have hch : HasDerivAt (fun x : ℝ => 2 * Real.cosh x) (2 * Real.sinh t) t :=
      (Real.hasDerivAt_cosh t).const_mul 2
    have hpos : 0 < 2 * Real.cosh t := mul_pos (by norm_num) (Real.cosh_pos t)
    have hpow : HasDerivAt (fun x : ℝ => (2 * Real.cosh x) ^ q)
        ((2 * Real.sinh t) * q * (2 * Real.cosh t) ^ (q - 1)) t :=
      hch.rpow_const (Or.inl hpos.ne')
    have hsub := h3.sub hpow
    have hsimp :
        2 * (Real.sinh (q * t) * (q * 1)) - (2 * Real.sinh t) * q * (2 * Real.cosh t) ^ (q - 1) =
          2 * q * (Real.sinh (q * t) - (2 : ℝ) ^ (q - 1) * (Real.cosh t) ^ (q - 1) * Real.sinh t) := by
      rw [Real.mul_rpow (by norm_num) (Real.cosh_pos t).le]
      ring
    rwa [hsimp] at hsub
  have hg_mono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici, Set.mem_Ioi] at ht
    rw [(hg_deriv t).deriv]
    have hle := sinh_q_mul_ge hq1 hq2 ht.le
    exact mul_nonneg (by linarith) (by linarith)
  have hg0 : g 0 = 0 := by dsimp only [g]; simp
  have hge : g 0 ≤ g v := hg_mono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hv hv
  rw [hg0] at hge
  dsimp only [g] at hge
  linarith

/-- **SHARP SUB-PARALLELOGRAM LEMMA (`[IH1A]`)**:
for ALL `x, y ≥ 0` and ALL `q ∈ [1, 2]`:
`(x + y)^q ≤ x^q + y^q + (2^q - 2) · (x · y)^(q / 2)`.
Exact at `x = y`, at `x = 0` or `y = 0`, at `q = 1`, and at `q = 2`! -/
theorem sub_parallelogram_rpow_le {x y q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq1 : 1 ≤ q) (hq2 : q ≤ 2) :
    (x + y) ^ q ≤ x ^ q + y ^ q + ((2 : ℝ) ^ q - 2) * (x * y) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have hq20 : 0 < q / 2 := by linarith
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp [Real.zero_rpow hq0.ne', Real.zero_rpow hq20.ne']
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp [Real.zero_rpow hq0.ne', Real.zero_rpow hq20.ne']
  let u : ℝ := (1 / 2 : ℝ) * Real.log (x / y)
  have hxy_pos : 0 < x * y := mul_pos hxpos hypos
  have hsqrt_pos : 0 < Real.sqrt (x * y) := Real.sqrt_pos.mpr hxy_pos
  have hexp_u : Real.exp u = Real.sqrt (x / y) := by
    dsimp only [u]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hxpos hypos), mul_comm]
  have hexp_nu : Real.exp (-u) = Real.sqrt (y / x) := by
    rw [Real.exp_neg, hexp_u, ← Real.sqrt_inv, inv_div]
  have hx_eq : x = Real.sqrt (x * y) * Real.exp u := by
    rw [hexp_u, ← Real.sqrt_mul hxy_pos.le]
    have hmul : x * y * (x / y) = x * x := by field_simp [hypos.ne']
    rw [hmul, Real.sqrt_mul_self hxpos.le]
  have hy_eq : y = Real.sqrt (x * y) * Real.exp (-u) := by
    rw [hexp_nu, ← Real.sqrt_mul hxy_pos.le]
    have hmul : x * y * (y / x) = y * y := by field_simp [hxpos.ne']
    rw [hmul, Real.sqrt_mul_self hypos.le]
  have hsum_eq : x + y = Real.sqrt (x * y) * (2 * Real.cosh u) := by
    calc x + y = Real.sqrt (x * y) * Real.exp u + Real.sqrt (x * y) * Real.exp (-u) :=
          congrArg₂ (· + ·) hx_eq hy_eq
      _ = Real.sqrt (x * y) * (2 * Real.cosh u) := by rw [Real.cosh_eq]; ring
  have hpow_sqrt : (Real.sqrt (x * y)) ^ q = (x * y) ^ (q / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hxy_pos.le]; congr 1; ring
  have hpow_x : x ^ q = (x * y) ^ (q / 2) * Real.exp (q * u) := by
    conv_lhs => rw [hx_eq]
    rw [Real.mul_rpow hsqrt_pos.le (Real.exp_pos u).le, hpow_sqrt,
      ← Real.exp_mul, mul_comm u q]
  have hpow_y : y ^ q = (x * y) ^ (q / 2) * Real.exp (-(q * u)) := by
    conv_lhs => rw [hy_eq]
    rw [Real.mul_rpow hsqrt_pos.le (Real.exp_pos (-u)).le, hpow_sqrt,
      ← Real.exp_mul, show (-u) * q = -(q * u) by ring]
  have hpow_sum : (x + y) ^ q = (x * y) ^ (q / 2) * (2 * Real.cosh u) ^ q := by
    rw [hsum_eq, Real.mul_rpow hsqrt_pos.le (mul_pos (by norm_num) (Real.cosh_pos u)).le, hpow_sqrt]
  have hxy_pow_nn : 0 ≤ (x * y) ^ (q / 2) := Real.rpow_nonneg hxy_pos.le _
  have hcosh := cosh_sub_parallelogram (u := u) hq1 hq2
  have hmul_le := mul_le_mul_of_nonneg_left hcosh hxy_pow_nn
  rw [← hpow_sum] at hmul_le
  have hrhs_eq :
      (x * y) ^ (q / 2) * (2 * Real.cosh (q * u) + (2 : ℝ) ^ q - 2) =
        x ^ q + y ^ q + ((2 : ℝ) ^ q - 2) * (x * y) ^ (q / 2) := by
    rw [hpow_x, hpow_y, Real.cosh_eq]; ring
  rwa [hrhs_eq] at hmul_le

/-- **EXACT `L^2`-SHELL `⇒ L^q (∀ q ∈ (1, 2))` UNCONDITIONAL CONTRACTION THEOREM (`[IH1A]`)**:
for EVERY `q ∈ (1, 2)` and EVERY `n : ℕ`:
`E[h_{n+1}^q] ≤ κ_q · E[h_n^q] + ((1 - 2^(1 - q)) / (1 - 4^(-q))) · ((9/8) · shellL2 n)^(q / 2)`,
where `κ_q = ((3/4)^q + (3/2)^q) / (3 · (1 - 4^(-q))) < 1` strictly! -/
theorem syrDens_lq_contraction_of_shellL2 (n : ℕ) {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) :
    let κ := ((3 / 4 : ℝ) ^ q + (3 / 2 : ℝ) ^ q) / (3 * (1 - (1 / 4 : ℝ) ^ q))
    0 < κ ∧ κ < 1 ∧
    syrDensMoment (n + 1) q ≤
      κ * syrDensMoment n q +
      ((1 - (2 : ℝ) ^ (1 - q)) / (1 - (1 / 4 : ℝ) ^ q)) * ((9 / 8 : ℝ) * shellL2 n) ^ (q / 2) := by
  have hq0 : 0 < q := by linarith
  have h4lt1 : (1 / 4 : ℝ) ^ q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hq0
  have hden_pos : 0 < 1 - (1 / 4 : ℝ) ^ q := by linarith
  have hphi_lt : lyapunovPhi q < 1 := lyapunovPhi_criticality.2.2.1 q hq1 hq2
  have hκ_pos : 0 < ((3 / 4 : ℝ) ^ q + (3 / 2 : ℝ) ^ q) / (3 * (1 - (1 / 4 : ℝ) ^ q)) := by
    have h1 : 0 < (3 / 4 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < (3 / 2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hκ_lt : ((3 / 4 : ℝ) ^ q + (3 / 2 : ℝ) ^ q) / (3 * (1 - (1 / 4 : ℝ) ^ q)) < 1 := by
    rw [div_lt_one (by linarith)]
    unfold lyapunovPhi at hphi_lt
    linarith
  refine ⟨hκ_pos, hκ_lt, ?_⟩
  -- Pointwise sub-parallelogram application
  have hpoint : ∀ i : ZMod (3 ^ (n + 1)),
      (syrDens (n + 1) i) ^ q ≤
        (syrDensRhs n i) ^ q +
        (1 / 4 : ℝ) ^ q * (syrDens (n + 1) (4 * i + 2)) ^ q +
        (1 - (2 : ℝ) ^ (1 - q)) * (syrDensRhs n i * syrDens (n + 1) (4 * i + 2)) ^ (q / 2) := by
    intro i
    rw [syrDens_recurrence n i]
    have hsp := sub_parallelogram_rpow_le (syrDensRhs_nonneg n i)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (syrDens_nonneg (n + 1) (4 * i + 2))) hq1.le hq2.le
    have h1 : ((1 / 4 : ℝ) * syrDens (n + 1) (4 * i + 2)) ^ q =
        (1 / 4 : ℝ) ^ q * (syrDens (n + 1) (4 * i + 2)) ^ q :=
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (syrDens_nonneg _ _)
    have h2 : (syrDensRhs n i * ((1 / 4 : ℝ) * syrDens (n + 1) (4 * i + 2))) ^ (q / 2) =
        (1 / 4 : ℝ) ^ (q / 2) * (syrDensRhs n i * syrDens (n + 1) (4 * i + 2)) ^ (q / 2) := by
      rw [show syrDensRhs n i * ((1 / 4 : ℝ) * syrDens (n + 1) (4 * i + 2)) =
          (1 / 4 : ℝ) * (syrDensRhs n i * syrDens (n + 1) (4 * i + 2)) by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) (mul_nonneg (syrDensRhs_nonneg _ _) (syrDens_nonneg _ _))]
    have hcoeff : ((2 : ℝ) ^ q - 2) * (1 / 4 : ℝ) ^ (q / 2) = 1 - (2 : ℝ) ^ (1 - q) := by
      have h4half : (1 / 4 : ℝ) ^ (q / 2) = (2 : ℝ) ^ (-q) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
          rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
          push_cast; ring
        rw [hlog14]; ring
      rw [h4half, sub_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      congr 1
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-q) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-q) by rw [Real.rpow_one],
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
    rw [h1, h2, ← mul_assoc, hcoeff] at hsp
    exact hsp
  -- Average over ZMod (3^(n+1))
  have hinv_nn : (0 : ℝ) ≤ (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) := by positivity
  have hsum_le :
      syrDensMoment (n + 1) q ≤
        (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) * ∑ i : ZMod (3 ^ (n + 1)), (syrDensRhs n i) ^ q +
        (1 / 4 : ℝ) ^ q * syrDensMoment (n + 1) q +
        (1 - (2 : ℝ) ^ (1 - q)) *
          ((((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
            ∑ i : ZMod (3 ^ (n + 1)), (syrDensRhs n i * syrDens (n + 1) (4 * i + 2)) ^ (q / 2)) := by
    have hraw := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod (3 ^ (n + 1))))) fun i _ => hpoint i) hinv_nn
    have hshift :
        ∑ i : ZMod (3 ^ (n + 1)), (syrDens (n + 1) (4 * i + 2)) ^ q =
          ∑ i : ZMod (3 ^ (n + 1)), (syrDens (n + 1) i) ^ q :=
      Fintype.sum_equiv (affineFourAddTwoEquiv3 (n + 1)) _ _ fun _ => rfl
    unfold syrDensMoment
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hraw
    rw [hshift] at hraw
    linarith
  -- Apply concave Jensen for t ↦ t^(q/2) on [0, ∞)
  have hjensen :
      (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
          ∑ i : ZMod (3 ^ (n + 1)), (syrDensRhs n i * syrDens (n + 1) (4 * i + 2)) ^ (q / 2) ≤
        (syrDensCross n) ^ (q / 2) := by
    have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ (q / 2)) :=
      Real.concaveOn_rpow (by linarith) (by linarith)
    have hcard : ((Finset.univ : Finset (ZMod (3 ^ (n + 1)))).card : ℝ) = ((3 ^ (n + 1) : ℕ) : ℝ) := by
      rw [Finset.card_univ, ZMod.card]
    have h3ne : ((3 ^ (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_w2 (n + 1)).ne'
    have hwsum : ∑ _i : ZMod (3 ^ (n + 1)), (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_inv_cancel₀ h3ne]
    have hj := hconc.le_map_sum (t := (Finset.univ : Finset (ZMod (3 ^ (n + 1)))))
      (w := fun _ => (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹))
      (p := fun i => syrDensRhs n i * syrDens (n + 1) (4 * i + 2))
      (fun _ _ => hinv_nn) hwsum (fun i _ => mul_nonneg (syrDensRhs_nonneg _ _) (syrDens_nonneg _ _))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hj
    exact hj
  have h1m2_nn : 0 ≤ 1 - (2 : ℝ) ^ (1 - q) := by
    have : (2 : ℝ) ^ (1 - q) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_zero] at this; linarith
  have hcross_eq : syrDensCross n = (9 / 8 : ℝ) * shellL2 n := (syrDens_l2_increment_eq_shell n).2.2
  rw [syrDensRhs_moment_eq n hq0] at hsum_le
  have hcomb :
      (1 - (1 / 4 : ℝ) ^ q) * syrDensMoment (n + 1) q ≤
        ((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ q + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q) * syrDensMoment n q +
        (1 - (2 : ℝ) ^ (1 - q)) * ((9 / 8 : ℝ) * shellL2 n) ^ (q / 2) := by
    have hjm := mul_le_mul_of_nonneg_left hjensen h1m2_nn
    rw [hcross_eq] at hjm
    linarith
  have hdiv : syrDensMoment (n + 1) q ≤
      (((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ q + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q) * syrDensMoment n q +
        (1 - (2 : ℝ) ^ (1 - q)) * ((9 / 8 : ℝ) * shellL2 n) ^ (q / 2)) / (1 - (1 / 4 : ℝ) ^ q) :=
    (le_div_iff₀ hden_pos).mpr (by linarith)
  have hrew :
      (((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ q + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q) * syrDensMoment n q +
        (1 - (2 : ℝ) ^ (1 - q)) * ((9 / 8 : ℝ) * shellL2 n) ^ (q / 2)) / (1 - (1 / 4 : ℝ) ^ q) =
      (((3 / 4 : ℝ) ^ q + (3 / 2 : ℝ) ^ q) / (3 * (1 - (1 / 4 : ℝ) ^ q))) * syrDensMoment n q +
        ((1 - (2 : ℝ) ^ (1 - q)) / (1 - (1 / 4 : ℝ) ^ q)) * ((9 / 8 : ℝ) * shellL2 n) ^ (q / 2) := by
    field_simp [hden_pos.ne']
  rwa [hrew] at hdiv

/-- **UNCONDITIONAL UNIFORM `L^q` BOUNDEDNESS COROLLARY (`[IH1A]`, `∀ q ∈ (1, 2)`)**:
if the primitive `L^2` Fourier shell energy is uniformly bounded (`∀ n, shellL2 n ≤ C`),
then for EVERY `q ∈ (1, 2)` and EVERY level `n : ℕ`:
`E[h_n^q] ≤ max 1 (((1 - 2^(1 - q)) / (1 - Φ(q))) · ((9/8) · C)^(q / 2))`. -/
theorem syrDens_lq_uniform_bound_of_shellL2_bound {C : ℝ} (hC : ∀ n : ℕ, shellL2 n ≤ C)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (n : ℕ) :
    syrDensMoment n q ≤
      max (1 : ℝ) (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((9 / 8 : ℝ) * C) ^ (q / 2)) := by
  let M : ℝ := max (1 : ℝ) (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((9 / 8 : ℝ) * C) ^ (q / 2))
  induction n with
  | zero =>
      rw [syrDensMoment_zero]
      exact le_max_left _ _
  | succ n ih =>
      have hstep := syrDens_lq_contraction_of_shellL2 n hq1 hq2
      set κ := ((3 / 4 : ℝ) ^ q + (3 / 2 : ℝ) ^ q) / (3 * (1 - (1 / 4 : ℝ) ^ q))
      have hq0 : 0 < q := by linarith
      have h4lt1 : (1 / 4 : ℝ) ^ q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hq0
      have hden_pos : 0 < 1 - (1 / 4 : ℝ) ^ q := by linarith
      have hphi_lt : lyapunovPhi q < 1 := lyapunovPhi_criticality.2.2.1 q hq1 hq2
      have h1mphi : 0 < 1 - lyapunovPhi q := by linarith
      have h1mκ : 1 - κ = (1 - lyapunovPhi q) / (1 - (1 / 4 : ℝ) ^ q) := by
        dsimp only [κ]; unfold lyapunovPhi; field_simp [hden_pos.ne']; ring
      have hshell_nn : 0 ≤ shellL2 n := by
        unfold shellL2; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpow_le : ((9 / 8 : ℝ) * shellL2 n) ^ (q / 2) ≤ ((9 / 8 : ℝ) * C) ^ (q / 2) :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (hC n) (by norm_num)) (by linarith)
      have h1m2_nn : 0 ≤ 1 - (2 : ℝ) ^ (1 - q) := by
        have : (2 : ℝ) ^ (1 - q) ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_zero] at this; linarith
      have hM_ge : ((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((9 / 8 : ℝ) * C) ^ (q / 2) ≤ M :=
        le_max_right _ _
      have hterm_le :
          ((1 - (2 : ℝ) ^ (1 - q)) / (1 - (1 / 4 : ℝ) ^ q)) * ((9 / 8 : ℝ) * C) ^ (q / 2) ≤ (1 - κ) * M := by
        rw [h1mκ]
        have h1 := mul_le_mul_of_nonneg_left hM_ge (div_pos h1mphi hden_pos).le
        have hlhs : (1 - lyapunovPhi q) / (1 - (1 / 4 : ℝ) ^ q) *
            (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((9 / 8 : ℝ) * C) ^ (q / 2)) =
            ((1 - (2 : ℝ) ^ (1 - q)) / (1 - (1 / 4 : ℝ) ^ q)) * ((9 / 8 : ℝ) * C) ^ (q / 2) := by
          field_simp [hden_pos.ne', h1mphi.ne']
        rwa [hlhs] at h1
      calc syrDensMoment (n + 1) q
          ≤ κ * syrDensMoment n q +
              ((1 - (2 : ℝ) ^ (1 - q)) / (1 - (1 / 4 : ℝ) ^ q)) * ((9 / 8 : ℝ) * shellL2 n) ^ (q / 2) :=
            hstep.2.2
        _ ≤ κ * M + ((1 - (2 : ℝ) ^ (1 - q)) / (1 - (1 / 4 : ℝ) ^ q)) * ((9 / 8 : ℝ) * C) ^ (q / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ih hstep.1.le)
              (mul_le_mul_of_nonneg_left hpow_le (div_nonneg h1m2_nn hden_pos.le))
        _ ≤ κ * M + (1 - κ) * M := add_le_add le_rfl hterm_le
        _ = M := by ring

end SubParallelogramAndShellToLqReduction

/-!
## §3. Sharp `a = 4` (`log₂ a = 2`) Constructive-Cone Fourier Mixing Phase Transition (`[IH1B]`)
-/

section SharpAFourConePhaseTransition

open scoped BigOperators
open TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier

/-- Exact `m`-fold `Geom(1/2)` constructive-cone mass at base `a` (`2^(∑(v_i+1)) ≤ a^m`)
over `Fin m → Fin (2 * m)` (capturing ALL tuples with `∑(v_i+1) ≤ 2m`). -/
noncomputable def constructiveConeMass (a m : ℕ) : ℝ :=
  ∑ v ∈ (Finset.univ : Finset (Fin m → Fin (2 * m))).filter
      (fun v => 2 ^ (∑ i : Fin m, ((v i).val + 1)) ≤ a ^ m),
    ((1 / 2 : ℝ) ^ (∑ i : Fin m, ((v i).val + 1)))

/-- Exact `m`-fold `Geom(1/2)` CLT peak mass at total valuation `∑(v_i + 1) = 2m`. -/
noncomputable def geomPeakMass (m : ℕ) : ℝ :=
  ∑ _v ∈ (Finset.univ : Finset (Fin m → Fin (2 * m))).filter
      (fun v => ∑ i : Fin m, ((v i).val + 1) = 2 * m),
    ((1 / 2 : ℝ) ^ (2 * m))

private theorem hockey_stick_Icc (m : ℕ) (hm : 1 ≤ m) :
    ∀ S : ℕ, m ≤ S →
      ∑ t ∈ Finset.Icc m S, Nat.choose (t - 1) (m - 1) = Nat.choose S m := by
  intro S hle
  induction S with
  | zero => omega
  | succ S ih =>
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hsing : Finset.Icc (S + 1) (S + 1) = {S + 1} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hsing, Finset.sum_singleton]; simp
      · have hsplit : Finset.Icc m (S + 1) = insert (S + 1) (Finset.Icc m S) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : S + 1 ∉ Finset.Icc m S := by simp
        rw [hsplit, Finset.sum_insert hnot, ih (by omega), show S + 1 - 1 = S by omega,
          show m = (m - 1) + 1 by omega, Nat.choose_succ_succ, Nat.add_sub_cancel]

private theorem card_geom_sum_eq (m P : ℕ) (hm : 1 ≤ m) :
    ∀ S : ℕ, m ≤ S → S ≤ P + m - 1 →
      ((Finset.univ : Finset (Fin m → Fin P)).filter
        (fun a => ∑ i : Fin m, ((a i).val + 1) = S)).card = Nat.choose (S - 1) (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
      intro S hSm hSP
      cases m with
      | zero =>
          have hP : S - 1 < P := by omega
          let a₀ : Fin 1 → Fin P := fun _ => ⟨S - 1, hP⟩
          have heq : (Finset.univ : Finset (Fin 1 → Fin P)).filter
              (fun a => ∑ i : Fin 1, ((a i).val + 1) = S) = {a₀} := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.sum_univ_one]
            constructor
            · intro h; funext i; fin_cases i; apply Fin.ext; change (a 0).val = S - 1; omega
            · rintro rfl; dsimp only [a₀]; omega
          rw [heq, Finset.card_singleton]; simp
      | succ m =>
          have hm1 : 1 ≤ m + 1 := by omega
          let f : (Fin (m + 2) → Fin P) → ℕ := fun a => ∑ i : Fin (m + 1), ((a i.castSucc).val + 1)
          have hfib := Finset.card_eq_sum_card_fiberwise (f := f)
            (s := (Finset.univ : Finset (Fin (m + 2) → Fin P)).filter
              (fun a => ∑ i : Fin (m + 2), ((a i).val + 1) = S))
            (t := Finset.Icc (m + 1) (S - 1)) ?_
          · rw [hfib]
            have hcard_t : ∀ t ∈ Finset.Icc (m + 1) (S - 1),
                (((Finset.univ : Finset (Fin (m + 2) → Fin P)).filter
                  (fun a => ∑ i : Fin (m + 2), ((a i).val + 1) = S)).filter (fun a => f a = t)).card =
                Nat.choose (t - 1) m := by
              intro t ht
              simp only [Finset.mem_Icc] at ht
              have hlast_lt : S - t - 1 < P := by omega
              have hbij :
                  (((Finset.univ : Finset (Fin (m + 2) → Fin P)).filter
                    (fun a => ∑ i : Fin (m + 2), ((a i).val + 1) = S)).filter (fun a => f a = t)).card =
                  ((Finset.univ : Finset (Fin (m + 1) → Fin P)).filter
                    (fun b => ∑ i : Fin (m + 1), ((b i).val + 1) = t)).card := by
                refine Finset.card_bij (fun a _ => fun i : Fin (m + 1) => a i.castSucc) ?_ ?_ ?_
                · intro a ha
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
                  exact ha.2
                · intro a₁ ha₁ a₂ ha₂ heq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
                  funext i
                  refine Fin.lastCases ?_ (fun j => congrFun heq j) i
                  have h1 := ha₁.1; rw [Fin.sum_univ_castSucc] at h1
                  have h2 := ha₂.1; rw [Fin.sum_univ_castSucc] at h2
                  dsimp only [f] at ha₁ ha₂
                  apply Fin.ext; omega
                · intro b hb
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
                  refine ⟨Fin.snoc b ⟨S - t - 1, hlast_lt⟩, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
                    constructor
                    · rw [Fin.sum_univ_castSucc]
                      simp only [Fin.snoc_castSucc, Fin.snoc_last]
                      omega
                    · simp only [Fin.snoc_castSucc]; exact hb
                  · funext j; exact Fin.snoc_castSucc _ _ _
              rw [hbij, ih hm1 t ht.1 (by omega)]; rfl
            rw [Finset.sum_congr rfl hcard_t]
            exact hockey_stick_Icc (m + 1) (by omega) (S - 1) (by omega)
          · intro a ha
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            simp only [Finset.mem_coe, Finset.mem_Icc, f]
            rw [Fin.sum_univ_castSucc] at ha
            have hlo : m + 1 ≤ ∑ i : Fin (m + 1), ((a i.castSucc).val + 1) := by
              calc m + 1 = ∑ _i : Fin (m + 1), 1 := by simp
                _ ≤ ∑ i : Fin (m + 1), ((a i.castSucc).val + 1) := Finset.sum_le_sum fun _ _ => by omega
            omega

private theorem neg_binom_pascal_sum (m : ℕ) (hm : 1 ≤ m) :
    ∀ n : ℕ, m ≤ n →
      ∑ S ∈ Finset.Icc m n, Nat.choose (S - 1) (m - 1) * 2 ^ (n - S) =
        ∑ k ∈ Finset.Icc m n, Nat.choose n k := by
  intro n hmn
  induction n with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · have hsing : Finset.Icc (n + 1) (n + 1) = {n + 1} := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
        rw [hsing, Finset.sum_singleton, Finset.sum_singleton]; simp
      · have hsplit : Finset.Icc m (n + 1) = insert (n + 1) (Finset.Icc m n) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : n + 1 ∉ Finset.Icc m n := by simp
        rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, pow_zero, mul_one,
          show n + 1 - 1 = n by omega]
        have h2 : ∑ S ∈ Finset.Icc m n, Nat.choose (S - 1) (m - 1) * 2 ^ (n + 1 - S) =
            2 * ∑ S ∈ Finset.Icc m n, Nat.choose (S - 1) (m - 1) * 2 ^ (n - S) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          simp only [Finset.mem_Icc] at hS
          rw [show n + 1 - S = (n - S) + 1 by omega, pow_succ']; ring
        rw [h2, ih (by omega)]
        -- Now prove: C(n, m - 1) + 2 * ∑_{k=m}^n C(n, k) = ∑_{k=m}^{n+1} C(n+1, k)
        rw [Finset.sum_insert hnot, Nat.choose_self]
        have hpas : ∑ k ∈ Finset.Icc m n, Nat.choose (n + 1) k =
            ∑ k ∈ Finset.Icc m n, Nat.choose n (k - 1) + ∑ k ∈ Finset.Icc m n, Nat.choose n k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [Finset.mem_Icc] at hk
          rw [show k = (k - 1) + 1 by omega, Nat.choose_succ_succ, Nat.add_sub_cancel]
        have hshift : ∑ k ∈ Finset.Icc m n, Nat.choose n (k - 1) =
            Nat.choose n (m - 1) + ∑ k ∈ Finset.Icc m (n - 1), Nat.choose n k := by
          have h1 : Finset.Icc m n = insert m (Finset.Icc (m + 1) n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp)]
          congr 1
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
          · intro j hj; simp only [Finset.mem_Icc] at hj
            exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro _ _; rfl
        have hsplit_n : ∑ k ∈ Finset.Icc m n, Nat.choose n k =
            ∑ k ∈ Finset.Icc m (n - 1), Nat.choose n k + Nat.choose n n := by
          have h1 : Finset.Icc m n = insert n (Finset.Icc m (n - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [h1, Finset.sum_insert (by simp; omega), add_comm]
        rw [hpas, hshift]
        have hnn : Nat.choose n n = 1 := Nat.choose_self n
        omega

private theorem sum_choose_ge_half_eq (m : ℕ) :
    2 * (∑ k ∈ Finset.Icc m (2 * m), Nat.choose (2 * m) k) =
      2 ^ (2 * m) + Nat.choose (2 * m) m := by
  have hall : ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hpart :
      ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k =
        ∑ k ∈ Finset.range m, Nat.choose (2 * m) k +
        ∑ k ∈ Finset.Icc m (2 * m), Nat.choose (2 * m) k := by
    have hunion : Finset.range (2 * m + 1) = Finset.range m ∪ Finset.Icc m (2 * m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range m) (Finset.Icc m (2 * m)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hsymm :
      ∑ k ∈ Finset.range m, Nat.choose (2 * m) k =
        ∑ k ∈ Finset.Icc (m + 1) (2 * m), Nat.choose (2 * m) k := by
    refine Finset.sum_bij (fun k _ => 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_range] at hk₁ hk₂; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨2 * m - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk; simp only [Finset.mem_range] at hk
      exact (Nat.choose_symm (by omega)).symm
  have hsplit_m :
      ∑ k ∈ Finset.Icc m (2 * m), Nat.choose (2 * m) k =
        Nat.choose (2 * m) m + ∑ k ∈ Finset.Icc (m + 1) (2 * m), Nat.choose (2 * m) k := by
    have h1 : Finset.Icc m (2 * m) = insert m (Finset.Icc (m + 1) (2 * m)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
  omega

/-- **Sharp Central-Binomial Lower Bound (`∀ m ≥ 1`)**:
`1 / (2 · √m) ≤ C(2m, m) / 4^m` (exact at `m = 1`: `1/2 = 2/4`). -/
theorem centralBinom_div_four_pow_ge {m : ℕ} (hm : 1 ≤ m) :
    1 / (2 * Real.sqrt (m : ℝ)) ≤ (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          norm_num [Nat.choose]
      | succ m =>
          have ih' := ih (by omega)
          have hstep_nat : Nat.choose (2 * (m + 2)) (m + 2) * (m + 2) =
              (4 * m + 6) * Nat.choose (2 * (m + 1)) (m + 1) := by
            have hd : Nat.choose (2 * m + 3) (m + 2) = Nat.choose (2 * m + 3) (m + 1) := by
              have := Nat.choose_symm (n := 2 * m + 3) (k := m + 1) (by omega)
              simpa [show 2 * m + 3 - (m + 1) = m + 2 by omega] using this
            have hstep1 : Nat.choose (2 * m + 4) (m + 2) * (m + 2) =
                (2 * m + 4) * Nat.choose (2 * m + 3) (m + 1) :=
              (Nat.add_one_mul_choose_eq (2 * m + 3) (m + 1)).symm
            have hstep2 : Nat.choose (2 * m + 3) (m + 1) * (m + 2) =
                (2 * m + 3) * Nat.choose (2 * m + 2) (m + 1) := by
              have hs := (Nat.add_one_mul_choose_eq (2 * m + 2) (m + 1)).symm
              rw [hd] at hs; exact hs
            have hmul : Nat.choose (2 * m + 4) (m + 2) * (m + 2) * (m + 2) =
                (2 * m + 4) * ((2 * m + 3) * Nat.choose (2 * m + 2) (m + 1)) := by
              rw [hstep1, mul_assoc, hstep2]
            have hdiv : (2 * m + 4) * ((2 * m + 3) * Nat.choose (2 * m + 2) (m + 1)) =
                ((4 * m + 6) * Nat.choose (2 * m + 2) (m + 1)) * (m + 2) := by ring
            rw [hdiv] at hmul
            have hcancel := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 2) hmul
            simpa [show 2 * (m + 2) = 2 * m + 4 by omega, show 2 * (m + 1) = 2 * m + 2 by omega] using hcancel
          have hstepR :
              (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) / (4 : ℝ) ^ (m + 2) =
                ((2 * (m + 1 : ℝ) + 1) / (2 * (m + 1 : ℝ) + 2)) *
                  ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) := by
            have hcast : (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) * ((m + 2 : ℕ) : ℝ) =
                ((4 * m + 6 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) := by exact_mod_cast hstep_nat
            have hm2_ne : (m : ℝ) + 2 ≠ 0 := by positivity
            have h4ne : (4 : ℝ) ^ (m + 1) ≠ 0 := by positivity
            rw [pow_succ]
            push_cast at hcast
            have hc' : (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) =
                (4 * (m : ℝ) + 6) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / ((m : ℝ) + 2) := by
              rw [eq_div_iff hm2_ne]; exact hcast
            rw [hc']
            field_simp [hm2_ne, h4ne]
            ring
          have hrat :
              1 / (2 * Real.sqrt ((m + 2 : ℕ) : ℝ)) ≤
                ((2 * (m + 1 : ℝ) + 1) / (2 * (m + 1 : ℝ) + 2)) * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
            have hs1 : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
            have hs2 : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
            have hden : 0 < 2 * (m + 1 : ℝ) + 2 := by positivity
            have hsq :
                ((2 * (m + 1 : ℝ) + 2) * Real.sqrt ((m + 1 : ℕ) : ℝ)) ^ 2 ≤
                  ((2 * (m + 1 : ℝ) + 1) * Real.sqrt ((m + 2 : ℕ) : ℝ)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              push_cast; nlinarith
            have hlin : (2 * (m + 1 : ℝ) + 2) * Real.sqrt ((m + 1 : ℕ) : ℝ) ≤
                (2 * (m + 1 : ℝ) + 1) * Real.sqrt ((m + 2 : ℕ) : ℝ) :=
              le_of_sq_le_sq hsq (by positivity)
            rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          calc 1 / (2 * Real.sqrt ((m + 2 : ℕ) : ℝ))
              ≤ ((2 * (m + 1 : ℝ) + 1) / (2 * (m + 1 : ℝ) + 2)) * (1 / (2 * Real.sqrt ((m + 1 : ℕ) : ℝ))) := hrat
            _ ≤ ((2 * (m + 1 : ℝ) + 1) / (2 * (m + 1 : ℝ) + 2)) *
                  ((Nat.choose (2 * (m + 1)) (m + 1) : ℝ) / (4 : ℝ) ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left ih' (by positivity)
            _ = (Nat.choose (2 * (m + 2)) (m + 2) : ℝ) / (4 : ℝ) ^ (m + 2) := hstepR.symm

/-- **SHARP `a = 4` (`log₂ a = 2`) CONSTRUCTIVE-CONE FOURIER MIXING PHASE TRANSITION (`[IH1B]`)**:
establishes the sharp qualitative transition at `a = 4` separating `3x + 1` (`a = 3 < 4`)
from ALL `a ≥ 4` (and in particular `5x + 1, 7x + 1`, `a ≥ 5`):
1. **Exact CLT peak lower bound (`∀ m ≥ 1`)**: `geomPeakMass m = (1/2) · C(2m, m) / 4^m ≥ 1 / (4 √m)`.
2. **Subcritical `a = 3` (`log₂ 3 < 2`) — Exponential Cramér Decay**:
   `constructiveConeMass 3 m ≤ cramerFourierRate ^ m < (946506 / 1000000) ^ m` and
   `Filter.Tendsto (constructiveConeMass 3) Filter.atTop (nhds 0)`.
3. **Critical & Supercritical `a ≥ 4` (`log₂ a ≥ 2`) — Permanent `> 1/2` Zero-Phase Cone Persistence**:
   for EVERY `a ≥ 4` and EVERY `m ≥ 1`,
   `1 / 2 + 1 / (4 √m) ≤ constructiveConeMass a m` (hence `1 / 2 < constructiveConeMass a m` forever!),
   `geomPeakMass m ≤ constructiveConeMass a m`, AND for EVERY `a ≥ 5`, the zero-phase peak ratio
   `(2^(2m) : ℝ) / (a^m : ℝ) = (4 / a)^m` tends exponentially to `0`! -/
theorem cone_mass_phase_transition_at_four :
    (∀ m : ℕ, 1 ≤ m →
      geomPeakMass m = (1 / 2 : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ∧
      1 / (4 * Real.sqrt (m : ℝ)) ≤ geomPeakMass m) ∧
    ((∀ m : ℕ, 1 ≤ m →
        constructiveConeMass 3 m ≤ cramerFourierRate ^ m ∧
        cramerFourierRate ^ m < ((946506 : ℝ) / 1000000) ^ m) ∧
      Filter.Tendsto (constructiveConeMass 3) Filter.atTop (nhds 0)) ∧
    (∀ a : ℕ, 4 ≤ a → ∀ m : ℕ, 1 ≤ m →
      1 / 2 + 1 / (4 * Real.sqrt (m : ℝ)) ≤ constructiveConeMass a m ∧
      geomPeakMass m ≤ constructiveConeMass a m) ∧
    (∀ a : ℕ, 5 ≤ a →
      (∀ m : ℕ, ((2 : ℝ) ^ (2 * m)) / ((a : ℝ) ^ m) = ((4 : ℝ) / (a : ℝ)) ^ m) ∧
      Filter.Tendsto (fun m : ℕ => ((2 : ℝ) ^ (2 * m)) / ((a : ℝ) ^ m)) Filter.atTop (nhds 0)) := by
  have hpeak : ∀ m : ℕ, 1 ≤ m →
      geomPeakMass m = (1 / 2 : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) ∧
      1 / (4 * Real.sqrt (m : ℝ)) ≤ geomPeakMass m := by
    intro m hm
    unfold geomPeakMass
    rw [Finset.sum_const, nsmul_eq_mul, card_geom_sum_eq m (2 * m) hm (2 * m) (by omega) (by omega)]
    have hch : 2 * Nat.choose (2 * m - 1) (m - 1) = Nat.choose (2 * m) m := by
      have h := Nat.add_one_mul_choose_eq (2 * m - 1) (m - 1)
      have h1 : 2 * m - 1 + 1 = 2 * m := by omega
      have h2 : m - 1 + 1 = m := by omega
      rw [h1, h2] at h
      have h3 : (2 * Nat.choose (2 * m - 1) (m - 1)) * m = Nat.choose (2 * m) m * m := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right (by omega) h3
    have hchR : (Nat.choose (2 * m - 1) (m - 1) : ℝ) = (1 / 2 : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
      have : (2 : ℝ) * (Nat.choose (2 * m - 1) (m - 1) : ℝ) = (Nat.choose (2 * m) m : ℝ) := by
        exact_mod_cast hch
      linarith
    have hpow4 : ((1 / 2 : ℝ) ^ (2 * m)) = ((4 : ℝ) ^ m)⁻¹ := by
      rw [pow_mul, show ((1 / 2 : ℝ) ^ 2) = (4 : ℝ)⁻¹ by norm_num, inv_pow]
    have heq : (Nat.choose (2 * m - 1) (m - 1) : ℝ) * ((1 / 2 : ℝ) ^ (2 * m)) =
        (1 / 2 : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
      rw [hchR, hpow4, div_eq_mul_inv]; ring
    rw [heq]
    refine ⟨rfl, ?_⟩
    have hcb := centralBinom_div_four_pow_ge hm
    have := mul_le_mul_of_nonneg_left hcb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsimp : (1 / 2 : ℝ) * (1 / (2 * Real.sqrt (m : ℝ))) = 1 / (4 * Real.sqrt (m : ℝ)) := by ring
    rwa [hsimp] at this
  have hsub : ∀ m : ℕ, 1 ≤ m →
      constructiveConeMass 3 m ≤ cramerFourierRate ^ m ∧
      cramerFourierRate ^ m < ((946506 : ℝ) / 1000000) ^ m := by
    intro m hm
    let S := Nat.log 2 (3 ^ m)
    have hcone : 2 ^ S ≤ 3 ^ m := Nat.pow_log_le_self 2 (by positivity)
    have hfilt_sub :
        (Finset.univ : Finset (Fin m → Fin (2 * m))).filter
          (fun v => 2 ^ (∑ i : Fin m, ((v i).val + 1)) ≤ 3 ^ m) ⊆
        (Finset.univ : Finset (Fin m → Fin (2 * m))).filter
          (fun v => ∑ i : Fin m, ((v i).val + 1) ≤ S) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact Nat.le_log_of_pow_le (by decide) hv
    have hle : constructiveConeMass 3 m ≤ cramerFourierRate ^ m := by
      unfold constructiveConeMass
      exact (Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub fun _ _ _ => by positivity).trans
        (geom_sum_lower_tail_le_cramerFourierRate hcone)
    have hlt : cramerFourierRate ^ m < ((946506 : ℝ) / 1000000) ^ m := by
      have hpos : 0 ≤ cramerFourierRate := by linarith [cramerFourierRate_bounds.1.1]
      exact pow_lt_pow_left₀ cramerFourierRate_bounds.1.2 hpos (by omega)
    exact ⟨hle, hlt⟩
  have htend3 : Filter.Tendsto (constructiveConeMass 3) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun m : ℕ => ((946506 : ℝ) / 1000000) ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow ?_ ?_
    · exact Filter.Eventually.of_forall fun m => by
        unfold constructiveConeMass; exact Finset.sum_nonneg fun _ _ => by positivity
    · refine Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩
      exact (hsub m hm).1.trans (hsub m hm).2.le
  have hsuper : ∀ a : ℕ, 4 ≤ a → ∀ m : ℕ, 1 ≤ m →
      1 / 2 + 1 / (4 * Real.sqrt (m : ℝ)) ≤ constructiveConeMass a m ∧
      geomPeakMass m ≤ constructiveConeMass a m := by
    intro a ha m hm
    have h2m_le : 2 ^ (2 * m) ≤ a ^ m := by
      calc 2 ^ (2 * m) = (2 ^ 2) ^ m := by rw [pow_mul]
        _ = 4 ^ m := by norm_num
        _ ≤ a ^ m := Nat.pow_le_pow_left ha m
    have hsub_2m :
        (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => ∑ i : Fin m, ((v i).val + 1) ≤ 2 * m) ⊆
        (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => 2 ^ (∑ i : Fin m, ((v i).val + 1)) ≤ a ^ m) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact le_trans (Nat.pow_le_pow_right (by decide) hv) h2m_le
    have hmass_2m :
        ∑ v ∈ (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => ∑ i : Fin m, ((v i).val + 1) ≤ 2 * m),
          ((1 / 2 : ℝ) ^ (∑ i : Fin m, ((v i).val + 1))) =
        1 / 2 + (1 / 2 : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m) := by
      let f : (Fin m → Fin (2 * m)) → ℕ := fun v => ∑ i : Fin m, ((v i).val + 1)
      have hfib := Finset.sum_fiberwise_of_maps_to (g := f)
        (s := (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => f v ≤ 2 * m))
        (t := Finset.Icc m (2 * m))
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          simp only [Finset.mem_Icc]
          refine ⟨?_, hv⟩
          calc m = ∑ _i : Fin m, 1 := by simp
            _ ≤ ∑ i : Fin m, ((v i).val + 1) := Finset.sum_le_sum fun _ _ => by omega)
        (fun v => (1 / 2 : ℝ) ^ (f v))
      rw [← hfib]
      have hterm : ∀ S ∈ Finset.Icc m (2 * m),
          ∑ v ∈ ((Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => f v ≤ 2 * m)).filter (fun v => f v = S),
            ((1 / 2 : ℝ) ^ (f v)) =
          (Nat.choose (S - 1) (m - 1) : ℝ) * ((1 / 2 : ℝ) ^ S) := by
        intro S hS
        simp only [Finset.mem_Icc] at hS
        have hfeq :
            ((Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => f v ≤ 2 * m)).filter (fun v => f v = S) =
            (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => f v = S) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hfeq]
        have hconst : ∑ v ∈ (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => f v = S), ((1 / 2 : ℝ) ^ (f v)) =
            ∑ _v ∈ (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => f v = S), ((1 / 2 : ℝ) ^ S) :=
          Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, card_geom_sum_eq m (2 * m) hm S hS.1 (by omega)]
      rw [Finset.sum_congr rfl hterm]
      have hnat_sum :
          2 * (∑ S ∈ Finset.Icc m (2 * m), Nat.choose (S - 1) (m - 1) * 2 ^ (2 * m - S)) =
            2 ^ (2 * m) + Nat.choose (2 * m) m := by
        rw [neg_binom_pascal_sum m hm (2 * m) (by omega), sum_choose_ge_half_eq m]
      have hcast_sum :
          (2 : ℝ) * (∑ S ∈ Finset.Icc m (2 * m), (Nat.choose (S - 1) (m - 1) : ℝ) * (2 : ℝ) ^ (2 * m - S)) =
            (2 : ℝ) ^ (2 * m) + (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hnat_sum
      have h2m_ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      have hrew :
          ∑ S ∈ Finset.Icc m (2 * m), (Nat.choose (S - 1) (m - 1) : ℝ) * ((1 / 2 : ℝ) ^ S) =
            (∑ S ∈ Finset.Icc m (2 * m), (Nat.choose (S - 1) (m - 1) : ℝ) * (2 : ℝ) ^ (2 * m - S)) /
              (2 : ℝ) ^ (2 * m) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun S hS => ?_
        simp only [Finset.mem_Icc] at hS
        have hpowS : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ S * (2 : ℝ) ^ (2 * m - S) := by
          rw [← pow_add, Nat.add_sub_of_le hS.2]
        rw [hpowS, one_div, inv_pow]
        field_simp [show (2 : ℝ) ^ S ≠ 0 by positivity, show (2 : ℝ) ^ (2 * m - S) ≠ 0 by positivity]
      rw [hrew]
      have h4pow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [pow_mul]; norm_num
      rw [h4pow]
      field_simp [h2m_ne]
      linarith
    have hcone_ge : 1 / 2 + 1 / (4 * Real.sqrt (m : ℝ)) ≤ constructiveConeMass a m := by
      unfold constructiveConeMass
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub_2m (f := fun v => (1 / 2 : ℝ) ^ (∑ i : Fin m, ((v i).val + 1)))
        fun _ _ _ => by positivity
      rw [hmass_2m] at hle
      have hcb := (hpeak m hm).2
      rw [(hpeak m hm).1] at hcb
      linarith
    have hpeak_le : geomPeakMass m ≤ constructiveConeMass a m := by
      unfold geomPeakMass constructiveConeMass
      have hsub_p :
          (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => ∑ i : Fin m, ((v i).val + 1) = 2 * m) ⊆
          (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => 2 ^ (∑ i : Fin m, ((v i).val + 1)) ≤ a ^ m) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rw [hv]; exact h2m_le
      have hrew :
          ∑ v ∈ (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => ∑ i : Fin m, ((v i).val + 1) = 2 * m),
            ((1 / 2 : ℝ) ^ (2 * m)) =
          ∑ v ∈ (Finset.univ : Finset (Fin m → Fin (2 * m))).filter (fun v => ∑ i : Fin m, ((v i).val + 1) = 2 * m),
            ((1 / 2 : ℝ) ^ (∑ i : Fin m, ((v i).val + 1))) :=
        Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_p fun _ _ _ => by positivity
    exact ⟨hcone_ge, hpeak_le⟩
  have hfive : ∀ a : ℕ, 5 ≤ a →
      (∀ m : ℕ, ((2 : ℝ) ^ (2 * m)) / ((a : ℝ) ^ m) = ((4 : ℝ) / (a : ℝ)) ^ m) ∧
      Filter.Tendsto (fun m : ℕ => ((2 : ℝ) ^ (2 * m)) / ((a : ℝ) ^ m)) Filter.atTop (nhds 0) := by
    intro a ha
    have heq : ∀ m : ℕ, ((2 : ℝ) ^ (2 * m)) / ((a : ℝ) ^ m) = ((4 : ℝ) / (a : ℝ)) ^ m := fun m => by
      rw [div_pow, pow_mul]; norm_num
    refine ⟨heq, ?_⟩
    simp_rw [heq]
    have haR : (5 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one (by linarith)).mpr (by linarith))
  exact ⟨hpeak, ⟨hsub, htend3⟩, hsuper, hfive⟩

end SharpAFourConePhaseTransition

/-!
## §4. Complete `44`-Point `{4, 8, ..., 176}` `4ℤ` Witness Ladder (`Reports IG4B + IH4A`)
-/

section FortyFourPointWitnessLadder176

open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
open UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
open CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder
open UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
open CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder
open KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier

private theorem fastPow12_eq_w2a (b e : ℕ) (he : e < 4096) : fastPow12 b e = b ^ e := by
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

private def chunksLen15 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen15 rest

private def chunksLast15 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast15 mid oNext rest

private def trajCheckLoop15 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o, _ => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o, p3o =>
      let odd := Nat.beq (cur % 2) 1
      let cur' := if odd then (Nat.add (Nat.mul 3 cur) 1) / 2 else cur / 2
      let o' := if odd then Nat.add o 1 else o
      let p2' := Nat.mul 2 p2t
      let p3' := if odd then Nat.mul 3 p3o else p3o
      let survHere := Nat.ble p2' p3'
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop15 rem (Nat.add t 1) r0 p2' cur' o' p3'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private def trajCheckChunks15 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop15 k t r0 (fastPow12 2 t) cur o (fastPow12 3 o)
      res.1 && res.2.1 && Nat.beq res.2.2.1 mid && Nat.beq res.2.2.2 oNext &&
        trajCheckChunks15 r0 (Nat.add t k) mid oNext rest

private theorem trajCheckLoop15_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop15 rem t r₀ (2 ^ t) cur o (3 ^ o)
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop15, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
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
        simp only [trajCheckLoop15, hbo, ↓reduceIte, hstep, hpow, hpow3, hadd1, haddo]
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
        simp only [trajCheckLoop15, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow, hadd1]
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

private theorem trajCheckChunks15_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen15 chunks < 4096 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks15 r₀ t cur o chunks = true →
      let K := t + chunksLen15 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast15 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast15 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen15, chunksLast15] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen15] at hlt
      dsimp only [trajCheckChunks15] at hchk
      have ho_lt : o < 4096 := by have := compOddCount_le t r₀; omega
      rw [fastPow12_eq_w2a 2 t (by omega), fastPow12_eq_w2a 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid_b⟩, hoNext_b⟩, hrest⟩
      have hmid := Nat.eq_of_beq_eq_true hmid_b
      have hoNext := Nat.eq_of_beq_eq_true hoNext_b
      have s := trajCheckLoop15_sound k t r₀ cur o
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
      have hlen_eq : t + (k + chunksLen15 rest) = t + k + chunksLen15 rest := by omega
      simpa only [chunksLen15, chunksLast15, hlen_eq] using hrec

private theorem trajCheckChunks15_sound {r₀ K endVal oEnd : ℕ} {chunks : List (ℕ × ℕ × ℕ)}
    (hK : chunksLen15 chunks = K) (hKlt : K < 4096)
    (hEnd : chunksLast15 r₀ 0 chunks = (endVal, oEnd))
    (hchk : trajCheckChunks15 r₀ 0 r₀ 0 chunks = true) :
    IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
      compIter K r₀ = endVal ∧ compOddCount K r₀ = oEnd := by
  have h := trajCheckChunks15_aux r₀ chunks 0 r₀ 0 (by omega) rfl rfl
    (fun j hj1 hj0 => by omega)
    (fun j hj0 => by
      have hj : j = 0 := Nat.le_zero.mp hj0
      rw [hj, compIter_zero])
    hchk
  rw [Nat.zero_add, hK, hEnd] at h
  exact h

private theorem witness_pair_from_chunks15 {d K oEnd oLo r₁ endVal : ℕ}
    {ca cb : List (ℕ × ℕ × ℕ)}
    (hrpos : 0 < r₁) (hKlt : K < 4096) (hoLolt : oLo < 4096)
    (hca_len : chunksLen15 ca = K) (hcb_len : chunksLen15 cb = K)
    (hca_last : chunksLast15 r₁ 0 ca = (endVal, oEnd))
    (hcb_last : chunksLast15 (r₁ + d) 0 cb = (endVal, oEnd))
    (hchkA : trajCheckChunks15 r₁ 0 r₁ 0 ca = true)
    (hchkB : trajCheckChunks15 (r₁ + d) 0 (r₁ + d) 0 cb = true)
    (hchkR : Nat.ble (r₁ + d + 1) (fastPow12 2 K) = true)
    (hchkO : Nat.ble (fastPow12 3 oLo + 1) (fastPow12 2 K) = true) :
    0 < r₁ ∧ r₁ + d < 2 ^ K ∧
    IsCoeffSurv K r₁ ∧ IsCoeffSurv K (r₁ + d) ∧
    (∀ t ≤ K, r₁ ≤ compIter t r₁ ∧ r₁ + d ≤ compIter t (r₁ + d)) ∧
    compOddCount K r₁ = oEnd ∧ compOddCount K (r₁ + d) = oEnd ∧
    3 ^ oLo < 2 ^ K ∧
    compIter K r₁ = endVal ∧ compIter K (r₁ + d) = endVal ∧
    ∀ q : ℕ, compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + (r₁ + d)) := by
  have ⟨hsA, hndA, hendA, hoA⟩ := trajCheckChunks15_sound hca_len hKlt hca_last hchkA
  have ⟨hsB, hndB, hendB, hoB⟩ := trajCheckChunks15_sound hcb_len hKlt hcb_last hchkB
  have hR : r₁ + d < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkR)
    rwa [fastPow12_eq_w2a 2 K hKlt] at h
  have hO : 3 ^ oLo < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkO)
    rwa [fastPow12_eq_w2a 3 oLo hoLolt, fastPow12_eq_w2a 2 K hKlt] at h
  refine ⟨hrpos, hR, hsA, hsB, fun t ht => ⟨hndA t ht, hndB t ht⟩, hoA, hoB, hO, hendA, hendB, ?_⟩
  intro q
  rw [add_comm (2 ^ K * q) r₁, add_comm (2 ^ K * q) (r₁ + d)]
  change _root_.compStep^[K] (r₁ + 2 ^ K * q) = _root_.compStep^[K] ((r₁ + d) + 2 ^ K * q)
  rw [compIter_add_pow_two, compIter_add_pow_two, hoA, hoB]
  change compIter K r₁ + 3 ^ oEnd * q = compIter K (r₁ + d) + 3 ^ oEnd * q
  rw [hendA, hendB]

def w172R1 : ℕ := 397307314912651044045460238592087473651937077808516183031652963495705847179318916110676009727349710791453926313089765468327879865177478674190636177441789734831138520122367594732427238145983386879615311872167021854532002437559681369379387686898724607523124771692554182109922582985641239057173967621328596910729032246141062764522338962001820064465109147
def w172End : ℕ := 1723916971552183533285329226962447873861111042630438560815214696026715213577873840481624540452686801749047327325457775741565841769408612100644042346261383840904397708495626012398830353823260352175343836218936790434463251949169443210113619967040564176528083033841427671772499543305008625411603737122955449029916256894353933179741318757112128870014552670
private def w172ChunksA : List (ℕ × ℕ × ℕ) := [(80, 707800554616247474155167688704034803129048281188907394095497836713814665083657059030851620494259682985286915844369347346556271582648821129294164664675871306216216164648934556642517843451431572891816599640477622811000397342901659658105392868944459686054196568936779727346219790953624641379264866349118248341421548763275107859624878033869657790901152417, 51), (80, 420314121513392827629707718192080218555274439266852151641431031267667042906129070333931086537156365217317277036995371763926286336715460292673336935738215100938447525095740472739201585639825763797587177198173295623613291544672916761449209144797187907523588910587717892320060980133370638865095168146741234027281084420314728321368335667800677512725374843, 101), (80, 748787040041349462015850935438121931199526565244687876049784289079435244240052100554422870391149229839532829051514676119457799147366975139242869931470405869613188825611518101639093804429600488920856980952795209426504812165823041016904096907790081331138829586377835268668332681052448944258206671085054054433193881085950237060592607028199087887620203169, 152), (80, 444653179321440740110554015400164124285221017452129485529629327167491570101954977621849937821051080498809573643151728284933084539578931597616339398997826207351561703769100137298113460044158461957241617169011024986025175104063878218189403827162325172764166040611585565869670966008165923154884542818578386562693592857807461860140067792441890087096166267, 202), (80, 792146922854382143037699876473772964887430089086571246943710530791436525249314986805191913262401751403801310676492890268388197663418160036045471897285602715598447868550014712379829798947145762990864880409265881986094291940988668799056495382542826735835826503560816659105184326496073813948916532286662901915226209130852559257359444189134729316121027233, 253), (80, 470401634779157252256478091813869337747916713842347750904452563954723708406823547971411274742209309366805182594860087888673771795320950349107679431084414817611314403525182681560208178974591525866829107449166261715712615506763313342969857551997677931970791051022006143953797024054103352745952247224833912846891230601695202973771129938421976044706080635, 303), (80, 838017638971175136574041841939730906096789184905237667774917898979182515431440527314580545581714812403748835027688904199689364190447315166495151176242654114407872129029104990991797562089950487205371607053439832715271002072227108067387236228194351698088455052687873790093448758357396844548358524302462429856574451341122427621561761685961553893188914934, 354), (80, 497641101634722647056537309304304811791099014550089505179892832583261902761110405901354268781250738967991838814021044885795509538381341010938816885556835845885219416254400823190644967004679359644025699219007302028075122744657767196765961955899455562091026023287207208635313574068429022853172605618451863282731976588272189081537858606059591316453741751, 404), (80, 886544582785584531346044687694968569188141642935989079973228953073128940064964414152793767121606616397272208056138959277976145154464388356904384854867527007210277207142805831017071685466484480438348415731887587503110010593644401365800883749356103020041323686854864238026138202129483673889270230615194304835481090147902171796754817072108602429820129014, 455), (80, 526457919629647479364993447255616550686330129193976240734022396636955356071764724316330234733900452433863388550455881845871213899652035481077925679136147137215882877108007642069134666625076716217986090390727928848575458969667683715143170635825503079668106264310784185718540624509135361958339238154477554542412965857284114490927747397413398228974759019, 505), (80, 937881568019716172896361947671216981587260591396536402212981413431328735524094344701707630434361740804390848397925413578717412558740241164808838376648275394497786960557720847768647057125484744594990053947724270983612432873503154342245961027627177931015724797625861671557520242982321070703199880378635910997643839904979552094631718159145453093508632310, 556), (80, 556943428166058489992635573049608639456541660257308441720220180746280704907400746924208729022445342296216484679451926536839999159439311258126124162008000374510464380550209332693378138892183834686316971149718390077943405522408728229128617681372332681102100559770021287919416849628782691259508060746041071205612941198486563519418390608219056237092655097, 606), (80, 992191315260523858119785459035357138382026007392058181741907597089104623510416884909501654691730797665475667478223268351697620210333905867060521612888220390648986495487113727163767229851788374054767245673519201461528575309845419664624139338127577157210955651218886883415664123682781731340272708857948232474892328608438846777772499713086159876543600854, 657), (80, 589194255821189148687560836040836271946399523766958945306151473799921178423402521453187341422443465613423117172172343239575986364886020612950136901685169754591087281172762828817125498876426176558577955395649256889911959754506608266003256163002930516725246365638944863795872277137807516558341846396012905737328001111556911819733303926180005402581502457, 707), (46, w172End, 737)]
private def w172ChunksB : List (ℕ × ℕ × ℕ) := [(80, 57331844923916045406568582785026819053452910776301498921735324773818987871776221781498981260035034321808240183393917135071057998194554511472827337838745575803513509336563699088043945319565957404237144570878687447691032184775034432306536822384501234570389922083879157915043803067243595951720454174278578115655145449825283736629615120743442281062993369257, 55), (80, 8273042853748111026235537017174714941823466788089450900758286988441490405521338491382765576310848736572455963919179902429361093965570404940689290906135287831771462636459459724925704810148690508827908408791644977759580417473797020615604783597043049583786800527098051274535760271965134284781668194632307709358973584645054797549492950949320735482973556181983, 110), (80, 14738375309133881460857993962228553971800281383711191464287904161950523912376945495212705357908990290931524674220963370059287860617624171665717408861131998731596395654511510794562283352587826423429227956093868107141894217859894916335723339436032170840805582748674931593198792161155352569834281906967118953408555161414758516063644284136042646892028464134373, 161), (80, 2917369509527972695865344895040476819435335095503421554559898015545912191438926608176957442043916139152689612672718489277445967664177370211960802796824737746433596338429066000812922411349723668901462250245881334933311173857763104989540678510012015458505693392452612897670911207979576621819197485432692794237832662740074757264378984786211240861437947812115, 210), (80, 5197275960847601240470348889544424422626428814496993951197684792522615042160755628428864142914617890960340399348469853050894964869686547996494341118090839417041416465556646527924063310892223350983064480365193451710764649424826655990609666204863486213818857689862518100389114366140740293318841368332795299465799158107523641287535313324912959043070061182951, 261), (80, 27776746132074456588492774843517170524676734035676792343157019448962480257714523684163864362252717508800479227043893329738297550741906797164459362726103610565130504213758512163448732760270655010910391965765818588051114233058866889589027118587910884204943240771798440794327760473370748876295734246379217719696080275799500040398211451733879263463849362644620, 313), (80, 610914858809986674562476502774063830544559315795918259807915148355824053749520144412329217729070098242332900735185211161573546494836092756374965207480894849403338782062217538433020422763573905172715901541957638049432560510653561781125295210353682387906483733409459992978124144842542299675753364216495111365442775027678249736118524269065972788134719127441, 360), (80, 264466884693858638274373244193989053483073451391514116722307426840881288865267275222621613955376673967888550811162158115152051384586918248194335784477210398773086891793655027877259551909933803568580661618648459597102271306543668456816499587805162563373216960841776686164359681116499988334112902702475676674838364370047960437681561115462915268807493022679716, 416), (80, 52349571068905980991452592763700199041990575873727219183339196450015190781896083691308319154763749091642526613506949406405213395225967668086847021295072602248759658804575541515727065955110442085404035600552230154471143015544108256249176384515728527230420122385092878391205434697543881459487517847596608506230322892143475342426575193290940864878448807009409, 465), (80, 839343969797698458243634447808916345939881910566927782055788789473420574158404150566184568831656371025714379223928472912154931358134932164298601702537379512247438036279470067926588989097692185430808237590016523705647371470897490503778205237621223546485694183634762375327340844089278217683505289192161118190723466964482781267519399013886321304613724840270495, 518), (80, 55380968709996220293357276648037691545746150661374078014274339481706530503962246960291133869518626432758475207049097746409684494181052500540797097302704013769699822233972858339890840076202748683589567695559170477311330548747487760755281752720357229648547533575009505843800012827863076903953249736478071908499871102549137571635908325579379859718591235288542, 566), (80, 3654105832197509752841681994778482283474369832948200686126364605876347704897456300569733471116263890805476355981884090008207234485081321164565500626934490457163156800789923431801253969271618139376925647713302357301386683632523665911312860607483874720710881772651109670039293950414443237353632386554775468180026507203270343250904060780525227971564910378552, 614), (80, 6509767219424297033123912396730978184924472634499293730408655744501615434851845181891240356432445763483185854324622863655488086200000756393784082302159613983048000396890953163921476795057583522173327898863959480789088982607895798419598978197455033728461080027647116842090172315482730939323529242816998353267768567999967273708965370617558294950002565516653, 665), (80, 104373994835956194122555339422126023066488836436745476284148815129234636994170486467867777970961592603021064937698814087861167256580463893522277901722822766516547338597911416836467330749462267898822409064473078910277233934631582134497678819507480132246327217933842165786847386278131188135760583063514498212650443412908972258130295590611009417051105417632366, 718), (46, w172End, 737)]
private theorem w172_chkA : trajCheckChunks15 w172R1 0 w172R1 0 w172ChunksA = true := by decide +kernel
private theorem w172_chkB : trajCheckChunks15 (w172R1 + 172) 0 (w172R1 + 172) 0 w172ChunksB = true := by decide +kernel
private theorem w172_chkR : Nat.ble (w172R1 + 172 + 1) (fastPow12 2 1166) = true := by decide +kernel
private theorem w172_chkO : Nat.ble (fastPow12 3 735 + 1) (fastPow12 2 1166) = true := by decide +kernel

/-- Explicit `d = +172` non-dropping `S_{1166}` collision witness (`o = 737`). -/
theorem witness_d172_s1166 :
    0 < w172R1 ∧ w172R1 + 172 < 2 ^ 1166 ∧
    IsCoeffSurv 1166 w172R1 ∧ IsCoeffSurv 1166 (w172R1 + 172) ∧
    (∀ t ≤ 1166, w172R1 ≤ compIter t w172R1 ∧ w172R1 + 172 ≤ compIter t (w172R1 + 172)) ∧
    compOddCount 1166 w172R1 = 737 ∧ compOddCount 1166 (w172R1 + 172) = 737 ∧
    3 ^ 735 < 2 ^ 1166 ∧
    compIter 1166 w172R1 = w172End ∧ compIter 1166 (w172R1 + 172) = w172End ∧
    ∀ q : ℕ, compIter 1166 (2 ^ 1166 * q + w172R1) = compIter 1166 (2 ^ 1166 * q + (w172R1 + 172)) :=
  witness_pair_from_chunks15 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w172_chkA w172_chkB w172_chkR w172_chkO


def w176R1 : ℕ := 33521212326930654982088422233618785447409166660752743925425912721504029022304036640825266047467502100256556558613262826373004948889341784822653235479568683167580611057153465603492688539991688307860614723033826226074462954312343840811129832918280573278841500388675669424787814403798195249717495467609650241790904941585416119904613507073700839827536537710326063
def w176End : ℕ := 139946147790655248320598529815547718039243255204016136549116283783795255855666720030153097059984568552697712200372280691538567170427430121670887273064430180123520944542811684240793749262292843510552182386367906417916271905575795840628180597311829942756953233184016568161663148568022586472282433796754600484669661888636731064921859615058427115320241133827071127
private def w176ChunksA : List (ℕ × ℕ × ℕ) := [(80, 59717835000412211595315359105145267752604048400894488838730151179045431974188172711602738652528030884921680848697285224863630804656586561088092548554204237190918134042390211031476498501413313399026145734532710548602652101919020388714890606315016401963146800944272425675969525398295610715093919393905990713527024150326309283798191435735946969521028622695164577, 51), (80, 35462319424839609198576281143733002681049070533312881397464494264870370775108012592399652067986721782515809382069455301229737354944703653014415245254222956506975341818629481747222513233069905958682507484486942298620897046339482411530619558737808090278039372040436338375892032687803531864773862142110838606033088213639421449523209373602604689148914873268152187, 101), (80, 63175905438333927747235500064736954246800294968535600366890628117798114368372413885189066018878615675299398391972387711759290075954490040690550440706484095303000224850584961058695125211820129058009578201974557898478463861286644205667135474839840214254129142590124410393134088040335215934674285290365791288283442431723932052096783564366702926414370684190810785, 152), (80, 37515829878832598191134680388945103360802493792077350660448559599723136994587706588906948256829753711858758207180216304651430475265803334146037852862724939943610204747229360857608598439169352872559495052788809112922666135616114060126335854865150903153983229111142502096663901168485268537326553795538760092395700826337465401440622850759930734213655258746726267, 202), (80, 66834221768517906019737635775926016778139529411099829224217434425100601895806753029236116231637392088786748262182797603487374443312493997260179089453424767681034264586800657255989694819456657164273544347975586038451804928510037916469463244260766478231718570174197465275083755029817365373473799898841954297355890224755427570128225290518773166980574409132565153, 253), (80, 39688252610788566594688356166490607105421344189542066465833526948641422635388164563725266839586960849675409282725054587762072446896346179095453364594790612414176917395749909801492869960188331448335290523855927197106915645715884123872109195252830792638933965912055331563733933066734975063954287385235516185852632732547421641552948036753365408602620357110015867, 303), (80, 70704379595532574014400515954756504019427944989108458655791963757939351474528155869450723056545782999848034842352937365648064690851127112470625167741011527208106425479218920550021535794527355575978326745288924323250750727152742803357495603795066576815536674559809422281924216478486359253128139638323486170669782730143928315816959826661808173241296369817177846, 354), (80, 41986473453610312553689407194795238358587382078133254908788743268035032465914819590057528023887356899711100025430363488092399017872677733449069201137409714796883621615999587960278685687425750225485191040396726187475916439348773025473126388685533978774671630485899795830706991992701838443801247759839769965090721299493139430317458961310957872374186517722360939, 404), (80, 74798645988633041840684942509752360223821095489680242380870345694370232691665808719055212714956696470122669173704552718833256236613000012504899206349740802819588738154177585095062621142540062514802533947279729511483477199726117885601474655265426046211007534156687149017954195492324682823061074709794870981306275111687413728769244259336877716975940469393215222, 455), (80, 44417776976946557278578577670448503478846655582581338157692878203905114980260381734437583136088198733936967272629009656645385105126628882543196487465274253829746194371951867172358817118279682467692158096593152595291304659067955416576654247735585560502405533654423789913406309637960446541496610526135448143531744163496316673558423471435747802836666444588611451, 505), (80, 79129998364151649414244012474490511204198701973250861510295496661178718568520318603842767889380253839832073528692394130140432179610019346934445284038530939548451586406939913246580440080871918848491654070946119886476010133202063112104107377765782754463233012102229184406836950066027171101828617680887644853592548301339710115642998925694477711783370812472581558, 556), (80, 46989869576772362355606988707253556680923258872387355070942366415604217497980124135823807586128849726279159360663015824615937893207756356092792898634886795184911204369076310854327613583901660593307839667886631135422132547910731304768401475697217507682665145966839738180272498459190878862862540412742488744278952357201373537248747069708777384431309753530830841, 606), (80, 83712165619444440161656949529504727968201673412011616303543346277390727991099099584189610427579975307672924968448292293439704017121922073110405283812722312443706434753154436371613435584862624618207353473389442811035065755730603123717369013754622629976503478815203833101304953766295346982822587935775326403520908616639485619358926714112606297035620774671145174, 657), (80, 49710903902013923574395185863028354823284838652352390358232501250278229369694541442387513990272757139426534482981818986289020679417036767634471277659435216002828366988881025331810047401583413602859555099667665513320790386432657602663778923114867399246689041223910948444596294495341562848505857984487342413586279815311884491646881764546175084594025450304276985, 707), (73, w176End, 754)]
private def w176ChunksB : List (ℕ × ℕ × ℕ) := [(80, 43534301715300502252984896787650900191648351284252082363434280209524119909183177906758396477692934515107905338700320928925586856594651603033219467896014888912179319716902463841946367407530305467890060240474345989931333382298965863373155252003646957031134017888374598317781784015357500211303467238157467230161200605587879467888881556651505340780829865944775193406, 57), (80, 232668277746372675951858980584032230590362951769065814848764546871814502655483670618734117218060881615086225355757696231368306785792200667427578424112956817642265217672028029743526909322171652994915931605718828421251705521033344102052394924878758880314216319957302816084227626464678972564781309514389212094183091769688244130321776700206689365506030483512347576233, 109), (80, 11191422120684540298639527129967957233957931852791175998193574099183582566014068002519587478046290131032262526942732565975022959085110047238208938919831538030640580831606574096664665345898300402239222749745187008041764437635345161101316047961453174434476215222412768927912524294081262497179745616332428829345546976452599391232788918076868323305526523592349605869051, 163), (80, 27349039981668964081337182003540980350025017974424388631466999948198166869054438103313165279228890455945034733034377686090892816468770630592461594736926481218891839260730204065196668262154458244095871893483041843320623612864147149832098838196695008399253774022022884028467983951825760763711057716947756107356465902400012277650214058203989505241754683626363555535, 208), (80, 1315497987069737944186495884977551788244120357398677938620271761789255147115164319874454475787318788483589566044544005229441991167719819348072105017711759702265797429861997336769645163131365382964396173401203459994846876407863076309868445036784666591034916616738728709009473550251895202646084803408906186434855987293861080862833858393281012245678646094956284574447, 262), (80, 781183876138151356283250914425034619656008317682756494247001310930109121732345243107804427203590150404161080911877249450920871972260781843135808575319263624148244265100545474622784159426386927897583523381056215020655420654625747210174725290161468491512137251046985091168975004552544514183812238603590665086137370074730900170686676207416491337525376488996444805950, 312), (80, 12525068732209808888929008199837250417529602170985596125497579003827682295658239227805587237297915821074079828218295795512457715790204614592833836589816969010334428954367194118674665001393137458217832647947697077090900739062926929386370273725484658883141875288246559728976029176514423082613890552510090604675640001296806469362026982413659332465175928024003639416425, 365), (80, 275473252329137260664756200605051558870691813814632285456562944581577848008867131330367441364724948619004527266848614845374229956262638609159343028662545138782353441422573296607388456795200347229408338416042920516029487758567299820129182236165788434740620567617988560445268574464116762029779986552308730740960222445974487802312848245161194600647037742776410802615, 412), (80, 1472261748994264162550201723419455706285470622523376210782671014302289290070058113017163751868492656621424497346026711164794982505253679246133931078581948221897965133088677407426117571948616050478858275684306915974529281722209178342293825639589380867571261294806073154120392429875426732006311133512892445525051413023343364423365034756527764103237436259066658325619, 464), (80, 7868475938135151782228359298586941045767248496487536310620820295187179403408185843110414539808616141120731941444411173645760035217866926655879628165010938243178049094408157413981847376051890910104262730337187202798068746439911098180304570023615775286319633070280211111790187533435779223486500064873316232282217883330882009770854042694428416029106950659538766523388, 516), (80, 19228589602488850807661295031301194222620284579499959347001805688666428612150437420733792597119401683079193867472251773624125019645234701305070204021363018310273735496886398918919046939651876280183471939239907132413670462368101336241298092797085209334565621940841691810861378866044602577744354096455697699422989237225549558101248738943758083963359107430837345407, 561), (80, 308300534293203469415137452908290585383537501461733436620452866052779271004247594455140001572591383054117564565310046825305168517336089452324814207943492263208202411865509675515243472723978795152692736061004186879504611646842308090585482082049444067905966022688435522200767862390751356219241127648003468651214206415598211777889029524359288419253823292915781470234, 614), (80, 61026168736574996877847916207008946688819019917356468285283099436217840705511243596874226001705801999293562301998805081917544228481881191297485451899474565771461990935049584114906194541364853346673160682100903809244562935927609677189962011027119897252871036056283594330851311295629307950477666605180212948166742381530185016512657574588089990538967544735264873581, 663), (80, 2935379164510020173144461330025961323960146437582756298263270966327679166051092977631540313611616036325997434685593429321380382098896604092047894474511990069751012242326435664818051489016098989835253869080275980896079351528461998779693481631009805058117741195230717594704966593655423944641422408125993082179856236814351467347256721314687092570192608815017252646811, 717), (73, w176End, 754)]
private theorem w176_chkA : trajCheckChunks15 w176R1 0 w176R1 0 w176ChunksA = true := by decide +kernel
private theorem w176_chkB : trajCheckChunks15 (w176R1 + 176) 0 (w176R1 + 176) 0 w176ChunksB = true := by decide +kernel
private theorem w176_chkR : Nat.ble (w176R1 + 176 + 1) (fastPow12 2 1193) = true := by decide +kernel
private theorem w176_chkO : Nat.ble (fastPow12 3 752 + 1) (fastPow12 2 1193) = true := by decide +kernel

/-- Explicit `d = +176` non-dropping `S_{1193}` collision witness (`o = 754`). -/
theorem witness_d176_s1193 :
    0 < w176R1 ∧ w176R1 + 176 < 2 ^ 1193 ∧
    IsCoeffSurv 1193 w176R1 ∧ IsCoeffSurv 1193 (w176R1 + 176) ∧
    (∀ t ≤ 1193, w176R1 ≤ compIter t w176R1 ∧ w176R1 + 176 ≤ compIter t (w176R1 + 176)) ∧
    compOddCount 1193 w176R1 = 754 ∧ compOddCount 1193 (w176R1 + 176) = 754 ∧
    3 ^ 752 < 2 ^ 1193 ∧
    compIter 1193 w176R1 = w176End ∧ compIter 1193 (w176R1 + 176) = w176End ∧
    ∀ q : ℕ, compIter 1193 (2 ^ 1193 * q + w176R1) = compIter 1193 (2 ^ 1193 * q + (w176R1 + 176)) :=
  witness_pair_from_chunks15 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w176_chkA w176_chkB w176_chkR w176_chkO

/-- **Complete `44`-Point `{4, 8, ..., 176}` `4ℤ` Witness Ladder**:
extends `four_z_witness_42pt_168` (`d = 4..168`, `42` points) with the `2` new certified
witnesses `d = +172 (S_{1166})` and `d = +176 (S_{1193})`. -/
theorem four_z_witness_44pt_176 :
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
    (IsCoeffSurv 1166 w172R1 ∧ IsCoeffSurv 1166 (w172R1 + 172) ∧ compIter 1166 w172R1 = compIter 1166 (w172R1 + 172)) ∧
    (IsCoeffSurv 1193 w176R1 ∧ IsCoeffSurv 1193 (w176R1 + 176) ∧ compIter 1193 w176R1 = compIter 1193 (w176R1 + 176)) := by
  have h42 := four_z_witness_42pt_168
  have h172 := witness_d172_s1166
  have h176 := witness_d176_s1193
  exact ⟨h42.1, h42.2.1, h42.2.2.1, h42.2.2.2.1, h42.2.2.2.2.1, h42.2.2.2.2.2.1, h42.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h42.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    ⟨h172.2.2.1, h172.2.2.2.1, h172.2.2.2.2.2.2.2.2.1.trans h172.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h176.2.2.1, h176.2.2.2.1, h176.2.2.2.2.2.2.2.2.1.trans h176.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end FortyFourPointWitnessLadder176

/-!
## §5. Master Capstone
-/

section MasterCapstone

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier

/-- **Phase 23 Wave 2A Master Capstone**:
synthesizes:
1. **Exact `3`-Adic `L^2` Criticality (`q_c = 2`) & Parseval Shell-Energy Identity (`[IG3A]`)**:
   `lyapunovPhi_criticality`, `syrDens_recurrence`, `syrDens_l2_increment_eq_shell`
   (`E[h_{n+1}^2] - E[h_n^2] = (8/15) E[rhs_n · h_{n+1}(4i+2)] = (3/5) shellL2 n`),
   and exact `k = 2` witness `syrDens_one_exact` (`E[h_2^2] = 9/7`, `shellL2 0 = 10/21`).
2. **Sharp Sub-Parallelogram Lemma & Unconditional `L^2`-Shell `⇒ L^q (∀ q ∈ (1, 2))` Reduction (`[IH1A]`)**:
   `sub_parallelogram_rpow_le`, `syrDens_lq_contraction_of_shellL2`, and
   `syrDens_lq_uniform_bound_of_shellL2_bound`.
3. **Sharp `a = 4` (`log₂ a = 2`) Constructive-Cone Fourier Mixing Phase Transition (`[IH1B]`)**:
   `cone_mass_phase_transition_at_four` (`a = 3`: `≤ cramerFourierRate^m → 0` vs `a ≥ 4`: `≥ 1/2 + 1/(4√m)`).
4. **Complete `44`-Point `{4..176}` `4ℤ` Witness Ladder (`IG4B + IH4A`)**:
   `four_z_witness_44pt_176`. -/
theorem three_adic_l2_criticality_shell_to_lq_reduction_and_44pt_ladder_master :
    (lyapunovPhi 1 = 1 ∧ lyapunovPhi 2 = 1 ∧
      (∀ q : ℝ, 1 < q → q < 2 → lyapunovPhi q < 1) ∧
      (∀ q : ℝ, 2 < q → 1 < lyapunovPhi q)) ∧
    (∀ n : ℕ,
      (syrDensMoment (n + 1) 2 - syrDensMoment n 2 = (8 / 15 : ℝ) * syrDensCross n) ∧
      (syrDensMoment (n + 1) 2 - syrDensMoment n 2 = (3 / 5 : ℝ) * shellL2 n) ∧
      (syrDensCross n = (9 / 8 : ℝ) * shellL2 n)) ∧
    (∀ {x y q : ℝ}, 0 ≤ x → 0 ≤ y → 1 ≤ q → q ≤ 2 →
      (x + y) ^ q ≤ x ^ q + y ^ q + ((2 : ℝ) ^ q - 2) * (x * y) ^ (q / 2)) ∧
    (∀ {C : ℝ}, (∀ n : ℕ, shellL2 n ≤ C) → ∀ {q : ℝ}, 1 < q → q < 2 → ∀ n : ℕ,
      syrDensMoment n q ≤
        max (1 : ℝ) (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((9 / 8 : ℝ) * C) ^ (q / 2))) ∧
    ((∀ m : ℕ, 1 ≤ m →
        constructiveConeMass 3 m ≤ cramerFourierRate ^ m ∧
        cramerFourierRate ^ m < ((946506 : ℝ) / 1000000) ^ m) ∧
      Filter.Tendsto (constructiveConeMass 3) Filter.atTop (nhds 0)) ∧
    (∀ a : ℕ, 4 ≤ a → ∀ m : ℕ, 1 ≤ m →
      1 / 2 + 1 / (4 * Real.sqrt (m : ℝ)) ≤ constructiveConeMass a m ∧
      geomPeakMass m ≤ constructiveConeMass a m) ∧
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
    (IsCoeffSurv 1103 TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w164R1 ∧ IsCoeffSurv 1103 (TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w164R1 + 164) ∧ compIter 1103 TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w164R1 = compIter 1103 (TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w164R1 + 164)) ∧
    (IsCoeffSurv 1134 TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w168R1 ∧ IsCoeffSurv 1134 (TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w168R1 + 168) ∧ compIter 1134 TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w168R1 = compIter 1134 (TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier.w168R1 + 168)) ∧
    (IsCoeffSurv 1166 w172R1 ∧ IsCoeffSurv 1166 (w172R1 + 172) ∧ compIter 1166 w172R1 = compIter 1166 (w172R1 + 172)) ∧
    (IsCoeffSurv 1193 w176R1 ∧ IsCoeffSurv 1193 (w176R1 + 176) ∧ compIter 1193 w176R1 = compIter 1193 (w176R1 + 176))) :=
  ⟨
    lyapunovPhi_criticality,
    syrDens_l2_increment_eq_shell,
    fun hx hy hq1 hq2 => sub_parallelogram_rpow_le hx hy hq1 hq2,
    fun {_C} hC {_q} hq1 hq2 n => syrDens_lq_uniform_bound_of_shellL2_bound hC hq1 hq2 n,
    cone_mass_phase_transition_at_four.2.1,
    cone_mass_phase_transition_at_four.2.2.1,
    four_z_witness_44pt_176
  ⟩

end MasterCapstone

end ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
end
