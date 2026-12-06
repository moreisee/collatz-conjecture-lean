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
public import Collatz.WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wall 1 Exact Double-Exponential Gram Trace Law `Tr(H_{m-1} - I)`, Zero-Complex-Number Parity-Collision Identity `‖w_0‖_2^2 = (E_S + E_D)/4`, Exact `x = -1` Fixed-Point `L^q` Blowup Above `q_crit = log 3 / log(3/2)`, and Double-Century `50`-Point `{4..200}` `4ℤ` Witness Ladder

This module establishes four Phase 24 Wave 5A Wall-1 pillars (`[IM1]` + `[IN1]` + `[IM4B]` + `[IN4B]`):

1. **§1 Exact Closed-Form Double-Exponential Trace Law `Tr(H_{m-1} - I) < 0` (`[IM1]`)**:
   - Proves the exact finite resolvent sum identity `sum_inv_norm_sq_two_mul_eL_sub_one`:
     for EVERY `M : ℕ` with `[NeZero M]`,
     `∑ r : ZMod M, (‖2 * eL M r - 1‖ ^ 2)⁻¹ = (M / 3) · (1 + 2^{-M}) / (1 - 2^{-M})`.
   - Defines the Hermitian Gram trace `shellOpGramTrace n := ∑ a, ∑ t, ‖shellOp n (deltaMode n a) t‖^2`
     (`Tr(A_{n+2}^* A_{n+2}) = Tr(H_{n+1})`) and proves the **Exact Closed-Form Double-Exponential Trace Law**
     (`shellOpGramTrace_sub_eq_closed_form`): with `q := (1 / 4)^(3^n)`,
     **`shellOpGramTrace n - (2 · 3^n) = -(2 · 3^n) · q (1 + 2 q) / (1 + q + q^2)`**,
     hence **`shellOpGramTrace n < 2 · 3^n` strictly for ALL `n : ℕ`** (`shellOpGramTrace_lt_dim`),
     with exact witnesses `shellOpGramTrace 0 = 10 / 7` (`- 2 = -4 / 7`) and
     `shellOpGramTrace 1 = 8190 / 1387` (`- 6 = -132 / 1387`).
2. **§2 Exact Zero-Complex-Number Parity-Collision Identity `‖w0Mode m‖_2^2 = (E_S(m) + E_D(m)) / 4` (`[IM1]`)**:
   - Defines the pure-real finite-sum signed random walk `signedWalk σ m : ZMod (3^(m+1)) → ℝ`
     (zero `tsum`, zero complex numbers!) together with its even/odd parity components
     `evenParityWalk m`, `oddParityWalk m` and pure-real shell energy `shellEnergyReal m f`
     (`signedWalkShellEnergy σ m := shellEnergyReal m (signedWalk σ m)`).
   - Proves the exact 1-step recurrence `signedWalk_step_eq`, total-mass laws
     `∑ signedWalk 1 m = 1` and `∑ signedWalk (-1) m = (-1/3)^m`, pointwise nonnegativity
     `evenParityWalk m x ≥ 0`, `oddParityWalk m x ≥ 0`, exact DFT bridge:
     - `signedWalkHat 1 m (twoPowMod m t) = w0Mode m t + w1Mode m t`,
     - `(-1)^t.val · signedWalkHat (-1) m (twoPowMod m t) = w0Mode m t - w1Mode m t`,
     exact Plancherel identity `shellEnergyReal_eq_sum_dft3`, and the **Exact Zero-Complex-Number
     Parity-Collision Theorems**:
     - **`∑ t, ‖w0Mode m t‖^2 = (signedWalkShellEnergy 1 m + signedWalkShellEnergy (-1) m) / 4`**,
     - **`∑ t, ‖w0Mode m t‖^2 = (shellEnergyReal m (evenParityWalk m) + shellEnergyReal m (oddParityWalk m)) / 2`**,
     with exact `m = 0` (`2, 2`) and `m = 1` (`10/7, 10/7`) witnesses and the direct Wall-1
     parity-collision-to-`L^q` closure criterion `syrDens_lq_uniform_bound_of_parity_collision_bound`.
3. **§3 Exact `x = -1` Fixed-Point `3`-Adic Spike & Unconditional `L^q` Blowup Above `q_crit = log 3 / log(3/2)` (`[IN1]`)**:
   - Proves the exact `3`-adic fixed-point recurrence at `x = -1` (`(2 · (-1)).val = 3^(n+1) - 2 ≡ 1 (mod 3)`,
     `⌊(2 · (-1)).val / 3⌋ = (-1 : ZMod (3^n))`), yielding unconditionally for ALL `n : ℕ`:
     - **`syrMeasure (n + 1) (-1) ≥ (2 / 3) · (1 / 2)^n`**,
     - **`syrDens n (-1) ≥ (3 / 2)^n`**,
     - **`syrDensMoment n q ≥ ((3 / 2)^q / 3)^n`** (`∀ q ≥ 0`),
     - **Unconditional `L^q` Divergence (`syrDensMoment_tendsto_atTop_of_gt_qCrit`)**:
       for EVERY `q > qCrit := Real.log 3 / Real.log (3 / 2)`, `syrDensMoment n q → +∞` as `n → ∞`,
     - Rigorous rational bracket **`2709 / 1000 < qCrit < 271 / 100`**,
     - Parallel exact spike for `signedWalk 1`: `signedWalk 1 m (-1) ≥ (8 / 63) · (1 / 2)^(m - 1)`
       (`∀ m ≥ 1`), so `3^(m+1) · signedWalk 1 m (-1) ≥ (8 / 7) · (3 / 2)^(m - 1)` and its normalized
       `L^q` moments likewise diverge to `+∞` for every `q > qCrit`.
4. **§4 Historic `50`-Point DOUBLE-CENTURY `{4, 8, ..., 200}` `4ℤ` Witness Ladder (`[IM4B]` + `[IN4B]`)**:
   - Certifies `d = +196 (S_{1335}, o = 843 = MIN_O[1335] tight)` and
     `d = +200 (S_{1354}, o = 855 = MIN_O[1354] tight)`, extending `four_z_witness_48pt_192` to
     **`four_z_witness_50pt_200`**.
5. **§5 Master Capstone**:
   - `wall_one_parity_collision_double_exp_trace_neg_one_spike_and_50pt_ladder_master`.
-/

@[expose] public section

namespace WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder

/-!
## §1. Exact Closed-Form Double-Exponential Trace Law `Tr(H_{m-1} - I) < 0` (`[IM1]`)
-/

section DoubleExponentialTraceLaw

open scoped BigOperators
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder

/-- Canonical standard basis vector `δ_a` on `ZMod (2 · 3^n)`. -/
def deltaMode (n : ℕ) (a : ZMod (2 * 3 ^ n)) : ZMod (2 * 3 ^ n) → ℂ :=
  fun s => if s = a then 1 else 0

/-- Exact Hermitian Gram trace `Tr(A_{n+2}^* A_{n+2}) = ‖A_{n+2}‖_F^2 = Tr(H_{n+1})`. -/
noncomputable def shellOpGramTrace (n : ℕ) : ℝ :=
  ∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOp n (deltaMode n a) t‖ ^ 2

private theorem dftL_two_shift_sub_self (M : ℕ) [NeZero M] (u : ZMod M → ℂ) (r : ZMod M) :
    dftL M (fun t => 2 * u (t + 1) - u t) r = (2 * eL M r - 1) * dftL M u r := by
  have h1 :
      dftL M (fun t => 2 * u (t + 1) - u t) r =
        2 * dftL M (fun t => u (t + 1)) r - dftL M u r := by
    unfold dftL
    simp_rw [sub_mul, mul_assoc]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h1, dftL_shift]
  ring

/-- **EXACT FINITE RESOLVENT SUM IDENTITY (`∀ M ≥ 1`)**:
`∑ r : ZMod M, (‖2 * eL M r - 1‖ ^ 2)⁻¹ = (M / 3) · (1 + 2^{-M}) / (1 - 2^{-M})`. -/
theorem sum_inv_norm_sq_two_mul_eL_sub_one (M : ℕ) [NeZero M] :
    ∑ r : ZMod M, (‖2 * eL M r - 1‖ ^ 2)⁻¹ =
      ((M : ℝ) / 3) * ((1 + (1 / 2 : ℝ) ^ M) / (1 - (1 / 2 : ℝ) ^ M)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hhalf_lt_R : (1 / 2 : ℝ) ^ M < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) hMpos.ne'
  have hden_pos_R : (0 : ℝ) < 1 - (1 / 2 : ℝ) ^ M := by linarith
  have hden_ne_C : (1 - (1 / 2 : ℂ) ^ M) ≠ 0 := by
    have hcast : ((1 - (1 / 2 : ℝ) ^ M : ℝ) : ℂ) = 1 - (1 / 2 : ℂ) ^ M := by push_cast; rfl
    rw [← hcast]
    exact Complex.ofReal_ne_zero.mpr hden_pos_R.ne'
  let u : ZMod M → ℂ := fun t =>
    (1 - (1 / 2 : ℂ) ^ M)⁻¹ * (1 / 2 : ℂ) ^ (if t.val = 0 then M else t.val)
  have hexp_shift : ∀ t : ZMod M,
      (if (t + 1).val = 0 then M else (t + 1).val) = t.val + 1 := by
    intro t
    have htlt : t.val < M := ZMod.val_lt t
    have hadd : (t + 1).val = (t.val + 1) % M := by
      have h1 : t + 1 = ((t.val + 1 : ℕ) : ZMod M) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast]
    by_cases hlt : t.val + 1 < M
    · have hmod : (t + 1).val = t.val + 1 := by rw [hadd, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      simp only [show t.val + 1 ≠ 0 by omega, ↓reduceIte]
    · have heqM : t.val + 1 = M := by omega
      have hmod0 : (t + 1).val = 0 := by rw [hadd, heqM, Nat.mod_self]
      simp only [hmod0, ↓reduceIte, heqM]
  have hrec : ∀ t : ZMod M, 2 * u (t + 1) - u t = if t = 0 then 1 else 0 := by
    intro t
    dsimp only [u]
    rw [hexp_shift t]
    by_cases ht : t = 0
    · subst ht
      have hv0 : (0 : ZMod M).val = 0 := ZMod.val_zero
      simp only [hv0, ↓reduceIte, zero_add, pow_one]
      have halg :
          2 * ((1 - (1 / 2 : ℂ) ^ M)⁻¹ * (1 / 2 : ℂ)) - (1 - (1 / 2 : ℂ) ^ M)⁻¹ * (1 / 2 : ℂ) ^ M =
            (1 - (1 / 2 : ℂ) ^ M)⁻¹ * (1 - (1 / 2 : ℂ) ^ M) := by ring
      rw [halg, inv_mul_cancel₀ hden_ne_C]
    · have hvne : t.val ≠ 0 := by
        intro hv0
        apply ht
        rw [← ZMod.natCast_zmod_val t, hv0, Nat.cast_zero]
      simp only [ht, hvne, ↓reduceIte, pow_succ]
      ring
  have hdft_u : ∀ r : ZMod M, dftL M u r = (2 * eL M r - 1)⁻¹ := by
    intro r
    have h1 := dftL_two_shift_sub_self M u r
    have hfun : (fun t : ZMod M => 2 * u (t + 1) - u t) = fun t => if t = 0 then 1 else 0 :=
      funext hrec
    rw [hfun] at h1
    have hdelta : dftL M (fun t : ZMod M => if t = 0 then 1 else 0) r = 1 := by
      unfold dftL
      rw [Finset.sum_eq_single (0 : ZMod M)]
      · simp
      · intro t _ ht0; simp [ht0]
      · intro h0; exact absurd (Finset.mem_univ (0 : ZMod M)) h0
    rw [hdelta] at h1
    have hne := (norm_sq_two_mul_eL_sub_one M r).2.2
    exact eq_inv_of_mul_eq_one_right h1.symm
  have hpl := dftL_plancherel M u
  have hlhs :
      ∑ r : ZMod M, ‖dftL M u r‖ ^ 2 = ∑ r : ZMod M, (‖2 * eL M r - 1‖ ^ 2)⁻¹ := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hdft_u r, norm_inv, inv_pow]
  rw [hlhs] at hpl
  rw [hpl]
  have hnorm_u : ∀ t : ZMod M,
      ‖u t‖ ^ 2 = ((1 - (1 / 2 : ℝ) ^ M)⁻¹) ^ 2 * (1 / 4 : ℝ) ^ (if t.val = 0 then M else t.val) := by
    intro t
    dsimp only [u]
    have hcast_den : 1 - (1 / 2 : ℂ) ^ M = ((1 - (1 / 2 : ℝ) ^ M : ℝ) : ℂ) := by push_cast; rfl
    have hcast_half : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, mul_pow, norm_inv, hcast_den, Complex.norm_real,
      Real.norm_of_nonneg hden_pos_R.le, norm_pow, hcast_half, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  simp_rw [hnorm_u, ← Finset.mul_sum]
  have hsum_shift :
      ∑ t : ZMod M, (1 / 4 : ℝ) ^ (if t.val = 0 then M else t.val) =
        ∑ s : ZMod M, (1 / 4 : ℝ) ^ (s.val + 1) := by
    rw [← Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (1 / 4 : ℝ) ^ (if (s + 1).val = 0 then M else (s + 1).val) = (1 / 4 : ℝ) ^ (s.val + 1)
    rw [hexp_shift s]
  have hsum_range :
      ∑ s : ZMod M, (1 / 4 : ℝ) ^ (s.val + 1) = ∑ k ∈ Finset.range M, (1 / 4 : ℝ) ^ (k + 1) := by
    refine (Finset.sum_bij (fun (k : ℕ) _ => (k : ZMod M)) ?_ ?_ ?_ ?_).symm
    · intro _ _; exact Finset.mem_univ _
    · intro k₁ hk₁ k₂ hk₂ heq
      have h1 : k₁ < M := Finset.mem_range.mp hk₁
      have h2 : k₂ < M := Finset.mem_range.mp hk₂
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · intro s _
      exact ⟨s.val, Finset.mem_range.mpr (ZMod.val_lt s), ZMod.natCast_zmod_val s⟩
    · intro k hk
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)]
  have hgeom :
      ∑ k ∈ Finset.range M, (1 / 4 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ M) := by
    have hge : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
    exact hge M
  rw [hsum_shift, hsum_range, hgeom]
  have hq4 : (1 / 4 : ℝ) ^ M = ((1 / 2 : ℝ) ^ M) ^ 2 := by
    rw [← pow_mul, mul_comm M 2, pow_mul]; norm_num
  rw [hq4]
  have hne : 1 - (1 / 2 : ℝ) ^ M ≠ 0 := hden_pos_R.ne'
  field_simp [hne]
  ring

private theorem card_even_odd_zmod_two_mul_three_pow (n : ℕ) :
    ((Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun a => a.val % 2 = 0)).card = 3 ^ n ∧
    ((Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun a => a.val % 2 = 1)).card = 3 ^ n := by
  have hev :
      ((Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun a => a.val % 2 = 0)).card = 3 ^ n := by
    have himg :
        (Finset.univ : Finset (ZMod (3 ^ n))).image
            (fun k : ZMod (3 ^ n) => ((2 * k.val : ℕ) : ZMod (2 * 3 ^ n))) =
          (Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun a => a.val % 2 = 0) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        have hlt : 2 * k.val < 2 * 3 ^ n := by have := ZMod.val_lt k; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro h0
        have hlt : a.val / 2 < 3 ^ n := by have := ZMod.val_lt a; omega
        refine ⟨((a.val / 2 : ℕ) : ZMod (3 ^ n)), ?_⟩
        rw [ZMod.val_natCast_of_lt hlt, show 2 * (a.val / 2) = a.val by omega, ZMod.natCast_zmod_val]
    rw [← himg, Finset.card_image_of_injective]
    · rw [Finset.card_univ, ZMod.card]
    · intro k₁ k₂ heq
      have h1 : 2 * k₁.val < 2 * 3 ^ n := by have := ZMod.val_lt k₁; omega
      have h2 : 2 * k₂.val < 2 * 3 ^ n := by have := ZMod.val_lt k₂; omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, show k₁.val = k₂.val by omega]
  have hodd :
      ((Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun a => a.val % 2 = 1)).card = 3 ^ n := by
    have himg :
        (Finset.univ : Finset (ZMod (3 ^ n))).image
            (fun k : ZMod (3 ^ n) => ((2 * k.val + 1 : ℕ) : ZMod (2 * 3 ^ n))) =
          (Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun a => a.val % 2 = 1) := by
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨k, rfl⟩
        have hlt : 2 * k.val + 1 < 2 * 3 ^ n := by have := ZMod.val_lt k; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro h1
        have hlt : a.val / 2 < 3 ^ n := by have := ZMod.val_lt a; omega
        refine ⟨((a.val / 2 : ℕ) : ZMod (3 ^ n)), ?_⟩
        rw [ZMod.val_natCast_of_lt hlt, show 2 * (a.val / 2) + 1 = a.val by omega,
          ZMod.natCast_zmod_val]
    rw [← himg, Finset.card_image_of_injective]
    · rw [Finset.card_univ, ZMod.card]
    · intro k₁ k₂ heq
      have h1 : 2 * k₁.val + 1 < 2 * 3 ^ n := by have := ZMod.val_lt k₁; omega
      have h2 : 2 * k₂.val + 1 < 2 * 3 ^ n := by have := ZMod.val_lt k₂; omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      rw [← ZMod.natCast_zmod_val k₁, ← ZMod.natCast_zmod_val k₂, show k₁.val = k₂.val by omega]
  exact ⟨hev, hodd⟩

private theorem two_pow_mod3_cases_w5 (k : ℕ) :
    (k % 2 = 0 → (2 : ZMod 3) ^ k = 1) ∧ (k % 2 = 1 → (2 : ZMod 3) ^ k = 2) := by
  constructor
  · intro hev
    rw [show k = 2 * (k / 2) by omega, pow_mul]
    have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [h4, one_pow]
  · intro hodd
    rw [show k = 2 * (k / 2) + 1 by omega, pow_add, pow_mul, pow_one]
    have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [h4, one_pow, one_mul]

/-- Exact column-sum identity for `shellLift` on standard basis vectors `deltaMode`:
`∑ a, ‖dftL (2 · 3^(n+1)) (shellLift n (deltaMode n a)) r‖^2 = if r.val % 3 = 0 then 0 else 9 · 3^n`. -/
theorem sum_norm_sq_dftL_shellLift_deltaMode (n : ℕ) (r : ZMod (2 * 3 ^ (n + 1))) :
    ∑ a : ZMod (2 * 3 ^ n), ‖dftL (2 * 3 ^ (n + 1)) (shellLift n (deltaMode n a)) r‖ ^ 2 =
      if r.val % 3 = 0 then 0 else 9 * ((3 ^ n : ℕ) : ℝ) := by
  have hsingle : ∀ a : ZMod (2 * 3 ^ n),
      ‖dftL (2 * 3 ^ (n + 1)) (shellLift n (deltaMode n a)) r‖ ^ 2 =
        if (2 : ZMod 3) ^ a.val = (r.val : ZMod 3) then (9 : ℝ) else 0 := by
    intro a
    rw [dftL_shellLift_eq]
    have hcol :
        ∑ s : ZMod (2 * 3 ^ n),
          shellLift n (deltaMode n a) ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) *
            eL (2 * 3 ^ (n + 1)) (-(r * ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))))) *
            (if (2 : ZMod 3) ^ s.val = (r.val : ZMod 3) then (3 : ℂ) else 0) =
        e3 (n + 2) (twoPowMod (n + 1) ((a.val : ℕ) : ZMod (2 * 3 ^ (n + 1)))) *
          eL (2 * 3 ^ (n + 1)) (-(r * ((a.val : ℕ) : ZMod (2 * 3 ^ (n + 1))))) *
          (if (2 : ZMod 3) ^ a.val = (r.val : ZMod 3) then (3 : ℂ) else 0) := by
      rw [Finset.sum_eq_single a]
      · unfold shellLift deltaMode
        have hp : projShell n ((a.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) = a := by
          rw [map_natCast, ZMod.natCast_zmod_val]
        rw [hp]; simp
      · intro s _ hsa
        unfold shellLift deltaMode
        have hp : projShell n ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) = s := by
          rw [map_natCast, ZMod.natCast_zmod_val]
        rw [hp]; simp [hsa]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hcol, norm_mul, norm_mul, e3_norm, eL_norm, one_mul, one_mul]
    by_cases hcond : (2 : ZMod 3) ^ a.val = (r.val : ZMod 3)
    · simp only [hcond, ↓reduceIte]; norm_num
    · simp only [hcond, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  simp_rw [hsingle]
  have hcards := card_even_odd_zmod_two_mul_three_pow n
  have hcases : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
  rcases hcases with hr0 | hr1 | hr2
  · simp only [hr0, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hrZ : (r.val : ZMod 3) = 0 := by rw [← ZMod.natCast_mod, hr0]; rfl
    have hne : (2 : ZMod 3) ^ a.val ≠ (r.val : ZMod 3) := by
      rw [hrZ]
      rcases Nat.mod_two_eq_zero_or_one a.val with hev | hodd
      · rw [(two_pow_mod3_cases_w5 a.val).1 hev]; decide
      · rw [(two_pow_mod3_cases_w5 a.val).2 hodd]; decide
    simp only [hne, ↓reduceIte]
  · simp only [show r.val % 3 ≠ 0 by omega, ↓reduceIte]
    have hrZ : (r.val : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, hr1]; rfl
    have hiff : ∀ a : ZMod (2 * 3 ^ n),
        ((2 : ZMod 3) ^ a.val = (r.val : ZMod 3)) ↔ a.val % 2 = 0 := by
      intro a
      rw [hrZ]
      rcases Nat.mod_two_eq_zero_or_one a.val with hev | hodd
      · rw [(two_pow_mod3_cases_w5 a.val).1 hev]; simp [hev]
      · rw [(two_pow_mod3_cases_w5 a.val).2 hodd]
        exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
    have hcongr :
        ∑ a : ZMod (2 * 3 ^ n), (if (2 : ZMod 3) ^ a.val = (r.val : ZMod 3) then (9 : ℝ) else 0) =
          ∑ a : ZMod (2 * 3 ^ n), (if a.val % 2 = 0 then (9 : ℝ) else 0) :=
      Finset.sum_congr rfl fun a _ => by simp only [hiff a]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, hcards.1, nsmul_eq_mul, mul_comm]
  · simp only [show r.val % 3 ≠ 0 by omega, ↓reduceIte]
    have hrZ : (r.val : ZMod 3) = 2 := by rw [← ZMod.natCast_mod, hr2]; rfl
    have hiff : ∀ a : ZMod (2 * 3 ^ n),
        ((2 : ZMod 3) ^ a.val = (r.val : ZMod 3)) ↔ a.val % 2 = 1 := by
      intro a
      rw [hrZ]
      rcases Nat.mod_two_eq_zero_or_one a.val with hev | hodd
      · rw [(two_pow_mod3_cases_w5 a.val).1 hev]
        exact ⟨fun h => absurd h (by decide), fun h => by omega⟩
      · rw [(two_pow_mod3_cases_w5 a.val).2 hodd]; simp [hodd]
    have hcongr :
        ∑ a : ZMod (2 * 3 ^ n), (if (2 : ZMod 3) ^ a.val = (r.val : ZMod 3) then (9 : ℝ) else 0) =
          ∑ a : ZMod (2 * 3 ^ n), (if a.val % 2 = 1 then (9 : ℝ) else 0) :=
      Finset.sum_congr rfl fun a _ => by simp only [hiff a]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, hcards.2, nsmul_eq_mul, mul_comm]

/-- Exact resolvent difference representation of `shellOpGramTrace n`:
`shellOpGramTrace n = (3 / 2) · (∑_{r : ZMod (2·3^(n+1))} ‖2 eL r - 1‖⁻² - ∑_{v : ZMod (2·3^n)} ‖2 eL v - 1‖⁻²)`. -/
theorem shellOpGramTrace_eq_resolvent_diff (n : ℕ) :
    shellOpGramTrace n =
      (3 / 2 : ℝ) *
        ((∑ r : ZMod (2 * 3 ^ (n + 1)), (‖2 * eL (2 * 3 ^ (n + 1)) r - 1‖ ^ 2)⁻¹) -
         (∑ v : ZMod (2 * 3 ^ n), (‖2 * eL (2 * 3 ^ n) v - 1‖ ^ 2)⁻¹)) := by
  let L := 2 * 3 ^ (n + 1)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hpl_sum :
      (L : ℝ) * shellOpGramTrace n =
        ∑ r : ZMod L,
          (∑ a : ZMod (2 * 3 ^ n), ‖dftL L (shellLift n (deltaMode n a)) r‖ ^ 2) *
            (‖2 * eL L r - 1‖ ^ 2)⁻¹ := by
    unfold shellOpGramTrace
    rw [Finset.mul_sum]
    have hcol : ∀ a : ZMod (2 * 3 ^ n),
        (L : ℝ) * ∑ t : ZMod L, ‖shellOp n (deltaMode n a) t‖ ^ 2 =
          ∑ r : ZMod L,
            ‖dftL L (shellLift n (deltaMode n a)) r‖ ^ 2 * (‖2 * eL L r - 1‖ ^ 2)⁻¹ := by
      intro a
      rw [← dftL_plancherel L (shellOp n (deltaMode n a))]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [dftL_shellOp, norm_div, div_pow, div_eq_mul_inv]
    dsimp only [L] at hcol ⊢
    simp_rw [hcol]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
  have hsubst :
      ∑ r : ZMod L,
          (∑ a : ZMod (2 * 3 ^ n), ‖dftL L (shellLift n (deltaMode n a)) r‖ ^ 2) *
            (‖2 * eL L r - 1‖ ^ 2)⁻¹ =
        9 * ((3 ^ n : ℕ) : ℝ) *
          ∑ r ∈ (Finset.univ : Finset (ZMod L)).filter (fun r => r.val % 3 ≠ 0),
            (‖2 * eL L r - 1‖ ^ 2)⁻¹ := by
    dsimp only [L]
    simp_rw [sum_norm_sq_dftL_shellLift_deltaMode]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r.val % 3 = 0
    · simp [hr]
    · simp [hr]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (ZMod L)))
    (p := fun r => r.val % 3 = 0)
    (f := fun r => (‖2 * eL L r - 1‖ ^ 2)⁻¹)
  have hmul3 :
      ∑ r ∈ (Finset.univ : Finset (ZMod L)).filter (fun r => r.val % 3 = 0),
          (‖2 * eL L r - 1‖ ^ 2)⁻¹ =
        ∑ v : ZMod (2 * 3 ^ n), (‖2 * eL (2 * 3 ^ n) v - 1‖ ^ 2)⁻¹ := by
    refine (Finset.sum_bij (fun (v : ZMod (2 * 3 ^ n)) _ => ((3 * v.val : ℕ) : ZMod L))
      ?_ ?_ ?_ ?_).symm
    · intro v _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt : 3 * v.val < L := by
        have := ZMod.val_lt v
        have hL : L = 3 * (2 * 3 ^ n) := by dsimp only [L]; rw [pow_succ']; ring
        omega
      rw [ZMod.val_natCast_of_lt hlt]; omega
    · intro v₁ _ v₂ _ heq
      have hL : L = 3 * (2 * 3 ^ n) := by dsimp only [L]; rw [pow_succ']; ring
      have h1 : 3 * v₁.val < L := by have := ZMod.val_lt v₁; omega
      have h2 : 3 * v₂.val < L := by have := ZMod.val_lt v₂; omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      rw [← ZMod.natCast_zmod_val v₁, ← ZMod.natCast_zmod_val v₂, show v₁.val = v₂.val by omega]
    · intro r hr
      have hr0 : r.val % 3 = 0 := (Finset.mem_filter.mp hr).2
      have hL : L = 3 * (2 * 3 ^ n) := by dsimp only [L]; rw [pow_succ']; ring
      have hlt : r.val / 3 < 2 * 3 ^ n := by have := ZMod.val_lt r; omega
      refine ⟨((r.val / 3 : ℕ) : ZMod (2 * 3 ^ n)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hlt, show 3 * (r.val / 3) = r.val by omega, ZMod.natCast_zmod_val]
    · intro v _
      have he : eL L ((3 * v.val : ℕ) : ZMod L) = eL (2 * 3 ^ n) v := by
        rw [eL_natCast]
        conv_rhs => rw [← ZMod.natCast_zmod_val v, eL_natCast]
        congr 1
        have hL : ((L : ℕ) : ℂ) = 3 * ((2 * 3 ^ n : ℕ) : ℂ) := by
          have : L = 3 * (2 * 3 ^ n) := by dsimp only [L]; rw [pow_succ']; ring
          exact_mod_cast this
        have hMne : ((2 * 3 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [hL]; push_cast; field_simp [hMne]
      rw [he]
  have hfilt_diff :
      ∑ r ∈ (Finset.univ : Finset (ZMod L)).filter (fun r => r.val % 3 ≠ 0),
          (‖2 * eL L r - 1‖ ^ 2)⁻¹ =
        (∑ r : ZMod L, (‖2 * eL L r - 1‖ ^ 2)⁻¹) -
        (∑ v : ZMod (2 * 3 ^ n), (‖2 * eL (2 * 3 ^ n) v - 1‖ ^ 2)⁻¹) := by
    rw [← hmul3]
    change ∑ r ∈ (Finset.univ : Finset (ZMod L)).filter (fun r => ¬ r.val % 3 = 0),
        (‖2 * eL L r - 1‖ ^ 2)⁻¹ = _
    linarith
  rw [hsubst, hfilt_diff] at hpl_sum
  have hL_eq : (L : ℝ) = 6 * ((3 ^ n : ℕ) : ℝ) := by
    have : L = 6 * 3 ^ n := by dsimp only [L]; rw [pow_succ']; ring
    exact_mod_cast this
  have h3pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  rw [hL_eq] at hpl_sum
  have hcancel :
      6 * ((3 ^ n : ℕ) : ℝ) * shellOpGramTrace n =
        6 * ((3 ^ n : ℕ) : ℝ) *
          ((3 / 2 : ℝ) *
            ((∑ r : ZMod L, (‖2 * eL L r - 1‖ ^ 2)⁻¹) -
             (∑ v : ZMod (2 * 3 ^ n), (‖2 * eL (2 * 3 ^ n) v - 1‖ ^ 2)⁻¹))) := by
    linarith
  exact mul_left_cancel₀ (by positivity : (6 * ((3 ^ n : ℕ) : ℝ)) ≠ 0) hcancel

/-- **EXACT CLOSED-FORM DOUBLE-EXPONENTIAL GRAM TRACE LAW (`[IM1]`, ALL `n : ℕ`)**:
with `q := (1 / 4 : ℝ) ^ (3 ^ n)`,
**`shellOpGramTrace n - (2 · 3^n) = -(2 · 3^n) · q (1 + 2 q) / (1 + q + q^2)`**! -/
theorem shellOpGramTrace_sub_eq_closed_form (n : ℕ) :
    let q : ℝ := (1 / 4 : ℝ) ^ (3 ^ n)
    shellOpGramTrace n - ((2 * 3 ^ n : ℕ) : ℝ) =
      -(((2 * 3 ^ n : ℕ) : ℝ) * (q * (1 + 2 * q) / (1 + q + q ^ 2))) := by
  intro q
  rw [shellOpGramTrace_eq_resolvent_diff n,
    sum_inv_norm_sq_two_mul_eL_sub_one (2 * 3 ^ (n + 1)),
    sum_inv_norm_sq_two_mul_eL_sub_one (2 * 3 ^ n)]
  have hq1 : (1 / 2 : ℝ) ^ (2 * 3 ^ n) = q := by
    dsimp only [q]
    rw [pow_mul]; norm_num
  have hq3 : (1 / 2 : ℝ) ^ (2 * 3 ^ (n + 1)) = q ^ 3 := by
    have hexp : 2 * 3 ^ (n + 1) = (2 * 3 ^ n) * 3 := by rw [pow_succ]; ring
    rw [hexp, pow_mul, hq1]
  have hM3 : ((2 * 3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((2 * 3 ^ n : ℕ) : ℝ) := by
    have : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by rw [pow_succ']; ring
    exact_mod_cast this
  rw [hq1, hq3, hM3]
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := by
    dsimp only [q]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have h1q : 1 - q ≠ 0 := by linarith
  have h1q3 : 1 - q ^ 3 ≠ 0 := by
    have : q ^ 3 < 1 := pow_lt_one₀ hq_pos.le hq_lt (by decide)
    linarith
  have hquad : 1 + q + q ^ 2 ≠ 0 := by nlinarith
  field_simp [h1q, h1q3, hquad]
  ring

/-- **STRICT NEGATIVE TRACE DEFICIT (`∀ n : ℕ`)**:
`shellOpGramTrace n < 2 · 3^n` (`Tr(H_{n+1} - I) < 0`) strictly for EVERY level `n : ℕ`! -/
theorem shellOpGramTrace_lt_dim (n : ℕ) :
    shellOpGramTrace n < ((2 * 3 ^ n : ℕ) : ℝ) := by
  have h := shellOpGramTrace_sub_eq_closed_form n
  dsimp only at h
  set q : ℝ := (1 / 4 : ℝ) ^ (3 ^ n)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hdim_pos : (0 : ℝ) < ((2 * 3 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hnum_pos : 0 < q * (1 + 2 * q) := by positivity
  have hden_pos : 0 < 1 + q + q ^ 2 := by positivity
  have hdef_pos : 0 < ((2 * 3 ^ n : ℕ) : ℝ) * (q * (1 + 2 * q) / (1 + q + q ^ 2)) := by positivity
  linarith

/-- Exact `n = 0` and `n = 1` Gram trace witnesses (`[IM1]`):
- `n = 0` (`H_1` on `ZMod 2`): `Tr(H_1) = 10 / 7`, `Tr(H_1 - I) = -4 / 7`,
- `n = 1` (`H_2` on `ZMod 6`): `Tr(H_2) = 8190 / 1387`, `Tr(H_2 - I) = -132 / 1387`. -/
theorem shellOpGramTrace_zero_and_one :
    shellOpGramTrace 0 = 10 / 7 ∧
    shellOpGramTrace 0 - 2 = -(4 / 7 : ℝ) ∧
    shellOpGramTrace 1 = 8190 / 1387 ∧
    shellOpGramTrace 1 - 6 = -(132 / 1387 : ℝ) := by
  have h0 := shellOpGramTrace_sub_eq_closed_form 0
  have h1 := shellOpGramTrace_sub_eq_closed_form 1
  dsimp only at h0 h1
  norm_num at h0 h1
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end DoubleExponentialTraceLaw

/-!
## §2. Exact Zero-Complex-Number Parity-Collision Identity `‖w0Mode m‖_2^2 = (E_S(m) + E_D(m)) / 4` (`[IM1]`)
-/

section ParityCollisionIdentity

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder

/-- Pure-real finite-sum signed `3`-adic walk `signedWalk σ m : ZMod (3^(m+1)) → ℝ`
(zero `tsum`, zero complex numbers!). For `σ = +1` this is the probability distribution `p_m`
(`∑ p_m = 1`, `p_m ≥ 0`); for `σ = -1` this is the parity-signed difference `p_e - p_o`. -/
noncomputable def signedWalk (σ : ℝ) : (m : ℕ) → ZMod (3 ^ (m + 1)) → ℝ
  | 0, x => if x = 0 then 1 else 0
  | m + 1, x =>
      (1 - (σ / 2) ^ (2 * 3 ^ (m + 1)))⁻¹ *
        ∑ k ∈ Finset.range (2 * 3 ^ (m + 1)),
          (σ / 2) ^ (k + 1) *
            if ((2 : ZMod (3 ^ (m + 2))) ^ (k + 1) * x).val % 3 = 1 then
              signedWalk σ m
                ((((2 : ZMod (3 ^ (m + 2))) ^ (k + 1) * x).val / 3 : ℕ) : ZMod (3 ^ (m + 1)))
            else 0

/-- Even-step sub-probability walk `p_e^{(m)} = (signedWalk 1 m + signedWalk (-1) m) / 2 ≥ 0`. -/
noncomputable def evenParityWalk (m : ℕ) (x : ZMod (3 ^ (m + 1))) : ℝ :=
  (signedWalk 1 m x + signedWalk (-1) m x) / 2

/-- Odd-step sub-probability walk `p_o^{(m)} = (signedWalk 1 m - signedWalk (-1) m) / 2 ≥ 0`. -/
noncomputable def oddParityWalk (m : ℕ) (x : ZMod (3 ^ (m + 1))) : ℝ :=
  (signedWalk 1 m x - signedWalk (-1) m x) / 2

/-- Pure-real zero-complex-number `3`-adic primitive shell energy of any real function
`f : ZMod (3^(m+1)) → ℝ`:
`3^(m+1) ∑_x f(x)^2 - 3^m ∑_{y : ZMod (3^m)} (∑_{r : Fin 3} f(y + r · 3^m))^2`. -/
noncomputable def shellEnergyReal (m : ℕ) (f : ZMod (3 ^ (m + 1)) → ℝ) : ℝ :=
  ((3 ^ (m + 1) : ℕ) : ℝ) * ∑ x : ZMod (3 ^ (m + 1)), (f x) ^ 2 -
    ((3 ^ m : ℕ) : ℝ) *
      ∑ y : ZMod (3 ^ m),
        (∑ r : Fin 3, f ((y.val + r.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) ^ 2

/-- Pure-real shell energy of the signed walk (`σ = 1` gives `E_S(m)`, `σ = -1` gives `E_D(m)`). -/
noncomputable def signedWalkShellEnergy (σ : ℝ) (m : ℕ) : ℝ :=
  shellEnergyReal m (signedWalk σ m)

/-- Complex DFT of `signedWalk σ m` on `ZMod (3^(m+1))` (used strictly inside the Fourier bridge). -/
noncomputable def signedWalkHat (σ : ℝ) (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) : ℂ :=
  dft3 (m + 1) (fun x => (signedWalk σ m x : ℂ)) ξ

private theorem two_pow_period_three_pow (m : ℕ) :
    (2 : ZMod (3 ^ (m + 2))) ^ (2 * 3 ^ (m + 1)) = 1 := by
  have hord := two_primitive_root_three_pow (m + 1)
  rw [← hord]
  exact pow_orderOf_eq_one _

private theorem sigma_half_even_pow {σ : ℝ} (hσ : σ ^ 2 = 1) (m : ℕ) :
    (σ / 2) ^ (2 * 3 ^ (m + 1)) = (1 / 4 : ℝ) ^ (3 ^ (m + 1)) := by
  rw [pow_mul]
  congr 1
  calc (σ / 2) ^ 2 = σ ^ 2 / 4 := by ring
    _ = 1 / 4 := by rw [hσ]

/-- **Exact 1-Step Pointwise Recurrence of `signedWalk σ`** (`∀ σ` with `σ^2 = 1`, `∀ m, x`):
`signedWalk σ (m + 1) x = (σ / 2) · signedWalk σ (m + 1) (2 * x) + (σ / 2) · 1_{(2x).val % 3 = 1} · signedWalk σ m ⌊(2x).val / 3⌋`. -/
theorem signedWalk_step_eq {σ : ℝ} (hσ : σ ^ 2 = 1) (m : ℕ) (x : ZMod (3 ^ (m + 2))) :
    signedWalk σ (m + 1) x =
      (σ / 2) * signedWalk σ (m + 1) (2 * x) +
      (σ / 2) *
        if ((2 : ZMod (3 ^ (m + 2))) * x).val % 3 = 1 then
          signedWalk σ m ((((2 : ZMod (3 ^ (m + 2))) * x).val / 3 : ℕ) : ZMod (3 ^ (m + 1)))
        else 0 := by
  let L := 2 * 3 ^ (m + 1)
  have hden_lt : (σ / 2) ^ L < 1 := by
    dsimp only [L]
    rw [sigma_half_even_pow hσ m]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have hden_ne : 1 - (σ / 2) ^ L ≠ 0 := by linarith
  let g : ZMod (3 ^ (m + 2)) → ℝ := fun z =>
    if z.val % 3 = 1 then signedWalk σ m ((z.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) else 0
  let f : ℕ → ℝ := fun k => (σ / 2) ^ (k + 1) * g ((2 : ZMod (3 ^ (m + 2))) ^ (k + 1) * x)
  have hcur : signedWalk σ (m + 1) x = (1 - (σ / 2) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f k := rfl
  have hnext :
      (σ / 2) * signedWalk σ (m + 1) (2 * x) =
        (1 - (σ / 2) ^ L)⁻¹ * ∑ k ∈ Finset.range L, f (k + 1) := by
    change (σ / 2) * ((1 - (σ / 2) ^ L)⁻¹ *
      ∑ k ∈ Finset.range L, (σ / 2) ^ (k + 1) * g ((2 : ZMod (3 ^ (m + 2))) ^ (k + 1) * (2 * x))) = _
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    have hp : (σ / 2) * (σ / 2) ^ (k + 1) = (σ / 2) ^ (k + 1 + 1) :=
      (pow_succ' (σ / 2) (k + 1)).symm
    have h2p : (2 : ZMod (3 ^ (m + 2))) ^ (k + 1) * (2 * x) =
        (2 : ZMod (3 ^ (m + 2))) ^ (k + 1 + 1) * x := by
      rw [pow_succ (2 : ZMod (3 ^ (m + 2))) (k + 1)]; ring
    rw [← mul_assoc, hp, h2p]
  have htele :
      (∑ k ∈ Finset.range L, f k) - (∑ k ∈ Finset.range L, f (k + 1)) = f 0 - f L := by
    have h1 := Finset.sum_range_succ f L
    have h2 := Finset.sum_range_succ' f L
    linarith
  have hfL : f L = (σ / 2) ^ L * f 0 := by
    dsimp only [f]
    have h2L : (2 : ZMod (3 ^ (m + 2))) ^ (L + 1) = 2 := by
      rw [pow_succ (2 : ZMod (3 ^ (m + 2))) L, two_pow_period_three_pow m, one_mul]
    rw [h2L, zero_add, pow_one, pow_one, pow_add, pow_one]; ring
  have hdiff :
      signedWalk σ (m + 1) x - (σ / 2) * signedWalk σ (m + 1) (2 * x) = f 0 := by
    rw [hcur, hnext, ← mul_sub, htele, hfL]
    have hfac : f 0 - (σ / 2) ^ L * f 0 = (1 - (σ / 2) ^ L) * f 0 := by ring
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ hden_ne, one_mul]
  have hf0 : f 0 = (σ / 2) * g (2 * x) := by
    dsimp only [f]; rw [zero_add, pow_one, pow_one]
  change signedWalk σ (m + 1) x = (σ / 2) * signedWalk σ (m + 1) (2 * x) + (σ / 2) * g (2 * x)
  linarith

/-- Pointwise nonnegativity of `signedWalk 1`, domination `|signedWalk (-1)| ≤ signedWalk 1`,
and pointwise nonnegativity of BOTH parity sub-probability walks `evenParityWalk ≥ 0`, `oddParityWalk ≥ 0`! -/
theorem signedWalk_nonneg_and_parity_domination (m : ℕ) (x : ZMod (3 ^ (m + 1))) :
    0 ≤ signedWalk 1 m x ∧
    |signedWalk (-1) m x| ≤ signedWalk 1 m x ∧
    0 ≤ evenParityWalk m x ∧
    0 ≤ oddParityWalk m x := by
  have hmain : ∀ m : ℕ, ∀ x : ZMod (3 ^ (m + 1)),
      0 ≤ signedWalk 1 m x ∧ |signedWalk (-1) m x| ≤ signedWalk 1 m x := by
    intro m
    induction m with
    | zero =>
        intro x
        unfold signedWalk
        split_ifs <;> norm_num
    | succ m ih =>
        intro x
        let L := 2 * 3 ^ (m + 1)
        have hden_pos : (0 : ℝ) < 1 - (1 / 4 : ℝ) ^ (3 ^ (m + 1)) := by
          have : (1 / 4 : ℝ) ^ (3 ^ (m + 1)) < 1 :=
            pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
          linarith
        have hc1 : (1 - (1 / 2 : ℝ) ^ L)⁻¹ = (1 - (1 / 4 : ℝ) ^ (3 ^ (m + 1)))⁻¹ := by
          congr 2; exact sigma_half_even_pow (by norm_num : (1 : ℝ) ^ 2 = 1) m
        have hcm1 : (1 - (-1 / 2 : ℝ) ^ L)⁻¹ = (1 - (1 / 4 : ℝ) ^ (3 ^ (m + 1)))⁻¹ := by
          congr 2; exact sigma_half_even_pow (by norm_num : (-1 : ℝ) ^ 2 = 1) m
        have hnn : 0 ≤ signedWalk 1 (m + 1) x := by
          change 0 ≤ (1 - (1 / 2 : ℝ) ^ L)⁻¹ * _
          rw [hc1]
          refine mul_nonneg (inv_nonneg.mpr hden_pos.le) (Finset.sum_nonneg fun k _ => ?_)
          refine mul_nonneg (by positivity) ?_
          split_ifs
          · exact (ih _).1
          · exact le_rfl
        have hdom : |signedWalk (-1) (m + 1) x| ≤ signedWalk 1 (m + 1) x := by
          change |(1 - (-1 / 2 : ℝ) ^ L)⁻¹ * _| ≤ (1 - (1 / 2 : ℝ) ^ L)⁻¹ * _
          rw [hc1, hcm1, abs_mul, abs_of_nonneg (inv_nonneg.mpr hden_pos.le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hden_pos.le)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs
          · exact (ih _).2
          · simp
        exact ⟨hnn, hdom⟩
  have ⟨hnn, hdom⟩ := hmain m x
  have habs := abs_le.mp hdom
  exact ⟨hnn, hdom, by unfold evenParityWalk; linarith, by unfold oddParityWalk; linarith⟩

private def zmodThreeEquivW5 (n : ℕ) : Fin 3 × ZMod (3 ^ n) ≃ ZMod (3 ^ (n + 1)) where
  toFun p := ((3 * p.2.val + p.1.val : ℕ) : ZMod (3 ^ (n + 1)))
  invFun z := (⟨z.val % 3, Nat.mod_lt _ (by decide)⟩, ((z.val / 3 : ℕ) : ZMod (3 ^ n)))
  left_inv := by
    rintro ⟨r, j⟩
    have hlt : 3 * j.val + r.val < 3 ^ (n + 1) := by
      have hj := ZMod.val_lt j
      have hr := r.isLt
      have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      omega
    have hval : (((3 * j.val + r.val : ℕ) : ZMod (3 ^ (n + 1))).val) = 3 * j.val + r.val :=
      ZMod.val_natCast_of_lt hlt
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

private def mulTwoEquivW5 (m : ℕ) : ZMod (3 ^ m) ≃ ZMod (3 ^ m) where
  toFun x := 2 * x
  invFun x := inv2ModThreePow m * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]

/-- **Exact `3`-Adic DFT Recurrence for `signedWalkHat σ`**:
for EVERY `σ` with `σ^2 = 1`, `m : ℕ`, and `ξ : ZMod (3^(m+2))`,
`2 · signedWalkHat σ (m + 1) (2 * ξ) - σ · signedWalkHat σ (m + 1) ξ = σ · e3 (m + 2) ξ · signedWalkHat σ m (projThree (m + 1) ξ)`. -/
theorem signedWalkHat_step_eq {σ : ℝ} (hσ : σ ^ 2 = 1) (m : ℕ) (ξ : ZMod (3 ^ (m + 2))) :
    2 * signedWalkHat σ (m + 1) (2 * ξ) - (σ : ℂ) * signedWalkHat σ (m + 1) ξ =
      (σ : ℂ) * e3 (m + 2) ξ * signedWalkHat σ m (projThree (m + 1) ξ) := by
  have h1 :
      signedWalkHat σ (m + 1) (2 * ξ) =
        ((σ / 2 : ℝ) : ℂ) * signedWalkHat σ (m + 1) ξ +
        ((σ / 2 : ℝ) : ℂ) * e3 (m + 2) ξ * signedWalkHat σ m (projThree (m + 1) ξ) := by
    have hL :
        signedWalkHat σ (m + 1) (2 * ξ) =
          ∑ z : ZMod (3 ^ (m + 2)),
            (signedWalk σ (m + 1) (inv2ModThreePow (m + 2) * z) : ℂ) * e3 (m + 2) (ξ * z) := by
      unfold signedWalkHat dft3
      refine Fintype.sum_equiv (mulTwoEquivW5 (m + 2)) _ _ fun y => ?_
      dsimp only [mulTwoEquivW5, Equiv.coe_fn_mk]
      have hinv : inv2ModThreePow (m + 2) * (2 * y) = y := by
        rw [← mul_assoc, mul_comm (inv2ModThreePow (m + 2)) 2, two_mul_inv2ModThreePow, one_mul]
      rw [hinv]
      congr 2; ring
    rw [hL]
    have hpt : ∀ z : ZMod (3 ^ (m + 2)),
        (signedWalk σ (m + 1) (inv2ModThreePow (m + 2) * z) : ℂ) * e3 (m + 2) (ξ * z) =
          ((σ / 2 : ℝ) : ℂ) * ((signedWalk σ (m + 1) z : ℂ) * e3 (m + 2) (ξ * z)) +
          ((σ / 2 : ℝ) : ℂ) *
            if z.val % 3 = 1 then
              (signedWalk σ m ((z.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) : ℂ) * e3 (m + 2) (ξ * z)
            else 0 := by
      intro z
      have hst := signedWalk_step_eq hσ m (inv2ModThreePow (m + 2) * z)
      have h2z : (2 : ZMod (3 ^ (m + 2))) * (inv2ModThreePow (m + 2) * z) = z := by
        rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
      rw [h2z] at hst
      rw [hst]
      by_cases hz : z.val % 3 = 1
      · simp only [hz, ↓reduceIte]; push_cast; ring
      · simp only [hz, ↓reduceIte, mul_zero, add_zero]; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [mul_assoc]
    congr 1
    -- Reindex the `z.val % 3 = 1` sum via `zmodThreeEquivW5 (m + 1)`
    have hsplit :
        ∑ z : ZMod (3 ^ (m + 2)),
            (if z.val % 3 = 1 then
              (signedWalk σ m ((z.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) : ℂ) * e3 (m + 2) (ξ * z)
            else 0) =
          ∑ p : Fin 3 × ZMod (3 ^ (m + 1)),
            (if (zmodThreeEquivW5 (m + 1) p).val % 3 = 1 then
              (signedWalk σ m (((zmodThreeEquivW5 (m + 1) p).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) : ℂ) *
                e3 (m + 2) (ξ * zmodThreeEquivW5 (m + 1) p)
            else 0) :=
      (Fintype.sum_equiv (zmodThreeEquivW5 (m + 1)) _ _ fun _ => rfl).symm
    rw [hsplit, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hval_eq : ∀ (r : Fin 3) (j : ZMod (3 ^ (m + 1))),
        (zmodThreeEquivW5 (m + 1) (r, j)).val = 3 * j.val + r.val := by
      intro r j
      dsimp only [zmodThreeEquivW5, Equiv.coe_fn_mk]
      have hlt : 3 * j.val + r.val < 3 ^ (m + 2) := by
        have hj := ZMod.val_lt j; have hr := r.isLt
        have hp : 3 ^ (m + 2) = 3 * 3 ^ (m + 1) := pow_succ' 3 (m + 1)
        omega
      exact ZMod.val_natCast_of_lt hlt
    have hr0 :
        ∑ j : ZMod (3 ^ (m + 1)),
            (if (zmodThreeEquivW5 (m + 1) (0, j)).val % 3 = 1 then
              (signedWalk σ m (((zmodThreeEquivW5 (m + 1) (0, j)).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) : ℂ) *
                e3 (m + 2) (ξ * zmodThreeEquivW5 (m + 1) (0, j))
            else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hval_eq 0 j]; simp
    have hr2 :
        ∑ j : ZMod (3 ^ (m + 1)),
            (if (zmodThreeEquivW5 (m + 1) (2, j)).val % 3 = 1 then
              (signedWalk σ m (((zmodThreeEquivW5 (m + 1) (2, j)).val / 3 : ℕ) : ZMod (3 ^ (m + 1))) : ℂ) *
                e3 (m + 2) (ξ * zmodThreeEquivW5 (m + 1) (2, j))
            else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hval_eq 2 j]; simp
    rw [hr0, hr2, zero_add, add_zero]
    unfold signedWalkHat dft3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hv1 := hval_eq 1 j
    have hmod1 : (zmodThreeEquivW5 (m + 1) (1, j)).val % 3 = 1 := by rw [hv1]; omega
    have hdiv1 : (zmodThreeEquivW5 (m + 1) (1, j)).val / 3 = j.val := by rw [hv1]; omega
    simp only [hmod1, ↓reduceIte, hdiv1, ZMod.natCast_zmod_val]
    have hx1 : zmodThreeEquivW5 (m + 1) (1, j) = 3 * (j.val : ZMod (3 ^ (m + 2))) + 1 := by
      dsimp only [zmodThreeEquivW5, Equiv.coe_fn_mk]; simp
    have he :
        e3 (m + 2) (ξ * zmodThreeEquivW5 (m + 1) (1, j)) =
          e3 (m + 2) ξ * e3 (m + 1) (projThree (m + 1) ξ * j) := by
      rw [hx1, mul_add, mul_one, e3_add,
        show ξ * (3 * (j.val : ZMod (3 ^ (m + 2)))) = 3 * (ξ * (j.val : ZMod (3 ^ (m + 2)))) by ring,
        e3_three_mul, map_mul]
      have hpj : projThree (m + 1) (j.val : ZMod (3 ^ (m + 2))) = j := by
        rw [map_natCast, ZMod.natCast_zmod_val]
      rw [hpj, mul_comm]
    rw [he]
    ring
  push_cast at h1
  linear_combination 2 * h1

/-- Exact total-mass laws: `∑ signedWalk 1 m = 1` (probability distribution!) and
`∑ signedWalk (-1) m = (-1 / 3)^m`, hence `∑ evenParityWalk m = (1 + (-1/3)^m)/2`
and `∑ oddParityWalk m = (1 - (-1/3)^m)/2`. -/
theorem signedWalk_sum_eq (m : ℕ) :
    ∑ x : ZMod (3 ^ (m + 1)), signedWalk 1 m x = 1 ∧
    ∑ x : ZMod (3 ^ (m + 1)), signedWalk (-1) m x = (-1 / 3 : ℝ) ^ m := by
  have hhat0 : ∀ (σ : ℝ) (k : ℕ),
      signedWalkHat σ k 0 = ((∑ x : ZMod (3 ^ (k + 1)), signedWalk σ k x : ℝ) : ℂ) := by
    intro σ k
    unfold signedWalkHat dft3
    simp only [zero_mul, e3_zero, mul_one, Complex.ofReal_sum]
  have h1 : ∑ x : ZMod (3 ^ (m + 1)), signedWalk 1 m x = 1 := by
    induction m with
    | zero =>
        unfold signedWalk
        rw [Finset.sum_eq_single (0 : ZMod (3 ^ 1))]
        · simp
        · intro x _ hx; simp [hx]
        · intro h0; exact absurd (Finset.mem_univ (0 : ZMod (3 ^ 1))) h0
    | succ m ih =>
        have hstep := signedWalkHat_step_eq (by norm_num : (1 : ℝ) ^ 2 = 1) m 0
        rw [mul_zero, e3_zero, map_zero, hhat0 1 (m + 1), hhat0 1 m, ih] at hstep
        have hC : ((∑ x : ZMod (3 ^ (m + 2)), signedWalk 1 (m + 1) x : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
          push_cast at hstep ⊢; linear_combination hstep
        exact Complex.ofReal_injective hC
  have hm1 : ∑ x : ZMod (3 ^ (m + 1)), signedWalk (-1) m x = (-1 / 3 : ℝ) ^ m := by
    clear h1
    induction m with
    | zero =>
        unfold signedWalk
        rw [Finset.sum_eq_single (0 : ZMod (3 ^ 1))]
        · simp
        · intro x _ hx; simp [hx]
        · intro h0; exact absurd (Finset.mem_univ (0 : ZMod (3 ^ 1))) h0
    | succ m ih =>
        have hstep := signedWalkHat_step_eq (by norm_num : (-1 : ℝ) ^ 2 = 1) m 0
        rw [mul_zero, e3_zero, map_zero, hhat0 (-1) (m + 1), hhat0 (-1) m, ih] at hstep
        have hC : ((3 * ∑ x : ZMod (3 ^ (m + 2)), signedWalk (-1) (m + 1) x : ℝ) : ℂ) =
            ((3 * (-1 / 3 : ℝ) ^ (m + 1) : ℝ) : ℂ) := by
          rw [pow_succ' (-1 / 3 : ℝ) m]
          push_cast at hstep ⊢
          linear_combination hstep
        have hR := Complex.ofReal_injective hC
        linarith
  exact ⟨h1, hm1⟩

/-- **Exact `signedWalkHat ↔ w0Mode ± w1Mode` Bridge (`[IM1]`, ALL `m : ℕ, t`)**:
1. `signedWalkHat 1 m (twoPowMod m t) = w0Mode m t + w1Mode m t`,
2. `(-1)^t.val · signedWalkHat (-1) m (twoPowMod m t) = w0Mode m t - w1Mode m t`. -/
theorem signedWalkHat_eq_w0_add_sub_w1 (m : ℕ) (t : ZMod (2 * 3 ^ m)) :
    signedWalkHat 1 m (twoPowMod m t) = w0Mode m t + w1Mode m t ∧
    (-1 : ℂ) ^ t.val * signedWalkHat (-1) m (twoPowMod m t) = w0Mode m t - w1Mode m t := by
  have h1 : ∀ m : ℕ,
      (fun t : ZMod (2 * 3 ^ m) => signedWalkHat 1 m (twoPowMod m t)) =
        fun t => w0Mode m t + w1Mode m t := by
    intro m
    induction m with
    | zero =>
        funext t
        have hhat : signedWalkHat 1 0 (twoPowMod 0 t) = 1 := by
          unfold signedWalkHat dft3 signedWalk
          rw [Finset.sum_eq_single (0 : ZMod (3 ^ 1))]
          · simp
          · intro x _ hx; simp [hx]
          · intro h0; exact absurd (Finset.mem_univ (0 : ZMod (3 ^ 1))) h0
        rw [hhat]
        have hcases : t = 0 ∨ t = 1 := by
          have hlt := ZMod.val_lt t
          have hv : t.val = 0 ∨ t.val = 1 := by omega
          rcases hv with h0 | h1'
          · left; rw [← ZMod.natCast_zmod_val t, h0]; rfl
          · right; rw [← ZMod.natCast_zmod_val t, h1']; rfl
        rcases hcases with rfl | rfl
        · have h01 : (0 : ZMod (2 * 3 ^ 0)) ≠ 1 := by decide
          simp [w0Mode, w1Mode, shellIter, e0Mode, e1Mode, h01]
        · have h10 : (1 : ZMod (2 * 3 ^ 0)) ≠ 0 := by decide
          simp [w0Mode, w1Mode, shellIter, e0Mode, e1Mode, h10]
    | succ m ih =>
        have hlin : (fun t => w0Mode (m + 1) t + w1Mode (m + 1) t) =
            shellOp m (fun s => w0Mode m s + w1Mode m s) := by
          have h := shellOp_linear m 1 1 (w0Mode m) (w1Mode m)
          simpa [w0Mode, w1Mode, shellIter] using h.symm
        rw [hlin]
        refine shellOp_eq_unique m (fun s => w0Mode m s + w1Mode m s)
          (fun t => signedWalkHat 1 (m + 1) (twoPowMod (m + 1) t)) fun t => ?_
        have hstep := signedWalkHat_step_eq (by norm_num : (1 : ℝ) ^ 2 = 1) m (twoPowMod (m + 1) t)
        rw [twoPowMod_add_one]
        rw [projThree_twoPowMod] at hstep
        have hih := congrFun ih (projShell m t)
        unfold shellLift
        dsimp only
        rw [← hih]
        push_cast at hstep
        linear_combination hstep
  have hm1 : ∀ m : ℕ,
      (fun t : ZMod (2 * 3 ^ m) => (-1 : ℂ) ^ t.val * signedWalkHat (-1) m (twoPowMod m t)) =
        fun t => w0Mode m t - w1Mode m t := by
    intro m
    induction m with
    | zero =>
        funext t
        have hhat : signedWalkHat (-1) 0 (twoPowMod 0 t) = 1 := by
          unfold signedWalkHat dft3 signedWalk
          rw [Finset.sum_eq_single (0 : ZMod (3 ^ 1))]
          · simp
          · intro x _ hx; simp [hx]
          · intro h0; exact absurd (Finset.mem_univ (0 : ZMod (3 ^ 1))) h0
        rw [hhat, mul_one]
        have hcases : t = 0 ∨ t = 1 := by
          have hlt := ZMod.val_lt t
          have hv : t.val = 0 ∨ t.val = 1 := by omega
          rcases hv with h0 | h1'
          · left; rw [← ZMod.natCast_zmod_val t, h0]; rfl
          · right; rw [← ZMod.natCast_zmod_val t, h1']; rfl
        rcases hcases with rfl | rfl
        · have h01 : (0 : ZMod (2 * 3 ^ 0)) ≠ 1 := by decide
          have hv0 : (0 : ZMod (2 * 3 ^ 0)).val = 0 := rfl
          simp [w0Mode, w1Mode, shellIter, e0Mode, e1Mode, h01, hv0]
        · have h10 : (1 : ZMod (2 * 3 ^ 0)) ≠ 0 := by decide
          have hv1 : (1 : ZMod (2 * 3 ^ 0)).val = 1 := by decide
          simp [w0Mode, w1Mode, shellIter, e0Mode, e1Mode, h10, hv1]
    | succ m ih =>
        have hlin : (fun t => w0Mode (m + 1) t - w1Mode (m + 1) t) =
            shellOp m (fun s => w0Mode m s - w1Mode m s) := by
          have h := shellOp_linear m 1 (-1) (w0Mode m) (w1Mode m)
          have harg : (fun s => (1 : ℂ) * w0Mode m s + (-1 : ℂ) * w1Mode m s) =
              fun s => w0Mode m s - w1Mode m s := by funext s; ring
          have hval : (fun t => (1 : ℂ) * shellOp m (w0Mode m) t + (-1 : ℂ) * shellOp m (w1Mode m) t) =
              fun t => w0Mode (m + 1) t - w1Mode (m + 1) t := by
            funext t; change 1 * w0Mode (m + 1) t + (-1) * w1Mode (m + 1) t = _; ring
          rw [harg, hval] at h
          exact h.symm
        rw [hlin]
        refine shellOp_eq_unique m (fun s => w0Mode m s - w1Mode m s)
          (fun t => (-1 : ℂ) ^ t.val * signedWalkHat (-1) (m + 1) (twoPowMod (m + 1) t)) fun t => ?_
        have hneg_shift : (-1 : ℂ) ^ (t + 1).val = -((-1 : ℂ) ^ t.val) := by
          have hadd : (t + 1).val = (t.val + 1) % (2 * 3 ^ (m + 1)) := by
            have h1' : t + 1 = ((t.val + 1 : ℕ) : ZMod (2 * 3 ^ (m + 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [h1', ZMod.val_natCast]
          have hmod2 : (t + 1).val % 2 = (t.val + 1) % 2 := by
            rw [hadd]
            exact Nat.mod_mod_of_dvd (t.val + 1) (dvd_mul_right 2 _)
          rcases Nat.mod_two_eq_zero_or_one t.val with hev | hodd
          · have h1' : Even t.val := ⟨t.val / 2, by omega⟩
            have h2' : Odd (t + 1).val := ⟨(t + 1).val / 2, by omega⟩
            rw [h1'.neg_one_pow, h2'.neg_one_pow]
          · have h1' : Odd t.val := ⟨t.val / 2, by omega⟩
            have h2' : Even (t + 1).val := ⟨(t + 1).val / 2, by omega⟩
            rw [h1'.neg_one_pow, h2'.neg_one_pow]; ring
        have hproj_sign : (-1 : ℂ) ^ (projShell m t).val = (-1 : ℂ) ^ t.val := by
          have hcast : projShell m t = ((t.val : ℕ) : ZMod (2 * 3 ^ m)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val t]
            exact map_natCast (projShell m) t.val
          have hmod2 : (projShell m t).val % 2 = t.val % 2 := by
            rw [hcast, ZMod.val_natCast]
            exact Nat.mod_mod_of_dvd t.val (dvd_mul_right 2 _)
          rcases Nat.mod_two_eq_zero_or_one t.val with hev | hodd
          · have h1' : Even t.val := ⟨t.val / 2, by omega⟩
            have h2' : Even (projShell m t).val := ⟨(projShell m t).val / 2, by omega⟩
            rw [h1'.neg_one_pow, h2'.neg_one_pow]
          · have h1' : Odd t.val := ⟨t.val / 2, by omega⟩
            have h2' : Odd (projShell m t).val := ⟨(projShell m t).val / 2, by omega⟩
            rw [h1'.neg_one_pow, h2'.neg_one_pow]
        have hstep := signedWalkHat_step_eq (by norm_num : (-1 : ℝ) ^ 2 = 1) m (twoPowMod (m + 1) t)
        rw [twoPowMod_add_one]
        rw [projThree_twoPowMod] at hstep
        have hih := congrFun ih (projShell m t)
        rw [hproj_sign] at hih
        unfold shellLift
        dsimp only
        rw [hneg_shift, ← hih]
        push_cast at hstep
        linear_combination -((-1 : ℂ) ^ t.val) * hstep
  exact ⟨congrFun (h1 m) t, congrFun (hm1 m) t⟩

/-- **Exact Plancherel Identity for Pure-Real Shell Energy `shellEnergyReal`**:
for EVERY `m : ℕ` and EVERY real function `f : ZMod (3^(m+1)) → ℝ`,
`shellEnergyReal m f = ∑ t : ZMod (2 · 3^m), ‖dft3 (m + 1) (fun x => (f x : ℂ)) (twoPowMod m t)‖^2`. -/
theorem shellEnergyReal_eq_sum_dft3 (m : ℕ) (f : ZMod (3 ^ (m + 1)) → ℝ) :
    shellEnergyReal m f =
      ∑ t : ZMod (2 * 3 ^ m),
        ‖dft3 (m + 1) (fun x => (f x : ℂ)) (twoPowMod m t)‖ ^ 2 := by
  let g : ZMod (3 ^ m) → ℝ := fun y =>
    ∑ r : Fin 3, f ((y.val + r.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
  have hpl_top := dft3_plancherel (m + 1) (fun x => (f x : ℂ))
  have hpl_bot := dft3_plancherel m (fun y => (g y : ℂ))
  have hnorm_f : ∀ x : ZMod (3 ^ (m + 1)), ‖(f x : ℂ)‖ ^ 2 = (f x) ^ 2 := fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_g : ∀ y : ZMod (3 ^ m), ‖(g y : ℂ)‖ ^ 2 = (g y) ^ 2 := fun y => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_f] at hpl_top
  simp_rw [hnorm_g] at hpl_bot
  -- Split `∑ ξ : ZMod (3^(m+1))` into `ξ.val % 3 = 0` and `ξ.val % 3 ≠ 0`
  have hpart := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))))
    (p := fun ξ => ξ.val % 3 = 0)
    (f := fun ξ => ‖dft3 (m + 1) (fun x => (f x : ℂ)) ξ‖ ^ 2)
  -- Identify the `ξ.val % 3 = 0` sum with `∑ j : ZMod (3^m), ‖dft3 m g j‖^2`
  have hmul3 :
      ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 = 0),
          ‖dft3 (m + 1) (fun x => (f x : ℂ)) ξ‖ ^ 2 =
        ∑ j : ZMod (3 ^ m), ‖dft3 m (fun y => (g y : ℂ)) j‖ ^ 2 := by
    refine (Finset.sum_bij (fun (j : ZMod (3 ^ m)) _ => ((3 * j.val : ℕ) : ZMod (3 ^ (m + 1))))
      ?_ ?_ ?_ ?_).symm
    · intro j _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hlt : 3 * j.val < 3 ^ (m + 1) := by have := ZMod.val_lt j; rw [pow_succ']; omega
      rw [ZMod.val_natCast_of_lt hlt]; omega
    · intro j₁ _ j₂ _ heq
      have h1 : 3 * j₁.val < 3 ^ (m + 1) := by have := ZMod.val_lt j₁; rw [pow_succ']; omega
      have h2 : 3 * j₂.val < 3 ^ (m + 1) := by have := ZMod.val_lt j₂; rw [pow_succ']; omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, show j₁.val = j₂.val by omega]
    · intro ξ hξ
      have h0 : ξ.val % 3 = 0 := (Finset.mem_filter.mp hξ).2
      have hlt : ξ.val / 3 < 3 ^ m := by
        have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
        have := ZMod.val_lt ξ; omega
      refine ⟨((ξ.val / 3 : ℕ) : ZMod (3 ^ m)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hlt, show 3 * (ξ.val / 3) = ξ.val by omega, ZMod.natCast_zmod_val]
    · intro j _
      have hdft_eq :
          dft3 (m + 1) (fun x => (f x : ℂ)) ((3 * j.val : ℕ) : ZMod (3 ^ (m + 1))) =
            dft3 m (fun y => (g y : ℂ)) j := by
        let eFib : ZMod (3 ^ m) × Fin 3 ≃ ZMod (3 ^ (m + 1)) :=
          { toFun := fun p => ((p.1.val + p.2.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))
            invFun := fun x =>
              (((x.val % 3 ^ m : ℕ) : ZMod (3 ^ m)),
                ⟨x.val / 3 ^ m, by
                  have hlt := ZMod.val_lt x
                  have hp : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
                  exact Nat.div_lt_of_lt_mul (by omega)⟩)
            left_inv := by
              rintro ⟨y, r⟩
              have hy := ZMod.val_lt y; have hr := r.isLt
              have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
              have hpos : 0 < 3 ^ m := by positivity
              have hlt : y.val + r.val * 3 ^ m < 3 ^ (m + 1) := by nlinarith
              have hval := ZMod.val_natCast_of_lt hlt
              apply Prod.ext
              · dsimp only
                rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy, ZMod.natCast_zmod_val]
              · apply Fin.ext; dsimp only
                rw [hval, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hy, zero_add]
            right_inv := by
              intro x
              have hpos : 0 < 3 ^ m := by positivity
              have hmlt : x.val % 3 ^ m < 3 ^ m := Nat.mod_lt _ hpos
              dsimp only
              rw [ZMod.val_natCast_of_lt hmlt]
              have hrec : x.val % 3 ^ m + x.val / 3 ^ m * 3 ^ m = x.val := by
                have := Nat.div_add_mod x.val (3 ^ m)
                linarith [mul_comm (3 ^ m) (x.val / 3 ^ m)]
              rw [hrec, ZMod.natCast_zmod_val] }
        unfold dft3
        rw [← Fintype.sum_equiv eFib _ _ (fun _ => rfl), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [g]
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1
        have harg :
            ((3 * j.val : ℕ) : ZMod (3 ^ (m + 1))) * eFib (y, r) =
              3 * ((j.val : ZMod (3 ^ (m + 1))) * eFib (y, r)) := by
          push_cast; ring
        rw [harg, e3_three_mul, map_mul]
        have hpj : projThree m (j.val : ZMod (3 ^ (m + 1))) = j := by
          rw [map_natCast, ZMod.natCast_zmod_val]
        have hpe : projThree m (eFib (y, r)) = y := by
          dsimp only [eFib, Equiv.coe_fn_mk]
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
            ZMod.natCast_zmod_val]
        rw [hpj, hpe]
      rw [hdft_eq]
  -- Identify the `ξ.val % 3 ≠ 0` sum with `∑ t : ZMod (2 · 3^m), ... (twoPowMod m t)`
  have himg_eq :
      Finset.univ.image (twoPowMod m) =
        (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0) := by
    have himg_sub :
        Finset.univ.image (twoPowMod m) ⊆
          (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0) := by
      intro ξ hξ
      rcases Finset.mem_image.mp hξ with ⟨t, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro h0
      have hdvd : (3 : ZMod (3 ^ (m + 1))) ∣ twoPowMod m t :=
        (zmod_three_dvd_iff_val_mod3 m (twoPowMod m t)).mpr h0
      obtain ⟨q, hq⟩ := hdvd
      have h1 : twoPowMod m t * (inv2ModThreePow (m + 1)) ^ t.val = 1 := by
        unfold twoPowMod; rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
      rw [hq] at h1
      have h3dvd1 : (3 : ZMod (3 ^ (m + 1))) ∣ 1 := ⟨q * inv2ModThreePow (m + 1) ^ t.val, by
        linear_combination -h1⟩
      have h1mod : ((1 : ZMod (3 ^ (m + 1))).val) % 3 = 0 :=
        (zmod_three_dvd_iff_val_mod3 m 1).mp h3dvd1
      have hgt1 : 1 < 3 ^ (m + 1) := by
        calc 1 < 3 ^ 1 := by decide
          _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hval1 : (1 : ZMod (3 ^ (m + 1))).val = 1 := by simpa using ZMod.val_natCast_of_lt hgt1
      rw [hval1] at h1mod; omega
    have hcard_img : (Finset.univ.image (twoPowMod m)).card = 2 * 3 ^ m := by
      rw [Finset.card_image_of_injective _ (twoPowMod_injective m), Finset.card_univ, ZMod.card]
    have hcard_mul3 :
        ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 = 0)).card = 3 ^ m := by
      have hbij :
          (Finset.univ : Finset (ZMod (3 ^ m))).image
              (fun j : ZMod (3 ^ m) => ((3 * j.val : ℕ) : ZMod (3 ^ (m + 1)))) =
            (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 = 0) := by
        ext ξ
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          have hlt : 3 * j.val < 3 ^ (m + 1) := by have := ZMod.val_lt j; rw [pow_succ']; omega
          rw [ZMod.val_natCast_of_lt hlt]; omega
        · intro h0
          have hlt : ξ.val / 3 < 3 ^ m := by
            have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have := ZMod.val_lt ξ; omega
          refine ⟨((ξ.val / 3 : ℕ) : ZMod (3 ^ m)), ?_⟩
          rw [ZMod.val_natCast_of_lt hlt, show 3 * (ξ.val / 3) = ξ.val by omega,
            ZMod.natCast_zmod_val]
      rw [← hbij, Finset.card_image_of_injective]
      · rw [Finset.card_univ, ZMod.card]
      · intro j₁ j₂ heq
        have h1 : 3 * j₁.val < 3 ^ (m + 1) := by have := ZMod.val_lt j₁; rw [pow_succ']; omega
        have h2 : 3 * j₂.val < 3 ^ (m + 1) := by have := ZMod.val_lt j₂; rw [pow_succ']; omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, show j₁.val = j₂.val by omega]
    have hcard_part := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))))
      (p := fun ξ => ξ.val % 3 = 0) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at hcard_part
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    rw [hcard_mul3] at hcard_part
    change 3 ^ m + ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0)).card =
      3 ^ (m + 1) at hcard_part
    exact Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hprim :
      ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ¬ ξ.val % 3 = 0),
          ‖dft3 (m + 1) (fun x => (f x : ℂ)) ξ‖ ^ 2 =
        ∑ t : ZMod (2 * 3 ^ m), ‖dft3 (m + 1) (fun x => (f x : ℂ)) (twoPowMod m t)‖ ^ 2 := by
    change ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0), _ = _
    rw [← himg_eq, Finset.sum_image (fun _ _ _ _ h => twoPowMod_injective m h)]
  unfold shellEnergyReal
  rw [← hpl_top, ← hpl_bot, ← hmul3, ← hprim]
  linarith

private theorem complex_norm_sq_parallelogram (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hre : ((a + b).re) ^ 2 + ((a - b).re) ^ 2 = 2 * (a.re ^ 2 + b.re ^ 2) := by
    simp only [Complex.add_re, Complex.sub_re]; ring
  have him : ((a + b).im) ^ 2 + ((a - b).im) ^ 2 = 2 * (a.im ^ 2 + b.im ^ 2) := by
    simp only [Complex.add_im, Complex.sub_im]; ring
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  linarith

/-- **EXACT ZERO-COMPLEX-NUMBER PARITY-COLLISION THEOREM (`[IM1]`, ALL `m : ℕ`)**:
1. `∑ t : ZMod (2 · 3^m), ‖w0Mode m t‖^2 = (signedWalkShellEnergy 1 m + signedWalkShellEnergy (-1) m) / 4`,
2. `∑ t : ZMod (2 · 3^m), ‖w0Mode m t‖^2 = (shellEnergyReal m (evenParityWalk m) + shellEnergyReal m (oddParityWalk m)) / 2`,
3. `0 ≤ signedWalkShellEnergy 1 m` and `0 ≤ signedWalkShellEnergy (-1) m`. -/
theorem w0Mode_norm_sq_eq_parity_collision (m : ℕ) :
    ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 =
      (signedWalkShellEnergy 1 m + signedWalkShellEnergy (-1) m) / 4 ∧
    ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 =
      (shellEnergyReal m (evenParityWalk m) + shellEnergyReal m (oddParityWalk m)) / 2 ∧
    0 ≤ signedWalkShellEnergy 1 m ∧
    0 ≤ signedWalkShellEnergy (-1) m := by
  have hES : signedWalkShellEnergy 1 m =
      ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t + w1Mode m t‖ ^ 2 := by
    unfold signedWalkShellEnergy
    rw [shellEnergyReal_eq_sum_dft3]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show dft3 (m + 1) (fun x => (signedWalk 1 m x : ℂ)) (twoPowMod m t) =
      signedWalkHat 1 m (twoPowMod m t) from rfl, (signedWalkHat_eq_w0_add_sub_w1 m t).1]
  have hED : signedWalkShellEnergy (-1) m =
      ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t - w1Mode m t‖ ^ 2 := by
    unfold signedWalkShellEnergy
    rw [shellEnergyReal_eq_sum_dft3]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hnorm_sign : ‖(-1 : ℂ) ^ t.val‖ = 1 := by rw [norm_pow, norm_neg, norm_one, one_pow]
    have h := (signedWalkHat_eq_w0_add_sub_w1 m t).2
    have hns : ‖w0Mode m t - w1Mode m t‖ =
        ‖signedWalkHat (-1) m (twoPowMod m t)‖ := by
      rw [← h, norm_mul, hnorm_sign, one_mul]
    rw [hns]; rfl
  have hpar :
      signedWalkShellEnergy 1 m + signedWalkShellEnergy (-1) m =
        4 * ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 := by
    rw [hES, hED, ← Finset.sum_add_distrib]
    simp_rw [complex_norm_sq_parallelogram, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [(w1Mode_eq_antiHalfShift_w0Mode m).2]
    ring
  have heo :
      shellEnergyReal m (evenParityWalk m) + shellEnergyReal m (oddParityWalk m) =
        (signedWalkShellEnergy 1 m + signedWalkShellEnergy (-1) m) / 2 := by
    rw [shellEnergyReal_eq_sum_dft3, shellEnergyReal_eq_sum_dft3,
      signedWalkShellEnergy, signedWalkShellEnergy,
      shellEnergyReal_eq_sum_dft3, shellEnergyReal_eq_sum_dft3,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    set a : ℂ := dft3 (m + 1) (fun x => (signedWalk 1 m x : ℂ)) (twoPowMod m t)
    set b : ℂ := dft3 (m + 1) (fun x => (signedWalk (-1) m x : ℂ)) (twoPowMod m t)
    have hae : dft3 (m + 1) (fun x => (evenParityWalk m x : ℂ)) (twoPowMod m t) = (a + b) / 2 := by
      dsimp only [a, b]
      unfold dft3 evenParityWalk
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    have hao : dft3 (m + 1) (fun x => (oddParityWalk m x : ℂ)) (twoPowMod m t) = (a - b) / 2 := by
      dsimp only [a, b]
      unfold dft3 oddParityWalk
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hae, hao, norm_div, norm_div, div_pow, div_pow]
    have h2 : ‖(2 : ℂ)‖ ^ 2 = 4 := by norm_num
    rw [h2]
    have hp := complex_norm_sq_parallelogram a b
    linarith
  have hnn1 : 0 ≤ signedWalkShellEnergy 1 m := by
    rw [hES]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ signedWalkShellEnergy (-1) m := by
    rw [hED]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by linarith, by linarith, hnn1, hnn2⟩

/-- Exact `m = 0` and `m = 1` Parity-Collision Witnesses (`[IM1]`):
- `m = 0`: `E_S(0) = 2`, `E_D(0) = 2`, `(E_S + E_D)/4 = 1 = ‖w0Mode 0‖_2^2`;
- `m = 1`: `E_S(1) = 10 / 7`, `E_D(1) = 10 / 7`, `(E_S + E_D)/4 = 5 / 7 = ‖w0Mode 1‖_2^2`. -/
theorem signedWalkShellEnergy_zero_and_one :
    signedWalkShellEnergy 1 0 = 2 ∧
    signedWalkShellEnergy (-1) 0 = 2 ∧
    signedWalkShellEnergy 1 1 = 10 / 7 ∧
    signedWalkShellEnergy (-1) 1 = 10 / 7 := by
  have h0S : signedWalkShellEnergy 1 0 = 2 := by
    unfold signedWalkShellEnergy
    rw [shellEnergyReal_eq_sum_dft3]
    have hhat : ∀ t : ZMod (2 * 3 ^ 0),
        dft3 1 (fun x => (signedWalk 1 0 x : ℂ)) (twoPowMod 0 t) = 1 := fun t => by
      unfold dft3 signedWalk
      rw [Finset.sum_eq_single (0 : ZMod (3 ^ 1))]
      · simp
      · intro x _ hx; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ (0 : ZMod (3 ^ 1))) h0
    simp_rw [hhat]
    simp
  have h0D : signedWalkShellEnergy (-1) 0 = 2 := by
    unfold signedWalkShellEnergy
    rw [shellEnergyReal_eq_sum_dft3]
    have hhat : ∀ t : ZMod (2 * 3 ^ 0),
        dft3 1 (fun x => (signedWalk (-1) 0 x : ℂ)) (twoPowMod 0 t) = 1 := fun t => by
      unfold dft3 signedWalk
      rw [Finset.sum_eq_single (0 : ZMod (3 ^ 1))]
      · simp
      · intro x _ hx; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ (0 : ZMod (3 ^ 1))) h0
    simp_rw [hhat]
    simp
  -- For m = 1, w0Mode 1 and w1Mode 1 have disjoint DFT supports (r % 3 = 1 vs r % 3 = 2),
  -- so ‖w0Mode 1 ± w1Mode 1‖_2^2 = ‖w0Mode 1‖_2^2 + ‖w1Mode 1‖_2^2 = 5/7 + 5/7 = 10/7!
  have hdft_disj : ∀ r : ZMod (2 * 3 ^ 1),
      dftL (2 * 3 ^ 1) (w0Mode 1) r = 0 ∨ dftL (2 * 3 ^ 1) (w1Mode 1) r = 0 := by
    intro r
    have hcases : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
    have hw0_zero : r.val % 3 ≠ 1 → dftL (2 * 3 ^ 1) (w0Mode 1) r = 0 := by
      intro hne1
      change dftL (2 * 3 ^ 1) (shellOp 0 e0Mode) r = 0
      rw [dftL_shellOp, dftL_shellLift_eq]
      have hnum :
          ∑ s : ZMod (2 * 3 ^ 0),
            shellLift 0 e0Mode ((s.val : ℕ) : ZMod (2 * 3 ^ 1)) *
              eL (2 * 3 ^ 1) (-(r * ((s.val : ℕ) : ZMod (2 * 3 ^ 1)))) *
              (if (2 : ZMod 3) ^ s.val = (r.val : ZMod 3) then (3 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : s = 0
        · subst hs
          have hcond : (2 : ZMod 3) ^ (0 : ZMod (2 * 3 ^ 0)).val ≠ (r.val : ZMod 3) := by
            intro heq
            have hv := congrArg ZMod.val heq
            have h0v : ((2 : ZMod 3) ^ (0 : ZMod (2 * 3 ^ 0)).val).val = 1 := by decide
            rw [h0v, ZMod.val_natCast] at hv
            exact hne1 hv.symm
          simp only [hcond, ↓reduceIte, mul_zero]
        · unfold shellLift e0Mode
          have hp : projShell 0 ((s.val : ℕ) : ZMod (2 * 3 ^ 1)) = s := by
            rw [map_natCast, ZMod.natCast_zmod_val]
          rw [hp]; simp [hs]
      rw [hnum, zero_div]
    have hw1_zero : r.val % 3 ≠ 2 → dftL (2 * 3 ^ 1) (w1Mode 1) r = 0 := by
      intro hne2
      change dftL (2 * 3 ^ 1) (shellOp 0 e1Mode) r = 0
      rw [dftL_shellOp, dftL_shellLift_eq]
      have hnum :
          ∑ s : ZMod (2 * 3 ^ 0),
            shellLift 0 e1Mode ((s.val : ℕ) : ZMod (2 * 3 ^ 1)) *
              eL (2 * 3 ^ 1) (-(r * ((s.val : ℕ) : ZMod (2 * 3 ^ 1)))) *
              (if (2 : ZMod 3) ^ s.val = (r.val : ZMod 3) then (3 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : s = 1
        · subst hs
          have hcond : (2 : ZMod 3) ^ (1 : ZMod (2 * 3 ^ 0)).val ≠ (r.val : ZMod 3) := by
            intro heq
            have hv := congrArg ZMod.val heq
            have h1v : ((2 : ZMod 3) ^ (1 : ZMod (2 * 3 ^ 0)).val).val = 2 := by decide
            rw [h1v, ZMod.val_natCast] at hv
            exact hne2 hv.symm
          simp only [hcond, ↓reduceIte, mul_zero]
        · unfold shellLift e1Mode
          have hp : projShell 0 ((s.val : ℕ) : ZMod (2 * 3 ^ 1)) = s := by
            rw [map_natCast, ZMod.natCast_zmod_val]
          rw [hp]; simp [hs]
      rw [hnum, zero_div]
    rcases hcases with hr0 | hr1 | hr2
    · exact Or.inl (hw0_zero (by omega))
    · exact Or.inr (hw1_zero (by omega))
    · exact Or.inl (hw0_zero (by omega))
  have h1S : signedWalkShellEnergy 1 1 = 10 / 7 := by
    have hsum_eq : signedWalkShellEnergy 1 1 =
        ∑ t : ZMod (2 * 3 ^ 1), ‖w0Mode 1 t + w1Mode 1 t‖ ^ 2 := by
      unfold signedWalkShellEnergy
      rw [shellEnergyReal_eq_sum_dft3]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [show dft3 2 (fun x => (signedWalk 1 1 x : ℂ)) (twoPowMod 1 t) =
        signedWalkHat 1 1 (twoPowMod 1 t) from rfl, (signedWalkHat_eq_w0_add_sub_w1 1 t).1]
    rw [hsum_eq]
    have hpl_add := dftL_plancherel (2 * 3 ^ 1) (fun t => w0Mode 1 t + w1Mode 1 t)
    have hpl_0 := dftL_plancherel (2 * 3 ^ 1) (w0Mode 1)
    have hpl_1 := dftL_plancherel (2 * 3 ^ 1) (w1Mode 1)
    have hdft_add : ∀ r : ZMod (2 * 3 ^ 1),
        ‖dftL (2 * 3 ^ 1) (fun t => w0Mode 1 t + w1Mode 1 t) r‖ ^ 2 =
          ‖dftL (2 * 3 ^ 1) (w0Mode 1) r‖ ^ 2 + ‖dftL (2 * 3 ^ 1) (w1Mode 1) r‖ ^ 2 := by
      intro r
      have hlin :
          dftL (2 * 3 ^ 1) (fun t => w0Mode 1 t + w1Mode 1 t) r =
            dftL (2 * 3 ^ 1) (w0Mode 1) r + dftL (2 * 3 ^ 1) (w1Mode 1) r := by
        unfold dftL; simp_rw [add_mul]; exact Finset.sum_add_distrib
      rw [hlin]
      rcases hdft_disj r with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    simp_rw [hdft_add] at hpl_add
    rw [Finset.sum_add_distrib, hpl_0, hpl_1, (w1Mode_eq_antiHalfShift_w0Mode 1).2,
      w0Mode_zero_and_one_norm_sq.2] at hpl_add
    norm_num at hpl_add
    linarith
  have h1D : signedWalkShellEnergy (-1) 1 = 10 / 7 := by
    have hpar := (w0Mode_norm_sq_eq_parity_collision 1).1
    rw [w0Mode_zero_and_one_norm_sq.2, h1S] at hpar
    linarith
  exact ⟨h0S, h0D, h1S, h1D⟩

/-- **DIRECT ZERO-COMPLEX-NUMBER WALL-1 PARITY-COLLISION-TO-`L^q` CLOSURE CRITERION (`[IM1]`)**:
any uniform pure-real bound `∀ m, signedWalkShellEnergy 1 m + signedWalkShellEnergy (-1) m ≤ B`
(equivalently `∀ m, shellEnergyReal m (evenParityWalk m) + shellEnergyReal m (oddParityWalk m) ≤ B / 2`)
unconditionally yields `∀ n, shellL2 n ≤ (1/3) B` and uniform `L^q` moment bounds
`sup_n E[h_n^q] < ∞` for EVERY `q ∈ (1, 2)`! -/
theorem syrDens_lq_uniform_bound_of_parity_collision_bound {B : ℝ}
    (hbound : ∀ m : ℕ, signedWalkShellEnergy 1 m + signedWalkShellEnergy (-1) m ≤ B) :
    (∀ m : ℕ, ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 ≤ B / 4) ∧
    (∀ n : ℕ, shellL2 n ≤ (1 / 3 : ℝ) * B) ∧
    (∀ q : ℝ, 1 < q → q < 2 → ∀ n : ℕ,
      syrDensMoment n q ≤
        max 1 (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((3 / 8 : ℝ) * B) ^ (q / 2))) := by
  have hw0 : ∀ m : ℕ, ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 ≤ B / 4 := fun m => by
    rw [(w0Mode_norm_sq_eq_parity_collision m).1]
    linarith [hbound m]
  have hres := syrDens_lq_uniform_bound_of_w0Mode_bound hw0
  refine ⟨hw0, fun n => ?_, fun q hq1 hq2 n => ?_⟩
  · have h1 := hres.1 n
    linarith
  · have h2 := hres.2 q hq1 hq2 n
    have hmul : (3 / 2 : ℝ) * (B / 4) = (3 / 8 : ℝ) * B := by ring
    rwa [hmul] at h2

end ParityCollisionIdentity

/-!
## §3. Exact `x = -1` Fixed-Point `3`-Adic Spike & Unconditional `L^q` Blowup Above `q_crit = log 3 / log(3/2)` (`[IN1]`)
-/

section NegOneFixedPointSpikeAndLqBlowup

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

/-- Critical `L^q` blowup exponent `q_crit = log 3 / log(3 / 2) ≈ 2.709511` driven by the
exact `x = -1` fixed-point `3`-adic Syracuse spike (`[IN1]`). -/
noncomputable def qCrit : ℝ := Real.log 3 / Real.log (3 / 2)

private def fastPow12W5Aux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, cur, acc =>
      if e == 0 then acc
      else fastPow12W5Aux fuel (e / 2) (cur * cur) (if e % 2 == 1 then acc * cur else acc)

private def fastPow12W5 (b e : ℕ) : ℕ := fastPow12W5Aux 12 e b 1

private theorem fastPow12W5_eq (b e : ℕ) (he : e < 4096) : fastPow12W5 b e = b ^ e := by
  have haux : ∀ fuel e cur acc : ℕ, e < 2 ^ fuel →
      fastPow12W5Aux fuel e cur acc = acc * cur ^ e := by
    intro fuel
    induction fuel with
    | zero =>
        intro e cur acc hlt
        have he0 : e = 0 := by omega
        subst he0; simp [fastPow12W5Aux]
    | succ fuel ih =>
        intro e cur acc hlt
        unfold fastPow12W5Aux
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
  unfold fastPow12W5
  rw [haux 12 e b 1 he, one_mul]

private theorem neg_one_val_three_pow (n : ℕ) :
    ((-1 : ZMod (3 ^ n)).val) = 3 ^ n - 1 := by
  have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hcast : (((3 ^ n - 1 : ℕ) : ZMod (3 ^ n))) = (-1 : ZMod (3 ^ n)) := by
    apply eq_neg_of_add_eq_zero_left
    have hadd : ((3 ^ n - 1 : ℕ) : ZMod (3 ^ n)) + 1 = ((3 ^ n : ℕ) : ZMod (3 ^ n)) := by
      have : (3 ^ n - 1) + 1 = 3 ^ n := by omega
      rw [← this]; push_cast; rfl
    rw [hadd, ZMod.natCast_self]
  rw [← hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem two_mul_neg_one_three_pow_succ (n : ℕ) :
    ((2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1)))).val = 3 ^ (n + 1) - 2 ∧
    ((2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1)))).val % 3 = 1 ∧
    (((2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1)))).val / 3 : ℕ) = 3 ^ n - 1 ∧
    ((((2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1)))).val / 3 : ℕ) : ZMod (3 ^ n)) =
      (-1 : ZMod (3 ^ n)) := by
  have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
  have h3n_pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hge3 : 3 ≤ 3 ^ (n + 1) := by omega
  have hcast : (((3 ^ (n + 1) - 2 : ℕ) : ZMod (3 ^ (n + 1)))) =
      (2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1))) := by
    have hadd : ((3 ^ (n + 1) - 2 : ℕ) : ZMod (3 ^ (n + 1))) + 2 =
        ((3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 1))) := by
      have : (3 ^ (n + 1) - 2) + 2 = 3 ^ (n + 1) := by omega
      rw [← this]; push_cast; rfl
    rw [ZMod.natCast_self] at hadd
    linear_combination hadd
  have hval : ((2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1)))).val = 3 ^ (n + 1) - 2 := by
    rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
  have hdecomp : 3 ^ (n + 1) - 2 = 3 * (3 ^ n - 1) + 1 := by omega
  have hmod : ((2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1)))).val % 3 = 1 := by
    rw [hval, hdecomp]; omega
  have hdiv : ((2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1)))).val / 3 = 3 ^ n - 1 := by
    rw [hval, hdecomp]; omega
  have hz : ((((2 : ZMod (3 ^ (n + 1))) * (-1 : ZMod (3 ^ (n + 1)))).val / 3 : ℕ) : ZMod (3 ^ n)) =
      (-1 : ZMod (3 ^ n)) := by
    rw [hdiv, ← neg_one_val_three_pow n, ZMod.natCast_zmod_val]
  exact ⟨hval, hmod, hdiv, hz⟩

/-- **EXACT `x = -1` FIXED-POINT RECURRENCE & SPIKE LOWER BOUND ON `syrMeasure` AND `syrDens` (`[IN1]`)**:
for EVERY `n : ℕ`:
1. `syrMeasure (n + 1) (-1) = (1 / 2) · syrMeasure (n + 1) (-2) + (1 / 2) · syrMeasure n (-1)`,
2. `syrMeasure (n + 1) (-1) ≥ (2 / 3) · (1 / 2)^n`,
3. `syrDens n (-1) ≥ (3 / 2)^n`. -/
theorem syrMeasure_and_syrDens_neg_one_spike (n : ℕ) :
    syrMeasure (n + 1) (-1 : ZMod (3 ^ (n + 1))) =
      (1 / 2 : ℝ) * syrMeasure (n + 1) (2 * (-1 : ZMod (3 ^ (n + 1)))) +
      (1 / 2 : ℝ) * syrMeasure n (-1 : ZMod (3 ^ n)) ∧
    (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ n ≤ syrMeasure (n + 1) (-1 : ZMod (3 ^ (n + 1))) ∧
    (3 / 2 : ℝ) ^ n ≤ syrDens n (-1 : ZMod (3 ^ n)) := by
  have hrec : ∀ k : ℕ,
      syrMeasure (k + 1) (-1 : ZMod (3 ^ (k + 1))) =
        (1 / 2 : ℝ) * syrMeasure (k + 1) (2 * (-1 : ZMod (3 ^ (k + 1)))) +
        (1 / 2 : ℝ) * syrMeasure k (-1 : ZMod (3 ^ k)) := by
    intro k
    have h := syrMeasure_inv2_mul_eq k (2 * (-1 : ZMod (3 ^ (k + 1))))
    have hinv : inv2ModThreePow (k + 1) * (2 * (-1 : ZMod (3 ^ (k + 1)))) = (-1 : ZMod (3 ^ (k + 1))) := by
      rw [← mul_assoc, mul_comm (inv2ModThreePow (k + 1)) 2, two_mul_inv2ModThreePow, one_mul]
    have h2 := two_mul_neg_one_three_pow_succ k
    rw [hinv] at h
    simp only [h2.2.1, ↓reduceIte, h2.2.2.2] at h
    exact h
  have hmu : ∀ k : ℕ,
      (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ k ≤ syrMeasure (k + 1) (-1 : ZMod (3 ^ (k + 1))) := by
    intro k
    induction k with
    | zero =>
        have h2 : (-1 : ZMod (3 ^ 1)) = (2 : ZMod 3) := by decide
        rw [pow_zero, mul_one, h2, syrMeasure_one_eval.2.2]
    | succ k ih =>
        have hr := hrec (k + 1)
        calc (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
            = (1 / 2 : ℝ) * ((2 / 3 : ℝ) * (1 / 2 : ℝ) ^ k) := by rw [pow_succ']; ring
          _ ≤ (1 / 2 : ℝ) * syrMeasure (k + 1) (-1 : ZMod (3 ^ (k + 1))) := by linarith
          _ ≤ syrMeasure (k + 1 + 1) (-1 : ZMod (3 ^ (k + 1 + 1))) := by
              rw [hr]
              exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (syrMeasure_nonneg _ _))
  have hdens : (3 / 2 : ℝ) ^ n ≤ syrDens n (-1 : ZMod (3 ^ n)) := by
    unfold syrDens
    have harg : (3 : ZMod (3 ^ (n + 1))) * ((-1 : ZMod (3 ^ n)).val : ZMod (3 ^ (n + 1))) + 2 =
        (-1 : ZMod (3 ^ (n + 1))) := by
      rw [neg_one_val_three_pow n]
      have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have h3n_pos : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      have hnat : 3 * (3 ^ n - 1) + 2 = 3 ^ (n + 1) - 1 := by omega
      have hcast : ((3 * (3 ^ n - 1) + 2 : ℕ) : ZMod (3 ^ (n + 1))) =
          ((3 ^ (n + 1) - 1 : ℕ) : ZMod (3 ^ (n + 1))) := by rw [hnat]
      rw [← neg_one_val_three_pow (n + 1), ZMod.natCast_zmod_val] at hcast
      simpa [Nat.cast_add, Nat.cast_mul] using hcast
    rw [harg]
    have hle := mul_le_mul_of_nonneg_left (hmu n)
      (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * ((3 ^ n : ℕ) : ℝ))
    have heq :
        (3 / 2 : ℝ) * ((3 ^ n : ℕ) : ℝ) * ((2 / 3 : ℝ) * (1 / 2 : ℝ) ^ n) = (3 / 2 : ℝ) ^ n := by
      push_cast
      rw [div_pow, div_pow, one_pow]
      ring
    linarith
  exact ⟨hrec n, hmu n, hdens⟩

/-- **EXACT `x = -1` SPIKE LOWER BOUND ON `syrDensMoment n q` (`∀ q ≥ 0, ∀ n`)**:
`syrDensMoment n q ≥ ((3 / 2)^q / 3)^n`! -/
theorem syrDensMoment_ge_neg_one_spike {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    ((3 / 2 : ℝ) ^ q / 3) ^ n ≤ syrDensMoment n q := by
  unfold syrDensMoment
  have hsingle :
      (syrDens n (-1 : ZMod (3 ^ n))) ^ q ≤ ∑ i : ZMod (3 ^ n), (syrDens n i) ^ q :=
    Finset.single_le_sum (fun i _ => Real.rpow_nonneg (syrDens_nonneg n i) q)
      (Finset.mem_univ (-1 : ZMod (3 ^ n)))
  have hspike : ((3 / 2 : ℝ) ^ n) ^ q ≤ (syrDens n (-1 : ZMod (3 ^ n))) ^ q :=
    Real.rpow_le_rpow (by positivity) (syrMeasure_and_syrDens_neg_one_spike n).2.2 hq
  have hpow : (((3 ^ n : ℕ) : ℝ)⁻¹) * ((3 / 2 : ℝ) ^ n) ^ q = ((3 / 2 : ℝ) ^ q / 3) ^ n := by
    have hrp : ((3 / 2 : ℝ) ^ n) ^ q = ((3 / 2 : ℝ) ^ q) ^ n := by
      rw [← Real.rpow_natCast (3 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mul_comm (n : ℝ) q, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.rpow_natCast]
    rw [hrp, div_pow, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [← hpow]
  exact mul_le_mul_of_nonneg_left (le_trans hspike hsingle) (by positivity)

/-- **UNCONDITIONAL `L^q` MOMENT BLOWUP ABOVE `q_crit = log 3 / log(3 / 2)` (`[IN1]`)**:
for EVERY `q > qCrit`, `syrDensMoment n q → +∞` as `n → ∞`! -/
theorem syrDensMoment_tendsto_atTop_of_gt_qCrit {q : ℝ} (hq : qCrit < q) :
    Filter.Tendsto (fun n : ℕ => syrDensMoment n q) Filter.atTop Filter.atTop := by
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hqCrit_pos : 0 < qCrit := div_pos hlog3_pos hlog32_pos
  have hq_nn : 0 ≤ q := le_of_lt (lt_trans hqCrit_pos hq)
  have hlog_lt : Real.log 3 < q * Real.log (3 / 2 : ℝ) := by
    unfold qCrit at hq
    exact (div_lt_iff₀ hlog32_pos).mp hq
  have hrpow_gt : (3 : ℝ) < (3 / 2 : ℝ) ^ q := by
    have hlog_rpow : Real.log ((3 / 2 : ℝ) ^ q) = q * Real.log (3 / 2 : ℝ) :=
      Real.log_rpow (by norm_num) q
    rw [← hlog_rpow] at hlog_lt
    exact (Real.log_lt_log_iff (by norm_num) (Real.rpow_pos_of_pos (by norm_num) q)).mp hlog_lt
  have hbase_gt : (1 : ℝ) < (3 / 2 : ℝ) ^ q / 3 := by linarith
  exact Filter.tendsto_atTop_mono (fun n => syrDensMoment_ge_neg_one_spike hq_nn n)
    (tendsto_pow_atTop_atTop_of_one_lt hbase_gt)

private theorem qCrit_lo_nat : Nat.ble (fastPow12W5 3 1709 + 1) (fastPow12W5 2 2709) = true := by
  decide +kernel

private theorem qCrit_hi_nat : Nat.ble (fastPow12W5 2 271 + 1) (fastPow12W5 3 171) = true := by
  decide +kernel

/-- **RIGOROUS RATIONAL BRACKET ON `q_crit = log 3 / log(3 / 2)` (`[IN1]`)**:
`2709 / 1000 < qCrit < 271 / 100` (and hence `27 / 10 < qCrit < 271 / 100`). -/
theorem qCrit_bounds :
    (2709 / 1000 : ℝ) < qCrit ∧ qCrit < (271 / 100 : ℝ) := by
  have hlog32_pos : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hlog32_eq : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hloN : 3 ^ 1709 < 2 ^ 2709 := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp qCrit_lo_nat)
    rwa [fastPow12W5_eq 3 1709 (by decide), fastPow12W5_eq 2 2709 (by decide)] at h
  have hhiN : 2 ^ 271 < 3 ^ 171 := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp qCrit_hi_nat)
    rwa [fastPow12W5_eq 2 271 (by decide), fastPow12W5_eq 3 171 (by decide)] at h
  have hloR : (3 : ℝ) ^ 1709 < (2 : ℝ) ^ 2709 := by exact_mod_cast hloN
  have hhiR : (2 : ℝ) ^ 271 < (3 : ℝ) ^ 171 := by exact_mod_cast hhiN
  have hlog_lo : (1709 : ℝ) * Real.log 3 < (2709 : ℝ) * Real.log 2 := by
    have h := (Real.log_lt_log_iff (by positivity) (by positivity)).mpr hloR
    simpa [Real.log_pow] using h
  have hlog_hi : (271 : ℝ) * Real.log 2 < (171 : ℝ) * Real.log 3 := by
    have h := (Real.log_lt_log_iff (by positivity) (by positivity)).mpr hhiR
    simpa [Real.log_pow] using h
  unfold qCrit
  constructor
  · rw [lt_div_iff₀ hlog32_pos, hlog32_eq]; linarith
  · rw [div_lt_iff₀ hlog32_pos, hlog32_eq]; linarith

/-- **Exact `x = -1` Fixed-Point Spike for `signedWalk 1` (`[IN1]`)**:
1. `signedWalk 1 1 (-1) = 8 / 63` and `signedWalk (-1) 1 (-1) = -(8 / 63)`,
2. for EVERY `m ≥ 1`, `signedWalk 1 m (-1) ≥ (8 / 63) · (1 / 2)^(m - 1)` and
   `3^(m + 1) · signedWalk 1 m (-1) ≥ (8 / 7) · (3 / 2)^(m - 1)`. -/
theorem signedWalk_neg_one_spike :
    signedWalk 1 1 (-1 : ZMod (3 ^ 2)) = 8 / 63 ∧
    signedWalk (-1) 1 (-1 : ZMod (3 ^ 2)) = -(8 / 63 : ℝ) ∧
    (∀ m : ℕ, 1 ≤ m →
      (8 / 63 : ℝ) * (1 / 2 : ℝ) ^ (m - 1) ≤ signedWalk 1 m (-1 : ZMod (3 ^ (m + 1))) ∧
      (8 / 7 : ℝ) * (3 / 2 : ℝ) ^ (m - 1) ≤
        ((3 ^ (m + 1) : ℕ) : ℝ) * signedWalk 1 m (-1 : ZMod (3 ^ (m + 1)))) := by
  have heval : ∀ (σ : ℝ), σ ^ 2 = 1 →
      signedWalk σ 1 (-1 : ZMod (3 ^ 2)) = (8 / 63 : ℝ) * σ := by
    intro σ hσ
    have hpow6 : (σ / 2) ^ (2 * 3 ^ 1) = (1 / 64 : ℝ) := by
      rw [sigma_half_even_pow hσ 0]; norm_num
    unfold signedWalk
    rw [hpow6]
    have hr6 : Finset.range (2 * 3 ^ 1) = {0, 1, 2, 3, 4, 5} := by decide
    rw [hr6]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
      Finset.sum_singleton]
    have h0 : ((2 : ZMod 9) ^ 1 * (-1 : ZMod 9)).val % 3 = 1 := by decide
    have h0' : ((((2 : ZMod 9) ^ 1 * (-1 : ZMod 9)).val / 3 : ℕ) : ZMod 3) ≠ 0 := by decide
    have h1 : ((2 : ZMod 9) ^ 2 * (-1 : ZMod 9)).val % 3 ≠ 1 := by decide
    have h2 : ((2 : ZMod 9) ^ 3 * (-1 : ZMod 9)).val % 3 = 1 := by decide
    have h2' : ((((2 : ZMod 9) ^ 3 * (-1 : ZMod 9)).val / 3 : ℕ) : ZMod 3) = 0 := by decide
    have h3 : ((2 : ZMod 9) ^ 4 * (-1 : ZMod 9)).val % 3 ≠ 1 := by decide
    have h4 : ((2 : ZMod 9) ^ 5 * (-1 : ZMod 9)).val % 3 = 1 := by decide
    have h4' : ((((2 : ZMod 9) ^ 5 * (-1 : ZMod 9)).val / 3 : ℕ) : ZMod 3) ≠ 0 := by decide
    have h5 : ((2 : ZMod 9) ^ 6 * (-1 : ZMod 9)).val % 3 ≠ 1 := by decide
    simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, mul_zero, add_zero, zero_add]
    unfold signedWalk
    simp only [h0', h2', h4', ↓reduceIte, mul_zero, add_zero, zero_add, mul_one]
    have hσ3 : σ ^ 3 = σ := by calc σ ^ 3 = σ ^ 2 * σ := by ring
      _ = σ := by rw [hσ, one_mul]
    have hcub : (σ / 2) ^ (2 + 1) = σ / 8 := by
      calc (σ / 2) ^ (2 + 1) = σ ^ 3 / 8 := by ring
        _ = σ / 8 := by rw [hσ3]
    rw [hcub]
    ring
  have hbase1 : signedWalk 1 1 (-1 : ZMod (3 ^ 2)) = 8 / 63 := by
    rw [heval 1 (by norm_num)]; norm_num
  have hbasem1 : signedWalk (-1) 1 (-1 : ZMod (3 ^ 2)) = -(8 / 63 : ℝ) := by
    rw [heval (-1) (by norm_num)]; norm_num
  have hind : ∀ k : ℕ,
      (8 / 63 : ℝ) * (1 / 2 : ℝ) ^ k ≤ signedWalk 1 (k + 1) (-1 : ZMod (3 ^ (k + 2))) := by
    intro k
    induction k with
    | zero => rw [pow_zero, mul_one]; exact le_of_eq hbase1.symm
    | succ k ih =>
        have hst := signedWalk_step_eq (by norm_num : (1 : ℝ) ^ 2 = 1) (k + 1)
          (-1 : ZMod (3 ^ (k + 3)))
        have h2 := two_mul_neg_one_three_pow_succ (k + 2)
        simp only [h2.2.1, ↓reduceIte, h2.2.2.2] at hst
        calc (8 / 63 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
            = (1 / 2 : ℝ) * ((8 / 63 : ℝ) * (1 / 2 : ℝ) ^ k) := by rw [pow_succ']; ring
          _ ≤ (1 / 2 : ℝ) * signedWalk 1 (k + 1) (-1 : ZMod (3 ^ (k + 2))) := by linarith
          _ ≤ signedWalk 1 (k + 1 + 1) (-1 : ZMod (3 ^ (k + 1 + 1 + 1))) := by
              rw [hst]
              exact le_add_of_nonneg_left
                (mul_nonneg (by norm_num) (signedWalk_nonneg_and_parity_domination _ _).1)
  refine ⟨hbase1, hbasem1, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h1 := hind k
  have hksub : k + 1 - 1 = k := by omega
  rw [hksub]
  refine ⟨h1, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((3 ^ (k + 1 + 1) : ℕ) : ℝ))
  have heq :
      ((3 ^ (k + 1 + 1) : ℕ) : ℝ) * ((8 / 63 : ℝ) * (1 / 2 : ℝ) ^ k) =
        (8 / 7 : ℝ) * (3 / 2 : ℝ) ^ k := by
    have h3p : 3 ^ (k + 1 + 1) = 9 * 3 ^ k := by rw [pow_succ, pow_succ]; ring
    rw [h3p]
    push_cast
    rw [div_pow, div_pow, one_pow]
    ring
  linarith

end NegOneFixedPointSpikeAndLqBlowup

/-!
## §4. Historic `50`-Point DOUBLE-CENTURY `{4, 8, ..., 200}` `4ℤ` Witness Ladder (`[IM4B]` + `[IN4B]`)
-/

section FiftyPointDoubleCenturyLadder200

open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder

private def chunksLen18 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen18 rest

private def chunksLast18 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast18 mid oNext rest

private def trajCheckLoop18 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o, _ => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o, p3o =>
      let odd := Nat.beq (cur % 2) 1
      let cur' := if odd then (Nat.add (Nat.mul 3 cur) 1) / 2 else cur / 2
      let o' := if odd then Nat.add o 1 else o
      let p2' := Nat.mul 2 p2t
      let p3' := if odd then Nat.mul 3 p3o else p3o
      let survHere := Nat.ble p2' p3'
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop18 rem (Nat.add t 1) r0 p2' cur' o' p3'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private def trajCheckChunks18 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop18 k t r0 (fastPow12W5 2 t) cur o (fastPow12W5 3 o)
      res.1 && res.2.1 && Nat.beq res.2.2.1 mid && Nat.beq res.2.2.2 oNext &&
        trajCheckChunks18 r0 (Nat.add t k) mid oNext rest

private theorem trajCheckLoop18_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop18 rem t r₀ (2 ^ t) cur o (3 ^ o)
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop18, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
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
        simp only [trajCheckLoop18, hbo, ↓reduceIte, hstep, hpow, hpow3, hadd1, haddo]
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
        simp only [trajCheckLoop18, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow, hadd1]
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

private theorem trajCheckChunks18_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen18 chunks < 4096 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks18 r₀ t cur o chunks = true →
      let K := t + chunksLen18 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast18 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast18 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen18, chunksLast18] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen18] at hlt
      dsimp only [trajCheckChunks18] at hchk
      have ho_lt : o < 4096 := by have := compOddCount_le t r₀; omega
      rw [fastPow12W5_eq 2 t (by omega), fastPow12W5_eq 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid_b⟩, hoNext_b⟩, hrest⟩
      have hmid := Nat.eq_of_beq_eq_true hmid_b
      have hoNext := Nat.eq_of_beq_eq_true hoNext_b
      have s := trajCheckLoop18_sound k t r₀ cur o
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
      have hlen_eq : t + (k + chunksLen18 rest) = t + k + chunksLen18 rest := by omega
      simpa only [chunksLen18, chunksLast18, hlen_eq] using hrec

private theorem trajCheckChunks18_sound {r₀ K endVal oEnd : ℕ} {chunks : List (ℕ × ℕ × ℕ)}
    (hK : chunksLen18 chunks = K) (hKlt : K < 4096)
    (hEnd : chunksLast18 r₀ 0 chunks = (endVal, oEnd))
    (hchk : trajCheckChunks18 r₀ 0 r₀ 0 chunks = true) :
    IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
      compIter K r₀ = endVal ∧ compOddCount K r₀ = oEnd := by
  have h := trajCheckChunks18_aux r₀ chunks 0 r₀ 0 (by omega) rfl rfl
    (fun j hj1 hj0 => by omega)
    (fun j hj0 => by
      have hj : j = 0 := Nat.le_zero.mp hj0
      rw [hj, compIter_zero])
    hchk
  rw [Nat.zero_add, hK, hEnd] at h
  exact h

private theorem witness_pair_from_chunks18 {d K oEnd oLo r₁ endVal : ℕ}
    {ca cb : List (ℕ × ℕ × ℕ)}
    (hrpos : 0 < r₁) (hKlt : K < 4096) (hoLolt : oLo < 4096)
    (hca_len : chunksLen18 ca = K) (hcb_len : chunksLen18 cb = K)
    (hca_last : chunksLast18 r₁ 0 ca = (endVal, oEnd))
    (hcb_last : chunksLast18 (r₁ + d) 0 cb = (endVal, oEnd))
    (hchkA : trajCheckChunks18 r₁ 0 r₁ 0 ca = true)
    (hchkB : trajCheckChunks18 (r₁ + d) 0 (r₁ + d) 0 cb = true)
    (hchkR : Nat.ble (r₁ + d + 1) (fastPow12W5 2 K) = true)
    (hchkO : Nat.ble (fastPow12W5 3 oLo + 1) (fastPow12W5 2 K) = true) :
    0 < r₁ ∧ r₁ + d < 2 ^ K ∧
    IsCoeffSurv K r₁ ∧ IsCoeffSurv K (r₁ + d) ∧
    (∀ t ≤ K, r₁ ≤ compIter t r₁ ∧ r₁ + d ≤ compIter t (r₁ + d)) ∧
    compOddCount K r₁ = oEnd ∧ compOddCount K (r₁ + d) = oEnd ∧
    3 ^ oLo < 2 ^ K ∧
    compIter K r₁ = endVal ∧ compIter K (r₁ + d) = endVal ∧
    ∀ q : ℕ, compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + (r₁ + d)) := by
  have ⟨hsA, hndA, hendA, hoA⟩ := trajCheckChunks18_sound hca_len hKlt hca_last hchkA
  have ⟨hsB, hndB, hendB, hoB⟩ := trajCheckChunks18_sound hcb_len hKlt hcb_last hchkB
  have hR : r₁ + d < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkR)
    rwa [fastPow12W5_eq 2 K hKlt] at h
  have hO : 3 ^ oLo < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkO)
    rwa [fastPow12W5_eq 3 oLo hoLolt, fastPow12W5_eq 2 K hKlt] at h
  refine ⟨hrpos, hR, hsA, hsB, fun t ht => ⟨hndA t ht, hndB t ht⟩, hoA, hoB, hO, hendA, hendB, ?_⟩
  intro q
  rw [add_comm (2 ^ K * q) r₁, add_comm (2 ^ K * q) (r₁ + d)]
  change _root_.compStep^[K] (r₁ + 2 ^ K * q) = _root_.compStep^[K] ((r₁ + d) + 2 ^ K * q)
  rw [compIter_add_pow_two, compIter_add_pow_two, hoA, hoB]
  change compIter K r₁ + 3 ^ oEnd * q = compIter K (r₁ + d) + 3 ^ oEnd * q
  rw [hendA, hendB]

def w196R1 : ℕ := 143652955407109767977628000388920155617774290766471967248693736620971410859041712328341809599811675253784041054780431849369913793638576558995134093559337749786569602550400645436027183360785537716779153757833803457068776534743630480730082790391369413881958792113753242157537718692190230692544143978757769278171391596191986823427597977779086354647493047062018932549952897354957786128187860679722019472219
def w196End : ℕ := 312959459118777100564187742712113013974517815342000402013501477084502813622550965319044204783323791386342013646934189651569784710617756362747955112258783146549585208826514299210513628896613396721241448803863350696139948854652777710581394028154705856299662907714751363507629754694836081731868203107583280507050984974264991746239870242115238946583041448029587410709566047316312237583182200441743475863426
private def w196ChunksA : List (ℕ × ℕ × ℕ) := [(80, 255916862572161378389855774333679692796373464340904363007082609651669335681343472465399181241541670780674057905200790425375980417649019807895344228456420176355783117418721201926438005674883232098373651368560934118557579127322651848062555943452038646800322404750801906886540914346386014787001945951067847589459527958835024384148819418007478069720149049670559353228706619395313344096659189808322648894113, 51), (80, 151971442479020259386109889813407615196869186972733039241532958890763240501336987521914409196308603137546974865872983992605159622017962238072954544088698012037271615798527347166864971722884719067582258659956151066328389004431187079646625059820511960389232730217209076418229445040905056209851870806348011222136802020183168107618969595769222573460007748977213050578369953512689399140471892470379224914939, 101), (80, 270736196478361377875999794002235077056668454337076751050831059758634345157720031231915819418669799146537612569379203683151123338796873269949639552062183055467073215805860945756986405944008739706152818264705605976806088871449752092534222840567945995808475670000448321558755697707328289059442283007214111569094081061382256602631777832461388257887234659709561150536233675499327268628498194625423969575585, 152), (80, 160771626756320214196438814566591337657839179043856523011652266414197802857143643808667907191773694409346187280762853316515962882447659701517881321265979205059325821683453154293113196518562424743954391585700573260931053513857858752121894110815768945595710970579386555710530883995282324198461383603859841941097407498529655032018113606769485634465827879617090469366793899010354060720423688724551474489211, 202), (80, 286413671013577272414883093190599100099017770150018894266995954682293028197026710165363021912232624466546179847356768135071206964040450639823931253623842174967611248296177386826209862702168212587580911127751964768696552931681703043893604017608437549408820415988127038627166609898447909127717002741938702600861107312470334540457054423177390245172809158435724079604341262687365273322663119450661852766881, 253), (80, 170081401796536882190994119406727638396832823777989126996563436304803307016612059820213436786805214072713635173243525083942870361232781032643250080231986763156501991709109538989318331800313727286130405247486479259062524205073541025731555978716230553680712866310185628955036841934106838624504779357177588696222175071233259653329318013809346614796042103168348228232818215489138525355515261332975678531451, 303), (80, 302998978380159648384282921351558740695722867647059708828015127589648937363066870668428608303539863784105843092276902785732620259607002169958283068685700796139231788327385360703484588688204344439478698675680133377980330954577838626288465379333900089837993172905934391577459818888227486520141157801928753046592558010286340047945597169670896615329255577301578079335916547488936751200983275523662392807158, 354), (80, 179930276384653310660912486392060515683814180961758965024993118467236931529263596794185192361097986678642778744499520631096588081027204066778662234637788206247025952335289147843748260621351164772302574153200610395473824852601278977640376648402472041904308677410516783465916925088101415602664276186887975140615345527400228643995446630192648295390405360264634838325523088438568145648869810256365439840363, 404), (80, 320544688298305186224527783399754756864696570333945287181077738405943974731158003912929077532312442393002700634149792105750129500898118187155717949746459362169822781860727697568132243008122811161781860053628306210642092868373676334062010607542998613851508113621844500155406137730328127782897276808157571686327102423284200782200040739545356304997392905193006662797385790727190241335609263783595488333558, 455), (80, 190349468065807836514521935516798779416315723251339377025657572463699961118023457186416050996256591497163830904099496022358266132697097593002900065785848319013152456968171246025067388315635095017869954919927367625983267567653633745082491017756090835133015627970928747433437866772350272372391939601753426446108199556913404996983928862735267711968863464589090074063422271414165803293701377000191687978091, 505), (80, 339106414633989473162909500192910119618430772651985870663442334302191657486421150182053360170171273164153294107455226255835973953199769917371645864604370776338832455012262712099666953613620428720220058025669159410905951557576601080589201731108090869973365450010594842423276142450870986046882103375829234363680440805882144765367143076469651928384249255341722000403982033804165155742446722331482994265846, 556), (80, 201372002094175579800312659229510374658866372068224269606778383158728713701441939929269977909940178907620278301639066262364235205798867842133754101132807621905776729545057746854783909299207950429298920869082675956766379814802293818717963528429461560737185754074481115857012917745217795238621187474084475121950437070935253879836390781136478525470499697299518594874021749287057535437606079807738911510521, 606), (80, 358742991675794967406845221949077644160954874188240475758854587126344215640044281197030058035965489550865143375137395247295330707891060936068873403735379101962509479134923062897832289208883747573049155026620551309070619554538014824603667343769148871666267222813003128920200315848150036838727867416351143634127530432024624148035790455058982372114292895401998637823162327459011608933989745535954998384854, 657), (80, 213032816111665861665364670601884851788984395029450837712735615361315448906266274128598212391439435544618631857115284806482747634126897058673733131159091868430704273372745747614391664511293515284273323206617363638488829983681719209373410397684408822851188436640910276327399658343825419857782492940446495273063451441141724213589379052453764343939251097174434459739152427261641526390414978474000448633337, 707), (80, 379516660619371031875072147642225667627054504171744180201935322526655772975804440836049757625414814616558182708496244149869103263080189250419953709268576224041508554745947566371563379495048761122138275030569411569584761815680909219176132389932464375222467381667476689460807493471186009754084838002576547906115973498985015941613173416677554372508256714009790245210104556891628108736457768704515727022294, 758), (80, 225368870888231015605170747636729103994763428100863521351127285717421596546517705009997988399959126447922245164038690892914349142501245852084404795180942508892337961358826386389048277574387444784891167613358924109793431067224840668861559156188333172817998046060775170692607079736034867619629174026093831015952181170335715264804255443329185875947172556867674815338536823057465543394539191356364974557689, 808), (55, w196End, 843)]
private def w196ChunksB : List (ℕ × ℕ × ℕ) := [(80, 1679070535335950803615843735403272464437006299540673525689469001924602511405294522845484028125754901992002493916022385980891807520195218959601353482902572777070293033384229805839359755232908885797429526629128288751856276654363918775138429544988825561656915297570011311082594939026638643017519767384956148034443962937916594984400404201547063615433897914888539916533544129852650850618180944332404899396449189, 59), (80, 8973761706943667296490402883591906269759928621552913234173279689540678588363447776181523948632826706669011318854933831779342070520538652195969892873893528912788851641287241322856209715264619776221664791611750764315625042322657165866053563157341410749023803486595978753420030500220402664135543119244043714655956022489795893586792535660576823740239997569355453423602167384970796329845724778483422852013102846, 111), (80, 5328900555283587000733303945345993021706405186716681690933507749229199815739403374737799073617677656601299828203090866095463560677538856572418755303239949080758402106706760995334763428195924023636205921904200442441474247256745470437351108170898881035498226612618824313240988397973342713557002456430995358014478797531186956709601283076337505079994439807063292126004687434853258628414729964812219993162246895, 161), (80, 1054822643148216925342835062371405766373082853706742647479450519943551784545719447028670139085227209019720334749085080609661232471739095301658819348826089564394236716065136145317115682358288068745084763193781461164968642104421411272671747261062260052053459677971355192016793129893047329066105137824924422975540090597853066665070843374014595247730296718167730569515534771406932992386699821721782224124815483, 210), (80, 626386698506693494771349324807840231916551863318091321761920152890174852666897415131648928922052749708336495326169251911400729630356465549294937651675342836654165800023739944988920969729641880929039452636393546949139361261587884556995311986509652920557090249766033833477613375847905577262317084996619942588083241692372621639979578023488952466192933629498928562094694341497267852756664242238597472001770171, 260), (80, 3347712231561235452165337252282620106564860470422159986673358116787443492007975173441261076274687028593222481114952304227247517320144829065517091329206195459209428702810403055926752724825575094172904766486276371256127663928462508009474216329071565988097471347583383734721990159789024904646127572087326478307741071927084249756480966465809369419030496716662598176306560935472713594572606888816960280537492438, 312), (80, 1987976297152227453049280246987576897704637734632358749620607252115686678039081738455560099079525046287518436528428759177191721523281541237096295213646882923469499763215975351575562386383308703867419742011137355092928951392985199227078621353809718489427073207435835543139713871725660539058646136338454548738693773105488677054571063030210752693175245842675653778522948468074914024629651270710748959209343002, 362), (80, 393507514453236790415415607739436347800501613763366856509659950087847169254499486188883015693721296866191757114220451620208238133206495294044934307152842807062245757757277366334277445978894997357025729673049734934901254952638997124099503730056206355644723077496800205439960315167677795923026772020724001632525760668424300044418041780231321822018816522898756391417918994415148534534078275030671216931154151, 411), (80, 701031233308393442273042262295263653263091399320338343065017013893799472737042554557575892563167311513496906286885595335275533218464184475309555156095506625065402423929411474581505215458764588010816927937285105682674257103133230142593617198696537968493248244490973921839873223216227615461196344379440609277997372999722547110671489097385694239029298283657105571537882724320365057800977459894723332985931900, 462), (80, 46254920739991304273028830330582103398164720750075468617234790108679090551679700096299100392090351733810810909696177533433058670245394715099704715985961141520196047043265612784091375360699328089342399045542350333113934018939833000055045317314730072937322797596935685626325401625681116186491241323226082626404292492329957414267094713644670054008433821895148887997411611953642290200369434611046580178701384, 510), (80, 2224877186413604933421849230765683294816524299369679297422845155356679464768409166344452096076493723230009762639013739464539825106943690427875368517669276663559079737335455654085914882658963632833363800706415354894953948169260079689745752557800184197895250717519512761139114770620164539453593480248815606660107372127392751805573825724717386302129059364297038044650526123789127586826192945216859925379245682, 564), (80, 146800189526653997674427928578313063126313585237735492543341441322713232288351174208437813896346390423655182881894879305263527465027374656915506739725816756369311235838347097457137469879122595862958913313561270772482690884990872193845395412225077477777408414720296733459762417036263772728954845668607582363901868624711800078400728879448492845067994279331349055663161855230264943334014832179841666491226184, 612), (80, 87174546977218177079863388933625867531112034427742435609401664671701644400530760330878304102739613960860229840158387045092765362017527807464736237107697121776889803429786304284173246277758750660250944671468793968104160551752737602378691164535903175814902935143559760327608676751100458951810871782173327903092989894981983667972697080579332716423773173582685668991028445572539820970959508165237064607545867, 662), (80, 155300922945404413154050844868774056954169623976469660692584263598398962252668113839748096833359348512026982623837042623925923025278507955773151452614977972085983415288731650010891523428732972642235252617624058092458357058103973303633216179911934031858516370311223591442674350932648731076323437353585495054063256100592316951706657329238794206731714049840162721149842119473736672738612519307546327053736865, 713), (80, 830002936774564446710782786893547535100368200623604522101632550365796175498084312108440819926782199566412745583481285955763728836356373890668438762170376201978779209229387327654609110955671640574116407491855303102681874090894148462338201536782299588611536163706771519850785988221483803332183540711634910270675634042280229864308010262273811412675557433539411266274498665921990673806633140156775894997870692, 765), (80, 54764635625840136792056491675725172270727513028509835688323930429333447960803802317429511181190067726845105574861401886978186841627802742056510365228969029660838124610194811892538731450576149082728553730046218558679803749335636282533358874953764960994773525192768366478303520375856472831569889288340800936876380024391578809347434072728992167855162931318844980127264448002964127044873023499596688817521531, 813), (55, w196End, 843)]

def w200R1 : ℕ := 77295305601304555471046675583317698163970261487516876544635966178955064127217333821181936562392857266279900276931669336963202274203159008769413262039049573244699150107645427293000485796208743583369211312298623266588826855885784903382869877939742954395948589713982237928098556860710961386721501975983216507118511015820576506405809482726269151314449837573714959590112165783237406192295151630667289988442954719
def w200End : ℕ := 170691452822663272204879356664636285042306160861603332621584413953172296641028607467365777599759202187257045914257616573077685611760433271191344933521744088971857734275389445667228145322754042699186304959595719750440556308092311588924786091352399350602628160890400598720267638582039801787936119327060217761003919369603752078179558997034125632010397110377326590331640949712282134058156438216736224883016291943
private def w200ChunksA : List (ℕ × ℕ × ℕ) := [(80, 137701114780289793898762832019556707533788619543349385984683694493865373543868711129178833790737990770303069849847787149789121871933258167590519932260279658988135393026810318197823325821061759018493919530038150474218932929278689228805731060662850842421463142128945708155410605304351114308331071574327383865848914768280722409561398424602265484396061929644853888079895119250508123505961126518632252446218545825, 51), (80, 81771231617178223612978848213335312485016685511225483481791539814478272747392309008443914208139961107477291943116502649735182085800855911103776597520210108672450054262111790807688891591096766415126121459272491484191718206787123788176663835810845562796315048707062772795349573489275344453638556795740434035554217260646858375040760169126807910580886097100592320275310222860213662804313192955904681102506372827, 101), (80, 145674949636950259252496634449719830390612000067026170597171972153712173074127155930368823495701984730908485606843963173033753116048676933223354259413412312315186277578884303300636908834686069839184785777200356682941636472664892755540500999436227796971983749999187898300836454904407457242676498971196716285513564942802307156574998428436759578832027034284534032537275319440020750237272947394656133987453330081, 152), (80, 86506344313843494767257685654164280741673095417624138446170310179893969258230819088781263056157688670167368159161544131528610217731095223646162492778361832229788501880261077207464827325467774265427035475952398767152293209556621899422585987254269963541722793107587892873812957507819793043398043711549581078337571359834829566170279951056321437465097273426125973544210949561992016798739029210363494183666751271, 202), (80, 154110523982232456552730381501425583599742291265221159692135332936647969769426305952292428257026492280829984648561783666678326626549864667207299853298247084720264024785802693709060991360561118889893166581542057849756376232144918842982652872718918412496633166233481572426487374240581970767482953379930264456020701003222375097568574472464631819962954192265577645417309385943424406093486305207999129034626130593, 253), (80, 91515652370009875196685413012908915188749284080392839786017535563077451101982335373062118986835677352655034102967993316986999490521658081205505608808868929491795993165498489642519847802446125634167696012128034383309505364794998256798148326956052783429023975213879317930490883166454802687987386028289614564718815566381349677224743153169286045963407805767038681385229205903058242978184135224592877815911032699, 303), (80, 163034575685578787390291231166047079035474379245250481431167198231590016251122823166372776363316345850055072052463098008889862598546116150588619698453080892425520863481848569653004090826439590166489866038587021151870842212502843516490734066907170164846112156300913096958447592777439771146975832567327479834961969940308376546780273805114888898163774324247788956170875582968097811905969860032084142913778306806, 354), (80, 96815033569372965358615940749289876751538193193522768729823439634329454176583740278479893001575990548571945204152697318658143482137003177606565014473908559516696204569563032718808661263783947166489756460654917341008765881222919158608995438373643106174092069733091542799128130639659400046123664958180480040338059363231320566411152290039800664723325951307266861871883540790003248695074895911285023316882287723, 404), (80, 172475390921655564120894046683906145108658025266218665930118865794204595992758201874611619837575310336773196079365278297754794587542918161751499938441065353147311846659348945313371016591282454870738854950943711091993569960926047640320161651749605695764875124453648472757051737911179815706567550517150821568699358792461684397787942699584080194098973346127369768292204629575698561481985912155534522279051153142, 455), (80, 102421285127727956935665374604660516809079576819903867571384613302021401277129729347996280708044187158003081557890198883999368122999405606810224485201289631596875638611648507193128598452080181400837204185013082177649280695628423221758276196165809318464060447278730228386756793963477521306262133920142155211145847724688303444890255464270671578776538065339179368502123465809108605442001015004987917396886219883, 505), (80, 182462893827798288124503589798228217927086818969679616871472168972742772704319596933709734243939624696999171142623314256185517527543153369011384712156481046915668636588774314904406226820334390456465711814402168908350835989772014749740235725886197457241081657697598618704294958885688193534068363523584135523920924812706156868781163393240639978167814581624625453488230289844427083492592858563980657091473592054, 556), (80, 108352176934366666917147810853458206657430377008033337812655702592558031460643314640386165907230676213631714497806728824668598475800227170018235075246066371943407733578869097706812152878286741137412348870935059780621391180103677829839083557921795591999084582175581944178358989545172399279227214089846901172127095262963238039811049200195055058389619872176759663290591409546959869251568935438714659027766071289, 606), (80, 193028741353235247794347721084878852810481855401491177840082755623352276126259033029870157612671033844377441466514132954541799247963926089167437972948670128244105968944842359441006567480353024546648719428748213467837990485435035642583221852502036981412522585933819138207261544071187810365104309646327516540840715202032538169331164434829919344491253286503030161826283320885439861434096654046212107059065379030, 657), (80, 114626507876515026109897011786858474644365781200097221193766706687906573630077756293680998527193388941836876995651248350228833608803307623856642650837612759332205189119041866475953254877209019982426426250485106620827826844079592779446393928627532510993618749680369093228423632580536370700879715161852982819540253588049249975098577673054622805010014703140869543055861630032065164507449314686635927710772070905, 707), (80, 204206423600728853735737390977390033873687694937044802083776802425396644109999323666010942634252070566854916693668855964048936443681522927306003356634462885279000597210041987826600756779133118178263193652887539973937967518096021756936396521709202307184705248729690595626591884418562654968632974226247223360482957818862189731561474208973062743396553828389931735724022782517415073013763356728058580212143216854, 758), (80, 121264165425340117353033084966744907124262196770791862207584746676901951702298292095198141107249910185822649248030592011932248039874125107042167079624782781412650521142735623049245357955024883144965149776511455709553452727689451342784022331396806064504314212005204589829407165570754213802689944253642717164336007721109067785935257929900725877453853943593698081098337657156799622968667608964657252282577233515, 808), (74, w200End, 855)]
private def w200ChunksB : List (ℕ × ℕ × ℕ) := [(80, 903457014073481337769782940880311558129187132823915321445509719574250715821322613718542328501031957443958441284851331489766428601754106837561401275559694842621156313648902497695918840711986200920338606036580305261350418948997480030194401489008964377127219675508012791207648981401847660976960160599161965543834729794689819729132335063815463843122562320399886359692191877402583798322610951088746208299639881392871, 59), (80, 4828509455762756926122788008149236866927750262752353574116308634505127527460768454639604690076456563435426611949086364964212766984454740694766904306970886706999503254123439135403221359562672960046782346048581349650036768392572872568043822840794619637559607311103349670792596964968219814642903140231676889365440975023936340187781847226768880311890743147692875919936793349672756574931889730853215514421898820258166, 111), (80, 318591114856010216985210139541537269064268444146586235096015103100168522513116090019716616985100240606496858022167747459424818064798456452959475765337132727033312389065019971318492919621458434738297126494737180065593358965718120456367075685767030191977728461248223933583929326875939108989733503250007218516418166529908645751429521562991193198905643123980275929159021123615325380768915935952112965030560433576159, 159), (80, 567568125043127169167977675576971845946117179035031972345323405090284332303252404041493866911450595364968102492258891046959211638533715762342472115118831981259642360836392927558176732082394066955466779757723688311286195747900996282111586662375265230797243245578884165145086814208805662157734564791476801454972805691876316783643206758880524951208503210948812512423568040076229622216526770649194885339037556228619, 210), (80, 337039715949142382480821344343617751332636390997038676246699973132449109885735331117663540598116938618175176426404620879025500332264554027182364779163266374283217422206550491141716388105547167012196355313832480517417194819700937509603061832636274568130136734552624198896727887464152770068485219041907488365317273094047334338382472371280149790258980818484818310527655627058269176126454549489894095198727348231022, 260), (80, 200144731733211597055150998259231797517794684283819140612020350276450385560035367460886854224209626370256559583191001384250567885770866223596440766464996348798557837052945196848190907143949676761924751178524011196297888232806661187617550391052887437359275433792754068313983561485036653478628413243869387053040049643676011744090513275981228582521972871212513596189496273309988377393288703736184623783397428853455, 310), (80, 118852205674786936007522307520048320616860822469787600963320887510829121847068538088285753968857616124690147526245598448480709834340118673779103760172295970578204709478267607277039982212474461231371112342129938419713843972914572923521745134775327050172815761943365647682708295134753593166145381941581732799687276086484806502602819603928754006761391482376638149048568299983743304879452027963389340184144385845464, 360), (80, 5716830917237904231460912685304817932301578769884325970727344286967519939673093279703959201850060665902624792360012623969444714476707900634490057539669826530901394183628127519012932638965178296234053629245212214069226616520332153396702571640525251776473962625669322510745716986141247913323556292115599165901922067339446248126012131574560189451247674098742800926672851200108901832195477528665469341838582215713337, 414), (80, 30553498075598518217324017687913921887563443201834838013522766718845961566329137187481824619366953500228361365871320954612368596799465323599792959595019404113986851700163687615427735476095913032986775937994825588813384937868166561339795676122487400187660333671590466003493444215751770812971321871461716588430385312008210006014940685403221054144050831346425172343659173515446273070849358380616474018167074663368890, 466), (80, 18143623396521624387282314115091796571178019794915510428668070092613185172039700164809497138587903622478771888735575061703836064884975705029610836879952854368491728753137698103741151829990647894614108209762512468524037127388488288464813353322184623337952916054085223768028805780248152466840418237551422369188853486885358890351974084729156658165527388660639607592045665597686162128234153805088594603106203213232831, 516), (80, 133015449600464952042763116962908370868846291028896440699303211181129481301448986164674396263831986404112395762972396092759242277578958806009299455162074683201522436073216475565312139352023770642763503912699181134187759436543798752560631844171037946328748528461549393035431025027666693086335837008692834796938354188462788357341468113672426544084336830004351955592919881296587343866100193893141899019684248730109, 562), (80, 2132695898599139104930220361028617881638202110649120188166502194129319733239842362066720903552021399912913036460329843455952023799175871387468920986068324398962094420032880450163183605103317925807687262826614781661970842597980690724722681670574702637317981830961979407262639991217628335013029254930456555770977616060905414337600881407439268714282887944055160452548710714112811106478631356240220633643519582826841, 615), (80, 1266461572018576460778715398037890153289571453289183617808782959644814283664385515708978104096734653052960393461799226314748744865891319071027560540516224711409579262247110720292444089238596194050562248172017028562485055574939268850988518574265864635047560686311787365777842990651063223805449375589554836024455932440535482928981769856919100819207112812746380891742244868329370930869108147197197634414527952592549, 665), (80, 60917225972403021990869777841019854623476395126760867328436572368927757396542152882470123538290181812638731747445895074493961561896038606929998027003791762432266457910612728561847073725198838788480682392984055547679361125844502866301771035823744505174959741948885031274406683722232829381646216705330311042599291907086481456016363217145821798117327223851886850831150160525870743091003371246380484058540420161653817, 719), (80, 148866482804931334373352558022517334693918329609105660719073288968114153556189506952521977180369759443237234269684595997791674667443830214006076446986523443368391435366120609125591951691988043151953868172955016641000778320691999860806633064326008481937650126323944444211785483741132175472133438210934225829792076249950536314308314698341362739936087740896260235342812608455195588227033487054754704974652405130749, 764), (80, 795614189355656509953250070466813335642284273013165407943963522947153705118779094436595003804666660729182401716328714190287479389614134827303658209418199828848400069217488422826098793542918258314116347683691660910380203346370490260005970516294444589212805544966147313870740413309718396759448724248149867315208546658196593743521227278078662481974735723918253110086193368605762326297428182417116232225989229205368, 816), (74, w200End, 855)]

private theorem w196_chkA : trajCheckChunks18 w196R1 0 w196R1 0 w196ChunksA = true := by decide +kernel
private theorem w196_chkB : trajCheckChunks18 (w196R1 + 196) 0 (w196R1 + 196) 0 w196ChunksB = true := by decide +kernel
private theorem w196_chkR : Nat.ble (w196R1 + 196 + 1) (fastPow12W5 2 1335) = true := by decide +kernel
private theorem w196_chkO : Nat.ble (fastPow12W5 3 842 + 1) (fastPow12W5 2 1335) = true := by decide +kernel

/-- Explicit `d = +196` non-dropping `S_{1335}` collision witness (`o = 843 = MIN_O[1335]` tight!). -/
theorem witness_d196_s1335 :
    0 < w196R1 ∧ w196R1 + 196 < 2 ^ 1335 ∧
    IsCoeffSurv 1335 w196R1 ∧ IsCoeffSurv 1335 (w196R1 + 196) ∧
    (∀ t ≤ 1335, w196R1 ≤ compIter t w196R1 ∧ w196R1 + 196 ≤ compIter t (w196R1 + 196)) ∧
    compOddCount 1335 w196R1 = 843 ∧ compOddCount 1335 (w196R1 + 196) = 843 ∧
    3 ^ 842 < 2 ^ 1335 ∧
    compIter 1335 w196R1 = w196End ∧ compIter 1335 (w196R1 + 196) = w196End ∧
    ∀ q : ℕ, compIter 1335 (2 ^ 1335 * q + w196R1) = compIter 1335 (2 ^ 1335 * q + (w196R1 + 196)) :=
  witness_pair_from_chunks18 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w196_chkA w196_chkB w196_chkR w196_chkO

private theorem w200_chkA : trajCheckChunks18 w200R1 0 w200R1 0 w200ChunksA = true := by decide +kernel
private theorem w200_chkB : trajCheckChunks18 (w200R1 + 200) 0 (w200R1 + 200) 0 w200ChunksB = true := by decide +kernel
private theorem w200_chkR : Nat.ble (w200R1 + 200 + 1) (fastPow12W5 2 1354) = true := by decide +kernel
private theorem w200_chkO : Nat.ble (fastPow12W5 3 854 + 1) (fastPow12W5 2 1354) = true := by decide +kernel

/-- Explicit `d = +200` DOUBLE-CENTURY non-dropping `S_{1354}` collision witness (`o = 855 = MIN_O[1354]` tight!). -/
theorem witness_d200_s1354 :
    0 < w200R1 ∧ w200R1 + 200 < 2 ^ 1354 ∧
    IsCoeffSurv 1354 w200R1 ∧ IsCoeffSurv 1354 (w200R1 + 200) ∧
    (∀ t ≤ 1354, w200R1 ≤ compIter t w200R1 ∧ w200R1 + 200 ≤ compIter t (w200R1 + 200)) ∧
    compOddCount 1354 w200R1 = 855 ∧ compOddCount 1354 (w200R1 + 200) = 855 ∧
    3 ^ 854 < 2 ^ 1354 ∧
    compIter 1354 w200R1 = w200End ∧ compIter 1354 (w200R1 + 200) = w200End ∧
    ∀ q : ℕ, compIter 1354 (2 ^ 1354 * q + w200R1) = compIter 1354 (2 ^ 1354 * q + (w200R1 + 200)) :=
  witness_pair_from_chunks18 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w200_chkA w200_chkB w200_chkR w200_chkO

/-- **HISTORIC `50`-POINT DOUBLE-CENTURY `{4, 8, ..., 200}` `4ℤ` WITNESS LADDER**:
extends `four_z_witness_48pt_192` (`d = 4..192`, `48` points) with the `2` new TIGHT certified
witnesses `d = +196 (S_{1335}, o = 843 = MIN_O[1335])` and `d = +200 (S_{1354}, o = 855 = MIN_O[1354])`! -/
theorem four_z_witness_50pt_200 :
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
    (IsCoeffSurv 1335 w196R1 ∧ IsCoeffSurv 1335 (w196R1 + 196) ∧ compIter 1335 w196R1 = compIter 1335 (w196R1 + 196)) ∧
    (IsCoeffSurv 1354 w200R1 ∧ IsCoeffSurv 1354 (w200R1 + 200) ∧ compIter 1354 w200R1 = compIter 1354 (w200R1 + 200)) := by
  rcases four_z_witness_48pt_192 with
    ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48⟩
  have h196 := witness_d196_s1335
  have h200 := witness_d200_s1354
  exact ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48,
    ⟨h196.2.2.1, h196.2.2.2.1, h196.2.2.2.2.2.2.2.2.1.trans h196.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h200.2.2.1, h200.2.2.2.1, h200.2.2.2.2.2.2.2.2.1.trans h200.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end FiftyPointDoubleCenturyLadder200

/-!
## §5. Master Capstone
-/

section MasterCapstone

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder

/-- **PHASE 24 WALL 1 WAVE 5A MASTER CAPSTONE**:
synthesizes:
1. Exact closed-form double-exponential Gram trace law
   `Tr(H_{n+1} - I) = -(2 · 3^n) · q (1 + 2 q) / (1 + q + q^2) < 0` (`q = (1/4)^(3^n)`)
   with exact witnesses `Tr(H_1) = 10 / 7` and `Tr(H_2) = 8190 / 1387`;
2. Exact zero-complex-number parity-collision identity
   `‖w0Mode m‖_2^2 = (E_S(m) + E_D(m)) / 4 = (shellEnergyReal(p_e) + shellEnergyReal(p_o)) / 2`,
   exact probability laws (`p_e, p_o ≥ 0`, `∑ signedWalk 1 m = 1`, `∑ signedWalk (-1) m = (-1/3)^m`),
   and exact `m = 0, 1` witnesses (`2, 2` and `10/7, 10/7`);
3. Exact `x = -1` fixed-point `3`-adic Syracuse spike (`syrMeasure (n+1) (-1) ≥ (2/3) (1/2)^n`,
   `syrDens n (-1) ≥ (3/2)^n`, `syrDensMoment n q ≥ ((3/2)^q / 3)^n`), unconditional `L^q` blowup
   `syrDensMoment n q → +∞` for EVERY `q > qCrit = log 3 / log(3/2)` with rigorous bracket
   `2709 / 1000 < qCrit < 271 / 100`, and exact `signedWalk 1` `x = -1` spike `≥ (8/63) (1/2)^(m-1)`;
4. Historic `50`-pt DOUBLE-CENTURY `{4, 8, ..., 200}` `4ℤ` witness ladder (`d = +196 (S_{1335}, o = 843 tight)`,
   `d = +200 (S_{1354}, o = 855 tight)`). -/
theorem wall_one_parity_collision_double_exp_trace_neg_one_spike_and_50pt_ladder_master :
    (∀ n : ℕ,
      let q : ℝ := (1 / 4 : ℝ) ^ (3 ^ n)
      shellOpGramTrace n - ((2 * 3 ^ n : ℕ) : ℝ) =
        -(((2 * 3 ^ n : ℕ) : ℝ) * (q * (1 + 2 * q) / (1 + q + q ^ 2))) ∧
      shellOpGramTrace n < ((2 * 3 ^ n : ℕ) : ℝ)) ∧
    (shellOpGramTrace 0 = 10 / 7 ∧ shellOpGramTrace 1 = 8190 / 1387) ∧
    (∀ m : ℕ,
      ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 =
        (signedWalkShellEnergy 1 m + signedWalkShellEnergy (-1) m) / 4 ∧
      ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 =
        (shellEnergyReal m (evenParityWalk m) + shellEnergyReal m (oddParityWalk m)) / 2 ∧
      ∑ x : ZMod (3 ^ (m + 1)), signedWalk 1 m x = 1 ∧
      ∑ x : ZMod (3 ^ (m + 1)), signedWalk (-1) m x = (-1 / 3 : ℝ) ^ m) ∧
    (signedWalkShellEnergy 1 1 = 10 / 7 ∧ signedWalkShellEnergy (-1) 1 = 10 / 7) ∧
    (∀ n : ℕ,
      (2 / 3 : ℝ) * (1 / 2 : ℝ) ^ n ≤ syrMeasure (n + 1) (-1 : ZMod (3 ^ (n + 1))) ∧
      (3 / 2 : ℝ) ^ n ≤ syrDens n (-1 : ZMod (3 ^ n))) ∧
    (∀ q : ℝ, qCrit < q →
      Filter.Tendsto (fun n : ℕ => syrDensMoment n q) Filter.atTop Filter.atTop) ∧
    ((2709 / 1000 : ℝ) < qCrit ∧ qCrit < (271 / 100 : ℝ)) ∧
    (∀ m : ℕ, 1 ≤ m →
      (8 / 63 : ℝ) * (1 / 2 : ℝ) ^ (m - 1) ≤ signedWalk 1 m (-1 : ZMod (3 ^ (m + 1))) ∧
      (8 / 7 : ℝ) * (3 / 2 : ℝ) ^ (m - 1) ≤
        ((3 ^ (m + 1) : ℕ) : ℝ) * signedWalk 1 m (-1 : ZMod (3 ^ (m + 1)))) ∧
    (IsCoeffSurv 1335 w196R1 ∧ IsCoeffSurv 1335 (w196R1 + 196) ∧
      compIter 1335 w196R1 = compIter 1335 (w196R1 + 196)) ∧
    (IsCoeffSurv 1354 w200R1 ∧ IsCoeffSurv 1354 (w200R1 + 200) ∧
      compIter 1354 w200R1 = compIter 1354 (w200R1 + 200)) :=
  ⟨fun n => ⟨shellOpGramTrace_sub_eq_closed_form n, shellOpGramTrace_lt_dim n⟩,
    ⟨shellOpGramTrace_zero_and_one.1, shellOpGramTrace_zero_and_one.2.2.1⟩,
    fun m => ⟨(w0Mode_norm_sq_eq_parity_collision m).1, (w0Mode_norm_sq_eq_parity_collision m).2.1,
      (signedWalk_sum_eq m).1, (signedWalk_sum_eq m).2⟩,
    ⟨signedWalkShellEnergy_zero_and_one.2.2.1, signedWalkShellEnergy_zero_and_one.2.2.2⟩,
    fun n => ⟨(syrMeasure_and_syrDens_neg_one_spike n).2.1, (syrMeasure_and_syrDens_neg_one_spike n).2.2⟩,
    fun _ hq => syrDensMoment_tendsto_atTop_of_gt_qCrit hq,
    qCrit_bounds,
    signedWalk_neg_one_spike.2.2,
    ⟨witness_d196_s1335.2.2.1, witness_d196_s1335.2.2.2.1,
      witness_d196_s1335.2.2.2.2.2.2.2.2.1.trans witness_d196_s1335.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨witness_d200_s1354.2.2.1, witness_d200_s1354.2.2.2.1,
      witness_d200_s1354.2.2.2.2.2.2.2.2.1.trans witness_d200_s1354.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end MasterCapstone

end WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder
end
