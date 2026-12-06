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
public import Collatz.WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder
public import Collatz.WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousOn

/-!
# Wall 1 Generalized `(a, b) / (a, p)` `L^2`-Criticality Uniqueness of Collatz `(3, 2)`, Exact `p`-Parameterized SVD Envelope & Finite-`n` Top Singular Vector, Operator-Norm Illusion Theorem (`inf_p ‖A_m^{(p)}‖_2^2 = 3/2 > 1`), and `51`-Point `{4..204}` Tight `4ℤ` Witness Ladder

This module establishes four Phase 24 Wave 5B Wall-1 pillars (`[IO1]` + `[IO4A]`):

1. **§1 Generalized `(a, b) / (a, p)` `L^2`-Criticality Phase-Transition & Collatz `(3, 2)` Uniqueness Theorem (`[IO1]`)**:
   - Defines `apCriticalityLambda a p := a * p / (2 - p)` and `abSyracuseLambda a b := apCriticalityLambda a ((b - 1) / b) = a * (b - 1) / (b + 1)`.
   - Proves `collatz_three_two_unique_l2_critical_syracuse`: for EVERY integer Syracuse pair `(a, b)`
     with `3 ≤ a` and `2 ≤ b`, **`1 ≤ abSyracuseLambda a b`**, with equality **IF AND ONLY IF `(a, b) = (3, 2)`**
     — proving unconditionally that **Collatz `3x + 1` is the UNIQUE `L^2`-critical integer `(a, b)` Syracuse system**!
   - Proves exact trichotomy at `a = 3` (`< 1 ↔ p < 1/2`, `= 1 ↔ p = 1/2`, `> 1 ↔ p > 1/2`) and exact
     rational witnesses (`(3, 2) ↦ 1`, `(5, 2) ↦ 5/3`, `(7, 2) ↦ 7/3`, `(3, 1/3) ↦ 3/5`, `(3, 3/5) ↦ 9/7`).
2. **§2 Exact `p`-Parameterized Shell Operator `shellOpP`, Closed-Form Double-Exponential Trace Law, & Sharp `[3p^2/(1+r^2), 3(1+r^2)/(2-p)^2]` SVD Envelope (`[IO1]`)**:
   - Defines `shellOpP p n` solving `u(t + 1) - (1 - p) u(t) = p · shellLift n f t` on `ZMod (2 · 3^(n+1))`,
     recovering `shellOpP (1 / 2) n = shellOp n` identically.
   - Proves the exact `p`-parameterized resolvent sum `sum_inv_norm_sq_eL_sub_real`:
     `∑ k : ZMod M, (‖eL M k - r‖^2)⁻¹ = (M / (1 - r^2)) · (1 + r^M) / (1 - r^M)` (`0 < r < 1`),
     the **Exact Closed-Form Double-Exponential Trace Law** `shellOpPGramTrace_closed_form`:
     **`shellOpPGramTrace p n / (2 · 3^n) = Λ(3, p) · (1 - q (1 + 2 q) / (1 + q + q^2)) < Λ(3, p)`**
     (`q := (1 - p)^(2 · 3^n)`), and its exact limit **`→ Λ(3, p)`** (`shellOpPGramTrace_tendsto_apCriticalityLambda`).
   - Proves the exact symmetrized Parseval identity `shellOpP_norm_sq_symmetrized` and the unconditional
     **Sharp `p`-Parameterized SVD Envelope** `shellOpP_sharp_svd_envelope`:
     `(3 p^2 / (1 + (1 - p)^2)) ‖f‖_2^2 ≤ ‖shellOpP p n f‖_2^2 ≤ (3 (1 + (1 - p)^2) / (2 - p)^2) ‖f‖_2^2`
     for ALL `p ∈ (0, 1)`, ALL `n : ℕ`, and ALL `f`.
3. **§3 Exact Finite-`n` Top Singular Vector `maxSingVec n` & Operator-Norm Illusion Theorem (`[IO1]`)**:
   - Constructs the explicit nonzero test vector `maxSingVec n : ZMod (2 · 3^n) → ℂ` (`‖maxSingVec n‖_2^2 = 3^n > 0`)
     and proves via `sum_e3_eq` that `dftL L (shellLift n (maxSingVec n))` is supported strictly on the
     TWO extremal frequencies `k ∈ {1, 1 + 3^(n+1)}` (`= 3^(n+1)` there, `0` everywhere else!).
   - Proves `shellOpP_exact_top_singular_value`: at EVERY finite level `n : ℕ` and EVERY `p ∈ (0, 1)`,
     the EXACT squared operator norm `‖shellOpP p n‖_{2→2}^2` equals
     **`maxSingValSq p n := 3 p^2 (1 + (1-p)^2) / ((1 + (1-p)^2)^2 - 4 (1-p)^2 cos^2(π / 3^(n+1)))`**,
     ATTAINED EXACTLY AT `maxSingVec n`!
   - Proves the **Operator-Norm Illusion Theorem (`operator_norm_illusion_theorem`)**:
     for EVERY `p ∈ (0, 1)`, `maxSingValSq p n → 3 (1 + (1 - p)^2) / (2 - p)^2 = 3/2 + 3 p^2 / (2 (2 - p)^2) > 3/2`,
     with exact infimum `inf_{p ∈ (0, 1)} = 3 / 2 > 1` and explicit finite-`n` threshold `∃ N, ∀ n ≥ N, ‖shellOpP p n (maxSingVec n)‖_2^2 > (3/2) ‖maxSingVec n‖_2^2`
     — proving NO 1-step `L^2 → L^2` operator norm can EVER prove `E_m → 0`, even in the subcritical regime `p < 1/2`!
4. **§4 `51`-Point `{4, 8, ..., 204}` Tight `4ℤ` Witness Ladder (`[IO4A]`)**:
   - Certifies `d = +204 (S_{1379}, o = 871 = MIN_O[1379] tight)`, extending `four_z_witness_50pt_200` to
     **`four_z_witness_51pt_204`**.
5. **§5 Master Capstone**:
   - `wall_one_generalized_ap_criticality_operator_norm_illusion_and_51pt_ladder_master`.
-/

@[expose] public section

namespace WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder

/-!
## §1. Generalized `(a, b) / (a, p)` `L^2`-Criticality Phase-Transition & Collatz `(3, 2)` Uniqueness Theorem (`[IO1]`)
-/

section GeneralizedAPCriticality

/-- Generalized `(a, p)` Syracuse `L^2`-criticality spectral trace parameter `Λ(a, p) = a · p / (2 - p)`. -/
noncomputable def apCriticalityLambda (a p : ℝ) : ℝ :=
  a * p / (2 - p)

/-- Integer `(a, b)` Syracuse `L^2`-criticality parameter `Λ(a, b) = Λ(a, (b - 1) / b) = a · (b - 1) / (b + 1)`. -/
noncomputable def abSyracuseLambda (a b : ℕ) : ℝ :=
  apCriticalityLambda (a : ℝ) (((b : ℝ) - 1) / (b : ℝ))

/-- Exact rational simplification `abSyracuseLambda a b = a · (b - 1) / (b + 1)` for all `b ≠ 0`. -/
theorem abSyracuseLambda_eq {a b : ℕ} (hb : b ≠ 0) :
    abSyracuseLambda a b = (a : ℝ) * ((b : ℝ) - 1) / ((b : ℝ) + 1) := by
  unfold abSyracuseLambda apCriticalityLambda
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hbp : (b : ℝ) + 1 ≠ 0 := by positivity
  have hden : 2 - ((b : ℝ) - 1) / (b : ℝ) = ((b : ℝ) + 1) / (b : ℝ) := by
    field_simp [hbR]; ring
  rw [hden]
  field_simp [hbR, hbp]

/-- **COLLATZ `(3, 2)` UNIQUENESS THEOREM (`[IO1]`)**:
for EVERY integer Syracuse system `(a, b)` with `3 ≤ a` and `2 ≤ b`:
1. `1 ≤ abSyracuseLambda a b` unconditionally;
2. **`abSyracuseLambda a b = 1 ↔ a = 3 ∧ b = 2`** (Collatz is the UNIQUE `L^2`-critical integer Syracuse system!);
3. `1 < abSyracuseLambda a b ↔ ¬ (a = 3 ∧ b = 2)`. -/
theorem collatz_three_two_unique_l2_critical_syracuse {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) :
    1 ≤ abSyracuseLambda a b ∧
    (abSyracuseLambda a b = 1 ↔ a = 3 ∧ b = 2) ∧
    (1 < abSyracuseLambda a b ↔ ¬ (a = 3 ∧ b = 2)) := by
  rw [abSyracuseLambda_eq (by omega)]
  have hbp : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have haR : (3 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hprod_ge : (b : ℝ) + 1 ≤ (a : ℝ) * ((b : ℝ) - 1) := by nlinarith
  have hge1 : 1 ≤ (a : ℝ) * ((b : ℝ) - 1) / ((b : ℝ) + 1) :=
    (one_le_div hbp).mpr hprod_ge
  have heq_iff : (a : ℝ) * ((b : ℝ) - 1) / ((b : ℝ) + 1) = 1 ↔ a = 3 ∧ b = 2 := by
    constructor
    · intro h1
      have hmul : (a : ℝ) * ((b : ℝ) - 1) = (b : ℝ) + 1 := by
        have := (div_eq_iff hbp.ne').mp h1
        linarith
      have hfac : ((a : ℝ) - 1) * ((b : ℝ) - 1) = 2 := by linarith
      have ha_eq : (a : ℝ) = 3 := by nlinarith
      have hb_eq : (b : ℝ) = 2 := by nlinarith
      exact ⟨by exact_mod_cast ha_eq, by exact_mod_cast hb_eq⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  have hgt_iff : 1 < (a : ℝ) * ((b : ℝ) - 1) / ((b : ℝ) + 1) ↔ ¬ (a = 3 ∧ b = 2) := by
    constructor
    · intro hgt hab
      have h1 := heq_iff.mpr hab
      linarith
    · intro hne
      rcases lt_or_eq_of_le hge1 with hlt | heq
      · exact hlt
      · exact absurd (heq_iff.mp heq.symm) hne
  exact ⟨hge1, heq_iff, hgt_iff⟩

/-- Exact phase-transition trichotomy for `(3, p)` across `p ∈ (0, 1)`:
subcritical `p < 1/2`, critical `p = 1/2`, supercritical `p > 1/2`. -/
theorem apCriticalityLambda_three_trichotomy {p : ℝ} (_hp0 : 0 < p) (hp1 : p < 1) :
    (apCriticalityLambda 3 p < 1 ↔ p < 1 / 2) ∧
    (apCriticalityLambda 3 p = 1 ↔ p = 1 / 2) ∧
    (1 < apCriticalityLambda 3 p ↔ 1 / 2 < p) := by
  unfold apCriticalityLambda
  have hden : 0 < 2 - p := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_one hden]; constructor <;> intro h <;> linarith
  · rw [div_eq_iff hden.ne']; constructor <;> intro h <;> linarith
  · rw [one_lt_div hden]; constructor <;> intro h <;> linarith

/-- Exact `[IO1]` rational phase-transition witnesses across `(a, b)` and `(3, p)`. -/
theorem apCriticalityLambda_exact_witnesses :
    abSyracuseLambda 3 2 = 1 ∧
    abSyracuseLambda 5 2 = 5 / 3 ∧
    abSyracuseLambda 7 2 = 7 / 3 ∧
    apCriticalityLambda 3 (1 / 3) = 3 / 5 ∧
    apCriticalityLambda 3 (1 / 2) = 1 ∧
    apCriticalityLambda 3 (3 / 5) = 9 / 7 := by
  unfold abSyracuseLambda apCriticalityLambda
  norm_num

end GeneralizedAPCriticality

/-!
## §2. Exact `p`-Parameterized Shell Operator `shellOpP`, Double-Exponential Trace Law, & Sharp `[3p^2/(1+r^2), 3(1+r^2)/(2-p)^2]` SVD Envelope (`[IO1]`)
-/

section ParameterizedShellOperatorAndSVDEnvelope

open scoped BigOperators
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder

/-- Exact `p`-parameterized shell-to-shell Dirichlet Fourier operator `A_{n+2}^{(p)}`:
for `p ∈ (0, 1)` (`r = 1 - p`), solves `u(t + 1) - r · u(t) = p · shellLift n f t` on `ZMod (2 · 3^(n+1))`. -/
noncomputable def shellOpP (p : ℝ) (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ)
    (t : ZMod (2 * 3 ^ (n + 1))) : ℂ :=
  (((2 * 3 ^ (n + 1) : ℕ) : ℂ)⁻¹) *
    ∑ k : ZMod (2 * 3 ^ (n + 1)),
      ((p : ℂ) * dftL (2 * 3 ^ (n + 1)) (shellLift n f) k /
        (eL (2 * 3 ^ (n + 1)) k - ((1 - p : ℝ) : ℂ))) * eL (2 * 3 ^ (n + 1)) (k * t)

/-- Exact Hermitian Gram trace `Tr(A_{n+2}^{(p)*} A_{n+2}^{(p)}) = ‖A_{n+2}^{(p)}‖_F^2`. -/
noncomputable def shellOpPGramTrace (p : ℝ) (n : ℕ) : ℝ :=
  ∑ a : ZMod (2 * 3 ^ n), ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n (deltaMode n a) t‖ ^ 2

/-- Exact resolvent denominator modulus `‖e_M(k) - r‖^2 = 1 + r^2 - 2 r cos(2π k/M) ≥ (1 - r)^2 > 0`. -/
theorem norm_sq_eL_sub_real (M : ℕ) [NeZero M] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ZMod M) :
    ‖eL M k - (r : ℂ)‖ ^ 2 =
      1 + r ^ 2 - 2 * r * Real.cos (2 * Real.pi * (k.val : ℝ) / (M : ℝ)) ∧
    (1 - r) ^ 2 ≤ ‖eL M k - (r : ℂ)‖ ^ 2 ∧
    eL M k - (r : ℂ) ≠ 0 := by
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (M : ℝ)
  have he : eL M k = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
    rw [eL_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (eL M k - (r : ℂ)).re = Real.cos θ - r := by
    rw [he]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have him : (eL M k - (r : ℂ)).im = Real.sin θ := by
    rw [he]
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hns : ‖eL M k - (r : ℂ)‖ ^ 2 = 1 + r ^ 2 - 2 * r * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hlb : (1 - r) ^ 2 ≤ ‖eL M k - (r : ℂ)‖ ^ 2 := by
    rw [hns]
    have hc := Real.cos_le_one θ
    nlinarith
  have hne : eL M k - (r : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hlb
    nlinarith
  exact ⟨hns, hlb, hne⟩

/-- Exact DFT of `shellOpP p n f`:
`dftL L (shellOpP p n f) k = p · dftL L (shellLift n f) k / (e_L(k) - (1 - p))`. -/
theorem dftL_shellOpP (p : ℝ) (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (k : ZMod (2 * 3 ^ (n + 1))) :
    dftL (2 * 3 ^ (n + 1)) (shellOpP p n f) k =
      (p : ℂ) * dftL (2 * 3 ^ (n + 1)) (shellLift n f) k /
        (eL (2 * 3 ^ (n + 1)) k - ((1 - p : ℝ) : ℂ)) := by
  let L := 2 * 3 ^ (n + 1)
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  let c : ZMod L → ℂ := fun j =>
    (p : ℂ) * dftL L (shellLift n f) j / (eL L j - ((1 - p : ℝ) : ℂ))
  change ∑ t : ZMod L, (((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * eL L (j * t)) * eL L (-(k * t)) = c k
  have hpull :
      ∑ t : ZMod L, (((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * eL L (j * t)) * eL L (-(k * t)) =
        ((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * ∑ t : ZMod L, eL L ((j - k) * t) := by
    have h1 : ∀ t : ZMod L,
        (((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * eL L (j * t)) * eL L (-(k * t)) =
          ((L : ℂ)⁻¹) * ∑ j : ZMod L, c j * eL L ((j - k) * t) := by
      intro t
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, ← eL_add]
      congr 2; ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  simp_rw [sum_eL_eq]
  have hcol : ∑ j : ZMod L, c j * (if j - k = 0 then (L : ℂ) else 0) = c k * (L : ℂ) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : j - k ≠ 0 := sub_ne_zero.mpr hjk
      simp [hne]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hcol]
  field_simp [hLne]

/-- Exact functional equation of `shellOpP p n`:
`shellOpP p n f (t + 1) - (1 - p) · shellOpP p n f t = p · shellLift n f t`. -/
theorem shellOpP_recurrence {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (n : ℕ)
    (f : ZMod (2 * 3 ^ n) → ℂ) (t : ZMod (2 * 3 ^ (n + 1))) :
    shellOpP p n f (t + 1) - ((1 - p : ℝ) : ℂ) * shellOpP p n f t = (p : ℂ) * shellLift n f t := by
  let L := 2 * 3 ^ (n + 1)
  have hdft_eq : ∀ k : ZMod L,
      dftL L (fun s => shellOpP p n f (s + 1) - ((1 - p : ℝ) : ℂ) * shellOpP p n f s) k =
        dftL L (fun s => (p : ℂ) * shellLift n f s) k := by
    intro k
    have hlin1 :
        dftL L (fun s => shellOpP p n f (s + 1) - ((1 - p : ℝ) : ℂ) * shellOpP p n f s) k =
          (eL L k - ((1 - p : ℝ) : ℂ)) * dftL L (shellOpP p n f) k := by
      have hsub :
          dftL L (fun s => shellOpP p n f (s + 1) - ((1 - p : ℝ) : ℂ) * shellOpP p n f s) k =
            dftL L (fun s => shellOpP p n f (s + 1)) k -
              ((1 - p : ℝ) : ℂ) * dftL L (shellOpP p n f) k := by
        unfold dftL
        simp_rw [sub_mul, mul_assoc]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsub, dftL_shift]; ring
    have hlin2 :
        dftL L (fun s => (p : ℂ) * shellLift n f s) k = (p : ℂ) * dftL L (shellLift n f) k := by
      unfold dftL; simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [hlin1, hlin2, dftL_shellOpP]
    have hne := (norm_sq_eL_sub_real L (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith : 1 - p < 1) k).2.2
    dsimp only [L] at hne ⊢
    field_simp [hne]
  rw [← dftL_inversion L (fun s => shellOpP p n f (s + 1) - ((1 - p : ℝ) : ℂ) * shellOpP p n f s) t,
    ← dftL_inversion L (fun s => (p : ℂ) * shellLift n f s) t]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hdft_eq k]

/-- Exact Collatz specialization: at `p = 1 / 2`, `shellOpP (1 / 2) n = shellOp n` identically! -/
theorem shellOpP_half_eq_shellOp (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) :
    shellOpP (1 / 2) n f = shellOp n f := by
  refine shellOp_eq_unique n f (shellOpP (1 / 2) n f) fun t => ?_
  have h := shellOpP_recurrence (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) n f t
  have h12 : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hp12 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [h12, hp12] at h
  linear_combination 2 * h

/-- **EXACT `p`-PARAMETERIZED FINITE RESOLVENT SUM (`∀ M ≥ 1, ∀ r ∈ (0, 1)`)**:
`∑ k : ZMod M, (‖e_M(k) - r‖^2)⁻¹ = (M / (1 - r^2)) · (1 + r^M) / (1 - r^M)`. -/
theorem sum_inv_norm_sq_eL_sub_real (M : ℕ) [NeZero M] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑ k : ZMod M, (‖eL M k - (r : ℂ)‖ ^ 2)⁻¹ =
      ((M : ℝ) / (1 - r ^ 2)) * ((1 + r ^ M) / (1 - r ^ M)) := by
  have hMpos : 0 < M := NeZero.pos M
  have hrM_lt : r ^ M < 1 := pow_lt_one₀ hr0.le hr1 hMpos.ne'
  have hden_pos : 0 < 1 - r ^ M := by linarith
  have hden_ne_C : (1 - (r : ℂ) ^ M) ≠ 0 := by
    have hcast : ((1 - r ^ M : ℝ) : ℂ) = 1 - (r : ℂ) ^ M := by push_cast; rfl
    rw [← hcast]
    exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
  let u : ZMod M → ℂ := fun t =>
    (1 - (r : ℂ) ^ M)⁻¹ * (r : ℂ) ^ (if t.val = 0 then M else t.val)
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
  have hrec : ∀ t : ZMod M, u (t + 1) - (r : ℂ) * u t = if t = 0 then (r : ℂ) else 0 := by
    intro t
    dsimp only [u]
    rw [hexp_shift t]
    by_cases ht : t = 0
    · subst ht
      have hv0 : (0 : ZMod M).val = 0 := ZMod.val_zero
      simp only [hv0, ↓reduceIte, zero_add, pow_one]
      have halg :
          (1 - (r : ℂ) ^ M)⁻¹ * (r : ℂ) - (r : ℂ) * ((1 - (r : ℂ) ^ M)⁻¹ * (r : ℂ) ^ M) =
            (1 - (r : ℂ) ^ M)⁻¹ * (1 - (r : ℂ) ^ M) * (r : ℂ) := by ring
      rw [halg, inv_mul_cancel₀ hden_ne_C, one_mul]
    · have hvne : t.val ≠ 0 := by
        intro hv0; apply ht; rw [← ZMod.natCast_zmod_val t, hv0, Nat.cast_zero]
      simp only [ht, hvne, ↓reduceIte, pow_succ]
      ring
  have hdft_u : ∀ k : ZMod M, dftL M u k = (r : ℂ) / (eL M k - (r : ℂ)) := by
    intro k
    have hlin :
        dftL M (fun t => u (t + 1) - (r : ℂ) * u t) k = (eL M k - (r : ℂ)) * dftL M u k := by
      have h1 :
          dftL M (fun t => u (t + 1) - (r : ℂ) * u t) k =
            dftL M (fun t => u (t + 1)) k - (r : ℂ) * dftL M u k := by
        unfold dftL; simp_rw [sub_mul, mul_assoc]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, dftL_shift]; ring
    have hfun : (fun t : ZMod M => u (t + 1) - (r : ℂ) * u t) = fun t => if t = 0 then (r : ℂ) else 0 :=
      funext hrec
    rw [hfun] at hlin
    have hdelta : dftL M (fun t : ZMod M => if t = 0 then (r : ℂ) else 0) k = (r : ℂ) := by
      unfold dftL
      rw [Finset.sum_eq_single (0 : ZMod M)]
      · simp
      · intro t _ ht0; simp [ht0]
      · intro h0; exact absurd (Finset.mem_univ (0 : ZMod M)) h0
    rw [hdelta] at hlin
    have hne := (norm_sq_eL_sub_real M hr0.le hr1 k).2.2
    exact eq_div_of_mul_eq hne (by linear_combination -hlin)
  have hpl := dftL_plancherel M u
  have hlhs :
      ∑ k : ZMod M, ‖dftL M u k‖ ^ 2 = r ^ 2 * ∑ k : ZMod M, (‖eL M k - (r : ℂ)‖ ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hdft_u k, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, div_eq_mul_inv]
  have hnorm_u : ∀ t : ZMod M,
      ‖u t‖ ^ 2 = ((1 - r ^ M)⁻¹) ^ 2 * (r ^ 2) ^ (if t.val = 0 then M else t.val) := by
    intro t
    dsimp only [u]
    have hcast_den : 1 - (r : ℂ) ^ M = ((1 - r ^ M : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, mul_pow, norm_inv, hcast_den, Complex.norm_real,
      Real.norm_of_nonneg hden_pos.le, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, ← pow_mul, mul_comm _ 2, pow_mul]
  rw [hlhs] at hpl
  simp_rw [hnorm_u, ← Finset.mul_sum] at hpl
  have hsum_shift :
      ∑ t : ZMod M, (r ^ 2) ^ (if t.val = 0 then M else t.val) =
        ∑ s : ZMod M, (r ^ 2) ^ (s.val + 1) := by
    rw [← Fintype.sum_equiv (Equiv.addRight (1 : ZMod M)) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (r ^ 2) ^ (if (s + 1).val = 0 then M else (s + 1).val) = (r ^ 2) ^ (s.val + 1)
    rw [hexp_shift s]
  have hsum_range :
      ∑ s : ZMod M, (r ^ 2) ^ (s.val + 1) = ∑ j ∈ Finset.range M, (r ^ 2) ^ (j + 1) := by
    refine (Finset.sum_bij (fun (j : ℕ) _ => (j : ZMod M)) ?_ ?_ ?_ ?_).symm
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 : j₁ < M := Finset.mem_range.mp hj₁
      have h2 : j₂ < M := Finset.mem_range.mp hj₂
      have hv := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    · intro s _
      exact ⟨s.val, Finset.mem_range.mpr (ZMod.val_lt s), ZMod.natCast_zmod_val s⟩
    · intro j hj
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
  have hgeom :
      (1 - r ^ 2) * ∑ j ∈ Finset.range M, (r ^ 2) ^ (j + 1) = r ^ 2 * (1 - (r ^ 2) ^ M) := by
    have hge : ∀ N : ℕ,
        (1 - r ^ 2) * ∑ j ∈ Finset.range N, (r ^ 2) ^ (j + 1) = r ^ 2 * (1 - (r ^ 2) ^ N) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ (r ^ 2) N]
          ring
    exact hge M
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hgeom_eq :
      ∑ j ∈ Finset.range M, (r ^ 2) ^ (j + 1) = r ^ 2 * (1 - (r ^ 2) ^ M) / (1 - r ^ 2) := by
    exact eq_div_of_mul_eq h1r2_pos.ne' (by linarith)
  rw [hsum_shift, hsum_range, hgeom_eq] at hpl
  have hr2M : (r ^ 2) ^ M = (r ^ M) ^ 2 := by rw [← pow_mul, mul_comm 2 M, pow_mul]
  rw [hr2M] at hpl
  have hr2_ne : r ^ 2 ≠ 0 := by positivity
  have h1r2_ne : 1 - r ^ 2 ≠ 0 := h1r2_pos.ne'
  have h1rM_ne : 1 - r ^ M ≠ 0 := hden_pos.ne'
  refine mul_left_cancel₀ hr2_ne ?_
  rw [hpl]
  field_simp [h1r2_ne, h1rM_ne]
  ring

/-- **EXACT CLOSED-FORM DOUBLE-EXPONENTIAL `p`-PARAMETERIZED GRAM TRACE LAW (`[IO1]`, ALL `p ∈ (0, 1), n : ℕ`)**:
with `q := (1 - p) ^ (2 · 3^n)`:
1. **`shellOpPGramTrace p n / (2 · 3^n) = Λ(3, p) · (1 - q (1 + 2 q) / (1 + q + q^2))`**,
2. **`shellOpPGramTrace p n / (2 · 3^n) < Λ(3, p)`** strictly for EVERY `p ∈ (0, 1)` and EVERY `n : ℕ`! -/
theorem shellOpPGramTrace_closed_form {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    let q : ℝ := (1 - p) ^ (2 * 3 ^ n)
    shellOpPGramTrace p n / ((2 * 3 ^ n : ℕ) : ℝ) =
      apCriticalityLambda 3 p * (1 - q * (1 + 2 * q) / (1 + q + q ^ 2)) ∧
    shellOpPGramTrace p n / ((2 * 3 ^ n : ℕ) : ℝ) < apCriticalityLambda 3 p := by
  intro q
  let r : ℝ := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let L := 2 * 3 ^ (n + 1)
  have hpl_sum :
      (L : ℝ) * shellOpPGramTrace p n =
        p ^ 2 * ∑ k : ZMod L,
          (∑ a : ZMod (2 * 3 ^ n), ‖dftL L (shellLift n (deltaMode n a)) k‖ ^ 2) *
            (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹ := by
    unfold shellOpPGramTrace
    rw [Finset.mul_sum]
    have hcol : ∀ a : ZMod (2 * 3 ^ n),
        (L : ℝ) * ∑ t : ZMod L, ‖shellOpP p n (deltaMode n a) t‖ ^ 2 =
          ∑ k : ZMod L,
            p ^ 2 * (‖dftL L (shellLift n (deltaMode n a)) k‖ ^ 2 * (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹) := by
      intro a
      rw [← dftL_plancherel L (shellOpP p n (deltaMode n a))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dftL_shellOpP, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le,
        div_pow, mul_pow, div_eq_mul_inv, mul_assoc]
    dsimp only [L] at hcol ⊢
    simp_rw [hcol]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, Finset.sum_mul]
  have hsubst :
      ∑ k : ZMod L,
          (∑ a : ZMod (2 * 3 ^ n), ‖dftL L (shellLift n (deltaMode n a)) k‖ ^ 2) *
            (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹ =
        9 * ((3 ^ n : ℕ) : ℝ) *
          ∑ k ∈ (Finset.univ : Finset (ZMod L)).filter (fun k => k.val % 3 ≠ 0),
            (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹ := by
    dsimp only [L]
    simp_rw [sum_norm_sq_dftL_shellLift_deltaMode]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val % 3 = 0 <;> simp [hk]
  have hpart := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (ZMod L)))
    (p := fun k => k.val % 3 = 0)
    (f := fun k => (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹)
  have hmul3 :
      ∑ k ∈ (Finset.univ : Finset (ZMod L)).filter (fun k => k.val % 3 = 0),
          (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹ =
        ∑ v : ZMod (2 * 3 ^ n), (‖eL (2 * 3 ^ n) v - (r : ℂ)‖ ^ 2)⁻¹ := by
    refine (Finset.sum_bij (fun (v : ZMod (2 * 3 ^ n)) _ => ((3 * v.val : ℕ) : ZMod L))
      ?_ ?_ ?_ ?_).symm
    · intro v _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hL : L = 3 * (2 * 3 ^ n) := by dsimp only [L]; rw [pow_succ']; ring
      have hlt : 3 * v.val < L := by have := ZMod.val_lt v; omega
      rw [ZMod.val_natCast_of_lt hlt]; omega
    · intro v₁ _ v₂ _ heq
      have hL : L = 3 * (2 * 3 ^ n) := by dsimp only [L]; rw [pow_succ']; ring
      have h1 : 3 * v₁.val < L := by have := ZMod.val_lt v₁; omega
      have h2 : 3 * v₂.val < L := by have := ZMod.val_lt v₂; omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      rw [← ZMod.natCast_zmod_val v₁, ← ZMod.natCast_zmod_val v₂, show v₁.val = v₂.val by omega]
    · intro k hk
      have hk0 : k.val % 3 = 0 := (Finset.mem_filter.mp hk).2
      have hL : L = 3 * (2 * 3 ^ n) := by dsimp only [L]; rw [pow_succ']; ring
      have hlt : k.val / 3 < 2 * 3 ^ n := by have := ZMod.val_lt k; omega
      refine ⟨((k.val / 3 : ℕ) : ZMod (2 * 3 ^ n)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hlt, show 3 * (k.val / 3) = k.val by omega, ZMod.natCast_zmod_val]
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
      ∑ k ∈ (Finset.univ : Finset (ZMod L)).filter (fun k => k.val % 3 ≠ 0),
          (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹ =
        (∑ k : ZMod L, (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹) -
        (∑ v : ZMod (2 * 3 ^ n), (‖eL (2 * 3 ^ n) v - (r : ℂ)‖ ^ 2)⁻¹) := by
    rw [← hmul3]
    change ∑ k ∈ (Finset.univ : Finset (ZMod L)).filter (fun k => ¬ k.val % 3 = 0),
        (‖eL L k - (r : ℂ)‖ ^ 2)⁻¹ = _
    linarith
  rw [hsubst, hfilt_diff, sum_inv_norm_sq_eL_sub_real L hr0 hr1,
    sum_inv_norm_sq_eL_sub_real (2 * 3 ^ n) hr0 hr1] at hpl_sum
  have hq1 : r ^ (2 * 3 ^ n) = q := rfl
  have hq3 : r ^ L = q ^ 3 := by
    have hexp : L = (2 * 3 ^ n) * 3 := by dsimp only [L]; rw [pow_succ]; ring
    rw [hexp, pow_mul, hq1]
  have hL3 : (L : ℝ) = 3 * ((2 * 3 ^ n : ℕ) : ℝ) := by
    have : L = 3 * (2 * 3 ^ n) := by dsimp only [L]; rw [pow_succ']; ring
    exact_mod_cast this
  have h93 : 9 * ((3 ^ n : ℕ) : ℝ) = (9 / 2 : ℝ) * ((2 * 3 ^ n : ℕ) : ℝ) := by
    push_cast; ring
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_lt : q < 1 := by
    dsimp only [q]; exact pow_lt_one₀ hr0.le hr1 (by positivity)
  have h1r2 : 1 - r ^ 2 = p * (2 - p) := by dsimp only [r]; ring
  have h1q : 1 - q ≠ 0 := by linarith
  have h1q3 : 1 - q ^ 3 ≠ 0 := by
    have : q ^ 3 < 1 := pow_lt_one₀ hq_pos.le hq_lt (by decide)
    linarith
  have hquad : 1 + q + q ^ 2 ≠ 0 := by positivity
  have hdim_pos : (0 : ℝ) < ((2 * 3 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
  have h2p : 2 - p ≠ 0 := by linarith
  have heq :
      shellOpPGramTrace p n / ((2 * 3 ^ n : ℕ) : ℝ) =
        apCriticalityLambda 3 p * (1 - q * (1 + 2 * q) / (1 + q + q ^ 2)) := by
    rw [hq1, hq3, hL3, h93, h1r2] at hpl_sum
    unfold apCriticalityLambda
    have htr : shellOpPGramTrace p n =
        (3 / 2 : ℝ) * p ^ 2 *
          (((3 * ((2 * 3 ^ n : ℕ) : ℝ) / (p * (2 - p))) * ((1 + q ^ 3) / (1 - q ^ 3))) -
           ((((2 * 3 ^ n : ℕ) : ℝ) / (p * (2 - p))) * ((1 + q) / (1 - q)))) := by
      refine mul_left_cancel₀ (by positivity : (3 * ((2 * 3 ^ n : ℕ) : ℝ)) ≠ 0) ?_
      rw [hpl_sum]; ring
    rw [htr]
    field_simp [hdim_pos.ne', hp0.ne', h2p, h1q, h1q3, hquad]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlam_pos : 0 < apCriticalityLambda 3 p := by
    unfold apCriticalityLambda; exact div_pos (by linarith) (by linarith)
  have hdef_pos : 0 < q * (1 + 2 * q) / (1 + q + q ^ 2) := by positivity
  nlinarith

/-- **EXACT DOUBLE-EXPONENTIAL LIMIT OF NORMALIZED GRAM TRACE (`[IO1]`, ALL `p ∈ (0, 1)`)**:
`shellOpPGramTrace p n / (2 · 3^n) → Λ(3, p) = 3 p / (2 - p)` as `n → ∞`! -/
theorem shellOpPGramTrace_tendsto_apCriticalityLambda {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun n : ℕ => shellOpPGramTrace p n / ((2 * 3 ^ n : ℕ) : ℝ))
      Filter.atTop (nhds (apCriticalityLambda 3 p)) := by
  have hr0 : 0 ≤ 1 - p := by linarith
  have hr1 : 1 - p < 1 := by linarith
  have hq_zero : Filter.Tendsto (fun n : ℕ => (1 - p) ^ (2 * 3 ^ n)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun n => pow_nonneg hr0 _) (fun n => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    have hle : n ≤ 2 * 3 ^ n := by
      have h1 : n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
      omega
    exact pow_le_pow_of_le_one hr0 hr1.le hle
  have hrat :
      Filter.Tendsto
        (fun n : ℕ =>
          apCriticalityLambda 3 p *
            (1 - ((1 - p) ^ (2 * 3 ^ n)) * (1 + 2 * (1 - p) ^ (2 * 3 ^ n)) /
              (1 + (1 - p) ^ (2 * 3 ^ n) + ((1 - p) ^ (2 * 3 ^ n)) ^ 2)))
        Filter.atTop
        (nhds (apCriticalityLambda 3 p * (1 - 0 * (1 + 2 * 0) / (1 + 0 + 0 ^ 2)))) := by
    refine Filter.Tendsto.const_mul _ (tendsto_const_nhds.sub ?_)
    refine Filter.Tendsto.div
      (hq_zero.mul (tendsto_const_nhds.add (hq_zero.const_mul 2)))
      ((tendsto_const_nhds.add hq_zero).add (hq_zero.pow 2))
      (by norm_num)
  have hsimp : apCriticalityLambda 3 p * (1 - 0 * (1 + 2 * 0) / (1 + 0 + 0 ^ 2)) =
      apCriticalityLambda 3 p := by ring
  rw [hsimp] at hrat
  exact hrat.congr fun n => (shellOpPGramTrace_closed_form hp0 hp1 n).1.symm

/-- Exact symmetrized Parseval formula for `shellOpP p n`:
`∑ t, ‖shellOpP p n f t‖^2 = L⁻¹ ∑ k, ‖dftL L (shellLift n f) k‖^2 · (p^2 (1 + r^2) / ((1 + r^2)^2 - 4 r^2 cos^2 θ_k))`. -/
theorem shellOpP_norm_sq_symmetrized {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (f : ZMod (2 * 3 ^ n) → ℂ) :
    let L := 2 * 3 ^ (n + 1)
    let r := 1 - p
    ∑ t : ZMod L, ‖shellOpP p n f t‖ ^ 2 =
      ((L : ℝ)⁻¹) *
        ∑ k : ZMod L,
          ‖dftL L (shellLift n f) k‖ ^ 2 *
            (p ^ 2 * (1 + r ^ 2) /
              ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2)) := by
  intro L r
  have hr0 : 0 ≤ r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hpl := (dftL_plancherel L (shellOpP p n f)).symm
  dsimp only [L] at hpl ⊢
  simp_rw [dftL_shellOpP, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le,
    div_pow, mul_pow] at hpl
  let h : ZMod L := ((3 ^ (n + 1) : ℕ) : ZMod L)
  have heL_half : eL L h = -1 := by
    dsimp only [h, L]
    rw [eL_natCast]
    have h3ne : ((3 ^ (n + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hexp :
        2 * Real.pi * Complex.I * ((3 ^ (n + 1) : ℕ) : ℂ) / ((2 * 3 ^ (n + 1) : ℕ) : ℂ) =
          Real.pi * Complex.I := by push_cast; field_simp [h3ne]
    rw [hexp, Complex.exp_pi_mul_I]
  have hden_shift : ∀ k : ZMod L,
      ‖eL L (k + h) - (r : ℂ)‖ ^ 2 =
        1 + r ^ 2 + 2 * r * Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ)) := by
    intro k
    have hesh : eL L (k + h) = -(eL L k) := by rw [eL_add, heL_half]; ring
    rw [hesh]
    set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / (L : ℝ)
    have he : eL L k = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
      rw [eL_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (-(eL L k) - (r : ℂ)).re = -(Real.cos θ) - r := by
      rw [he]
      simp only [Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have him : (-(eL L k) - (r : ℂ)).im = -(Real.sin θ) := by
      rw [he]
      simp only [Complex.sub_im, Complex.neg_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hshift_sum :
      ∑ k : ZMod L, p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 / ‖eL L k - (r : ℂ)‖ ^ 2 =
        ∑ k : ZMod L, p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 / ‖eL L (k + h) - (r : ℂ)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (Equiv.addRight h) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [Equiv.coe_addRight, L, h]
    rw [(shellLift_dft_dirichlet_decomp n f k).2.2.2]
  have h2 :
      2 * ((L : ℝ) * ∑ t : ZMod L, ‖shellOpP p n f t‖ ^ 2) =
        ∑ k : ZMod L,
          (p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 / ‖eL L k - (r : ℂ)‖ ^ 2 +
            p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 / ‖eL L (k + h) - (r : ℂ)‖ ^ 2) := by
    rw [Finset.sum_add_distrib, ← hshift_sum]
    dsimp only [L, r] at hpl ⊢
    linarith
  have hpt : ∀ k : ZMod L,
      p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 / ‖eL L k - (r : ℂ)‖ ^ 2 +
        p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 / ‖eL L (k + h) - (r : ℂ)‖ ^ 2 =
      2 * (‖dftL L (shellLift n f) k‖ ^ 2 *
        (p ^ 2 * (1 + r ^ 2) /
          ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2))) := by
    intro k
    rw [(norm_sq_eL_sub_real L hr0 hr1 k).1, hden_shift k]
    set c := Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have hd1 : 0 < 1 + r ^ 2 - 2 * r * c := by nlinarith
    have hd2 : 0 < 1 + r ^ 2 + 2 * r * c := by nlinarith
    have hd3 : (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2 =
        (1 + r ^ 2 - 2 * r * c) * (1 + r ^ 2 + 2 * r * c) := by ring
    have halg :
        1 / (1 + r ^ 2 - 2 * r * c) + 1 / (1 + r ^ 2 + 2 * r * c) =
          2 * ((1 + r ^ 2) / ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2)) := by
      rw [div_add_div _ _ hd1.ne' hd2.ne', ← hd3]
      ring
    calc p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 / (1 + r ^ 2 - 2 * r * c) +
          p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 / (1 + r ^ 2 + 2 * r * c)
        = p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 *
            (1 / (1 + r ^ 2 - 2 * r * c) + 1 / (1 + r ^ 2 + 2 * r * c)) := by ring
      _ = p ^ 2 * ‖dftL L (shellLift n f) k‖ ^ 2 *
            (2 * ((1 + r ^ 2) / ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2))) := by rw [halg]
      _ = 2 * (‖dftL L (shellLift n f) k‖ ^ 2 *
            (p ^ 2 * (1 + r ^ 2) / ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2))) := by ring
  dsimp only [L] at hpt h2 hLpos ⊢
  simp_rw [hpt, ← Finset.mul_sum] at h2
  have havg :
      ((2 * 3 ^ (n + 1) : ℕ) : ℝ) * ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n f t‖ ^ 2 =
        ∑ k : ZMod (2 * 3 ^ (n + 1)),
          ‖dftL (2 * 3 ^ (n + 1)) (shellLift n f) k‖ ^ 2 *
            (p ^ 2 * (1 + r ^ 2) /
              ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 *
                (Real.cos (2 * Real.pi * (k.val : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ))) ^ 2)) := by
    linarith
  rw [← havg]
  field_simp [hLpos.ne']

/-- **UNCONDITIONAL SHARP `p`-PARAMETERIZED SVD ENVELOPE (`[IO1]`, ALL `p ∈ (0, 1), n : ℕ, f`)**:
`(3 p^2 / (1 + (1 - p)^2)) · ‖f‖_2^2 ≤ ‖shellOpP p n f‖_2^2 ≤ (3 (1 + (1 - p)^2) / (2 - p)^2) · ‖f‖_2^2`! -/
theorem shellOpP_sharp_svd_envelope {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ)
    (f : ZMod (2 * 3 ^ n) → ℂ) :
    (3 * p ^ 2 / (1 + (1 - p) ^ 2)) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 ≤
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n f t‖ ^ 2 ∧
    ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n f t‖ ^ 2 ≤
      (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by
  let L := 2 * 3 ^ (n + 1)
  let r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hsym := shellOpP_norm_sq_symmetrized hp0 hp1 n f
  have hpl_lift :
      ∑ k : ZMod L, ‖dftL L (shellLift n f) k‖ ^ 2 =
        (L : ℝ) * (3 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2) := by
    rw [dftL_plancherel L (shellLift n f), sum_norm_sq_shellLift]
  have hkern : ∀ k : ZMod L,
      p ^ 2 / (1 + r ^ 2) ≤
        p ^ 2 * (1 + r ^ 2) /
          ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2) ∧
      p ^ 2 * (1 + r ^ 2) /
          ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2) ≤
        (1 + r ^ 2) / (2 - p) ^ 2 := by
    intro k
    set c := Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have hc_sq_le : c ^ 2 ≤ 1 := by nlinarith
    have hc_sq_nn : 0 ≤ c ^ 2 := sq_nonneg c
    have h2p_pos : 0 < 2 - p := by linarith
    have hmin_den : (1 + r ^ 2) ^ 2 - 4 * r ^ 2 = p ^ 2 * (2 - p) ^ 2 := by dsimp only [r]; ring
    have hden_pos : 0 < (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * c ^ 2 := by
      have : p ^ 2 * (2 - p) ^ 2 > 0 := by positivity
      nlinarith
    have h1r2_pos : 0 < 1 + r ^ 2 := by positivity
    have h2p2_pos : 0 < (2 - p) ^ 2 := by positivity
    constructor
    · rw [div_le_div_iff₀ h1r2_pos hden_pos]
      have : 0 ≤ p ^ 2 * (4 * r ^ 2 * c ^ 2) := by positivity
      nlinarith
    · rw [div_le_div_iff₀ hden_pos h2p2_pos]
      have : 0 ≤ (1 + r ^ 2) * (4 * r ^ 2 * (1 - c ^ 2)) := by
        exact mul_nonneg h1r2_pos.le (mul_nonneg (by positivity) (by linarith))
      nlinarith
  have hlo :
      (p ^ 2 / (1 + r ^ 2)) * ∑ k : ZMod L, ‖dftL L (shellLift n f) k‖ ^ 2 ≤
        ∑ k : ZMod L, ‖dftL L (shellLift n f) k‖ ^ 2 *
          (p ^ 2 * (1 + r ^ 2) /
            ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hkern k).1 (sq_nonneg _)
  have hhi :
      ∑ k : ZMod L, ‖dftL L (shellLift n f) k‖ ^ 2 *
          (p ^ 2 * (1 + r ^ 2) /
            ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2)) ≤
        ((1 + r ^ 2) / (2 - p) ^ 2) * ∑ k : ZMod L, ‖dftL L (shellLift n f) k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hkern k).2 (sq_nonneg _)
  rw [hpl_lift] at hlo hhi
  dsimp only [L, r] at hsym hlo hhi hLpos ⊢
  rw [hsym]
  have hinv_nn : (0 : ℝ) ≤ (((2 * 3 ^ (n + 1) : ℕ) : ℝ)⁻¹) := by positivity
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo hinv_nn
    have heq :
        (((2 * 3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
          (p ^ 2 / (1 + (1 - p) ^ 2) *
            (((2 * 3 ^ (n + 1) : ℕ) : ℝ) * (3 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2))) =
          3 * p ^ 2 / (1 + (1 - p) ^ 2) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by
      field_simp [hLpos.ne']
    rwa [heq] at h1
  · have h2 := mul_le_mul_of_nonneg_left hhi hinv_nn
    have heq :
        (((2 * 3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
          ((1 + (1 - p) ^ 2) / (2 - p) ^ 2 *
            (((2 * 3 ^ (n + 1) : ℕ) : ℝ) * (3 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2))) =
          3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by
      field_simp [hLpos.ne']
    rwa [heq] at h2

end ParameterizedShellOperatorAndSVDEnvelope

/-!
## §3. Exact Finite-`n` Top Singular Vector `maxSingVec n` & Operator-Norm Illusion Theorem (`[IO1]`)
-/

section OperatorNormIllusion

open scoped BigOperators
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder

/-- Explicit exact top singular vector `maxSingVec n : ZMod (2 · 3^n) → ℂ` of `shellOpP p n`
(independent of `p`!): cancels the `e_3` phase of `shellLift` on even indices and concentrates
`100%` of `dftL (shellLift n (maxSingVec n))` onto the two extremal frequencies `{1, 1 + 3^(n+1)}`! -/
noncomputable def maxSingVec (n : ℕ) (s : ZMod (2 * 3 ^ n)) : ℂ :=
  if s.val % 2 = 0 then
    e3 (n + 2) (-(twoPowMod (n + 1) ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))))) *
      eL (2 * 3 ^ (n + 1)) ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1)))
  else 0

/-- Exact squared maximum singular value `‖shellOpP p n‖_{2→2}^2` at finite level `n : ℕ`:
`3 p^2 (1 + (1 - p)^2) / ((1 + (1 - p)^2)^2 - 4 (1 - p)^2 cos^2(π / 3^(n + 1)))`. -/
noncomputable def maxSingValSq (p : ℝ) (n : ℕ) : ℝ :=
  3 * p ^ 2 * (1 + (1 - p) ^ 2) /
    ((1 + (1 - p) ^ 2) ^ 2 -
      4 * (1 - p) ^ 2 * (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2)

/-- Exact squared `L^2` norm of `maxSingVec n`: `∑ s, ‖maxSingVec n s‖^2 = 3^n > 0`. -/
theorem maxSingVec_norm_sq (n : ℕ) :
    ∑ s : ZMod (2 * 3 ^ n), ‖maxSingVec n s‖ ^ 2 = ((3 ^ n : ℕ) : ℝ) := by
  have hpt : ∀ s : ZMod (2 * 3 ^ n),
      ‖maxSingVec n s‖ ^ 2 = if s.val % 2 = 0 then (1 : ℝ) else 0 := by
    intro s
    unfold maxSingVec
    by_cases hs : s.val % 2 = 0
    · simp only [hs, ↓reduceIte, norm_mul, e3_norm, eL_norm, mul_one, one_pow]
    · simp only [hs, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  simp_rw [hpt, ← Finset.sum_filter]
  have hbij :
      (Finset.univ : Finset (ZMod (3 ^ n))).image
          (fun j : ZMod (3 ^ n) => ((2 * j.val : ℕ) : ZMod (2 * 3 ^ n))) =
        (Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun s => s.val % 2 = 0) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j, rfl⟩
      have hlt : 2 * j.val < 2 * 3 ^ n := by have := ZMod.val_lt j; omega
      rw [ZMod.val_natCast_of_lt hlt]; omega
    · intro h0
      have hlt : s.val / 2 < 3 ^ n := by have := ZMod.val_lt s; omega
      refine ⟨((s.val / 2 : ℕ) : ZMod (3 ^ n)), ?_⟩
      rw [ZMod.val_natCast_of_lt hlt, show 2 * (s.val / 2) = s.val by omega, ZMod.natCast_zmod_val]
  have hcard :
      ((Finset.univ : Finset (ZMod (2 * 3 ^ n))).filter (fun s => s.val % 2 = 0)).card = 3 ^ n := by
    rw [← hbij, Finset.card_image_of_injective]
    · rw [Finset.card_univ, ZMod.card]
    · intro j₁ j₂ heq
      have h1 : 2 * j₁.val < 2 * 3 ^ n := by have := ZMod.val_lt j₁; omega
      have h2 : 2 * j₂.val < 2 * 3 ^ n := by have := ZMod.val_lt j₂; omega
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
      rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, show j₁.val = j₂.val by omega]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]

/-- **EXACT TWO-FREQUENCY SUPPORT OF `dftL (shellLift n (maxSingVec n))`**:
`dftL L (shellLift n (maxSingVec n)) k = 3^(n + 1)` if `k ∈ {1, 1 + 3^(n + 1)}`, and `0` everywhere else! -/
theorem dftL_shellLift_maxSingVec (n : ℕ) (k : ZMod (2 * 3 ^ (n + 1))) :
    dftL (2 * 3 ^ (n + 1)) (shellLift n (maxSingVec n)) k =
      if k = 1 ∨ k = 1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) then
        ((3 ^ (n + 1) : ℕ) : ℂ)
      else 0 := by
  let L := 2 * 3 ^ (n + 1)
  have h3ge : 3 ≤ 3 ^ (n + 1) := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hval1 : (1 : ZMod L).val = 1 := by
    have h1lt : 1 < L := by dsimp only [L]; omega
    simpa using ZMod.val_natCast_of_lt h1lt
  have hval_half1 : (1 + ((3 ^ (n + 1) : ℕ) : ZMod L)).val = 1 + 3 ^ (n + 1) := by
    have hnat : (1 + ((3 ^ (n + 1) : ℕ) : ZMod L)) = ((1 + 3 ^ (n + 1) : ℕ) : ZMod L) := by
      push_cast; rfl
    have hlt : 1 + 3 ^ (n + 1) < L := by dsimp only [L]; omega
    rw [hnat, ZMod.val_natCast_of_lt hlt]
  have h2ev : ∀ s : ZMod (2 * 3 ^ n), s.val % 2 = 0 → (2 : ZMod 3) ^ s.val = 1 := by
    intro s hs
    rw [show s.val = 2 * (s.val / 2) by omega, pow_mul]
    have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [h4, one_pow]
  rw [dftL_shellLift_eq]
  have hterm_simp : ∀ s : ZMod (2 * 3 ^ n),
      shellLift n (maxSingVec n) ((s.val : ℕ) : ZMod L) *
          eL L (-(k * ((s.val : ℕ) : ZMod L))) *
          (if (2 : ZMod 3) ^ s.val = (k.val : ZMod 3) then (3 : ℂ) else 0) =
        if s.val % 2 = 0 then
          eL L (-((k - 1) * ((s.val : ℕ) : ZMod L))) *
            (if (1 : ZMod 3) = (k.val : ZMod 3) then (3 : ℂ) else 0)
        else 0 := by
    intro s
    unfold shellLift maxSingVec
    have hproj : projShell n ((s.val : ℕ) : ZMod L) = s := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    rw [hproj]
    by_cases hs : s.val % 2 = 0
    · simp only [hs, ↓reduceIte, h2ev s hs]
      have he3c :
          e3 (n + 2) (twoPowMod (n + 1) ((s.val : ℕ) : ZMod L)) *
              e3 (n + 2) (-(twoPowMod (n + 1) ((s.val : ℕ) : ZMod L))) = 1 := by
        rw [← e3_add, add_neg_cancel, e3_zero]
      have heLc :
          eL L ((s.val : ℕ) : ZMod L) * eL L (-(k * ((s.val : ℕ) : ZMod L))) =
            eL L (-((k - 1) * ((s.val : ℕ) : ZMod L))) := by
        rw [← eL_add]; congr 1; ring
      calc e3 (n + 2) (twoPowMod (n + 1) ((s.val : ℕ) : ZMod L)) *
            (e3 (n + 2) (-(twoPowMod (n + 1) ((s.val : ℕ) : ZMod L))) * eL L ((s.val : ℕ) : ZMod L)) *
            eL L (-(k * ((s.val : ℕ) : ZMod L))) *
            (if (1 : ZMod 3) = (k.val : ZMod 3) then (3 : ℂ) else 0)
          = (e3 (n + 2) (twoPowMod (n + 1) ((s.val : ℕ) : ZMod L)) *
              e3 (n + 2) (-(twoPowMod (n + 1) ((s.val : ℕ) : ZMod L)))) *
            (eL L ((s.val : ℕ) : ZMod L) * eL L (-(k * ((s.val : ℕ) : ZMod L)))) *
            (if (1 : ZMod 3) = (k.val : ZMod 3) then (3 : ℂ) else 0) := by ring
        _ = eL L (-((k - 1) * ((s.val : ℕ) : ZMod L))) *
            (if (1 : ZMod 3) = (k.val : ZMod 3) then (3 : ℂ) else 0) := by
            rw [he3c, heLc, one_mul]
    · simp only [hs, ↓reduceIte, mul_zero, zero_mul]
  dsimp only [L] at hterm_simp ⊢
  simp_rw [hterm_simp]
  by_cases hk1 : k.val % 3 = 1
  · have hkZ : (1 : ZMod 3) = (k.val : ZMod 3) := by rw [← ZMod.natCast_mod, hk1]; rfl
    simp only [hkZ, ↓reduceIte]
    -- Reindex the even `s` sum via `j : ZMod (3^n) ↦ 2 * j`
    have hev_sum :
        ∑ s : ZMod (2 * 3 ^ n),
            (if s.val % 2 = 0 then eL L (-((k - 1) * ((s.val : ℕ) : ZMod L))) * 3 else 0) =
          3 * ∑ j : ZMod (3 ^ n), e3 n ((-((k.val / 3 : ℕ) : ZMod (3 ^ n))) * j) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine (Finset.sum_bij (fun (j : ZMod (3 ^ n)) _ => ((2 * j.val : ℕ) : ZMod (2 * 3 ^ n)))
        ?_ ?_ ?_ ?_).symm
      · intro j _
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt : 2 * j.val < 2 * 3 ^ n := by have := ZMod.val_lt j; omega
        rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro j₁ _ j₂ _ heq
        have h1 : 2 * j₁.val < 2 * 3 ^ n := by have := ZMod.val_lt j₁; omega
        have h2 : 2 * j₂.val < 2 * 3 ^ n := by have := ZMod.val_lt j₂; omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
        rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, show j₁.val = j₂.val by omega]
      · intro s hs
        have h0 : s.val % 2 = 0 := (Finset.mem_filter.mp hs).2
        have hlt : s.val / 2 < 3 ^ n := by have := ZMod.val_lt s; omega
        refine ⟨((s.val / 2 : ℕ) : ZMod (3 ^ n)), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt hlt, show 2 * (s.val / 2) = s.val by omega, ZMod.natCast_zmod_val]
      · intro j _
        have hlt : 2 * j.val < 2 * 3 ^ n := by have := ZMod.val_lt j; omega
        rw [ZMod.val_natCast_of_lt hlt, mul_comm (3 : ℂ)]
        congr 1
        set q := k.val / 3
        have hksub : k - 1 = ((3 * q : ℕ) : ZMod L) := by
          have hnat : 3 * q + 1 = k.val := by omega
          have hcast : ((3 * q + 1 : ℕ) : ZMod L) = k := by rw [hnat, ZMod.natCast_zmod_val]
          push_cast at hcast ⊢
          linear_combination -hcast
        have harg : (k - 1) * ((2 * j.val : ℕ) : ZMod L) = ((6 * (q * j.val) : ℕ) : ZMod L) := by
          rw [hksub]; push_cast; ring
        have hpos_e : eL L ((6 * (q * j.val) : ℕ) : ZMod L) = e3 n ((q : ZMod (3 ^ n)) * j) := by
          rw [eL_natCast]
          have hjcast : ((q : ZMod (3 ^ n)) * j) = ((q * j.val : ℕ) : ZMod (3 ^ n)) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hjcast, e3_natCast]
          congr 1
          have hL6 : ((L : ℕ) : ℂ) = 6 * ((3 ^ n : ℕ) : ℂ) := by
            have : L = 6 * 3 ^ n := by dsimp only [L]; rw [pow_succ']; ring
            exact_mod_cast this
          have h3ne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
          rw [hL6]; push_cast; field_simp [h3ne]
        rw [harg, ← eL_conj, hpos_e, e3_conj]
        congr 1; ring
    dsimp only [L] at hev_sum
    rw [hev_sum, sum_e3_eq]
    have hiff : (-((k.val / 3 : ℕ) : ZMod (3 ^ n)) = 0) ↔
        (k = 1 ∨ k = 1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))) := by
      rw [neg_eq_zero, ZMod.natCast_eq_zero_iff]
      have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have hqlt : k.val / 3 < 2 * 3 ^ n := by
        have := ZMod.val_lt k
        omega
      constructor
      · rintro ⟨c, hc⟩
        have hc_lt : c < 2 := by nlinarith [Nat.pow_pos (show 0 < 3 by decide) (n := n)]
        have hc_cases : c = 0 ∨ c = 1 := by omega
        rcases hc_cases with rfl | rfl
        · left
          have hkv : k.val = 1 := by omega
          rw [← ZMod.natCast_zmod_val k, hkv]; simp
        · right
          have hkv : k.val = 1 + 3 ^ (n + 1) := by omega
          rw [← ZMod.natCast_zmod_val k, hkv]; push_cast; rfl
      · rintro (rfl | rfl)
        · rw [hval1]; exact ⟨0, by simp⟩
        · rw [hval_half1]
          refine ⟨1, ?_⟩
          omega
    by_cases hcond : k = 1 ∨ k = 1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))
    · have h0 := hiff.mpr hcond
      simp only [hcond, h0, ↓reduceIte]
      have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      rw [h3p]; push_cast; rfl
    · have hne : -((k.val / 3 : ℕ) : ZMod (3 ^ n)) ≠ 0 := fun h0 => hcond (hiff.mp h0)
      simp only [hcond, hne, ↓reduceIte, mul_zero]
  · have hkZ : (1 : ZMod 3) ≠ (k.val : ZMod 3) := by
      intro heq
      have hv := congrArg ZMod.val heq
      have h1v : (1 : ZMod 3).val = 1 := by decide
      rw [h1v, ZMod.val_natCast] at hv
      exact hk1 hv.symm
    have hnot : ¬ (k = 1 ∨ k = 1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))) := by
      rintro (rfl | rfl)
      · rw [hval1] at hk1; omega
      · rw [hval_half1] at hk1
        have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
        omega
    simp only [hkZ, hnot, ↓reduceIte, mul_zero]
    exact Finset.sum_eq_zero fun _ _ => by split_ifs <;> rfl

private theorem cos_sq_le_cos_sq_pi_div_three_pow (n : ℕ) (k : ZMod (2 * 3 ^ (n + 1)))
    (hk : k.val % 3 ≠ 0) :
    (Real.cos (2 * Real.pi * (k.val : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 ≤
      (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 := by
  let h := 3 ^ (n + 1)
  have hh_ge3 : 3 ≤ h := by
    dsimp only [h]
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hk_lt : k.val < 2 * h := ZMod.val_lt k
  have hk_ne0 : k.val ≠ 0 := by intro h0; rw [h0] at hk; exact hk rfl
  have hk_neh : k.val ≠ h := by
    intro heq
    apply hk
    rw [heq]
    dsimp only [h]
    rw [pow_succ']
    omega
  have hα_pos : 0 < Real.pi / (h : ℝ) := div_pos hpi_pos hh_pos
  have hα_le : Real.pi / (h : ℝ) ≤ Real.pi / 2 := by
    have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast (show 2 ≤ h by omega)
    exact div_le_div_of_nonneg_left hpi_pos.le (by norm_num) hh2
  have hcosα_nn : 0 ≤ Real.cos (Real.pi / (h : ℝ)) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα_le⟩
  have hθ_eq : 2 * Real.pi * (k.val : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ) =
      Real.pi * (k.val : ℝ) / (h : ℝ) := by
    change 2 * Real.pi * (k.val : ℝ) / ((2 * h : ℕ) : ℝ) = _
    push_cast; field_simp [hh_pos.ne']
  rw [hθ_eq]
  have hmid : ∀ m : ℕ, 1 ≤ m → m ≤ h - 1 →
      |Real.cos (Real.pi * (m : ℝ) / (h : ℝ))| ≤ Real.cos (Real.pi / (h : ℝ)) := by
    intro m hm1 hmle
    have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmleR : (m : ℝ) ≤ (h : ℝ) - 1 := by
      have : (m : ℝ) + 1 ≤ (h : ℝ) := by exact_mod_cast (show m + 1 ≤ h by omega)
      linarith
    have hθ_ge : Real.pi / (h : ℝ) ≤ Real.pi * (m : ℝ) / (h : ℝ) := by
      rw [div_le_div_iff_of_pos_right hh_pos]; nlinarith
    have hθ_le : Real.pi * (m : ℝ) / (h : ℝ) ≤ Real.pi - Real.pi / (h : ℝ) := by
      have h1 : Real.pi * (m : ℝ) ≤ Real.pi * ((h : ℝ) - 1) := by nlinarith
      have h2 : Real.pi * ((h : ℝ) - 1) / (h : ℝ) = Real.pi - Real.pi / (h : ℝ) := by
        field_simp [hh_pos.ne']
      calc Real.pi * (m : ℝ) / (h : ℝ)
          ≤ Real.pi * ((h : ℝ) - 1) / (h : ℝ) := div_le_div_of_nonneg_right h1 hh_pos.le
        _ = Real.pi - Real.pi / (h : ℝ) := h2
    have hupper : Real.cos (Real.pi * (m : ℝ) / (h : ℝ)) ≤ Real.cos (Real.pi / (h : ℝ)) :=
      Real.antitoneOn_cos
        ⟨hα_pos.le, by linarith⟩
        ⟨by linarith, by linarith⟩
        hθ_ge
    have hlower : -(Real.cos (Real.pi / (h : ℝ))) ≤ Real.cos (Real.pi * (m : ℝ) / (h : ℝ)) := by
      rw [← Real.cos_pi_sub]
      exact Real.antitoneOn_cos
        ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩
        hθ_le
    exact abs_le.mpr ⟨hlower, hupper⟩
  have habs : |Real.cos (Real.pi * (k.val : ℝ) / (h : ℝ))| ≤ Real.cos (Real.pi / (h : ℝ)) := by
    by_cases hlt : k.val < h
    · exact hmid k.val (by omega) (by omega)
    · have hgt : h < k.val := by omega
      let m := 2 * h - k.val
      have hm_eq : Real.pi * (k.val : ℝ) / (h : ℝ) = 2 * Real.pi - Real.pi * (m : ℝ) / (h : ℝ) := by
        have hmR : (m : ℝ) = 2 * (h : ℝ) - (k.val : ℝ) := by
          dsimp only [m]
          have : k.val + (2 * h - k.val) = 2 * h := by omega
          have hR : (k.val : ℝ) + ((2 * h - k.val : ℕ) : ℝ) = 2 * (h : ℝ) := by exact_mod_cast this
          linarith
        rw [hmR]; field_simp [hh_pos.ne']; ring
      rw [hm_eq, Real.cos_two_pi_sub]
      exact hmid m (by omega) (by omega)
  have hsq : |Real.cos (Real.pi * (k.val : ℝ) / (h : ℝ))| ^ 2 ≤ (Real.cos (Real.pi / (h : ℝ))) ^ 2 := by
    nlinarith [abs_nonneg (Real.cos (Real.pi * (k.val : ℝ) / (h : ℝ)))]
  rwa [sq_abs] at hsq

/-- **EXACT FINITE-`n` TOP SINGULAR VALUE & SINGULAR VECTOR THEOREM (`[IO1]`, ALL `p ∈ (0, 1), n : ℕ`)**:
1. For EVERY `f : ZMod (2 · 3^n) → ℂ`, `∑ t, ‖shellOpP p n f t‖^2 ≤ maxSingValSq p n · ∑ s, ‖f s‖^2`;
2. **EXACT ATTAINMENT**: `∑ t, ‖shellOpP p n (maxSingVec n) t‖^2 = maxSingValSq p n · ∑ s, ‖maxSingVec n s‖^2`;
3. `0 < ∑ s, ‖maxSingVec n s‖^2` (`= 3^n`). -/
theorem shellOpP_exact_top_singular_value {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (∀ f : ZMod (2 * 3 ^ n) → ℂ,
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n f t‖ ^ 2 ≤
        maxSingValSq p n * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2) ∧
    ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n (maxSingVec n) t‖ ^ 2 =
      maxSingValSq p n * ∑ s : ZMod (2 * 3 ^ n), ‖maxSingVec n s‖ ^ 2 ∧
    0 < ∑ s : ZMod (2 * 3 ^ n), ‖maxSingVec n s‖ ^ 2 := by
  let L := 2 * 3 ^ (n + 1)
  let r := 1 - p
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hden_alpha_pos :
      0 < (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 := by
    have hc_sq : (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 ≤ 1 := by
      nlinarith [Real.neg_one_le_cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ)),
        Real.cos_le_one (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))]
    have hmin : (1 + r ^ 2) ^ 2 - 4 * r ^ 2 = p ^ 2 * (2 - p) ^ 2 := by dsimp only [r]; ring
    have h2p_pos : 0 < 2 - p := by linarith
    have hp2 : 0 < p ^ 2 * (2 - p) ^ 2 := by positivity
    nlinarith
  -- Part 1: Sharp upper bound for ALL `f`
  have hub : ∀ f : ZMod (2 * 3 ^ n) → ℂ,
      ∑ t : ZMod L, ‖shellOpP p n f t‖ ^ 2 ≤
        maxSingValSq p n * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by
    intro f
    have hsym := shellOpP_norm_sq_symmetrized hp0 hp1 n f
    dsimp only [L, r] at hsym ⊢
    rw [hsym]
    have hterm : ∀ k : ZMod L,
        ‖dftL L (shellLift n f) k‖ ^ 2 *
          (p ^ 2 * (1 + r ^ 2) /
            ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2)) ≤
        ‖dftL L (shellLift n f) k‖ ^ 2 * (maxSingValSq p n / 3) := by
      intro k
      by_cases hk : k.val % 3 = 0
      · have hz := (shellLift_dft_dirichlet_decomp n f k).1 hk
        dsimp only [L]
        rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        unfold maxSingValSq
        have h3eq :
            3 * p ^ 2 * (1 + (1 - p) ^ 2) /
                ((1 + (1 - p) ^ 2) ^ 2 -
                  4 * (1 - p) ^ 2 * (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2) / 3 =
              p ^ 2 * (1 + r ^ 2) /
                ((1 + r ^ 2) ^ 2 -
                  4 * r ^ 2 * (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2) := by
          dsimp only [r]; ring
        rw [h3eq]
        have hcsq := cos_sq_le_cos_sq_pi_div_three_pow n k hk
        have hden_le :
            (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 ≤
              (1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2 := by
          dsimp only [L]; nlinarith
        exact div_le_div_of_nonneg_left (by positivity) hden_alpha_pos hden_le
    have hsum_le :
        ∑ k : ZMod L, ‖dftL L (shellLift n f) k‖ ^ 2 *
          (p ^ 2 * (1 + r ^ 2) /
            ((1 + r ^ 2) ^ 2 - 4 * r ^ 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (L : ℝ))) ^ 2)) ≤
        (maxSingValSq p n / 3) * ∑ k : ZMod L, ‖dftL L (shellLift n f) k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_comm (maxSingValSq p n / 3)]
      exact hterm k
    rw [dftL_plancherel L (shellLift n f), sum_norm_sq_shellLift] at hsum_le
    dsimp only [L, r] at hsum_le hLpos
    have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (((2 * 3 ^ (n + 1) : ℕ) : ℝ)⁻¹))
    have heq :
        (((2 * 3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
          (maxSingValSq p n / 3 *
            (((2 * 3 ^ (n + 1) : ℕ) : ℝ) * (3 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2))) =
          maxSingValSq p n * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by
      field_simp [hLpos.ne']
    rwa [heq] at hmul
  -- Part 2: Exact attainment at `maxSingVec n`
  have hattain :
      ∑ t : ZMod L, ‖shellOpP p n (maxSingVec n) t‖ ^ 2 =
        maxSingValSq p n * ∑ s : ZMod (2 * 3 ^ n), ‖maxSingVec n s‖ ^ 2 := by
    have hsym := shellOpP_norm_sq_symmetrized hp0 hp1 n (maxSingVec n)
    dsimp only [L, r] at hsym ⊢
    rw [hsym, maxSingVec_norm_sq]
    let k1 : ZMod (2 * 3 ^ (n + 1)) := 1
    let k2 : ZMod (2 * 3 ^ (n + 1)) := 1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))
    have h3ge : 3 ≤ 3 ^ (n + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hk1_val : k1.val = 1 := by
      dsimp only [k1]
      simpa using ZMod.val_natCast_of_lt (show 1 < 2 * 3 ^ (n + 1) by omega)
    have hk2_val : k2.val = 1 + 3 ^ (n + 1) := by
      dsimp only [k2]
      have hnat : (1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))) =
          ((1 + 3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) := by push_cast; rfl
      rw [hnat, ZMod.val_natCast_of_lt (by omega)]
    have hk12_ne : k1 ≠ k2 := by
      intro heq
      have hv := congrArg ZMod.val heq
      rw [hk1_val, hk2_val] at hv; omega
    have hcos_k1 :
        (Real.cos (2 * Real.pi * (k1.val : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 =
          (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 := by
      rw [hk1_val]
      congr 2
      push_cast; field_simp [show ((3 ^ (n + 1) : ℕ) : ℝ) ≠ 0 by positivity]
    have hcos_k2 :
        (Real.cos (2 * Real.pi * (k2.val : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 =
          (Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))) ^ 2 := by
      rw [hk2_val]
      have hang :
          2 * Real.pi * ((1 + 3 ^ (n + 1) : ℕ) : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ) =
            Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ) + Real.pi := by
        have h3ne : ((3 ^ (n + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast; field_simp [h3ne]
      rw [hang, Real.cos_add_pi, neg_sq]
    have hsum2 :
        ∑ k : ZMod (2 * 3 ^ (n + 1)),
          ‖dftL (2 * 3 ^ (n + 1)) (shellLift n (maxSingVec n)) k‖ ^ 2 *
            (p ^ 2 * (1 + (1 - p) ^ 2) /
              ((1 + (1 - p) ^ 2) ^ 2 - 4 * (1 - p) ^ 2 *
                (Real.cos (2 * Real.pi * (k.val : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ))) ^ 2)) =
        ∑ k ∈ ({k1, k2} : Finset (ZMod (2 * 3 ^ (n + 1)))),
          ‖dftL (2 * 3 ^ (n + 1)) (shellLift n (maxSingVec n)) k‖ ^ 2 *
            (p ^ 2 * (1 + (1 - p) ^ 2) /
              ((1 + (1 - p) ^ 2) ^ 2 - 4 * (1 - p) ^ 2 *
                (Real.cos (2 * Real.pi * (k.val : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ))) ^ 2)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro k _ hk_not
      have hcond : ¬ (k = 1 ∨ k = 1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))) := by
        intro hc
        apply hk_not
        rcases hc with rfl | rfl
        · exact Finset.mem_insert_self k1 {k2}
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k2)
      rw [dftL_shellLift_maxSingVec]
      simp only [hcond, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    rw [hsum2, Finset.sum_pair hk12_ne, dftL_shellLift_maxSingVec n k1, dftL_shellLift_maxSingVec n k2]
    have hc1 : k1 = 1 ∨ k1 = 1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) := Or.inl rfl
    have hc2 : k2 = 1 ∨ k2 = 1 + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) := Or.inr rfl
    simp only [hc1, hc2, ↓reduceIte, Complex.norm_natCast]
    rw [hcos_k1, hcos_k2]
    unfold maxSingValSq
    have h3p : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by
      rw [pow_succ']; push_cast; rfl
    have h2L : ((2 * 3 ^ (n + 1) : ℕ) : ℝ) = 6 * ((3 ^ n : ℕ) : ℝ) := by
      have : 2 * 3 ^ (n + 1) = 6 * 3 ^ n := by rw [pow_succ']; ring
      exact_mod_cast this
    have h3n_ne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
    rw [h3p, h2L]
    field_simp [h3n_ne, hden_alpha_pos.ne']
    ring
  refine ⟨hub, hattain, ?_⟩
  rw [maxSingVec_norm_sq]
  positivity

/-- **OPERATOR-NORM ILLUSION THEOREM (`[IO1]`)**:
1. For EVERY `p ∈ (0, 1)`, the exact finite-`n` squared operator norm `maxSingValSq p n` converges
   as `n → ∞` to `3 (1 + (1 - p)^2) / (2 - p)^2`;
2. Exact excess above `3/2`: `3 (1 + (1 - p)^2) / (2 - p)^2 = 3/2 + 3 p^2 / (2 (2 - p)^2) > 3/2`
   strictly for EVERY `p ∈ (0, 1)`;
3. Exact global infimum `= 3/2`: `∀ ε > 0, ∃ p ∈ (0, 1), 3 (1 + (1 - p)^2) / (2 - p)^2 < 3/2 + ε`;
4. **Explicit Finite-`n` Barrier (`> 3/2 > 1` ALWAYS)**: for EVERY `p ∈ (0, 1)`,
   `∃ N, ∀ n ≥ N, (3 / 2) · ‖maxSingVec n‖_2^2 < ‖shellOpP p n (maxSingVec n)‖_2^2`!
   Thus NO 1-step `L^2 → L^2` operator-norm bound can EVER prove `E_m → 0`, even in the
   exponentially decaying subcritical regime `p < 1/2`! -/
theorem operator_norm_illusion_theorem :
    (∀ p : ℝ, 0 < p → p < 1 →
      Filter.Tendsto (maxSingValSq p) Filter.atTop
        (nhds (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2))) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 = 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) ∧
      (3 / 2 : ℝ) < 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 < 3 / 2 + ε) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (3 / 2 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖maxSingVec n s‖ ^ 2 <
          ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n (maxSingVec n) t‖ ^ 2) := by
  have hlim : ∀ p : ℝ, 0 < p → p < 1 →
      Filter.Tendsto (maxSingValSq p) Filter.atTop
        (nhds (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2)) := by
    intro p hp0 hp1
    have hinv3 : Filter.Tendsto (fun n : ℕ => Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ))
        Filter.atTop (nhds 0) := by
      have hrew : (fun n : ℕ => Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ)) =
          fun n => (Real.pi / 3) * (1 / 3 : ℝ) ^ n := by
        ext n
        rw [pow_succ']
        push_cast
        rw [div_pow, one_pow]
        ring
      rw [hrew]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) < 1)).const_mul (Real.pi / 3)
    have hcos_one :
        Filter.Tendsto (fun n : ℕ => Real.cos (Real.pi / ((3 ^ (n + 1) : ℕ) : ℝ)))
          Filter.atTop (nhds 1) := by
      have hcomp := (Real.continuous_cos.tendsto 0).comp hinv3
      simpa [Function.comp_def, Real.cos_zero] using hcomp
    have h2p_pos : 0 < 2 - p := by linarith
    have hden_lim :
        (1 + (1 - p) ^ 2) ^ 2 - 4 * (1 - p) ^ 2 * (1 : ℝ) ^ 2 = p ^ 2 * (2 - p) ^ 2 := by ring
    have hden_ne : (1 + (1 - p) ^ 2) ^ 2 - 4 * (1 - p) ^ 2 * (1 : ℝ) ^ 2 ≠ 0 := by
      rw [hden_lim]; positivity
    have hq :
        Filter.Tendsto (maxSingValSq p) Filter.atTop
          (nhds (3 * p ^ 2 * (1 + (1 - p) ^ 2) /
            ((1 + (1 - p) ^ 2) ^ 2 - 4 * (1 - p) ^ 2 * (1 : ℝ) ^ 2))) := by
      unfold maxSingValSq
      exact Filter.Tendsto.div tendsto_const_nhds
        (tendsto_const_nhds.sub ((hcos_one.pow 2).const_mul (4 * (1 - p) ^ 2)))
        hden_ne
    have heq_lim :
        3 * p ^ 2 * (1 + (1 - p) ^ 2) /
            ((1 + (1 - p) ^ 2) ^ 2 - 4 * (1 - p) ^ 2 * (1 : ℝ) ^ 2) =
          3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 := by
      rw [hden_lim]
      have hp_ne : p ≠ 0 := hp0.ne'
      have h2p_ne : 2 - p ≠ 0 := by linarith
      field_simp [hp_ne, h2p_ne]
    rwa [heq_lim] at hq
  have hexcess : ∀ p : ℝ, 0 < p → p < 1 →
      3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 = 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) ∧
      (3 / 2 : ℝ) < 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 := by
    intro p hp0 hp1
    have h2p : 2 - p ≠ 0 := by linarith
    have halg :
        3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 = 3 / 2 + 3 * p ^ 2 / (2 * (2 - p) ^ 2) := by
      field_simp [h2p]; ring
    refine ⟨halg, ?_⟩
    rw [halg]
    have hpos : 0 < 3 * p ^ 2 / (2 * (2 - p) ^ 2) := by positivity
    linarith
  have hinf : ∀ ε : ℝ, 0 < ε → ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 < 3 / 2 + ε := by
    intro ε hε
    let p : ℝ := min (1 / 2) (ε / 2)
    have hp0 : 0 < p := lt_min (by norm_num) (by linarith)
    have hp_le_half : p ≤ 1 / 2 := min_le_left _ _
    have hp_le_eps : p ≤ ε / 2 := min_le_right _ _
    have hp1 : p < 1 := by linarith
    refine ⟨p, hp0, hp1, ?_⟩
    rw [(hexcess p hp0 hp1).1]
    have h2p_ge : (3 / 2 : ℝ) ≤ 2 - p := by linarith
    have hden_ge : (9 / 2 : ℝ) ≤ 2 * (2 - p) ^ 2 := by nlinarith
    have hp_sq_lt : p ^ 2 < p := by nlinarith
    have hfrac_lt : 3 * p ^ 2 / (2 * (2 - p) ^ 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hbarrier : ∀ p : ℝ, 0 < p → p < 1 →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (3 / 2 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖maxSingVec n s‖ ^ 2 <
          ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n (maxSingVec n) t‖ ^ 2 := by
    intro p hp0 hp1
    have hgt := (hexcess p hp0 hp1).2
    have hev := (hlim p hp0 hp1).eventually (Ioi_mem_nhds hgt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun n hn => ?_⟩
    have hspec := shellOpP_exact_top_singular_value hp0 hp1 n
    rw [hspec.2.1]
    exact mul_lt_mul_of_pos_right (hN n hn) hspec.2.2
  exact ⟨hlim, hexcess, hinf, hbarrier⟩

end OperatorNormIllusion

/-!
## §4. `51`-Point `{4, 8, ..., 204}` Tight `4ℤ` Witness Ladder (`[IO4A]`)
-/

section FiftyOnePointLadder204

open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneParityCollisionDoubleExpTraceNegOneSpikeAndFiftyPointLadder

private def fastPow12W5bAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, e, cur, acc =>
      if e == 0 then acc
      else fastPow12W5bAux fuel (e / 2) (cur * cur) (if e % 2 == 1 then acc * cur else acc)

private def fastPow12W5b (b e : ℕ) : ℕ := fastPow12W5bAux 12 e b 1

private theorem fastPow12W5b_eq (b e : ℕ) (he : e < 4096) : fastPow12W5b b e = b ^ e := by
  have haux : ∀ fuel e cur acc : ℕ, e < 2 ^ fuel →
      fastPow12W5bAux fuel e cur acc = acc * cur ^ e := by
    intro fuel
    induction fuel with
    | zero =>
        intro e cur acc hlt
        have he0 : e = 0 := by omega
        subst he0; simp [fastPow12W5bAux]
    | succ fuel ih =>
        intro e cur acc hlt
        unfold fastPow12W5bAux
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
  unfold fastPow12W5b
  rw [haux 12 e b 1 he, one_mul]

private def chunksLen19 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen19 rest

private def chunksLast19 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast19 mid oNext rest

private def trajCheckLoop19 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o, _ => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o, p3o =>
      let odd := Nat.beq (cur % 2) 1
      let cur' := if odd then (Nat.add (Nat.mul 3 cur) 1) / 2 else cur / 2
      let o' := if odd then Nat.add o 1 else o
      let p2' := Nat.mul 2 p2t
      let p3' := if odd then Nat.mul 3 p3o else p3o
      let survHere := Nat.ble p2' p3'
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop19 rem (Nat.add t 1) r0 p2' cur' o' p3'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private def trajCheckChunks19 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop19 k t r0 (fastPow12W5b 2 t) cur o (fastPow12W5b 3 o)
      res.1 && res.2.1 && Nat.beq res.2.2.1 mid && Nat.beq res.2.2.2 oNext &&
        trajCheckChunks19 r0 (Nat.add t k) mid oNext rest

private theorem trajCheckLoop19_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop19 rem t r₀ (2 ^ t) cur o (3 ^ o)
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop19, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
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
        simp only [trajCheckLoop19, hbo, ↓reduceIte, hstep, hpow, hpow3, hadd1, haddo]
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
        simp only [trajCheckLoop19, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow, hadd1]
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

private theorem trajCheckChunks19_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen19 chunks < 4096 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks19 r₀ t cur o chunks = true →
      let K := t + chunksLen19 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast19 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast19 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen19, chunksLast19] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen19] at hlt
      dsimp only [trajCheckChunks19] at hchk
      have ho_lt : o < 4096 := by have := compOddCount_le t r₀; omega
      rw [fastPow12W5b_eq 2 t (by omega), fastPow12W5b_eq 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid_b⟩, hoNext_b⟩, hrest⟩
      have hmid := Nat.eq_of_beq_eq_true hmid_b
      have hoNext := Nat.eq_of_beq_eq_true hoNext_b
      have s := trajCheckLoop19_sound k t r₀ cur o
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
      have hlen_eq : t + (k + chunksLen19 rest) = t + k + chunksLen19 rest := by omega
      simpa only [chunksLen19, chunksLast19, hlen_eq] using hrec

private theorem trajCheckChunks19_sound {r₀ K endVal oEnd : ℕ} {chunks : List (ℕ × ℕ × ℕ)}
    (hK : chunksLen19 chunks = K) (hKlt : K < 4096)
    (hEnd : chunksLast19 r₀ 0 chunks = (endVal, oEnd))
    (hchk : trajCheckChunks19 r₀ 0 r₀ 0 chunks = true) :
    IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
      compIter K r₀ = endVal ∧ compOddCount K r₀ = oEnd := by
  have h := trajCheckChunks19_aux r₀ chunks 0 r₀ 0 (by omega) rfl rfl
    (fun j hj1 hj0 => by omega)
    (fun j hj0 => by
      have hj : j = 0 := Nat.le_zero.mp hj0
      rw [hj, compIter_zero])
    hchk
  rw [Nat.zero_add, hK, hEnd] at h
  exact h

private theorem witness_pair_from_chunks19 {d K oEnd oLo r₁ endVal : ℕ}
    {ca cb : List (ℕ × ℕ × ℕ)}
    (hrpos : 0 < r₁) (hKlt : K < 4096) (hoLolt : oLo < 4096)
    (hca_len : chunksLen19 ca = K) (hcb_len : chunksLen19 cb = K)
    (hca_last : chunksLast19 r₁ 0 ca = (endVal, oEnd))
    (hcb_last : chunksLast19 (r₁ + d) 0 cb = (endVal, oEnd))
    (hchkA : trajCheckChunks19 r₁ 0 r₁ 0 ca = true)
    (hchkB : trajCheckChunks19 (r₁ + d) 0 (r₁ + d) 0 cb = true)
    (hchkR : Nat.ble (r₁ + d + 1) (fastPow12W5b 2 K) = true)
    (hchkO : Nat.ble (fastPow12W5b 3 oLo + 1) (fastPow12W5b 2 K) = true) :
    0 < r₁ ∧ r₁ + d < 2 ^ K ∧
    IsCoeffSurv K r₁ ∧ IsCoeffSurv K (r₁ + d) ∧
    (∀ t ≤ K, r₁ ≤ compIter t r₁ ∧ r₁ + d ≤ compIter t (r₁ + d)) ∧
    compOddCount K r₁ = oEnd ∧ compOddCount K (r₁ + d) = oEnd ∧
    3 ^ oLo < 2 ^ K ∧
    compIter K r₁ = endVal ∧ compIter K (r₁ + d) = endVal ∧
    ∀ q : ℕ, compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + (r₁ + d)) := by
  have ⟨hsA, hndA, hendA, hoA⟩ := trajCheckChunks19_sound hca_len hKlt hca_last hchkA
  have ⟨hsB, hndB, hendB, hoB⟩ := trajCheckChunks19_sound hcb_len hKlt hcb_last hchkB
  have hR : r₁ + d < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkR)
    rwa [fastPow12W5b_eq 2 K hKlt] at h
  have hO : 3 ^ oLo < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkO)
    rwa [fastPow12W5b_eq 3 oLo hoLolt, fastPow12W5b_eq 2 K hKlt] at h
  refine ⟨hrpos, hR, hsA, hsB, fun t ht => ⟨hndA t ht, hndB t ht⟩, hoA, hoB, hO, hendA, hendB, ?_⟩
  intro q
  rw [add_comm (2 ^ K * q) r₁, add_comm (2 ^ K * q) (r₁ + d)]
  change _root_.compStep^[K] (r₁ + 2 ^ K * q) = _root_.compStep^[K] ((r₁ + d) + 2 ^ K * q)
  rw [compIter_add_pow_two, compIter_add_pow_two, hoA, hoB]
  change compIter K r₁ + 3 ^ oEnd * q = compIter K (r₁ + d) + 3 ^ oEnd * q
  rw [hendA, hendB]

def w204R1 : ℕ := 11901845184318563028926602283171737458886906422676624436132838331100931349624619843804861821601777341777696433712440764860920259827697862808972889491736161796218997000896148308532407271281908077039433205908196100183107341770260679994256597859794357699861944566460457576059522749601710326823674650195409678549458690217626424351427435776655038230067062442746711438898758918088682871684788628935470442371458132128116379
def w204End : ℕ := 33718103311045552857841624219551957457037425022204413610363315232458267124874085010512235685107908000639945562544591603826458187600369019411993445576486673148839360273352281831644806228686953571583549411499871755937542990249550039081232286472833292631349391938176357579942430010289080851562229064791490545789079398517958626916052712628295610266908120357452183253818480434366135924052649537644758915784792846161438386
private def w204ChunksA : List (ℕ × ℕ × ℕ) := [(80, 21203064494972760830373760785054630680131715941732400116570335340927831271952888469112372229304362362035701817373967679453750728431693782685967912372235195064744558524994283619170545896607346019863821930458774311958506788605992537239342767540347381725618594580548469540329818133701893237941831354078275816865128867239675893225055777957453975207010493598615046959849484477547564605546994843874723125300886831900437153, 51), (80, 12591043293867056645489666093796332116479811919172845626874474792701902210363574267047684026909360314070622455492705787261012824270350616016639680215616855466124690509039554643134070020853876415183370718600113796542187742425531268497620236012157356274535514382177574258818528492259783654318090380365604073640125440296199512936362114314267330424154385641718199472018993707166346088443925102420318474213811791961499515, 101), (80, 22430866717255379281800023518820152868368295560901508274169402618898309270127235579305665008127232163942562030406605492677706734594575033959392261520193805585641928336700848899946304918849669375031017585752849006916192377454367160014708546793448948333581718010099635633110002703944127161179022071281234035774806664529353526428321930504429678031896037403817409625849744187058717318300660124760121410148495756103738017, 152), (80, 13320150680241890787560648094753531344207469696734258190324602462306256912361415569970524458027112094882794774558498742770295063602215341147444035500837608259125608491200013329242005293583698298810633995903775448959466059124011350000381641985288821264582508592397703315060598106999033532092609414885774276378280585501651997315153956504288220608846047836654432171936145995517197311217677731293359792755967304679171963, 202), (80, 23729767072423438124538003455557537718972747096175483619756526396242703337731862742410191068912818146404032285786560770244243012045738241780859175326575587289956119892257840248589139468861457531847415856062338622871523244056399148917703433853672356095781075855685350915504076520373129619692152261625866622302696584280617483220193583148022115727208796602833628463174250409894315832243853737337668179367085356182102689, 253), (80, 14091478363097261722471038202839145198646492621053723117116655798939374375346324384502586282320386974681896746005577602470246875906614114998418622864117593368390925149647275619553659959555086192039867186027721885457436064812210948775464732723190243717776719436682342888059353897399059060962191957484345363066219288078788965009881831284732940385572436214177090079347745056750088140040522783324934984085799881871535835, 303), (80, 25103882627874321642854749781286398424312203231673097843849861471967240437194732192359937712954322249895713596493034543805265735616988813728435379413228712873402746207018758504998155401961537382055994754042685552112497401602833956408878149095709229339086967214404670918694451211376544490600982215358938058564922253861914365808059255633285138200545276117797892519427049734877614282991968075174723770409645232596236278, 354), (80, 14907471185906457233771350230321572918787487907226099832719234023897373695073310369492596288074044762929761308114674364225247672874640534885846722523284770417409074298452335894059807287895248761753037928418958950955385021067589761329978790297066224857909184114442235322095621889516774237507002205786440569167770924169246021611139483089856738579712921826138846073606984257780209454466453271076841739213915038971915371, 404), (80, 26557568857321680067668308635813970155445235348715182273289747728273298517011502890703929863232275340817211438805169760833925863237883216945301338109730055662931607816411717694303821559631887108346550952379777121574298859317474964768665682252477326558323266794001316659516394678229361148793394876877982810823006846637056476847578355727684193559900989784359815779696905878587000115807105369175929835225654535645843190, 455), (80, 15770715565274816258191393856446051054968515532352710559011105860519468050261679354965335665710879444201318033970528078403712098844666226156947429090847531669482883386022496495409702048046300114809057606885583168414054483084610953190992575813272783297034861288384583521771333179375521760830451879811107396797290508442242274166159247574017448142765720134808086964753900941858275300927339338585351412380599522418814059, 505), (80, 28095433446149131488121864748465167341118762978283640777500516876652055090031479097709951015706177700211275433246235891072977295665716989314857725923620898159339354287470838739663411490132829152243092960736190546683158305759152734247230921160604714292511086902749115029261275171018705289424624675980661526367849805069493975352220376126298277740877377070389369363245460459083940692569538968380077822252276026346065654, 556), (80, 16683947688990826128212646010251178524512515705898568093786102326638260522026664124123246226505032327906003142293026644367158475697695963442466269409841501618532290667157286613235202424038451281316407188502945082899376974747805295257360454221463427567860462583466088605305293048717465147252235371785216244229962725354405459388419474974749876182276614115611420392880890198321535489863076513732454184954526728038764537, 606), (80, 29722350896188214848348939840571934784272201028050404112855719724331620478077110135280749106570716143740293884417728407348440853815463618920531280789449177868786370568745609510155040391847090864341140176526766230188310838131861497044452394491241989923874276495050414176777564990667573684456041741695078111287379254192743460159453402516440888467444564012524568772107598819123698903462790199074015636355539292164776150, 657), (80, 17650062188800359857318684226276903679431577981776433152129860407336529753219711267970167740765174520415311437820893182076663618737778056832824132559573364398075266417437515674931677308447795918453772433748104545024947892466731198425920208088003149544875944802321911910712766977282028798050375542504777341872442341272323273289847975583283618512060804906583809031391691678190883375642777589319970706575264532218527353, 707), (80, 31443477976212717145016883273767487010957649424854304764265669196522446188113350168420756375171420396244962362043918465319034202996906556778511630878468522672526712102519260130452951456317032759465081724946203577241195737676948636734458820924956488250596690666817800732412928192509021548044163446473106303036060436082042667415268614730075948739085290093866441774131739930095668690731226128925921968524000075117091030, 758), (80, 18672121315393764988236237383854033075009015695144321633682436350794080571883072408415693465453571095379574711718522829719643519712345618652464192609007093898089924175553780648728645171528120031022006298497171798991330673863997122179494265234165938331484604366073369221145419040955927567569124484147603556255071573198636153317678829451099541417722314506050266475930467815339546992068414480154747109675269257994479211, 808), (80, 33264270067122127981717762609246288245045522438128611836403592904188950333839474714956954813185009944357917020130887234494452084541129255080950132929911401062128609796751325428315452078454288461256086665982573349020836817768964176436934886488375607691361618694234366868331304406762823383035667086132611137023046508813176801542529546268473544411546577335899733467643601961408609180228314188767323865563585556493172722, 859), (19, w204End, 871)]
private def w204ChunksB : List (ℕ × ℕ × ℕ) := [(80, 139113306151516283808082244510743431892344188293706277164817970171827500975282901245846274196465921457316239623790601944896058529240342908202635473074235114819789048482487494825377951627640797236326535685740018260759763040043917036827327897832219171501783599042978508654103936775218121534136355514107567634452110497959513535449590959178855531333195848500513323103572467657189571376993833170662058425099118504098770429543, 59), (80, 27536611683687252883685899747132578338741348667231013385974476371639060134065136922033284966850771006872451310162547556739835046679256797228390980631554062904414698143269506004534211135607427720006031761578448873037764592684636884204295456158588138172409169953822354904036121812572146851993663661859576109050954337927788334791823944005302651637625641398437702245305539237572798895426864198993236503105606389019799861031, 108), (80, 49056305510637514489296651435659674323121462391691598595608483527530602373768264211941489372774256742542383160499246212486144628558335599269190875944663852815798897272364756544182568857524226923192835460041480778125712729492700978952167591837272850005543217288087903129611575913525806101498521269892058836239502175325696162298740062013187705855756633802148674851733390537097414775123543692850385523994760218598875744062, 159), (80, 29131169537689015152395137383225973049781736226757822662239905585063783867334415851525536989705294151508672171959436750438635304098044951089460105640331849262707705770254429151052265577067548179498856549041556906874352271304212822450834651021826652105641946291573777150037528060006886334686536790355188342439299640492112918128241702874878338471546306618763243160024351292196110519633061198338577866757300495333349470584, 209), (80, 17299000195796686392788204519101444997131132633111927558802507742860930733206527939217029289237444428728539536338402801508053155781343178258246338813073603134378011401455965541221482672800002540716766159069444856073340444917114979561005803279327147593824404298794620817402471783352011492755578998725256767658665809940570145267521122114908122365135212723465715149654028548812956241705769374519160102758605224656753072827, 259), (80, 277362568620843402483397444946482894944958914260200432114207136090523705829941702860164405794912176822663773651627783949421869258469885625513873753834426590270038579720507326019674688983922761517920705822583649871458714063698748104747472334190553567096999168672218555065672262762505679496918824299164369781232394247254803198289504085177398465609222262003647664031801665952011984860417609944184695291760799074877442972979, 312), (80, 494119721764450272896310039945060180185737096209021584860496823352731193525303913742220654004079924844697330719772398925719045474149190820616793572990580755487186253592750223653878692776808940291008144743822179722230286355748580763995948608650844761081248775681127137692662883193524525208499132944909977806733364722764060462200030328629951375201332669826615918459882619931596081932130907623664087972973047113191723741546, 363), (80, 213905917651751465546862363719312829905400216744411934472403846120139192694853288673984901326119677417116192542335807787552205910044639693507270237741418505235753988064582811676626027211931150224259498202356299024076380816491886199476061973945105633327227097304008991508865123599840468473983886499624497588015412388208563424218230606884426985203612801981536471397501771665352251902659872606527391969698720000109391255553913, 419), (80, 381072085679805056374726267462591527061259225611826719927483174206454831003835972908941854142042638263779470934751572017418244656495105156808952987512072363812228987918164810905819965303752902352163583386458850598197307922552531744293860388732347678394010631163313050624951412213208027793449585302598625700097918702758386140033555001549457818761018231623729051160003390639598156070705384881506083844178240946110392013341680, 470), (80, 103471664823768069469993735092142540971648430407766133977671865550868229877766878247927567302729080033404847620880634722406755080519855109815732082265050655283477197895693599506383055137231775053262226958776311167964611463518132463886102289910882731211845724913091252486341716989882798272808594783440675630387023025889551560804170823333128477264685889804475858575750344079532144249384273400458490616629113466589839790375, 513), (80, 20481570982242716854840839401631106991675578211168774126797876803079348160632948262230554290449803543454019790836505964592200448540307685210531282198319634758158389275566241441214626976306832451985214768376682908532022404898422343266231341526080836719240582352104104856331469599672636155990551388789902252722162507895661108031768654196071444473099607884313850265805940674672192764883193907949076732421909223206281989223, 562), (80, 36487793595822936742401056824419327433108871848800168421110205788357875761672314439457539497366505701130428872194849271230975586350861072048673731199323364039730119689072985823145387701372092952238982521255940896300937443773450180727847313382340516090910831670040335779802675897545096277040638758094267926130928480350084739682473391769777979210638955070842176399230506863729198116330548335532877302495549954220778233407, 613), (80, 195008344229890877620017394293992464119609910945038701384446377111339761956663919597576994888210468619080068175664716080613120441883256803737605733259576055997107377301539943996127220010908763160942220698192113236265507408983143282108652160257038695890539128084025767413837603903769950943716089867261407488156495286758589842106173773910368669234903784486173695713797955852270588505619366496124616590128693295893097142941, 665), (80, 38600686006906387007955962402867588346916861046145059303708004710844990570291508543050756849053436676148286114514293389201663334179520610293386377907786947938590607654935846781075578273575329673658400312607104639969561040824741130957487495088462888054643691282678021348728821379315796981336171311457948046675031400362570998684897522600641273685876980330698790351653629700203461942530754587842775935280103531961919445069, 714), (80, 68766886333977212396151923719729494092964379292156364519449018532794589813403896818336194192499896406587732685790049683652727801954234639674604936731210659084815919368209621905300604834965350644950133732457347223426495078299486668538261441362879839804054962488330530201787073957017230125572585457436683484739864173711427313637192460414676099892379529435285908160026115227119227426629191543960991345161988164281078233650, 765), (80, 1512441826546894964047135228092176679075730271306690052328277344414320526322528865081671170701739258725745551649200349207291125096699995110849599601329574605745283858219856232547020258893777722512782510178270915718297784582983766896539035483967441004850252953651942906912778942317430132973099083215955888056660797429089528418731985185539062854835507474990071584550367893042503306357541572892534515883696809897552817895, 812), (80, 2694405875436892366519138771348949347848687317488417558748691025239304977040997451911513339867985805492991278630601865994050618847831469661556960767322823486032417393536857359693551618354797365361743019944588441270687782239286098291391725805558424223000291114232983716334835656947788694025889033976741502098866767213867320924944893247746357097335272764207878410879131758874097343598493449290153233110650430075946991077, 863), (19, w204End, 871)]

private theorem w204_chkA : trajCheckChunks19 w204R1 0 w204R1 0 w204ChunksA = true := by decide +kernel
private theorem w204_chkB : trajCheckChunks19 (w204R1 + 204) 0 (w204R1 + 204) 0 w204ChunksB = true := by decide +kernel
private theorem w204_chkR : Nat.ble (w204R1 + 204 + 1) (fastPow12W5b 2 1379) = true := by decide +kernel
private theorem w204_chkO : Nat.ble (fastPow12W5b 3 870 + 1) (fastPow12W5b 2 1379) = true := by decide +kernel

/-- Explicit `d = +204` non-dropping `S_{1379}` collision witness (`o = 871 = MIN_O[1379]` tight!). -/
theorem witness_d204_s1379 :
    0 < w204R1 ∧ w204R1 + 204 < 2 ^ 1379 ∧
    IsCoeffSurv 1379 w204R1 ∧ IsCoeffSurv 1379 (w204R1 + 204) ∧
    (∀ t ≤ 1379, w204R1 ≤ compIter t w204R1 ∧ w204R1 + 204 ≤ compIter t (w204R1 + 204)) ∧
    compOddCount 1379 w204R1 = 871 ∧ compOddCount 1379 (w204R1 + 204) = 871 ∧
    3 ^ 870 < 2 ^ 1379 ∧
    compIter 1379 w204R1 = w204End ∧ compIter 1379 (w204R1 + 204) = w204End ∧
    ∀ q : ℕ, compIter 1379 (2 ^ 1379 * q + w204R1) = compIter 1379 (2 ^ 1379 * q + (w204R1 + 204)) :=
  witness_pair_from_chunks19 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w204_chkA w204_chkB w204_chkR w204_chkO

/-- **Complete `51`-Point `{4, 8, ..., 204}` `4ℤ` Witness Ladder**:
extends `four_z_witness_50pt_200` (`d = 4..200`, `50` points) with the new TIGHT certified
witness `d = +204 (S_{1379}, o = 871 = MIN_O[1379])`. -/
theorem four_z_witness_51pt_204 :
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
    (IsCoeffSurv 1379 w204R1 ∧ IsCoeffSurv 1379 (w204R1 + 204) ∧ compIter 1379 w204R1 = compIter 1379 (w204R1 + 204)) := by
  rcases four_z_witness_50pt_200 with
    ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50⟩
  have h204 := witness_d204_s1379
  exact ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50,
    ⟨h204.2.2.1, h204.2.2.2.1, h204.2.2.2.2.2.2.2.2.1.trans h204.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end FiftyOnePointLadder204

/-!
## §5. Master Capstone
-/

section MasterCapstone

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder

/-- **PHASE 24 WALL 1 WAVE 5B MASTER CAPSTONE**:
synthesizes:
1. Uniqueness of Collatz `(3, 2)` as the SOLE `L^2`-critical integer `(a, b)` Syracuse system
   (`∀ a ≥ 3, b ≥ 2, 1 ≤ Λ(a, b) ∧ (Λ(a, b) = 1 ↔ a = 3 ∧ b = 2)`), plus exact `(3, p)` trichotomy;
2. Exact `p`-parameterized shell operator `shellOpP` (`shellOpP (1/2) = shellOp`), exact double-exponential
   Gram trace law `shellOpPGramTrace p n / (2·3^n) = Λ(3, p)(1 - q(1+2q)/(1+q+q^2)) → Λ(3, p)`,
   and unconditional sharp `[3p^2/(1+r^2), 3(1+r^2)/(2-p)^2]` SVD envelope;
3. Exact finite-`n` top singular vector `maxSingVec n` & sharp operator norm `maxSingValSq p n`,
   together with the **Operator-Norm Illusion Theorem** (`lim_{n→∞} ‖A_n^{(p)}‖_2^2 = 3/2 + 3p^2/(2(2-p)^2) > 3/2`,
   `inf_{p ∈ (0,1)} = 3/2 > 1`, explicit finite-`n` barrier `> 3/2` for ALL `p ∈ (0, 1)`);
4. Certified `51`-pt `{4, 8, ..., 204}` tight `4ℤ` witness ladder (`d = +204 (S_{1379}, o = 871 tight)`). -/
theorem wall_one_generalized_ap_criticality_operator_norm_illusion_and_51pt_ladder_master :
    (∀ a b : ℕ, 3 ≤ a → 2 ≤ b →
      1 ≤ abSyracuseLambda a b ∧ (abSyracuseLambda a b = 1 ↔ a = 3 ∧ b = 2)) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      Filter.Tendsto (fun n : ℕ => shellOpPGramTrace p n / ((2 * 3 ^ n : ℕ) : ℝ))
        Filter.atTop (nhds (apCriticalityLambda 3 p))) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∀ (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ),
      (3 * p ^ 2 / (1 + (1 - p) ^ 2)) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 ≤
        ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n f t‖ ^ 2 ∧
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n f t‖ ^ 2 ≤
        (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2) ∧
    (∀ p : ℝ, 0 < p → p < 1 → ∀ n : ℕ,
      (∀ f : ZMod (2 * 3 ^ n) → ℂ,
        ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n f t‖ ^ 2 ≤
          maxSingValSq p n * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2) ∧
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n (maxSingVec n) t‖ ^ 2 =
        maxSingValSq p n * ∑ s : ZMod (2 * 3 ^ n), ‖maxSingVec n s‖ ^ 2) ∧
    (∀ p : ℝ, 0 < p → p < 1 →
      Filter.Tendsto (maxSingValSq p) Filter.atTop
        (nhds (3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2)) ∧
      (3 / 2 : ℝ) < 3 * (1 + (1 - p) ^ 2) / (2 - p) ^ 2 ∧
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (3 / 2 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖maxSingVec n s‖ ^ 2 <
          ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOpP p n (maxSingVec n) t‖ ^ 2) ∧
    (IsCoeffSurv 1379 w204R1 ∧ IsCoeffSurv 1379 (w204R1 + 204) ∧
      compIter 1379 w204R1 = compIter 1379 (w204R1 + 204)) :=
  ⟨fun _ _ ha hb => ⟨(collatz_three_two_unique_l2_critical_syracuse ha hb).1,
      (collatz_three_two_unique_l2_critical_syracuse ha hb).2.1⟩,
    fun _ hp0 hp1 => shellOpPGramTrace_tendsto_apCriticalityLambda hp0 hp1,
    fun _ hp0 hp1 n f => shellOpP_sharp_svd_envelope hp0 hp1 n f,
    fun _ hp0 hp1 n => ⟨(shellOpP_exact_top_singular_value hp0 hp1 n).1,
      (shellOpP_exact_top_singular_value hp0 hp1 n).2.1⟩,
    fun p hp0 hp1 => ⟨operator_norm_illusion_theorem.1 p hp0 hp1,
      (operator_norm_illusion_theorem.2.1 p hp0 hp1).2,
      operator_norm_illusion_theorem.2.2.2 p hp0 hp1⟩,
    ⟨witness_d204_s1379.2.2.1, witness_d204_s1379.2.2.2.1,
      witness_d204_s1379.2.2.2.2.2.2.2.2.1.trans witness_d204_s1379.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end MasterCapstone

end WallOneGeneralizedAPCriticalityOperatorNormIllusionAndFiftyOnePointLadder
end
