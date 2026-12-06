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
public import Collatz.WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Wall 1 Exact Dirichlet-Character Shell Operator `F_m = A_m F_{m-1}`, Sharp `[3/5, 5/3]` Spectral Envelope, Monotonic `S_1` `2`-Mode Reduction, Cone-`𝓡` `L_θ` Sharp Dichotomy, and `48`-Point `{4..192}` `4ℤ` Witness Ladder

This module establishes five Phase 24 Wave 4A Wall-1 pillars (`[IL1]` + `[IK4B]` + `[IL4B]`):

1. **§1 Exact Finite DFT on `ZMod L`, Primitive Root `2 mod 3^(n+1)`, and Shell-to-Shell Operator `shellOp` (`F_m = A_m F_{m-1}`)**:
   - Develops exact additive characters `eL L` and finite DFT `dftL L` on `ZMod L` (orthogonality,
     Fourier inversion, Plancherel, shift law, and resolvent denominator `‖2 eL L r - 1‖^2 = 5 - 4 cos(2π r/L) ≥ 1`).
   - Proves the Lifting-the-Exponent identity `4^(3^n) = 1 + c · 3^(n+1)` (`c % 3 = 1`),
     exact half-period negation `(2 : ZMod (3^(m+1)))^(3^m) = -1`, and the primitive root theorem
     `orderOf (2 : ZMod (3^(m+1))) = 2 * 3^m`.
   - Defines `twoPowMod`, `shellCharVec`, `projShell`, `shellLift`, and `shellOp`, proving
     `primFourierL2 (m + 1) = ∑ t, ‖shellCharVec m t‖^2`, uniqueness of `2 u(t+1) - u(t) = shellLift n f t`,
     and the exact shell-to-shell factorization **`shellCharVec (n + 1) = shellOp n (shellCharVec n)`**.
2. **§2 Exact Dirichlet-Character Decomposition & Sharp `[3/5, 5/3]` Spectral Envelope (`[IL1]`)**:
   - Proves the exact `3`-fiber parity selection formula `dftL_shellLift_eq`, immediately yielding:
     - **Imprimitive vanishing**: `r.val % 3 = 0 → dftL L (shellLift n f) r = 0`;
     - **Exact signed half-shift symmetry**: `r.val % 3 = 1 → ĝ(r + 3^(n+1)) = +ĝ(r)` and
       `r.val % 3 = 2 → ĝ(r + 3^(n+1)) = -ĝ(r)`, hence `‖ĝ(r + 3^(n+1))‖ = ‖ĝ(r)‖` for ALL `r`!
   - Proves the exact symmetrized Parseval formula `shellOp_norm_sq_symmetrized` and the unconditional
     **Sharp `[3/5, 5/3]` Spectral Envelope Theorem (`shellOp_sharp_l2_envelope`)**:
     `(3/5) ∑ ‖f‖^2 ≤ ∑ ‖shellOp n f‖^2 ≤ (5/3) ∑ ‖f‖^2` for ALL `n : ℕ` and ALL `f`, with immediate
     corollaries on `primFourierL2` and `shellL2`.
3. **§3 Monotonic `S_1` `2`-Mode Wall-1 Reduction (`w0Mode`, `w1Mode`), Exact `m = 1` Witness `5/7`, & `w_0 → L^q` Closure Criterion**:
   - Defines `shellIter`, `e0Mode`, `e1Mode`, `w0Mode`, `w1Mode`, and the anti-unitary involution
     `antiHalfShift m f t = conj (f (t + 3^m))`, proving exact intertwining `antiHalfShift_shellOp`
     and hence `w1Mode m = antiHalfShift m (w0Mode m)` and `‖w1Mode m‖_2^2 = ‖w0Mode m‖_2^2`.
   - Proves the exact `S_1` `2`-mode decomposition `shellCharVec m = c_0 w0Mode m + c_1 w1Mode m`
     (`|c_0| = |c_1| = 1/√3`), the sharp upper bound `primFourierL2 (m + 1) ≤ (4/3) ‖w0Mode m‖_2^2`
     (`shellL2 n ≤ (4/3) ‖w0Mode (n + 1)‖_2^2`), exact witnesses `‖w0Mode 0‖_2^2 = 1` and
     **`‖w0Mode 1‖_2^2 = 5/7`**, and the unconditional **`w_0 → L^q` closure criterion**
     `syrDens_lq_uniform_bound_of_w0Mode_bound`.
4. **§4 Cone-`𝓡` Weighted Operator `L_θ` Spectral Identity, Sharp Dichotomy, & Explicit `3`-Adic Fractal Pole Sequence**:
   - Defines `coneWeightRate θ := 3^(-θ) / (2^(1 - θ) - 1)` and proves:
     - exact branch `tsum` identity `∑'_j ∑'_ℓ 2^{-(j+ℓ+2)} (2^{j+1}/3)^θ = coneWeightRate θ` (`∀ θ < 1`);
     - exact unifying identity `1 - lyapunovPhi (1 - θ) = (1 - (1/4)^(1 - θ)) * (1 - coneWeightRate θ)`;
     - global sharp dichotomy (`= 1` at `0, -1`; `< 1` on `(-1, 0)`; `> 1` on `(0, 1)` and `(-∞, -1)`);
     - exact `θ = -1/2` evaluation `√3 / (2√2 - 1) ∈ (94728/100000, 94730/100000)`;
     - explicit sequence `poleApprox v := (3^(2v) - 1) / 4` (`v ≥ 1`) inside `inTwoAdicConeR 0`
       matching the singular pole `(0, -1/4) ∈ InSingularLocus` modulo EVERY `3^K` (`K ≤ 2v`).
5. **§5 Complete `48`-Point `{4, 8, ..., 192}` `4ℤ` Witness Ladder (`[IK4B]` + `[IL4B]`)**:
   - Certifies `d = +188 (S_{1279}, o = 808)` and `d = +192 (S_{1301}, o = 822)`, assembling
     **`four_z_witness_48pt_192`**.
6. **§6 Master Capstone**:
   - `wall_one_dirichlet_shell_operator_sharp_envelope_and_48pt_ladder_master`.
-/

@[expose] public section

namespace WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder

/-!
## §1. Finite DFT on `ZMod L`, Primitive Root `2 mod 3^(n+1)`, and Exact Shell Operator `shellOp`
-/

section ShellOperatorAndPrimitiveRoot

open scoped BigOperators
open TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

/-- Canonical additive character `e_L(x) = exp(2πi · x.val / L)` on `ZMod L`. -/
noncomputable def eL (L : ℕ) (x : ZMod L) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (L : ℂ))

/-- Discrete Fourier transform on `ZMod L`: `f̂(r) = ∑ t : ZMod L, f t · e_L(-(r · t))`. -/
noncomputable def dftL (L : ℕ) [NeZero L] (f : ZMod L → ℂ) (r : ZMod L) : ℂ :=
  ∑ t : ZMod L, f t * eL L (-(r * t))

theorem eL_eq_exp_ofReal (L : ℕ) (x : ZMod L) :
    eL L x = Complex.exp (↑(2 * Real.pi * (x.val : ℝ) / (L : ℝ)) * Complex.I) := by
  unfold eL
  congr 1
  push_cast
  ring

@[simp] theorem eL_zero (L : ℕ) : eL L 0 = 1 := by
  unfold eL
  simp

theorem eL_norm (L : ℕ) (x : ZMod L) : ‖eL L x‖ = 1 := by
  rw [eL_eq_exp_ofReal]
  exact Complex.norm_exp_ofReal_mul_I _

theorem eL_natCast (L : ℕ) [NeZero L] (n : ℕ) :
    eL L (n : ZMod L) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ)) := by
  unfold eL
  have hLpos : 0 < L := NeZero.pos L
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  have hval : ((n : ZMod L).val) = n % L := ZMod.val_natCast (n := L) n
  have hdiv : n = L * (n / L) + n % L := (Nat.div_add_mod n L).symm
  have hcast : (n : ℂ) = (L : ℂ) * ((n / L : ℕ) : ℂ) + ((n % L : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  have hexp :
      2 * Real.pi * Complex.I * (n : ℂ) / (L : ℂ) =
        2 * Real.pi * Complex.I * ((n % L : ℕ) : ℂ) / (L : ℂ) +
          ((n / L : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]
    field_simp [hLne]
    ring
  rw [hval, hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

theorem eL_add (L : ℕ) [NeZero L] (x y : ZMod L) :
    eL L (x + y) = eL L x * eL L y := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod L) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, eL_natCast]
  unfold eL
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem eL_conj (L : ℕ) [NeZero L] (x : ZMod L) :
    starRingEnd ℂ (eL L x) = eL L (-x) := by
  have h1 : eL L x * eL L (-x) = 1 := by
    rw [← eL_add, add_neg_cancel, eL_zero]
  have h2 : eL L x * starRingEnd ℂ (eL L x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, eL_norm]
    norm_num
  have hne : eL L x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

theorem eL_ne_one_of_ne_zero {L : ℕ} [NeZero L] {a : ZMod L} (ha : a ≠ 0) :
    eL L a ≠ 1 := by
  intro heq
  rw [eL_eq_exp_ofReal] at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨k, hk⟩ := heq
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hre : (2 * Real.pi * (a.val : ℝ) / (L : ℝ)) = (k : ℝ) * (2 * Real.pi) := by
    have hmul : (↑(2 * Real.pi * (a.val : ℝ) / (L : ℝ)) : ℂ) * Complex.I =
        (↑((k : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I := by
      simpa [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using hk
    exact Complex.ofReal_injective (mul_right_cancel₀ hI hmul)
  have hval_eq : (a.val : ℝ) = (k : ℝ) * (L : ℝ) := by
    have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
    have h1 : (a.val : ℝ) / (L : ℝ) = (k : ℝ) := by
      have h2 : 2 * Real.pi * ((a.val : ℝ) / (L : ℝ)) = 2 * Real.pi * (k : ℝ) := by
        rw [← mul_div_assoc, hre]; ring
      exact mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h2
    exact (div_eq_iff hLne).mp h1
  have ha_pos : 0 < a.val := by
    by_contra h0
    have hv : a.val = 0 := by omega
    exact ha (by rw [← ZMod.natCast_zmod_val a, hv]; simp)
  have ha_lt : a.val < L := ZMod.val_lt a
  have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith [show (0 : ℝ) < (a.val : ℝ) by exact_mod_cast ha_pos]
  have hk_lt : (k : ℝ) < 1 := by nlinarith [show (a.val : ℝ) < (L : ℝ) by exact_mod_cast ha_lt]
  have hk_ge1 : (1 : ℤ) ≤ k := by
    have : (0 : ℤ) < k := by exact_mod_cast hk_gt
    omega
  have hk_le0 : k < (1 : ℤ) := by exact_mod_cast hk_lt
  omega

/-- Exact character orthogonality on `ZMod L`. -/
theorem sum_eL_eq (L : ℕ) [NeZero L] (a : ZMod L) :
    ∑ t : ZMod L, eL L (a * t) = if a = 0 then (L : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, zero_mul, eL_zero, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · simp only [ha, ↓reduceIte]
    have hshift :
        eL L a * ∑ t : ZMod L, eL L (a * t) = ∑ t : ZMod L, eL L (a * t) := by
      rw [Finset.mul_sum]
      have hterm : ∀ t : ZMod L, eL L a * eL L (a * t) = eL L (a * (t + 1)) := fun t => by
        rw [← eL_add]; congr 1; ring
      simp_rw [hterm]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun _ => rfl
    have hmul : (eL L a - 1) * ∑ t : ZMod L, eL L (a * t) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (eL_ne_one_of_ne_zero ha))

/-- Exact discrete Fourier inversion on `ZMod L`. -/
theorem dftL_inversion (L : ℕ) [NeZero L] (f : ZMod L → ℂ) (t : ZMod L) :
    ((L : ℂ)⁻¹) * ∑ r : ZMod L, dftL L f r * eL L (r * t) = f t := by
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos L).ne'
  have hsum :
      ∑ r : ZMod L, dftL L f r * eL L (r * t) =
        ∑ s : ZMod L, f s * ∑ r : ZMod L, eL L ((t - s) * r) := by
    unfold dftL
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [mul_assoc, ← eL_add]
    congr 2
    ring
  rw [hsum]
  simp_rw [sum_eL_eq]
  have hcol :
      ∑ s : ZMod L, f s * (if t - s = 0 then (L : ℂ) else 0) = f t * (L : ℂ) := by
    rw [Finset.sum_eq_single t]
    · simp
    · intro s _ hst
      have hne : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
      simp [hne]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  rw [hcol]
  field_simp [hLne]

/-- Exact discrete Plancherel identity on `ZMod L`. -/
theorem dftL_plancherel (L : ℕ) [NeZero L] (f : ZMod L → ℂ) :
    ∑ r : ZMod L, ‖dftL L f r‖ ^ 2 = (L : ℝ) * ∑ t : ZMod L, ‖f t‖ ^ 2 := by
  have hC : ((∑ r : ZMod L, ‖dftL L f r‖ ^ 2 : ℝ) : ℂ) =
      (((L : ℝ) * ∑ t : ZMod L, ‖f t‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
    simp_rw [hnorm_sq]
    have hexp :
        ∑ r : ZMod L, dftL L f r * starRingEnd ℂ (dftL L f r) =
          ∑ t : ZMod L, ∑ s : ZMod L,
            (f t * starRingEnd ℂ (f s)) * ∑ r : ZMod L, eL L ((s - t) * r) := by
      unfold dftL
      simp_rw [map_sum, map_mul, eL_conj, neg_neg, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      have he : eL L (-(r * t)) * eL L (r * s) = eL L ((s - t) * r) := by
        rw [← eL_add]; congr 1; ring
      calc f t * eL L (-(r * t)) * (starRingEnd ℂ (f s) * eL L (r * s))
          = f t * starRingEnd ℂ (f s) * (eL L (-(r * t)) * eL L (r * s)) := by ring
        _ = f t * starRingEnd ℂ (f s) * eL L ((s - t) * r) := by rw [he]
    rw [hexp]
    simp_rw [sum_eL_eq]
    have hinner : ∀ t : ZMod L,
        ∑ s : ZMod L, (f t * starRingEnd ℂ (f s)) * (if s - t = 0 then (L : ℂ) else 0) =
          (L : ℂ) * (f t * starRingEnd ℂ (f t)) := by
      intro t
      rw [Finset.sum_eq_single t]
      · simp [mul_comm]
      · intro s _ hst
        have hne : s - t ≠ 0 := sub_ne_zero.mpr hst
        simp [hne]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    simp_rw [hinner, ← Finset.mul_sum]
    simp
  exact Complex.ofReal_injective hC

/-- Exact cyclic shift law for `dftL`. -/
theorem dftL_shift (L : ℕ) [NeZero L] (f : ZMod L → ℂ) (r : ZMod L) :
    dftL L (fun t => f (t + 1)) r = eL L r * dftL L f r := by
  unfold dftL
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun t => ?_
  dsimp only [Equiv.coe_addRight]
  have he : eL L (-(r * t)) = eL L r * eL L (-(r * (t + 1))) := by
    rw [← eL_add]; congr 1; ring
  rw [he]
  ring

/-- Exact resolvent denominator modulus: `‖2 e_L(r) - 1‖^2 = 5 - 4 cos(2π r/L) ≥ 1`, hence nonzero. -/
theorem norm_sq_two_mul_eL_sub_one (L : ℕ) [NeZero L] (r : ZMod L) :
    ‖2 * eL L r - 1‖ ^ 2 = 5 - 4 * Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ)) ∧
    1 ≤ ‖2 * eL L r - 1‖ ^ 2 ∧
    2 * eL L r - 1 ≠ 0 := by
  set θ : ℝ := 2 * Real.pi * (r.val : ℝ) / (L : ℝ)
  have he : eL L r = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
    rw [eL_eq_exp_ofReal, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (2 * eL L r - 1).re = 2 * Real.cos θ - 1 := by
    rw [he]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have him : (2 * eL L r - 1).im = 2 * Real.sin θ := by
    rw [he]
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hns : ‖2 * eL L r - 1‖ ^ 2 = 5 - 4 * Real.cos θ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hge : 1 ≤ ‖2 * eL L r - 1‖ ^ 2 := by
    rw [hns]
    linarith [Real.cos_le_one θ]
  have hne : 2 * eL L r - 1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hge
    norm_num at hge
  exact ⟨hns, hge, hne⟩

/-- Exact Lifting-the-Exponent identity for `4^(3^n) - 1`:
for EVERY `n : ℕ`, `∃ c, 4^(3^n) = 1 + c * 3^(n + 1) ∧ c % 3 = 1`. -/
theorem four_pow_three_pow_lte (n : ℕ) :
    ∃ c : ℕ, 4 ^ (3 ^ n) = 1 + c * 3 ^ (n + 1) ∧ c % 3 = 1 := by
  induction n with
  | zero =>
      exact ⟨1, by norm_num, by decide⟩
  | succ n ih =>
      obtain ⟨c, hc, hmod⟩ := ih
      let c' : ℕ := c + c ^ 2 * 3 ^ (n + 1) + c ^ 3 * 3 ^ (2 * n + 1)
      refine ⟨c', ?_, ?_⟩
      · calc 4 ^ (3 ^ (n + 1))
            = 4 ^ (3 ^ n * 3) := by rw [pow_succ]
          _ = (4 ^ (3 ^ n)) ^ 3 := by rw [pow_mul]
          _ = (1 + c * 3 ^ (n + 1)) ^ 3 := by rw [hc]
          _ = 1 + 3 * c * 3 ^ (n + 1) + 3 * c ^ 2 * (3 ^ (n + 1)) ^ 2 + c ^ 3 * (3 ^ (n + 1)) ^ 3 := by
              ring
          _ = 1 + (c + c ^ 2 * 3 ^ (n + 1) + c ^ 3 * 3 ^ (2 * n + 1)) * 3 ^ (n + 2) := by
              have h1 : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1)
              have h2 : 3 ^ (2 * n + 1) * 3 ^ (n + 2) = (3 ^ (n + 1)) ^ 3 := by
                rw [← pow_add, ← pow_mul]
                congr 1; omega
              rw [← h2, h1]
              ring
      · dsimp only [c']
        have h3a : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have h3b : 3 ∣ 3 ^ (2 * n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        have h3sum : 3 ∣ c ^ 2 * 3 ^ (n + 1) + c ^ 3 * 3 ^ (2 * n + 1) :=
          dvd_add (dvd_mul_of_dvd_right h3a _) (dvd_mul_of_dvd_right h3b _)
        obtain ⟨k, hk⟩ := h3sum
        rw [add_assoc, hk]
        omega

/-- Exact half-period negation: `(2 : ZMod (3^(m+1)))^(3^m) = -1` for EVERY `m : ℕ`. -/
theorem two_pow_three_pow_eq_neg_one (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = -1 := by
  obtain ⟨c, hc, _⟩ := four_pow_three_pow_lte m
  have h4eq : 2 ^ (3 ^ m) * 2 ^ (3 ^ m) = 1 + c * 3 ^ (m + 1) := by
    calc 2 ^ (3 ^ m) * 2 ^ (3 ^ m)
        = (2 * 2) ^ (3 ^ m) := by rw [mul_pow]
      _ = 4 ^ (3 ^ m) := by norm_num
      _ = 1 + c * 3 ^ (m + 1) := hc
  have h1le : 1 ≤ 2 ^ (3 ^ m) := Nat.one_le_pow _ _ (by decide)
  have hfact : (2 ^ (3 ^ m) - 1) * (2 ^ (3 ^ m) + 1) = c * 3 ^ (m + 1) := by
    zify [h1le]
    have hZ : ((2 ^ (3 ^ m) * 2 ^ (3 ^ m) : ℕ) : ℤ) = ((1 + c * 3 ^ (m + 1) : ℕ) : ℤ) :=
      congrArg Nat.cast h4eq
    push_cast at hZ
    linarith
  have hmod3 : (2 ^ (3 ^ m)) % 3 = 2 := by
    have hodd : Odd (3 ^ m) := Odd.pow (by decide : Odd 3)
    obtain ⟨k, hk⟩ := hodd
    have hpow : (2 : ZMod 3) ^ (3 ^ m) = 2 := by
      rw [hk, pow_add, pow_mul]
      have h4 : ((2 : ZMod 3) ^ 2) = 1 := by decide
      rw [h4, one_pow, one_mul, pow_one]
    have hval := congrArg ZMod.val hpow
    have hcast : ((2 ^ (3 ^ m) : ℕ) : ZMod 3) = (2 : ZMod 3) ^ (3 ^ m) := by push_cast; rfl
    rw [← hcast, ZMod.val_natCast] at hval
    exact hval
  have hcop3 : Nat.Coprime 3 (2 ^ (3 ^ m) - 1) := by
    rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
    omega
  have hcop : Nat.Coprime (3 ^ (m + 1)) (2 ^ (3 ^ m) - 1) := hcop3.pow_left (m + 1)
  have hdvd : 3 ^ (m + 1) ∣ (2 ^ (3 ^ m) - 1) * (2 ^ (3 ^ m) + 1) := ⟨c, by rw [hfact, mul_comm]⟩
  have hdvd_plus : 3 ^ (m + 1) ∣ 2 ^ (3 ^ m) + 1 := hcop.dvd_of_dvd_mul_left hdvd
  have hz : ((2 ^ (3 ^ m) + 1 : ℕ) : ZMod (3 ^ (m + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_plus
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

/-- **Exact Primitive Root Theorem (`∀ m : ℕ`)**:
`2` is a primitive root modulo `3^(m + 1)`, i.e., `orderOf (2 : ZMod (3^(m + 1))) = 2 * 3^m`. -/
theorem two_primitive_root_three_pow (m : ℕ) :
    orderOf (2 : ZMod (3 ^ (m + 1))) = 2 * 3 ^ m := by
  have hpow_one : (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
    rw [mul_comm, pow_mul, two_pow_three_pow_eq_neg_one]
    norm_num
  have hpos : 0 < 2 * 3 ^ m := by positivity
  rw [orderOf_eq_iff hpos]
  refine ⟨hpow_one, fun d hd_lt hd_pos hpow_d => ?_⟩
  set g := Nat.gcd d (2 * 3 ^ m)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (2 * 3 ^ m)
  have hg_dvd_M : g ∣ 2 * 3 ^ m := Nat.gcd_dvd_right d (2 * 3 ^ m)
  have hg_lt : g < 2 * 3 ^ m := lt_of_le_of_lt (Nat.le_of_dvd hd_pos hg_dvd_d) hd_lt
  have hord_dvd_d : orderOf (2 : ZMod (3 ^ (m + 1))) ∣ d := orderOf_dvd_of_pow_eq_one hpow_d
  have hord_dvd_M : orderOf (2 : ZMod (3 ^ (m + 1))) ∣ 2 * 3 ^ m := orderOf_dvd_of_pow_eq_one hpow_one
  have hord_dvd_g : orderOf (2 : ZMod (3 ^ (m + 1))) ∣ g := Nat.dvd_gcd hord_dvd_d hord_dvd_M
  have hpow_g : (2 : ZMod (3 ^ (m + 1))) ^ g = 1 := by
    obtain ⟨k, hk⟩ := hord_dvd_g
    rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
  by_cases h2 : 2 ∣ g
  · obtain ⟨e, he⟩ := h2
    have he_dvd : e ∣ 3 ^ m := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp (he ▸ hg_dvd_M)
    have he_lt : e < 3 ^ m := by omega
    cases m with
    | zero =>
        have he_pos : 0 < e := by
          have : 0 < g := Nat.gcd_pos_of_pos_left _ hd_pos
          omega
        simp at he_lt; omega
    | succ m' =>
        obtain ⟨k, hk_le, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp he_dvd
        have hk_le' : k ≤ m' := by
          by_contra hgt
          have hkeq : k = m' + 1 := by omega
          rw [hkeq] at he_lt
          exact lt_irrefl _ he_lt
        have hdvd_prev : 2 * 3 ^ k ∣ 2 * 3 ^ m' :=
          mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 hk_le')
        obtain ⟨q, hq⟩ := hdvd_prev
        have hpow_prev : (2 : ZMod (3 ^ (m' + 2))) ^ (2 * 3 ^ m') = 1 := by
          rw [hq, pow_mul, ← he, hpow_g, one_pow]
        obtain ⟨c, hc, hmod⟩ := four_pow_three_pow_lte m'
        have h4eq : ((4 ^ (3 ^ m') : ℕ) : ZMod (3 ^ (m' + 2))) = 1 := by
          have h24 : (4 : ZMod (3 ^ (m' + 2))) ^ (3 ^ m') = (2 : ZMod (3 ^ (m' + 2))) ^ (2 * 3 ^ m') := by
            rw [pow_mul]; norm_num
          simpa [Nat.cast_pow] using h24.trans hpow_prev
        rw [hc] at h4eq
        push_cast at h4eq
        have hzero : ((c * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (m' + 2))) = 0 := by
          push_cast; linear_combination h4eq
        have hdvd3 : 3 ^ (m' + 2) ∣ c * 3 ^ (m' + 1) := (ZMod.natCast_eq_zero_iff _ _).mp hzero
        have h3c : 3 ∣ c := by
          rw [pow_succ'] at hdvd3
          exact (mul_dvd_mul_iff_right (by positivity : 3 ^ (m' + 1) ≠ 0)).mp hdvd3
        omega
  · have hcop2 : Nat.Coprime g 2 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2).symm
    have hg_dvd_3 : g ∣ 3 ^ m := hcop2.dvd_of_dvd_mul_left hg_dvd_M
    obtain ⟨q, hq⟩ := hg_dvd_3
    have hpow_half : (2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
      rw [hq, pow_mul, hpow_g, one_pow]
    rw [two_pow_three_pow_eq_neg_one] at hpow_half
    have h2zero : ((2 : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
      push_cast; linear_combination -hpow_half
    have hdvd2 : 3 ^ (m + 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp h2zero
    have hge3 : 3 ≤ 3 ^ (m + 1) := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle2 := Nat.le_of_dvd (by decide) hdvd2
    omega

/-- Primitive-root parametrization `t ↦ 2^t (mod 3^(m+1))` from `ZMod (2 · 3^m)` into `ZMod (3^(m+1))`. -/
def twoPowMod (m : ℕ) (t : ZMod (2 * 3 ^ m)) : ZMod (3 ^ (m + 1)) :=
  (2 : ZMod (3 ^ (m + 1))) ^ t.val

/-- Canonical shell projection `ZMod (2 · 3^(n + 1)) →+* ZMod (2 · 3^n)`. -/
def projShell (n : ℕ) : ZMod (2 * 3 ^ (n + 1)) →+* ZMod (2 * 3 ^ n) :=
  ZMod.castHom (by rw [pow_succ, ← mul_assoc]; exact dvd_mul_right _ 3) (ZMod (2 * 3 ^ n))

/-- Primitive Syracuse Fourier vector on `S_{m+1} ≅ ZMod (2 · 3^m)`:
`shellCharVec m t = syrCharFun (m + 1) (2^t)`. -/
noncomputable def shellCharVec (m : ℕ) (t : ZMod (2 * 3 ^ m)) : ℂ :=
  syrCharFun (m + 1) (twoPowMod m t)

/-- Phase-twisted `3`-fold lift `Φ_{n+2} ∘ ι : L^2(S_{n+1}) → L^2(S_{n+2})`:
`(shellLift n f)(t) = e_{3^(n+2)}(2^t) · f(projShell n t)`. -/
noncomputable def shellLift (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (t : ZMod (2 * 3 ^ (n + 1))) : ℂ :=
  e3 (n + 2) (twoPowMod (n + 1) t) * f (projShell n t)

/-- Exact shell-to-shell Dirichlet Fourier operator `A_{n+2} = (2T - I)^{-1} Φ_{n+2} ι`:
maps `f : ZMod (2 · 3^n) → ℂ` to the unique solution `u` of `2 u(t + 1) - u(t) = shellLift n f t`. -/
noncomputable def shellOp (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (t : ZMod (2 * 3 ^ (n + 1))) : ℂ :=
  (((2 * 3 ^ (n + 1) : ℕ) : ℂ)⁻¹) *
    ∑ r : ZMod (2 * 3 ^ (n + 1)),
      (dftL (2 * 3 ^ (n + 1)) (shellLift n f) r /
        (2 * eL (2 * 3 ^ (n + 1)) r - 1)) * eL (2 * 3 ^ (n + 1)) (r * t)

theorem twoPowMod_natCast (m k : ℕ) :
    twoPowMod m (k : ZMod (2 * 3 ^ m)) = (2 : ZMod (3 ^ (m + 1))) ^ k := by
  unfold twoPowMod
  rw [ZMod.val_natCast]
  have hper : (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
    rw [mul_comm, pow_mul, two_pow_three_pow_eq_neg_one]; norm_num
  conv_rhs => rw [← Nat.div_add_mod k (2 * 3 ^ m)]
  rw [pow_add (2 : ZMod (3 ^ (m + 1))), pow_mul (2 : ZMod (3 ^ (m + 1))), hper, one_pow, one_mul]

theorem twoPowMod_add (m : ℕ) (t s : ZMod (2 * 3 ^ m)) :
    twoPowMod m (t + s) = twoPowMod m t * twoPowMod m s := by
  have hts : t + s = ((t.val + s.val : ℕ) : ZMod (2 * 3 ^ m)) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hts, twoPowMod_natCast, pow_add (2 : ZMod (3 ^ (m + 1)))]
  rfl

theorem twoPowMod_add_one (m : ℕ) (t : ZMod (2 * 3 ^ m)) :
    twoPowMod m (t + 1) = 2 * twoPowMod m t := by
  rw [twoPowMod_add]
  have h1 : twoPowMod m 1 = (2 : ZMod (3 ^ (m + 1))) := by
    have := twoPowMod_natCast m 1
    simpa using this
  rw [h1, mul_comm]

theorem twoPowMod_half_shift (m : ℕ) (t : ZMod (2 * 3 ^ m)) :
    twoPowMod m (t + ((3 ^ m : ℕ) : ZMod (2 * 3 ^ m))) = -(twoPowMod m t) := by
  rw [twoPowMod_add, twoPowMod_natCast, two_pow_three_pow_eq_neg_one, mul_neg_one]

theorem projThree_twoPowMod (n : ℕ) (t : ZMod (2 * 3 ^ (n + 1))) :
    projThree (n + 1) (twoPowMod (n + 1) t) = twoPowMod n (projShell n t) := by
  unfold twoPowMod
  rw [map_pow, map_ofNat]
  have hcast : projShell n t = ((t.val : ℕ) : ZMod (2 * 3 ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val t]
    exact map_natCast (projShell n) t.val
  rw [hcast]
  exact (twoPowMod_natCast n t.val).symm

theorem twoPowMod_injective (m : ℕ) : Function.Injective (twoPowMod m) := by
  intro t₁ t₂ h
  have hord := two_primitive_root_three_pow m
  have hlt₁ : t₁.val < 2 * 3 ^ m := ZMod.val_lt t₁
  have hlt₂ : t₂.val < 2 * 3 ^ m := ZMod.val_lt t₂
  have hval_eq : t₁.val = t₂.val := by
    have hstep : ∀ a b : ℕ, a ≤ b → b < 2 * 3 ^ m →
        (2 : ZMod (3 ^ (m + 1))) ^ a = (2 : ZMod (3 ^ (m + 1))) ^ b → a = b := by
      intro a b hab hblt hpow
      have hsub : (2 : ZMod (3 ^ (m + 1))) ^ (b - a) = 1 := by
        have hinv : inv2ModThreePow (m + 1) ^ a * (2 : ZMod (3 ^ (m + 1))) ^ a = 1 := by
          rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
        have hba : (2 : ZMod (3 ^ (m + 1))) ^ b =
            (2 : ZMod (3 ^ (m + 1))) ^ a * (2 : ZMod (3 ^ (m + 1))) ^ (b - a) := by
          rw [← pow_add, Nat.add_sub_of_le hab]
        calc (2 : ZMod (3 ^ (m + 1))) ^ (b - a)
            = 1 * (2 : ZMod (3 ^ (m + 1))) ^ (b - a) := by rw [one_mul]
          _ = inv2ModThreePow (m + 1) ^ a * (2 : ZMod (3 ^ (m + 1))) ^ a *
                (2 : ZMod (3 ^ (m + 1))) ^ (b - a) := by rw [hinv]
          _ = inv2ModThreePow (m + 1) ^ a * (2 : ZMod (3 ^ (m + 1))) ^ b := by rw [mul_assoc, ← hba]
          _ = inv2ModThreePow (m + 1) ^ a * (2 : ZMod (3 ^ (m + 1))) ^ a := by rw [← hpow]
          _ = 1 := hinv
      have hdvd : 2 * 3 ^ m ∣ b - a := by
        rw [← hord]
        exact orderOf_dvd_of_pow_eq_one hsub
      rcases Nat.eq_zero_or_pos (b - a) with h0 | hpos
      · omega
      · have hle := Nat.le_of_dvd hpos hdvd
        omega
    rcases le_total t₁.val t₂.val with hle | hle
    · exact hstep t₁.val t₂.val hle hlt₂ h
    · exact (hstep t₂.val t₁.val hle hlt₁ h.symm).symm
  rw [← ZMod.natCast_zmod_val t₁, ← ZMod.natCast_zmod_val t₂, hval_eq]

private theorem twoPowMod_val_mod3_ne_zero (m : ℕ) (t : ZMod (2 * 3 ^ m)) :
    (twoPowMod m t).val % 3 ≠ 0 := by
  intro h0
  have hdvd : (3 : ZMod (3 ^ (m + 1))) ∣ twoPowMod m t :=
    (zmod_three_dvd_iff_val_mod3 m (twoPowMod m t)).mpr h0
  obtain ⟨q, hq⟩ := hdvd
  have h1 : (twoPowMod m t) * (inv2ModThreePow (m + 1)) ^ t.val = 1 := by
    unfold twoPowMod
    rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
  rw [hq] at h1
  have h3dvd1 : (3 : ZMod (3 ^ (m + 1))) ∣ 1 := ⟨q * inv2ModThreePow (m + 1) ^ t.val, by
    linear_combination -h1⟩
  have h1mod : ((1 : ZMod (3 ^ (m + 1))).val) % 3 = 0 :=
    (zmod_three_dvd_iff_val_mod3 m 1).mp h3dvd1
  have hgt1 : 1 < 3 ^ (m + 1) := by
    calc 1 < 3 ^ 1 := by decide
      _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hval1 : (1 : ZMod (3 ^ (m + 1))).val = 1 := by simpa using ZMod.val_natCast_of_lt hgt1
  rw [hval1] at h1mod
  omega

/-- Exact primitive-root energy identity:
`primFourierL2 (m + 1) = ∑ t : ZMod (2 · 3^m), ‖shellCharVec m t‖^2` for ALL `m : ℕ`. -/
theorem primFourierL2_eq_sum_shellCharVec (m : ℕ) :
    primFourierL2 (m + 1) = ∑ t : ZMod (2 * 3 ^ m), ‖shellCharVec m t‖ ^ 2 := by
  have himg_sub :
      Finset.univ.image (twoPowMod m) ⊆
        (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0) := by
    intro ξ hξ
    rcases Finset.mem_image.mp hξ with ⟨t, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, twoPowMod_val_mod3_ne_zero m t⟩
  have hcard_img : (Finset.univ.image (twoPowMod m)).card = 2 * 3 ^ m := by
    rw [Finset.card_image_of_injective _ (twoPowMod_injective m), Finset.card_univ, ZMod.card]
  have hcard_filt :
      ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0)).card =
        2 * 3 ^ m := by
    have hmul3_card :
        ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 = 0)).card =
          3 ^ m := by
      have himg3 :
          (Finset.univ : Finset (ZMod (3 ^ m))).image
              (fun j : ZMod (3 ^ m) => ((3 * j.val : ℕ) : ZMod (3 ^ (m + 1)))) =
            (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 = 0) := by
        ext ξ
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨j, rfl⟩
          have hlt : 3 * j.val < 3 ^ (m + 1) := by
            have := ZMod.val_lt j; rw [pow_succ']; omega
          rw [ZMod.val_natCast_of_lt hlt]; omega
        · intro h0
          have hlt : ξ.val / 3 < 3 ^ m := by
            have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hξ := ZMod.val_lt ξ
            omega
          refine ⟨((ξ.val / 3 : ℕ) : ZMod (3 ^ m)), ?_⟩
          rw [ZMod.val_natCast_of_lt hlt, show 3 * (ξ.val / 3) = ξ.val by omega,
            ZMod.natCast_zmod_val]
      rw [← himg3, Finset.card_image_of_injective]
      · rw [Finset.card_univ, ZMod.card]
      · intro j₁ j₂ heq
        have hlt₁ : 3 * j₁.val < 3 ^ (m + 1) := by have := ZMod.val_lt j₁; rw [pow_succ']; omega
        have hlt₂ : 3 * j₂.val < 3 ^ (m + 1) := by have := ZMod.val_lt j₂; rw [pow_succ']; omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
        rw [← ZMod.natCast_zmod_val j₁, ← ZMod.natCast_zmod_val j₂, show j₁.val = j₂.val by omega]
    have hpart := Finset.sum_filter_add_sum_filter_not
      (s := (Finset.univ : Finset (ZMod (3 ^ (m + 1)))))
      (p := fun ξ => ξ.val % 3 = 0) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, ZMod.card] at hpart
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    rw [hmul3_card] at hpart
    change 3 ^ m + ((Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0)).card =
      3 ^ (m + 1) at hpart
    omega
  have himg_eq :
      Finset.univ.image (twoPowMod m) =
        (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).filter (fun ξ => ξ.val % 3 ≠ 0) :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  unfold primFourierL2 shellCharVec
  rw [← himg_eq, Finset.sum_image (fun _ _ _ _ h => twoPowMod_injective m h)]

/-- Exact `shellL2` parametrization via `shellCharVec`:
`shellL2 n = ∑ t : ZMod (2 · 3^(n + 1)), ‖shellCharVec (n + 1) t‖^2`. -/
theorem shellL2_eq_sum_shellCharVec (n : ℕ) :
    shellL2 n = ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellCharVec (n + 1) t‖ ^ 2 := by
  rw [← primFourierL2_eq_shellL2 n]
  exact primFourierL2_eq_sum_shellCharVec (n + 1)

/-- Exact DFT of `shellOp n f`:
`dftL (2 · 3^(n+1)) (shellOp n f) r = dftL (2 · 3^(n+1)) (shellLift n f) r / (2 e_L(r) - 1)`. -/
theorem dftL_shellOp (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (r : ZMod (2 * 3 ^ (n + 1))) :
    dftL (2 * 3 ^ (n + 1)) (shellOp n f) r =
      dftL (2 * 3 ^ (n + 1)) (shellLift n f) r / (2 * eL (2 * 3 ^ (n + 1)) r - 1) := by
  let L := 2 * 3 ^ (n + 1)
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  let c : ZMod L → ℂ := fun k =>
    dftL L (shellLift n f) k / (2 * eL L k - 1)
  change ∑ t : ZMod L, (((L : ℂ)⁻¹) * ∑ k : ZMod L, c k * eL L (k * t)) * eL L (-(r * t)) = c r
  have hpull :
      ∑ t : ZMod L, (((L : ℂ)⁻¹) * ∑ k : ZMod L, c k * eL L (k * t)) * eL L (-(r * t)) =
        ((L : ℂ)⁻¹) * ∑ k : ZMod L, c k * ∑ t : ZMod L, eL L ((k - r) * t) := by
    have h1 : ∀ t : ZMod L,
        (((L : ℂ)⁻¹) * ∑ k : ZMod L, c k * eL L (k * t)) * eL L (-(r * t)) =
          ((L : ℂ)⁻¹) * ∑ k : ZMod L, c k * eL L ((k - r) * t) := by
      intro t
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← eL_add]
      congr 2; ring
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [hpull]
  simp_rw [sum_eL_eq]
  have hcol : ∑ k : ZMod L, c k * (if k - r = 0 then (L : ℂ) else 0) = c r * (L : ℂ) := by
    rw [Finset.sum_eq_single r]
    · simp
    · intro k _ hkr
      have hne : k - r ≠ 0 := sub_ne_zero.mpr hkr
      simp [hne]
    · intro hr
      exact absurd (Finset.mem_univ r) hr
  rw [hcol]
  field_simp [hLne]

/-- Exact functional equation satisfied by `shellOp n f`:
`2 · (shellOp n f)(t + 1) - (shellOp n f)(t) = shellLift n f t`. -/
theorem shellOp_recurrence (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (t : ZMod (2 * 3 ^ (n + 1))) :
    2 * shellOp n f (t + 1) - shellOp n f t = shellLift n f t := by
  let L := 2 * 3 ^ (n + 1)
  have hdft_eq : ∀ r : ZMod L,
      dftL L (fun s => 2 * shellOp n f (s + 1) - shellOp n f s) r =
        dftL L (shellLift n f) r := by
    intro r
    have hlin :
        dftL L (fun s => 2 * shellOp n f (s + 1) - shellOp n f s) r =
          2 * dftL L (fun s => shellOp n f (s + 1)) r - dftL L (shellOp n f) r := by
      unfold dftL
      simp_rw [sub_mul, mul_assoc]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin, dftL_shift, dftL_shellOp]
    have hne := (norm_sq_two_mul_eL_sub_one L r).2.2
    dsimp only [L] at hne ⊢
    field_simp [hne]
  rw [← dftL_inversion L (fun s => 2 * shellOp n f (s + 1) - shellOp n f s) t,
    ← dftL_inversion L (shellLift n f) t]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hdft_eq r]

/-- Uniqueness of the `2 u(t + 1) - u(t) = shellLift n f t` resolvent equation:
any `u` satisfying `2 u(t + 1) - u(t) = shellLift n f t` identically equals `shellOp n f`. -/
theorem shellOp_eq_unique (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ)
    (u : ZMod (2 * 3 ^ (n + 1)) → ℂ)
    (h : ∀ t : ZMod (2 * 3 ^ (n + 1)), 2 * u (t + 1) - u t = shellLift n f t) :
    u = shellOp n f := by
  let L := 2 * 3 ^ (n + 1)
  have hdft : ∀ r : ZMod L, dftL L u r = dftL L (shellOp n f) r := by
    intro r
    have hlin :
        dftL L (fun s => 2 * u (s + 1) - u s) r = (2 * eL L r - 1) * dftL L u r := by
      have h1 :
          dftL L (fun s => 2 * u (s + 1) - u s) r =
            2 * dftL L (fun s => u (s + 1)) r - dftL L u r := by
        unfold dftL
        simp_rw [sub_mul, mul_assoc]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, dftL_shift]; ring
    have hfun : (fun s : ZMod L => 2 * u (s + 1) - u s) = shellLift n f := funext h
    rw [hfun] at hlin
    have hne := (norm_sq_two_mul_eL_sub_one L r).2.2
    rw [dftL_shellOp]
    exact eq_div_of_mul_eq hne (by linear_combination -hlin)
  funext t
  rw [← dftL_inversion L u t, ← dftL_inversion L (shellOp n f) t]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hdft r]

/-- **EXACT SHELL-TO-SHELL FOURIER FACTORIZATION (`[IL1]`, `F_{n+2} = A_{n+2} F_{n+1}`)**:
for EVERY `n : ℕ`, `shellCharVec (n + 1) = shellOp n (shellCharVec n)`. -/
theorem shellCharVec_succ_eq_shellOp (n : ℕ) :
    shellCharVec (n + 1) = shellOp n (shellCharVec n) := by
  refine shellOp_eq_unique n (shellCharVec n) (shellCharVec (n + 1)) fun t => ?_
  unfold shellCharVec shellLift
  rw [twoPowMod_add_one, syrCharFun_two_mul, syrCharFun_three_mul, projThree_twoPowMod]
  ring

end ShellOperatorAndPrimitiveRoot

/-!
## §2. Exact Dirichlet-Character Decomposition & Sharp `[3/5, 5/3]` Spectral Envelope (`[IL1]`)
-/

section DirichletDecompositionAndSharpEnvelope

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

/-- Exact `3`-fiber bijection `ZMod (2 · 3^n) × Fin 3 ≃ ZMod (2 · 3^(n + 1))`. -/
def zmodShellEquiv (n : ℕ) :
    ZMod (2 * 3 ^ n) × Fin 3 ≃ ZMod (2 * 3 ^ (n + 1)) where
  toFun p := ((p.1.val + p.2.val * (2 * 3 ^ n) : ℕ) : ZMod (2 * 3 ^ (n + 1)))
  invFun t :=
    (((t.val % (2 * 3 ^ n) : ℕ) : ZMod (2 * 3 ^ n)),
      ⟨t.val / (2 * 3 ^ n), by
        have hlt := ZMod.val_lt t
        have h3 : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by rw [pow_succ']; ring
        have hpos : 0 < 2 * 3 ^ n := by positivity
        exact Nat.div_lt_of_lt_mul (by omega)⟩)
  left_inv := by
    rintro ⟨s, k⟩
    have hs := ZMod.val_lt s
    have hk := k.isLt
    have h3 : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by rw [pow_succ']; ring
    have hlt : s.val + k.val * (2 * 3 ^ n) < 2 * 3 ^ (n + 1) := by nlinarith
    have hval : (((s.val + k.val * (2 * 3 ^ n) : ℕ) : ZMod (2 * 3 ^ (n + 1))).val) =
        s.val + k.val * (2 * 3 ^ n) := ZMod.val_natCast_of_lt hlt
    have hpos : 0 < 2 * 3 ^ n := by positivity
    apply Prod.ext
    · dsimp only
      rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs, ZMod.natCast_zmod_val]
    · apply Fin.ext
      dsimp only
      rw [hval, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hs, zero_add]
  right_inv := by
    intro t
    have hpos : 0 < 2 * 3 ^ n := by positivity
    have hmod_lt : t.val % (2 * 3 ^ n) < 2 * 3 ^ n := Nat.mod_lt _ hpos
    dsimp only
    rw [ZMod.val_natCast_of_lt hmod_lt]
    have hrec : t.val % (2 * 3 ^ n) + t.val / (2 * 3 ^ n) * (2 * 3 ^ n) = t.val := by
      have := Nat.div_add_mod t.val (2 * 3 ^ n)
      linarith [mul_comm (2 * 3 ^ n) (t.val / (2 * 3 ^ n))]
    rw [hrec, ZMod.natCast_zmod_val]

private theorem e3_mul_three_pow_top (m a : ℕ) :
    e3 (m + 1) ((a * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = e3 1 (a : ZMod 3) := by
  rw [e3_natCast (m + 1) (a * 3 ^ m), e3_natCast 1 a]
  congr 1
  have h3m : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h3p : ((3 ^ (m + 1) : ℕ) : ℂ) = 3 * ((3 ^ m : ℕ) : ℂ) := by
    rw [pow_succ']; push_cast; rfl
  rw [h3p]
  push_cast
  field_simp [h3m]

private theorem eL_mul_shell_step (n a : ℕ) :
    eL (2 * 3 ^ (n + 1)) ((a * (2 * 3 ^ n) : ℕ) : ZMod (2 * 3 ^ (n + 1))) =
      e3 1 (a : ZMod 3) := by
  rw [eL_natCast (2 * 3 ^ (n + 1)) (a * (2 * 3 ^ n)), e3_natCast 1 a]
  congr 1
  have hM : ((2 * 3 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hL : ((2 * 3 ^ (n + 1) : ℕ) : ℂ) = 3 * ((2 * 3 ^ n : ℕ) : ℂ) := by
    have : 2 * 3 ^ (n + 1) = 3 * (2 * 3 ^ n) := by rw [pow_succ']; ring
    exact_mod_cast this
  rw [hL]
  push_cast
  field_simp [hM]

private theorem eL_half_shift_eq_neg_one (n : ℕ) :
    eL (2 * 3 ^ (n + 1)) ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) = -1 := by
  rw [eL_natCast]
  have h3ne : ((3 ^ (n + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hexp :
      2 * Real.pi * Complex.I * ((3 ^ (n + 1) : ℕ) : ℂ) / ((2 * 3 ^ (n + 1) : ℕ) : ℂ) =
        Real.pi * Complex.I := by
    push_cast
    field_simp [h3ne]
  rw [hexp, Complex.exp_pi_mul_I]

private theorem eL_half_shift_mul_eq (n : ℕ) (m : ℕ) :
    eL (2 * 3 ^ (n + 1)) (-(((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) * (m : ZMod (2 * 3 ^ (n + 1))))) =
      if m % 2 = 0 then (1 : ℂ) else -1 := by
  have hpow : ∀ k : ℕ,
      eL (2 * 3 ^ (n + 1)) (-(((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) * (k : ZMod (2 * 3 ^ (n + 1))))) =
        (-1 : ℂ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep :
            -(((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) * ((k + 1 : ℕ) : ZMod (2 * 3 ^ (n + 1)))) =
              -(((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))) * (k : ZMod (2 * 3 ^ (n + 1)))) +
                -(((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))) := by
          push_cast; ring
        rw [hstep, eL_add, ih, ← eL_conj, eL_half_shift_eq_neg_one]
        simp [pow_succ]
  rw [hpow m]
  by_cases hev : m % 2 = 0
  · simp only [hev, ↓reduceIte]
    have h2 : Even m := ⟨m / 2, by omega⟩
    exact h2.neg_one_pow
  · simp only [hev, ↓reduceIte]
    have h2 : Odd m := ⟨m / 2, by omega⟩
    exact h2.neg_one_pow

/-- Exact `3`-fiber twist law for `shellLift n f` along the `2 · 3^n` coset:
shifting `t` by `k · (2 · 3^n)` multiplies `shellLift n f` by `e_3(k · 2^s)`. -/
theorem shellLift_zmodShellEquiv (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ)
    (s : ZMod (2 * 3 ^ n)) (k : Fin 3) :
    shellLift n f (zmodShellEquiv n (s, k)) =
      shellLift n f ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) *
        e3 1 ((k.val : ZMod 3) * (2 : ZMod 3) ^ s.val) := by
  unfold shellLift
  have hproj1 : projShell n (zmodShellEquiv n (s, k)) = s := by
    dsimp only [zmodShellEquiv, Equiv.coe_fn_mk]
    have hzero : ((2 * 3 ^ n : ℕ) : ZMod (2 * 3 ^ n)) = 0 := ZMod.natCast_self _
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, hzero, mul_zero, add_zero, ZMod.natCast_zmod_val]
  have hproj2 : projShell n ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) = s := by
    rw [map_natCast, ZMod.natCast_zmod_val]
  rw [hproj1, hproj2]
  obtain ⟨c, hc, hmod⟩ := four_pow_three_pow_lte n
  have hpow_lin : ∀ j : ℕ,
      (((1 + c * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) ^ j) =
        1 + ((j * c * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ (((1 + c * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2)))), ih]
        have hsq : (3 : ZMod (3 ^ (n + 2))) ^ (n + 1) *
            (3 : ZMod (3 ^ (n + 2))) ^ (n + 1) = 0 := by
          have hdvd : 3 ^ (n + 2) ∣ 3 ^ (n + 1) * 3 ^ (n + 1) := by
            rw [← pow_add]
            exact Nat.pow_dvd_pow 3 (by omega)
          have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
          simpa [Nat.cast_mul, Nat.cast_pow] using h0
        push_cast
        calc (1 + (j : ZMod (3 ^ (n + 2))) * (c : ZMod (3 ^ (n + 2))) *
                (3 : ZMod (3 ^ (n + 2))) ^ (n + 1)) *
              (1 + (c : ZMod (3 ^ (n + 2))) * (3 : ZMod (3 ^ (n + 2))) ^ (n + 1))
            = 1 + ((j : ZMod (3 ^ (n + 2))) + 1) * (c : ZMod (3 ^ (n + 2))) *
                (3 : ZMod (3 ^ (n + 2))) ^ (n + 1) +
              (j : ZMod (3 ^ (n + 2))) * (c : ZMod (3 ^ (n + 2))) ^ 2 *
                ((3 : ZMod (3 ^ (n + 2))) ^ (n + 1) *
                  (3 : ZMod (3 ^ (n + 2))) ^ (n + 1)) := by ring
          _ = 1 + ((j : ZMod (3 ^ (n + 2))) + 1) * (c : ZMod (3 ^ (n + 2))) *
                (3 : ZMod (3 ^ (n + 2))) ^ (n + 1) := by rw [hsq, mul_zero, add_zero]
  have htp :
      twoPowMod (n + 1) (zmodShellEquiv n (s, k)) =
        twoPowMod (n + 1) ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) +
          ((2 ^ s.val * k.val * c * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := by
    dsimp only [zmodShellEquiv, Equiv.coe_fn_mk]
    rw [twoPowMod_natCast, twoPowMod_natCast, pow_add (2 : ZMod (3 ^ (n + 2))),
      mul_comm k.val (2 * 3 ^ n), pow_mul (2 : ZMod (3 ^ (n + 2)))]
    have h24 : (2 : ZMod (3 ^ (n + 2))) ^ (2 * 3 ^ n) =
        ((1 + c * 3 ^ (n + 1) : ℕ) : ZMod (3 ^ (n + 2))) := by
      have h4 : (2 : ZMod (3 ^ (n + 2))) ^ (2 * 3 ^ n) = ((4 ^ (3 ^ n) : ℕ) : ZMod (3 ^ (n + 2))) := by
        rw [pow_mul]; push_cast; norm_num
      rw [h4, hc]
    rw [h24, hpow_lin k.val]
    push_cast
    ring
  rw [htp, e3_add, e3_mul_three_pow_top (n + 1) (2 ^ s.val * k.val * c)]
  have hc1 : (c : ZMod 3) = 1 := by
    rw [← ZMod.natCast_mod, hmod]; rfl
  have heq3 : ((2 ^ s.val * k.val * c : ℕ) : ZMod 3) = (k.val : ZMod 3) * (2 : ZMod 3) ^ s.val := by
    push_cast
    rw [hc1]
    ring
  rw [heq3]
  ring

/-- **EXACT `3`-FIBER PARITY-SELECTED DFT FORMULA FOR `shellLift n f` (`[IL1]`)**:
`dftL (2 · 3^(n+1)) (shellLift n f) r` projects strictly onto even `s` when `r ≡ 1 (mod 3)`,
strictly onto odd `s` when `r ≡ 2 (mod 3)`, and vanishes identically when `r ≡ 0 (mod 3)`. -/
theorem dftL_shellLift_eq (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) (r : ZMod (2 * 3 ^ (n + 1))) :
    dftL (2 * 3 ^ (n + 1)) (shellLift n f) r =
      ∑ s : ZMod (2 * 3 ^ n),
        shellLift n f ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))) *
          eL (2 * 3 ^ (n + 1)) (-(r * ((s.val : ℕ) : ZMod (2 * 3 ^ (n + 1))))) *
            (if (2 : ZMod 3) ^ s.val = (r.val : ZMod 3) then (3 : ℂ) else 0) := by
  let L := 2 * 3 ^ (n + 1)
  unfold dftL
  rw [← Fintype.sum_equiv (zmodShellEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hterm : ∀ k : Fin 3,
      shellLift n f (zmodShellEquiv n (s, k)) * eL L (-(r * zmodShellEquiv n (s, k))) =
        (shellLift n f ((s.val : ℕ) : ZMod L) * eL L (-(r * ((s.val : ℕ) : ZMod L)))) *
          e3 1 (((2 : ZMod 3) ^ s.val - (r.val : ZMod 3)) * (k.val : ZMod 3)) := by
    intro k
    rw [shellLift_zmodShellEquiv]
    have hsplit :
        -(r * zmodShellEquiv n (s, k)) =
          -(r * ((s.val : ℕ) : ZMod L)) +
            -(((r.val * k.val * (2 * 3 ^ n) : ℕ) : ZMod L)) := by
      dsimp only [zmodShellEquiv, Equiv.coe_fn_mk]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    have he2 :
        eL L (-(((r.val * k.val * (2 * 3 ^ n) : ℕ) : ZMod L))) =
          e3 1 (-((r.val * k.val : ℕ) : ZMod 3)) := by
      dsimp only [L]
      rw [← eL_conj, eL_mul_shell_step n (r.val * k.val), e3_conj]
    rw [hsplit, eL_add, he2]
    have hcomb :
        e3 1 ((k.val : ZMod 3) * (2 : ZMod 3) ^ s.val) *
            e3 1 (-((r.val * k.val : ℕ) : ZMod 3)) =
          e3 1 (((2 : ZMod 3) ^ s.val - (r.val : ZMod 3)) * (k.val : ZMod 3)) := by
      rw [← e3_add]
      congr 1
      push_cast
      ring
    calc shellLift n f ((s.val : ℕ) : ZMod L) * e3 1 ((k.val : ZMod 3) * (2 : ZMod 3) ^ s.val) *
          (eL L (-(r * ((s.val : ℕ) : ZMod L))) * e3 1 (-((r.val * k.val : ℕ) : ZMod 3)))
        = (shellLift n f ((s.val : ℕ) : ZMod L) * eL L (-(r * ((s.val : ℕ) : ZMod L)))) *
            (e3 1 ((k.val : ZMod 3) * (2 : ZMod 3) ^ s.val) *
              e3 1 (-((r.val * k.val : ℕ) : ZMod 3))) := by ring
      _ = _ := by rw [hcomb]
  dsimp only [L] at hterm
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum3 : ∀ a : ZMod 3,
      ∑ k : Fin 3, e3 1 (a * (k.val : ZMod 3)) = if a = 0 then (3 : ℂ) else 0 := by
    intro a
    have hbij :
        ∑ k : Fin 3, e3 1 (a * (k.val : ZMod 3)) = ∑ x : ZMod (3 ^ 1), e3 1 (a * x) := by
      refine Fintype.sum_equiv (ZMod.finEquiv 3).toEquiv _ _ fun k => ?_
      have hk : ((ZMod.finEquiv 3) k : ZMod 3) = (k.val : ZMod 3) := by
        fin_cases k <;> decide
      change e3 1 (a * (k.val : ZMod 3)) = e3 1 (a * ((ZMod.finEquiv 3) k : ZMod 3))
      rw [hk]
    rw [hbij, sum_e3_eq 1 a]
    norm_num
  rw [hsum3 ((2 : ZMod 3) ^ s.val - (r.val : ZMod 3))]
  by_cases heq : (2 : ZMod 3) ^ s.val = (r.val : ZMod 3)
  · have h0 : (2 : ZMod 3) ^ s.val - (r.val : ZMod 3) = 0 := sub_eq_zero.mpr heq
    rw [h0]
    simp only [heq, ↓reduceIte]
  · have hne : (2 : ZMod 3) ^ s.val - (r.val : ZMod 3) ≠ 0 := sub_ne_zero.mpr heq
    simp only [heq, hne, ↓reduceIte]

private theorem two_pow_mod3_cases (k : ℕ) :
    (k % 2 = 0 → (2 : ZMod 3) ^ k = 1) ∧ (k % 2 = 1 → (2 : ZMod 3) ^ k = 2) := by
  constructor
  · intro hev
    have hk : k = 2 * (k / 2) := by omega
    rw [hk, pow_mul]
    have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [h4, one_pow]
  · intro hodd
    have hk : k = 2 * (k / 2) + 1 := by omega
    rw [hk, pow_add, pow_mul, pow_one]
    have h4 : (2 : ZMod 3) ^ 2 = 1 := by decide
    rw [h4, one_pow, one_mul]

/-- **EXACT DIRICHLET-CHARACTER DECOMPOSITION & SIGNED HALF-SHIFT SYMMETRY (`[IL1]`, ALL `n, f, r`)**:
1. Imprimitive vanishing: `r.val % 3 = 0 → dftL L (shellLift n f) r = 0`;
2. Even-character symmetry: `r.val % 3 = 1 → dftL L (shellLift n f) (r + 3^(n+1)) = dftL L (shellLift n f) r`;
3. Odd-character antisymmetry: `r.val % 3 = 2 → dftL L (shellLift n f) (r + 3^(n+1)) = -dftL L (shellLift n f) r`;
4. Universal pointwise norm symmetry: `‖dftL L (shellLift n f) (r + 3^(n+1))‖ = ‖dftL L (shellLift n f) r‖`. -/
theorem shellLift_dft_dirichlet_decomp (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ)
    (r : ZMod (2 * 3 ^ (n + 1))) :
    (r.val % 3 = 0 → dftL (2 * 3 ^ (n + 1)) (shellLift n f) r = 0) ∧
    (r.val % 3 = 1 →
      dftL (2 * 3 ^ (n + 1)) (shellLift n f) (r + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))) =
        dftL (2 * 3 ^ (n + 1)) (shellLift n f) r) ∧
    (r.val % 3 = 2 →
      dftL (2 * 3 ^ (n + 1)) (shellLift n f) (r + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))) =
        -(dftL (2 * 3 ^ (n + 1)) (shellLift n f) r)) ∧
    ‖dftL (2 * 3 ^ (n + 1)) (shellLift n f) (r + ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1))))‖ =
      ‖dftL (2 * 3 ^ (n + 1)) (shellLift n f) r‖ := by
  let L := 2 * 3 ^ (n + 1)
  have hr_shift_mod3 : ∀ r' : ZMod L,
      ((r' + ((3 ^ (n + 1) : ℕ) : ZMod L)).val : ZMod 3) = (r'.val : ZMod 3) := by
    intro r'
    have hnat : r' + ((3 ^ (n + 1) : ℕ) : ZMod L) = ((r'.val + 3 ^ (n + 1) : ℕ) : ZMod L) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hnat, ZMod.val_natCast, ← ZMod.natCast_mod]
    have h3L : 3 ∣ L := by
      dsimp only [L]; rw [pow_succ']; exact ⟨2 * 3 ^ n, by ring⟩
    rw [Nat.mod_mod_of_dvd _ h3L]
    have h3p : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hmod_add : (r'.val + 3 ^ (n + 1)) % 3 = r'.val % 3 := by
      obtain ⟨q, hq⟩ := h3p
      rw [hq, Nat.add_mul_mod_self_left]
    rw [hmod_add, ZMod.natCast_mod]
  have h0_all : ∀ r' : ZMod L, r'.val % 3 = 0 → dftL L (shellLift n f) r' = 0 := by
    intro r' hr0
    rw [dftL_shellLift_eq]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hrZ : (r'.val : ZMod 3) = 0 := by rw [← ZMod.natCast_mod, hr0]; rfl
    have hne : (2 : ZMod 3) ^ s.val ≠ (r'.val : ZMod 3) := by
      rw [hrZ]
      rcases Nat.mod_two_eq_zero_or_one s.val with hev | hodd
      · rw [(two_pow_mod3_cases s.val).1 hev]; decide
      · rw [(two_pow_mod3_cases s.val).2 hodd]; decide
    simp only [hne, ↓reduceIte, mul_zero]
  have h1 : r.val % 3 = 1 → dftL L (shellLift n f) (r + ((3 ^ (n + 1) : ℕ) : ZMod L)) =
      dftL L (shellLift n f) r := by
    intro hr1
    rw [dftL_shellLift_eq, dftL_shellLift_eq]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hr_shift_mod3 r]
    by_cases heq : (2 : ZMod 3) ^ s.val = (r.val : ZMod 3)
    · simp only [heq, ↓reduceIte]
      have hrZ : (r.val : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, hr1]; rfl
      have hs_ev : s.val % 2 = 0 := by
        rcases Nat.mod_two_eq_zero_or_one s.val with hev | hodd
        · exact hev
        · rw [(two_pow_mod3_cases s.val).2 hodd, hrZ] at heq
          exact absurd heq (by decide)
      have harg :
          -((r + ((3 ^ (n + 1) : ℕ) : ZMod L)) * ((s.val : ℕ) : ZMod L)) =
            -(r * ((s.val : ℕ) : ZMod L)) +
              -(((3 ^ (n + 1) : ℕ) : ZMod L) * ((s.val : ℕ) : ZMod L)) := by ring
      rw [harg, eL_add, eL_half_shift_mul_eq n s.val]
      simp only [hs_ev, ↓reduceIte, mul_one]
    · simp only [heq, ↓reduceIte, mul_zero]
  have h2 : r.val % 3 = 2 → dftL L (shellLift n f) (r + ((3 ^ (n + 1) : ℕ) : ZMod L)) =
      -(dftL L (shellLift n f) r) := by
    intro hr2
    rw [dftL_shellLift_eq, dftL_shellLift_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hr_shift_mod3 r]
    by_cases heq : (2 : ZMod 3) ^ s.val = (r.val : ZMod 3)
    · simp only [heq, ↓reduceIte]
      have hrZ : (r.val : ZMod 3) = 2 := by rw [← ZMod.natCast_mod, hr2]; rfl
      have hs_odd : s.val % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one s.val with hev | hodd
        · rw [(two_pow_mod3_cases s.val).1 hev, hrZ] at heq
          exact absurd heq (by decide)
        · exact hodd
      have harg :
          -((r + ((3 ^ (n + 1) : ℕ) : ZMod L)) * ((s.val : ℕ) : ZMod L)) =
            -(r * ((s.val : ℕ) : ZMod L)) +
              -(((3 ^ (n + 1) : ℕ) : ZMod L) * ((s.val : ℕ) : ZMod L)) := by ring
      rw [harg, eL_add, eL_half_shift_mul_eq n s.val]
      simp only [show s.val % 2 ≠ 0 by omega, ↓reduceIte]
      ring
    · simp only [heq, ↓reduceIte, mul_zero, neg_zero]
  have hnorm : ‖dftL L (shellLift n f) (r + ((3 ^ (n + 1) : ℕ) : ZMod L))‖ =
      ‖dftL L (shellLift n f) r‖ := by
    have hcases : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
    rcases hcases with hr0 | hr1 | hr2
    · have hr0' : (r + ((3 ^ (n + 1) : ℕ) : ZMod L)).val % 3 = 0 := by
        have hv := congrArg ZMod.val (hr_shift_mod3 r)
        rw [ZMod.val_natCast, ZMod.val_natCast] at hv
        omega
      rw [h0_all r hr0, h0_all _ hr0']
    · rw [h1 hr1]
    · rw [h2 hr2, norm_neg]
  exact ⟨h0_all r, h1, h2, hnorm⟩

/-- Exact `L^2` norm of the `3`-fold phase-twisted lift:
`∑ t, ‖shellLift n f t‖^2 = 3 · ∑ s, ‖f s‖^2`. -/
theorem sum_norm_sq_shellLift (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) :
    ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellLift n f t‖ ^ 2 =
      3 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by
  rw [← Fintype.sum_equiv (zmodShellEquiv n) _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hterm : ∀ (s : ZMod (2 * 3 ^ n)) (k : Fin 3),
      ‖shellLift n f (zmodShellEquiv n (s, k))‖ ^ 2 = ‖f s‖ ^ 2 := by
    intro s k
    unfold shellLift
    have hproj : projShell n (zmodShellEquiv n (s, k)) = s := by
      dsimp only [zmodShellEquiv, Equiv.coe_fn_mk]
      have hzero : ((2 * 3 ^ n : ℕ) : ZMod (2 * 3 ^ n)) = 0 := ZMod.natCast_self _
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, hzero, mul_zero, add_zero, ZMod.natCast_zmod_val]
    rw [hproj, norm_mul, e3_norm, one_mul]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  norm_num

/-- **EXACT SYMMETRIZED PARSEVAL FORMULA FOR `shellOp n f` (`[IL1]`, ALL `n, f`)**:
`∑ t, ‖shellOp n f t‖^2 = (1 / L) · ∑ r, ‖dftL L (shellLift n f) r‖^2 · (5 / (25 - 16 cos^2(2π r/L)))`. -/
theorem shellOp_norm_sq_symmetrized (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) :
    ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOp n f t‖ ^ 2 =
      (((2 * 3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
        ∑ r : ZMod (2 * 3 ^ (n + 1)),
          ‖dftL (2 * 3 ^ (n + 1)) (shellLift n f) r‖ ^ 2 *
            (5 / (25 - 16 * (Real.cos (2 * Real.pi * (r.val : ℝ) / ((2 * 3 ^ (n + 1) : ℕ) : ℝ))) ^ 2)) := by
  let L := 2 * 3 ^ (n + 1)
  let h : ZMod L := ((3 ^ (n + 1) : ℕ) : ZMod L)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hpl :
      ∑ r : ZMod L, ‖dftL L (shellLift n f) r‖ ^ 2 / ‖2 * eL L r - 1‖ ^ 2 =
        (L : ℝ) * ∑ t : ZMod L, ‖shellOp n f t‖ ^ 2 := by
    have h0 := dftL_plancherel (2 * 3 ^ (n + 1)) (shellOp n f)
    simp_rw [dftL_shellOp, norm_div, div_pow] at h0
    exact h0
  have hshift_sum :
      ∑ r : ZMod L, ‖dftL L (shellLift n f) r‖ ^ 2 / ‖2 * eL L r - 1‖ ^ 2 =
        ∑ r : ZMod L, ‖dftL L (shellLift n f) r‖ ^ 2 / ‖2 * eL L (r + h) - 1‖ ^ 2 := by
    refine Fintype.sum_equiv (Equiv.addRight h) _ _ fun r => ?_
    dsimp only [Equiv.coe_addRight]
    have hns := (shellLift_dft_dirichlet_decomp n f r).2.2.2
    have hhh : r + h + h = r := by
      have h2h : h + h = 0 := by
        dsimp only [h]
        have hnat : ((3 ^ (n + 1) + 3 ^ (n + 1) : ℕ) : ZMod L) = 0 := by
          have heq : 3 ^ (n + 1) + 3 ^ (n + 1) = L := by dsimp only [L]; ring
          rw [heq, ZMod.natCast_self]
        simpa [Nat.cast_add] using hnat
      calc r + h + h = r + (h + h) := by ring
        _ = r := by rw [h2h, add_zero]
    rw [hns]
    congr 2
    rw [hhh]
  have hden_shift : ∀ r : ZMod L,
      ‖2 * eL L (r + h) - 1‖ ^ 2 =
        5 + 4 * Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ)) := by
    intro r
    set θ : ℝ := 2 * Real.pi * (r.val : ℝ) / (L : ℝ)
    have he : eL L (r + h) = -(↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I) := by
      rw [eL_add, eL_half_shift_eq_neg_one, mul_neg_one, eL_eq_exp_ofReal, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hre : (2 * eL L (r + h) - 1).re = -(2 * Real.cos θ + 1) := by
      rw [he]
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.re_ofNat, Complex.im_ofNat]
      ring
    have him : (2 * eL L (r + h) - 1).im = -(2 * Real.sin θ) := by
      rw [he]
      simp only [Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  have havg :
      (L : ℝ) * ∑ t : ZMod L, ‖shellOp n f t‖ ^ 2 =
        ∑ r : ZMod L,
          ‖dftL L (shellLift n f) r‖ ^ 2 *
            (5 / (25 - 16 * (Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ))) ^ 2)) := by
    have h2 :
        2 * ((L : ℝ) * ∑ t : ZMod L, ‖shellOp n f t‖ ^ 2) =
          ∑ r : ZMod L,
            (‖dftL L (shellLift n f) r‖ ^ 2 / ‖2 * eL L r - 1‖ ^ 2 +
              ‖dftL L (shellLift n f) r‖ ^ 2 / ‖2 * eL L (r + h) - 1‖ ^ 2) := by
      rw [Finset.sum_add_distrib, ← hshift_sum, ← hpl]; ring
    have hpt : ∀ r : ZMod L,
        ‖dftL L (shellLift n f) r‖ ^ 2 / ‖2 * eL L r - 1‖ ^ 2 +
          ‖dftL L (shellLift n f) r‖ ^ 2 / ‖2 * eL L (r + h) - 1‖ ^ 2 =
        2 * (‖dftL L (shellLift n f) r‖ ^ 2 *
          (5 / (25 - 16 * (Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ))) ^ 2))) := by
      intro r
      rw [(norm_sq_two_mul_eL_sub_one L r).1, hden_shift r]
      set c := Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ))
      have hc1 : -1 ≤ c := Real.neg_one_le_cos _
      have hc2 : c ≤ 1 := Real.cos_le_one _
      have hd1 : (5 - 4 * c : ℝ) ≠ 0 := by linarith
      have hd2 : (5 + 4 * c : ℝ) ≠ 0 := by linarith
      have hd3 : (25 - 16 * c ^ 2 : ℝ) ≠ 0 := by nlinarith
      have halg : 1 / (5 - 4 * c) + 1 / (5 + 4 * c) = 2 * (5 / (25 - 16 * c ^ 2)) := by
        rw [div_add_div _ _ hd1 hd2]
        have hprod : (5 - 4 * c) * (5 + 4 * c) = 25 - 16 * c ^ 2 := by ring
        rw [hprod]
        ring
      calc ‖dftL L (shellLift n f) r‖ ^ 2 / (5 - 4 * c) +
            ‖dftL L (shellLift n f) r‖ ^ 2 / (5 + 4 * c)
          = ‖dftL L (shellLift n f) r‖ ^ 2 * (1 / (5 - 4 * c) + 1 / (5 + 4 * c)) := by ring
        _ = ‖dftL L (shellLift n f) r‖ ^ 2 * (2 * (5 / (25 - 16 * c ^ 2))) := by rw [halg]
        _ = 2 * (‖dftL L (shellLift n f) r‖ ^ 2 * (5 / (25 - 16 * c ^ 2))) := by ring
    simp_rw [hpt, ← Finset.mul_sum] at h2
    linarith
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  rw [← havg]
  dsimp only [L] at hLne ⊢
  field_simp [hLne]

/-- **UNCONDITIONAL SHARP `[3/5, 5/3]` SPECTRAL ENVELOPE THEOREM (`[IL1]`, ALL `n : ℕ, f`)**:
for EVERY level `n : ℕ` and EVERY `f : ZMod (2 · 3^n) → ℂ`,
`(3 / 5) · ∑ s, ‖f s‖^2 ≤ ∑ t, ‖shellOp n f t‖^2 ≤ (5 / 3) · ∑ s, ‖f s‖^2`! -/
theorem shellOp_sharp_l2_envelope (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) :
    (3 / 5 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 ≤
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOp n f t‖ ^ 2 ∧
    ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOp n f t‖ ^ 2 ≤
      (5 / 3 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by
  let L := 2 * 3 ^ (n + 1)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by positivity)
  have hsym := shellOp_norm_sq_symmetrized n f
  have hpl_lift :
      ∑ r : ZMod L, ‖dftL L (shellLift n f) r‖ ^ 2 =
        (L : ℝ) * (3 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2) := by
    rw [dftL_plancherel L (shellLift n f), sum_norm_sq_shellLift]
  have hkern : ∀ r : ZMod L,
      (1 / 5 : ℝ) ≤ 5 / (25 - 16 * (Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ))) ^ 2) ∧
      5 / (25 - 16 * (Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ))) ^ 2) ≤ (5 / 9 : ℝ) := by
    intro r
    set c := Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ))
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have hc_sq_le : c ^ 2 ≤ 1 := by nlinarith
    have hc_sq_nn : 0 ≤ c ^ 2 := sq_nonneg c
    have hden_pos : 0 < 25 - 16 * c ^ 2 := by nlinarith
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hden_pos]; linarith
    · rw [div_le_div_iff₀ hden_pos (by norm_num)]; linarith
  have hlo_sum :
      (1 / 5 : ℝ) * ∑ r : ZMod L, ‖dftL L (shellLift n f) r‖ ^ 2 ≤
        ∑ r : ZMod L, ‖dftL L (shellLift n f) r‖ ^ 2 *
          (5 / (25 - 16 * (Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ))) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hkern r).1 (sq_nonneg _)
  have hhi_sum :
      ∑ r : ZMod L, ‖dftL L (shellLift n f) r‖ ^ 2 *
          (5 / (25 - 16 * (Real.cos (2 * Real.pi * (r.val : ℝ) / (L : ℝ))) ^ 2)) ≤
        (5 / 9 : ℝ) * ∑ r : ZMod L, ‖dftL L (shellLift n f) r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (hkern r).2 (sq_nonneg _)
  rw [hpl_lift] at hlo_sum hhi_sum
  have hinv_nn : (0 : ℝ) ≤ ((L : ℝ)⁻¹) := by positivity
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  rw [hsym]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo_sum hinv_nn
    have heq : (L : ℝ)⁻¹ * ((1 / 5 : ℝ) * ((L : ℝ) * (3 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2))) =
        (3 / 5 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by field_simp [hLne]
    rwa [heq] at h1
  · have h2 := mul_le_mul_of_nonneg_left hhi_sum hinv_nn
    have heq : (L : ℝ)⁻¹ * ((5 / 9 : ℝ) * ((L : ℝ) * (3 * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2))) =
        (5 / 3 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 := by field_simp [hLne]; ring
    rwa [heq] at h2

/-- Immediate shell-energy `[3/5, 5/3]` envelope on `primFourierL2` and `shellL2` (`∀ n : ℕ`). -/
theorem primFourierL2_and_shellL2_step_envelope (n : ℕ) :
    ((3 / 5 : ℝ) * primFourierL2 (n + 1) ≤ primFourierL2 (n + 2) ∧
      primFourierL2 (n + 2) ≤ (5 / 3 : ℝ) * primFourierL2 (n + 1)) ∧
    ((3 / 5 : ℝ) * shellL2 n ≤ shellL2 (n + 1) ∧
      shellL2 (n + 1) ≤ (5 / 3 : ℝ) * shellL2 n) := by
  have hp : (3 / 5 : ℝ) * primFourierL2 (n + 1) ≤ primFourierL2 (n + 2) ∧
      primFourierL2 (n + 2) ≤ (5 / 3 : ℝ) * primFourierL2 (n + 1) := by
    rw [primFourierL2_eq_sum_shellCharVec n, primFourierL2_eq_sum_shellCharVec (n + 1),
      shellCharVec_succ_eq_shellOp n]
    exact shellOp_sharp_l2_envelope n (shellCharVec n)
  have hs : (3 / 5 : ℝ) * shellL2 n ≤ shellL2 (n + 1) ∧
      shellL2 (n + 1) ≤ (5 / 3 : ℝ) * shellL2 n := by
    rw [shellL2_eq_sum_shellCharVec n, shellL2_eq_sum_shellCharVec (n + 1),
      shellCharVec_succ_eq_shellOp (n + 1)]
    exact shellOp_sharp_l2_envelope (n + 1) (shellCharVec (n + 1))
  exact ⟨hp, hs⟩

end DirichletDecompositionAndSharpEnvelope

/-!
## §3. Monotonic `S_1` `2`-Mode Wall-1 Reduction (`w0Mode`, `w1Mode`), Exact `m = 1` Witness `5/7`, & `w_0 → L^q` Closure Criterion
-/

section S1TwoModeReduction

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

/-- `m`-fold iteration of the shell-to-shell operator `shellOp` starting from `S_1 ≅ ZMod 2`. -/
noncomputable def shellIter : (m : ℕ) → (ZMod (2 * 3 ^ 0) → ℂ) → (ZMod (2 * 3 ^ m) → ℂ)
  | 0, f => f
  | m + 1, f => shellOp m (shellIter m f)

/-- Canonical `S_1` basis vector `e_0` (`1` at `0`, `0` at `1`). -/
def e0Mode : ZMod (2 * 3 ^ 0) → ℂ := fun t => if t = 0 then 1 else 0

/-- Canonical `S_1` basis vector `e_1` (`1` at `1`, `0` at `0`). -/
def e1Mode : ZMod (2 * 3 ^ 0) → ℂ := fun t => if t = 1 then 1 else 0

/-- Canonical `S_1` propagated mode `w_0^{(m)} = A_{m+1} ⋯ A_2 e_0`. -/
noncomputable def w0Mode (m : ℕ) : ZMod (2 * 3 ^ m) → ℂ := shellIter m e0Mode

/-- Canonical `S_1` propagated mode `w_1^{(m)} = A_{m+1} ⋯ A_2 e_1`. -/
noncomputable def w1Mode (m : ℕ) : ZMod (2 * 3 ^ m) → ℂ := shellIter m e1Mode

/-- Anti-unitary half-shift involution `(J_m f)(t) = conj (f (t + 3^m))` on `ZMod (2 · 3^m)`. -/
noncomputable def antiHalfShift (m : ℕ) (f : ZMod (2 * 3 ^ m) → ℂ) (t : ZMod (2 * 3 ^ m)) : ℂ :=
  starRingEnd ℂ (f (t + ((3 ^ m : ℕ) : ZMod (2 * 3 ^ m))))

theorem shellOp_linear (n : ℕ) (a b : ℂ) (f g : ZMod (2 * 3 ^ n) → ℂ) :
    shellOp n (fun s => a * f s + b * g s) =
      fun t => a * shellOp n f t + b * shellOp n g t := by
  refine (shellOp_eq_unique n (fun s => a * f s + b * g s)
    (fun t => a * shellOp n f t + b * shellOp n g t) fun t => ?_).symm
  have hf := shellOp_recurrence n f t
  have hg := shellOp_recurrence n g t
  unfold shellLift at hf hg ⊢
  linear_combination a * hf + b * hg

theorem shellIter_linear (m : ℕ) (a b : ℂ) (f g : ZMod (2 * 3 ^ 0) → ℂ) :
    shellIter m (fun s => a * f s + b * g s) =
      fun t => a * shellIter m f t + b * shellIter m g t := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [shellIter, ih, shellOp_linear]

theorem shellCharVec_eq_shellIter (m : ℕ) :
    shellCharVec m = shellIter m (shellCharVec 0) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [shellCharVec_succ_eq_shellOp, ih]
      rfl

/-- Exact intertwining of the anti-unitary involution `antiHalfShift` with `shellOp`:
`J_{n+1} (shellOp n f) = shellOp n (J_n f)` for EVERY `n : ℕ` and EVERY `f`. -/
theorem antiHalfShift_shellOp (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ) :
    antiHalfShift (n + 1) (shellOp n f) = shellOp n (antiHalfShift n f) := by
  refine shellOp_eq_unique n (antiHalfShift n f) (antiHalfShift (n + 1) (shellOp n f)) fun t => ?_
  let h := ((3 ^ (n + 1) : ℕ) : ZMod (2 * 3 ^ (n + 1)))
  unfold antiHalfShift
  have h2star : (2 : ℂ) = starRingEnd ℂ (2 : ℂ) := (map_ofNat (starRingEnd ℂ) 2).symm
  have hlhs :
      2 * starRingEnd ℂ (shellOp n f (t + 1 + h)) - starRingEnd ℂ (shellOp n f (t + h)) =
        starRingEnd ℂ (2 * shellOp n f ((t + h) + 1) - shellOp n f (t + h)) := by
    rw [map_sub, map_mul, ← h2star]
    have hcomm : t + 1 + h = t + h + 1 := by ring
    rw [hcomm]
  rw [hlhs, shellOp_recurrence n f (t + h)]
  unfold shellLift
  rw [map_mul, twoPowMod_half_shift, e3_conj, neg_neg]
  congr 2
  have hproj_h : projShell n h = ((3 ^ n : ℕ) : ZMod (2 * 3 ^ n)) := by
    dsimp only [h]
    rw [map_natCast]
    have h3 : 3 ^ (n + 1) = 2 * 3 ^ n + 3 ^ n := by rw [pow_succ']; ring
    have hzero : ((2 * 3 ^ n : ℕ) : ZMod (2 * 3 ^ n)) = 0 := ZMod.natCast_self _
    rw [h3, Nat.cast_add, hzero, zero_add]
  rw [map_add, hproj_h]

/-- Exact symmetry `w_1^{(m)} = J_m w_0^{(m)}` and equal `L^2` energy `‖w_1^{(m)}‖_2^2 = ‖w_0^{(m)}‖_2^2`. -/
theorem w1Mode_eq_antiHalfShift_w0Mode (m : ℕ) :
    w1Mode m = antiHalfShift m (w0Mode m) ∧
    ∑ t : ZMod (2 * 3 ^ m), ‖w1Mode m t‖ ^ 2 = ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 := by
  have heq : w1Mode m = antiHalfShift m (w0Mode m) := by
    induction m with
    | zero =>
        funext t
        unfold w1Mode w0Mode shellIter antiHalfShift e0Mode e1Mode
        have hcases : t = 0 ∨ t = 1 := by
          have hlt := ZMod.val_lt t
          have hv : t.val = 0 ∨ t.val = 1 := by omega
          rcases hv with h0 | h1
          · left; rw [← ZMod.natCast_zmod_val t, h0]; rfl
          · right; rw [← ZMod.natCast_zmod_val t, h1]; rfl
        rcases hcases with rfl | rfl
        · have h01 : (0 : ZMod (2 * 3 ^ 0)) ≠ 1 := by decide
          have h10 : ((0 : ZMod (2 * 3 ^ 0)) + ((3 ^ 0 : ℕ) : ZMod (2 * 3 ^ 0))) ≠ 0 := by decide
          simp only [h01, h10, ↓reduceIte, map_zero]
        · have h11 : ((1 : ZMod (2 * 3 ^ 0)) + ((3 ^ 0 : ℕ) : ZMod (2 * 3 ^ 0))) = 0 := by decide
          simp only [h11, ↓reduceIte, map_one]
    | succ m ih =>
        change shellOp m (w1Mode m) = antiHalfShift (m + 1) (shellOp m (w0Mode m))
        rw [ih, ← antiHalfShift_shellOp]
  refine ⟨heq, ?_⟩
  rw [heq]
  unfold antiHalfShift
  simp_rw [Complex.norm_conj]
  exact Fintype.sum_equiv (Equiv.addRight ((3 ^ m : ℕ) : ZMod (2 * 3 ^ m))) _ _ fun _ => rfl

/-- **Exact `S_1` `2`-Mode Decomposition (`[IL1]`, ALL `m : ℕ`)**:
`shellCharVec m t = syrCharFun 1 1 · w0Mode m t + syrCharFun 1 2 · w1Mode m t`. -/
theorem shellCharVec_eq_s1_two_mode (m : ℕ) (t : ZMod (2 * 3 ^ m)) :
    shellCharVec m t =
      syrCharFun 1 (1 : ZMod 3) * w0Mode m t + syrCharFun 1 (2 : ZMod 3) * w1Mode m t := by
  have hbase : shellCharVec 0 =
      fun s => syrCharFun 1 (1 : ZMod 3) * e0Mode s + syrCharFun 1 (2 : ZMod 3) * e1Mode s := by
    funext s
    have hcases : s = 0 ∨ s = 1 := by
      have hlt := ZMod.val_lt s
      have hv : s.val = 0 ∨ s.val = 1 := by omega
      rcases hv with h0 | h1
      · left; rw [← ZMod.natCast_zmod_val s, h0]; rfl
      · right; rw [← ZMod.natCast_zmod_val s, h1]; rfl
    rcases hcases with rfl | rfl
    · have h01 : (0 : ZMod (2 * 3 ^ 0)) ≠ 1 := by decide
      have htp : twoPowMod 0 0 = (1 : ZMod 3) := by decide
      simp [shellCharVec, e0Mode, e1Mode, h01, htp]
    · have h10 : (1 : ZMod (2 * 3 ^ 0)) ≠ 0 := by decide
      have htp : twoPowMod 0 1 = (2 : ZMod 3) := by decide
      simp [shellCharVec, e0Mode, e1Mode, h10, htp]
  have h := congrFun (shellCharVec_eq_shellIter m) t
  rw [h, hbase, shellIter_linear]
  rfl

/-- **`S_1` `2`-Mode Wall-1 Energy Reduction (`[IL1]`, ALL `m, n : ℕ`)**:
1. `primFourierL2 (m + 1) ≤ (4 / 3) · ∑ t, ‖w0Mode m t‖^2`,
2. `shellL2 n ≤ (4 / 3) · ∑ t, ‖w0Mode (n + 1) t‖^2`,
3. `(3 / 5) · ∑ ‖w0Mode m‖^2 ≤ ∑ ‖w0Mode (m + 1)‖^2 ≤ (5 / 3) · ∑ ‖w0Mode m‖^2`. -/
theorem primFourierL2_and_shellL2_le_four_thirds_w0Mode (m : ℕ) :
    primFourierL2 (m + 1) ≤ (4 / 3 : ℝ) * ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 ∧
    shellL2 m ≤ (4 / 3 : ℝ) * ∑ t : ZMod (2 * 3 ^ (m + 1)), ‖w0Mode (m + 1) t‖ ^ 2 ∧
    ((3 / 5 : ℝ) * ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 ≤
      ∑ t : ZMod (2 * 3 ^ (m + 1)), ‖w0Mode (m + 1) t‖ ^ 2 ∧
    ∑ t : ZMod (2 * 3 ^ (m + 1)), ‖w0Mode (m + 1) t‖ ^ 2 ≤
      (5 / 3 : ℝ) * ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2) := by
  have hprim : ∀ k : ℕ,
      primFourierL2 (k + 1) ≤ (4 / 3 : ℝ) * ∑ t : ZMod (2 * 3 ^ k), ‖w0Mode k t‖ ^ 2 := by
    intro k
    rw [primFourierL2_eq_sum_shellCharVec k]
    have hc1 : ‖syrCharFun 1 (1 : ZMod 3)‖ ^ 2 = (1 / 3 : ℝ) := by
      rw [norm_syrCharFun_one 1 (by decide), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hc2 : ‖syrCharFun 1 (2 : ZMod 3)‖ ^ 2 = (1 / 3 : ℝ) := by
      rw [norm_syrCharFun_one 2 (by decide), div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hpt : ∀ t : ZMod (2 * 3 ^ k),
        ‖shellCharVec k t‖ ^ 2 ≤ (2 / 3 : ℝ) * (‖w0Mode k t‖ ^ 2 + ‖w1Mode k t‖ ^ 2) := by
      intro t
      rw [shellCharVec_eq_s1_two_mode k t]
      set a := syrCharFun 1 (1 : ZMod 3) * w0Mode k t
      set b := syrCharFun 1 (2 : ZMod 3) * w1Mode k t
      have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
      have hsq : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
        have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
          nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      have ha : ‖a‖ ^ 2 = (1 / 3 : ℝ) * ‖w0Mode k t‖ ^ 2 := by
        dsimp only [a]; rw [norm_mul, mul_pow, hc1]
      have hb : ‖b‖ ^ 2 = (1 / 3 : ℝ) * ‖w1Mode k t‖ ^ 2 := by
        dsimp only [b]; rw [norm_mul, mul_pow, hc2]
      linarith
    calc ∑ t : ZMod (2 * 3 ^ k), ‖shellCharVec k t‖ ^ 2
        ≤ ∑ t : ZMod (2 * 3 ^ k), (2 / 3 : ℝ) * (‖w0Mode k t‖ ^ 2 + ‖w1Mode k t‖ ^ 2) :=
          Finset.sum_le_sum fun t _ => hpt t
      _ = (2 / 3 : ℝ) * (∑ t : ZMod (2 * 3 ^ k), ‖w0Mode k t‖ ^ 2 +
            ∑ t : ZMod (2 * 3 ^ k), ‖w1Mode k t‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = (4 / 3 : ℝ) * ∑ t : ZMod (2 * 3 ^ k), ‖w0Mode k t‖ ^ 2 := by
          rw [(w1Mode_eq_antiHalfShift_w0Mode k).2]; ring
  refine ⟨hprim m, ?_, shellOp_sharp_l2_envelope m (w0Mode m)⟩
  rw [← primFourierL2_eq_shellL2 m]
  exact hprim (m + 1)

/-- **Exact `m = 0` and `m = 1` Witnesses for `w0Mode` (`[IL1]`)**:
`∑ t : ZMod 2, ‖w0Mode 0 t‖^2 = 1` and **`∑ t : ZMod 6, ‖w0Mode 1 t‖^2 = 5 / 7`**! -/
theorem w0Mode_zero_and_one_norm_sq :
    ∑ t : ZMod (2 * 3 ^ 0), ‖w0Mode 0 t‖ ^ 2 = 1 ∧
    ∑ t : ZMod (2 * 3 ^ 1), ‖w0Mode 1 t‖ ^ 2 = 5 / 7 := by
  have h0 : ∑ t : ZMod (2 * 3 ^ 0), ‖w0Mode 0 t‖ ^ 2 = 1 := by
    have hfin2 : (Finset.univ : Finset (ZMod (2 * 3 ^ 0))) = {0, 1} := by decide
    rw [hfin2, Finset.sum_pair (by decide : (0 : ZMod (2 * 3 ^ 0)) ≠ 1)]
    have h01 : (1 : ZMod (2 * 3 ^ 0)) ≠ 0 := by decide
    simp [w0Mode, shellIter, e0Mode, h01]
  have h1 : ∑ t : ZMod (2 * 3 ^ 1), ‖w0Mode 1 t‖ ^ 2 = 5 / 7 := by
    have hpl := dftL_plancherel (2 * 3 ^ 1) (w0Mode 1)
    change ∑ r : ZMod (2 * 3 ^ 1), ‖dftL (2 * 3 ^ 1) (shellOp 0 e0Mode) r‖ ^ 2 =
      ((2 * 3 ^ 1 : ℕ) : ℝ) * ∑ t : ZMod (2 * 3 ^ 1), ‖w0Mode 1 t‖ ^ 2 at hpl
    simp_rw [dftL_shellOp, norm_div, div_pow] at hpl
    have hdft0 : ∀ r : ZMod (2 * 3 ^ 1),
        dftL (2 * 3 ^ 1) (shellLift 0 e0Mode) r =
          if (1 : ZMod 3) = (r.val : ZMod 3) then (3 : ℂ) * e3 2 (1 : ZMod 9) else 0 := by
      intro r
      rw [dftL_shellLift_eq 0 e0Mode r]
      have hfin2 : (Finset.univ : Finset (ZMod (2 * 3 ^ 0))) = {0, 1} := by decide
      rw [hfin2, Finset.sum_pair (by decide : (0 : ZMod (2 * 3 ^ 0)) ≠ 1)]
      have ht1 : shellLift 0 e0Mode ((1 : ℕ) : ZMod (2 * 3 ^ 1)) = 0 := by
        unfold shellLift e0Mode
        have hp : projShell 0 ((1 : ℕ) : ZMod (2 * 3 ^ 1)) = 1 := by decide
        have h10 : (1 : ZMod (2 * 3 ^ 0)) ≠ 0 := by decide
        rw [hp]; simp [h10]
      have hv0 : (0 : ZMod (2 * 3 ^ 0)).val = 0 := rfl
      have hv1 : (1 : ZMod (2 * 3 ^ 0)).val = 1 := by decide
      rw [hv0, hv1, ht1, zero_mul, zero_mul, add_zero]
      have ht0 : shellLift 0 e0Mode ((0 : ℕ) : ZMod (2 * 3 ^ 1)) = e3 2 (1 : ZMod 9) := by
        unfold shellLift e0Mode
        have hp : projShell 0 ((0 : ℕ) : ZMod (2 * 3 ^ 1)) = 0 := by decide
        have htp : twoPowMod 1 ((0 : ℕ) : ZMod (2 * 3 ^ 1)) = (1 : ZMod 9) := by decide
        rw [hp, htp]; simp
      rw [ht0, Nat.cast_zero, mul_zero, neg_zero, eL_zero, mul_one, pow_zero]
      split_ifs <;> ring
    have hfin6 : (Finset.univ : Finset (ZMod (2 * 3 ^ 1))) = {0, 1, 2, 3, 4, 5} := by decide
    conv_lhs at hpl => rw [hfin6]
    simp only [Finset.sum_insert (by decide : (0 : ZMod (2 * 3 ^ 1)) ∉ ({1, 2, 3, 4, 5} : Finset (ZMod (2 * 3 ^ 1)))),
      Finset.sum_insert (by decide : (1 : ZMod (2 * 3 ^ 1)) ∉ ({2, 3, 4, 5} : Finset (ZMod (2 * 3 ^ 1)))),
      Finset.sum_insert (by decide : (2 : ZMod (2 * 3 ^ 1)) ∉ ({3, 4, 5} : Finset (ZMod (2 * 3 ^ 1)))),
      Finset.sum_insert (by decide : (3 : ZMod (2 * 3 ^ 1)) ∉ ({4, 5} : Finset (ZMod (2 * 3 ^ 1)))),
      Finset.sum_insert (by decide : (4 : ZMod (2 * 3 ^ 1)) ∉ ({5} : Finset (ZMod (2 * 3 ^ 1)))),
      Finset.sum_singleton] at hpl
    have hns0 : ‖dftL (2 * 3 ^ 1) (shellLift 0 e0Mode) 0‖ ^ 2 = 0 := by
      rw [hdft0 0]
      simp only [show (1 : ZMod 3) ≠ ((0 : ZMod (2 * 3 ^ 1)).val : ZMod 3) by decide, ↓reduceIte,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hns2 : ‖dftL (2 * 3 ^ 1) (shellLift 0 e0Mode) 2‖ ^ 2 = 0 := by
      rw [hdft0 2]
      simp only [show (1 : ZMod 3) ≠ ((2 : ZMod (2 * 3 ^ 1)).val : ZMod 3) by decide, ↓reduceIte,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hns3 : ‖dftL (2 * 3 ^ 1) (shellLift 0 e0Mode) 3‖ ^ 2 = 0 := by
      rw [hdft0 3]
      simp only [show (1 : ZMod 3) ≠ ((3 : ZMod (2 * 3 ^ 1)).val : ZMod 3) by decide, ↓reduceIte,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hns5 : ‖dftL (2 * 3 ^ 1) (shellLift 0 e0Mode) 5‖ ^ 2 = 0 := by
      rw [hdft0 5]
      simp only [show (1 : ZMod 3) ≠ ((5 : ZMod (2 * 3 ^ 1)).val : ZMod 3) by decide, ↓reduceIte,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hns1 : ‖dftL (2 * 3 ^ 1) (shellLift 0 e0Mode) 1‖ ^ 2 = 9 := by
      rw [hdft0 1]
      have hcond : (1 : ZMod 3) = ((1 : ZMod (2 * 3 ^ 1)).val : ZMod 3) := by decide
      simp only [hcond, ↓reduceIte, norm_mul, e3_norm, mul_one]
      norm_num
    have hns4 : ‖dftL (2 * 3 ^ 1) (shellLift 0 e0Mode) 4‖ ^ 2 = 9 := by
      rw [hdft0 4]
      have hcond : (1 : ZMod 3) = ((4 : ZMod (2 * 3 ^ 1)).val : ZMod 3) := by decide
      simp only [hcond, ↓reduceIte, norm_mul, e3_norm, mul_one]
      norm_num
    have hden1 : ‖2 * eL (2 * 3 ^ 1) 1 - 1‖ ^ 2 = 3 := by
      rw [(norm_sq_two_mul_eL_sub_one (2 * 3 ^ 1) 1).1]
      have hv : (1 : ZMod (2 * 3 ^ 1)).val = 1 := by decide
      rw [hv]
      have hang : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 * 3 ^ 1 : ℕ) : ℝ) = Real.pi / 3 := by
        push_cast; ring
      rw [hang, Real.cos_pi_div_three]; norm_num
    have hden4 : ‖2 * eL (2 * 3 ^ 1) 4 - 1‖ ^ 2 = 7 := by
      rw [(norm_sq_two_mul_eL_sub_one (2 * 3 ^ 1) 4).1]
      have hv : (4 : ZMod (2 * 3 ^ 1)).val = 4 := by decide
      rw [hv]
      have hang : 2 * Real.pi * ((4 : ℕ) : ℝ) / ((2 * 3 ^ 1 : ℕ) : ℝ) = Real.pi / 3 + Real.pi := by
        push_cast; ring
      rw [hang, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
    rw [hns0, hns1, hns2, hns3, hns4, hns5, hden1, hden4] at hpl
    norm_num at hpl
    linarith
  exact ⟨h0, h1⟩

/-- **DIRECT WALL-1 `S_1`-MODE-TO-`L^q` CLOSURE CRITERION (`[IL1]`)**:
any uniform bound `∀ m, ∑ t : ZMod (2 · 3^m), ‖w0Mode m t‖^2 ≤ C` unconditionally yields
`∀ n, shellL2 n ≤ (4/3) C` and uniform `L^q` moment bounds `sup_n E[h_n^q] < ∞` for EVERY
`q ∈ (1, 2)`! -/
theorem syrDens_lq_uniform_bound_of_w0Mode_bound {C : ℝ}
    (hbound : ∀ m : ℕ, ∑ t : ZMod (2 * 3 ^ m), ‖w0Mode m t‖ ^ 2 ≤ C) :
    (∀ n : ℕ, shellL2 n ≤ (4 / 3 : ℝ) * C) ∧
    (∀ q : ℝ, 1 < q → q < 2 → ∀ n : ℕ,
      syrDensMoment n q ≤
        max 1 (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((3 / 2 : ℝ) * C) ^ (q / 2))) := by
  have hsh : ∀ n : ℕ, shellL2 n ≤ (4 / 3 : ℝ) * C := fun n =>
    le_trans (primFourierL2_and_shellL2_le_four_thirds_w0Mode n).2.1
      (mul_le_mul_of_nonneg_left (hbound (n + 1)) (by norm_num))
  refine ⟨hsh, fun q hq1 hq2 n => ?_⟩
  have hres := syrDens_lq_uniform_bound_of_shellL2_bound hsh hq1 hq2 n
  have hmul : (9 / 8 : ℝ) * ((4 / 3 : ℝ) * C) = (3 / 2 : ℝ) * C := by ring
  rwa [hmul] at hres

end S1TwoModeReduction

/-!
## §4. Cone-`𝓡` Weighted Operator `L_θ` Spectral Formula, Sharp Dichotomy, & Explicit `3`-Adic Fractal Pole Sequence
-/

section ConeRWeightedOperatorAndFractalPoles

open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

/-- Exact Cone-`𝓡` weighted transfer operator `L_θ` spectral rate `ρ(L_θ) = 3^{-θ} / (2^{1 - θ} - 1) = κ_{1 - θ}`. -/
noncomputable def coneWeightRate (θ : ℝ) : ℝ :=
  (3 : ℝ) ^ (-θ) / ((2 : ℝ) ^ (1 - θ) - 1)

/-- Explicit `3`-adic fractal-pole approximation sequence inside Cone `𝓡`:
`poleApprox v = (3^(2v) - 1) / 4` (`v ≥ 1`), converging `3`-adically to `(0, -1/4) ∈ 𝓢`. -/
def poleApprox (v : ℕ) : ℕ :=
  (3 ^ (2 * v) - 1) / 4

/-- **EXACT CONE-`𝓡` WEIGHTED OPERATOR `L_θ` BRANCH-SUM IDENTITY (`[IL1]`, ALL `θ < 1`)**:
`∑'_j ∑'_ℓ 2^{-(j + ℓ + 2)} · (2^{j + 1} / 3)^θ = 3^{-θ} / (2^{1 - θ} - 1) = coneWeightRate θ`. -/
theorem coneWeightRate_eq_branch_tsum {θ : ℝ} (hθ : θ < 1) :
    ∑' j : ℕ, ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ (j + ℓ + 2) * ((2 : ℝ) ^ (j + 1) / 3) ^ θ =
      coneWeightRate θ := by
  have hinner : ∀ j : ℕ,
      ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ (j + ℓ + 2) * ((2 : ℝ) ^ (j + 1) / 3) ^ θ =
        (3 : ℝ) ^ (-θ) * ((2 : ℝ) ^ (θ - 1)) ^ (j + 1) := by
    intro j
    have hfactor : ∀ ℓ : ℕ,
        (1 / 2 : ℝ) ^ (j + ℓ + 2) * ((2 : ℝ) ^ (j + 1) / 3) ^ θ =
          ((1 / 2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j + 1) / 3) ^ θ) *
            ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ ℓ) := by
      intro ℓ
      have hexp : j + ℓ + 2 = (j + 1) + (ℓ + 1) := by omega
      rw [hexp, pow_add, pow_succ']
      ring
    simp_rw [hfactor, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)]
    have hhalf : (1 / 2 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ = 1 := by norm_num
    rw [hhalf, mul_one]
    rw [Real.div_rpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (j + 1)) (by norm_num : (0 : ℝ) ≤ 3)]
    conv_lhs =>
      rhs
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have h2pow : (1 / 2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j + 1)) ^ θ =
        ((2 : ℝ) ^ (θ - 1)) ^ (j + 1) := by
      rw [← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (θ - 1)) (j + 1),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ) (j + 1),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    calc (1 / 2 : ℝ) ^ (j + 1) * (((2 : ℝ) ^ (j + 1)) ^ θ * (3 : ℝ) ^ (-θ))
        = (3 : ℝ) ^ (-θ) * ((1 / 2 : ℝ) ^ (j + 1) * ((2 : ℝ) ^ (j + 1)) ^ θ) := by ring
      _ = (3 : ℝ) ^ (-θ) * ((2 : ℝ) ^ (θ - 1)) ^ (j + 1) := by rw [h2pow]
  simp_rw [hinner, tsum_mul_left]
  set r : ℝ := (2 : ℝ) ^ (θ - 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hshift : (fun j : ℕ => r ^ (j + 1)) = fun j : ℕ => r * r ^ j := by
    ext j; rw [pow_succ']
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  have hr_pos : 0 < r := by positivity
  have hr_inv : r⁻¹ = (2 : ℝ) ^ (1 - θ) := by
    dsimp only [r]
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1; ring
  have h1mr : 1 - r ≠ 0 := by linarith
  have hden : (2 : ℝ) ^ (1 - θ) - 1 ≠ 0 := by
    rw [← hr_inv]
    have hgt : 1 < r⁻¹ := one_lt_inv_iff₀.mpr ⟨hr_pos, hr1⟩
    linarith
  have hgeom : r * (1 - r)⁻¹ = ((2 : ℝ) ^ (1 - θ) - 1)⁻¹ := by
    rw [← hr_inv]
    field_simp [hr_pos.ne', h1mr]
  unfold coneWeightRate
  rw [hgeom, div_eq_mul_inv]

/-- **EXACT UNIFYING IDENTITY LINKING CONE-`𝓡` `L_θ` AND TAO'S `L^q` LYAPUNOV FUNCTION (`∀ θ < 1`)**:
`1 - lyapunovPhi (1 - θ) = (1 - (1 / 4)^(1 - θ)) · (1 - coneWeightRate θ)`. -/
theorem one_sub_lyapunovPhi_eq_coneWeightRate {θ : ℝ} (hθ : θ < 1) :
    1 - lyapunovPhi (1 - θ) =
      (1 - (1 / 4 : ℝ) ^ (1 - θ)) * (1 - coneWeightRate θ) := by
  set q : ℝ := 1 - θ
  have hq : 0 < q := by linarith
  have h2q_gt : 1 < (2 : ℝ) ^ q := Real.one_lt_rpow (by norm_num) hq
  have h2q_pos : 0 < (2 : ℝ) ^ q := by positivity
  have hden : (2 : ℝ) ^ q - 1 ≠ 0 := by linarith
  have h4q : (1 / 4 : ℝ) ^ q = ((2 : ℝ) ^ q * (2 : ℝ) ^ q)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4), ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h34 : (3 / 4 : ℝ) ^ q = (3 : ℝ) ^ q * ((2 : ℝ) ^ q * (2 : ℝ) ^ q)⁻¹ := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h32 : (3 / 2 : ℝ) ^ q = (3 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹ := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv]
  have h3m : (3 : ℝ) ^ (-θ) = (1 / 3 : ℝ) * (3 : ℝ) ^ q := by
    have hq_eq : -θ = q - 1 := by dsimp only [q]; ring
    rw [hq_eq, Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]
    ring
  unfold lyapunovPhi coneWeightRate
  change 1 - ((1 / 3 : ℝ) * (3 / 4 : ℝ) ^ q + (1 / 3 : ℝ) * (3 / 2 : ℝ) ^ q + (1 / 4 : ℝ) ^ q) =
    (1 - (1 / 4 : ℝ) ^ q) * (1 - (3 : ℝ) ^ (-θ) / ((2 : ℝ) ^ q - 1))
  rw [h4q, h34, h32, h3m]
  field_simp [h2q_pos.ne', hden]
  ring

/-- **EXACT SHARP CONE-`𝓡` `L_θ` SPECTRAL DICHOTOMY (`[IL1]`, ALL `θ < 1`)**:
1. Exact unit roots: `coneWeightRate 0 = 1` and `coneWeightRate (-1) = 1`;
2. Strict contraction on the negative-power window `θ ∈ (-1, 0)`: `coneWeightRate θ < 1`;
3. Strict expansion on the positive-power window `θ ∈ (0, 1)`: `1 < coneWeightRate θ`;
4. Strict expansion below `-1`: `∀ θ < -1, 1 < coneWeightRate θ`. -/
theorem coneWeightRate_sharp_dichotomy :
    coneWeightRate 0 = 1 ∧
    coneWeightRate (-1) = 1 ∧
    (∀ θ : ℝ, -1 < θ → θ < 0 → coneWeightRate θ < 1) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → 1 < coneWeightRate θ) ∧
    (∀ θ : ℝ, θ < -1 → 1 < coneWeightRate θ) := by
  have h0 : coneWeightRate 0 = 1 := by unfold coneWeightRate; norm_num
  have hm1 : coneWeightRate (-1) = 1 := by unfold coneWeightRate; norm_num
  let g : ℝ → ℝ := fun θ => (2 / 3 : ℝ) ^ θ + (2 : ℝ) ^ θ
  have hpow_sc : ∀ c : ℝ, 0 < c → c ≠ 1 → StrictConvexOn ℝ Set.univ (fun θ : ℝ => c ^ θ) := by
    intro c hc hc1
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hlog : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc hc1
    have hne : Real.log c * x ≠ Real.log c * y := fun h => hxy (mul_left_cancel₀ hlog h)
    have hexp := strictConvexOn_exp.2 (Set.mem_univ (Real.log c * x)) (Set.mem_univ (Real.log c * y))
      hne ha hb hab
    simp only [smul_eq_mul, Real.rpow_def_of_pos hc] at hexp ⊢
    convert hexp using 1
    ring_nf
  have hsc : StrictConvexOn ℝ Set.univ g :=
    (hpow_sc (2 / 3 : ℝ) (by norm_num) (by norm_num)).add
      (hpow_sc (2 : ℝ) (by norm_num) (by norm_num))
  have hg0 : g 0 = 2 := by dsimp only [g]; norm_num
  have hgm1 : g (-1) = 2 := by
    dsimp only [g]
    rw [Real.rpow_neg_one, Real.rpow_neg_one]; norm_num
  have hiff : ∀ θ : ℝ, θ < 1 →
      (coneWeightRate θ < 1 ↔ g θ < 2) ∧ (1 < coneWeightRate θ ↔ 2 < g θ) := by
    intro θ hθ
    have h2pos : 0 < (2 : ℝ) ^ (1 - θ) := by positivity
    have hden_pos : 0 < (2 : ℝ) ^ (1 - θ) - 1 := by
      linarith [Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < 1 - θ)]
    have hmul_g : (2 : ℝ) ^ (1 - θ) * g θ = 2 * ((3 : ℝ) ^ (-θ) + 1) := by
      dsimp only [g]
      have h1 : (2 : ℝ) ^ (1 - θ) * (2 / 3 : ℝ) ^ θ = 2 * (3 : ℝ) ^ (-θ) := by
        rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), ← mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : (1 - θ) + θ = 1 := by ring
        rw [this, Real.rpow_one]
      have h2 : (2 : ℝ) ^ (1 - θ) * (2 : ℝ) ^ θ = 2 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have : (1 - θ) + θ = 1 := by ring
        rw [this, Real.rpow_one]
      rw [mul_add, h1, h2]; ring
    unfold coneWeightRate
    constructor
    · rw [div_lt_one hden_pos]
      constructor <;> intro h <;> nlinarith
    · rw [one_lt_div hden_pos]
      constructor <;> intro h <;> nlinarith
  have hneg : ∀ θ : ℝ, -1 < θ → θ < 0 → coneWeightRate θ < 1 := by
    intro θ h1 h2
    rw [(hiff θ (by linarith)).1]
    have hcv := hsc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ)) (by norm_num)
      (by linarith : 0 < -θ) (by linarith : 0 < 1 + θ) (by ring : -θ + (1 + θ) = 1)
    simp only [smul_eq_mul, hgm1, hg0] at hcv
    have heq : -θ * (-1) + (1 + θ) * 0 = θ := by ring
    rw [heq] at hcv
    linarith
  have hpos : ∀ θ : ℝ, 0 < θ → θ < 1 → 1 < coneWeightRate θ := by
    intro θ h1 h2
    rw [(hiff θ h2).2]
    have hcv := hsc.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ θ) (by linarith)
      (by positivity : 0 < θ / (θ + 1)) (by positivity : 0 < 1 / (θ + 1))
      (by field_simp [show θ + 1 ≠ 0 by linarith])
    simp only [smul_eq_mul, hgm1] at hcv
    have heq : θ / (θ + 1) * (-1) + 1 / (θ + 1) * θ = 0 := by
      field_simp [show θ + 1 ≠ 0 by linarith]; ring
    rw [heq, hg0] at hcv
    have hmul := mul_lt_mul_of_pos_left hcv (by linarith : 0 < θ + 1)
    have hne : θ + 1 ≠ 0 := by linarith
    have hrhs : (θ + 1) * (θ / (θ + 1) * 2 + 1 / (θ + 1) * g θ) = 2 * θ + g θ := by
      field_simp [hne]
    rw [hrhs] at hmul
    linarith
  have hbelow : ∀ θ : ℝ, θ < -1 → 1 < coneWeightRate θ := by
    intro θ h1
    rw [(hiff θ (by linarith)).2]
    have hmθ : 0 < -θ := by linarith
    have hm1 : 0 < -1 - θ := by linarith
    have hθne : θ ≠ 0 := by linarith
    have hcv := hsc.2 (Set.mem_univ θ) (Set.mem_univ (0 : ℝ)) (by linarith)
      (div_pos one_pos hmθ) (div_pos hm1 hmθ)
      (by field_simp [hθne]; ring)
    simp only [smul_eq_mul, hg0] at hcv
    have heq : 1 / (-θ) * θ + (-1 - θ) / (-θ) * 0 = -1 := by
      field_simp [hθne]
      ring
    rw [heq, hgm1] at hcv
    have hmul := mul_lt_mul_of_pos_left hcv hmθ
    have hrhs : (-θ) * (1 / (-θ) * g θ + (-1 - θ) / (-θ) * 2) = g θ + 2 * (-1 - θ) := by
      field_simp [hθne]; ring
    rw [hrhs] at hmul
    linarith
  exact ⟨h0, hm1, hneg, hpos, hbelow⟩

/-- Exact `θ = -1/2` evaluation `coneWeightRate (-1/2) = √3 / (2√2 - 1)` and 5-digit enclosure
`94728 / 100000 < coneWeightRate (-1/2) < 94730 / 100000`. -/
theorem coneWeightRate_neg_half_exact_and_bounds :
    coneWeightRate (-1 / 2) = Real.sqrt 3 / (2 * Real.sqrt 2 - 1) ∧
    (94728 : ℝ) / 100000 < coneWeightRate (-1 / 2) ∧
    coneWeightRate (-1 / 2) < (94730 : ℝ) / 100000 := by
  have heq : coneWeightRate (-1 / 2) = Real.sqrt 3 / (2 * Real.sqrt 2 - 1) := by
    unfold coneWeightRate
    have h3 : (3 : ℝ) ^ (-(-1 / 2 : ℝ)) = Real.sqrt 3 := by
      rw [show -(-1 / 2 : ℝ) = (1 / 2 : ℝ) by ring, Real.sqrt_eq_rpow]
    have h2 : (2 : ℝ) ^ (1 - (-1 / 2 : ℝ)) = 2 * Real.sqrt 2 := by
      rw [show (1 - (-1 / 2 : ℝ)) = 1 + (1 / 2 : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [h3, h2]
  have hs3_lo : (173205 : ℝ) / 100000 < Real.sqrt 3 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((173205 : ℝ) / 100000) ^ 2 < 3)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hs3_hi : Real.sqrt 3 < (173206 : ℝ) / 100000 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (3 : ℝ) < ((173206 : ℝ) / 100000) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hs2_lo : (141421 : ℝ) / 100000 < Real.sqrt 2 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : ((141421 : ℝ) / 100000) ^ 2 < 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hs2_hi : Real.sqrt 2 < (141422 : ℝ) / 100000 := by
    have h := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < ((141422 : ℝ) / 100000) ^ 2)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by linarith
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, lt_div_iff₀ hden_pos]; nlinarith
  · rw [heq, div_lt_iff₀ hden_pos]; nlinarith

/-- **EXPLICIT `3`-ADIC FRACTAL-POLE CONVERGENCE INSIDE CONE `𝓡` (`[IL1]`, ALL `v ≥ 1`)**:
for EVERY `v ≥ 1`, `poleApprox v = (3^(2v) - 1) / 4` satisfies:
1. `4 * poleApprox v + 1 = 3^(2v)` (exact integer division with zero remainder),
2. `(0, poleApprox v) ∈ inTwoAdicConeR` (lies inside the `2`-adic invariant cone `𝓡`),
3. `(0, -1 / 4) ∈ InSingularLocus` (the target singular pole in `𝓢`),
4. `∀ K ≤ 2 * v, (poleApprox v : ZMod (3^K)) = -(inv2ModThreePow K ^ 2)` (agrees with `-1/4`
   modulo EVERY `3^K`, proving no finite `mod 3^K` weight can separate `𝓡` from `𝓢`!). -/
theorem poleApprox_in_coneR_and_three_adic_pole_convergence {v : ℕ} (hv : 1 ≤ v) :
    4 * poleApprox v + 1 = 3 ^ (2 * v) ∧
    inTwoAdicConeR 0 (poleApprox v : ℚ) ∧
    InSingularLocus (0, -1 / 4) ∧
    (∀ K : ℕ, K ≤ 2 * v →
      (poleApprox v : ZMod (3 ^ K)) = -(inv2ModThreePow K ^ 2)) := by
  have hdvd4 : 4 ∣ 3 ^ (2 * v) - 1 := by
    have h9 : ∀ k : ℕ, 9 ^ k % 4 = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have h39 : 3 ^ (2 * v) = 9 ^ v := by rw [pow_mul]; norm_num
    rw [h39]
    have hge : 1 ≤ 9 ^ v := Nat.one_le_pow _ _ (by decide)
    have h9v := h9 v
    omega
  have hge9 : 9 ≤ 3 ^ (2 * v) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (2 * v) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul4 : 4 * poleApprox v + 1 = 3 ^ (2 * v) := by
    unfold poleApprox
    have hdiv := Nat.mul_div_cancel' hdvd4
    omega
  have hpos : 0 < poleApprox v := by omega
  have hcone : inTwoAdicConeR 0 (poleApprox v : ℚ) := by
    refine ⟨Nat.cast_ne_zero.mpr hpos.ne', (poleApprox v : ℤ), ?_⟩
    simp
  have hmodK : ∀ K : ℕ, K ≤ 2 * v → (poleApprox v : ZMod (3 ^ K)) = -(inv2ModThreePow K ^ 2) := by
    intro K hKv
    have hdvdK : 3 ^ K ∣ 3 ^ (2 * v) := Nat.pow_dvd_pow 3 hKv
    have hz : ((4 * poleApprox v + 1 : ℕ) : ZMod (3 ^ K)) = 0 := by
      rw [hmul4]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvdK
    push_cast at hz
    have h4inv : (inv2ModThreePow K ^ 2) * (4 : ZMod (3 ^ K)) = 1 := by
      calc (inv2ModThreePow K ^ 2) * (4 : ZMod (3 ^ K))
          = (2 * inv2ModThreePow K) ^ 2 := by ring
        _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]
    calc (poleApprox v : ZMod (3 ^ K))
        = 1 * (poleApprox v : ZMod (3 ^ K)) := by rw [one_mul]
      _ = (inv2ModThreePow K ^ 2 * 4) * (poleApprox v : ZMod (3 ^ K)) := by rw [h4inv]
      _ = inv2ModThreePow K ^ 2 * (4 * (poleApprox v : ZMod (3 ^ K)) + 1) - inv2ModThreePow K ^ 2 := by ring
      _ = -(inv2ModThreePow K ^ 2) := by rw [hz, mul_zero, zero_sub]
  exact ⟨hmul4, hcone, twoAdicConeR_disjoint_singularLocus.2.2.2.1, hmodK⟩

end ConeRWeightedOperatorAndFractalPoles

/-!
## §5. Complete `48`-Point `{4, 8, ..., 192}` `4ℤ` Witness Ladder (`[IK4B]` + `[IL4B]`)
-/

section FortyEightPointWitnessLadder192

open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
open UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
open CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder
open UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
open CycleResonanceTraceLawRuelleZetaSymmetryAndCenturyWitnessLadder
open KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder
open TerrasParityDoublingPlateausFinalKMinFourTierAndQuadragesimalLadder
open TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade

private theorem fastPow12_eq_w4a (b e : ℕ) (he : e < 4096) : fastPow12 b e = b ^ e := by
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

private def chunksLen17 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen17 rest

private def chunksLast17 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast17 mid oNext rest

private def trajCheckLoop17 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o, _ => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o, p3o =>
      let odd := Nat.beq (cur % 2) 1
      let cur' := if odd then (Nat.add (Nat.mul 3 cur) 1) / 2 else cur / 2
      let o' := if odd then Nat.add o 1 else o
      let p2' := Nat.mul 2 p2t
      let p3' := if odd then Nat.mul 3 p3o else p3o
      let survHere := Nat.ble p2' p3'
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop17 rem (Nat.add t 1) r0 p2' cur' o' p3'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private def trajCheckChunks17 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop17 k t r0 (fastPow12 2 t) cur o (fastPow12 3 o)
      res.1 && res.2.1 && Nat.beq res.2.2.1 mid && Nat.beq res.2.2.2 oNext &&
        trajCheckChunks17 r0 (Nat.add t k) mid oNext rest

private theorem trajCheckLoop17_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop17 rem t r₀ (2 ^ t) cur o (3 ^ o)
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop17, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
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
        simp only [trajCheckLoop17, hbo, ↓reduceIte, hstep, hpow, hpow3, hadd1, haddo]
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
        simp only [trajCheckLoop17, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow, hadd1]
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

private theorem trajCheckChunks17_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen17 chunks < 4096 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks17 r₀ t cur o chunks = true →
      let K := t + chunksLen17 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast17 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast17 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen17, chunksLast17] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen17] at hlt
      dsimp only [trajCheckChunks17] at hchk
      have ho_lt : o < 4096 := by have := compOddCount_le t r₀; omega
      rw [fastPow12_eq_w4a 2 t (by omega), fastPow12_eq_w4a 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid_b⟩, hoNext_b⟩, hrest⟩
      have hmid := Nat.eq_of_beq_eq_true hmid_b
      have hoNext := Nat.eq_of_beq_eq_true hoNext_b
      have s := trajCheckLoop17_sound k t r₀ cur o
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
      have hlen_eq : t + (k + chunksLen17 rest) = t + k + chunksLen17 rest := by omega
      simpa only [chunksLen17, chunksLast17, hlen_eq] using hrec

private theorem trajCheckChunks17_sound {r₀ K endVal oEnd : ℕ} {chunks : List (ℕ × ℕ × ℕ)}
    (hK : chunksLen17 chunks = K) (hKlt : K < 4096)
    (hEnd : chunksLast17 r₀ 0 chunks = (endVal, oEnd))
    (hchk : trajCheckChunks17 r₀ 0 r₀ 0 chunks = true) :
    IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
      compIter K r₀ = endVal ∧ compOddCount K r₀ = oEnd := by
  have h := trajCheckChunks17_aux r₀ chunks 0 r₀ 0 (by omega) rfl rfl
    (fun j hj1 hj0 => by omega)
    (fun j hj0 => by
      have hj : j = 0 := Nat.le_zero.mp hj0
      rw [hj, compIter_zero])
    hchk
  rw [Nat.zero_add, hK, hEnd] at h
  exact h

private theorem witness_pair_from_chunks17 {d K oEnd oLo r₁ endVal : ℕ}
    {ca cb : List (ℕ × ℕ × ℕ)}
    (hrpos : 0 < r₁) (hKlt : K < 4096) (hoLolt : oLo < 4096)
    (hca_len : chunksLen17 ca = K) (hcb_len : chunksLen17 cb = K)
    (hca_last : chunksLast17 r₁ 0 ca = (endVal, oEnd))
    (hcb_last : chunksLast17 (r₁ + d) 0 cb = (endVal, oEnd))
    (hchkA : trajCheckChunks17 r₁ 0 r₁ 0 ca = true)
    (hchkB : trajCheckChunks17 (r₁ + d) 0 (r₁ + d) 0 cb = true)
    (hchkR : Nat.ble (r₁ + d + 1) (fastPow12 2 K) = true)
    (hchkO : Nat.ble (fastPow12 3 oLo + 1) (fastPow12 2 K) = true) :
    0 < r₁ ∧ r₁ + d < 2 ^ K ∧
    IsCoeffSurv K r₁ ∧ IsCoeffSurv K (r₁ + d) ∧
    (∀ t ≤ K, r₁ ≤ compIter t r₁ ∧ r₁ + d ≤ compIter t (r₁ + d)) ∧
    compOddCount K r₁ = oEnd ∧ compOddCount K (r₁ + d) = oEnd ∧
    3 ^ oLo < 2 ^ K ∧
    compIter K r₁ = endVal ∧ compIter K (r₁ + d) = endVal ∧
    ∀ q : ℕ, compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + (r₁ + d)) := by
  have ⟨hsA, hndA, hendA, hoA⟩ := trajCheckChunks17_sound hca_len hKlt hca_last hchkA
  have ⟨hsB, hndB, hendB, hoB⟩ := trajCheckChunks17_sound hcb_len hKlt hcb_last hchkB
  have hR : r₁ + d < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkR)
    rwa [fastPow12_eq_w4a 2 K hKlt] at h
  have hO : 3 ^ oLo < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkO)
    rwa [fastPow12_eq_w4a 3 oLo hoLolt, fastPow12_eq_w4a 2 K hKlt] at h
  refine ⟨hrpos, hR, hsA, hsB, fun t ht => ⟨hndA t ht, hndB t ht⟩, hoA, hoB, hO, hendA, hendB, ?_⟩
  intro q
  rw [add_comm (2 ^ K * q) r₁, add_comm (2 ^ K * q) (r₁ + d)]
  change _root_.compStep^[K] (r₁ + 2 ^ K * q) = _root_.compStep^[K] ((r₁ + d) + 2 ^ K * q)
  rw [compIter_add_pow_two, compIter_add_pow_two, hoA, hoB]
  change compIter K r₁ + 3 ^ oEnd * q = compIter K (r₁ + d) + 3 ^ oEnd * q
  rw [hendA, hendB]

def w188R1 : ℕ := 6025713607013631937625337201091132615148488310603310199994864817059598706147704536489186427533148843719468549318035405531235753362537849714426949629555310423990219013988501519339864169339960315486217125950080191198204298170248851193747856250514471420462209335101896741860011307342920348315136741122770147127787054196161834673321188321783901999094104912661026738994350707659480050926047
def w188End : ℕ := 18906791970411498672538898744172576864120685341464141302392786587825921513426249445582967216851565227585760376575186467614055004257875296756378866059548791035286797943783733897738865093198699058079356873843365531740675330451163303241897351038567738091551252713741121064982068838106444270745270194054435023050117106869637751180444315674493764869379026105074469291802334828817090061630339
private def w188ChunksA : List (ℕ × ℕ × ℕ) := [(80, 10734771983598109404266118830758532285021954520714167999328114103525412049189300729104765283938886179677051718557465457352455950816550082682855765622348191018246129026562954665206951314883429534686047471976579832663309893251501502155630868818638597173272952166250633459384287348979500085621409189641738070876689851540208158222385667737765499690572615949426066729683867489899291738270369, 51), (80, 6374643572268612146474160265033860731536125978129627586377764578605679625329938930355225682323662457685879254780034435521713680708997301391704348434387292558929547293471057356309311554759486896408975814955890366142650797089592536992023625781944084514760460244352675211217443270273888008145323416035679000229180651346606675678226809853683622748613483597256406996716611914812211176908667, 101), (80, 11356388585306035456397479566742830741774802054128916233956640294712997892567606942508801136405234048946234439410167446375785723409342835236225968235423485280176282406934822291049899122794818012997639185040413518521883536712780038866744051426776961882679551406404092073684405387557918913974705721391064269678796174169737207593784065004440358593004666656248617297005687379943782018607777, 152), (80, 6743778965227811198831236173057322204311119591612460147687197757614427765307164238382103289159493618739250407089971996882189643088917911987529745598427075943041676824090377294568862974223157304683505602152378014420435663826069514464216360588727247946736769788148742383902747389951566652930093735924975855850462965383352270200804001907071852689500805438604394016366756614712351780120443, 202), (80, 12014001033046770617339224564684709399663921716655392977962784098953797972970892118568153413968112452941108667530203917172217445887602650380733712558361466418198513934976097455885543005586916711778187470253108133131311909658729149931747187871846462461680895297903713682978250044351055892131257273973724634013634603760381546326796242570868707986575141780568437712816319979971663729484449, 253), (80, 7134289818130827890117222695226909959353865529368047999621190166491666445351668478821644865213419825967097031021149848935740509557939390331015669530448683828218489250846800614705416264621723318062729797960324496205265028473862214989115613638843543912639405038053225112773663302052801410347201264845916555632855665224581328603011978988539229210937280999936422228906648691535748168820603, 303), (80, 12709693732108168668928940313795667165114951757259868882223350390840448580191439692856462163630667360477607070482270288596212347976588154873192697635598509724363489385261519278776348084612670141218683256777688983401307043885060792536284849652661394792195098819562952177660884479001326974811814185845719841145177377798545080500543015093236761764871277649526699737209290693624792463920886, 354), (80, 7547413916073658840695451263504671860512930667292161693275465064450344210536217563505893210841517927354617642100940041678438588861847319536333315768685355106684685222572648334481637326951625349379249579915525413794450226268291869476321221666987002939038860308723182900036358957063423580698585539912792234864192320100151010310704912665685714010560335582108426763861143619818796111686763, 404), (80, 13445671789077896507690919801502350184128030569618692323686107827968754972991694273556723354808214344967146462382047706103629710241912312300357715040003420229713321776037305451843276616759856499734657837374886152386509065250712820289509022389837197879550381833154959028199754893400228296587283956340501268033146961236791465318873015930574642150011724869547945710122347080733397292437238, 455), (80, 23953382161085230708596037010392732739200401976970667550573266257599080295264615885513468370253692258273702923599524661429396272193519429744096260307338884156643665035418806572057313451002291388627730241882744159654529438626416605053189788370255329272491952024776001056534633440603407597269980888322751194206935204289848177376837252073753915443855266788943584758994761664512659925189954, 506), (80, 14224268001272918646019715259644248079069597857765672882308483779387148351789930998088641584892110410737008891137774657348346858046661437164908106372497244730941508525713755352231253139018051020358076301510576952682942637123436605976139582356778339309365010932458816933141021904425273797148984054406948873373718340061512624566727584602409804216159901731390223738686555406980653802868470, 556), (80, 8446815519051942030087942576611963930118411790629097174735699211867069722250791871196567610676360307504836244841209225557861596389584473633921551480958517625774923122410602648349446054441795457750872704338593228937872159212580047937586297533040153124452571469556550007266857478949609430567678299204626035223153381554259776499692874368789781714047986226545993053506582545609825223299065, 606), (80, 15047950250904677140452195327162550392814508567369238807658284396004145027823113127237575965166186764386495541028134931719829875439705864048981089126347808557751695936444031220541887154667500205936766626917014079187031230086947589055801716139094024679420287092406450579292815309184862360837646550550037470539390951280845371282245199737408946548711235691318834129467457381986524421282006, 657), (80, 8935943817839235188681648545814202100061309974959475803914091317981196132820413460677016119728698332686499398714714470890140230010057327121439666501666389530880620941962373296524952111489091072506098911043075905992716165982870137630059461133330409159779129639522313606057400838143629660230108048180385935448727182818899192404421792106125166205602712647335749992487953983515258280315385, 707), (80, 15919329327416927505267387858044321578653435732470469341201139391698692682689020993192359728301021778713156728584088872298847044401319810061985402135044742562213376965567961288439481132430976953558011030318128881393065924124210198493136749969151471854361266619507629502577438553104634525835139248398832594490379188126268496177644190540003831782241931857966890777672032863702744610494678, 758), (79, w188End, 808)]
private def w188ChunksB : List (ℕ × ℕ × ℕ) := [(80, 7825648776043021755710000627622970035781004845600628471510195181470025383859000231517373891991448024984570702828392318409940388145265010275801853138691831252301428060364393950935867508550020130786128607070926698011552912180344595071454903368787537339315982129196711791891145477406055562418007299248827053669106901772811747344119151780831049274427437027131602645939539400136583677199331881, 57), (80, 1129248984896667835911458068469953327009430108647729138044061861806260328588322691695637163946589833391680452346518760149365013396556744949636250212106405714936692514396517397498125613990978825238160838691991110691072160752030049150526009236394048739536271250906343355641536422999208438978919607180472427853598664844097332776370844685150492719048632778803180730247357650873238773355871021048, 112), (80, 223527796524578695888271590312199137490353428831419458232968550920835937519408207449400732767864221785408732470910325847014590393866095025954635732777840460769709766615698107154735164433970402949832532079150459285066233653117649505014123164233250940736781610332251744286330151243302517983764132714140318020087745096182937457068451751482399578186110853794941534256962944699433461472262629596, 161), (80, 398213404117737023479785664782861818842367300765124159260781340389374345113622741112224817121578938692933997288255756443896416234757513784951643947841520407360667974785712688866996789764903215684256322301495769373512305513265578759597511876403755264006859519220395089027073330629250059288869105012633899312113987642921568203087275508610685829462333060344150862272440611342149660264341510563, 212), (80, 8758206753091095780040294707655153152354998931441781480934869608137318722295780354436183838782753978194068218629518655618546518052062332127554876455045509018866716658597575045340560851072862282886298665814515829052726382141213550300243699958576071134565372672171807274891144282331919745363686552726845258195939626141318147272234460834163288122213278358034391092643097265399342858794353772, 259), (80, 1733632425805791177298485114940139120122989323636435663907949210457474946220455440353659702246861017710004578538139413291384943822579271850436807695899030170257092887955772549373416152303078766289243340904358852577879401919148518242355094114238981170771375424246933702404000182398830742714369907357557723018783926649573262850531910894215032698257759282984550601624315632043186805023440812, 308), (80, 9265366730706854959649197488757041363368799831042444415140822434922687014959559536092360917286756505788175554381575040386638801674932764902557476576351313589060983761855647554227957753682636532948420094190935268899552834992209317758951655396790156803510227039461392137514784785191967364637812541481529764194834308415139363684895858002969599326591161406504964108425572915652473706198491027, 360), (80, 49518582703359275653802855739854152076825338108103872869580326287858708365328123434162165356331199121373646349824267613452235581522580263477882884758344614854958219745299145722534022502129613917277256493825762239905387934546262955634143535357101726283033962485532803007138551117293122112963419727367829852943965812177090778648534931999563969623286361754213387997692963289631121288777636037, 412), (80, 1089099414915309617122964503921690364914370476139114078218574734065469152812327236158094591739465361942338863452945864194394006529594897296328974918240277038606779063859021741599305405957548376478507284827365778343307234285307738443450230813576813028243580928485551681284180146365418492023570000463580602710684903860180108690828714290376546014150949714433383602519910113539405180687431343, 459), (80, 17462015595431133186566510980576302166877093041211616644367911101789729535247904980539318441914941656281529431304053478182029882429075664283446173764050046550193231810820309991029781505780670422309615346332520492388151960758657705083775355721916135039646633026061704770213747778199884138409816067587285620576855763927299321307714356761766604358570489489139873289307181253429729085463682637, 512), (80, 2519786403621493719386454499100199614462942051709615654082300976067095169074530906518408590838882682930828914038383367225287600862391933609451976319568769412352095410804614619381709799817630684103372142583694175436925239338505424438855198595756212473636083591652282043255132607303223977343551078286027772071534082786876776904122091429563089587480078112010583964637107230680401879216765719335, 567), (80, 228064019014402434812374449568523026113197118346985623717863878720410882500771380522307325488261728302630578610712649090062263102518780788115881889985879975895922924305086271505435043469928477359273563017142017181322548298739661294314830033392084134360219429678026850196205151931639454625327314078524902951025141301965013965491707607957324106279295628116741812444677728731465281029076559, 609), (80, 32909867198728528906168951180504497709085330236836525272348667974061065175849148409268578635818450453713265748228531095671267937586636724675121641919322657315802959013003096279325107207257822950383708613067509791182037300200154377265038353196198631973892167871092907416913387081187293983151933006052931948069648010451208826994270251825713366102031472456914290241145329294404528909343941917, 664), (80, 19542909129614407357646765369695659992834084915236373583160117712424875942478244238500634253846663253585374184989080547836736683031995374414588550639144393904035918000071710399500070267826642175570838318451207006406070255004536990996940041498593604832436956521635299856447535633020118066923246301370504040826366348824932533788470459336095738491653132559723285233571155361947869859049823890, 714), (80, 3868397026562313383779975249504770143612784882990324049911876872182782321893432101345743413977148292227297085045933595968619831789520713845062452718815872442617850602633014593090793915180727399714596680367305318178515019562183078233832230242503807660609787788540353969126317568404426189777938837360916320461162142714683244571167538301220931123084789441485954458974303985879766940350214313, 763), (79, w188End, 808)]

def w192R1 : ℕ := 24527344407224570650480881836705158759426152646508135949141462525542599131941645060918991505822918411728723830498385650004945924134564695386141534745647909076281117426214355624014023223244881270712781231105552907886056109282835496829877123771498253445352081307070085593817971091492918336211888866323577182933954199701897862721580401457551705039350971048768039491676896876838606601841314412511
def w192End : ℕ := 87760189049327122113907797892518063613377410314442538552473428512447798276268806203541797548825055480298503364127806918966911857841029485924290824083595227844502635563055308174552074981744465434438758498861663698975647693842882621193600357021225637084288900172903768172729899384696685967347546825189796829110793266169089980063048191692322438393505128829867234121843552082676412723341356654464
private def w192ChunksA : List (ℕ × ℕ × ℕ) := [(80, 43695314239341419692764872988263140147559428551545257373329851104813364576688996657067785744950061899166799567814869570354295879986456253247059747536467080593905692671600447345300739209570447888183519493757963702190815401350275789587420036303743071830503198228194554299086836205078342697375170292369049556614843092948895141659815202824421004042504902484244031463809367758369125948569318222497, 51), (80, 25947645136726274154312816699401773571371353497938074949145544680864680004906166877403583028681615985690105402402176879890219006358231733457091135198310143052460590960990569108298326504086700795269798100658881344147251243534069811999372405362572390606850045608790696828460257744589137016649320439214036179616922172255789796100205280576284592532874100214826909620542600790048937197089263167355, 101), (80, 46225571313224345645820667646989936313850011436353338706478532331737223652992841673245606357497805706204698152302562211088953958818192175410530581701730420573099548129043159183860082620999406109553382313536404757612951399217866421181935563813026604628139599040871791846526803868240374276469040395882237107774842897702459203977271471626649502975796645003267484903677945489957218132230877962913, 152), (80, 27450190977183768107720028935140289330587975435175790017282899837707332211516976961989942354205161622789684087490679134515506362547902538060074375491103524163868545798110821269931102910823013652239791069933845078072925861164806604689560120487638492077171908825949033803246662337800515868400762976814116260742310544398009334168613292952313519436940061511268568633039325433291492532003727091579, 202), (80, 48902347549891328538532678789840810289362211998811878951516995928529900131150171544066484667344478012778004869158471801832955343742264970704684811247723672266419984201887766797737226034319580065678588625685999215154995110686307083987543022808020857553781637004011620122443426280719819481565011418876702205517173626238502991980179409461364795550994675891687306663493559392901532503339918832441, 253), (80, 29039744482143373257846692782542491681769061559806382169104315152705558194664649832074898042536280957628995342456576921103651855566040931936320362256831474334069511866393403938205934906686572366728662056381045414693750449924720329942718986697864101528806988972835750701712523352481410903914320521734150319497227254732231763017930264848542272595977262872223050511873235889988849386034237417339, 303), (80, 51734127409393692897385173486109129577436246894657432619099322050856963160691822810997395606958924454587837319026692200031549413848532437414409456065750153266838519344207203035741243126540946405989389810319535571579214538248594720178276744653183761641693499032851153486516704968019364238041948651953054784381868724758878677842693035071540004037847641744805069593586830857140174242690480688886, 354), (80, 30721343989523490105344976724352392773162558263799897242842236981413368856003890689642034047455294396355347884439401982900660645135124566875127250411866253250094149486506698045798974151247264851928268634474179693697702233895561614991692396879373806831032979916809246144709989301818280649270040684893771960818130332597082448915202347099793916913829528313441491148249342960006935862803497806955, 404), (80, 54729886659957029958107179412124214552245180498587048801623300090983857736052538620367364827787655160368257600961805424359204600832184521922383357125921612170508252270150189186067649755020117099300746073305072920747819404009695257105194475146156183619050380611727363734519413368534676932379325518374587973520220699020657478449276614403940204067476372668746372814178241605882949320398024232694, 455), (80, 32500319591412973597894766198490402756387208860466814208320183690803837005216702830555906460814245297230077177694068027203443267218366320332876156670223332894994140640719096709298452916314743901868782423559111062740383900542448145561545453928117894568304638783100570203418130831804328417704164591004868649086807786801546010097821458184626888690346963720014700361783966517906273277117086100587, 505), (80, 57899120828079452722484440352952259898590564899013200979449153683098007078336529248799375270438586234570743760563130068386006724122686256958053680339387288101726256630060802588815911579724549768111416377180854611962010785034418172696421172124013908646899250052382295172667164240486799231079277794443559078485645624205582012541541982123756797669527168037027859979571666647860791647364382350774, 556), (80, 34382310028629885669248657659122586177687494693733252851979501924310102717609970394916608666295372767509612509387350157803304269797443187176652929699760346874788852874782364355108293825828010926700245326452274664617124909221428012568425231249438326524588465058304664319293076485698930622519407256870587798413519423580833970664059049745106611910220556867411483363800618367508428372182838398969, 606), (80, 61251875296084815367128575529784252688503140319110732942760039416450121226741241555404681838663692441819377761346918412620550550886655391319304782165633651906524682568848526163406245747817073209972496625275129224554653474781540670575166212141065799955927414241173281892020445359045864470455042796242334010038120803881984113275526499649924964472770948727736817335428645822759625844554480605398, 657), (80, 109119841690771699061051693287797893956188056619421008836070955641434342756548291938770701856288914538467807272765142594346434966180911837249604395743453674982214017124082450014161809237009058787096412919864343314897912563145250379425047483681600292491781022286668634378185264384958193565838334105321947729803701172349019791159414552629688507442836498309504734958232463771356932750910460304876, 708), (80, 64798777142529789311561092109416330512152488714480177084584487264311073855366015265862411525266822333594874920036363283224227954644873906377729051386101724111656515663979124913701844167938287980340816745279717032188993675274044191059484810504316350792397057639270098086912193177135488757244866278445663797438260403623338686261194217129050984240677048225166518327600415245501832542245318416598, 758), (80, 38479541888139871447091956097957156348477621911359617553531447841651686442181347917448364773661205571396964297089811482308435855740447129903015961489309234340543371946657518718787061582902872499228849541655974719809845623594463809989444082938396085624345596966111526800816993368431914229382386237406186993844902260443887340659992076324127834891218418504450630930932742599270244966166574107129, 808), (21, w192End, 822)]
private def w192ChunksB : List (ℕ × ℕ × ℕ) := [(80, 10617961360159964985341864136147943055856941138025497541719153818469647592135426187667471936022865041497532294979013305596093898836708869539035518651361500584319083319198908704908079627925618836828595236983185179632368142528117016869743068821809566454812277169451276694678101197834037275462166381045679042257406871586581519423335094286334303982328691303671299645705676365283697605502344328145574, 56), (80, 6305277768224484619498014457954630977843238899998952212642367357450117241192198551209070675969632684522695612783728981813323218545050311230073145853189364761747923603520708293316493340493068293250560938460108166627782052178778964315847494503105090917464561082936139329315842631935160295045784866729010791646912087858156920452349883180037155985488406352202939037791851991981891738892690949711070, 106), (80, 2729573760474584386040064603887108749396529325305228297278850855656751319485574307963479809803887929145681221195313996002591642314255429765816420318905479604420955217471869506647754018687393931363017672232011164532287167172415794304372113107595407976687015183764438436745561241615725860651220366336450218976996698266432513535653903128082026501217816090797941716077279003236483773490101112849655977, 162), (80, 4862718981035172968978279965773296834045668084415085674191613857550340779273597917885632318220381765992324167046711336642018405606273290909727995395122515995056821282497937655504485087343564399453322268665570854045384597527761995600941506664023695955994772132790393491143736493154347984539589959053690253241718086008474159519967339006623483027695621076536693127637017382531288027566864243120983147, 213), (80, 2887634720473533058871816149861310006776549256317842640208127092583762072844286479505581853122024082176528409518938601426434180092637004255140933419366835123659833647137270741639585460100536883298254979758132567655687306290915747002380427953790823617693251883449882156610161878450224620566932359273250388533583585455757363173437613949284129812490684616728243771172631188591442592789718867152601604, 263), (80, 15432910847334756427523304259047164321851031844405063546330966349068994552530776171407715890623523688403310913790465695528245845773872358909170029638132775551572235455787976982324100252744418705146646891905199156230261432858443296865088521009699595980570715026712804188668805122966073492187130412390918579943925949482151980370011877881374153890678752558077090187080424354611564106563421167385096386, 315), (80, 3054848489397288171897697109181257992418032942882626738725195867781052817675691445166585213195317530118957205851207147719662961338341991896883463971226480800253547728756091132057484665379116344327267478909558255966181039269041269631807063495025847941180359424390827762225324911656575438892139025949175931962964966328287027047933181027939365698430865397388994554431708775283270148856630194211782718, 364), (80, 22395859768362624286796488032052894331635504974310125090031990759450345896026836312749042820594909614943048607756324045534581610303505809251967765550250498619318634975663382875387452156259256077055707834531676996705624928509864417328943757325063505179823042359353940439493582201025526593317859659287559759436417012463273105259182511035749765430181726140498847047073771017845056243983749901360061, 410), (80, 119694262125326024518380401374315657225760209750409875729150157298981696868746901962743426878371601835725379373303468463073580462019987549444252402034390565816901547714818463749929950014228996096170731662318194477675481036569203527289060317144643573574863182397847744487393957036985338451113584908685223898088722668758177905368567955701417226295570827026548317344607814392066010163710478997322962, 462), (80, 639703790517781559327362683084886597453969432000568304062366175586091923773680361813831906868206790185379609088552340979445373828659104283112001391740005861372169670231273980529121448751823104220483244442913983047918976314377006849087899169667144518787940205167768523313879069162404596245671071644748829619975637667614830116755419761448011050092099286901049347220993812971949176913495605719792514, 514), (80, 42208459083669921034691157017302197466072521811380623514018433034978447160107329822374744572149729365002072201450521819853398901885438281322421132967413333026158441083314325087246799541619196780953222538964843012120305862290090847895691034478406139403589553288186693180874362731314876639456793512149354568216035660045869287142784104968218705501085305498993309925107744986290517110928634733821489, 562), (80, 25064704010871186652882271433500365323534183631731541329093056902822064881137668417894207717729326747514507519343378265038608812682336083451779985751125292871721073745716343614873946199028619965564478842983708230505884058822421021162381993580840540036424991027504100288764652758074520423816647890258658505043455659790427964614099047264182720082550785956342971372210650789913644283321289192900153, 612), (80, 44652617090845830402636731561212720209918789292631724315272068734592138374294365093890013060385831790086326388021903522800381351596371780271773186198746932239856493592690575573123153150158646370069950039825569204700342383115743148849296168650836968167871084981815322499282904666744435198961726198460661493317790066029966418577858818244795299100650021622520139837527482804791767240680216361406003, 663), (80, 8838707176952507623945187156311629410451232586173101715721747406956181763280411647040426850359402077615892389093976550142061232260653858817217956055219747673559335387050678451147106548197733761754809446509011808506730917614765280733428846178209623691834262805220159384633006415181613678832905062531077766114099794960270603083912578763004769102869756363069883531616829565479911552823747284704639, 712), (80, 47238308536904216408128036147764504943359164272856049094662091215682772840561825128813698001919513481190663816706508833470462178936113077749364478460468156877397599919040782062088644398427011937668455407308913716465776389274778215282364426857646619727657455019027901505358988826131771304031507516986888908332491834241413902284410584287078167511453568156146391860820702713970835923296837125728555, 764), (80, 28051586036453966284930035995410766978040186373381161196524425476564079416350202631819857919999018861548386972578472570602849738834785957699298635925706431834256118149113331145995767893936194051937831315867205570741377459600364117482304736462090746420147940188295303037795588165586865473219759567069110318512933747863593871341134223640289191635698227089744509948649969354868008580335432524100361, 814), (21, w192End, 822)]

private theorem w188_chkA : trajCheckChunks17 w188R1 0 w188R1 0 w188ChunksA = true := by decide +kernel
private theorem w188_chkB : trajCheckChunks17 (w188R1 + 188) 0 (w188R1 + 188) 0 w188ChunksB = true := by decide +kernel
private theorem w188_chkR : Nat.ble (w188R1 + 188 + 1) (fastPow12 2 1279) = true := by decide +kernel
private theorem w188_chkO : Nat.ble (fastPow12 3 806 + 1) (fastPow12 2 1279) = true := by decide +kernel

/-- Explicit `d = +188` non-dropping `S_{1279}` collision witness (`o = 808`). -/
theorem witness_d188_s1279 :
    0 < w188R1 ∧ w188R1 + 188 < 2 ^ 1279 ∧
    IsCoeffSurv 1279 w188R1 ∧ IsCoeffSurv 1279 (w188R1 + 188) ∧
    (∀ t ≤ 1279, w188R1 ≤ compIter t w188R1 ∧ w188R1 + 188 ≤ compIter t (w188R1 + 188)) ∧
    compOddCount 1279 w188R1 = 808 ∧ compOddCount 1279 (w188R1 + 188) = 808 ∧
    3 ^ 806 < 2 ^ 1279 ∧
    compIter 1279 w188R1 = w188End ∧ compIter 1279 (w188R1 + 188) = w188End ∧
    ∀ q : ℕ, compIter 1279 (2 ^ 1279 * q + w188R1) = compIter 1279 (2 ^ 1279 * q + (w188R1 + 188)) :=
  witness_pair_from_chunks17 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w188_chkA w188_chkB w188_chkR w188_chkO

private theorem w192_chkA : trajCheckChunks17 w192R1 0 w192R1 0 w192ChunksA = true := by decide +kernel
private theorem w192_chkB : trajCheckChunks17 (w192R1 + 192) 0 (w192R1 + 192) 0 w192ChunksB = true := by decide +kernel
private theorem w192_chkR : Nat.ble (w192R1 + 192 + 1) (fastPow12 2 1301) = true := by decide +kernel
private theorem w192_chkO : Nat.ble (fastPow12 3 820 + 1) (fastPow12 2 1301) = true := by decide +kernel

/-- Explicit `d = +192` non-dropping `S_{1301}` collision witness (`o = 822`). -/
theorem witness_d192_s1301 :
    0 < w192R1 ∧ w192R1 + 192 < 2 ^ 1301 ∧
    IsCoeffSurv 1301 w192R1 ∧ IsCoeffSurv 1301 (w192R1 + 192) ∧
    (∀ t ≤ 1301, w192R1 ≤ compIter t w192R1 ∧ w192R1 + 192 ≤ compIter t (w192R1 + 192)) ∧
    compOddCount 1301 w192R1 = 822 ∧ compOddCount 1301 (w192R1 + 192) = 822 ∧
    3 ^ 820 < 2 ^ 1301 ∧
    compIter 1301 w192R1 = w192End ∧ compIter 1301 (w192R1 + 192) = w192End ∧
    ∀ q : ℕ, compIter 1301 (2 ^ 1301 * q + w192R1) = compIter 1301 (2 ^ 1301 * q + (w192R1 + 192)) :=
  witness_pair_from_chunks17 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w192_chkA w192_chkB w192_chkR w192_chkO

/-- **Complete `48`-Point `{4, 8, ..., 192}` `4ℤ` Witness Ladder**:
extends `four_z_witness_46pt_184` (`d = 4..184`, `46` points) with the `2` new certified
witnesses `d = +188 (S_{1279}, o = 808)` and `d = +192 (S_{1301}, o = 822)`. -/
theorem four_z_witness_48pt_192 :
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
    (IsCoeffSurv 1279 w188R1 ∧ IsCoeffSurv 1279 (w188R1 + 188) ∧ compIter 1279 w188R1 = compIter 1279 (w188R1 + 188)) ∧
    (IsCoeffSurv 1301 w192R1 ∧ IsCoeffSurv 1301 (w192R1 + 192) ∧ compIter 1301 w192R1 = compIter 1301 (w192R1 + 192)) := by
  rcases four_z_witness_46pt_184 with
    ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     h37, h38, h39, h40, h41, h42, h43, h44, h45, h46⟩
  have h188 := witness_d188_s1279
  have h192 := witness_d192_s1301
  exact ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44, h45, h46,
    ⟨h188.2.2.1, h188.2.2.2.1, h188.2.2.2.2.2.2.2.2.1.trans h188.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h192.2.2.1, h192.2.2.2.1, h192.2.2.2.2.2.2.2.2.1.trans h192.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end FortyEightPointWitnessLadder192

/-!
## §6. Master Capstone
-/

section MasterCapstone

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

/-- **PHASE 24 WALL 1 WAVE 4A MASTER CAPSTONE**:
synthesizes:
1. Primitive root theorem `orderOf (2 : ZMod (3^(m+1))) = 2 · 3^m` & exact shell factorization
   `shellCharVec (n + 1) = shellOp n (shellCharVec n)`;
2. Exact Dirichlet-character decomposition (`r % 3 = 0 → 0`, `r % 3 = 1/2 → ±` half-shift symmetry)
   & unconditional sharp `[3/5, 5/3]` spectral envelope `shellOp_sharp_l2_envelope`;
3. Exact `S_1` `2`-mode reduction (`shellL2 n ≤ (4/3) ‖w0Mode (n + 1)‖_2^2`), exact `m = 1`
   witness `‖w0Mode 1‖_2^2 = 5/7`, & unconditional `w_0 → L^q` closure criterion;
4. Cone-`𝓡` weighted operator `L_θ` branch-sum formula, unifying identity with `lyapunovPhi (1 - θ)`,
   global sharp dichotomy (`< 1` on `(-1, 0)`, `> 1` on `(0, 1)`), `coneWeightRate (-1/2) ∈ (0.94728, 0.94730)`,
   & explicit fractal-pole sequence `poleApprox v ∈ 𝓡` converging `3`-adically to `(0, -1/4) ∈ 𝓢`;
5. Certified `48`-pt `{4, 8, ..., 192}` `4ℤ` witness ladder (`d = +188 (S_{1279})`, `d = +192 (S_{1301})`). -/
theorem wall_one_dirichlet_shell_operator_sharp_envelope_and_48pt_ladder_master :
    (∀ m : ℕ, orderOf (2 : ZMod (3 ^ (m + 1))) = 2 * 3 ^ m) ∧
    (∀ n : ℕ, shellCharVec (n + 1) = shellOp n (shellCharVec n)) ∧
    (∀ (n : ℕ) (f : ZMod (2 * 3 ^ n) → ℂ),
      (3 / 5 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2 ≤
        ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOp n f t‖ ^ 2 ∧
      ∑ t : ZMod (2 * 3 ^ (n + 1)), ‖shellOp n f t‖ ^ 2 ≤
        (5 / 3 : ℝ) * ∑ s : ZMod (2 * 3 ^ n), ‖f s‖ ^ 2) ∧
    (∀ m : ℕ, shellL2 m ≤ (4 / 3 : ℝ) * ∑ t : ZMod (2 * 3 ^ (m + 1)), ‖w0Mode (m + 1) t‖ ^ 2) ∧
    (∑ t : ZMod (2 * 3 ^ 1), ‖w0Mode 1 t‖ ^ 2 = 5 / 7) ∧
    (∀ θ : ℝ, θ < 1 →
      ∑' j : ℕ, ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ (j + ℓ + 2) * ((2 : ℝ) ^ (j + 1) / 3) ^ θ =
        coneWeightRate θ ∧
      1 - lyapunovPhi (1 - θ) = (1 - (1 / 4 : ℝ) ^ (1 - θ)) * (1 - coneWeightRate θ)) ∧
    ((∀ θ : ℝ, -1 < θ → θ < 0 → coneWeightRate θ < 1) ∧
      (∀ θ : ℝ, 0 < θ → θ < 1 → 1 < coneWeightRate θ) ∧
      ((94728 : ℝ) / 100000 < coneWeightRate (-1 / 2) ∧
        coneWeightRate (-1 / 2) < (94730 : ℝ) / 100000)) ∧
    (∀ v : ℕ, 1 ≤ v →
      inTwoAdicConeR 0 (poleApprox v : ℚ) ∧
      ∀ K : ℕ, K ≤ 2 * v → (poleApprox v : ZMod (3 ^ K)) = -(inv2ModThreePow K ^ 2)) ∧
    (IsCoeffSurv 1279 w188R1 ∧ IsCoeffSurv 1279 (w188R1 + 188) ∧
      compIter 1279 w188R1 = compIter 1279 (w188R1 + 188)) ∧
    (IsCoeffSurv 1301 w192R1 ∧ IsCoeffSurv 1301 (w192R1 + 192) ∧
      compIter 1301 w192R1 = compIter 1301 (w192R1 + 192)) :=
  ⟨two_primitive_root_three_pow,
    shellCharVec_succ_eq_shellOp,
    shellOp_sharp_l2_envelope,
    fun m => (primFourierL2_and_shellL2_le_four_thirds_w0Mode m).2.1,
    w0Mode_zero_and_one_norm_sq.2,
    fun _ hθ => ⟨coneWeightRate_eq_branch_tsum hθ, one_sub_lyapunovPhi_eq_coneWeightRate hθ⟩,
    ⟨coneWeightRate_sharp_dichotomy.2.2.1, coneWeightRate_sharp_dichotomy.2.2.2.1,
      coneWeightRate_neg_half_exact_and_bounds.2⟩,
    fun _ hv => ⟨(poleApprox_in_coneR_and_three_adic_pole_convergence hv).2.1,
      (poleApprox_in_coneR_and_three_adic_pole_convergence hv).2.2.2⟩,
    ⟨witness_d188_s1279.2.2.1, witness_d188_s1279.2.2.2.1,
      witness_d188_s1279.2.2.2.2.2.2.2.2.1.trans witness_d188_s1279.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨witness_d192_s1301.2.2.1, witness_d192_s1301.2.2.2.1,
      witness_d192_s1301.2.2.2.2.2.2.2.2.1.trans witness_d192_s1301.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end MasterCapstone

end WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
end
