module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Collatz.WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 14 — Complete `3`-Adic Stationary-Phase Amplitude + Phase Closed Form (`[JV1A]` + `[JX1B]` Cubic Airy–Gauss!), Exact `2`-Step Fixed-`v_1` Jacobi–Hadamard Semigroup (`[JW1B]`), Unique-`TRUE` (`v_min = 1`) `4`-Point Dipole Telescoping Theorem (`[JR1B]`), & Universal `(m, p)` Phase Diagram + Exact `e / 2` Law (`[JT1B]`)

Pure deep Wall-1 `3`-adic harmonic analysis, stationary-phase/Airy–Gauss theory,
semigroup operator algebra, `p → 0+` dipole telescoping, and universal `(m, p)`
`L^q(ℤ_m)` phase-diagram theory (ZERO prime tables, ZERO `4ℤ` witness ladders,
100% standalone on `HEAD`):

1. **§1 (`[JV1A]` + `[JX1B]`) Complete `3`-Adic Stationary-Phase Amplitude & Phase Closed Form (ALL `b : ℕ`, ALL `3 ∤ k`, ALL `3 ∤ r`)**:
   - Constructs the exact `3`-adic stationary point `stationaryPt3 b k r = r · (k - 3 r)⁻¹`
     in `ZMod (3^(b+2))`, its unique `2`-adic discrete log `stationaryDlog2 b k r` in
     `ZMod (2 · 3^(b+1))`, and the unimodular phase factor `stationaryPhaseEps b r`.
   - Proves **`complete_three_adic_stationary_phase_amplitude_and_phase_closed_form`**
     unconditionally for **EVERY `b : ℕ`** (`N = b + 1 ≥ 1`), EVERY `3 ∤ k`, EVERY `3 ∤ r`:
     `J_b(k, r) = (stationaryPhaseEps b r / (2 · √(3^b))) · e_{3^(b+2)}(k · u_b(t*)) · e_{2·3^(b+1)}(-(r · t*))`,
     capturing ALL THREE exact arithmetic regimes:
     * **All odd `N = b + 1` (`b = 2m`, including `b = 0`)**: `ε = +1` (unique surviving coset!),
     * **Cubic Airy–Gauss exception `N = 2` (`b = 1`, `[JX1B]`)**: `ε = exp(± i π / 6)` (from
       `2 + exp(± 2πi / 3) = √3 · exp(± i π / 6)` due to the `3^(3m'+3) = 3^(2m'+3)` cubic collision at `m' = 0`!),
     * **All even `N = b + 1 ≥ 4` (`b = 2m' + 1, m' ≥ 1`)**: `ε = ∓ i` (quadratic Gauss `1 + 2 exp(± 4πi / 3) = ∓ i √3`!).

2. **§2 (`[JW1B]`) Exact `2`-Step Fixed-`v_1` Jacobi–Hadamard Semigroup (ALL `v1, b : ℕ`, ALL `3 ∤ k2`, ALL `3 ∤ r1`)**:
   - Proves **`exact_two_step_fixed_val_jacobi_hadamard_semigroup`**:
     * Exact product-to-direct collapse `twoStepSemigroupProd v1 b k2 r1 = twoStepSemigroupDirect v1 b k2 r1`,
     * Exact `2`-step affine lift in `ZMod (3^(b+4))`:
       `4^{u_{b+1}(2 u_b(t) - v_1)} = (1 + 3 · 2^{-v_1}) + 9 · 2^{-v_1} · 2^t`,
     * Bidirectional zero leakage & exact `v_1`-parity sign law,
     * **Exact Flat Constant Modulus**: `‖twoStepSemigroupProd v1 b k2 r1‖^2 = 1 / (4 · 3^b)` for ALL `v1, b, 3 ∤ k2, 3 ∤ r1`!

3. **§3 (`[JR1B]`) Unique-`TRUE` (`v_min = 1`) `4`-Point Dipole Telescoping Theorem (ALL `k ≥ 1`, ALL `v_min : ℕ`)**:
   - Defines the exact `4`-point dipole `trueFourPointDipole k` on `ZMod (3^(k+1))` and proves
     **`unique_true_four_point_dipole_telescoping`**:
     * Pure-shell, unit-supported, exact support cardinality `= 4`, exact `L^2` energy `= 3^(k - 1)` for ALL `k ≥ 1`,
     * Exact `×2`-telescoping recurrence for ALL `k ≥ 1` + exact `k = 1` base case on `ZMod 9`,
     * **Uniqueness across ALL `v_min : ℕ`**: the `v_min`-telescoping recurrence holds for all `k ≥ 1`
       **IF AND ONLY IF `v_min = 1`** (`TRUE`!),
     * Explicit `ZMod 27` (`k = 2`) pure-shell separation: `SHIFT` (`nnz = 8, E = 6`) vs
       `TRUE` (`nnz = 4, E = 3`) vs `V ≥ 2` (`nnz = 12, E = 9`)!

4. **§4 (`[JT1B]`) Universal `(m, p)` `L^q(ℤ_m)` Phase Diagram & Exact `e / 2` Law (ALL real `m ≥ 2`)**:
   - Defines `geomEntropy p`, `l2CritP m = 2 / (m + 1)`, and `entropyCritP m`, and proves
     **`universal_mp_phase_diagram_and_e_over_two_law`**:
     * Strict anti-monotonicity of `geomEntropy` on `(0, 1)`,
     * `2`-line universal sandwich `-log p + (1 - p) ≤ geomEntropy p ≤ -log p + 1`,
     * Unique solution `entropyCritP m ∈ (0, 1)` to `geomEntropy p = log m` for ALL `m > 1`,
     * **Universal Entropy–`L^2` Chasm**: `2 / (m + 1) < entropyCritP m` for ALL real `m ≥ 2`,
     * **Exact `e / 2` Finite-`m` Sandwich & Asymptotic Limit**:
       `Tendsto (fun m : ℕ => entropyCritP m / l2CritP m) atTop (𝓝 (Real.exp 1 / 2))`,
     * **Exact Collatz `m = 3` Bracket**: `l2CritP 3 = 1 / 2` and `3 / 5 < entropyCritP 3 < 61 / 100`!
-/

namespace WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram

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
-- §1. `[JV1A]` + `[JX1B]` COMPLETE `3`-ADIC STATIONARY-PHASE AMPLITUDE & PHASE
--     CLOSED FORM (ALL `b : ℕ`: ODD `N`, CUBIC AIRY–GAUSS `N = 2`, EVEN `N ≥ 4`)
-- ============================================================================

/-- Additive character `e_{2·3^(b+1)}(x) = exp(2πi · x.val / (2 · 3^(b+1)))` on `ZMod (2 · 3^(b+1))`. -/
noncomputable def charTwoThreePow (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ))

/-- Exact `3`-adic discrete-log map `u_b(t) : ZMod (3^(b+2))` solving `4^{u_b(t)} = 3 · 2^t + 1`
in `ZMod (3^(b+3))`, defined via the inverse of the full `T_4`-cycle `a ↦ T_4^{a.val}(0)`. -/
noncomputable def dlogFourThreeAdic (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) : ZMod (3 ^ (b + 2)) :=
  (Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1).symm
    ((2 : ZMod (3 ^ (b + 2))) ^ t.val)

/-- Exact `3`-adic Jacobi–Hadamard matrix entry
`J_b(k, r) = (2 · 3^(b+1))⁻¹ ∑_{t ∈ ZMod (2·3^(b+1))} e3 (b+2) (k · u_b(t)) · charTwoThreePow b (-(r · t))`. -/
noncomputable def jacobiHadamardKernel (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  (((2 * 3 ^ (b + 1) : ℕ) : ℂ)⁻¹) *
    ∑ t : ZMod (2 * 3 ^ (b + 1)),
      e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))

/-- Exact `3`-adic stationary point `y*(k, r) = r · (k - 3 r)⁻¹` in `ZMod (3^(b+2))`. -/
def stationaryPt3 (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))) :
    ZMod (3 ^ (b + 2)) :=
  ((r.val : ℕ) : ZMod (3 ^ (b + 2))) *
    (k - 3 * ((r.val : ℕ) : ZMod (3 ^ (b + 2))))⁻¹

/-- Exact `2`-adic discrete logarithm `t*(k, r) ∈ ZMod (2 · 3^(b+1))` solving
`2^{t*} = stationaryPt3 b k r` in `ZMod (3^(b+2))` (unique for `3 ∤ k, 3 ∤ r`). -/
noncomputable def stationaryDlog2 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) : ZMod (2 * 3 ^ (b + 1)) :=
  if h : ∃ t : ZMod (2 * 3 ^ (b + 1)),
      (2 : ZMod (3 ^ (b + 2))) ^ t.val = stationaryPt3 b k r
  then Classical.choose h
  else 0

/-- Exact unimodular stationary-phase prefactor `ε(b, r)`:
- `b` even (`N = b + 1` odd, including `b = 0`): `+1`;
- `b = 1` (`N = 2`, cubic Airy–Gauss exception `[JX1B]`): `exp(± i π / 6)` according to `r % 3 ∈ {1, 2}`;
- `b ≥ 3` odd (`N = b + 1 ≥ 4` even, quadratic Gauss): `∓ i` according to `r % 3 ∈ {1, 2}`. -/
noncomputable def stationaryPhaseEps (b : ℕ) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  if b % 2 = 0 then
    1
  else if b = 1 then
    if r.val % 3 = 1 then Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)
    else Complex.exp (((-(Real.pi / 6) : ℝ) : ℂ) * Complex.I)
  else
    if r.val % 3 = 1 then -Complex.I else Complex.I

-- Core private 3-adic & character helpers

private theorem mul_three_pow_mod_succ_w14 (m n : ℕ) :
    (3 ^ m * n) % 3 ^ (m + 1) = 3 ^ m * (n % 3) := by
  rw [pow_succ 3 m, Nat.mul_mod_mul_left]

private theorem two_pow_mod_three_w14 (n : ℕ) :
    2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases h : n % 2 = 0
      · have h1 : (n + 1) % 2 ≠ 0 := by omega
        simp only [h, h1, ↓reduceIte]
      · have h1 : (n + 1) % 2 = 0 := by omega
        simp only [h, h1, ↓reduceIte]

private theorem two_pow_two_mul_three_pow_w14 (m : ℕ) :
    (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m) = 1 := by
  have h := two_pow_three_pow_eq_neg_one m
  calc (2 : ZMod (3 ^ (m + 1))) ^ (2 * 3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h]
    _ = 1 := by norm_num

private theorem four_pow_three_pow_eq_one_w14 (m : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m) = 1 := by
  have h2 := two_pow_three_pow_eq_neg_one m
  calc (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)
      = ((2 : ZMod (3 ^ (m + 1))) ^ 2) ^ (3 ^ m) := by norm_num
    _ = ((2 : ZMod (3 ^ (m + 1))) ^ (3 ^ m)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (-1) ^ 2 := by rw [h2]
    _ = 1 := by norm_num

private theorem four_pow_three_pow_lte_w14 (r : ℕ) :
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

private theorem four_pow_three_pow_mul_lte_w14 (m q : ℕ) (hq : q % 3 ≠ 0) :
    ∃ w : ℕ, 4 ^ (3 ^ m * q) = 1 + 3 ^ (m + 1) * w ∧ w % 3 ≠ 0 := by
  obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w14 m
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

private theorem factor_out_three_pow_w14 :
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

private theorem two_mul_three_pow_ne_zero_C_w14 (b : ℕ) : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by positivity)

private theorem charTwoThreePow_eq_exp_ofReal_w14 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b x =
      Complex.exp (↑(2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) * Complex.I) := by
  unfold charTwoThreePow; congr 1; push_cast; ring

private theorem charTwoThreePow_zero_w14 (b : ℕ) : charTwoThreePow b 0 = 1 := by
  unfold charTwoThreePow; simp

private theorem charTwoThreePow_natCast_w14 (b n : ℕ) :
    charTwoThreePow b (n : ZMod (2 * 3 ^ (b + 1))) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ)) := by
  unfold charTwoThreePow
  have hval : ((n : ZMod (2 * 3 ^ (b + 1))).val) = n % (2 * 3 ^ (b + 1)) :=
    ZMod.val_natCast (n := 2 * 3 ^ (b + 1)) n
  have hdiv : n = (2 * 3 ^ (b + 1)) * (n / (2 * 3 ^ (b + 1))) + n % (2 * 3 ^ (b + 1)) :=
    (Nat.div_add_mod n (2 * 3 ^ (b + 1))).symm
  have hcast : (n : ℂ) = ((2 * 3 ^ (b + 1) : ℕ) : ℂ) * ((n / (2 * 3 ^ (b + 1)) : ℕ) : ℂ) +
      ((n % (2 * 3 ^ (b + 1)) : ℕ) : ℂ) := by exact_mod_cast hdiv
  have hne := two_mul_three_pow_ne_zero_C_w14 b
  have hexp :
      2 * Real.pi * Complex.I * (n : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
        2 * Real.pi * Complex.I * ((n % (2 * 3 ^ (b + 1)) : ℕ) : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) +
          ((n / (2 * 3 ^ (b + 1)) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hcast]; field_simp [hne]; ring
  rw [hval, hexp, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

private theorem charTwoThreePow_add_w14 (b : ℕ) (x y : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b (x + y) = charTwoThreePow b x * charTwoThreePow b y := by
  have hx : ((x.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) = x := ZMod.natCast_zmod_val x
  have hy : ((y.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) = y := ZMod.natCast_zmod_val y
  have hxy : (((x.val + y.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))) = x + y := by push_cast; rw [hx, hy]
  rw [← hxy, charTwoThreePow_natCast_w14]
  conv_rhs => rw [← hx, ← hy]
  rw [charTwoThreePow_natCast_w14, charTwoThreePow_natCast_w14, ← Complex.exp_add]
  congr 1; push_cast; ring

private theorem charTwoThreePow_neg_w14 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b (-x) = starRingEnd ℂ (charTwoThreePow b x) := by
  have hprod : charTwoThreePow b (-x) * charTwoThreePow b x = 1 := by
    rw [← charTwoThreePow_add_w14, neg_add_cancel, charTwoThreePow_zero_w14]
  have hconj : starRingEnd ℂ (charTwoThreePow b x) * charTwoThreePow b x = 1 := by
    rw [charTwoThreePow_eq_exp_ofReal_w14, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    have h0 : ↑(2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) * -Complex.I +
        ↑(2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hne : charTwoThreePow b x ≠ 0 := by
    rw [charTwoThreePow_eq_exp_ofReal_w14]; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (by rw [hprod, hconj])

private theorem charTwoThreePow_mul_nat_w14 (b n : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b ((n : ZMod (2 * 3 ^ (b + 1))) * x) = (charTwoThreePow b x) ^ n := by
  induction n with
  | zero => simp [charTwoThreePow_zero_w14]
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, charTwoThreePow_add_w14, ih, pow_succ]

private theorem charTwoThreePow_half_w14 (b : ℕ) :
    charTwoThreePow b ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = -1 := by
  rw [charTwoThreePow_natCast_w14]
  have hne : (3 : ℂ) ^ (b + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((3 ^ (b + 1) : ℕ) : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      (Real.pi : ℂ) * Complex.I := by
    push_cast; field_simp [hne]
  rw [harg, Complex.exp_pi_mul_I]

private theorem charTwoThreePow_eq_one_iff_w14 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b x = 1 ↔ x = 0 := by
  constructor
  · intro h
    rw [charTwoThreePow_eq_exp_ofReal_w14, Complex.exp_eq_one_iff] at h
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
  · rintro rfl; exact charTwoThreePow_zero_w14 b

private theorem sum_charTwoThreePow_eq_w14 (b : ℕ) (r : ZMod (2 * 3 ^ (b + 1))) :
    ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (r * t) =
      if r = 0 then ((2 * 3 ^ (b + 1) : ℕ) : ℂ) else 0 := by
  by_cases hr : r = 0
  · subst hr; simp [charTwoThreePow_zero_w14]
  · simp only [hr, ↓reduceIte]
    have hrot : charTwoThreePow b r * ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (r * t) =
        ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (r * t) := by
      rw [Finset.mul_sum]
      let e : ZMod (2 * 3 ^ (b + 1)) ≃ ZMod (2 * 3 ^ (b + 1)) := Equiv.addRight 1
      refine Fintype.sum_equiv e _ _ fun t => ?_
      change charTwoThreePow b r * charTwoThreePow b (r * t) = charTwoThreePow b (r * (t + 1))
      rw [← charTwoThreePow_add_w14, mul_add, mul_one, add_comm]
    have hne : charTwoThreePow b r ≠ 1 := fun h => hr ((charTwoThreePow_eq_one_iff_w14 b r).mp h)
    have hfac : (charTwoThreePow b r - 1) * ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (r * t) = 0 := by
      linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

private theorem e3_eq_one_iff_w14 (m : ℕ) (x : ZMod (3 ^ m)) : e3 m x = 1 ↔ x = 0 := by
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

private theorem e3_neg_w14 (m : ℕ) (x : ZMod (3 ^ m)) : e3 m (-x) = starRingEnd ℂ (e3 m x) := by
  have hprod : e3 m (-x) * e3 m x = 1 := by rw [← e3_add, neg_add_cancel, e3_zero]
  have hconj : starRingEnd ℂ (e3 m x) * e3 m x = 1 := by
    rw [e3_eq_exp_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
    have h0 : ↑(2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) * -Complex.I +
        ↑(2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hne : e3 m x ≠ 0 := by rw [e3_eq_exp_ofReal]; exact Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (by rw [hprod, hconj])

private theorem sum_e3_eq_w14 (m : ℕ) (x : ZMod (3 ^ m)) :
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
    have hne : e3 m x ≠ 1 := fun h => hx ((e3_eq_one_iff_w14 m x).mp h)
    have hfac : (e3 m x - 1) * ∑ k : ZMod (3 ^ m), e3 m (k * x) = 0 := by linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)

private theorem four_pow_zmod_add_w14 (m : ℕ) (a c : ZMod (3 ^ m)) :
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
    four_pow_three_pow_eq_one_w14 m, one_pow, one_mul]

private theorem four_pow_zmod_inj_w14 (m : ℕ) {a c : ZMod (3 ^ m)}
    (h : (4 : ZMod (3 ^ (m + 1))) ^ a.val = (4 : ZMod (3 ^ (m + 1))) ^ c.val) : a = c := by
  have hinj := (fourPowMod_bijective_div3 m).1
  apply hinj
  dsimp only
  have hfp : fourPowMod m a = fourPowMod m c := h
  rw [hfp]

private theorem three_mul_tFourIter_add_one_w14 (m k : ℕ) :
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

private theorem tFourIter_dlogFourThreeAdic_w14 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    tFourIter (b + 2) (dlogFourThreeAdic b t).val 0 = (2 : ZMod (3 ^ (b + 2))) ^ t.val := by
  let e := Equiv.ofBijective (fun a : ZMod (3 ^ (b + 2)) => tFourIter (b + 2) a.val 0)
    (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1
  change e (e.symm ((2 : ZMod (3 ^ (b + 2))) ^ t.val)) = (2 : ZMod (3 ^ (b + 2))) ^ t.val
  exact e.apply_symm_apply _

private theorem four_pow_dlogFourThreeAdic_w14 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    (4 : ZMod (3 ^ (b + 3))) ^ (dlogFourThreeAdic b t).val =
      3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1 := by
  have ht4 := tFourIter_dlogFourThreeAdic_w14 b t
  rw [← three_mul_tFourIter_add_one_w14 (b + 2) (dlogFourThreeAdic b t).val, ht4]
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

private theorem two_pow_mod_three_pow_add_w14 (m : ℕ) (t1 t2 : ZMod (2 * 3 ^ m)) :
    (2 : ZMod (3 ^ (m + 1))) ^ (t1 + t2).val =
      (2 : ZMod (3 ^ (m + 1))) ^ t1.val * (2 : ZMod (3 ^ (m + 1))) ^ t2.val := by
  have hval : (t1 + t2).val = (t1.val + t2.val) % (2 * 3 ^ m) := by
    have hc : t1 + t2 = ((t1.val + t2.val : ℕ) : ZMod (2 * 3 ^ m)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  rw [hval, ← pow_add (2 : ZMod (3 ^ (m + 1)))]
  set n := t1.val + t2.val
  conv_rhs => rw [← Nat.div_add_mod n (2 * 3 ^ m)]
  rw [pow_add (2 : ZMod (3 ^ (m + 1))), pow_mul (2 : ZMod (3 ^ (m + 1))),
    two_pow_two_mul_three_pow_w14 m, one_pow, one_mul]

private theorem three_mul_two_pow_zmod_add_w14 (b : ℕ) (t1 t2 : ZMod (2 * 3 ^ (b + 1))) :
    (3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ (t1 + t2).val =
      (3 : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ t1.val *
        (2 : ZMod (3 ^ (b + 3))) ^ t2.val) := by
  have h2eq := two_pow_mod_three_pow_add_w14 (b + 1) t1 t2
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

private theorem four_pow_mul_three_pow_top_w14 (b c : ℕ) :
    (4 : ZMod (3 ^ (b + 3))) ^ (((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val) =
      1 + ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
  have h4ord := four_pow_three_pow_eq_one_w14 (b + 2)
  have hval_eq : (4 : ZMod (3 ^ (b + 3))) ^ (((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))).val) =
      (4 : ZMod (3 ^ (b + 3))) ^ (c * 3 ^ (b + 1)) := by
    rw [ZMod.val_natCast]
    set n := c * 3 ^ (b + 1)
    conv_rhs => rw [← Nat.div_add_mod n (3 ^ (b + 2))]
    rw [pow_add (4 : ZMod (3 ^ (b + 3))), pow_mul (4 : ZMod (3 ^ (b + 3))), h4ord, one_pow, one_mul]
  rw [hval_eq, mul_comm c, pow_mul (4 : ZMod (3 ^ (b + 3)))]
  obtain ⟨u, hu, humod⟩ := four_pow_three_pow_lte_w14 (b + 1)
  have h4s : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (b + 1)) =
      1 + ((3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hu
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
    rw [hc]; congr 1
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, mul_three_pow_mod_succ_w14 (b + 2) u, humod, mul_one]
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

private theorem mul_top_three_pow_mod3_w14 (b : ℕ) (a : ZMod (3 ^ (b + 3))) (c : ℕ)
    (ha : a.val % 3 = 1) :
    a * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
      ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
  have hc : a * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
      ((3 ^ (b + 2) * (a.val * c) : ℕ) : ZMod (3 ^ (b + 3))) := by
    push_cast; rw [ZMod.natCast_zmod_val]; ring
  rw [hc]
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast, mul_comm c, mul_three_pow_mod_succ_w14 (b + 2),
    mul_three_pow_mod_succ_w14 (b + 2), Nat.mul_mod, ha, one_mul, Nat.mod_mod]

private theorem two_pow_three_adic_injective_w14 (m : ℕ) :
    Function.Injective (fun t : ZMod (2 * 3 ^ m) => (2 : ZMod (3 ^ (m + 1))) ^ t.val) := by
  intro t1 t2 h
  wlog hle : t1.val ≤ t2.val generalizing t1 t2
  · exact (this h.symm (Nat.le_of_not_ge hle)).symm
  have hd_pow : (2 : ZMod (3 ^ (m + 1))) ^ (t2.val - t1.val) = 1 := by
    have hmul : (2 : ZMod (3 ^ (m + 1))) ^ t1.val * (2 : ZMod (3 ^ (m + 1))) ^ (t2.val - t1.val) =
        (2 : ZMod (3 ^ (m + 1))) ^ t1.val * 1 := by
      rw [← pow_add (2 : ZMod (3 ^ (m + 1))), Nat.add_sub_cancel' hle, mul_one]; exact h.symm
    have hinv := congrArg ((inv2ModThreePow (m + 1)) ^ t1.val * ·) hmul
    have hc : (inv2ModThreePow (m + 1)) ^ t1.val * (2 : ZMod (3 ^ (m + 1))) ^ t1.val = 1 := by
      rw [← mul_pow, mul_comm, two_mul_inv2ModThreePow, one_pow]
    rw [← mul_assoc, ← mul_assoc, hc, one_mul, one_mul] at hinv; exact hinv
  have hd_lt : t2.val - t1.val < 2 * 3 ^ m := by have := t2.val_lt; omega
  have hd_even : (t2.val - t1.val) % 2 = 0 := by
    have hmod3 : (2 ^ (t2.val - t1.val)) % 3 = 1 := by
      have hv := congrArg ZMod.val hd_pow
      have hc : (2 : ZMod (3 ^ (m + 1))) ^ (t2.val - t1.val) =
          ((2 ^ (t2.val - t1.val) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
      have h1val : (1 : ZMod (3 ^ (m + 1))).val = 1 := by
        have : Fact (1 < 3 ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
        exact ZMod.val_one (3 ^ (m + 1))
      rw [hc, ZMod.val_natCast, h1val] at hv
      have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have hmod := congrArg (· % 3) hv
      rw [Nat.mod_mod_of_dvd _ h3dvd] at hmod; exact hmod
    rw [two_pow_mod_three_w14] at hmod3
    by_contra hne; simp only [hne, ↓reduceIte] at hmod3; omega
  set k := (t2.val - t1.val) / 2
  have hk_lt : k < 3 ^ m := by omega
  have h4k : (4 : ZMod (3 ^ (m + 1))) ^ k = 1 := by
    have h2k : 2 * k = t2.val - t1.val := by omega
    rw [← hd_pow, ← h2k, pow_mul]; norm_num
  have hk_eq0 : ((k : ℕ) : ZMod (3 ^ m)) = 0 := by
    apply four_pow_zmod_inj_w14 m
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ZMod.val_zero, pow_zero]; exact h4k
  have hkv := congrArg ZMod.val hk_eq0
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, ZMod.val_zero] at hkv
  exact ZMod.val_injective _ (by omega)

private theorem two_pow_three_adic_surj_units_w14 (m : ℕ) (y : ZMod (3 ^ (m + 1)))
    (hy : y.val % 3 ≠ 0) :
    ∃ t : ZMod (2 * 3 ^ m), (2 : ZMod (3 ^ (m + 1))) ^ t.val = y := by
  let f : ZMod (2 * 3 ^ m) → {x : ZMod (3 ^ (m + 1)) // x.val % 3 ≠ 0} := fun t =>
    ⟨(2 : ZMod (3 ^ (m + 1))) ^ t.val, by
      have hc : (2 : ZMod (3 ^ (m + 1))) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ (m + 1))) := by
        push_cast; rfl
      have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, two_pow_mod_three_w14]
      split_ifs <;> omega⟩
  have hinj : Function.Injective f := fun t1 t2 h =>
    two_pow_three_adic_injective_w14 m (congrArg Subtype.val h)
  have hcard_mul3 : (Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 0)).card = 3 ^ m := by
    calc (Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 0)).card
        = (Finset.univ : Finset (ZMod (3 ^ m))).card := by
          refine Finset.card_bij (fun (x : ZMod (3 ^ (m + 1))) _ => ((x.val / 3 : ℕ) : ZMod (3 ^ m))) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x1 hx1 x2 hx2 hEq
            have hm1 : x1.val % 3 = 0 := (Finset.mem_filter.mp hx1).2
            have hm2 : x2.val % 3 = 0 := (Finset.mem_filter.mp hx2).2
            have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt1 : x1.val / 3 < 3 ^ m := by have := x1.val_lt; omega
            have hlt2 : x2.val / 3 < 3 ^ m := by have := x2.val_lt; omega
            have hv := congrArg ZMod.val hEq
            rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
            exact ZMod.val_injective _ (by omega)
          · intro z _
            have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
            have hlt : 3 * z.val < 3 ^ (m + 1) := by have := z.val_lt; omega
            let x : ZMod (3 ^ (m + 1)) := ((3 * z.val : ℕ) : ZMod (3 ^ (m + 1)))
            have hxv : x.val = 3 * z.val := by dsimp only [x]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
            rw [hxv, show (3 * z.val) / 3 = z.val by omega, ZMod.natCast_zmod_val]
      _ = 3 ^ m := by simp [ZMod.card]
  have hcard_units : Fintype.card {x : ZMod (3 ^ (m + 1)) // x.val % 3 ≠ 0} = 2 * 3 ^ m := by
    rw [Fintype.card_subtype]
    have hdisj : Disjoint
        (Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 0))
        (Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 ≠ 0)) := by
      rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact h2 h1
    have hunion :
        (Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 = 0)) ∪
        (Finset.univ.filter (fun x : ZMod (3 ^ (m + 1)) => x.val % 3 ≠ 0)) = Finset.univ := by
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em _
    have hadd := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_mul3] at hadd
    have htot : (Finset.univ : Finset (ZMod (3 ^ (m + 1)))).card = 3 ^ (m + 1) := by simp [ZMod.card]
    have h3p : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    rw [htot] at hadd
    omega
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, by rw [ZMod.card, hcard_units]⟩
  obtain ⟨t, ht⟩ := hbij.2 ⟨y, hy⟩
  exact ⟨t, congrArg Subtype.val ht⟩

private theorem zmod_three_pow_mul_inv_of_mod3_ne_zero_w14 (m : ℕ) (a : ZMod (3 ^ (m + 1)))
    (ha : a.val % 3 ≠ 0) : a * a⁻¹ = 1 := by
  have hcop3 : Nat.Coprime a.val 3 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (fun hdvd => ha (Nat.mod_eq_zero_of_dvd hdvd))
  have hcop : Nat.Coprime a.val (3 ^ (m + 1)) := hcop3.pow_right (m + 1)
  have hu : IsUnit a := (ZMod.isUnit_iff_coprime a.val (3 ^ (m + 1))).mpr hcop |> fun h => by
    rwa [ZMod.natCast_zmod_val] at h
  exact ZMod.mul_inv_of_unit a hu

private theorem stationaryPt3_spec_w14 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (hk : k.val % 3 ≠ 0) (hr : r.val % 3 ≠ 0) :
    (k - 3 * ((r.val : ℕ) : ZMod (3 ^ (b + 2)))) * stationaryPt3 b k r =
      ((r.val : ℕ) : ZMod (3 ^ (b + 2))) ∧
    (stationaryPt3 b k r).val % 3 ≠ 0 ∧
    (2 : ZMod (3 ^ (b + 2))) ^ (stationaryDlog2 b k r).val = stationaryPt3 b k r := by
  let r3 : ZMod (3 ^ (b + 2)) := ((r.val : ℕ) : ZMod (3 ^ (b + 2)))
  have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hdenom_mod3 : (k - 3 * r3).val % 3 = k.val % 3 := by
    have hadd : (k - 3 * r3) + 3 * r3 = k := sub_add_cancel k (3 * r3)
    have hc : (k - 3 * r3) + 3 * r3 = (((k - 3 * r3).val + 3 * r3.val : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hv := congrArg (fun x : ZMod (3 ^ (b + 2)) => x.val % 3) (hc.symm.trans hadd)
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mul_mod_self_left] at hv
    exact hv
  have hinv := zmod_three_pow_mul_inv_of_mod3_ne_zero_w14 (b + 1) (k - 3 * r3) (by rw [hdenom_mod3]; exact hk)
  have hmul : (k - 3 * r3) * stationaryPt3 b k r = r3 := by
    unfold stationaryPt3
    calc (k - 3 * r3) * (r3 * (k - 3 * r3)⁻¹)
        = r3 * ((k - 3 * r3) * (k - 3 * r3)⁻¹) := by ring
      _ = r3 * 1 := by rw [hinv]
      _ = r3 := mul_one _
  have hr3_mod3 : r3.val % 3 = r.val % 3 := by
    dsimp only [r3]; rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
  have hy_mod3 : (stationaryPt3 b k r).val % 3 ≠ 0 := by
    intro hy0
    have hc : (k - 3 * r3) * stationaryPt3 b k r =
        (((k - 3 * r3).val * (stationaryPt3 b k r).val : ℕ) : ZMod (3 ^ (b + 2))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hv := congrArg (fun x : ZMod (3 ^ (b + 2)) => x.val % 3) (hc.symm.trans hmul)
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, hy0, mul_zero, Nat.zero_mod, hr3_mod3] at hv
    exact hr hv.symm
  have hex : ∃ t : ZMod (2 * 3 ^ (b + 1)), (2 : ZMod (3 ^ (b + 2))) ^ t.val = stationaryPt3 b k r :=
    two_pow_three_adic_surj_units_w14 (b + 1) (stationaryPt3 b k r) hy_mod3
  refine ⟨hmul, hy_mod3, ?_⟩
  unfold stationaryDlog2
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem four_pow_zmod_natCast_w14 (m n : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) ^ ((n : ZMod (3 ^ m)).val) = (4 : ZMod (3 ^ (m + 1))) ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n (3 ^ m)]
  rw [pow_add (4 : ZMod (3 ^ (m + 1))), pow_mul (4 : ZMod (3 ^ (m + 1))),
    four_pow_three_pow_eq_one_w14 m, one_pow, one_mul]

private theorem three_mul_two_pow_zmod_natCast_w14 (b n : ℕ) :
    (3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ ((n : ZMod (2 * 3 ^ (b + 1))).val) =
      3 * (2 : ZMod (3 ^ (b + 3))) ^ n := by
  let nv : ℕ := ((n : ZMod (2 * 3 ^ (b + 1))).val)
  change (3 : ZMod (3 ^ (b + 3))) * (2 : ZMod (3 ^ (b + 3))) ^ nv = 3 * (2 : ZMod (3 ^ (b + 3))) ^ n
  have h2eq : (2 : ZMod (3 ^ (b + 2))) ^ nv = (2 : ZMod (3 ^ (b + 2))) ^ n := by
    dsimp only [nv]; rw [ZMod.val_natCast]
    conv_rhs => rw [← Nat.div_add_mod n (2 * 3 ^ (b + 1))]
    rw [pow_add (2 : ZMod (3 ^ (b + 2))), pow_mul (2 : ZMod (3 ^ (b + 2))),
      two_pow_two_mul_three_pow_w14 (b + 1), one_pow, one_mul]
  have h3p : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
  have hmod : 2 ^ nv % 3 ^ (b + 2) = 2 ^ n % 3 ^ (b + 2) := by
    have hv := congrArg ZMod.val h2eq
    have hc1 : (2 : ZMod (3 ^ (b + 2))) ^ nv = ((2 ^ nv : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    have hc2 : (2 : ZMod (3 ^ (b + 2))) ^ n = ((2 ^ n : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast] at hv; exact hv
  have h3mod : (3 * 2 ^ nv) % 3 ^ (b + 3) = (3 * 2 ^ n) % 3 ^ (b + 3) := by
    rw [h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod]
  have hcast : ((3 * 2 ^ nv : ℕ) : ZMod (3 ^ (b + 3))) = ((3 * 2 ^ n : ℕ) : ZMod (3 ^ (b + 3))) := by
    apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h3mod
  push_cast at hcast; exact hcast

private theorem pow_one_add_sq_zero_w14 {R : Type*} [CommRing R] (α : R) (hsq : α ^ 2 = 0) :
    ∀ n : ℕ, (1 + α) ^ n = 1 + (n : R) * α := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih]
      have hmul : (1 + (n : R) * α) * (1 + α) = 1 + ((n + 1 : ℕ) : R) * α + (n : R) * α ^ 2 := by
        push_cast; ring
      rw [hmul, hsq, mul_zero, add_zero]

private theorem three_mul_pow_one_add_w14 {R : Type*} [CommRing R] (α : R) (hsq : (3 : R) * α ^ 2 = 0) :
    ∀ n : ℕ, (3 : R) * (1 + α) ^ n = 3 + (n : R) * (3 * α) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih]
      have hmul : (3 + (n : R) * (3 * α)) * (1 + α) =
          3 + ((n + 1 : ℕ) : R) * (3 * α) + (n : R) * ((3 : R) * α ^ 2) := by
        push_cast; ring
      rw [hmul, hsq, mul_zero, add_zero]

private theorem add_pow_sq_zero_w14 {R : Type*} [CommRing R] (A δ : R) (hsq : δ ^ 2 = 0) :
    ∀ n : ℕ, (A + δ) ^ (n + 1) = A ^ (n + 1) + ((n + 1 : ℕ) : R) * A ^ n * δ := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ (A + δ) (n + 1), ih]
      have hmul : (A ^ (n + 1) + ((n + 1 : ℕ) : R) * A ^ n * δ) * (A + δ) =
          A ^ (n + 2) + ((n + 2 : ℕ) : R) * A ^ (n + 1) * δ +
          ((n + 1 : ℕ) : R) * A ^ n * δ ^ 2 := by
        push_cast; ring
      rw [hmul, hsq, mul_zero, add_zero]

private theorem dlogFourThreeAdic_linear_shift_w14 (b m : ℕ) (hm_le : b ≤ 2 * m) (hm_b : m ≤ b)
    (t0 : ZMod (2 * 3 ^ (b + 1))) (s : ℕ) :
    let q := b + 1 - m
    let Δ0 : ℕ := (((2 : ZMod (3 ^ q)) ^ t0.val) *
      (3 * ((2 : ZMod (3 ^ q)) ^ t0.val) + 1)⁻¹).val
    dlogFourThreeAdic b (t0 + ((s * (2 * 3 ^ m) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
      dlogFourThreeAdic b t0 + ((s * Δ0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
  intro q Δ0
  have hq_pos : 1 ≤ q := by omega
  have hmq : m + q = b + 1 := by omega
  apply four_pow_zmod_inj_w14 (b + 2)
  rw [four_pow_dlogFourThreeAdic_w14, four_pow_zmod_add_w14, four_pow_dlogFourThreeAdic_w14,
    four_pow_zmod_natCast_w14]
  rw [three_mul_two_pow_zmod_add_w14]
  have hshift_2 : (3 : ZMod (3 ^ (b + 3))) *
      ((2 : ZMod (3 ^ (b + 3))) ^ t0.val *
        (2 : ZMod (3 ^ (b + 3))) ^ ((s * (2 * 3 ^ m) : ℕ) : ZMod (2 * 3 ^ (b + 1))).val) =
      (2 : ZMod (3 ^ (b + 3))) ^ t0.val * (3 * (2 : ZMod (3 ^ (b + 3))) ^ (s * (2 * 3 ^ m))) := by
    have h1 := three_mul_two_pow_zmod_natCast_w14 b (s * (2 * 3 ^ m))
    calc (3 : ZMod (3 ^ (b + 3))) *
          ((2 : ZMod (3 ^ (b + 3))) ^ t0.val *
            (2 : ZMod (3 ^ (b + 3))) ^ ((s * (2 * 3 ^ m) : ℕ) : ZMod (2 * 3 ^ (b + 1))).val)
        = (2 : ZMod (3 ^ (b + 3))) ^ t0.val *
          (3 * (2 : ZMod (3 ^ (b + 3))) ^ ((s * (2 * 3 ^ m) : ℕ) : ZMod (2 * 3 ^ (b + 1))).val) := by ring
      _ = _ := by rw [h1]
  rw [hshift_2]
  obtain ⟨w, hw, _hwmod⟩ := four_pow_three_pow_lte_w14 m
  have h4m : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ m) =
      1 + ((3 ^ (m + 1) * w : ℕ) : ZMod (3 ^ (b + 3))) := by
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hw
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc; exact hc
  let α : ZMod (3 ^ (b + 3)) := ((3 ^ (m + 1) * w : ℕ) : ZMod (3 ^ (b + 3)))
  have h3α2 : (3 : ZMod (3 ^ (b + 3))) * α ^ 2 = 0 := by
    have hdvd : 3 ^ (b + 3) ∣ 3 * (3 ^ (m + 1) * w) ^ 2 := by
      have h1 : 3 * (3 ^ (m + 1) * w) ^ 2 = 3 ^ (2 * m + 3) * w ^ 2 := by
        rw [mul_pow, ← pow_mul]
        have hpow : 3 * 3 ^ ((m + 1) * 2) = 3 ^ (2 * m + 3) := by
          rw [← pow_succ']; congr 1; omega
        calc 3 * (3 ^ ((m + 1) * 2) * w ^ 2) = (3 * 3 ^ ((m + 1) * 2)) * w ^ 2 := by ring
          _ = 3 ^ (2 * m + 3) * w ^ 2 := by rw [hpow]
      rw [h1]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
    obtain ⟨c, hc⟩ := hdvd
    have hcast : (3 : ZMod (3 ^ (b + 3))) * α ^ 2 = ((3 ^ (b + 3) * c : ℕ) : ZMod (3 ^ (b + 3))) := by
      dsimp only [α]; rw [← hc]; push_cast; rfl
    rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hα3 : α ^ 3 = 0 := by
    have hdvd : 3 ^ (b + 3) ∣ (3 ^ (m + 1) * w) ^ 3 := by
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
    obtain ⟨c, hc⟩ := hdvd
    have hcast : α ^ 3 = ((3 ^ (b + 3) * c : ℕ) : ZMod (3 ^ (b + 3))) := by
      dsimp only [α]; rw [← hc]; push_cast; rfl
    rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have h3α_sq : (3 * α) ^ 2 = 0 := by
    calc (3 * α) ^ 2 = 3 * ((3 : ZMod (3 ^ (b + 3))) * α ^ 2) := by ring
      _ = 0 := by rw [h3α2, mul_zero]
  have h2pow_s : (2 : ZMod (3 ^ (b + 3))) ^ (s * (2 * 3 ^ m)) = (1 + α) ^ s := by
    have h4eq : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ m) = (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ m) := by
      rw [pow_mul]; norm_num
    rw [mul_comm s, pow_mul, h4eq, h4m]
  have h4mp1 : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (m + 1)) = 1 + 3 * α := by
    rw [pow_succ 3 m, pow_mul, h4m]
    calc (1 + α) ^ 3 = 1 + 3 * α + (3 * α ^ 2) + α ^ 3 := by ring
      _ = 1 + 3 * α := by rw [h3α2, hα3, add_zero, add_zero]
  have hrhs_4 : (4 : ZMod (3 ^ (b + 3))) ^ (s * Δ0 * 3 ^ (m + 1)) =
      1 + ((s * Δ0 : ℕ) : ZMod (3 ^ (b + 3))) * (3 * α) := by
    rw [mul_comm (s * Δ0), pow_mul, h4mp1, pow_one_add_sq_zero_w14 (3 * α) h3α_sq]
  rw [h2pow_s, three_mul_pow_one_add_w14 α h3α2 s, hrhs_4]
  -- Now compare (3 * 2^t0 + 1) * Δ0 * (3 * α) with 2^t0 * (3 * α) using mod 3^q!
  have hΔ0_mod : ((3 * 2 ^ t0.val + 1) * Δ0) % 3 ^ q = 2 ^ t0.val % 3 ^ q := by
    have hq_succ : q = (q - 1) + 1 := by omega
    have hA_mod3 : (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1).val % 3 ≠ 0 := by
      have hc : 3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1 =
          ((3 * 2 ^ t0.val + 1 : ℕ) : ZMod (3 ^ q)) := by push_cast; rfl
      have h3dvd : 3 ∣ 3 ^ q := by rw [hq_succ, pow_succ']; exact dvd_mul_right 3 _
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_add_mod]; decide
    have hinv : (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1) *
        (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1)⁻¹ = 1 := by
      have hcop3 : Nat.Coprime (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1).val 3 := by
        rw [Nat.coprime_comm]
        exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
          (fun hdvd => hA_mod3 (Nat.mod_eq_zero_of_dvd hdvd))
      have hcop : Nat.Coprime (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1).val (3 ^ q) := hcop3.pow_right q
      have hu : IsUnit (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1) :=
        (ZMod.isUnit_iff_coprime _ (3 ^ q)).mpr hcop |> fun h => by rwa [ZMod.natCast_zmod_val] at h
      exact ZMod.mul_inv_of_unit _ hu
    have heq_q : (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1) * ((Δ0 : ℕ) : ZMod (3 ^ q)) =
        (2 : ZMod (3 ^ q)) ^ t0.val := by
      dsimp only [Δ0]; rw [ZMod.natCast_zmod_val]
      calc (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1) *
            ((2 : ZMod (3 ^ q)) ^ t0.val * (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1)⁻¹)
          = (2 : ZMod (3 ^ q)) ^ t0.val *
            ((3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1) * (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1)⁻¹) := by ring
        _ = (2 : ZMod (3 ^ q)) ^ t0.val := by rw [hinv, mul_one]
    have hv := congrArg ZMod.val heq_q
    have hc1 : (3 * (2 : ZMod (3 ^ q)) ^ t0.val + 1) * ((Δ0 : ℕ) : ZMod (3 ^ q)) =
        (((3 * 2 ^ t0.val + 1) * Δ0 : ℕ) : ZMod (3 ^ q)) := by push_cast; rfl
    have hc2 : (2 : ZMod (3 ^ q)) ^ t0.val = ((2 ^ t0.val : ℕ) : ZMod (3 ^ q)) := by push_cast; rfl
    rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hv
  have hlift : (3 * (2 : ZMod (3 ^ (b + 3))) ^ t0.val + 1) * ((Δ0 : ℕ) : ZMod (3 ^ (b + 3))) * (3 * α) =
      (2 : ZMod (3 ^ (b + 3))) ^ t0.val * (3 * α) := by
    have h3p : 3 ^ (b + 3) = 3 ^ (m + 2) * 3 ^ q := by rw [← pow_add]; congr 1; omega
    have hmul_mod : (3 ^ (m + 2) * ((3 * 2 ^ t0.val + 1) * Δ0)) % 3 ^ (b + 3) =
        (3 ^ (m + 2) * 2 ^ t0.val) % 3 ^ (b + 3) := by
      rw [h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hΔ0_mod]
    have hcast : ((3 ^ (m + 2) * ((3 * 2 ^ t0.val + 1) * Δ0) : ℕ) : ZMod (3 ^ (b + 3))) =
        ((3 ^ (m + 2) * 2 ^ t0.val : ℕ) : ZMod (3 ^ (b + 3))) := by
      apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact hmul_mod
    have h3α_eq : 3 * α = ((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (b + 3))) * (w : ZMod (3 ^ (b + 3))) := by
      dsimp only [α]; rw [pow_succ' 3 (m + 1)]; push_cast; ring
    rw [h3α_eq]
    calc (3 * (2 : ZMod (3 ^ (b + 3))) ^ t0.val + 1) * ((Δ0 : ℕ) : ZMod (3 ^ (b + 3))) *
          (((3 ^ (m + 2) : ℕ) : ZMod (3 ^ (b + 3))) * (w : ZMod (3 ^ (b + 3))))
        = ((3 ^ (m + 2) * ((3 * 2 ^ t0.val + 1) * Δ0) : ℕ) : ZMod (3 ^ (b + 3))) *
          (w : ZMod (3 ^ (b + 3))) := by push_cast; ring
      _ = ((3 ^ (m + 2) * 2 ^ t0.val : ℕ) : ZMod (3 ^ (b + 3))) *
          (w : ZMod (3 ^ (b + 3))) := by rw [hcast]
      _ = _ := by push_cast; ring
  calc (2 : ZMod (3 ^ (b + 3))) ^ t0.val * (3 + (s : ZMod (3 ^ (b + 3))) * (3 * α)) + 1
      = (3 * (2 : ZMod (3 ^ (b + 3))) ^ t0.val + 1) +
        (s : ZMod (3 ^ (b + 3))) * ((2 : ZMod (3 ^ (b + 3))) ^ t0.val * (3 * α)) := by ring
    _ = (3 * (2 : ZMod (3 ^ (b + 3))) ^ t0.val + 1) +
        (s : ZMod (3 ^ (b + 3))) * ((3 * (2 : ZMod (3 ^ (b + 3))) ^ t0.val + 1) *
          ((Δ0 : ℕ) : ZMod (3 ^ (b + 3))) * (3 * α)) := by rw [hlift]
    _ = (3 * (2 : ZMod (3 ^ (b + 3))) ^ t0.val + 1) *
        (1 + ((s * Δ0 : ℕ) : ZMod (3 ^ (b + 3))) * (3 * α)) := by push_cast; ring

private theorem jacobiHadamardKernel_coset_reduce_w14 (b m : ℕ) (hm_le : b ≤ 2 * m) (hm_b : m ≤ b)
    (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))) (hk : k.val % 3 ≠ 0) (hr : r.val % 3 ≠ 0) :
    let q := b + 1 - m
    jacobiHadamardKernel b k r =
      (((2 * 3 ^ m : ℕ) : ℂ)⁻¹) *
        ∑ t0 ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter
          (fun t0 => t0.val % (2 * 3 ^ (q - 1)) = (stationaryDlog2 b k r).val % (2 * 3 ^ (q - 1))),
          e3 (b + 2) (k * dlogFourThreeAdic b ((t0.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))) *
            charTwoThreePow b (-(r * ((t0.val : ℕ) : ZMod (2 * 3 ^ (b + 1))))) := by
  intro q
  have hq_pos : 1 ≤ q := by omega
  have hmq : m + q = b + 1 := by omega
  let T : ℕ := 2 * 3 ^ (b + 1)
  let M0 : ℕ := 2 * 3 ^ m
  have hT_eq : T = M0 * 3 ^ q := by
    dsimp only [T, M0]; rw [mul_assoc, ← pow_add, hmq]
  -- Reindex t : ZMod T as (t0 : ZMod M0, s : ZMod (3^q)) via t0.val + M0 * s.val!
  have hsplit_sum :
      ∑ t : ZMod T, e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) =
      ∑ t0 : ZMod M0, ∑ s : ZMod (3 ^ q),
        e3 (b + 2) (k * dlogFourThreeAdic b (((t0.val : ℕ) : ZMod T) + ((s.val * M0 : ℕ) : ZMod T))) *
          charTwoThreePow b (-(r * (((t0.val : ℕ) : ZMod T) + ((s.val * M0 : ℕ) : ZMod T)))) := by
    rw [← Finset.sum_product']
    refine Finset.sum_nbij (fun t => (((t.val % M0 : ℕ) : ZMod M0), ((t.val / M0 : ℕ) : ZMod (3 ^ q))))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t1 _ t2 _ hEq
      have h1 := congrArg (fun p : ZMod M0 × ZMod (3 ^ q) => p.1.val) hEq
      have h2 := congrArg (fun p : ZMod M0 × ZMod (3 ^ q) => p.2.val) hEq
      have hM0_pos : 0 < M0 := by dsimp only [M0]; positivity
      have hlt1 : t1.val / M0 < 3 ^ q := Nat.div_lt_of_lt_mul (by rw [← hT_eq]; exact t1.val_lt)
      have hlt2 : t2.val / M0 < 3 ^ q := Nat.div_lt_of_lt_mul (by rw [← hT_eq]; exact t2.val_lt)
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_mod] at h1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h2
      have hdiv1 := Nat.div_add_mod t1.val M0
      have hdiv2 := Nat.div_add_mod t2.val M0
      dsimp only [M0] at hdiv1 hdiv2 h1 h2
      rw [h1, h2] at hdiv1
      exact ZMod.val_injective _ (hdiv1.symm.trans hdiv2)
    · intro p _
      rcases p with ⟨t0, s⟩
      have hM0_pos : 0 < M0 := by dsimp only [M0]; positivity
      have hlt : t0.val + s.val * M0 < T := by
        have ht0 := t0.val_lt; have hs := s.val_lt
        rw [hT_eq]
        have h1 : (s.val + 1) * M0 ≤ 3 ^ q * M0 := Nat.mul_le_mul_right M0 hs
        nlinarith
      let t : ZMod T := ((t0.val + s.val * M0 : ℕ) : ZMod T)
      have htv : t.val = t0.val + s.val * M0 := by
        dsimp only [t]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine ⟨t, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
      apply Prod.ext <;> apply ZMod.val_injective
      · change ((t.val % M0 : ℕ) : ZMod M0).val = t0.val
        rw [htv, mul_comm s.val M0, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t0.val_lt,
          ZMod.val_natCast, Nat.mod_eq_of_lt t0.val_lt]
      · change ((t.val / M0 : ℕ) : ZMod (3 ^ q)).val = s.val
        rw [htv, mul_comm s.val M0, Nat.add_mul_div_left _ _ hM0_pos, Nat.div_eq_of_lt t0.val_lt,
          zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt s.val_lt]
    · intro t _
      have hM0_pos : 0 < M0 := by dsimp only [M0]; positivity
      have hlt : t.val / M0 < 3 ^ q := Nat.div_lt_of_lt_mul (by rw [← hT_eq]; exact t.val_lt)
      have hv1 : ((t.val % M0 : ℕ) : ZMod M0).val = t.val % M0 := by
        rw [ZMod.val_natCast, Nat.mod_mod]
      have hv2 : ((t.val / M0 : ℕ) : ZMod (3 ^ q)).val = t.val / M0 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hrec : (((((t.val % M0 : ℕ) : ZMod M0).val : ℕ) : ZMod T) +
          ((((t.val / M0 : ℕ) : ZMod (3 ^ q)).val * M0 : ℕ) : ZMod T)) = t := by
        rw [hv1, hv2, ← Nat.cast_add, mul_comm (t.val / M0), add_comm, Nat.div_add_mod, ZMod.natCast_zmod_val]
      dsimp only
      rw [hrec]
  -- Evaluate the inner s-sum for each t0 : ZMod M0!
  have hinner : ∀ t0 : ZMod M0,
      ∑ s : ZMod (3 ^ q),
        e3 (b + 2) (k * dlogFourThreeAdic b (((t0.val : ℕ) : ZMod T) + ((s.val * M0 : ℕ) : ZMod T))) *
          charTwoThreePow b (-(r * (((t0.val : ℕ) : ZMod T) + ((s.val * M0 : ℕ) : ZMod T)))) =
      if t0.val % (2 * 3 ^ (q - 1)) = (stationaryDlog2 b k r).val % (2 * 3 ^ (q - 1)) then
        ((3 ^ q : ℕ) : ℂ) *
          (e3 (b + 2) (k * dlogFourThreeAdic b ((t0.val : ℕ) : ZMod T)) *
            charTwoThreePow b (-(r * ((t0.val : ℕ) : ZMod T))))
      else 0 := by
    intro t0
    let t0_z : ZMod T := ((t0.val : ℕ) : ZMod T)
    have ht0_z_val : t0_z.val = t0.val := by
      dsimp only [t0_z]
      have hlt : t0.val < T := by
        have h1 : M0 ≤ T := by rw [hT_eq]; exact Nat.le_mul_of_pos_right M0 (by positivity)
        exact lt_of_lt_of_le t0.val_lt h1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    let Δ0 : ℕ := (((2 : ZMod (3 ^ q)) ^ t0_z.val) *
      (3 * ((2 : ZMod (3 ^ q)) ^ t0_z.val) + 1)⁻¹).val
    let freq : ZMod (3 ^ q) := ((k.val * Δ0 : ℕ) : ZMod (3 ^ q)) - ((r.val : ℕ) : ZMod (3 ^ q))
    have hfactor : ∀ s : ZMod (3 ^ q),
        e3 (b + 2) (k * dlogFourThreeAdic b (t0_z + ((s.val * M0 : ℕ) : ZMod T))) *
          charTwoThreePow b (-(r * (t0_z + ((s.val * M0 : ℕ) : ZMod T)))) =
        (e3 (b + 2) (k * dlogFourThreeAdic b t0_z) * charTwoThreePow b (-(r * t0_z))) *
          e3 q (s * freq) := by
      intro s
      have hlin := dlogFourThreeAdic_linear_shift_w14 b m hm_le hm_b t0_z s.val
      dsimp only at hlin
      rw [show M0 = 2 * 3 ^ m from rfl, hlin]
      rw [mul_add k, e3_add, mul_add r, neg_add, charTwoThreePow_add_w14]
      have he3_part : e3 (b + 2) (k * ((s.val * Δ0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2)))) =
          e3 q (s * ((k.val * Δ0 : ℕ) : ZMod (3 ^ q))) := by
        have hc1 : k * ((s.val * Δ0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
            (((s.val * (k.val * Δ0)) * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        have hc2 : s * ((k.val * Δ0 : ℕ) : ZMod (3 ^ q)) =
            ((s.val * (k.val * Δ0) : ℕ) : ZMod (3 ^ q)) := by
          push_cast; rw [ZMod.natCast_zmod_val s]
        rw [hc1, hc2, e3_natCast, e3_natCast]
        congr 1
        have h3p : 3 ^ (b + 2) = 3 ^ q * 3 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
        have h3pC : ((3 ^ (b + 2) : ℕ) : ℂ) = ((3 ^ q : ℕ) : ℂ) * ((3 ^ (m + 1) : ℕ) : ℂ) := by
          exact_mod_cast h3p
        have hne : ((3 ^ (m + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [h3pC]; push_cast; field_simp [hne]
      have hch_part : charTwoThreePow b (-(r * ((s.val * (2 * 3 ^ m) : ℕ) : ZMod T))) =
          e3 q (-(s * ((r.val : ℕ) : ZMod (3 ^ q)))) := by
        rw [charTwoThreePow_neg_w14, e3_neg_w14]
        congr 1
        have hc1 : r * ((s.val * (2 * 3 ^ m) : ℕ) : ZMod T) =
            ((s.val * r.val * (2 * 3 ^ m) : ℕ) : ZMod T) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        have hc2 : s * ((r.val : ℕ) : ZMod (3 ^ q)) = ((s.val * r.val : ℕ) : ZMod (3 ^ q)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc1, hc2, charTwoThreePow_natCast_w14, e3_natCast]
        congr 1
        have hT2 : 2 * 3 ^ (b + 1) = 3 ^ q * (2 * 3 ^ m) := by
          rw [mul_left_comm, ← pow_add]; congr 2; omega
        have hT2C : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) = ((3 ^ q : ℕ) : ℂ) * ((2 * 3 ^ m : ℕ) : ℂ) := by
          exact_mod_cast hT2
        have hne : ((2 * 3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [hT2C]; push_cast; field_simp [hne]
      rw [he3_part, hch_part]
      have hcomb : e3 q (s * ((k.val * Δ0 : ℕ) : ZMod (3 ^ q))) * e3 q (-(s * ((r.val : ℕ) : ZMod (3 ^ q)))) =
          e3 q (s * freq) := by
        rw [← e3_add]; congr 1; dsimp only [freq]; ring
      calc (e3 (b + 2) (k * dlogFourThreeAdic b t0_z) * e3 q (s * ((k.val * Δ0 : ℕ) : ZMod (3 ^ q)))) *
            (charTwoThreePow b (-(r * t0_z)) * e3 q (-(s * ((r.val : ℕ) : ZMod (3 ^ q)))))
          = (e3 (b + 2) (k * dlogFourThreeAdic b t0_z) * charTwoThreePow b (-(r * t0_z))) *
            (e3 q (s * ((k.val * Δ0 : ℕ) : ZMod (3 ^ q))) * e3 q (-(s * ((r.val : ℕ) : ZMod (3 ^ q))))) := by ring
        _ = _ := by rw [hcomb]
    change ∑ s : ZMod (3 ^ q),
        e3 (b + 2) (k * dlogFourThreeAdic b (t0_z + ((s.val * M0 : ℕ) : ZMod T))) *
          charTwoThreePow b (-(r * (t0_z + ((s.val * M0 : ℕ) : ZMod T)))) = _
    simp_rw [hfactor, ← Finset.mul_sum, sum_e3_eq_w14]
    -- Show freq = 0 ↔ t0.val % (2 * 3^(q-1)) = (stationaryDlog2 b k r).val % (2 * 3^(q-1))!
    have hfreq_iff : freq = 0 ↔
        t0.val % (2 * 3 ^ (q - 1)) = (stationaryDlog2 b k r).val % (2 * 3 ^ (q - 1)) := by
      have hq_succ : q = (q - 1) + 1 := by omega
      have h3q_dvd : 3 ^ q ∣ 3 ^ (b + 2) := Nat.pow_dvd_pow 3 (by omega)
      have hspec := stationaryPt3_spec_w14 b k r hk hr
      let kq : ZMod (3 ^ q) := ((k.val : ℕ) : ZMod (3 ^ q))
      let rq : ZMod (3 ^ q) := ((r.val : ℕ) : ZMod (3 ^ q))
      let y0 : ZMod (3 ^ q) := (2 : ZMod (3 ^ q)) ^ t0.val
      let ystar_q : ZMod (3 ^ q) := (((stationaryPt3 b k r).val : ℕ) : ZMod (3 ^ q))
      have h3dvd_q : 3 ∣ 3 ^ q := by rw [hq_succ, pow_succ']; exact dvd_mul_right 3 _
      have hA_unit : (3 * y0 + 1) * (3 * y0 + 1)⁻¹ = 1 := by
        have hA_mod3 : (3 * y0 + 1).val % 3 ≠ 0 := by
          have hc : 3 * y0 + 1 = ((3 * 2 ^ t0.val + 1 : ℕ) : ZMod (3 ^ q)) := by
            dsimp only [y0]; push_cast; rfl
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd_q, Nat.mul_add_mod]; decide
        have hcop3 : Nat.Coprime (3 * y0 + 1).val 3 := by
          rw [Nat.coprime_comm]
          exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
            (fun hdvd => hA_mod3 (Nat.mod_eq_zero_of_dvd hdvd))
        have hu : IsUnit (3 * y0 + 1) :=
          (ZMod.isUnit_iff_coprime _ (3 ^ q)).mpr (hcop3.pow_right q) |> fun h => by
            rwa [ZMod.natCast_zmod_val] at h
        exact ZMod.mul_inv_of_unit _ hu
      have hkm3r_unit : (kq - 3 * rq) * (kq - 3 * rq)⁻¹ = 1 := by
        have hmod3 : (kq - 3 * rq).val % 3 = k.val % 3 := by
          have hadd : (kq - 3 * rq) + 3 * rq = kq := sub_add_cancel _ _
          have hc : (kq - 3 * rq) + 3 * rq = (((kq - 3 * rq).val + 3 * rq.val : ℕ) : ZMod (3 ^ q)) := by
            push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          have hv := congrArg (fun x : ZMod (3 ^ q) => x.val % 3) (hc.symm.trans hadd)
          have hkq_m : kq.val % 3 = k.val % 3 := by
            dsimp only [kq]; rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd_q]
          rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd_q, Nat.add_mul_mod_self_left, hkq_m] at hv
          exact hv
        have hcop3 : Nat.Coprime (kq - 3 * rq).val 3 := by
          rw [Nat.coprime_comm]
          exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
            (fun hdvd => hk (by rw [← hmod3]; exact Nat.mod_eq_zero_of_dvd hdvd))
        have hu : IsUnit (kq - 3 * rq) :=
          (ZMod.isUnit_iff_coprime _ (3 ^ q)).mpr (hcop3.pow_right q) |> fun h => by
            rwa [ZMod.natCast_zmod_val] at h
        exact ZMod.mul_inv_of_unit _ hu
      -- Reduce (k - 3r) * y* = r and 2^{t*} = y* from ZMod (3^(b+2)) to ZMod (3^q)!
      have hcast_hom : ∀ x : ZMod (3 ^ (b + 2)),
          ZMod.castHom h3q_dvd (ZMod (3 ^ q)) x = ((x.val : ℕ) : ZMod (3 ^ q)) := fun x => by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast (ZMod.castHom h3q_dvd (ZMod (3 ^ q))) x.val
      have hstar_q : (kq - 3 * rq) * ystar_q = rq := by
        have h1 := congrArg (ZMod.castHom h3q_dvd (ZMod (3 ^ q))) hspec.1
        simp only [map_mul, map_sub, map_ofNat, map_natCast] at h1
        rw [hcast_hom k, hcast_hom (stationaryPt3 b k r)] at h1
        exact h1
      have h2star_q : (2 : ZMod (3 ^ q)) ^ (stationaryDlog2 b k r).val = ystar_q := by
        have h1 := congrArg (ZMod.castHom h3q_dvd (ZMod (3 ^ q))) hspec.2.2
        simp only [map_pow, map_ofNat] at h1
        rw [hcast_hom (stationaryPt3 b k r)] at h1
        exact h1
      -- freq = 0 ↔ y0 = ystar_q
      have hfreq_y : freq = 0 ↔ y0 = ystar_q := by
        have hΔ0_eq : ((Δ0 : ℕ) : ZMod (3 ^ q)) = y0 * (3 * y0 + 1)⁻¹ := by
          dsimp only [Δ0, y0]; rw [ht0_z_val, ZMod.natCast_zmod_val]
        have hfreq_eq : freq = kq * (y0 * (3 * y0 + 1)⁻¹) - rq := by
          dsimp only [freq, kq, rq]; rw [Nat.cast_mul, hΔ0_eq]
        rw [hfreq_eq, sub_eq_zero]
        constructor
        · intro h
          have hmul : (kq - 3 * rq) * y0 = rq := by
            have h1 := congrArg (· * (3 * y0 + 1)) h
            have hlhs : kq * (y0 * (3 * y0 + 1)⁻¹) * (3 * y0 + 1) = kq * y0 := by
              calc kq * (y0 * (3 * y0 + 1)⁻¹) * (3 * y0 + 1)
                  = kq * y0 * ((3 * y0 + 1) * (3 * y0 + 1)⁻¹) := by ring
                _ = kq * y0 := by rw [hA_unit, mul_one]
            rw [hlhs] at h1; linear_combination h1
          have hdiff : (kq - 3 * rq) * (y0 - ystar_q) = 0 := by linear_combination hmul - hstar_q
          have h0 := congrArg ((kq - 3 * rq)⁻¹ * ·) hdiff
          rw [mul_zero, ← mul_assoc, mul_comm (kq - 3 * rq)⁻¹, hkm3r_unit, one_mul] at h0
          exact sub_eq_zero.mp h0
        · intro hy
          rw [hy]
          have hky : kq * ystar_q = rq * (3 * ystar_q + 1) := by linear_combination hstar_q
          calc kq * (ystar_q * (3 * ystar_q + 1)⁻¹)
              = (kq * ystar_q) * (3 * ystar_q + 1)⁻¹ := by ring
            _ = rq * ((3 * ystar_q + 1) * (3 * ystar_q + 1)⁻¹) := by rw [hky]; ring
            _ = rq := by rw [← hy, hA_unit, mul_one]
      -- y0 = ystar_q ↔ t0.val % (2 * 3^(q-1)) = t*.val % (2 * 3^(q-1))
      rw [hfreq_y, ← h2star_q]
      have h2ord : (2 : ZMod (3 ^ q)) ^ (2 * 3 ^ (q - 1)) = 1 := by
        have := two_pow_two_mul_three_pow_w14 (q - 1); rwa [← hq_succ] at this
      have h2_red : ∀ n : ℕ, (2 : ZMod (3 ^ q)) ^ n = (2 : ZMod (3 ^ q)) ^ (n % (2 * 3 ^ (q - 1))) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n (2 * 3 ^ (q - 1))]
        rw [pow_add (2 : ZMod (3 ^ q)), pow_mul (2 : ZMod (3 ^ q)), h2ord, one_pow, one_mul]
      have hinj_q : ∀ (a c : ℕ), a < 2 * 3 ^ (q - 1) → c < 2 * 3 ^ (q - 1) →
          (2 : ZMod (3 ^ q)) ^ a = (2 : ZMod (3 ^ q)) ^ c → a = c := by
        intro a c ha hc heq
        have heq' : (2 : ZMod (3 ^ ((q - 1) + 1))) ^ ((a : ZMod (2 * 3 ^ (q - 1))).val) =
            (2 : ZMod (3 ^ ((q - 1) + 1))) ^ ((c : ZMod (2 * 3 ^ (q - 1))).val) := by
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]
          have hcast : ∀ n : ℕ, ((2 : ZMod (3 ^ ((q - 1) + 1))) ^ n).val = 2 ^ n % 3 ^ ((q - 1) + 1) := fun n => by
            have h1 : (2 : ZMod (3 ^ ((q - 1) + 1))) ^ n = ((2 ^ n : ℕ) : ZMod (3 ^ ((q - 1) + 1))) := by
              push_cast; rfl
            rw [h1, ZMod.val_natCast]
          apply ZMod.val_injective
          rw [hcast a, hcast c, ← hq_succ]
          have hv := congrArg ZMod.val heq
          have h1 : (2 : ZMod (3 ^ q)) ^ a = ((2 ^ a : ℕ) : ZMod (3 ^ q)) := by push_cast; rfl
          have h2 : (2 : ZMod (3 ^ q)) ^ c = ((2 ^ c : ℕ) : ZMod (3 ^ q)) := by push_cast; rfl
          rwa [h1, h2, ZMod.val_natCast, ZMod.val_natCast] at hv
        have hinj := two_pow_three_adic_injective_w14 (q - 1) heq'
        have hv := congrArg ZMod.val hinj
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at hv
      constructor
      · intro h
        dsimp only [y0] at h
        rw [h2_red t0.val, h2_red (stationaryDlog2 b k r).val] at h
        exact hinj_q _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) h
      · intro h
        dsimp only [y0]
        rw [h2_red t0.val, h2_red (stationaryDlog2 b k r).val, h]
    by_cases hcond : t0.val % (2 * 3 ^ (q - 1)) = (stationaryDlog2 b k r).val % (2 * 3 ^ (q - 1))
    · have hf0 : freq = 0 := hfreq_iff.mpr hcond
      simp only [hcond, hf0, ↓reduceIte]; ring
    · have hfne : freq ≠ 0 := fun h => hcond (hfreq_iff.mp h)
      simp only [hcond, hfne, ↓reduceIte, mul_zero]
  unfold jacobiHadamardKernel
  change (((T : ℕ) : ℂ)⁻¹) * ∑ t : ZMod T, _ = _
  rw [hsplit_sum]
  simp_rw [hinner]
  rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  rw [hT_eq]; push_cast
  have hM0ne : (M0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [M0]; positivity)
  have h3qne : (3 : ℂ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
  have hM0C : (M0 : ℂ) = 2 * (3 : ℂ) ^ m := by dsimp only [M0]; push_cast; rfl
  rw [hM0C] at hM0ne ⊢
  field_simp [hM0ne, h3qne]

-- Exact 3-term cubic/quadratic Gauss identity for odd b = 2*m' + 1

private theorem dlogFourThreeAdic_odd_b_three_terms_w14 (m' : ℕ)
    (k : ZMod (3 ^ (2 * m' + 3))) (r : ZMod (2 * 3 ^ (2 * m' + 2)))
    (hk : k.val % 3 ≠ 0) (hr : r.val % 3 ≠ 0) (c : ℕ) (hc : c < 3) :
    let b := 2 * m' + 1
    let tstar := stationaryDlog2 b k r
    let step : ZMod (2 * 3 ^ (b + 1)) := ((c * (2 * 3 ^ m') : ℕ) : ZMod (2 * 3 ^ (b + 1)))
    let qval : ℕ :=
      if m' = 0 then (if c = 1 then r.val % 3 else 0)
      else (if c = 0 then 0 else (2 * r.val) % 3)
    k * (dlogFourThreeAdic b (tstar + step) - dlogFourThreeAdic b tstar) =
      ((r.val * c * 3 ^ (m' + 1) + qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3))) := by
  intro b tstar step qval
  have hspec := stationaryPt3_spec_w14 b k r hk hr
  -- Show k * u(t* + step) = k * u(t*) + target via four_pow_zmod_inj_w14!
  suffices heq : k * dlogFourThreeAdic b (tstar + step) =
      k * dlogFourThreeAdic b tstar +
        ((r.val * c * 3 ^ (m' + 1) + qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3))) by
    linear_combination heq
  apply four_pow_zmod_inj_w14 (2 * m' + 3)
  have h4_mul : ∀ u : ZMod (3 ^ (2 * m' + 3)),
      (4 : ZMod (3 ^ (2 * m' + 4))) ^ (k * u).val =
        ((4 : ZMod (3 ^ (2 * m' + 4))) ^ u.val) ^ k.val := by
    intro u
    have hc1 : k * u = ((k.val * u.val : ℕ) : ZMod (3 ^ (2 * m' + 3))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc1, four_pow_zmod_natCast_w14, mul_comm k.val u.val, pow_mul]
  rw [four_pow_zmod_add_w14, h4_mul, h4_mul, four_pow_zmod_natCast_w14,
    four_pow_dlogFourThreeAdic_w14, four_pow_dlogFourThreeAdic_w14]
  -- Lift 2^{t*} = y* and (k - 3r) y* = r from ZMod (3^(2m'+3)) to 3 * (...) in ZMod (3^(2m'+4))!
  let ystar : ZMod (3 ^ (2 * m' + 4)) := (((stationaryPt3 b k r).val : ℕ) : ZMod (3 ^ (2 * m' + 4)))
  have h3_2tstar : (3 : ZMod (3 ^ (2 * m' + 4))) * (2 : ZMod (3 ^ (2 * m' + 4))) ^ tstar.val =
      3 * ystar := by
    have hv := congrArg ZMod.val hspec.2.2
    have hc1 : (2 : ZMod (3 ^ (2 * m' + 3))) ^ tstar.val =
        ((2 ^ tstar.val : ℕ) : ZMod (3 ^ (2 * m' + 3))) := by push_cast; rfl
    rw [hc1, ZMod.val_natCast] at hv
    have h3p : 3 ^ (2 * m' + 4) = 3 * 3 ^ (2 * m' + 3) := pow_succ' 3 (2 * m' + 3)
    have h3mod : (3 * 2 ^ tstar.val) % 3 ^ (2 * m' + 4) =
        (3 * (stationaryPt3 b k r).val) % 3 ^ (2 * m' + 4) := by
      rw [h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hv,
        Nat.mod_eq_of_lt (stationaryPt3 b k r).val_lt]
    have hcast : ((3 * 2 ^ tstar.val : ℕ) : ZMod (3 ^ (2 * m' + 4))) =
        ((3 * (stationaryPt3 b k r).val : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
      apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h3mod
    dsimp only [ystar]; push_cast at hcast ⊢; exact hcast
  have h3ky : (3 : ZMod (3 ^ (2 * m' + 4))) * (k.val : ZMod (3 ^ (2 * m' + 4))) * ystar =
      3 * (r.val : ZMod (3 ^ (2 * m' + 4))) * (3 * ystar + 1) := by
    have hky_mod : k * stationaryPt3 b k r =
        ((r.val : ℕ) : ZMod (3 ^ (2 * m' + 3))) * (3 * stationaryPt3 b k r + 1) := by
      linear_combination hspec.1
    have hv := congrArg ZMod.val hky_mod
    have hc1 : k * stationaryPt3 b k r =
        ((k.val * (stationaryPt3 b k r).val : ℕ) : ZMod (3 ^ (2 * m' + 3))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hc2 : ((r.val : ℕ) : ZMod (3 ^ (2 * m' + 3))) * (3 * stationaryPt3 b k r + 1) =
        ((r.val * (3 * (stationaryPt3 b k r).val + 1) : ℕ) : ZMod (3 ^ (2 * m' + 3))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast] at hv
    have h3p : 3 ^ (2 * m' + 4) = 3 * 3 ^ (2 * m' + 3) := pow_succ' 3 (2 * m' + 3)
    have h3mod : (3 * (k.val * (stationaryPt3 b k r).val)) % 3 ^ (2 * m' + 4) =
        (3 * (r.val * (3 * (stationaryPt3 b k r).val + 1))) % 3 ^ (2 * m' + 4) := by
      rw [h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hv]
    have hcast : ((3 * (k.val * (stationaryPt3 b k r).val) : ℕ) : ZMod (3 ^ (2 * m' + 4))) =
        ((3 * (r.val * (3 * (stationaryPt3 b k r).val + 1)) : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
      apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h3mod
    dsimp only [ystar]; push_cast at hcast ⊢; linear_combination hcast
  -- Expand 4^{3^m'} = 1 + 3^{m'+1} * w with w % 3 = 1
  obtain ⟨w, hw, hwmod⟩ := four_pow_three_pow_lte_w14 m'
  let α : ZMod (3 ^ (2 * m' + 4)) := ((3 ^ (m' + 1) * w : ℕ) : ZMod (3 ^ (2 * m' + 4)))
  have h4m' : (4 : ZMod (3 ^ (2 * m' + 4))) ^ (3 ^ m') = 1 + α := by
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (2 * m' + 4)))) hw
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc; exact hc
  let C2 : ℕ := if c = 2 then 1 else 0
  have h2step : (3 : ZMod (3 ^ (2 * m' + 4))) * (2 : ZMod (3 ^ (2 * m' + 4))) ^ (tstar + step).val =
      3 * ystar * (1 + (c : ZMod (3 ^ (2 * m' + 4))) * α + (C2 : ZMod (3 ^ (2 * m' + 4))) * α ^ 2) := by
    rw [three_mul_two_pow_zmod_add_w14]
    have hstep_2 : (3 : ZMod (3 ^ (2 * m' + 4))) *
        ((2 : ZMod (3 ^ (2 * m' + 4))) ^ tstar.val * (2 : ZMod (3 ^ (2 * m' + 4))) ^ step.val) =
        (3 * (2 : ZMod (3 ^ (2 * m' + 4))) ^ tstar.val) *
          (2 : ZMod (3 ^ (2 * m' + 4))) ^ (c * (2 * 3 ^ m')) := by
      have h1 := three_mul_two_pow_zmod_natCast_w14 b (c * (2 * 3 ^ m'))
      calc (3 : ZMod (3 ^ (2 * m' + 4))) *
            ((2 : ZMod (3 ^ (2 * m' + 4))) ^ tstar.val * (2 : ZMod (3 ^ (2 * m' + 4))) ^ step.val)
          = (2 : ZMod (3 ^ (2 * m' + 4))) ^ tstar.val *
            (3 * (2 : ZMod (3 ^ (2 * m' + 4))) ^ step.val) := by ring
        _ = (2 : ZMod (3 ^ (2 * m' + 4))) ^ tstar.val *
            (3 * (2 : ZMod (3 ^ (2 * m' + 4))) ^ (c * (2 * 3 ^ m'))) := by
              dsimp only [step]; rw [h1]
        _ = _ := by ring
    rw [hstep_2, h3_2tstar]
    congr 1
    have h4c : (2 : ZMod (3 ^ (2 * m' + 4))) ^ (c * (2 * 3 ^ m')) = (1 + α) ^ c := by
      have h4eq : (2 : ZMod (3 ^ (2 * m' + 4))) ^ (2 * 3 ^ m') = (4 : ZMod (3 ^ (2 * m' + 4))) ^ (3 ^ m') := by
        rw [pow_mul]; norm_num
      rw [mul_comm c, pow_mul, h4eq, h4m']
    rw [h4c]
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc_cases with rfl | rfl | rfl
    · dsimp only [C2]; simp
    · dsimp only [C2]; simp
    · dsimp only [C2]; simp; ring
  rw [h2step, h3_2tstar]
  let A : ZMod (3 ^ (2 * m' + 4)) := 3 * ystar + 1
  let δ : ZMod (3 ^ (2 * m' + 4)) :=
    3 * ystar * ((c : ZMod (3 ^ (2 * m' + 4))) * α + (C2 : ZMod (3 ^ (2 * m' + 4))) * α ^ 2)
  have hLHS_eq : 3 * ystar * (1 + (c : ZMod (3 ^ (2 * m' + 4))) * α +
      (C2 : ZMod (3 ^ (2 * m' + 4))) * α ^ 2) + 1 = A + δ := by
    dsimp only [A, δ]; ring
  have h3α_sq0 : (3 * α) ^ 2 = 0 := by
    have hdvd : 3 ^ (2 * m' + 4) ∣ (3 * (3 ^ (m' + 1) * w)) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul]
      have hpow : 3 ^ 2 * 3 ^ ((m' + 1) * 2) = 3 ^ (2 * m' + 4) := by
        rw [← pow_add]; congr 1; omega
      have heq : 3 ^ 2 * (3 ^ ((m' + 1) * 2) * w ^ 2) = 3 ^ (2 * m' + 4) * w ^ 2 := by
        calc 3 ^ 2 * (3 ^ ((m' + 1) * 2) * w ^ 2)
            = (3 ^ 2 * 3 ^ ((m' + 1) * 2)) * w ^ 2 := by ring
          _ = 3 ^ (2 * m' + 4) * w ^ 2 := by rw [hpow]
      rw [heq]
      exact dvd_mul_right _ _
    obtain ⟨d, hd⟩ := hdvd
    have hcast : (3 * α) ^ 2 = ((3 ^ (2 * m' + 4) * d : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
      dsimp only [α]; rw [← hd]; push_cast; rfl
    rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hδ_sq0 : δ ^ 2 = 0 := by
    have hfac : δ ^ 2 = (ystar * ((c : ZMod (3 ^ (2 * m' + 4))) + (C2 : ZMod (3 ^ (2 * m' + 4))) * α)) ^ 2 *
        (3 * α) ^ 2 := by dsimp only [δ]; ring
    rw [hfac, h3α_sq0, mul_zero]
  have hk_pos : 1 ≤ k.val := by omega
  have hLHS_pow : (A + δ) ^ k.val =
      A ^ k.val * (1 + (r.val : ZMod (3 ^ (2 * m' + 4))) * (c : ZMod (3 ^ (2 * m' + 4))) * (3 * α) +
        (r.val : ZMod (3 ^ (2 * m' + 4))) * (C2 : ZMod (3 ^ (2 * m' + 4))) * (3 * α ^ 2)) := by
    have hkm1 : k.val = (k.val - 1) + 1 := by omega
    conv_lhs => rw [hkm1]
    rw [add_pow_sq_zero_w14 A δ hδ_sq0 (k.val - 1), ← hkm1]
    have hkδ : (k.val : ZMod (3 ^ (2 * m' + 4))) * δ =
        A * ((r.val : ZMod (3 ^ (2 * m' + 4))) * (c : ZMod (3 ^ (2 * m' + 4))) * (3 * α) +
          (r.val : ZMod (3 ^ (2 * m' + 4))) * (C2 : ZMod (3 ^ (2 * m' + 4))) * (3 * α ^ 2)) := by
      calc (k.val : ZMod (3 ^ (2 * m' + 4))) * δ
          = (3 * (k.val : ZMod (3 ^ (2 * m' + 4))) * ystar) *
            ((c : ZMod (3 ^ (2 * m' + 4))) * α + (C2 : ZMod (3 ^ (2 * m' + 4))) * α ^ 2) := by
              dsimp only [δ]; ring
        _ = (3 * (r.val : ZMod (3 ^ (2 * m' + 4))) * A) *
            ((c : ZMod (3 ^ (2 * m' + 4))) * α + (C2 : ZMod (3 ^ (2 * m' + 4))) * α ^ 2) := by
              rw [h3ky]
        _ = _ := by ring
    have hAk : A ^ (k.val - 1) * A = A ^ k.val := by
      rw [← pow_succ, ← hkm1]
    calc A ^ k.val + (k.val : ZMod (3 ^ (2 * m' + 4))) * A ^ (k.val - 1) * δ
        = A ^ k.val + A ^ (k.val - 1) * ((k.val : ZMod (3 ^ (2 * m' + 4))) * δ) := by ring
      _ = A ^ k.val + (A ^ (k.val - 1) * A) *
          ((r.val : ZMod (3 ^ (2 * m' + 4))) * (c : ZMod (3 ^ (2 * m' + 4))) * (3 * α) +
            (r.val : ZMod (3 ^ (2 * m' + 4))) * (C2 : ZMod (3 ^ (2 * m' + 4))) * (3 * α ^ 2)) := by
              rw [hkδ]; ring
      _ = _ := by rw [hAk]; ring
  rw [hLHS_eq, hLHS_pow]
  -- Now simplify RHS: A^k.val * 4^(r.val * c * 3^(m'+1) + qval * 3^(2m'+2))
  congr 1
  rw [pow_add (4 : ZMod (3 ^ (2 * m' + 4)))]
  have h4_mp1 : (4 : ZMod (3 ^ (2 * m' + 4))) ^ (3 ^ (m' + 1)) = 1 + (3 * α + 3 * α ^ 2 + α ^ 3) := by
    rw [pow_succ 3 m', pow_mul, h4m']; ring
  let β : ZMod (3 ^ (2 * m' + 4)) := 3 * α + 3 * α ^ 2 + α ^ 3
  have hβ_sq0 : β ^ 2 = 0 := by
    have hα_mul : 3 * α * α ^ 3 = 0 := by
      have hdvd : 3 ^ (2 * m' + 4) ∣ 3 * (3 ^ (m' + 1) * w) ^ 4 := by
        rw [mul_pow, ← pow_mul]
        have hpow : 3 * 3 ^ ((m' + 1) * 4) = 3 ^ (4 * m' + 5) := by rw [← pow_succ']; congr 1; omega
        have heq : 3 * (3 ^ ((m' + 1) * 4) * w ^ 4) = 3 ^ (4 * m' + 5) * w ^ 4 := by
          calc 3 * (3 ^ ((m' + 1) * 4) * w ^ 4) = (3 * 3 ^ ((m' + 1) * 4)) * w ^ 4 := by ring
            _ = 3 ^ (4 * m' + 5) * w ^ 4 := by rw [hpow]
        rw [heq]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
      obtain ⟨d, hd⟩ := hdvd
      have hcast : 3 * α * α ^ 3 = ((3 ^ (2 * m' + 4) * d : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
        dsimp only [α]; rw [← hd]; push_cast; ring
      rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have hα6 : α ^ 6 = 0 := by
      have hdvd : 3 ^ (2 * m' + 4) ∣ (3 ^ (m' + 1) * w) ^ 6 := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
      obtain ⟨d, hd⟩ := hdvd
      have hcast : α ^ 6 = ((3 ^ (2 * m' + 4) * d : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
        dsimp only [α]; rw [← hd]; push_cast; rfl
      rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    calc β ^ 2 = (1 + α) ^ 2 * (3 * α) ^ 2 + 2 * (1 + α) * (3 * α * α ^ 3) + α ^ 6 := by
            dsimp only [β]; ring
      _ = 0 := by rw [h3α_sq0, hα_mul, hα6]; ring
  have h4_rc : (4 : ZMod (3 ^ (2 * m' + 4))) ^ (r.val * c * 3 ^ (m' + 1)) =
      1 + ((r.val * c : ℕ) : ZMod (3 ^ (2 * m' + 4))) * β := by
    rw [mul_comm (r.val * c), pow_mul, h4_mp1, pow_one_add_sq_zero_w14 β hβ_sq0]
  have h4_qval : (4 : ZMod (3 ^ (2 * m' + 4))) ^ (qval * 3 ^ (2 * m' + 2)) =
      1 + ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
    have htop := four_pow_mul_three_pow_top_w14 (2 * m' + 1) qval
    rw [four_pow_zmod_natCast_w14] at htop; exact htop
  rw [h4_rc, h4_qval]
  -- Cross term β * 3^(2m'+3) = 0 since 3 ∣ β!
  have hβ_top0 : β * ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) = 0 := by
    have hdvd : 3 ^ (2 * m' + 4) ∣ 3 ^ (m' + 1) * 3 ^ (2 * m' + 3) := by
      rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
    obtain ⟨d, hd⟩ := hdvd
    have hα_top : α * ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) = 0 := by
      have hcast : α * ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) =
          ((3 ^ (2 * m' + 4) * (d * w * qval) : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
        dsimp only [α]
        have hnat : 3 ^ (m' + 1) * w * (qval * 3 ^ (2 * m' + 3)) = 3 ^ (2 * m' + 4) * (d * w * qval) := by
          calc 3 ^ (m' + 1) * w * (qval * 3 ^ (2 * m' + 3))
              = (3 ^ (m' + 1) * 3 ^ (2 * m' + 3)) * (w * qval) := by ring
            _ = (3 ^ (2 * m' + 4) * d) * (w * qval) := by rw [hd]
            _ = _ := by ring
        have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (2 * m' + 4)))) hnat
        push_cast at hc ⊢; exact hc
      rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    calc β * ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4)))
        = (3 + 3 * α + α ^ 2) * (α * ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4)))) := by
            dsimp only [β]; ring
      _ = 0 := by rw [hα_top, mul_zero]
  have hRHS_expand :
      (1 + ((r.val * c : ℕ) : ZMod (3 ^ (2 * m' + 4))) * β) *
        (1 + ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4)))) =
      1 + (r.val : ZMod (3 ^ (2 * m' + 4))) * (c : ZMod (3 ^ (2 * m' + 4))) * (3 * α) +
        ((r.val : ZMod (3 ^ (2 * m' + 4))) * (c : ZMod (3 ^ (2 * m' + 4))) * (3 * α ^ 2 + α ^ 3) +
          ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4)))) := by
    calc (1 + ((r.val * c : ℕ) : ZMod (3 ^ (2 * m' + 4))) * β) *
          (1 + ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))))
        = 1 + ((r.val * c : ℕ) : ZMod (3 ^ (2 * m' + 4))) * β +
          ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) +
          ((r.val * c : ℕ) : ZMod (3 ^ (2 * m' + 4))) *
            (β * ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4)))) := by ring
      _ = _ := by rw [hβ_top0, mul_zero, add_zero]; dsimp only [β]; push_cast; ring
  rw [hRHS_expand]
  congr 1
  -- Match the 3^(2m'+3) digit mod 3!
  have h3α2_top : (3 * α ^ 2 : ZMod (3 ^ (2 * m' + 4))) =
      ((3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
    have hnat : 3 * (3 ^ (m' + 1) * w) ^ 2 = 3 ^ (2 * m' + 3) * w ^ 2 := by
      rw [mul_pow, ← pow_mul]
      have hpow : 3 * 3 ^ ((m' + 1) * 2) = 3 ^ (2 * m' + 3) := by rw [← pow_succ']; congr 1; omega
      calc 3 * (3 ^ ((m' + 1) * 2) * w ^ 2) = (3 * 3 ^ ((m' + 1) * 2)) * w ^ 2 := by ring
        _ = 3 ^ (2 * m' + 3) * w ^ 2 := by rw [hpow]
    have hcast : 3 * α ^ 2 = ((3 ^ (2 * m' + 3) * w ^ 2 : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
      dsimp only [α]; rw [← hnat]; push_cast; rfl
    rw [hcast]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, mul_three_pow_mod_succ_w14 (2 * m' + 3) (w ^ 2)]
    have hw2 : w ^ 2 % 3 = 1 := by rw [sq, Nat.mul_mod, hwmod]
    rw [hw2, mul_one]
    have hlt : 3 ^ (2 * m' + 3) < 3 ^ (2 * m' + 4) := Nat.pow_lt_pow_right (by decide) (by omega)
    exact (Nat.mod_eq_of_lt hlt).symm
  have htop_eq_of_mod3 : ∀ a1 a2 : ℕ, a1 % 3 = a2 % 3 →
      ((a1 * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) =
      ((a2 * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
    intro a1 a2 hmod
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, mul_comm a1, mul_comm a2,
      mul_three_pow_mod_succ_w14 (2 * m' + 3), mul_three_pow_mod_succ_w14 (2 * m' + 3), hmod]
  by_cases hm0 : m' = 0
  · subst hm0
    have hα3_top : (α ^ 3 : ZMod (3 ^ 4)) = ((3 ^ 3 : ℕ) : ZMod (3 ^ 4)) := by
      have hcast : α ^ 3 = ((3 ^ 3 * w ^ 3 : ℕ) : ZMod (3 ^ 4)) := by
        dsimp only [α]; push_cast; ring
      rw [hcast]
      apply ZMod.val_injective
      rw [ZMod.val_natCast, ZMod.val_natCast, mul_three_pow_mod_succ_w14 3 (w ^ 3)]
      have hw3 : w ^ 3 % 3 = 1 := by rw [Nat.pow_mod, hwmod]
      rw [hw3, mul_one]; decide
    rw [h3α2_top, hα3_top]
    have h1 : (r.val : ZMod (3 ^ 4)) * (C2 : ZMod (3 ^ 4)) * ((3 ^ 3 : ℕ) : ZMod (3 ^ 4)) =
        (((r.val * C2) * 3 ^ 3 : ℕ) : ZMod (3 ^ 4)) := by push_cast; ring
    have h2 : (r.val : ZMod (3 ^ 4)) * (c : ZMod (3 ^ 4)) *
        (((3 ^ 3 : ℕ) : ZMod (3 ^ 4)) + ((3 ^ 3 : ℕ) : ZMod (3 ^ 4))) +
        ((qval * 3 ^ 3 : ℕ) : ZMod (3 ^ 4)) =
        (((2 * r.val * c + qval) * 3 ^ 3 : ℕ) : ZMod (3 ^ 4)) := by push_cast; ring
    rw [h1, h2]
    apply htop_eq_of_mod3
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc_cases with rfl | rfl | rfl <;> dsimp only [C2, qval] <;> simp <;> omega
  · have hα3_zero : α ^ 3 = 0 := by
      have hdvd : 3 ^ (2 * m' + 4) ∣ (3 ^ (m' + 1) * w) ^ 3 := by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 (by omega)) _
      obtain ⟨d, hd⟩ := hdvd
      have hcast : α ^ 3 = ((3 ^ (2 * m' + 4) * d : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by
        dsimp only [α]; rw [← hd]; push_cast; rfl
      rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [h3α2_top, hα3_zero, add_zero]
    have h1 : (r.val : ZMod (3 ^ (2 * m' + 4))) * (C2 : ZMod (3 ^ (2 * m' + 4))) *
        ((3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) =
        (((r.val * C2) * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by push_cast; ring
    have h2 : (r.val : ZMod (3 ^ (2 * m' + 4))) * (c : ZMod (3 ^ (2 * m' + 4))) *
        ((3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) +
        ((qval * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) =
        (((r.val * c + qval) * 3 ^ (2 * m' + 3) : ℕ) : ZMod (3 ^ (2 * m' + 4))) := by push_cast; ring
    rw [h1, h2]
    apply htop_eq_of_mod3
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases hc_cases with rfl | rfl | rfl <;> dsimp only [C2, qval] <;> simp [hm0] <;> omega

-- Exact cube-root-of-unity & Airy-Gauss / Quadratic-Gauss trig evaluations

private theorem e3_one_val_w14 :
    e3 1 (1 : ZMod (3 ^ 1)) = (-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∧
    e3 1 (2 : ZMod (3 ^ 1)) = (-(1 / 2 : ℝ) : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  have h1 : e3 1 (1 : ZMod (3 ^ 1)) = (-(1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    have hv : (1 : ZMod (3 ^ 1)).val = 1 := by decide
    rw [e3_eq_exp_ofReal, hv, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have harg : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 ^ 1 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by
      push_cast; ring
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    push_cast; ring
  have h2 : e3 1 (2 : ZMod (3 ^ 1)) = (e3 1 (1 : ZMod (3 ^ 1))) ^ 2 := by
    have h11 : (2 : ZMod (3 ^ 1)) = 1 + 1 := by decide
    rw [h11, e3_add, sq]
  refine ⟨h1, ?_⟩
  rw [h2, h1]
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.mul_im, mul_zero, add_zero, mul_one, sub_zero]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [sq, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.mul_re, mul_zero, add_zero, mul_one, sub_zero]
    ring

private theorem airy_gauss_sum_w14 (r : ZMod (2 * 3 ^ 2)) (hr : r.val % 3 ≠ 0) :
    (2 : ℂ) + e3 1 ((r.val % 3 : ℕ) : ZMod (3 ^ 1)) =
      ((Real.sqrt 3 : ℝ) : ℂ) * stationaryPhaseEps 1 r := by
  unfold stationaryPhaseEps
  simp only [show ¬(1 % 2 = 0) by decide, ↓reduceIte]
  have hcases : r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
  have he := e3_one_val_w14
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rcases hcases with h1 | h2
  · simp only [h1, ↓reduceIte, Nat.cast_one]
    rw [he.1, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, mul_zero, add_zero, sub_zero, mul_one]
      nlinarith
    · simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.im_ofNat, mul_zero, add_zero, zero_add, mul_one]
      ring
  · simp only [h2, show ¬(2 = 1) by decide, ↓reduceIte, Nat.cast_ofNat]
    rw [he.2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
        mul_zero, add_zero, sub_zero, mul_one]
      nlinarith
    · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.im_ofNat,
        mul_zero, add_zero, zero_add, mul_one]
      ring

private theorem quad_gauss_sum_w14 (m' : ℕ) (hm' : m' ≠ 0) (r : ZMod (2 * 3 ^ (2 * m' + 2)))
    (hr : r.val % 3 ≠ 0) :
    (1 : ℂ) + 2 * e3 1 (((2 * r.val) % 3 : ℕ) : ZMod (3 ^ 1)) =
      ((Real.sqrt 3 : ℝ) : ℂ) * stationaryPhaseEps (2 * m' + 1) r := by
  unfold stationaryPhaseEps
  have hodd : ¬((2 * m' + 1) % 2 = 0) := by omega
  have hne1 : ¬(2 * m' + 1 = 1) := by omega
  simp only [hodd, hne1, ↓reduceIte]
  have hcases : r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
  have he := e3_one_val_w14
  rcases hcases with h1 | h2
  · have h2r : (2 * r.val) % 3 = 2 := by omega
    simp only [h1, h2r, ↓reduceIte, Nat.cast_ofNat]
    rw [he.2]; push_cast; ring
  · have h2r : (2 * r.val) % 3 = 1 := by omega
    simp only [h2, h2r, show ¬(2 = 1) by decide, ↓reduceIte, Nat.cast_one]
    rw [he.1]; push_cast; ring

/-- **COMPLETE `3`-ADIC STATIONARY-PHASE AMPLITUDE & PHASE CLOSED FORM (`[JV1A]` + `[JX1B]`, ALL `b : ℕ`)**:
For **EVERY `b : ℕ`** (`N = b + 1 ≥ 1`), EVERY `k : ZMod (3^(b+2))` with `3 ∤ k`, and
EVERY `r : ZMod (2 · 3^(b+1))` with `3 ∤ r`:
1. `stationaryPt3 b k r` solves `(k - 3 r) · y* = r` in `ZMod (3^(b+2))` with `3 ∤ y*`, and
   `stationaryDlog2 b k r` is the unique solution to `2^{t*} = y*` in `ZMod (3^(b+2))`.
2. `‖stationaryPhaseEps b r‖ = 1` (exact unimodular Gauss/Airy phase factor).
3. **Exact Amplitude + Phase Closed Form across ALL THREE Regimes**:
   `jacobiHadamardKernel b k r = (stationaryPhaseEps b r / (2 * √(3^b))) * e3 (b + 2) (k * u_b(t*)) * charTwoThreePow b (-(r * t*))`,
   - Odd `N = b + 1` (`b = 2 m`, including `b = 0`): `stationaryPhaseEps (2 m) r = 1`,
   - Cubic Airy–Gauss exception `N = 2` (`b = 1`): `stationaryPhaseEps 1 r = exp(± i π / 6)`,
   - Even `N = b + 1 ≥ 4` (`b = 2 m' + 1, m' ≥ 1`): `stationaryPhaseEps (2 m' + 1) r = ∓ i`.
4. **Immediate Flat-Modulus Corollary**: `‖jacobiHadamardKernel b k r‖ ^ 2 = 1 / (4 · 3^b)`. -/
theorem complete_three_adic_stationary_phase_amplitude_and_phase_closed_form (b : ℕ)
    (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1)))
    (hk : k.val % 3 ≠ 0) (hr : r.val % 3 ≠ 0) :
    ((k - 3 * ((r.val : ℕ) : ZMod (3 ^ (b + 2)))) * stationaryPt3 b k r =
      ((r.val : ℕ) : ZMod (3 ^ (b + 2))) ∧
     (2 : ZMod (3 ^ (b + 2))) ^ (stationaryDlog2 b k r).val = stationaryPt3 b k r) ∧
    ‖stationaryPhaseEps b r‖ = 1 ∧
    jacobiHadamardKernel b k r =
      (stationaryPhaseEps b r / (2 * ((Real.sqrt ((3 ^ b : ℕ) : ℝ) : ℝ) : ℂ))) *
        (e3 (b + 2) (k * dlogFourThreeAdic b (stationaryDlog2 b k r)) *
          charTwoThreePow b (-(r * stationaryDlog2 b k r))) ∧
    ‖jacobiHadamardKernel b k r‖ ^ 2 = 1 / (4 * ((3 ^ b : ℕ) : ℝ)) := by
  have hspec := stationaryPt3_spec_w14 b k r hk hr
  have heps_norm : ‖stationaryPhaseEps b r‖ = 1 := by
    unfold stationaryPhaseEps
    split_ifs
    · exact norm_one
    · exact Complex.norm_exp_ofReal_mul_I _
    · exact Complex.norm_exp_ofReal_mul_I _
    · rw [norm_neg, Complex.norm_I]
    · exact Complex.norm_I
  let tstar := stationaryDlog2 b k r
  let phi : ℂ := e3 (b + 2) (k * dlogFourThreeAdic b tstar) * charTwoThreePow b (-(r * tstar))
  have hphi_norm : ‖phi‖ = 1 := by
    dsimp only [phi]
    rw [norm_mul, e3_eq_exp_ofReal, Complex.norm_exp_ofReal_mul_I,
      charTwoThreePow_eq_exp_ofReal_w14, Complex.norm_exp_ofReal_mul_I, mul_one]
  -- Helper: within any surviving coset, the summand is constant in s (so we can evaluate at any representative t)!
  have hcoset_eval : ∀ (m : ℕ) (hm_le : b ≤ 2 * m) (hm_b : m ≤ b)
      (t0 : ZMod (2 * 3 ^ m)) (t : ZMod (2 * 3 ^ (b + 1))),
      t0.val % (2 * 3 ^ (b + 1 - m - 1)) = tstar.val % (2 * 3 ^ (b + 1 - m - 1)) →
      t.val % (2 * 3 ^ m) = t0.val →
      e3 (b + 2) (k * dlogFourThreeAdic b ((t0.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))) *
        charTwoThreePow b (-(r * ((t0.val : ℕ) : ZMod (2 * 3 ^ (b + 1))))) =
      e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) := by
    intro m hm_le hm_b t0 t hsurv htmod
    let q := b + 1 - m
    have hq_pos : 1 ≤ q := by omega
    let M0 := 2 * 3 ^ m
    let T := 2 * 3 ^ (b + 1)
    let s : ℕ := t.val / M0
    have ht_eq : t = ((t0.val : ℕ) : ZMod T) + ((s * M0 : ℕ) : ZMod T) := by
      have hdiv := Nat.div_add_mod t.val M0
      rw [htmod] at hdiv
      have hc : t = ((t0.val + s * M0 : ℕ) : ZMod T) := by
        have hrec : t0.val + s * M0 = t.val := by dsimp only [s]; nlinarith [hdiv]
        rw [hrec, ZMod.natCast_zmod_val]
      rw [hc]; push_cast; rfl
    have hlin := dlogFourThreeAdic_linear_shift_w14 b m hm_le hm_b ((t0.val : ℕ) : ZMod T) s
    dsimp only at hlin
    rw [ht_eq, show M0 = 2 * 3 ^ m from rfl, hlin, mul_add k, e3_add, mul_add r, neg_add,
      charTwoThreePow_add_w14]
    -- The extra shift factor equals 1 because t0 satisfies the stationary congruence mod 3^q!
    have ht0_z_val : ((t0.val : ℕ) : ZMod T).val = t0.val := by
      have hM0_le : M0 ≤ T := by
        dsimp only [M0, T]; exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (by omega))
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le t0.val_lt hM0_le)]
    let Δ0 : ℕ := (((2 : ZMod (3 ^ q)) ^ ((t0.val : ℕ) : ZMod T).val) *
      (3 * ((2 : ZMod (3 ^ q)) ^ ((t0.val : ℕ) : ZMod T).val) + 1)⁻¹).val
    have hshift_one :
        e3 (b + 2) (k * ((s * Δ0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2)))) *
          charTwoThreePow b (-(r * ((s * (2 * 3 ^ m) : ℕ) : ZMod T))) = 1 := by
      have he3_part : e3 (b + 2) (k * ((s * Δ0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2)))) =
          e3 q (((s * (k.val * Δ0) : ℕ) : ZMod (3 ^ q))) := by
        have hc1 : k * ((s * Δ0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
            (((s * (k.val * Δ0)) * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [hc1, e3_natCast, e3_natCast]
        congr 1
        have h3p : 3 ^ (b + 2) = 3 ^ q * 3 ^ (m + 1) := by rw [← pow_add]; congr 1; omega
        have h3pC : ((3 ^ (b + 2) : ℕ) : ℂ) = ((3 ^ q : ℕ) : ℂ) * ((3 ^ (m + 1) : ℕ) : ℂ) := by
          exact_mod_cast h3p
        have hne : ((3 ^ (m + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [h3pC]; push_cast; field_simp [hne]
      have hch_part : charTwoThreePow b (-(r * ((s * (2 * 3 ^ m) : ℕ) : ZMod T))) =
          e3 q (-((s * r.val : ℕ) : ZMod (3 ^ q))) := by
        rw [charTwoThreePow_neg_w14, e3_neg_w14]
        congr 1
        have hc1 : r * ((s * (2 * 3 ^ m) : ℕ) : ZMod T) =
            ((s * r.val * (2 * 3 ^ m) : ℕ) : ZMod T) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        rw [hc1, charTwoThreePow_natCast_w14, e3_natCast]
        congr 1
        have hT2 : 2 * 3 ^ (b + 1) = 3 ^ q * (2 * 3 ^ m) := by
          rw [mul_left_comm, ← pow_add]; congr 2; omega
        have hT2C : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) = ((3 ^ q : ℕ) : ℂ) * ((2 * 3 ^ m : ℕ) : ℂ) := by
          exact_mod_cast hT2
        have hne : ((2 * 3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        rw [hT2C]; push_cast; field_simp [hne]
      rw [he3_part, hch_part, ← e3_add, e3_eq_one_iff_w14]
      -- Show ((k.val * Δ0 : ℕ) : ZMod (3^q)) = ((r.val : ℕ) : ZMod (3^q))!
      have hq_succ : q = (q - 1) + 1 := by omega
      have h3q_dvd : 3 ^ q ∣ 3 ^ (b + 2) := Nat.pow_dvd_pow 3 (by omega)
      have hcast_hom : ∀ x : ZMod (3 ^ (b + 2)),
          ZMod.castHom h3q_dvd (ZMod (3 ^ q)) x = ((x.val : ℕ) : ZMod (3 ^ q)) := fun x => by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        exact map_natCast (ZMod.castHom h3q_dvd (ZMod (3 ^ q))) x.val
      have hstar_q : (((k.val : ℕ) : ZMod (3 ^ q)) - 3 * ((r.val : ℕ) : ZMod (3 ^ q))) *
          (((stationaryPt3 b k r).val : ℕ) : ZMod (3 ^ q)) = ((r.val : ℕ) : ZMod (3 ^ q)) := by
        have h1 := congrArg (ZMod.castHom h3q_dvd (ZMod (3 ^ q))) hspec.1
        simp only [map_mul, map_sub, map_ofNat, map_natCast] at h1
        rw [hcast_hom k, hcast_hom (stationaryPt3 b k r)] at h1; exact h1
      have h2star_q : (2 : ZMod (3 ^ q)) ^ tstar.val = (((stationaryPt3 b k r).val : ℕ) : ZMod (3 ^ q)) := by
        have h1 := congrArg (ZMod.castHom h3q_dvd (ZMod (3 ^ q))) hspec.2.2
        simp only [map_pow, map_ofNat] at h1
        rw [hcast_hom (stationaryPt3 b k r)] at h1; exact h1
      have h2ord : (2 : ZMod (3 ^ q)) ^ (2 * 3 ^ (q - 1)) = 1 := by
        have := two_pow_two_mul_three_pow_w14 (q - 1); rwa [← hq_succ] at this
      have h2_eq : (2 : ZMod (3 ^ q)) ^ t0.val = (2 : ZMod (3 ^ q)) ^ tstar.val := by
        have hred : ∀ n : ℕ, (2 : ZMod (3 ^ q)) ^ n = (2 : ZMod (3 ^ q)) ^ (n % (2 * 3 ^ (q - 1))) := fun n => by
          conv_lhs => rw [← Nat.div_add_mod n (2 * 3 ^ (q - 1))]
          rw [pow_add (2 : ZMod (3 ^ q)), pow_mul (2 : ZMod (3 ^ q)), h2ord, one_pow, one_mul]
        rw [hred t0.val, hred tstar.val, hsurv]
      let yq : ZMod (3 ^ q) := (2 : ZMod (3 ^ q)) ^ t0.val
      have hA_unit : (3 * yq + 1) * (3 * yq + 1)⁻¹ = 1 := by
        have h3dvd_q : 3 ∣ 3 ^ q := by rw [hq_succ, pow_succ']; exact dvd_mul_right 3 _
        have hA_mod3 : (3 * yq + 1).val % 3 ≠ 0 := by
          have hc : 3 * yq + 1 = ((3 * 2 ^ t0.val + 1 : ℕ) : ZMod (3 ^ q)) := by
            dsimp only [yq]; push_cast; rfl
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd_q, Nat.mul_add_mod]; decide
        have hcop3 : Nat.Coprime (3 * yq + 1).val 3 := by
          rw [Nat.coprime_comm]
          exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr
            (fun hdvd => hA_mod3 (Nat.mod_eq_zero_of_dvd hdvd))
        have hu : IsUnit (3 * yq + 1) :=
          (ZMod.isUnit_iff_coprime _ (3 ^ q)).mpr (hcop3.pow_right q) |> fun h => by
            rwa [ZMod.natCast_zmod_val] at h
        exact ZMod.mul_inv_of_unit _ hu
      have hkd : ((k.val * Δ0 : ℕ) : ZMod (3 ^ q)) = ((r.val : ℕ) : ZMod (3 ^ q)) := by
        have hΔ0_eq : ((Δ0 : ℕ) : ZMod (3 ^ q)) = yq * (3 * yq + 1)⁻¹ := by
          dsimp only [Δ0, yq]; rw [ht0_z_val, ZMod.natCast_zmod_val]
        rw [Nat.cast_mul, hΔ0_eq]
        have hky : ((k.val : ℕ) : ZMod (3 ^ q)) * yq = ((r.val : ℕ) : ZMod (3 ^ q)) * (3 * yq + 1) := by
          dsimp only [yq]; rw [h2_eq, h2star_q]; linear_combination hstar_q
        calc ((k.val : ℕ) : ZMod (3 ^ q)) * (yq * (3 * yq + 1)⁻¹)
            = (((k.val : ℕ) : ZMod (3 ^ q)) * yq) * (3 * yq + 1)⁻¹ := by ring
          _ = ((r.val : ℕ) : ZMod (3 ^ q)) * ((3 * yq + 1) * (3 * yq + 1)⁻¹) := by rw [hky]; ring
          _ = ((r.val : ℕ) : ZMod (3 ^ q)) := by rw [hA_unit, mul_one]
      have hzero : ((s * (k.val * Δ0) : ℕ) : ZMod (3 ^ q)) = ((s * r.val : ℕ) : ZMod (3 ^ q)) := by
        rw [Nat.cast_mul, hkd, ← Nat.cast_mul]
      rw [hzero, add_neg_cancel]
    calc e3 (b + 2) (k * dlogFourThreeAdic b ((t0.val : ℕ) : ZMod T)) *
          charTwoThreePow b (-(r * ((t0.val : ℕ) : ZMod T)))
        = (e3 (b + 2) (k * dlogFourThreeAdic b ((t0.val : ℕ) : ZMod T)) *
            charTwoThreePow b (-(r * ((t0.val : ℕ) : ZMod T)))) * 1 := (mul_one _).symm
      _ = (e3 (b + 2) (k * dlogFourThreeAdic b ((t0.val : ℕ) : ZMod T)) *
            charTwoThreePow b (-(r * ((t0.val : ℕ) : ZMod T)))) *
          (e3 (b + 2) (k * ((s * Δ0 * 3 ^ (m + 1) : ℕ) : ZMod (3 ^ (b + 2)))) *
            charTwoThreePow b (-(r * ((s * (2 * 3 ^ m) : ℕ) : ZMod T)))) := by rw [hshift_one]
      _ = _ := by ring
  -- Main closed-form proof: case split on b even (b = 2m) vs b odd (b = 2m' + 1)!
  have hmain : jacobiHadamardKernel b k r =
      (stationaryPhaseEps b r / (2 * ((Real.sqrt ((3 ^ b : ℕ) : ℝ) : ℝ) : ℂ))) * phi := by
    by_cases hbeven : b % 2 = 0
    · -- CASE A: ALL EVEN b = 2 * m (odd N = b + 1 = 2m + 1, including b = 0!)
      obtain ⟨m, rfl⟩ : ∃ m, b = 2 * m := ⟨b / 2, by omega⟩
      have hred := jacobiHadamardKernel_coset_reduce_w14 (2 * m) m le_rfl (by omega) k r hk hr
      dsimp only at hred
      rw [show 2 * m + 1 - m - 1 = m by omega] at hred
      -- Exactly ONE t0 ∈ ZMod (2 * 3^m) satisfies t0.val % (2 * 3^m) = tstar.val % (2 * 3^m)!
      let t0_u : ZMod (2 * 3 ^ m) := ((tstar.val : ℕ) : ZMod (2 * 3 ^ m))
      have hfilt_eq :
          (Finset.univ : Finset (ZMod (2 * 3 ^ m))).filter
            (fun t0 => t0.val % (2 * 3 ^ m) = tstar.val % (2 * 3 ^ m)) = {t0_u} := by
        ext t0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [Nat.mod_eq_of_lt t0.val_lt]
        constructor
        · intro h; apply ZMod.val_injective; dsimp only [t0_u]; rw [ZMod.val_natCast]; exact h
        · rintro rfl; dsimp only [t0_u]; rw [ZMod.val_natCast]
      rw [hred, hfilt_eq, Finset.sum_singleton]
      have ht0_u_val : t0_u.val = tstar.val % (2 * 3 ^ m) := by dsimp only [t0_u]; rw [ZMod.val_natCast]
      have heval := hcoset_eval m le_rfl (by omega) t0_u tstar
        (by rw [show 2 * m + 1 - m - 1 = m by omega, Nat.mod_eq_of_lt t0_u.val_lt]; exact ht0_u_val)
        ht0_u_val.symm
      rw [heval]
      have heps1 : stationaryPhaseEps (2 * m) r = 1 := by
        unfold stationaryPhaseEps; simp only [Nat.mul_mod_right, ↓reduceIte]
      have hsqrt : Real.sqrt ((3 ^ (2 * m) : ℕ) : ℝ) = ((3 ^ m : ℕ) : ℝ) := by
        rw [show 3 ^ (2 * m) = (3 ^ m) ^ 2 by rw [← pow_mul, mul_comm]]
        push_cast; exact Real.sqrt_sq (by positivity)
      rw [heps1, hsqrt]
      congr 1; push_cast; ring
    · -- CASE B: ALL ODD b = 2 * m' + 1 (even N = b + 1 = 2 * (m' + 1): m' = 0 Airy-Gauss & m' ≥ 1 Quad-Gauss!)
      obtain ⟨m', rfl⟩ : ∃ m', b = 2 * m' + 1 := ⟨b / 2, by omega⟩
      have hred := jacobiHadamardKernel_coset_reduce_w14 (2 * m' + 1) (m' + 1) (by omega) (by omega) k r hk hr
      dsimp only at hred
      rw [show 2 * m' + 1 + 1 - (m' + 1) - 1 = m' by omega] at hred
      -- Exactly THREE surviving cosets t0_c = (tstar + c * (2 * 3^m')) mod (2 * 3^(m'+1)) for c ∈ {0, 1, 2}!
      let M0 : ℕ := 2 * 3 ^ (m' + 1)
      let T : ℕ := 2 * 3 ^ (2 * m' + 2)
      let t_c : Fin 3 → ZMod T := fun c => tstar + ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T)
      let t0_c : Fin 3 → ZMod M0 := fun c => (((t_c c).val : ℕ) : ZMod M0)
      have hM0_dvd : M0 ∣ T := by
        dsimp only [M0, T]; exact Nat.mul_dvd_mul_left 2 (Nat.pow_dvd_pow 3 (by omega))
      have h2m_dvd_M0 : 2 * 3 ^ m' ∣ M0 := by
        dsimp only [M0]; rw [pow_succ 3 m']; exact ⟨3, by ring⟩
      have h2m_dvd_T : 2 * 3 ^ m' ∣ T := dvd_trans h2m_dvd_M0 hM0_dvd
      have htc_mod_M0 : ∀ c : Fin 3, (t_c c).val % M0 = (tstar.val + c.val * (2 * 3 ^ m')) % M0 := by
        intro c
        have hc : t_c c = ((tstar.val + c.val * (2 * 3 ^ m') : ℕ) : ZMod T) := by
          dsimp only [t_c]; push_cast; rw [ZMod.natCast_zmod_val]
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hM0_dvd]
      have ht0c_val : ∀ c : Fin 3, (t0_c c).val = (t_c c).val % M0 := fun c => by
        dsimp only [t0_c]; rw [ZMod.val_natCast]
      have ht0c_surv : ∀ c : Fin 3, (t0_c c).val % (2 * 3 ^ m') = tstar.val % (2 * 3 ^ m') := by
        intro c
        rw [ht0c_val, htc_mod_M0, Nat.mod_mod_of_dvd _ h2m_dvd_M0, mul_comm c.val,
          Nat.add_mul_mod_self_left]
      have hsum_3 :
          ∑ t0 ∈ (Finset.univ : Finset (ZMod M0)).filter
              (fun t0 => t0.val % (2 * 3 ^ m') = tstar.val % (2 * 3 ^ m')),
            e3 (2 * m' + 3) (k * dlogFourThreeAdic (2 * m' + 1) ((t0.val : ℕ) : ZMod T)) *
              charTwoThreePow (2 * m' + 1) (-(r * ((t0.val : ℕ) : ZMod T))) =
          ∑ c : Fin 3,
            e3 (2 * m' + 3) (k * dlogFourThreeAdic (2 * m' + 1) (t_c c)) *
              charTwoThreePow (2 * m' + 1) (-(r * (t_c c))) := by
        refine (Finset.sum_nbij t0_c ?_ ?_ ?_ ?_).symm
        · intro c _
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0c_surv c⟩
        · intro c1 _ c2 _ hEq
          have hv := congrArg ZMod.val hEq
          rw [ht0c_val, ht0c_val, htc_mod_M0, htc_mod_M0] at hv
          have hM0_3 : M0 = 3 * (2 * 3 ^ m') := by dsimp only [M0]; rw [pow_succ' 3 m']; ring
          have hpos : 0 < 2 * 3 ^ m' := by positivity
          have hq_eq : (tstar.val + c1.val * (2 * 3 ^ m')) % M0 =
              (tstar.val + c2.val * (2 * 3 ^ m')) % M0 := hv
          -- Divide the difference by 2 * 3^m' mod 3!
          have hd : ∀ a : ℕ, (tstar.val + a * (2 * 3 ^ m')) % (3 * (2 * 3 ^ m')) =
              tstar.val % (2 * 3 ^ m') + ((tstar.val / (2 * 3 ^ m') + a) % 3) * (2 * 3 ^ m') := by
            intro a
            have hdiv := Nat.div_add_mod tstar.val (2 * 3 ^ m')
            have h1 : tstar.val + a * (2 * 3 ^ m') =
                tstar.val % (2 * 3 ^ m') + (tstar.val / (2 * 3 ^ m') + a) * (2 * 3 ^ m') := by
              nlinarith
            rw [h1]
            have hdiv3 := Nat.div_add_mod (tstar.val / (2 * 3 ^ m') + a) 3
            have h2 : tstar.val % (2 * 3 ^ m') + (tstar.val / (2 * 3 ^ m') + a) * (2 * 3 ^ m') =
                (tstar.val % (2 * 3 ^ m') + ((tstar.val / (2 * 3 ^ m') + a) % 3) * (2 * 3 ^ m')) +
                (3 * (2 * 3 ^ m')) * ((tstar.val / (2 * 3 ^ m') + a) / 3) := by nlinarith
            rw [h2, Nat.add_mul_mod_self_left]
            have hlt : tstar.val % (2 * 3 ^ m') + ((tstar.val / (2 * 3 ^ m') + a) % 3) * (2 * 3 ^ m') <
                3 * (2 * 3 ^ m') := by
              have hr1 := Nat.mod_lt tstar.val hpos
              have hr2 := Nat.mod_lt (tstar.val / (2 * 3 ^ m') + a) (by decide : 0 < 3)
              nlinarith
            exact Nat.mod_eq_of_lt hlt
          rw [hM0_3, hd c1.val, hd c2.val] at hq_eq
          have hm_eq : (tstar.val / (2 * 3 ^ m') + c1.val) % 3 = (tstar.val / (2 * 3 ^ m') + c2.val) % 3 := by
            have hmul : ((tstar.val / (2 * 3 ^ m') + c1.val) % 3) * (2 * 3 ^ m') =
                ((tstar.val / (2 * 3 ^ m') + c2.val) % 3) * (2 * 3 ^ m') := by omega
            exact Nat.eq_of_mul_eq_mul_right hpos hmul
          have hc1_lt := c1.isLt; have hc2_lt := c2.isLt
          exact Fin.ext (by omega)
        · intro t0 ht0
          have hsurv : t0.val % (2 * 3 ^ m') = tstar.val % (2 * 3 ^ m') :=
            (Finset.mem_filter.mp (Finset.mem_coe.mp ht0)).2
          have hpos : 0 < 2 * 3 ^ m' := by positivity
          have hM0_3 : M0 = 3 * (2 * 3 ^ m') := by dsimp only [M0]; rw [pow_succ' 3 m']; ring
          let q0 : ℕ := t0.val / (2 * 3 ^ m')
          let qs : ℕ := tstar.val / (2 * 3 ^ m')
          have hlt_M0 : t0.val < 3 * (2 * 3 ^ m') := by
            have := t0.val_lt; omega
          have hq0_lt : q0 < 3 := Nat.div_lt_of_lt_mul (by linarith)
          let c_nat : ℕ := (3 + q0 - qs % 3) % 3
          have hc_lt : c_nat < 3 := Nat.mod_lt _ (by decide)
          refine ⟨⟨c_nat, hc_lt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          apply ZMod.val_injective
          rw [ht0c_val, htc_mod_M0]
          have hdiv0 : t0.val = tstar.val % (2 * 3 ^ m') + q0 * (2 * 3 ^ m') := by
            have h1 := Nat.div_add_mod t0.val (2 * 3 ^ m')
            rw [hsurv] at h1; dsimp only [q0]; linarith
          have hdivs : tstar.val = tstar.val % (2 * 3 ^ m') + qs * (2 * 3 ^ m') := by
            have h1 := Nat.div_add_mod tstar.val (2 * 3 ^ m')
            dsimp only [qs]; linarith
          have hmod3_aux : ∀ a b : ℕ, a < 3 → b < 3 → (a + (3 + b - a) % 3) % 3 = b := by omega
          have hmod3 : (qs + c_nat) % 3 = q0 := by
            dsimp only [c_nat]
            rw [Nat.add_mod, Nat.mod_mod]
            exact hmod3_aux (qs % 3) q0 (Nat.mod_lt _ (by decide)) hq0_lt
          have hdiv3 := Nat.div_add_mod (qs + c_nat) 3
          have hsum_eq : tstar.val + c_nat * (2 * 3 ^ m') =
              t0.val + M0 * ((qs + c_nat) / 3) := by
            have : qs + c_nat = 3 * ((qs + c_nat) / 3) + q0 := by rw [← hmod3]; exact hdiv3.symm
            nlinarith
          change (tstar.val + c_nat * (2 * 3 ^ m')) % M0 = t0.val
          rw [hsum_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t0.val_lt]
        · intro c _
          exact (hcoset_eval (m' + 1) (by omega) (by omega) (t0_c c) (t_c c)
            (by rw [show 2 * m' + 1 + 1 - (m' + 1) - 1 = m' by omega]; exact ht0c_surv c)
            (ht0c_val c).symm).symm
      rw [hred, hsum_3]
      -- Pull out phi and apply dlogFourThreeAdic_odd_b_three_terms_w14 to each c ∈ Fin 3!
      have hterm_c : ∀ c : Fin 3,
          let qval : ℕ :=
            if m' = 0 then (if c.val = 1 then r.val % 3 else 0)
            else (if c.val = 0 then 0 else (2 * r.val) % 3)
          e3 (2 * m' + 3) (k * dlogFourThreeAdic (2 * m' + 1) (t_c c)) *
            charTwoThreePow (2 * m' + 1) (-(r * (t_c c))) =
          phi * e3 1 ((qval : ℕ) : ZMod (3 ^ 1)) := by
        intro c qval
        have h3t := dlogFourThreeAdic_odd_b_three_terms_w14 m' k r hk hr c.val c.isLt
        dsimp only at h3t
        have hku : k * dlogFourThreeAdic (2 * m' + 1) (t_c c) =
            k * dlogFourThreeAdic (2 * m' + 1) tstar +
              ((r.val * c.val * 3 ^ (m' + 1) + qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3))) := by
          dsimp only [t_c, qval]; linear_combination h3t
        rw [hku, e3_add]
        have hrt : -(r * t_c c) = -(r * tstar) + (-(r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T))) := by
          dsimp only [t_c]; ring
        rw [hrt, charTwoThreePow_add_w14]
        -- Cancel the r.val * c.val * 3^(m'+1) linear phase identically!
        have hcancel :
            e3 (2 * m' + 3) ((r.val * c.val * 3 ^ (m' + 1) + qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3))) *
              charTwoThreePow (2 * m' + 1) (-(r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T))) =
            e3 1 ((qval : ℕ) : ZMod (3 ^ 1)) := by
          rw [Nat.cast_add, e3_add]
          have hlin_canc :
              e3 (2 * m' + 3) ((r.val * c.val * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (2 * m' + 3))) *
                charTwoThreePow (2 * m' + 1) (-(r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T))) = 1 := by
            have hch_eq : charTwoThreePow (2 * m' + 1) (-(r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T))) =
                e3 (2 * m' + 3) (-((r.val * c.val * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (2 * m' + 3)))) := by
              rw [charTwoThreePow_neg_w14, e3_neg_w14]
              congr 1
              have hc1 : r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T) =
                  ((r.val * c.val * (2 * 3 ^ m') : ℕ) : ZMod T) := by
                push_cast; rw [ZMod.natCast_zmod_val]; ring
              rw [hc1, charTwoThreePow_natCast_w14, e3_natCast]
              congr 1
              have h3p1 : 3 ^ (2 * m' + 2) = 3 ^ (m' + 2) * 3 ^ m' := by rw [← pow_add]; congr 1; omega
              have h3p2 : 3 ^ (2 * m' + 3) = 3 ^ (m' + 2) * 3 ^ (m' + 1) := by rw [← pow_add]; congr 1; omega
              have h3p1C : ((2 * 3 ^ (2 * m' + 2) : ℕ) : ℂ) = 2 * ((3 ^ (m' + 2) : ℕ) : ℂ) * ((3 ^ m' : ℕ) : ℂ) := by
                have : 2 * 3 ^ (2 * m' + 2) = 2 * 3 ^ (m' + 2) * 3 ^ m' := by rw [h3p1]; ring
                exact_mod_cast this
              have h3p2C : ((3 ^ (2 * m' + 3) : ℕ) : ℂ) = ((3 ^ (m' + 2) : ℕ) : ℂ) * ((3 ^ (m' + 1) : ℕ) : ℂ) := by
                exact_mod_cast h3p2
              have hne1 : ((3 ^ m' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
              have hne2 : ((3 ^ (m' + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
              have hne3 : ((3 ^ (m' + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
              rw [h3p1C, h3p2C]; push_cast; field_simp [hne1, hne2, hne3]
            rw [hch_eq, ← e3_add, add_neg_cancel, e3_zero]
          have hq_eq : e3 (2 * m' + 3) ((qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3))) =
              e3 1 ((qval : ℕ) : ZMod (3 ^ 1)) := by
            rw [e3_natCast, e3_natCast]
            congr 1
            have h3p : 3 ^ (2 * m' + 3) = 3 * 3 ^ (2 * m' + 2) := pow_succ' 3 (2 * m' + 2)
            have hne : ((3 ^ (2 * m' + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
            rw [h3p]; push_cast; field_simp [hne]
          calc e3 (2 * m' + 3) ((r.val * c.val * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (2 * m' + 3))) *
                e3 (2 * m' + 3) ((qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3))) *
                charTwoThreePow (2 * m' + 1) (-(r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T)))
              = (e3 (2 * m' + 3) ((r.val * c.val * 3 ^ (m' + 1) : ℕ) : ZMod (3 ^ (2 * m' + 3))) *
                  charTwoThreePow (2 * m' + 1) (-(r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T)))) *
                e3 (2 * m' + 3) ((qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3))) := by ring
            _ = e3 1 ((qval : ℕ) : ZMod (3 ^ 1)) := by rw [hlin_canc, one_mul, hq_eq]
        calc (e3 (2 * m' + 3) (k * dlogFourThreeAdic (2 * m' + 1) tstar) *
              e3 (2 * m' + 3) ((r.val * c.val * 3 ^ (m' + 1) + qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3)))) *
            (charTwoThreePow (2 * m' + 1) (-(r * tstar)) *
              charTwoThreePow (2 * m' + 1) (-(r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T))))
            = phi * (e3 (2 * m' + 3) ((r.val * c.val * 3 ^ (m' + 1) + qval * 3 ^ (2 * m' + 2) : ℕ) : ZMod (3 ^ (2 * m' + 3))) *
              charTwoThreePow (2 * m' + 1) (-(r * ((c.val * (2 * 3 ^ m') : ℕ) : ZMod T)))) := by
                dsimp only [phi]; ring
          _ = phi * e3 1 ((qval : ℕ) : ZMod (3 ^ 1)) := by rw [hcancel]
      simp_rw [hterm_c, ← Finset.mul_sum, Fin.sum_univ_three]
      have hgauss_sum :
          (e3 1 (((if m' = 0 then (if (0 : Fin 3).val = 1 then r.val % 3 else 0)
              else (if (0 : Fin 3).val = 0 then 0 else (2 * r.val) % 3)) : ℕ) : ZMod (3 ^ 1)) +
            e3 1 (((if m' = 0 then (if (1 : Fin 3).val = 1 then r.val % 3 else 0)
              else (if (1 : Fin 3).val = 0 then 0 else (2 * r.val) % 3)) : ℕ) : ZMod (3 ^ 1)) +
            e3 1 (((if m' = 0 then (if (2 : Fin 3).val = 1 then r.val % 3 else 0)
              else (if (2 : Fin 3).val = 0 then 0 else (2 * r.val) % 3)) : ℕ) : ZMod (3 ^ 1))) =
          ((Real.sqrt 3 : ℝ) : ℂ) * stationaryPhaseEps (2 * m' + 1) r := by
        by_cases hm0 : m' = 0
        · subst hm0
          simp only [↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
            show ¬(0 = 1) by decide, show ¬(2 = 1) by decide, Nat.cast_zero, e3_zero]
          have h1 : (1 : ℂ) + e3 1 ((r.val % 3 : ℕ) : ZMod (3 ^ 1)) + 1 =
              2 + e3 1 ((r.val % 3 : ℕ) : ZMod (3 ^ 1)) := by ring
          rw [h1]
          exact airy_gauss_sum_w14 r hr
        · simp only [hm0, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
            show ¬(1 = 0) by decide, show ¬(2 = 0) by decide, Nat.cast_zero, e3_zero]
          have h1 : (1 : ℂ) + e3 1 (((2 * r.val) % 3 : ℕ) : ZMod (3 ^ 1)) +
              e3 1 (((2 * r.val) % 3 : ℕ) : ZMod (3 ^ 1)) =
              1 + 2 * e3 1 (((2 * r.val) % 3 : ℕ) : ZMod (3 ^ 1)) := by ring
          rw [h1]
          exact quad_gauss_sum_w14 m' hm0 r hr
      rw [hgauss_sum]
      have hsqrt_odd : Real.sqrt ((3 ^ (2 * m' + 1) : ℕ) : ℝ) = ((3 ^ m' : ℕ) : ℝ) * Real.sqrt 3 := by
        rw [show 3 ^ (2 * m' + 1) = (3 ^ m') ^ 2 * 3 by rw [← pow_mul, mul_comm, pow_succ]]
        push_cast
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [hsqrt_odd]
      have hsq3_ne : ((Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
      have h3m_ne : ((3 ^ m' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hsq3_sq : ((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have h3p : ((3 ^ (m' + 1) : ℕ) : ℂ) = ((3 ^ m' : ℕ) : ℂ) * 3 := by
        rw [pow_succ]; push_cast; ring
      calc (((2 * 3 ^ (m' + 1) : ℕ) : ℂ)⁻¹) * (phi * (((Real.sqrt 3 : ℝ) : ℂ) * stationaryPhaseEps (2 * m' + 1) r))
          = ((((Real.sqrt 3 : ℝ) : ℂ) * stationaryPhaseEps (2 * m' + 1) r) /
              (2 * ((3 ^ m' : ℕ) : ℂ) * (((Real.sqrt 3 : ℝ) : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ)))) * phi := by
            rw [Nat.cast_mul, h3p, ← hsq3_sq]; push_cast; ring
        _ = (stationaryPhaseEps (2 * m' + 1) r / (2 * (((3 ^ m' : ℕ) : ℝ) * Real.sqrt 3 : ℝ))) * phi := by
            push_cast; field_simp [hsq3_ne, h3m_ne]
  have hnorm_sq : ‖jacobiHadamardKernel b k r‖ ^ 2 = 1 / (4 * ((3 ^ b : ℕ) : ℝ)) := by
    rw [hmain, norm_mul, norm_div, heps_norm, hphi_norm, mul_one,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  exact ⟨⟨hspec.1, hspec.2.2⟩, heps_norm, hmain, hnorm_sq⟩

-- ============================================================================
-- §2. `[JW1B]` EXACT `2`-STEP FIXED-`v_1` JACOBI–HADAMARD SEMIGROUP
-- ============================================================================

/-- Product form of the `2`-step fixed-`v_1` pure-shell Jacobi–Hadamard semigroup entry
`P_b^{(v_1)}(k_2, r_1) = ∑_{3 ∤ j} (J_{b+1}(k_2, j_0) w(j_0) + J_{b+1}(k_2, j_1) w(j_1)) J_b(j, r_1)`. -/
noncomputable def twoStepSemigroupProd (v1 b : ℕ) (k2 : ZMod (3 ^ (b + 3)))
    (r1 : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun j => j.val % 3 ≠ 0),
    let j0 : ZMod (2 * 3 ^ (b + 2)) := ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))
    let j1 : ZMod (2 * 3 ^ (b + 2)) := j0 + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))
    (jacobiHadamardKernel (b + 1) k2 j0 *
        charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j0)) +
      jacobiHadamardKernel (b + 1) k2 j1 *
        charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j1))) *
      jacobiHadamardKernel b j r1

/-- Direct `1`-sum form of the `2`-step fixed-`v_1` Jacobi–Hadamard semigroup entry
`P_b^{(v_1)}(k_2, r_1) = (2 · 3^(b+1))⁻¹ ∑_t e_{3^(b+3)}(k_2 u_{b+1}(2 u_b(t) - v_1)) e_{2·3^(b+1)}(-(r_1 t))`. -/
noncomputable def twoStepSemigroupDirect (v1 b : ℕ) (k2 : ZMod (3 ^ (b + 3)))
    (r1 : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  (((2 * 3 ^ (b + 1) : ℕ) : ℂ)⁻¹) *
    ∑ t : ZMod (2 * 3 ^ (b + 1)),
      e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1)
          (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))) *
        charTwoThreePow b (-(r1 * t))

private theorem dlogFourThreeAdic_shift_top_w14 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    dlogFourThreeAdic b (t + ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
      dlogFourThreeAdic b t + (((2 ^ t.val % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
  have hlin := dlogFourThreeAdic_linear_shift_w14 b b (by omega) le_rfl t 1
  dsimp only at hlin
  rw [one_mul, one_mul, show b + 1 - b = 1 by omega] at hlin
  rw [hlin]
  congr 1
  have hΔ : (((2 : ZMod (3 ^ 1)) ^ t.val * (3 * (2 : ZMod (3 ^ 1)) ^ t.val + 1)⁻¹).val) =
      2 ^ t.val % 3 := by
    have h3zero : (3 : ZMod (3 ^ 1)) = 0 := by decide
    have h1inv : (1 : ZMod (3 ^ 1))⁻¹ = 1 := by
      have h := zmod_three_pow_mul_inv_of_mod3_ne_zero_w14 0 1 (by decide)
      rwa [one_mul] at h
    rw [h3zero, zero_mul, zero_add, h1inv, mul_one]
    have hc : (2 : ZMod (3 ^ 1)) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ 1)) := by push_cast; rfl
    rw [hc, ZMod.val_natCast, pow_one]
  rw [hΔ]

private theorem e3_top_mul_charTwoThreePow_top_eq_one_iff_w14 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (c : ℕ) :
    e3 (b + 2) (k * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) *
      charTwoThreePow b (-(r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))) = 1 ↔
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
  have h2 : charTwoThreePow b (-(r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))) =
      e3 1 (-((r.val : ℕ) : ZMod (3 ^ 1))) := by
    rw [charTwoThreePow_neg_w14, e3_neg_w14]
    congr 1
    have hc : r * ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) =
        ((r.val * (2 * 3 ^ b) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, charTwoThreePow_natCast_w14, e3_natCast]
    congr 1; push_cast
    have h3p : (3 : ℂ) ^ (b + 1) = 3 * (3 : ℂ) ^ b := by rw [pow_succ']
    have hne : (3 : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h3p]; field_simp [hne]
  rw [h1, h2, ← e3_add, e3_eq_one_iff_w14]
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

private theorem jacobiHadamardKernel_zero_of_k_mod3_w14 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (hk : k.val % 3 = 0) (hr : r.val % 3 ≠ 0) :
    jacobiHadamardKernel b k r = 0 := by
  let step : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  have hpar_step : ∀ t : ZMod (2 * 3 ^ (b + 1)), (t + step).val % 2 = t.val % 2 := by
    intro t
    have hc : t + step = ((t.val + 2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      dsimp only [step]; push_cast; rw [ZMod.natCast_zmod_val]
    have h2dvd : 2 ∣ 2 * 3 ^ (b + 1) := dvd_mul_right 2 _
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mul_mod_self_left]
  have hkill : ∀ par : ℕ,
      ∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = par % 2),
        e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) = 0 := by
    intro par
    let ω : ℂ := e3 (b + 2) (k * (((2 ^ (par % 2) % 3) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) *
      charTwoThreePow b (-(r * step))
    have hω_ne : ω ≠ 1 := by
      intro h1
      have hm := (e3_top_mul_charTwoThreePow_top_eq_one_iff_w14 b k r (2 ^ (par % 2) % 3)).mp h1
      rw [Nat.mul_mod, hk, zero_mul, Nat.zero_mod] at hm; exact hr hm.symm
    have hrot : ω * ∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = par % 2),
          e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) =
        ∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = par % 2),
          e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun t => t + step) ?_ ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_step, (Finset.mem_filter.mp ht).2]⟩
      · intro t1 _ t2 _ h; exact add_right_cancel h
      · intro t ht
        have htm := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
        refine ⟨t - step, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          sub_add_cancel t step⟩
        have h1 := hpar_step (t - step); rw [sub_add_cancel] at h1; linarith
      · intro t ht
        have htm : t.val % 2 = par % 2 := (Finset.mem_filter.mp ht).2
        have h2m : 2 ^ t.val % 3 = 2 ^ (par % 2) % 3 := by
          rw [two_pow_mod_three_w14, two_pow_mod_three_w14, Nat.mod_mod, htm]
        dsimp only [ω]
        rw [dlogFourThreeAdic_shift_top_w14, h2m, mul_add k, e3_add, mul_add r, neg_add,
          charTwoThreePow_add_w14]; ring
    have hfac : (ω - 1) * ∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = par % 2),
        e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) = 0 := by
      linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  unfold jacobiHadamardKernel
  have hsplit : ∑ t : ZMod (2 * 3 ^ (b + 1)), e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) =
      (∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = 0),
        e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) +
      (∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = 1),
        e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) := by
    rw [← Finset.sum_union]
    · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      have := Nat.mod_lt t.val (by decide : 0 < 2); omega
    · rw [Finset.disjoint_filter]; intro t _ h0 h1; omega
  rw [hsplit]
  have h0 := hkill 0; have h1 := hkill 1
  simp only [Nat.zero_mod, Nat.one_mod] at h0 h1
  rw [h0, h1, add_zero, mul_zero]

private theorem sum_zmod_two_mul_three_pow_split_w14 (b : ℕ) (F : ZMod (2 * 3 ^ (b + 1)) → ℂ) :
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
      refine ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrv]; omega⟩), ?_⟩
      dsimp only; rw [hrv, Nat.add_sub_cancel, ZMod.natCast_zmod_val]
    · intro r hr
      have hge : M ≤ r.val := Nat.le_of_not_lt (Finset.mem_filter.mp hr).2
      have hlt : r.val - M < M := by have := r.val_lt; omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← Nat.cast_add, Nat.sub_add_cancel hge, ZMod.natCast_zmod_val]
  have hsplit : ∑ r : ZMod (2 * M), F r =
      (∑ r ∈ Finset.univ.filter (fun r : ZMod (2 * M) => r.val < M), F r) +
      (∑ r ∈ Finset.univ.filter (fun r : ZMod (2 * M) => ¬ r.val < M), F r) := by
    rw [← Finset.sum_union]
    · congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact em _
    · rw [Finset.disjoint_filter]; intro r _ h1 h2; exact h2 h1
  rw [hsplit, h1, h2, ← Finset.sum_add_distrib]

private theorem twoStepSemigroupProd_eq_direct_w14 (v1 b : ℕ) (k2 : ZMod (3 ^ (b + 3)))
    (r1 : ZMod (2 * 3 ^ (b + 1))) (hr1 : r1.val % 3 ≠ 0) :
    twoStepSemigroupProd v1 b k2 r1 = twoStepSemigroupDirect v1 b k2 r1 := by
  unfold twoStepSemigroupProd
  -- Extend filtered sum over 3 ∤ j to full sum over j : ZMod (3^(b+2)) via zero leakage of J_b(j, r1)!
  have hfull :
      ∑ j ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun j => j.val % 3 ≠ 0),
        (jacobiHadamardKernel (b + 1) k2 ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) *
            charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))) +
          jacobiHadamardKernel (b + 1) k2 (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))) *
            charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2))))))) *
          jacobiHadamardKernel b j r1 =
      ∑ j : ZMod (3 ^ (b + 2)),
        (jacobiHadamardKernel (b + 1) k2 ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) *
            charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))) +
          jacobiHadamardKernel (b + 1) k2 (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))) *
            charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2))))))) *
          jacobiHadamardKernel b j r1 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    have hj0 : j.val % 3 = 0 := by
      by_contra hne; exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    rw [jacobiHadamardKernel_zero_of_k_mod3_w14 b j r1 hj0 hr1, mul_zero]
  dsimp only
  rw [hfull]
  -- Expand J_b(j, r1) and swap ∑_j and ∑_t!
  unfold jacobiHadamardKernel
  have hswap :
      ∑ j : ZMod (3 ^ (b + 2)),
        ((((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹ *
            ∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
              charTwoThreePow (b + 1) (-(((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) * t2))) *
            charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))) +
          (((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹ *
            ∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
              charTwoThreePow (b + 1) (-((((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))) * t2))) *
            charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2))))))) *
          (((2 * 3 ^ (b + 1) : ℕ) : ℂ)⁻¹ *
            ∑ t : ZMod (2 * 3 ^ (b + 1)), e3 (b + 2) (j * dlogFourThreeAdic b t) *
              charTwoThreePow b (-(r1 * t))) =
      (((2 * 3 ^ (b + 1) : ℕ) : ℂ)⁻¹) *
        ∑ t : ZMod (2 * 3 ^ (b + 1)),
          charTwoThreePow b (-(r1 * t)) *
          ((((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹) *
            ∑ r2 : ZMod (2 * 3 ^ (b + 2)),
              (∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
                charTwoThreePow (b + 1) (-(r2 * t2))) *
              charTwoThreePow (b + 1) (r2 * (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2)))))) := by
    -- Rewrite e3 (b+2) (j * u) as charTwoThreePow (b+1) (r2 * (2 * u)) for both r2 = j0 and r2 = j0 + 3^(b+2)!
    have he3_lift : ∀ (j : ZMod (3 ^ (b + 2))) (u : ZMod (3 ^ (b + 2))),
        e3 (b + 2) (j * u) = charTwoThreePow (b + 1) (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) * (2 * ((u.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))) ∧
        e3 (b + 2) (j * u) = charTwoThreePow (b + 1) ((((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))) * (2 * ((u.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))) := by
      intro j u
      have h1 : e3 (b + 2) (j * u) = charTwoThreePow (b + 1) (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) * (2 * ((u.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))) := by
        have hc1 : j * u = ((j.val * u.val : ℕ) : ZMod (3 ^ (b + 2))) := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        have hc2 : ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) * (2 * ((u.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))) =
            ((2 * (j.val * u.val) : ℕ) : ZMod (2 * 3 ^ (b + 2))) := by push_cast; ring
        rw [hc1, hc2, e3_natCast, charTwoThreePow_natCast_w14]
        congr 1; push_cast
        have hne : ((3 ^ (b + 2) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        field_simp [hne]
      refine ⟨h1, ?_⟩
      rw [h1, add_mul, charTwoThreePow_add_w14]
      have hzero : ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2))) * (2 * ((u.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))) = 0 := by
        have hc : ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2))) * (2 * ((u.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))) =
            ((2 * 3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2))) * ((u.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) := by
          push_cast; ring
        rw [hc, ZMod.natCast_self, zero_mul]
      rw [hzero, charTwoThreePow_zero_w14, mul_one]
    have hlhs : ∀ j : ZMod (3 ^ (b + 2)),
        ((((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹ *
            ∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
              charTwoThreePow (b + 1) (-(((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) * t2))) *
            charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))) +
          (((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹ *
            ∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
              charTwoThreePow (b + 1) (-((((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))) * t2))) *
            charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2))))))) *
          (((2 * 3 ^ (b + 1) : ℕ) : ℂ)⁻¹ *
            ∑ t : ZMod (2 * 3 ^ (b + 1)), e3 (b + 2) (j * dlogFourThreeAdic b t) *
              charTwoThreePow b (-(r1 * t))) =
        (((2 * 3 ^ (b + 1) : ℕ) : ℂ)⁻¹) *
          ∑ t : ZMod (2 * 3 ^ (b + 1)),
            charTwoThreePow b (-(r1 * t)) *
            ((((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹) *
              ((∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
                  charTwoThreePow (b + 1) (-(((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) * t2))) *
                charTwoThreePow (b + 1) (((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) * (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))) +
              (∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
                  charTwoThreePow (b + 1) (-((((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))) * t2))) *
                charTwoThreePow (b + 1) ((((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))) * (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))))) := by
      intro j
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      have hju := he3_lift j (dlogFourThreeAdic b t)
      let j0 : ZMod (2 * 3 ^ (b + 2)) := ((j.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))
      let j1 : ZMod (2 * 3 ^ (b + 2)) := j0 + ((3 ^ (b + 2) : ℕ) : ZMod (2 * 3 ^ (b + 2)))
      have hch0 : charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j0)) *
          e3 (b + 2) (j * dlogFourThreeAdic b t) =
          charTwoThreePow (b + 1) (j0 * (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))) := by
        rw [hju.1, ← charTwoThreePow_add_w14]; congr 1; ring
      have hch1 : charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j1)) *
          e3 (b + 2) (j * dlogFourThreeAdic b t) =
          charTwoThreePow (b + 1) (j1 * (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))) := by
        rw [hju.2, ← charTwoThreePow_add_w14]; congr 1; ring
      change ((((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹ * _) * charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j0)) +
          (((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹ * _) * charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j1))) *
          (e3 (b + 2) (j * dlogFourThreeAdic b t) * charTwoThreePow b (-(r1 * t))) = _
      calc ((((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹ * _) * charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j0)) +
            (((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹ * _) * charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j1))) *
            (e3 (b + 2) (j * dlogFourThreeAdic b t) * charTwoThreePow b (-(r1 * t)))
          = charTwoThreePow b (-(r1 * t)) * ((((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹) *
            ((∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
                charTwoThreePow (b + 1) (-(j0 * t2))) *
              (charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j0)) * e3 (b + 2) (j * dlogFourThreeAdic b t)) +
            (∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
                charTwoThreePow (b + 1) (-(j1 * t2))) *
              (charTwoThreePow (b + 1) (-((v1 : ZMod (2 * 3 ^ (b + 2))) * j1)) * e3 (b + 2) (j * dlogFourThreeAdic b t)))) := by
            ring
        _ = _ := by rw [hch0, hch1]
    simp_rw [hlhs, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 2
    exact (sum_zmod_two_mul_three_pow_split_w14 (b + 1) (fun r2 =>
      (∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
        charTwoThreePow (b + 1) (-(r2 * t2))) *
      charTwoThreePow (b + 1) (r2 * (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))))).symm
  rw [hswap]
  unfold twoStepSemigroupDirect
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  -- Finite Fourier inversion on ZMod (2 * 3^(b+2))!
  let target : ZMod (2 * 3 ^ (b + 2)) :=
    2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2)))
  have hinv :
      (((2 * 3 ^ (b + 2) : ℕ) : ℂ)⁻¹) *
        ∑ r2 : ZMod (2 * 3 ^ (b + 2)),
          (∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
            charTwoThreePow (b + 1) (-(r2 * t2))) *
          charTwoThreePow (b + 1) (r2 * target) =
      e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) target) := by
    have h1 :
        ∑ r2 : ZMod (2 * 3 ^ (b + 2)),
          (∑ t2 : ZMod (2 * 3 ^ (b + 2)), e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
            charTwoThreePow (b + 1) (-(r2 * t2))) *
          charTwoThreePow (b + 1) (r2 * target) =
        ∑ t2 : ZMod (2 * 3 ^ (b + 2)),
          e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
            ∑ r2 : ZMod (2 * 3 ^ (b + 2)), charTwoThreePow (b + 1) ((target - t2) * r2) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r2 _ => ?_
      rw [mul_assoc, ← charTwoThreePow_add_w14]; congr 2; ring
    rw [h1]
    have h2 : ∀ t2 : ZMod (2 * 3 ^ (b + 2)),
        e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) t2) *
          ∑ r2 : ZMod (2 * 3 ^ (b + 2)), charTwoThreePow (b + 1) ((target - t2) * r2) =
        if t2 = target then ((2 * 3 ^ (b + 2) : ℕ) : ℂ) * e3 (b + 3) (k2 * dlogFourThreeAdic (b + 1) target)
        else 0 := by
      intro t2
      rw [sum_charTwoThreePow_eq_w14]
      by_cases h : t2 = target
      · subst h; simp only [sub_self, ↓reduceIte]; ring
      · have hne : target - t2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        simp only [h, hne, ↓reduceIte, mul_zero]
    simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hne := two_mul_three_pow_ne_zero_C_w14 (b + 1)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  rw [hinv, mul_comm]

private theorem inv2ModThreePow_cast_pred_w14 (m : ℕ) :
    ((inv2ModThreePow (m + 1)).val : ZMod (3 ^ m)) = inv2ModThreePow m := by
  have h1 : (2 : ZMod (3 ^ m)) * ((inv2ModThreePow (m + 1)).val : ZMod (3 ^ m)) = 1 := by
    have hdvd : 3 ^ m ∣ 3 ^ (m + 1) := Nat.pow_dvd_pow 3 (by omega)
    have hmul := congrArg (ZMod.castHom hdvd (ZMod (3 ^ m))) (two_mul_inv2ModThreePow (m + 1))
    have hcast : ZMod.castHom hdvd (ZMod (3 ^ m)) (inv2ModThreePow (m + 1)) =
        ((inv2ModThreePow (m + 1)).val : ZMod (3 ^ m)) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (inv2ModThreePow (m + 1))]
      exact map_natCast _ _
    simp only [map_mul, map_ofNat, map_one, hcast] at hmul; exact hmul
  calc ((inv2ModThreePow (m + 1)).val : ZMod (3 ^ m))
      = 1 * ((inv2ModThreePow (m + 1)).val : ZMod (3 ^ m)) := (one_mul _).symm
    _ = (inv2ModThreePow m * 2) * ((inv2ModThreePow (m + 1)).val : ZMod (3 ^ m)) := by
          rw [mul_comm (inv2ModThreePow m), two_mul_inv2ModThreePow]
    _ = inv2ModThreePow m * ((2 : ZMod (3 ^ m)) * ((inv2ModThreePow (m + 1)).val : ZMod (3 ^ m))) := by ring
    _ = inv2ModThreePow m := by rw [h1, mul_one]

private theorem inv2ModThreePow_val_mod3_w14 (m : ℕ) :
    (inv2ModThreePow (m + 1)).val % 3 = 2 := by
  have hmul := two_mul_inv2ModThreePow (m + 1)
  have hc : (2 : ZMod (3 ^ (m + 1))) * inv2ModThreePow (m + 1) =
      ((2 * (inv2ModThreePow (m + 1)).val : ℕ) : ZMod (3 ^ (m + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  have h1val : (1 : ZMod (3 ^ (m + 1))).val = 1 := by
    have : Fact (1 < 3 ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (by decide)⟩
    exact ZMod.val_one (3 ^ (m + 1))
  have hv := congrArg (fun x : ZMod (3 ^ (m + 1)) => x.val % 3) (hc.symm.trans hmul)
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  rw [ZMod.val_natCast, h1val, Nat.mod_mod_of_dvd _ h3dvd] at hv
  omega

private theorem twoStep_four_pow_lift_w14 (v1 b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    let u2 := dlogFourThreeAdic (b + 1)
      (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))
    (4 : ZMod (3 ^ (b + 4))) ^ u2.val =
      (1 + 3 * (inv2ModThreePow (b + 4)) ^ v1) +
        9 * (inv2ModThreePow (b + 4)) ^ v1 * (2 : ZMod (3 ^ (b + 4))) ^ t.val := by
  intro u2
  let t2 : ZMod (2 * 3 ^ (b + 2)) :=
    2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2)))
  have h4u2 : (4 : ZMod (3 ^ (b + 4))) ^ u2.val = 3 * (2 : ZMod (3 ^ (b + 4))) ^ t2.val + 1 :=
    four_pow_dlogFourThreeAdic_w14 (b + 1) t2
  rw [h4u2]
  -- Show 2^{t2.val} = (3 * 2^{t.val} + 1) * (inv2ModThreePow (b+3))^v1 in ZMod (3^(b+3))!
  have h2t2 : (2 : ZMod (3 ^ (b + 3))) ^ t2.val =
      (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) * (inv2ModThreePow (b + 3)) ^ v1 := by
    have hmul2 : (2 : ZMod (3 ^ (b + 3))) ^ t2.val * (2 : ZMod (3 ^ (b + 3))) ^ v1 =
        3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1 := by
      have hv1_eq : (2 : ZMod (3 ^ (b + 3))) ^ v1 =
          (2 : ZMod (3 ^ (b + 3))) ^ ((v1 : ZMod (2 * 3 ^ (b + 2))).val) := by
        rw [ZMod.val_natCast]
        conv_lhs => rw [← Nat.div_add_mod v1 (2 * 3 ^ (b + 2))]
        rw [pow_add (2 : ZMod (3 ^ (b + 3))), pow_mul (2 : ZMod (3 ^ (b + 3))),
          two_pow_two_mul_three_pow_w14 (b + 2), one_pow, one_mul]
      rw [hv1_eq, ← two_pow_mod_three_pow_add_w14 (b + 2) t2 (v1 : ZMod (2 * 3 ^ (b + 2)))]
      have hadd : t2 + (v1 : ZMod (2 * 3 ^ (b + 2))) =
          ((2 * (dlogFourThreeAdic b t).val : ℕ) : ZMod (2 * 3 ^ (b + 2))) := by
        dsimp only [t2]; push_cast; ring
      rw [hadd, ZMod.val_natCast]
      have hlt : 2 * (dlogFourThreeAdic b t).val < 2 * 3 ^ (b + 2) := by
        have := (dlogFourThreeAdic b t).val_lt; omega
      rw [Nat.mod_eq_of_lt hlt, pow_mul, show (2 : ZMod (3 ^ (b + 3))) ^ 2 = 4 by norm_num]
      exact four_pow_dlogFourThreeAdic_w14 b t
    have hinv_cancel : (2 : ZMod (3 ^ (b + 3))) ^ v1 * (inv2ModThreePow (b + 3)) ^ v1 = 1 := by
      rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
    calc (2 : ZMod (3 ^ (b + 3))) ^ t2.val
        = (2 : ZMod (3 ^ (b + 3))) ^ t2.val * ((2 : ZMod (3 ^ (b + 3))) ^ v1 * (inv2ModThreePow (b + 3)) ^ v1) := by
          rw [hinv_cancel, mul_one]
      _ = ((2 : ZMod (3 ^ (b + 3))) ^ t2.val * (2 : ZMod (3 ^ (b + 3))) ^ v1) * (inv2ModThreePow (b + 3)) ^ v1 := by ring
      _ = (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) * (inv2ModThreePow (b + 3)) ^ v1 := by rw [hmul2]
  -- Lift from ZMod (3^(b+3)) to 3 * (...) in ZMod (3^(b+4))!
  let iv : ℕ := (inv2ModThreePow (b + 4)).val
  rw [← inv2ModThreePow_cast_pred_w14 (b + 3)] at h2t2
  have hv := congrArg ZMod.val h2t2
  have hc1 : (2 : ZMod (3 ^ (b + 3))) ^ t2.val = ((2 ^ t2.val : ℕ) : ZMod (3 ^ (b + 3))) := by push_cast; rfl
  have hc2 : (3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) * ((iv : ℕ) : ZMod (3 ^ (b + 3))) ^ v1 =
      (((3 * 2 ^ t.val + 1) * iv ^ v1 : ℕ) : ZMod (3 ^ (b + 3))) := by
    push_cast; rfl
  change ((2 : ZMod (3 ^ (b + 3))) ^ t2.val).val =
      ((3 * (2 : ZMod (3 ^ (b + 3))) ^ t.val + 1) * ((iv : ℕ) : ZMod (3 ^ (b + 3))) ^ v1).val at hv
  rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast] at hv
  have h3p : 3 ^ (b + 4) = 3 * 3 ^ (b + 3) := pow_succ' 3 (b + 3)
  have h3mod : (3 * 2 ^ t2.val) % 3 ^ (b + 4) = (3 * ((3 * 2 ^ t.val + 1) * iv ^ v1)) % 3 ^ (b + 4) := by
    rw [h3p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hv]
  have h3cast : ((3 * 2 ^ t2.val : ℕ) : ZMod (3 ^ (b + 4))) =
      ((3 * ((3 * 2 ^ t.val + 1) * iv ^ v1) : ℕ) : ZMod (3 ^ (b + 4))) := by
    apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h3mod
  have h3eq : (3 : ZMod (3 ^ (b + 4))) * (2 : ZMod (3 ^ (b + 4))) ^ t2.val =
      3 * ((3 * (2 : ZMod (3 ^ (b + 4))) ^ t.val + 1) * (inv2ModThreePow (b + 4)) ^ v1) := by
    dsimp only [iv] at h3cast; push_cast at h3cast; rwa [ZMod.natCast_zmod_val] at h3cast
  rw [h3eq]; ring

private theorem twoStep_shift_top_w14 (v1 b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    dlogFourThreeAdic (b + 1)
      (2 * ((dlogFourThreeAdic b (t + ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))))).val : ZMod (2 * 3 ^ (b + 2))) -
        (v1 : ZMod (2 * 3 ^ (b + 2)))) =
      dlogFourThreeAdic (b + 1)
        (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2)))) +
        (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
  apply four_pow_zmod_inj_w14 (b + 3)
  rw [four_pow_zmod_add_w14, four_pow_mul_three_pow_top_w14 (b + 1),
    twoStep_four_pow_lift_w14, twoStep_four_pow_lift_w14]
  let s0 : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  have hstep_val : s0.val = 2 * 3 ^ b := by
    have hlt : 2 * 3 ^ b < 2 * 3 ^ (b + 1) := by
      have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
      have hpos : 0 < 3 ^ b := by positivity
      omega
    dsimp only [s0]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h9_add : (9 : ZMod (3 ^ (b + 4))) * (2 : ZMod (3 ^ (b + 4))) ^ (t + s0).val =
      9 * ((2 : ZMod (3 ^ (b + 4))) ^ t.val * (2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ b)) := by
    have h2eq := two_pow_mod_three_pow_add_w14 (b + 1) t s0
    rw [hstep_val] at h2eq
    have hv := congrArg ZMod.val h2eq
    have hc1 : (2 : ZMod (3 ^ (b + 2))) ^ (t + s0).val =
        ((2 ^ (t + s0).val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    have hc2 : (2 : ZMod (3 ^ (b + 2))) ^ t.val * (2 : ZMod (3 ^ (b + 2))) ^ (2 * 3 ^ b) =
        ((2 ^ t.val * 2 ^ (2 * 3 ^ b) : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast] at hv
    have h9p : 3 ^ (b + 4) = 9 * 3 ^ (b + 2) := by rw [pow_succ', pow_succ']; ring
    have h9mod : (9 * 2 ^ (t + s0).val) % 3 ^ (b + 4) =
        (9 * (2 ^ t.val * 2 ^ (2 * 3 ^ b))) % 3 ^ (b + 4) := by
      rw [h9p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hv]
    have hcast : ((9 * 2 ^ (t + s0).val : ℕ) : ZMod (3 ^ (b + 4))) =
        ((9 * (2 ^ t.val * 2 ^ (2 * 3 ^ b)) : ℕ) : ZMod (3 ^ (b + 4))) := by
      apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h9mod
    push_cast at hcast; exact hcast
  obtain ⟨w, hw, hwmod⟩ := four_pow_three_pow_lte_w14 b
  have h2pow : (2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ b) =
      1 + ((3 ^ (b + 1) * w : ℕ) : ZMod (3 ^ (b + 4))) := by
    have h4eq : (2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ b) = (4 : ZMod (3 ^ (b + 4))) ^ (3 ^ b) := by
      rw [pow_mul]; norm_num
    rw [h4eq]
    have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 4)))) hw
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc; exact hc
  have hA_mod3 : ((1 + 3 * (inv2ModThreePow (b + 4)) ^ v1) +
      9 * (inv2ModThreePow (b + 4)) ^ v1 * (2 : ZMod (3 ^ (b + 4))) ^ t.val).val % 3 = 1 := by
    have hc : (1 + 3 * (inv2ModThreePow (b + 4)) ^ v1) +
        9 * (inv2ModThreePow (b + 4)) ^ v1 * (2 : ZMod (3 ^ (b + 4))) ^ t.val =
        ((1 + 3 * ((inv2ModThreePow (b + 4)).val ^ v1 + 3 * (inv2ModThreePow (b + 4)).val ^ v1 * 2 ^ t.val) : ℕ) :
          ZMod (3 ^ (b + 4))) := by push_cast; rw [ZMod.natCast_zmod_val]; ring
    have h3dvd : 3 ∣ 3 ^ (b + 4) := by rw [pow_succ']; exact dvd_mul_right 3 _
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mul_mod_self_left]
  conv_rhs => rw [mul_add, mul_one, mul_top_three_pow_mod3_w14 (b + 1) _ _ hA_mod3]
  have hlhs_rew : (1 + 3 * (inv2ModThreePow (b + 4)) ^ v1) +
      9 * (inv2ModThreePow (b + 4)) ^ v1 * (2 : ZMod (3 ^ (b + 4))) ^ (t + s0).val =
      ((1 + 3 * (inv2ModThreePow (b + 4)) ^ v1) +
        9 * (inv2ModThreePow (b + 4)) ^ v1 * (2 : ZMod (3 ^ (b + 4))) ^ t.val) +
      ((3 ^ (b + 3) * ((inv2ModThreePow (b + 4)).val ^ v1 * 2 ^ t.val * w) : ℕ) : ZMod (3 ^ (b + 4))) := by
    have h1 : 9 * (inv2ModThreePow (b + 4)) ^ v1 * (2 : ZMod (3 ^ (b + 4))) ^ (t + s0).val =
        (inv2ModThreePow (b + 4)) ^ v1 * (9 * (2 : ZMod (3 ^ (b + 4))) ^ (t + s0).val) := by ring
    rw [h1, h9_add, h2pow]
    have h3p : 3 ^ (b + 3) = 9 * 3 ^ (b + 1) := by rw [pow_succ', pow_succ']; ring
    rw [h3p]; push_cast; rw [ZMod.natCast_zmod_val]; ring
  change (1 + 3 * (inv2ModThreePow (b + 4)) ^ v1) +
      9 * (inv2ModThreePow (b + 4)) ^ v1 * (2 : ZMod (3 ^ (b + 4))) ^ (t + s0).val = _
  rw [hlhs_rew]
  congr 1
  apply ZMod.val_injective
  rw [ZMod.val_natCast, ZMod.val_natCast, mul_comm (2 ^ (t.val + v1) % 3),
    mul_three_pow_mod_succ_w14 (b + 3), mul_three_pow_mod_succ_w14 (b + 3), Nat.mod_mod]
  congr 1
  have hinv_m : (inv2ModThreePow (b + 4)).val % 3 = 2 := inv2ModThreePow_val_mod3_w14 (b + 3)
  have hpow_m : (inv2ModThreePow (b + 4)).val ^ v1 % 3 = 2 ^ v1 % 3 := by
    rw [Nat.pow_mod, hinv_m]
  rw [Nat.mul_mod ((inv2ModThreePow (b + 4)).val ^ v1 * 2 ^ t.val),
    Nat.mul_mod ((inv2ModThreePow (b + 4)).val ^ v1), hpow_m, hwmod, mul_one, ← Nat.mul_mod,
    ← pow_add, add_comm v1, Nat.mod_mod]

private theorem twoStep_second_diff_const_w14 (v1 b : ℕ) (Δ : ZMod (2 * 3 ^ (b + 1)))
    (hΔ : Δ.val % (2 * 3 ^ b) ≠ 0) :
    let u2 := fun s : ZMod (2 * 3 ^ (b + 1)) => dlogFourThreeAdic (b + 1)
      (2 * ((dlogFourThreeAdic b s).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))
    ∃ (a C : ℕ), a ≤ b ∧ C % 3 ≠ 0 ∧
      ∀ t : ZMod (2 * 3 ^ (b + 1)),
        let step : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ a : ℕ) : ZMod (2 * 3 ^ (b + 1)))
        u2 (t + step + Δ) - u2 (t + step) =
          (u2 (t + Δ) - u2 t) +
            ((((2 ^ (t.val + v1) * C) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
  intro u2
  have hΔ_pos : 0 < Δ.val := by
    by_contra h0; have hv : Δ.val = 0 := by omega
    rw [hv, Nat.zero_mod] at hΔ; exact hΔ rfl
  -- Choose (a, C) so 9 * (2^(2*3^a) - 1) * (2^Δ - 1) = C * 3^(b+3) in ZMod (3^(b+4))!
  have hchoose : ∃ a C : ℕ, a ≤ b ∧ C % 3 ≠ 0 ∧
      (9 : ZMod (3 ^ (b + 4))) * ((2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ a) - 1) *
        ((2 : ZMod (3 ^ (b + 4))) ^ Δ.val - 1) =
      ((C * 3 ^ (b + 3) : ℕ) : ZMod (3 ^ (b + 4))) := by
    by_cases hodd : Δ.val % 2 = 1
    · obtain ⟨w, hw, hwmod⟩ := four_pow_three_pow_lte_w14 b
      have h2Δ_mod3 : (2 ^ Δ.val) % 3 = 2 := by
        rw [two_pow_mod_three_w14]; simp only [show Δ.val % 2 ≠ 0 by omega, ↓reduceIte]
      have h2Δ_ge1 : 1 ≤ 2 ^ Δ.val := Nat.one_le_pow _ 2 (by decide)
      refine ⟨b, w * (2 ^ Δ.val - 1), le_rfl, ?_, ?_⟩
      · rw [Nat.mul_mod, hwmod, one_mul]; omega
      · have hstep_eq : (2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ b) - 1 =
            ((3 ^ (b + 1) * w : ℕ) : ZMod (3 ^ (b + 4))) := by
          have h4 : (2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ b) = (4 : ZMod (3 ^ (b + 4))) ^ (3 ^ b) := by
            rw [pow_mul]; norm_num
          rw [h4]
          have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 4)))) hw
          rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
          linear_combination hc
        have hΔ_eq : (2 : ZMod (3 ^ (b + 4))) ^ Δ.val - 1 =
            ((2 ^ Δ.val - 1 : ℕ) : ZMod (3 ^ (b + 4))) := by
          rw [Nat.cast_sub h2Δ_ge1]; push_cast; rfl
        rw [hstep_eq, hΔ_eq]
        have h3p : 3 ^ (b + 3) = 9 * 3 ^ (b + 1) := by rw [pow_succ', pow_succ']; ring
        rw [h3p]; push_cast; ring
    · have hkeven : Δ.val = 2 * (Δ.val / 2) := by omega
      set k := Δ.val / 2
      have hk_ne : k ≠ 0 := by omega
      obtain ⟨m, q, hkq, hq3⟩ := factor_out_three_pow_w14 k hk_ne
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
      obtain ⟨w1, hw1, hw1_mod⟩ := four_pow_three_pow_lte_w14 a
      obtain ⟨w2, hw2, hw2_mod⟩ := four_pow_three_pow_mul_lte_w14 m q hq3
      refine ⟨a, w1 * w2, ha_le, ?_, ?_⟩
      · rw [Nat.mul_mod, hw1_mod, one_mul, Nat.mod_mod]; exact hw2_mod
      · have h1 : (2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ a) - 1 =
            ((3 ^ (a + 1) * w1 : ℕ) : ZMod (3 ^ (b + 4))) := by
          have h4 : (2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ a) = (4 : ZMod (3 ^ (b + 4))) ^ (3 ^ a) := by
            rw [pow_mul]; norm_num
          rw [h4]
          have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 4)))) hw1
          rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
          linear_combination hc
        have h2 : (2 : ZMod (3 ^ (b + 4))) ^ Δ.val - 1 =
            ((3 ^ (m + 1) * w2 : ℕ) : ZMod (3 ^ (b + 4))) := by
          have h4 : (2 : ZMod (3 ^ (b + 4))) ^ Δ.val = (4 : ZMod (3 ^ (b + 4))) ^ (3 ^ m * q) := by
            rw [hkeven, hkq, pow_mul]; norm_num
          rw [h4]
          have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 4)))) hw2
          rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hc
          linear_combination hc
        rw [h1, h2]
        have hpow : 9 * 3 ^ (a + 1) * 3 ^ (m + 1) = 3 ^ (b + 3) := by
          rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add, ← pow_add]; congr 1; omega
        have hcast := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 4)))) hpow
        push_cast at hcast ⊢
        calc (9 : ZMod (3 ^ (b + 4))) * ((3 : ZMod (3 ^ (b + 4))) ^ (a + 1) * (w1 : ZMod (3 ^ (b + 4)))) *
              ((3 : ZMod (3 ^ (b + 4))) ^ (m + 1) * (w2 : ZMod (3 ^ (b + 4))))
            = (9 * (3 : ZMod (3 ^ (b + 4))) ^ (a + 1) * (3 : ZMod (3 ^ (b + 4))) ^ (m + 1)) *
              ((w1 : ZMod (3 ^ (b + 4))) * (w2 : ZMod (3 ^ (b + 4)))) := by ring
          _ = (3 : ZMod (3 ^ (b + 4))) ^ (b + 3) * ((w1 : ZMod (3 ^ (b + 4))) * (w2 : ZMod (3 ^ (b + 4)))) := by
                rw [hcast]
          _ = _ := by ring
  obtain ⟨a, C, ha_le, hC3, hprod⟩ := hchoose
  refine ⟨a, C, ha_le, hC3, fun t => ?_⟩
  dsimp only
  let step : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ a : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  have hstep_val : step.val = 2 * 3 ^ a := by
    have hlt : 2 * 3 ^ a < 2 * 3 ^ (b + 1) := by
      have : 3 ^ a < 3 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    dsimp only [step]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  let top : ZMod (3 ^ (b + 3)) := ((((2 ^ (t.val + v1) * C) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))
  suffices hsum : u2 (t + step + Δ) + u2 t = u2 (t + step) + (u2 (t + Δ) + top) by
    linear_combination hsum
  apply four_pow_zmod_inj_w14 (b + 3)
  rw [four_pow_zmod_add_w14, four_pow_zmod_add_w14, four_pow_zmod_add_w14,
    twoStep_four_pow_lift_w14, twoStep_four_pow_lift_w14, twoStep_four_pow_lift_w14,
    twoStep_four_pow_lift_w14, four_pow_mul_three_pow_top_w14 (b + 1)]
  have h9_add : ∀ t1 t2 : ZMod (2 * 3 ^ (b + 1)),
      (9 : ZMod (3 ^ (b + 4))) * (2 : ZMod (3 ^ (b + 4))) ^ (t1 + t2).val =
        9 * ((2 : ZMod (3 ^ (b + 4))) ^ t1.val * (2 : ZMod (3 ^ (b + 4))) ^ t2.val) := by
    intro t1 t2
    have h2eq := two_pow_mod_three_pow_add_w14 (b + 1) t1 t2
    have hv := congrArg ZMod.val h2eq
    have hc1 : (2 : ZMod (3 ^ (b + 2))) ^ (t1 + t2).val =
        ((2 ^ (t1 + t2).val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    have hc2 : (2 : ZMod (3 ^ (b + 2))) ^ t1.val * (2 : ZMod (3 ^ (b + 2))) ^ t2.val =
        ((2 ^ t1.val * 2 ^ t2.val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast] at hv
    have h9p : 3 ^ (b + 4) = 9 * 3 ^ (b + 2) := by rw [pow_succ', pow_succ']; ring
    have h9mod : (9 * 2 ^ (t1 + t2).val) % 3 ^ (b + 4) = (9 * (2 ^ t1.val * 2 ^ t2.val)) % 3 ^ (b + 4) := by
      rw [h9p, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hv]
    have hcast : ((9 * 2 ^ (t1 + t2).val : ℕ) : ZMod (3 ^ (b + 4))) =
        ((9 * (2 ^ t1.val * 2 ^ t2.val) : ℕ) : ZMod (3 ^ (b + 4))) := by
      apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast]; exact h9mod
    push_cast at hcast; exact hcast
  let B : ZMod (3 ^ (b + 4)) := 1 + 3 * (inv2ModThreePow (b + 4)) ^ v1
  let I2 : ZMod (3 ^ (b + 4)) := (inv2ModThreePow (b + 4)) ^ v1
  let x : ZMod (3 ^ (b + 4)) := (2 : ZMod (3 ^ (b + 4))) ^ t.val
  let y : ZMod (3 ^ (b + 4)) := (2 : ZMod (3 ^ (b + 4))) ^ Δ.val
  let z : ZMod (3 ^ (b + 4)) := (2 : ZMod (3 ^ (b + 4))) ^ (2 * 3 ^ a)
  have h_1 : 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + Δ).val = 9 * I2 * (x * y) := by
    calc 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + Δ).val
        = I2 * (9 * (2 : ZMod (3 ^ (b + 4))) ^ (t + Δ).val) := by ring
      _ = I2 * (9 * (x * y)) := by rw [h9_add]
      _ = _ := by ring
  have h_2 : 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step).val = 9 * I2 * (x * z) := by
    calc 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step).val
        = I2 * (9 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step).val) := by ring
      _ = I2 * (9 * (x * z)) := by rw [h9_add, hstep_val]
      _ = _ := by ring
  have h_3 : 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step + Δ).val = 9 * I2 * (x * z * y) := by
    calc 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step + Δ).val
        = I2 * (9 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step + Δ).val) := by ring
      _ = (9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step).val) * y := by rw [h9_add]; ring
      _ = _ := by rw [h_2]; ring
  change (B + 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step + Δ).val) * (B + 9 * I2 * x) =
      (B + 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + step).val) *
        ((B + 9 * I2 * (2 : ZMod (3 ^ (b + 4))) ^ (t + Δ).val) *
          (1 + ((((2 ^ (t.val + v1) * C) % 3) * 3 ^ (b + 3) : ℕ) : ZMod (3 ^ (b + 4)))))
  rw [h_1, h_2, h_3]
  have hdiff : (B + 9 * I2 * (x * z * y)) * (B + 9 * I2 * x) -
      (B + 9 * I2 * (x * z)) * (B + 9 * I2 * (x * y)) =
      B * I2 * x * (9 * (z - 1) * (y - 1)) := by ring
  have hB_mod3 : B.val % 3 = 1 := by
    have hc : B = ((1 + 3 * (inv2ModThreePow (b + 4)).val ^ v1 : ℕ) : ZMod (3 ^ (b + 4))) := by
      dsimp only [B]; push_cast; rw [ZMod.natCast_zmod_val]
    have h3dvd : 3 ∣ 3 ^ (b + 4) := by rw [pow_succ']; exact dvd_mul_right 3 _
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mul_mod_self_left]
  have hDen_mod3 : ((B + 9 * I2 * (x * z)) * (B + 9 * I2 * (x * y))).val % 3 = 1 := by
    have h3dvd : 3 ∣ 3 ^ (b + 4) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have hterm_m : ∀ w0 : ℕ, (B + 9 * I2 * (w0 : ZMod (3 ^ (b + 4)))).val % 3 = 1 := by
      intro w0
      have hc : B + 9 * I2 * (w0 : ZMod (3 ^ (b + 4))) =
          ((B.val + 3 * (3 * I2.val * w0) : ℕ) : ZMod (3 ^ (b + 4))) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.add_mul_mod_self_left, hB_mod3]
    have hxz : x * z = ((2 ^ t.val * 2 ^ (2 * 3 ^ a) : ℕ) : ZMod (3 ^ (b + 4))) := by
      dsimp only [x, z]; push_cast; rfl
    have hxy : x * y = ((2 ^ t.val * 2 ^ Δ.val : ℕ) : ZMod (3 ^ (b + 4))) := by
      dsimp only [x, y]; push_cast; rfl
    have hc : (B + 9 * I2 * (x * z)) * (B + 9 * I2 * (x * y)) =
        (((B + 9 * I2 * (x * z)).val * (B + 9 * I2 * (x * y)).val : ℕ) : ZMod (3 ^ (b + 4))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, Nat.mul_mod, hxz, hxy, hterm_m, hterm_m]
  have hrhs_eq : (B + 9 * I2 * (x * z)) * ((B + 9 * I2 * (x * y)) *
      (1 + ((((2 ^ (t.val + v1) * C) % 3) * 3 ^ (b + 3) : ℕ) : ZMod (3 ^ (b + 4))))) =
      (B + 9 * I2 * (x * z)) * (B + 9 * I2 * (x * y)) +
      ((((2 ^ (t.val + v1) * C) % 3) * 3 ^ (b + 3) : ℕ) : ZMod (3 ^ (b + 4))) := by
    rw [← mul_assoc, mul_add, mul_one, mul_top_three_pow_mod3_w14 (b + 1) _ _ hDen_mod3]
  have hBIx_prod : B * I2 * x * (9 * (z - 1) * (y - 1)) =
      ((((2 ^ (t.val + v1) * C) % 3) * 3 ^ (b + 3) : ℕ) : ZMod (3 ^ (b + 4))) := by
    rw [hprod]
    have hc : B * I2 * x * ((C * 3 ^ (b + 3) : ℕ) : ZMod (3 ^ (b + 4))) =
        ((3 ^ (b + 3) * (B.val * (inv2ModThreePow (b + 4)).val ^ v1 * 2 ^ t.val * C) : ℕ) : ZMod (3 ^ (b + 4))) := by
      dsimp only [I2, x]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [hc]
    apply ZMod.val_injective
    rw [ZMod.val_natCast, ZMod.val_natCast, mul_comm ((2 ^ (t.val + v1) * C) % 3),
      mul_three_pow_mod_succ_w14 (b + 3), mul_three_pow_mod_succ_w14 (b + 3), Nat.mod_mod]
    congr 1
    have hinv_m : (inv2ModThreePow (b + 4)).val % 3 = 2 := inv2ModThreePow_val_mod3_w14 (b + 3)
    have hpow_m : (inv2ModThreePow (b + 4)).val ^ v1 % 3 = 2 ^ v1 % 3 := by
      rw [Nat.pow_mod, hinv_m]
    rw [Nat.mul_mod (B.val * (inv2ModThreePow (b + 4)).val ^ v1 * 2 ^ t.val),
      Nat.mul_mod (B.val * (inv2ModThreePow (b + 4)).val ^ v1),
      Nat.mul_mod B.val, hB_mod3, one_mul, hpow_m, Nat.mod_mod,
      ← Nat.mul_mod (2 ^ v1), ← pow_add, add_comm v1, ← Nat.mul_mod]
  rw [hrhs_eq, ← hBIx_prod]
  linear_combination hdiff

/-- **EXACT `2`-STEP FIXED-`v_1` JACOBI–HADAMARD SEMIGROUP THEOREM (`[JW1B]`, ALL `v1, b : ℕ`)**:
For **EVERY `v1, b : ℕ`**:
1. **Exact Product-to-Direct Collapse**: For all `k2 : ZMod (3^(b+3))` and `r1 : ZMod (2 · 3^(b+1))`
   with `3 ∤ r1`, `twoStepSemigroupProd v1 b k2 r1 = twoStepSemigroupDirect v1 b k2 r1`.
2. **Exact `2`-Step Affine Lift**: For all `t : ZMod (2 · 3^(b+1))`,
   `4^{u_{b+1}(2 u_b(t) - v_1)} = (1 + 3 · 2^{-v_1}) + 9 · 2^{-v_1} · 2^t` in `ZMod (3^(b+4))`.
3. **Exact Bidirectional Zero Leakage & `v_1`-Parity Sign Law**:
   - `3 ∣ k2 → 3 ∤ r1 → twoStepSemigroupDirect v1 b k2 r1 = 0`,
   - `3 ∤ k2 → 3 ∣ r1 → twoStepSemigroupDirect v1 b k2 r1 = 0`,
   - `3 ∤ k2 → 3 ∤ r1 → P(k2, r1 + 3^(b+1)) = (if (k2.val * 2^v1) % 3 = r1.val % 3 then 1 else -1) · P(k2, r1)`.
4. **Exact Flat Constant Modulus (independent of `v1`, `k2`, `r1`!)**:
   For all `3 ∤ k2` and `3 ∤ r1`, `‖twoStepSemigroupProd v1 b k2 r1‖ ^ 2 = 1 / (4 · 3^b)`! -/
theorem exact_two_step_fixed_val_jacobi_hadamard_semigroup (v1 b : ℕ) :
    (∀ (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod (2 * 3 ^ (b + 1))),
      r1.val % 3 ≠ 0 → twoStepSemigroupProd v1 b k2 r1 = twoStepSemigroupDirect v1 b k2 r1) ∧
    (∀ t : ZMod (2 * 3 ^ (b + 1)),
      (4 : ZMod (3 ^ (b + 4))) ^ (dlogFourThreeAdic (b + 1)
          (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))).val =
        (1 + 3 * (inv2ModThreePow (b + 4)) ^ v1) +
          9 * (inv2ModThreePow (b + 4)) ^ v1 * (2 : ZMod (3 ^ (b + 4))) ^ t.val) ∧
    (∀ (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod (2 * 3 ^ (b + 1))),
      k2.val % 3 = 0 → r1.val % 3 ≠ 0 → twoStepSemigroupDirect v1 b k2 r1 = 0) ∧
    (∀ (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod (2 * 3 ^ (b + 1))),
      k2.val % 3 ≠ 0 → r1.val % 3 = 0 → twoStepSemigroupDirect v1 b k2 r1 = 0) ∧
    (∀ (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod (2 * 3 ^ (b + 1))),
      k2.val % 3 ≠ 0 → r1.val % 3 ≠ 0 →
      twoStepSemigroupProd v1 b k2 (r1 + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
        (if (k2.val * 2 ^ v1) % 3 = r1.val % 3 then (1 : ℂ) else -1) *
          twoStepSemigroupProd v1 b k2 r1) ∧
    (∀ (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod (2 * 3 ^ (b + 1))),
      k2.val % 3 ≠ 0 → r1.val % 3 ≠ 0 →
      ‖twoStepSemigroupProd v1 b k2 r1‖ ^ 2 = 1 / (4 * ((3 ^ b : ℕ) : ℝ))) := by
  let T : ℕ := 2 * 3 ^ (b + 1)
  let u2 : ZMod T → ZMod (3 ^ (b + 3)) := fun t => dlogFourThreeAdic (b + 1)
    (2 * ((dlogFourThreeAdic b t).val : ZMod (2 * 3 ^ (b + 2))) - (v1 : ZMod (2 * 3 ^ (b + 2))))
  let s : ZMod T := ((2 * 3 ^ b : ℕ) : ZMod T)
  have hpar_s : ∀ t : ZMod T, (t + s).val % 2 = t.val % 2 := by
    intro t
    have hc : t + s = ((t.val + 2 * 3 ^ b : ℕ) : ZMod T) := by
      dsimp only [s]; push_cast; rw [ZMod.natCast_zmod_val]
    have h2dvd : 2 ∣ T := dvd_mul_right 2 _
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mul_mod_self_left]
  have htop_iff : ∀ (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod T) (c : ℕ),
      e3 (b + 3) (k2 * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))) *
        charTwoThreePow b (-(r1 * s)) = 1 ↔ (k2.val * c) % 3 = r1.val % 3 := by
    intro k2 r1 c
    have h1 : e3 (b + 3) (k2 * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))) =
        e3 1 ((k2.val * c : ℕ) : ZMod (3 ^ 1)) := by
      have hc : k2 * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
          (((k2.val * c) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hc, e3_natCast, e3_natCast]
      congr 1; push_cast
      have h3p : (3 : ℂ) ^ (b + 3) = 3 * (3 : ℂ) ^ (b + 2) := by rw [pow_succ']
      have hne : (3 : ℂ) ^ (b + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [h3p]; field_simp [hne]
    have h2 : charTwoThreePow b (-(r1 * s)) = e3 1 (-((r1.val : ℕ) : ZMod (3 ^ 1))) := by
      rw [charTwoThreePow_neg_w14, e3_neg_w14]
      congr 1
      have hc : r1 * s = ((r1.val * (2 * 3 ^ b) : ℕ) : ZMod T) := by
        dsimp only [s]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, charTwoThreePow_natCast_w14, e3_natCast]
      congr 1; push_cast
      have h3p : (3 : ℂ) ^ (b + 1) = 3 * (3 : ℂ) ^ b := by rw [pow_succ']
      have hne : (3 : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [h3p]; field_simp [hne]
    rw [h1, h2, ← e3_add, e3_eq_one_iff_w14]
    constructor
    · intro h
      have hsub : ((k2.val * c : ℕ) : ZMod (3 ^ 1)) = ((r1.val : ℕ) : ZMod (3 ^ 1)) := by
        linear_combination h
      have hv := congrArg ZMod.val hsub
      rw [ZMod.val_natCast, ZMod.val_natCast, pow_one] at hv; exact hv
    · intro h
      have heq : ((k2.val * c : ℕ) : ZMod (3 ^ 1)) = ((r1.val : ℕ) : ZMod (3 ^ 1)) := by
        apply ZMod.val_injective; rw [ZMod.val_natCast, ZMod.val_natCast, pow_one]; exact h
      rw [heq, add_neg_cancel]
  have hsplit_par : ∀ (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod T),
      ∑ t : ZMod T, e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t)) =
      (∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = 0),
        e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t))) +
      (∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = 1),
        e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t))) := by
    intro k2 r1
    rw [← Finset.sum_union]
    · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      have := Nat.mod_lt t.val (by decide : 0 < 2); omega
    · rw [Finset.disjoint_filter]; intro t _ h0 h1; omega
  have hkill_par : ∀ (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod T) (par : ℕ),
      (k2.val * (2 ^ (par % 2 + v1) % 3)) % 3 ≠ r1.val % 3 →
      ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
        e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t)) = 0 := by
    intro k2 r1 par hne
    let ω : ℂ := e3 (b + 3) (k2 * (((2 ^ (par % 2 + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))) *
      charTwoThreePow b (-(r1 * s))
    have hω_ne : ω ≠ 1 := fun h => hne ((htop_iff k2 r1 (2 ^ (par % 2 + v1) % 3)).mp h)
    have hrot : ω * ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
          e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t)) =
        ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
          e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun t => t + s) ?_ ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_s, (Finset.mem_filter.mp ht).2]⟩
      · intro t1 _ t2 _ h; exact add_right_cancel h
      · intro t ht
        have htm := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
        refine ⟨t - s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
          sub_add_cancel t s⟩
        have h1 := hpar_s (t - s); rw [sub_add_cancel] at h1; linarith
      · intro t ht
        have htm : t.val % 2 = par % 2 := (Finset.mem_filter.mp ht).2
        have h2m : 2 ^ (t.val + v1) % 3 = 2 ^ (par % 2 + v1) % 3 := by
          rw [two_pow_mod_three_w14, two_pow_mod_three_w14]
          have hpar_eq : (t.val + v1) % 2 = (par % 2 + v1) % 2 := by omega
          rw [hpar_eq]
        dsimp only [ω, u2, s]
        rw [twoStep_shift_top_w14 v1 b t, h2m, mul_add k2, e3_add, mul_add r1, neg_add,
          charTwoThreePow_add_w14]; ring
    have hfac : (ω - 1) * ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
        e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t)) = 0 := by linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  refine ⟨twoStepSemigroupProd_eq_direct_w14 v1 b, twoStep_four_pow_lift_w14 v1 b, ?_, ?_, ?_, ?_⟩
  · -- Zero leakage: 3 ∣ k2, 3 ∤ r1
    intro k2 r1 hk2 hr1
    unfold twoStepSemigroupDirect
    change (((T : ℕ) : ℂ)⁻¹) * ∑ t : ZMod T, e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t)) = 0
    rw [hsplit_par]
    have h0 := hkill_par k2 r1 0 (by rw [Nat.mul_mod, hk2, zero_mul, Nat.zero_mod]; exact hr1.symm)
    have h1 := hkill_par k2 r1 1 (by rw [Nat.mul_mod, hk2, zero_mul, Nat.zero_mod]; exact hr1.symm)
    simp only [Nat.zero_mod, Nat.one_mod] at h0 h1
    rw [h0, h1, add_zero, mul_zero]
  · -- Zero leakage: 3 ∤ k2, 3 ∣ r1
    intro k2 r1 hk2 hr1
    unfold twoStepSemigroupDirect
    change (((T : ℕ) : ℂ)⁻¹) * ∑ t : ZMod T, e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t)) = 0
    rw [hsplit_par]
    have h2ne : ∀ n : ℕ, 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := fun n => by
      rw [two_pow_mod_three_w14]; split_ifs <;> simp
    have hkc : k2.val % 3 = 1 ∨ k2.val % 3 = 2 := by omega
    have h0 := hkill_par k2 r1 0 (by
      rw [hr1, Nat.mul_mod, Nat.mod_mod, Nat.zero_mod, zero_add]
      rcases hkc with h | h <;> rcases h2ne v1 with h' | h' <;> simp only [h, h'] <;> decide)
    have h1 := hkill_par k2 r1 1 (by
      rw [hr1, Nat.mul_mod, Nat.mod_mod, Nat.one_mod]
      rcases hkc with h | h <;> rcases h2ne (1 + v1) with h' | h' <;> simp only [h, h'] <;> decide)
    simp only [Nat.zero_mod, Nat.one_mod] at h0 h1
    rw [h0, h1, add_zero, mul_zero]
  · -- Exact v1-parity sign law!
    intro k2 r1 hk2 hr1
    let h : ZMod T := ((3 ^ (b + 1) : ℕ) : ZMod T)
    have hr_mod : (r1 + h).val % 3 = r1.val % 3 := by
      have hc : r1 + h = ((r1.val + 3 ^ (b + 1) : ℕ) : ZMod T) := by
        dsimp only [h]; push_cast; rw [ZMod.natCast_zmod_val]
      have h3dvd : 3 ∣ T := by dsimp only [T]; rw [pow_succ']; exact ⟨2 * 3 ^ b, by ring⟩
      have h3add : ∀ n : ℕ, (n + 3 ^ (b + 1)) % 3 = n % 3 := fun n => by
        rw [pow_succ' 3 b, Nat.add_mul_mod_self_left]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, h3add]
    rw [twoStepSemigroupProd_eq_direct_w14 v1 b k2 (r1 + h) (by rw [hr_mod]; exact hr1),
      twoStepSemigroupProd_eq_direct_w14 v1 b k2 r1 hr1]
    unfold twoStepSemigroupDirect
    change (((T : ℕ) : ℂ)⁻¹) * ∑ t : ZMod T, e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-((r1 + h) * t)) =
      (if (k2.val * 2 ^ v1) % 3 = r1.val % 3 then (1 : ℂ) else -1) *
        ((((T : ℕ) : ℂ)⁻¹) * ∑ t : ZMod T, e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t)))
    have hterm : ∀ t : ZMod T,
        e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-((r1 + h) * t)) =
        (-1 : ℂ) ^ t.val * (e3 (b + 3) (k2 * u2 t) * charTwoThreePow b (-(r1 * t))) := by
      intro t
      rw [add_mul, neg_add, charTwoThreePow_add_w14]
      have hht : charTwoThreePow b (-(h * t)) = (-1 : ℂ) ^ t.val := by
        rw [charTwoThreePow_neg_w14]
        have h1 : h * t = ((t.val : ℕ) : ZMod T) * h := by
          calc h * t = t * h := mul_comm h t
            _ = ((t.val : ℕ) : ZMod T) * h := by rw [ZMod.natCast_zmod_val t]
        rw [h1, charTwoThreePow_mul_nat_w14, charTwoThreePow_half_w14]; simp
      rw [hht]; ring
    rw [hsplit_par k2 (r1 + h), hsplit_par k2 r1]
    by_cases heq : (k2.val * 2 ^ v1) % 3 = r1.val % 3
    · simp only [heq, ↓reduceIte, one_mul]
      have hodd_cond : (k2.val * (2 ^ (1 % 2 + v1) % 3)) % 3 ≠ r1.val % 3 := by
        rw [Nat.one_mod, show 1 + v1 = v1 + 1 by omega, pow_succ' 2 v1,
          Nat.mul_mod k2.val, Nat.mod_mod, ← Nat.mul_mod]
        have h1 : (k2.val * (2 * 2 ^ v1)) % 3 = (2 * (k2.val * 2 ^ v1)) % 3 := by
          congr 1; ring
        rw [h1, Nat.mul_mod, heq]; omega
      have hodd1 := hkill_par k2 r1 1 hodd_cond
      have hodd2 := hkill_par k2 (r1 + h) 1 (by rw [hr_mod]; exact hodd_cond)
      simp only [Nat.one_mod] at hodd1 hodd2
      rw [hodd1, hodd2, add_zero, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hterm t, Even.neg_one_pow (Nat.even_iff.mpr (Finset.mem_filter.mp ht).2), one_mul]
    · simp only [heq, ↓reduceIte]
      have heven_cond : (k2.val * (2 ^ (0 % 2 + v1) % 3)) % 3 ≠ r1.val % 3 := by
        rw [Nat.zero_mod, zero_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]; exact heq
      have hev1 := hkill_par k2 r1 0 heven_cond
      have hev2 := hkill_par k2 (r1 + h) 0 (by rw [hr_mod]; exact heven_cond)
      simp only [Nat.zero_mod] at hev1 hev2
      rw [hev1, hev2, zero_add, zero_add, mul_left_comm (-1 : ℂ)]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [hterm t, Odd.neg_one_pow (Nat.odd_iff.mpr (Finset.mem_filter.mp ht).2)]
  · -- Exact flat constant modulus ‖P_b^{(v1)}(k2, r1)‖^2 = 1 / (4 * 3^b)!
    intro k2 r1 hk2 hr1
    rw [twoStepSemigroupProd_eq_direct_w14 v1 b k2 r1 hr1]
    have hnsq_C : ((‖twoStepSemigroupDirect v1 b k2 r1‖ ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (twoStepSemigroupDirect v1 b k2 r1) * twoStepSemigroupDirect v1 b k2 r1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hinner_C :
        starRingEnd ℂ (twoStepSemigroupDirect v1 b k2 r1) * twoStepSemigroupDirect v1 b k2 r1 =
        ((T : ℂ) ^ 2)⁻¹ * ∑ Δ : ZMod T, charTwoThreePow b (-(r1 * Δ)) *
          ∑ t : ZMod T, e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) := by
      unfold twoStepSemigroupDirect
      change starRingEnd ℂ (((T : ℂ)⁻¹) * ∑ t2 : ZMod T, e3 (b + 3) (k2 * u2 t2) * charTwoThreePow b (-(r1 * t2))) *
          (((T : ℂ)⁻¹) * ∑ t1 : ZMod T, e3 (b + 3) (k2 * u2 t1) * charTwoThreePow b (-(r1 * t1))) = _
      have hstar_inv : starRingEnd ℂ ((T : ℂ)⁻¹) = (T : ℂ)⁻¹ := by simp
      rw [map_mul, hstar_inv, map_sum]
      have hprod :
          ((T : ℂ)⁻¹ * ∑ t2 : ZMod T, starRingEnd ℂ (e3 (b + 3) (k2 * u2 t2) * charTwoThreePow b (-(r1 * t2)))) *
          ((T : ℂ)⁻¹ * ∑ t1 : ZMod T, e3 (b + 3) (k2 * u2 t1) * charTwoThreePow b (-(r1 * t1))) =
          ((T : ℂ) ^ 2)⁻¹ * ∑ t2 : ZMod T, ∑ t1 : ZMod T,
            e3 (b + 3) (k2 * (u2 t1 - u2 t2)) * charTwoThreePow b (-(r1 * (t1 - t2))) := by
        have hfac : ((T : ℂ)⁻¹ * ∑ t2 : ZMod T, starRingEnd ℂ (e3 (b + 3) (k2 * u2 t2) * charTwoThreePow b (-(r1 * t2)))) *
            ((T : ℂ)⁻¹ * ∑ t1 : ZMod T, e3 (b + 3) (k2 * u2 t1) * charTwoThreePow b (-(r1 * t1))) =
            ((T : ℂ) ^ 2)⁻¹ * ((∑ t2 : ZMod T, starRingEnd ℂ (e3 (b + 3) (k2 * u2 t2) * charTwoThreePow b (-(r1 * t2)))) *
            (∑ t1 : ZMod T, e3 (b + 3) (k2 * u2 t1) * charTwoThreePow b (-(r1 * t1)))) := by
          rw [sq, mul_inv]; ring
        rw [hfac]; congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t2 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t1 _ => ?_
        rw [map_mul, ← e3_neg_w14, ← charTwoThreePow_neg_w14]
        have he3 : e3 (b + 3) (-(k2 * u2 t2)) * e3 (b + 3) (k2 * u2 t1) = e3 (b + 3) (k2 * (u2 t1 - u2 t2)) := by
          rw [← e3_add]; congr 1; ring
        have he2 : charTwoThreePow b (-(-(r1 * t2))) * charTwoThreePow b (-(r1 * t1)) =
            charTwoThreePow b (-(r1 * (t1 - t2))) := by
          rw [← charTwoThreePow_add_w14]; congr 1; ring
        calc (e3 (b + 3) (-(k2 * u2 t2)) * charTwoThreePow b (-(-(r1 * t2)))) *
              (e3 (b + 3) (k2 * u2 t1) * charTwoThreePow b (-(r1 * t1)))
            = (e3 (b + 3) (-(k2 * u2 t2)) * e3 (b + 3) (k2 * u2 t1)) *
              (charTwoThreePow b (-(-(r1 * t2))) * charTwoThreePow b (-(r1 * t1))) := by ring
          _ = _ := by rw [he3, he2]
      rw [hprod]; congr 1
      have hre : ∀ t2 : ZMod T,
          ∑ t1 : ZMod T, e3 (b + 3) (k2 * (u2 t1 - u2 t2)) * charTwoThreePow b (-(r1 * (t1 - t2))) =
          ∑ Δ : ZMod T, e3 (b + 3) (k2 * (u2 (t2 + Δ) - u2 t2)) * charTwoThreePow b (-(r1 * Δ)) := by
        intro t2
        let e : ZMod T ≃ ZMod T := Equiv.addLeft t2
        refine (Fintype.sum_equiv e _ _ fun Δ => ?_).symm
        change e3 (b + 3) (k2 * (u2 (t2 + Δ) - u2 t2)) * charTwoThreePow b (-(r1 * Δ)) =
          e3 (b + 3) (k2 * (u2 (t2 + Δ) - u2 t2)) * charTwoThreePow b (-(r1 * (t2 + Δ - t2)))
        rw [add_sub_cancel_left]
      simp_rw [hre]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Δ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    -- Inner t-sum vanishes for every Δ with Δ.val % (2 * 3^b) ≠ 0!
    have hvan_Δ : ∀ Δ : ZMod T, Δ.val % (2 * 3 ^ b) ≠ 0 →
        ∑ t : ZMod T, e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) = 0 := by
      intro Δ hΔ
      obtain ⟨a, C, _ha_le, hC3, hdiff⟩ := twoStep_second_diff_const_w14 v1 b Δ hΔ
      let step : ZMod T := ((2 * 3 ^ a : ℕ) : ZMod T)
      have hpar_step : ∀ t : ZMod T, (t + step).val % 2 = t.val % 2 := by
        intro t
        have hc : t + step = ((t.val + 2 * 3 ^ a : ℕ) : ZMod T) := by
          dsimp only [step]; push_cast; rw [ZMod.natCast_zmod_val]
        have h2dvd : 2 ∣ T := dvd_mul_right 2 _
        rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mul_mod_self_left]
      have hkill_Δ : ∀ par : ℕ,
          ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
            e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) = 0 := by
        intro par
        let c_par : ℕ := (2 ^ (par % 2 + v1) * C) % 3
        have hc_ne : c_par ≠ 0 := by
          dsimp only [c_par]; rw [Nat.mul_mod, two_pow_mod_three_w14]
          split_ifs <;> omega
        let ω : ℂ := e3 (b + 3) (k2 * ((c_par * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))))
        have hω_ne : ω ≠ 1 := by
          intro h1
          have h0 := (e3_eq_one_iff_w14 (b + 3) _).mp h1
          have hc : k2 * ((c_par * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
              ((3 ^ (b + 2) * (k2.val * c_par) : ℕ) : ZMod (3 ^ (b + 3))) := by
            push_cast; rw [ZMod.natCast_zmod_val]; ring
          rw [hc] at h0
          have hv := congrArg ZMod.val h0
          rw [ZMod.val_natCast, ZMod.val_zero, mul_three_pow_mod_succ_w14 (b + 2)] at hv
          have h3pos : 0 < 3 ^ (b + 2) := by positivity
          have hm0 : (k2.val * c_par) % 3 = 0 := (mul_eq_zero.mp hv).resolve_left h3pos.ne'
          have hc_lt : c_par < 3 := Nat.mod_lt _ (by decide)
          have hkc : k2.val % 3 = 1 ∨ k2.val % 3 = 2 := by omega
          have hcc : c_par = 1 ∨ c_par = 2 := by omega
          rw [Nat.mul_mod] at hm0
          rcases hkc with h | h <;> rcases hcc with h' | h' <;> simp [h, h'] at hm0
        have hrot : ω * ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
              e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) =
            ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
              e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun t => t + step) ?_ ?_ ?_ ?_
          · intro t ht
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_step, (Finset.mem_filter.mp ht).2]⟩
          · intro t1 _ t2 _ h; exact add_right_cancel h
          · intro t ht
            have htm := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
            refine ⟨t - step, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
              sub_add_cancel t step⟩
            have h1 := hpar_step (t - step); rw [sub_add_cancel] at h1; linarith
          · intro t ht
            have htm : t.val % 2 = par % 2 := (Finset.mem_filter.mp ht).2
            have h2m : (2 ^ (t.val + v1) * C) % 3 = c_par := by
              dsimp only [c_par]
              rw [Nat.mul_mod, Nat.mul_mod (2 ^ (par % 2 + v1)), two_pow_mod_three_w14,
                two_pow_mod_three_w14, show (t.val + v1) % 2 = (par % 2 + v1) % 2 by omega]
            have hd := hdiff t; dsimp only at hd
            dsimp only [ω, u2]
            rw [hd, h2m, mul_add, e3_add]; ring
        have hfac : (ω - 1) * ∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = par % 2),
            e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) = 0 := by linear_combination hrot
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
      have hsp : ∑ t : ZMod T, e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) =
          (∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = 0), e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t))) +
          (∑ t ∈ Finset.univ.filter (fun t : ZMod T => t.val % 2 = 1), e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t))) := by
        rw [← Finset.sum_union]
        · congr 1; ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
          have := Nat.mod_lt t.val (by decide : 0 < 2); omega
        · rw [Finset.disjoint_filter]; intro t _ h0 h1; omega
      rw [hsp]
      have h0 := hkill_Δ 0; have h1 := hkill_Δ 1
      simp only [Nat.zero_mod, Nat.one_mod] at h0 h1
      rw [h0, h1, add_zero]
    -- Reduce ∑_Δ to the 3 surviving values {0, s, s + s}!
    have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b
    have h3b_pos : 0 < 3 ^ b := by positivity
    have hs_val : s.val = 2 * 3 ^ b := by
      dsimp only [s]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp only [T]; omega)]
    have h2s_val : (s + s).val = 4 * 3 ^ b := by
      have hc : s + s = ((4 * 3 ^ b : ℕ) : ZMod T) := by dsimp only [s]; push_cast; ring
      rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by dsimp only [T]; omega)]
    have hs_ne0 : (0 : ZMod T) ≠ s := fun h => by
      have := congrArg ZMod.val h; rw [ZMod.val_zero, hs_val] at this; omega
    have h2s_ne0 : (0 : ZMod T) ≠ s + s := fun h => by
      have := congrArg ZMod.val h; rw [ZMod.val_zero, h2s_val] at this; omega
    have hs_ne2s : s ≠ s + s := fun h => by
      have := congrArg ZMod.val h; rw [hs_val, h2s_val] at this; omega
    have hsurv :
        ∑ Δ : ZMod T, charTwoThreePow b (-(r1 * Δ)) * ∑ t : ZMod T, e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) =
        ∑ t : ZMod T,
          (1 +
            charTwoThreePow b (-(r1 * s)) * e3 (b + 3) (k2 * (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))) +
            (charTwoThreePow b (-(r1 * s)) * e3 (b + 3) (k2 * (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))))) ^ 2) := by
      have hsub : ∑ Δ ∈ ({0, s, s + s} : Finset (ZMod T)),
            charTwoThreePow b (-(r1 * Δ)) * ∑ t : ZMod T, e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) =
          ∑ Δ : ZMod T, charTwoThreePow b (-(r1 * Δ)) * ∑ t : ZMod T, e3 (b + 3) (k2 * (u2 (t + Δ) - u2 t)) := by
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
      rw [mul_zero, neg_zero, charTwoThreePow_zero_w14, one_mul, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h0t : e3 (b + 3) (k2 * (u2 (t + 0) - u2 t)) = 1 := by
        rw [add_zero, sub_self, mul_zero, e3_zero]
      have h1t : u2 (t + s) - u2 t = (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
        dsimp only [u2, s]; rw [twoStep_shift_top_w14 v1 b t, add_sub_cancel_left]
      have h2m_s : 2 ^ ((t + s).val + v1) % 3 = 2 ^ (t.val + v1) % 3 := by
        rw [two_pow_mod_three_w14, two_pow_mod_three_w14]
        have := hpar_s t; rw [show ((t + s).val + v1) % 2 = (t.val + v1) % 2 by omega]
      have h2t : u2 (t + (s + s)) - u2 t =
          (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) +
          (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
        dsimp only [u2, s]
        rw [← add_assoc, twoStep_shift_top_w14 v1 b (t + s), h2m_s, twoStep_shift_top_w14 v1 b t]; ring
      rw [h0t, h1t, h2t, mul_add k2, e3_add, mul_add r1, neg_add, charTwoThreePow_add_w14]; ring
    have hgeom3 : ∀ t : ZMod T,
        let z := charTwoThreePow b (-(r1 * s)) *
          e3 (b + 3) (k2 * (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))))
        1 + z + z ^ 2 = if (k2.val * (2 ^ (t.val + v1) % 3)) % 3 = r1.val % 3 then (3 : ℂ) else 0 := by
      intro t; dsimp only
      set z := charTwoThreePow b (-(r1 * s)) *
        e3 (b + 3) (k2 * (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))))
      have hz3 : z ^ 3 = 1 := by
        dsimp only [z]; rw [mul_pow]
        have ha : (charTwoThreePow b (-(r1 * s))) ^ 3 = 1 := by
          rw [← charTwoThreePow_mul_nat_w14]
          have h3s : ((3 : ℕ) : ZMod T) * (-(r1 * s)) = 0 := by
            have h1 : ((3 : ℕ) : ZMod T) * s = 0 := by
              have hnat : 3 * (2 * 3 ^ b) = T := by dsimp only [T]; rw [h3p]; ring
              dsimp only [s]; rw [← Nat.cast_mul, hnat, ZMod.natCast_self]
            calc ((3 : ℕ) : ZMod T) * -(r1 * s) = -r1 * (((3 : ℕ) : ZMod T) * s) := by ring
              _ = 0 := by rw [h1, mul_zero]
          rw [h3s, charTwoThreePow_zero_w14]
        have hb : (e3 (b + 3) (k2 * (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))))) ^ 3 = 1 := by
          set w0 := k2 * (((2 ^ (t.val + v1) % 3) * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))
          have h1 : (e3 (b + 3) w0) ^ 3 = e3 (b + 3) ((3 : ZMod (3 ^ (b + 3))) * w0) := by
            rw [show (3 : ZMod (3 ^ (b + 3))) * w0 = w0 + w0 + w0 by ring, e3_add, e3_add]; ring
          have h0 : (3 : ZMod (3 ^ (b + 3))) * w0 = 0 := by
            have h3b3 : (3 : ZMod (3 ^ (b + 3))) * ((3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) = 0 := by
              have hnat : 3 * 3 ^ (b + 2) = 3 ^ (b + 3) := (pow_succ' 3 (b + 2)).symm
              rw [show (3 : ZMod (3 ^ (b + 3))) = ((3 : ℕ) : ZMod (3 ^ (b + 3))) by rfl, ← Nat.cast_mul,
                hnat, ZMod.natCast_self]
            calc (3 : ZMod (3 ^ (b + 3))) * w0
                = k2 * ((2 ^ (t.val + v1) % 3 : ℕ) : ZMod (3 ^ (b + 3))) *
                  ((3 : ZMod (3 ^ (b + 3))) * ((3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3)))) := by
                  dsimp only [w0]; push_cast; ring
              _ = 0 := by rw [h3b3, mul_zero]
          rw [h1, h0, e3_zero]
        rw [ha, hb, mul_one]
      by_cases hcond : (k2.val * (2 ^ (t.val + v1) % 3)) % 3 = r1.val % 3
      · simp only [hcond, ↓reduceIte]
        have hz1 : z = 1 := by
          dsimp only [z]; rw [mul_comm]
          exact (htop_iff k2 r1 (2 ^ (t.val + v1) % 3)).mpr hcond
        rw [hz1]; norm_num
      · simp only [hcond, ↓reduceIte]
        have hzne : z ≠ 1 := fun h => hcond ((htop_iff k2 r1 (2 ^ (t.val + v1) % 3)).mp
          (by dsimp only [z] at h; rw [mul_comm] at h; exact h))
        have hfac : (z - 1) * (1 + z + z ^ 2) = 0 := by linear_combination hz3
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hzne)
    have hsum_t :
        ∑ t : ZMod T, (if (k2.val * (2 ^ (t.val + v1) % 3)) % 3 = r1.val % 3 then (3 : ℂ) else 0) =
          3 * ((3 ^ (b + 1) : ℕ) : ℂ) := by
      let par : ℕ := if (k2.val * 2 ^ v1) % 3 = r1.val % 3 then 0 else 1
      have hiff : ∀ t : ZMod T, ((k2.val * (2 ^ (t.val + v1) % 3)) % 3 = r1.val % 3) ↔ (t.val % 2 = par) := by
        intro t
        have h2v_cases : 2 ^ v1 % 3 = 1 ∨ 2 ^ v1 % 3 = 2 := by
          rw [two_pow_mod_three_w14]; split_ifs <;> simp
        have hk_cases : k2.val % 3 = 1 ∨ k2.val % 3 = 2 := by omega
        have hr_cases : r1.val % 3 = 1 ∨ r1.val % 3 = 2 := by omega
        have ht_cases : t.val % 2 = 0 ∨ t.val % 2 = 1 := by omega
        have hpow_split : 2 ^ (t.val + v1) % 3 = ((if t.val % 2 = 0 then 1 else 2) * (2 ^ v1 % 3)) % 3 := by
          rw [pow_add, Nat.mul_mod, two_pow_mod_three_w14]
        dsimp only [par]
        rw [hpow_split, Nat.mul_mod (k2.val), Nat.mul_mod (k2.val) (2 ^ v1), Nat.mod_mod]
        rcases ht_cases with htv | htv <;> rcases h2v_cases with h2v | h2v <;>
          rcases hk_cases with hkv | hkv <;> rcases hr_cases with hrv | hrv <;>
          simp [htv, h2v, hkv, hrv]
      have hfilt : ∑ t : ZMod T, (if (k2.val * (2 ^ (t.val + v1) % 3)) % 3 = r1.val % 3 then (3 : ℂ) else 0) =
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
    have hfinal_C : ((‖twoStepSemigroupDirect v1 b k2 r1‖ ^ 2 : ℝ) : ℂ) =
        ((1 / (4 * ((3 ^ b : ℕ) : ℝ)) : ℝ) : ℂ) := by
      rw [hnsq_C, hinner_C, hsurv]
      simp_rw [hgeom3]
      rw [hsum_t]
      dsimp only [T]
      have h3ne : (3 : ℂ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast; rw [pow_succ' (3 : ℂ) b]
      field_simp [h3ne]; ring
    exact Complex.ofReal_injective hfinal_C

-- ============================================================================
-- §3. `[JR1B]` UNIQUE-`TRUE` (`v_min = 1`) `4`-POINT DIPOLE TELESCOPING THEOREM
-- ============================================================================

/-- Exact `4`-point `TRUE` (`v_min = 1`) pure-shell dipole on `ZMod (3^(k+1))` (`k ≥ 1`):
supported on the `4` units `b_1 = (3^k - 1)/2`, `z_1 = 3^k - 1` (`+amp`) and
`z_2 = 2 · 3^k - 1`, `b_2 = (5 · 3^k - 1)/2` (`-amp`), where `amp = (-1)^(k-1) · 3^k / 2`. -/
noncomputable def trueFourPointDipole (k : ℕ) (z : ZMod (3 ^ (k + 1))) : ℝ :=
  if k = 0 then 0
  else
    let b1 : ℕ := (3 ^ k - 1) / 2
    let z1 : ℕ := 3 ^ k - 1
    let z2 : ℕ := 2 * 3 ^ k - 1
    let b2 : ℕ := (5 * 3 ^ k - 1) / 2
    let amp : ℝ := (-1 : ℝ) ^ (k - 1) * ((3 ^ k : ℕ) : ℝ) / 2
    if z.val = z1 ∨ z.val = b1 then amp
    else if z.val = z2 ∨ z.val = b2 then -amp
    else 0

/-- Exact `k = 2` pure-shell `SHIFT` (`v_min = 0`) solution on `ZMod 27` (`nnz = 8`, `E = 6`). -/
noncomputable def pureShellShiftZ27 (z : ZMod 27) : ℝ :=
  if z.val = 1 ∨ z.val = 2 ∨ z.val = 4 ∨ z.val = 14 then -(9 / 2 : ℝ)
  else if z.val = 5 ∨ z.val = 10 ∨ z.val = 13 ∨ z.val = 20 then (9 / 2 : ℝ)
  else 0

/-- Exact `k = 2` pure-shell `V ≥ 2` (`v_min = 2`) solution on `ZMod 27` (`nnz = 12`, `E = 9`). -/
noncomputable def pureShellVGe2Z27 (z : ZMod 27) : ℝ :=
  if z.val = 1 ∨ z.val = 7 ∨ z.val = 11 ∨ z.val = 14 ∨ z.val = 17 ∨ z.val = 22 then (9 / 2 : ℝ)
  else if z.val = 5 ∨ z.val = 8 ∨ z.val = 10 ∨ z.val = 13 ∨ z.val = 16 ∨ z.val = 20 then -(9 / 2 : ℝ)
  else 0

private theorem three_pow_odd_w14 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

private theorem three_pow_ge_three_w14 (k : ℕ) (hk : 1 ≤ k) : 3 ≤ 3 ^ k := by
  calc 3 = 3 ^ 1 := (pow_one 3).symm
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk

private def dipole1Z2_w14 (n : ℕ) : ℤ :=
  if n = 2 ∨ n = 1 then 3 else if n = 5 ∨ n = 7 then -3 else 0

private def shiftZ27Z2_w14 (n : ℕ) : ℤ :=
  if n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 14 then -9
  else if n = 5 ∨ n = 10 ∨ n = 13 ∨ n = 20 then 9 else 0

private def vGe2Z27Z2_w14 (n : ℕ) : ℤ :=
  if n = 1 ∨ n = 7 ∨ n = 11 ∨ n = 14 ∨ n = 17 ∨ n = 22 then 9
  else if n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 13 ∨ n = 16 ∨ n = 20 then -9 else 0

private theorem sum_zmod_eq_range_w14 {M : ℕ} [NeZero M] {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) : ∑ z : ZMod M, f z.val = ∑ n ∈ Finset.range M, f n := by
  refine Finset.sum_nbij (fun z : ZMod M => z.val) ?_ ?_ ?_ ?_
  · intro z _; exact Finset.mem_range.mpr z.val_lt
  · intro z1 _ z2 _ h; exact ZMod.val_injective _ h
  · intro n hn
    have hlt : n < M := Finset.mem_range.mp (Finset.mem_coe.mp hn)
    refine ⟨((n : ℕ) : ZMod M), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  · intro _ _; rfl

private theorem card_zmod_filter_eq_range_w14 {M : ℕ} [NeZero M] (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun z : ZMod M => p z.val)).card = ((Finset.range M).filter p).card := by
  refine Finset.card_bij (fun (z : ZMod M) _ => z.val) ?_ ?_ ?_
  · intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.val_lt, (Finset.mem_filter.mp hz).2⟩
  · intro z1 _ z2 _ h; exact ZMod.val_injective _ h
  · intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hlt : n < M := Finset.mem_range.mp hmem.1
    let z : ZMod M := ((n : ℕ) : ZMod M)
    have hzv : z.val = n := by dsimp only [z]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hzv]; exact hmem.2⟩, hzv⟩

private theorem trueFourPointDipole_one_eq_Z2_w14 (z : ZMod 9) :
    trueFourPointDipole 1 z = (dipole1Z2_w14 z.val : ℝ) / 2 := by
  unfold trueFourPointDipole dipole1Z2_w14
  simp only [show ¬(1 = 0) by decide, show (3 ^ 1 - 1 : ℕ) = 2 by decide,
    show (2 * 3 ^ 1 - 1 : ℕ) = 5 by decide, show ((5 * 3 ^ 1 - 1) / 2 : ℕ) = 7 by decide, ↓reduceIte]
  split_ifs <;> norm_num

private theorem pureShellShiftZ27_eq_Z2_w14 (z : ZMod 27) :
    pureShellShiftZ27 z = (shiftZ27Z2_w14 z.val : ℝ) / 2 := by
  unfold pureShellShiftZ27 shiftZ27Z2_w14
  split_ifs <;> norm_num

private theorem pureShellVGe2Z27_eq_Z2_w14 (z : ZMod 27) :
    pureShellVGe2Z27 z = (vGe2Z27Z2_w14 z.val : ℝ) / 2 := by
  unfold pureShellVGe2Z27 vGe2Z27Z2_w14
  split_ifs <;> norm_num

private theorem dipole_base_zmod9_w14 (z : ZMod 9) :
    let g0 : ZMod 3 → ℝ := fun x => if x.val % 3 = 0 then 0 else 3 / 2
    let raw : ZMod 9 → ℝ := fun w =>
      if (2 * w).val % 3 = 1 then 3 * g0 (((2 * w).val / 3 : ℕ) : ZMod 3) else 0
    trueFourPointDipole 1 z - trueFourPointDipole 1 (2 * z) =
      raw z - (1 / 3 : ℝ) * ∑ j : Fin 3, raw (((z.val % 3 + j.val * 3 : ℕ) : ZMod 9)) := by
  intro g0 raw
  let rawZ2 : ℕ → ℤ := fun n =>
    if (2 * n % 9) % 3 = 1 then (if ((2 * n % 9) / 3) % 3 = 0 then 0 else 9) else 0
  have hraw : ∀ w : ZMod 9, raw w = (rawZ2 w.val : ℝ) / 2 := fun w => by
    have h2w : (2 * w).val = (2 * w.val) % 9 := by
      have hc : 2 * w = ((2 * w.val : ℕ) : ZMod 9) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    have hdiv3 : (((2 * w).val / 3 : ℕ) : ZMod 3).val % 3 = ((2 * w.val % 9) / 3) % 3 := by
      rw [h2w, ZMod.val_natCast, Nat.mod_mod]
    dsimp only [raw, rawZ2, g0]
    rw [hdiv3, h2w]; split_ifs <;> norm_num
  have h2z : (2 * z).val = (2 * z.val) % 9 := by
    have hc : 2 * z = ((2 * z.val : ℕ) : ZMod 9) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  have hZ : ∀ n ∈ Finset.range 9,
      3 * (dipole1Z2_w14 n - dipole1Z2_w14 (2 * n % 9)) =
        3 * rawZ2 n - (rawZ2 (n % 3) + rawZ2 (n % 3 + 3) + rawZ2 (n % 3 + 6)) := by decide
  have hzn := hZ z.val (Finset.mem_range.mpr z.val_lt)
  have hznR : (3 : ℝ) * ((dipole1Z2_w14 z.val : ℝ) - (dipole1Z2_w14 (2 * z.val % 9) : ℝ)) =
      3 * (rawZ2 z.val : ℝ) -
        ((rawZ2 (z.val % 3) : ℝ) + (rawZ2 (z.val % 3 + 3) : ℝ) + (rawZ2 (z.val % 3 + 6) : ℝ)) := by
    exact_mod_cast hzn
  rw [trueFourPointDipole_one_eq_Z2_w14, trueFourPointDipole_one_eq_Z2_w14, h2z, hraw,
    Fin.sum_univ_three, hraw, hraw, hraw]
  have hv0 : ((z.val % 3 + (0 : Fin 3).val * 3 : ℕ) : ZMod 9).val = z.val % 3 := by
    rw [Fin.val_zero, zero_mul, add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hv1 : ((z.val % 3 + (1 : Fin 3).val * 3 : ℕ) : ZMod 9).val = z.val % 3 + 3 := by
    rw [Fin.val_one, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hv2 : ((z.val % 3 + (2 : Fin 3).val * 3 : ℕ) : ZMod 9).val = z.val % 3 + 6 := by
    rw [Fin.val_two, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hv0, hv1, hv2]; linarith

private theorem shift_v2_zmod27_separation_w14 :
    let ps1Shift : ZMod 9 → ℝ := fun x =>
      if x.val = 2 ∨ x.val = 4 then (3 / 2 : ℝ)
      else if x.val = 1 ∨ x.val = 5 then -(3 / 2 : ℝ) else 0
    let ps1V2 : ZMod 9 → ℝ := fun x =>
      if x.val = 1 ∨ x.val = 5 then (3 / 2 : ℝ)
      else if x.val = 7 ∨ x.val = 8 then -(3 / 2 : ℝ) else 0
    (∀ x : ZMod 9, ∑ j : Fin 3, pureShellShiftZ27 (((x.val + j.val * 9 : ℕ) : ZMod 27)) = 0) ∧
    (∀ z : ZMod 27, pureShellShiftZ27 z - pureShellShiftZ27 (2 * z) =
      3 * (if z.val % 3 = 1 then ps1Shift ((z.val / 3 : ℕ) : ZMod 9) else 0)) ∧
    ((Finset.univ.filter (fun z : ZMod 27 => pureShellShiftZ27 z ≠ 0)).card = 8) ∧
    ((1 / 27 : ℝ) * ∑ z : ZMod 27, (pureShellShiftZ27 z) ^ 2 = 6) ∧
    (∀ x : ZMod 9, ∑ j : Fin 3, pureShellVGe2Z27 (((x.val + j.val * 9 : ℕ) : ZMod 27)) = 0) ∧
    (∀ z : ZMod 27, pureShellVGe2Z27 z - pureShellVGe2Z27 (2 * z) =
      3 * (if (4 * z).val % 3 = 1 then ps1V2 (((4 * z).val / 3 : ℕ) : ZMod 9) else 0)) ∧
    ((Finset.univ.filter (fun z : ZMod 27 => pureShellVGe2Z27 z ≠ 0)).card = 12) ∧
    ((1 / 27 : ℝ) * ∑ z : ZMod 27, (pureShellVGe2Z27 z) ^ 2 = 9) := by
  intro ps1Shift ps1V2
  let ps1ShiftZ2 : ℕ → ℤ := fun n =>
    if n = 2 ∨ n = 4 then 3 else if n = 1 ∨ n = 5 then -3 else 0
  let ps1V2Z2 : ℕ → ℤ := fun n =>
    if n = 1 ∨ n = 5 then 3 else if n = 7 ∨ n = 8 then -3 else 0
  have hps1S : ∀ x : ZMod 9, ps1Shift x = (ps1ShiftZ2 x.val : ℝ) / 2 := fun x => by
    dsimp only [ps1Shift, ps1ShiftZ2]; split_ifs <;> norm_num
  have hps1V : ∀ x : ZMod 9, ps1V2 x = (ps1V2Z2 x.val : ℝ) / 2 := fun x => by
    dsimp only [ps1V2, ps1V2Z2]; split_ifs <;> norm_num
  have hZ1 : ∀ n ∈ Finset.range 9, shiftZ27Z2_w14 n + shiftZ27Z2_w14 (n + 9) + shiftZ27Z2_w14 (n + 18) = 0 := by
    decide
  have hZ2 : ∀ n ∈ Finset.range 27, shiftZ27Z2_w14 n - shiftZ27Z2_w14 (2 * n % 27) =
      3 * (if n % 3 = 1 then ps1ShiftZ2 (n / 3) else 0) := by decide
  have hZ3 : ((Finset.range 27).filter (fun n => shiftZ27Z2_w14 n ≠ 0)).card = 8 := by decide
  have hZ4 : ∑ n ∈ Finset.range 27, (shiftZ27Z2_w14 n) ^ 2 = 648 := by decide
  have hZ5 : ∀ n ∈ Finset.range 9, vGe2Z27Z2_w14 n + vGe2Z27Z2_w14 (n + 9) + vGe2Z27Z2_w14 (n + 18) = 0 := by
    decide
  have hZ6 : ∀ n ∈ Finset.range 27, vGe2Z27Z2_w14 n - vGe2Z27Z2_w14 (2 * n % 27) =
      3 * (if (4 * n % 27) % 3 = 1 then ps1V2Z2 ((4 * n % 27) / 3) else 0) := by decide
  have hZ7 : ((Finset.range 27).filter (fun n => vGe2Z27Z2_w14 n ≠ 0)).card = 12 := by decide
  have hZ8 : ∑ n ∈ Finset.range 27, (vGe2Z27Z2_w14 n) ^ 2 = 972 := by decide
  have h2z27 : ∀ z : ZMod 27, (2 * z).val = (2 * z.val) % 27 := fun z => by
    have hc : 2 * z = ((2 * z.val : ℕ) : ZMod 27) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  have h4z27 : ∀ z : ZMod 27, (4 * z).val = (4 * z.val) % 27 := fun z => by
    have hc : 4 * z = ((4 * z.val : ℕ) : ZMod 27) := by push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Fin.sum_univ_three, pureShellShiftZ27_eq_Z2_w14, pureShellShiftZ27_eq_Z2_w14, pureShellShiftZ27_eq_Z2_w14]
    have hx := x.val_lt
    have hv0 : ((x.val + (0 : Fin 3).val * 9 : ℕ) : ZMod 27).val = x.val := by
      rw [Fin.val_zero, zero_mul, add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv1 : ((x.val + (1 : Fin 3).val * 9 : ℕ) : ZMod 27).val = x.val + 9 := by
      rw [Fin.val_one, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv2 : ((x.val + (2 : Fin 3).val * 9 : ℕ) : ZMod 27).val = x.val + 18 := by
      rw [Fin.val_two, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hv0, hv1, hv2]
    have hR : (shiftZ27Z2_w14 x.val : ℝ) + (shiftZ27Z2_w14 (x.val + 9) : ℝ) + (shiftZ27Z2_w14 (x.val + 18) : ℝ) = 0 := by
      exact_mod_cast hZ1 x.val (Finset.mem_range.mpr hx)
    linarith
  · intro z
    rw [pureShellShiftZ27_eq_Z2_w14, pureShellShiftZ27_eq_Z2_w14, h2z27, hps1S]
    have hdv : ((z.val / 3 : ℕ) : ZMod 9).val = z.val / 3 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := z.val_lt; omega)]
    rw [hdv]
    have h := hZ2 z.val (Finset.mem_range.mpr z.val_lt)
    by_cases hm : z.val % 3 = 1
    · simp only [hm, ↓reduceIte] at h ⊢
      have hR : (shiftZ27Z2_w14 z.val : ℝ) - (shiftZ27Z2_w14 (2 * z.val % 27) : ℝ) =
          3 * (ps1ShiftZ2 (z.val / 3) : ℝ) := by exact_mod_cast h
      linarith
    · simp only [hm, ↓reduceIte, mul_zero] at h ⊢
      have hR : (shiftZ27Z2_w14 z.val : ℝ) - (shiftZ27Z2_w14 (2 * z.val % 27) : ℝ) = 0 := by
        exact_mod_cast h
      linarith
  · have hfilt : Finset.univ.filter (fun z : ZMod 27 => pureShellShiftZ27 z ≠ 0) =
        Finset.univ.filter (fun z : ZMod 27 => shiftZ27Z2_w14 z.val ≠ 0) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pureShellShiftZ27_eq_Z2_w14]
      constructor <;> intro h h0
      · apply h; rw [h0]; norm_num
      · apply h; have : (shiftZ27Z2_w14 z.val : ℝ) = 0 := by linarith
        exact_mod_cast this
    rw [hfilt, card_zmod_filter_eq_range_w14 (fun n => shiftZ27Z2_w14 n ≠ 0), hZ3]
  · simp_rw [pureShellShiftZ27_eq_Z2_w14, div_pow, ← Finset.sum_div]
    rw [sum_zmod_eq_range_w14 (fun n => ((shiftZ27Z2_w14 n : ℝ) ^ 2))]
    have hR : ∑ n ∈ Finset.range 27, (shiftZ27Z2_w14 n : ℝ) ^ 2 = 648 := by exact_mod_cast hZ4
    rw [hR]; norm_num
  · intro x
    rw [Fin.sum_univ_three, pureShellVGe2Z27_eq_Z2_w14, pureShellVGe2Z27_eq_Z2_w14, pureShellVGe2Z27_eq_Z2_w14]
    have hx := x.val_lt
    have hv0 : ((x.val + (0 : Fin 3).val * 9 : ℕ) : ZMod 27).val = x.val := by
      rw [Fin.val_zero, zero_mul, add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv1 : ((x.val + (1 : Fin 3).val * 9 : ℕ) : ZMod 27).val = x.val + 9 := by
      rw [Fin.val_one, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv2 : ((x.val + (2 : Fin 3).val * 9 : ℕ) : ZMod 27).val = x.val + 18 := by
      rw [Fin.val_two, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hv0, hv1, hv2]
    have hR : (vGe2Z27Z2_w14 x.val : ℝ) + (vGe2Z27Z2_w14 (x.val + 9) : ℝ) + (vGe2Z27Z2_w14 (x.val + 18) : ℝ) = 0 := by
      exact_mod_cast hZ5 x.val (Finset.mem_range.mpr hx)
    linarith
  · intro z
    rw [pureShellVGe2Z27_eq_Z2_w14, pureShellVGe2Z27_eq_Z2_w14, h2z27, h4z27, hps1V]
    have hdv : (((4 * z.val % 27) / 3 : ℕ) : ZMod 9).val = (4 * z.val % 27) / 3 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hdv]
    have h := hZ6 z.val (Finset.mem_range.mpr z.val_lt)
    by_cases hm : (4 * z.val % 27) % 3 = 1
    · simp only [hm, ↓reduceIte] at h ⊢
      have hR : (vGe2Z27Z2_w14 z.val : ℝ) - (vGe2Z27Z2_w14 (2 * z.val % 27) : ℝ) =
          3 * (ps1V2Z2 ((4 * z.val % 27) / 3) : ℝ) := by exact_mod_cast h
      linarith
    · simp only [hm, ↓reduceIte, mul_zero] at h ⊢
      have hR : (vGe2Z27Z2_w14 z.val : ℝ) - (vGe2Z27Z2_w14 (2 * z.val % 27) : ℝ) = 0 := by
        exact_mod_cast h
      linarith
  · have hfilt : Finset.univ.filter (fun z : ZMod 27 => pureShellVGe2Z27 z ≠ 0) =
        Finset.univ.filter (fun z : ZMod 27 => vGe2Z27Z2_w14 z.val ≠ 0) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, pureShellVGe2Z27_eq_Z2_w14]
      constructor <;> intro h h0
      · apply h; rw [h0]; norm_num
      · apply h; have : (vGe2Z27Z2_w14 z.val : ℝ) = 0 := by linarith
        exact_mod_cast this
    rw [hfilt, card_zmod_filter_eq_range_w14 (fun n => vGe2Z27Z2_w14 n ≠ 0), hZ7]
  · simp_rw [pureShellVGe2Z27_eq_Z2_w14, div_pow, ← Finset.sum_div]
    rw [sum_zmod_eq_range_w14 (fun n => ((vGe2Z27Z2_w14 n : ℝ) ^ 2))]
    have hR : ∑ n ∈ Finset.range 27, (vGe2Z27Z2_w14 n : ℝ) ^ 2 = 972 := by exact_mod_cast hZ8
    rw [hR]; norm_num

private theorem dipole_props_w14 :
    ∀ k : ℕ, 1 ≤ k →
      (∀ x : ZMod (3 ^ k),
        ∑ j : Fin 3, trueFourPointDipole k (((x.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0) ∧
      (∀ z : ZMod (3 ^ (k + 1)), z.val % 3 = 0 → trueFourPointDipole k z = 0) ∧
      ((Finset.univ.filter (fun z : ZMod (3 ^ (k + 1)) => trueFourPointDipole k z ≠ 0)).card = 4) ∧
      ((1 / ((3 ^ (k + 1) : ℕ) : ℝ)) * ∑ z : ZMod (3 ^ (k + 1)), (trueFourPointDipole k z) ^ 2 =
        ((3 ^ (k - 1) : ℕ) : ℝ)) := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have h3ge : 3 ≤ 3 ^ k := three_pow_ge_three_w14 k hk
    have h3odd : 3 ^ k % 2 = 1 := three_pow_odd_w14 k
    have h3p : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    let b1 : ℕ := (3 ^ k - 1) / 2
    let z1 : ℕ := 3 ^ k - 1
    let z2 : ℕ := 2 * 3 ^ k - 1
    let b2 : ℕ := (5 * 3 ^ k - 1) / 2
    let amp : ℝ := (-1 : ℝ) ^ (k - 1) * ((3 ^ k : ℕ) : ℝ) / 2
    have hamp_ne : amp ≠ 0 := by
      dsimp only [amp]
      have h1 : (-1 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2 : ((3 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
      positivity
    have hord : b1 < z1 ∧ z1 < z2 ∧ z2 < b2 ∧ b2 < 3 ^ (k + 1) := by
      dsimp only [b1, z1, z2, b2]; omega
    have hb2_eq : b2 = b1 + 2 * 3 ^ k := by dsimp only [b1, b2]; omega
    have hz2_eq : z2 = z1 + 3 ^ k := by dsimp only [z1, z2]; omega
    have hb1_lt : b1 < 3 ^ k := by dsimp only [b1]; omega
    have hz1_lt : z1 < 3 ^ k := by dsimp only [z1]; omega
    have hdip : ∀ z : ZMod (3 ^ (k + 1)),
        trueFourPointDipole k z =
          if z.val = z1 ∨ z.val = b1 then amp else if z.val = z2 ∨ z.val = b2 then -amp else 0 := fun z => by
      unfold trueFourPointDipole; simp only [hk0, ↓reduceIte]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      rw [Fin.sum_univ_three]
      have hval : ∀ j : Fin 3, (((x.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))).val = x.val + j.val * 3 ^ k := by
        intro j
        have hlt : x.val + j.val * 3 ^ k < 3 ^ (k + 1) := by
          have := x.val_lt; have := j.isLt; nlinarith
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hdip, hdip, hdip, hval 0, hval 1, hval 2]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, one_mul, add_zero]
      by_cases hxb : x.val = b1
      · have h1ne : b1 + 3 ^ k ≠ z1 ∧ b1 + 3 ^ k ≠ b1 ∧ b1 + 3 ^ k ≠ z2 ∧ b1 + 3 ^ k ≠ b2 := by omega
        have h2eq : b1 + 2 * 3 ^ k = b2 := by omega
        have h2ne1 : b2 ≠ z1 := by omega
        have h2ne2 : b2 ≠ b1 := by omega
        simp only [hxb, h1ne.1, h1ne.2.1, h1ne.2.2.1, h1ne.2.2.2, h2eq, h2ne1, h2ne2,
          or_true, or_self, ↓reduceIte]; ring
      · by_cases hxz : x.val = z1
        · have h1eq : z1 + 3 ^ k = z2 := by omega
          have h1ne1 : z2 ≠ z1 := by omega
          have h1ne2 : z2 ≠ b1 := by omega
          have h2ne : z1 + 2 * 3 ^ k ≠ z1 ∧ z1 + 2 * 3 ^ k ≠ b1 ∧
              z1 + 2 * 3 ^ k ≠ z2 ∧ z1 + 2 * 3 ^ k ≠ b2 := by omega
          simp only [hxz, h1eq, h1ne1, h1ne2, h2ne.1, h2ne.2.1, h2ne.2.2.1, h2ne.2.2.2,
            true_or, or_self, ↓reduceIte]; ring
        · have hall0 : x.val ≠ z1 ∧ x.val ≠ b1 ∧ x.val ≠ z2 ∧ x.val ≠ b2 := by
            have := x.val_lt; omega
          have hall1 : x.val + 3 ^ k ≠ z1 ∧ x.val + 3 ^ k ≠ b1 ∧
              x.val + 3 ^ k ≠ z2 ∧ x.val + 3 ^ k ≠ b2 := by
            have := x.val_lt; omega
          have hall2 : x.val + 2 * 3 ^ k ≠ z1 ∧ x.val + 2 * 3 ^ k ≠ b1 ∧
              x.val + 2 * 3 ^ k ≠ z2 ∧ x.val + 2 * 3 ^ k ≠ b2 := by
            have := x.val_lt; omega
          simp only [hall0.1, hall0.2.1, hall0.2.2.1, hall0.2.2.2,
            hall1.1, hall1.2.1, hall1.2.2.1, hall1.2.2.2,
            hall2.1, hall2.2.1, hall2.2.2.1, hall2.2.2.2, or_self, ↓reduceIte]; norm_num
    · intro z hz3
      have h3dvd : 3 ∣ 3 ^ k := by
        have hk1 : k = (k - 1) + 1 := by omega
        rw [hk1, pow_succ']; exact dvd_mul_right 3 _
      obtain ⟨c, hc⟩ := h3dvd
      have hne : z.val ≠ z1 ∧ z.val ≠ b1 ∧ z.val ≠ z2 ∧ z.val ≠ b2 := by
        dsimp only [z1, b1, z2, b2]; omega
      rw [hdip]
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, or_self, ↓reduceIte]
    · let S : Finset (ZMod (3 ^ (k + 1))) :=
        {((b1 : ℕ) : ZMod (3 ^ (k + 1))), ((z1 : ℕ) : ZMod (3 ^ (k + 1))),
         ((z2 : ℕ) : ZMod (3 ^ (k + 1))), ((b2 : ℕ) : ZMod (3 ^ (k + 1)))}
      have hval_pt : ∀ n : ℕ, n < 3 ^ (k + 1) → ((n : ℕ) : ZMod (3 ^ (k + 1))).val = n := fun n hn => by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
      have hfilt : Finset.univ.filter (fun z : ZMod (3 ^ (k + 1)) => trueFourPointDipole k z ≠ 0) = S := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_singleton, hdip]
        have hiff : ∀ n : ℕ, n < 3 ^ (k + 1) → (z = ((n : ℕ) : ZMod (3 ^ (k + 1))) ↔ z.val = n) := fun n hn =>
          ⟨fun h => by rw [h, hval_pt n hn], fun h => ZMod.val_injective _ (by rw [h, hval_pt n hn])⟩
        rw [hiff b1 (by omega), hiff z1 (by omega), hiff z2 (by omega), hiff b2 (by omega)]
        by_cases h1 : z.val = z1 ∨ z.val = b1
        · simp only [h1, ↓reduceIte]; rcases h1 with h | h <;> simp [h, hamp_ne]
        · by_cases h2 : z.val = z2 ∨ z.val = b2
          · simp only [h1, h2, ↓reduceIte]; rcases h2 with h | h <;> simp [h, neg_ne_zero.mpr hamp_ne]
          · simp only [h1, h2, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
            tauto
      rw [hfilt]
      have hne_pt : ∀ m n : ℕ, m < 3 ^ (k + 1) → n < 3 ^ (k + 1) → m ≠ n →
          ((m : ℕ) : ZMod (3 ^ (k + 1))) ≠ ((n : ℕ) : ZMod (3 ^ (k + 1))) := fun m n hm hn hne h =>
        hne (by have := congrArg ZMod.val h; rwa [hval_pt m hm, hval_pt n hn] at this)
      dsimp only [S]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact hne_pt z2 b2 (by omega) (by omega) (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pt z1 z2 (by omega) (by omega) (by omega), hne_pt z1 b2 (by omega) (by omega) (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pt b1 z1 (by omega) (by omega) (by omega),
          hne_pt b1 z2 (by omega) (by omega) (by omega), hne_pt b1 b2 (by omega) (by omega) (by omega)⟩
    · let S : Finset (ZMod (3 ^ (k + 1))) :=
        {((b1 : ℕ) : ZMod (3 ^ (k + 1))), ((z1 : ℕ) : ZMod (3 ^ (k + 1))),
         ((z2 : ℕ) : ZMod (3 ^ (k + 1))), ((b2 : ℕ) : ZMod (3 ^ (k + 1)))}
      have hval_pt : ∀ n : ℕ, n < 3 ^ (k + 1) → ((n : ℕ) : ZMod (3 ^ (k + 1))).val = n := fun n hn => by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
      have hne_pt : ∀ m n : ℕ, m < 3 ^ (k + 1) → n < 3 ^ (k + 1) → m ≠ n →
          ((m : ℕ) : ZMod (3 ^ (k + 1))) ≠ ((n : ℕ) : ZMod (3 ^ (k + 1))) := fun m n hm hn hne h =>
        hne (by have := congrArg ZMod.val h; rwa [hval_pt m hm, hval_pt n hn] at this)
      have hsub : ∑ z ∈ S, (trueFourPointDipole k z) ^ 2 =
          ∑ z : ZMod (3 ^ (k + 1)), (trueFourPointDipole k z) ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hnot : z.val ≠ z1 ∧ z.val ≠ b1 ∧ z.val ≠ z2 ∧ z.val ≠ b2 := by
          dsimp only [S] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
          refine ⟨fun h => hz.2.1 (ZMod.val_injective _ (by rw [h, hval_pt z1 (by omega)])),
            fun h => hz.1 (ZMod.val_injective _ (by rw [h, hval_pt b1 (by omega)])),
            fun h => hz.2.2.1 (ZMod.val_injective _ (by rw [h, hval_pt z2 (by omega)])),
            fun h => hz.2.2.2 (ZMod.val_injective _ (by rw [h, hval_pt b2 (by omega)]))⟩
        rw [hdip]
        simp only [hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, or_self, ↓reduceIte, sq, mul_zero]
      rw [← hsub]
      dsimp only [S]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · have hsq_each :
            (trueFourPointDipole k ((b1 : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 = amp ^ 2 ∧
            (trueFourPointDipole k ((z1 : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 = amp ^ 2 ∧
            (trueFourPointDipole k ((z2 : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 = amp ^ 2 ∧
            (trueFourPointDipole k ((b2 : ℕ) : ZMod (3 ^ (k + 1)))) ^ 2 = amp ^ 2 := by
          simp only [hdip, hval_pt b1 (by omega), hval_pt z1 (by omega), hval_pt z2 (by omega),
            hval_pt b2 (by omega), ↓reduceIte, or_true, true_or,
            show ¬(z2 = z1 ∨ z2 = b1) by omega, show ¬(b2 = z1 ∨ b2 = b1) by omega]
          exact ⟨trivial, trivial, neg_sq amp, neg_sq amp⟩
        rw [hsq_each.1, hsq_each.2.1, hsq_each.2.2.1, hsq_each.2.2.2]
        have hamp_sq : amp ^ 2 = (((3 ^ k : ℕ) : ℝ) ^ 2) / 4 := by
          dsimp only [amp]
          have hm1 : ((-1 : ℝ) ^ (k - 1)) ^ 2 = 1 := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          calc ((-1 : ℝ) ^ (k - 1) * ((3 ^ k : ℕ) : ℝ) / 2) ^ 2
              = ((-1 : ℝ) ^ (k - 1)) ^ 2 * (((3 ^ k : ℕ) : ℝ) ^ 2) / 4 := by ring
            _ = (((3 ^ k : ℕ) : ℝ) ^ 2) / 4 := by rw [hm1, one_mul]
        rw [show amp ^ 2 + (amp ^ 2 + (amp ^ 2 + amp ^ 2)) = 4 * amp ^ 2 by ring, hamp_sq]
        have h3k_sq : 3 ^ k * 3 ^ k = 3 ^ (k + 1) * 3 ^ (k - 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        have hcast : ((3 ^ k : ℕ) : ℝ) ^ 2 = ((3 ^ (k + 1) : ℕ) : ℝ) * ((3 ^ (k - 1) : ℕ) : ℝ) := by
          rw [sq]; exact_mod_cast h3k_sq
        have h3ne : ((3 ^ (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hcast]; field_simp [h3ne]
      · simp only [Finset.mem_singleton]; exact hne_pt z2 b2 (by omega) (by omega) (by omega)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pt z1 z2 (by omega) (by omega) (by omega), hne_pt z1 b2 (by omega) (by omega) (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_pt b1 z1 (by omega) (by omega) (by omega),
          hne_pt b1 z2 (by omega) (by omega) (by omega), hne_pt b1 b2 (by omega) (by omega) (by omega)⟩

private theorem dipole_telescoping_w14 :
    ∀ k : ℕ, 1 ≤ k → ∀ z : ZMod (3 ^ (k + 2)),
      trueFourPointDipole (k + 1) z - trueFourPointDipole (k + 1) (2 * z) =
        3 * (if (2 * z).val % 3 = 1 then
          trueFourPointDipole k (((2 * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0) := by
    intro k hk z
    have hk0 : k ≠ 0 := by omega
    have hk1_0 : k + 1 ≠ 0 := by omega
    have h3ge : 3 ≤ 3 ^ k := three_pow_ge_three_w14 k hk
    have h3odd : 3 ^ k % 2 = 1 := three_pow_odd_w14 k
    have h3odd1 : 3 ^ (k + 1) % 2 = 1 := three_pow_odd_w14 (k + 1)
    have h3p1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    have h3p2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
    have h2z_val : (2 * z).val = (2 * z.val) % 3 ^ (k + 2) := by
      have hc : 2 * z = ((2 * z.val : ℕ) : ZMod (3 ^ (k + 2))) := by push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    have hz_lt : z.val < 3 ^ (k + 2) := z.val_lt
    have h2z_cases : (2 * z.val < 3 ^ (k + 2) ∧ (2 * z).val = 2 * z.val) ∨
        (3 ^ (k + 2) ≤ 2 * z.val ∧ (2 * z).val = 2 * z.val - 3 ^ (k + 2)) := by
      rw [h2z_val]
      by_cases hlt : 2 * z.val < 3 ^ (k + 2)
      · left; exact ⟨hlt, Nat.mod_eq_of_lt hlt⟩
      · right
        have hge : 3 ^ (k + 2) ≤ 2 * z.val := Nat.le_of_not_lt hlt
        have hsub : 2 * z.val = 3 ^ (k + 2) + (2 * z.val - 3 ^ (k + 2)) := by omega
        have hlt2 : 2 * z.val - 3 ^ (k + 2) < 3 ^ (k + 2) := by omega
        refine ⟨hge, ?_⟩
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    have hdiv_lt : (2 * z).val / 3 < 3 ^ (k + 1) := by have := (2 * z).val_lt; omega
    have hdiv_val : (((2 * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1))).val = (2 * z).val / 3 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
    -- Set the 4 points at level k and level k+1
    let b1 : ℕ := (3 ^ k - 1) / 2
    let z1 : ℕ := 3 ^ k - 1
    let z2 : ℕ := 2 * 3 ^ k - 1
    let b2 : ℕ := (5 * 3 ^ k - 1) / 2
    let b1' : ℕ := (3 ^ (k + 1) - 1) / 2
    let z1' : ℕ := 3 ^ (k + 1) - 1
    let z2' : ℕ := 2 * 3 ^ (k + 1) - 1
    let b2' : ℕ := (5 * 3 ^ (k + 1) - 1) / 2
    let amp : ℝ := (-1 : ℝ) ^ (k - 1) * ((3 ^ k : ℕ) : ℝ) / 2
    let amp' : ℝ := (-1 : ℝ) ^ k * ((3 ^ (k + 1) : ℕ) : ℝ) / 2
    have hamp_rel : amp' = -3 * amp := by
      dsimp only [amp, amp']
      have hk_eq : k = (k - 1) + 1 := by omega
      have hneg : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
        conv_lhs => rw [hk_eq, pow_succ]
        ring
      rw [hneg, h3p1]; push_cast; ring
    have h3k_dvd : 3 ∣ 3 ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      rw [hk1, pow_succ']; exact dvd_mul_right 3 _
    obtain ⟨c3, hc3⟩ := h3k_dvd
    unfold trueFourPointDipole
    simp only [hk0, hk1_0, ↓reduceIte, hdiv_val, Nat.add_sub_cancel]
    change (if z.val = z1' ∨ z.val = b1' then amp' else if z.val = z2' ∨ z.val = b2' then -amp' else 0) -
        (if (2 * z).val = z1' ∨ (2 * z).val = b1' then amp'
          else if (2 * z).val = z2' ∨ (2 * z).val = b2' then -amp' else 0) =
      3 * (if (2 * z).val % 3 = 1 then
          if (2 * z).val / 3 = z1 ∨ (2 * z).val / 3 = b1 then amp
          else if (2 * z).val / 3 = z2 ∨ (2 * z).val / 3 = b2 then -amp else 0
        else 0)
    -- Case split on the 6 active points: b1', b2', z1', z2', and the two preimages of b1', b2'!
    by_cases hz_b1 : z.val = b1'
    · have h2z : (2 * z).val = z1' := by dsimp only [b1', z1'] at *; omega
      have hne1 : z1' % 3 ≠ 1 := by dsimp only [z1']; omega
      simp only [hz_b1, h2z, hne1, or_true, true_or, ↓reduceIte, sub_self, mul_zero]
    · by_cases hz_b2 : z.val = b2'
      · have h2z : (2 * z).val = z2' := by dsimp only [b2', z2'] at *; omega
        have hne1 : ¬(b2' = z1' ∨ b2' = b1') := by dsimp only [b1', z1', b2']; omega
        have hne2 : ¬(z2' = z1' ∨ z2' = b1') := by dsimp only [b1', z1', z2']; omega
        have hm1 : z2' % 3 ≠ 1 := by dsimp only [z2']; omega
        simp only [hz_b2, h2z, hne1, hne2, hm1, or_true, true_or, ↓reduceIte, sub_self, mul_zero]
      · by_cases hz_z1 : z.val = z1'
        · have h2z : (2 * z).val = 3 * z2 + 1 := by dsimp only [z1', z2] at *; omega
          have hne2 : ¬((2 * z).val = z1' ∨ (2 * z).val = b1') ∧
              ¬((2 * z).val = z2' ∨ (2 * z).val = b2') := by
            dsimp only [b1', z1', z2', b2', z2] at *; omega
          have hm : (2 * z).val % 3 = 1 := by rw [h2z]; omega
          have hd : (2 * z).val / 3 = z2 := by rw [h2z]; omega
          have hne_z2 : ¬(z2 = z1 ∨ z2 = b1) := by dsimp only [z1, b1, z2]; omega
          simp only [hz_z1, hne2.1, hne2.2, hm, hd, hne_z2, true_or, ↓reduceIte, sub_zero]
          linarith
        · by_cases hz_z2 : z.val = z2'
          · have h2z : (2 * z).val = 3 * z1 + 1 := by dsimp only [z2', z1] at *; omega
            have hne1 : ¬(z2' = z1' ∨ z2' = b1') := by dsimp only [z1', b1', z2']; omega
            have hne2 : ¬((2 * z).val = z1' ∨ (2 * z).val = b1') ∧
                ¬((2 * z).val = z2' ∨ (2 * z).val = b2') := by
              dsimp only [b1', z1', z2', b2', z1] at *; omega
            have hm : (2 * z).val % 3 = 1 := by rw [h2z]; omega
            have hd : (2 * z).val / 3 = z1 := by rw [h2z]; omega
            simp only [hz_z2, hne1, hne2.1, hne2.2, hm, hd, true_or, ↓reduceIte, sub_zero]
            linarith
          · -- Now z is NOT in {b1', b2', z1', z2'}, so LHS = -d(2z)!
            have hz_out : ¬(z.val = z1' ∨ z.val = b1') ∧ ¬(z.val = z2' ∨ z.val = b2') :=
              ⟨fun h => h.elim hz_z1 hz_b1, fun h => h.elim hz_z2 hz_b2⟩
            simp only [hz_out.1, hz_out.2, ↓reduceIte, zero_sub]
            by_cases h2b1 : (2 * z).val = b1'
            · have hm : b1' % 3 = 1 := by dsimp only [b1']; omega
              have hd : b1' / 3 = b1 := by dsimp only [b1', b1]; omega
              simp only [h2b1, hm, hd, or_true, ↓reduceIte]; linarith
            · by_cases h2b2 : (2 * z).val = b2'
              · have hne1 : ¬(b2' = z1' ∨ b2' = b1') := by dsimp only [z1', b1', b2']; omega
                have hm : b2' % 3 = 1 := by dsimp only [b2']; omega
                have hd : b2' / 3 = b2 := by dsimp only [b2', b2]; omega
                have hne_b2 : ¬(b2 = z1 ∨ b2 = b1) := by dsimp only [z1, b1, b2]; omega
                simp only [h2b2, hne1, hm, hd, hne_b2, or_true, ↓reduceIte]; linarith
              · -- Neither z nor 2z hits any active point: both sides are 0!
                have h2ne_z1' : (2 * z).val ≠ z1' := by dsimp only [b1', z1'] at *; omega
                have h2ne_z2' : (2 * z).val ≠ z2' := by dsimp only [b2', z2'] at *; omega
                have h2_out : ¬((2 * z).val = z1' ∨ (2 * z).val = b1') ∧
                    ¬((2 * z).val = z2' ∨ (2 * z).val = b2') :=
                  ⟨fun h => h.elim h2ne_z1' h2b1, fun h => h.elim h2ne_z2' h2b2⟩
                simp only [h2_out.1, h2_out.2, ↓reduceIte, neg_zero]
                by_cases hm : (2 * z).val % 3 = 1
                · simp only [hm, ↓reduceIte]
                  have hdiv_out : ¬((2 * z).val / 3 = z1 ∨ (2 * z).val / 3 = b1) ∧
                      ¬((2 * z).val / 3 = z2 ∨ (2 * z).val / 3 = b2) := by
                    dsimp only [b1, z1, z2, b2, b1', z1', z2', b2'] at *
                    omega
                  simp only [hdiv_out.1, hdiv_out.2, ↓reduceIte, mul_zero]
                · simp only [hm, ↓reduceIte, mul_zero]

private theorem dipole_unique_vmin_w14 :
    ∀ v_min : ℕ,
      (∀ k : ℕ, 1 ≤ k → ∀ z : ZMod (3 ^ (k + 2)),
        trueFourPointDipole (k + 1) z - trueFourPointDipole (k + 1) (2 * z) =
          3 * (if ((2 : ZMod (3 ^ (k + 2))) ^ v_min * z).val % 3 = 1 then
            trueFourPointDipole k ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
          else 0)) ↔ v_min = 1 := by
    intro v_min
    constructor
    · intro hall
      -- Test k = v_min + 1 (so 2^(v_min+1) < 3^(k+1)) at z = 3^(k+1) - 1!
      let k : ℕ := v_min + 1
      have hk : 1 ≤ k := by omega
      have h3p1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      have h3p2 : 3 ^ (k + 2) = 3 * 3 ^ (k + 1) := pow_succ' 3 (k + 1)
      have h3ge : 3 ≤ 3 ^ k := three_pow_ge_three_w14 k hk
      have h3odd : 3 ^ k % 2 = 1 := three_pow_odd_w14 k
      let z : ZMod (3 ^ (k + 2)) := ((3 ^ (k + 1) - 1 : ℕ) : ZMod (3 ^ (k + 2)))
      have hz_val : z.val = 3 ^ (k + 1) - 1 := by
        dsimp only [z]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hspec := hall k hk z
      -- On the LHS, d(k+1, z) - d(k+1, 2z) = amp' ≠ 0!
      have hlhs_ne : trueFourPointDipole (k + 1) z - trueFourPointDipole (k + 1) (2 * z) ≠ 0 := by
        rw [dipole_telescoping_w14 k hk z]
        have h2z_val : (2 * z).val = 2 * 3 ^ (k + 1) - 2 := by
          have hc : 2 * z = ((2 * (3 ^ (k + 1) - 1) : ℕ) : ZMod (3 ^ (k + 2))) := by
            dsimp only [z]; push_cast; rfl
          rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; omega
        have hm1 : (2 * z).val % 3 = 1 := by rw [h2z_val]; omega
        have hd : (2 * z).val / 3 = 2 * 3 ^ k - 1 := by rw [h2z_val]; omega
        have hdv : (((2 * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1))).val = 2 * 3 ^ k - 1 := by
          rw [hd, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        simp only [hm1, ↓reduceIte]
        unfold trueFourPointDipole
        simp only [show k ≠ 0 by omega, hdv, ↓reduceIte,
          show ¬(2 * 3 ^ k - 1 = 3 ^ k - 1 ∨ 2 * 3 ^ k - 1 = (3 ^ k - 1) / 2) by omega, true_or]
        have h1 : (-1 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : ((3 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
        intro h0
        have : (-1 : ℝ) ^ (k - 1) * ((3 ^ k : ℕ) : ℝ) = 0 := by linarith
        exact mul_ne_zero h1 h2 this
      -- Hence the RHS must be nonzero, so w := (2^v_min * z).val satisfies w % 3 = 1 AND w / 3 ∈ {b1, z1, z2, b2}!
      let w : ZMod (3 ^ (k + 2)) := (2 : ZMod (3 ^ (k + 2))) ^ v_min * z
      have hw_act : w.val % 3 = 1 ∧
          (w.val / 3 = 3 ^ k - 1 ∨ w.val / 3 = (3 ^ k - 1) / 2 ∨
           w.val / 3 = 2 * 3 ^ k - 1 ∨ w.val / 3 = (5 * 3 ^ k - 1) / 2) := by
        by_contra hnot
        have hrhs0 : 3 * (if w.val % 3 = 1 then
            trueFourPointDipole k ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0) = 0 := by
          by_cases hm : w.val % 3 = 1
          · simp only [hm, ↓reduceIte]
            have hdv : ((w.val / 3 : ℕ) : ZMod (3 ^ (k + 1))).val = w.val / 3 := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := w.val_lt; omega)]
            have hne4 : ¬(w.val / 3 = 3 ^ k - 1 ∨ w.val / 3 = (3 ^ k - 1) / 2) ∧
                ¬(w.val / 3 = 2 * 3 ^ k - 1 ∨ w.val / 3 = (5 * 3 ^ k - 1) / 2) := by tauto
            unfold trueFourPointDipole
            simp only [show k ≠ 0 by omega, hdv, hne4.1, hne4.2, ↓reduceIte, mul_zero]
          · simp only [hm, ↓reduceIte, mul_zero]
        exact hlhs_ne (hspec.trans hrhs0)
      -- Therefore 2 * w ≡ -4 or -1 (mod 3^(k+1))!
      have h2w_mod : (2 * w.val + 4) % 3 ^ (k + 1) = 0 ∨ (2 * w.val + 1) % 3 ^ (k + 1) = 0 := by
        have hw_eq : w.val = 3 * (w.val / 3) + 1 := by omega
        rcases hw_act.2 with h | h | h | h
        · left; rw [hw_eq, h]; have : 2 * (3 * (3 ^ k - 1) + 1) + 4 = 2 * 3 ^ (k + 1) := by omega
          rw [this, Nat.mul_mod_left]
        · right; rw [hw_eq, h]; have : 2 * (3 * ((3 ^ k - 1) / 2) + 1) + 1 = 3 ^ (k + 1) := by omega
          rw [this, Nat.mod_self]
        · left; rw [hw_eq, h]; have : 2 * (3 * (2 * 3 ^ k - 1) + 1) + 4 = 4 * 3 ^ (k + 1) := by omega
          rw [this, Nat.mul_mod_left]
        · right; rw [hw_eq, h]; have : 2 * (3 * ((5 * 3 ^ k - 1) / 2) + 1) + 1 = 5 * 3 ^ (k + 1) := by omega
          rw [this, Nat.mul_mod_left]
      -- Meanwhile in ZMod (3^(k+1)), z = -1, so 2 * w = -2^(v_min + 1)!
      have h2w_neg : (2 * w.val + 2 ^ (v_min + 1)) % 3 ^ (k + 1) = 0 := by
        have hdvd : 3 ^ (k + 1) ∣ 3 ^ (k + 2) := Nat.pow_dvd_pow 3 (by omega)
        have hcast_w : ((w.val : ℕ) : ZMod (3 ^ (k + 1))) = -((2 : ZMod (3 ^ (k + 1))) ^ v_min) := by
          have h1 : ZMod.castHom hdvd (ZMod (3 ^ (k + 1))) w =
              (2 : ZMod (3 ^ (k + 1))) ^ v_min * ZMod.castHom hdvd (ZMod (3 ^ (k + 1))) z := by
            dsimp only [w]; simp only [map_mul, map_pow, map_ofNat]
          have hcw : ZMod.castHom hdvd (ZMod (3 ^ (k + 1))) w = ((w.val : ℕ) : ZMod (3 ^ (k + 1))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val w]
            exact map_natCast _ _
          have hcz : ZMod.castHom hdvd (ZMod (3 ^ (k + 1))) z = -1 := by
            dsimp only [z]; rw [map_natCast]
            have h1 : ((3 ^ (k + 1) - 1 : ℕ) : ZMod (3 ^ (k + 1))) + ((1 : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
              rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
            rw [Nat.cast_one] at h1
            linear_combination h1
          rw [hcw, hcz, mul_neg_one] at h1; exact h1
        have hzero : ((2 * w.val + 2 ^ (v_min + 1) : ℕ) : ZMod (3 ^ (k + 1))) = 0 := by
          push_cast; rw [hcast_w, pow_succ']; ring
        have hv := congrArg ZMod.val hzero
        rwa [ZMod.val_natCast, ZMod.val_zero] at hv
      -- Compare 2^(v_min+1) with 4 or 1 mod 3^(k+1), using 2^(v_min+1) < 3^(k+1)!
      have hlt_pow : 2 ^ (v_min + 1) < 3 ^ (k + 1) := by
        have h1 : 2 ^ (v_min + 1) < 3 ^ (v_min + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
        have h2 : 3 ^ (v_min + 1) < 3 ^ (k + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        exact lt_trans h1 h2
      have hge4 : 4 < 3 ^ (k + 1) := by omega
      have hpow_ge2 : 2 ≤ 2 ^ (v_min + 1) := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (v_min + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hmod_cancel : ∀ c : ℕ, (2 * w.val + c) % 3 ^ (k + 1) = 0 →
          2 ^ (v_min + 1) % 3 ^ (k + 1) = c % 3 ^ (k + 1) := by
        intro c hc
        have hz1 : ((2 * w.val + 2 ^ (v_min + 1) : ℕ) : ZMod (3 ^ (k + 1))) = 0 :=
          ZMod.val_injective _ (by rw [ZMod.val_natCast, ZMod.val_zero]; exact h2w_neg)
        have hz2 : ((2 * w.val + c : ℕ) : ZMod (3 ^ (k + 1))) = 0 :=
          ZMod.val_injective _ (by rw [ZMod.val_natCast, ZMod.val_zero]; exact hc)
        have heq : ((2 ^ (v_min + 1) : ℕ) : ZMod (3 ^ (k + 1))) = ((c : ℕ) : ZMod (3 ^ (k + 1))) := by
          push_cast at hz1 hz2 ⊢; linear_combination hz1 - hz2
        have hv := congrArg ZMod.val heq
        rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
      rcases h2w_mod with h4 | h1
      · have hmod_eq : 2 ^ (v_min + 1) % 3 ^ (k + 1) = 4 % 3 ^ (k + 1) := hmod_cancel 4 h4
        rw [Nat.mod_eq_of_lt hlt_pow, Nat.mod_eq_of_lt hge4] at hmod_eq
        have hv_lt2 : v_min < 2 := by
          by_contra hge
          have : 8 ≤ 2 ^ (v_min + 1) := by
            calc 8 = 2 ^ 3 := by decide
              _ ≤ 2 ^ (v_min + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hv_ne0 : v_min ≠ 0 := by intro h0; rw [h0] at hmod_eq; norm_num at hmod_eq
        omega
      · have hmod_eq : 2 ^ (v_min + 1) % 3 ^ (k + 1) = 1 % 3 ^ (k + 1) := hmod_cancel 1 h1
        rw [Nat.mod_eq_of_lt hlt_pow, Nat.mod_eq_of_lt (by omega : 1 < 3 ^ (k + 1))] at hmod_eq
        omega
    · rintro rfl
      intro k hk z
      rw [pow_one]
      exact dipole_telescoping_w14 k hk z

/-- **UNIQUE-`TRUE` (`v_min = 1`) `4`-POINT DIPOLE TELESCOPING THEOREM (`[JR1B]`, ALL `k ≥ 1`, ALL `v_min : ℕ`)**:
1. For EVERY `k ≥ 1`, `trueFourPointDipole k` is pure-shell (zero fiber sums mod `3^k`) and supported
   strictly on units (`3 ∣ z → 0`), with exact support cardinality `= 4` and exact `L^2` energy `= 3^(k - 1)`.
2. For EVERY `k ≥ 1` and EVERY `z : ZMod (3^(k+2))`, `trueFourPointDipole` satisfies the exact `×2`-telescoping
   recurrence `d_{k+1}(z) - d_{k+1}(2 z) = 3 · (if (2 z).val % 3 = 1 then d_k((2 z).val / 3) else 0)`.
3. At `k = 1` (`ZMod 9`), `d_1(z) - d_1(2 z)` equals the exact fiber-centered pullback of `g_0 = [0, 3/2, 3/2]`.
4. **ALL-`v_min : ℕ` UNIQUENESS**: `trueFourPointDipole` satisfies the `v_min`-telescoping recurrence for all
   `k ≥ 1` **IF AND ONLY IF `v_min = 1`** (`TRUE`!).
5. **Explicit `ZMod 27` (`k = 2`) Separation**: `SHIFT` (`v_min = 0`: `nnz = 8, E = 6`) and
   `V ≥ 2` (`v_min = 2`: `nnz = 12, E = 9`) strictly explode above `TRUE` (`v_min = 1`: `nnz = 4, E = 3`)! -/
theorem unique_true_four_point_dipole_telescoping :
    (∀ k : ℕ, 1 ≤ k →
      (∀ x : ZMod (3 ^ k),
        ∑ j : Fin 3, trueFourPointDipole k (((x.val + j.val * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1)))) = 0) ∧
      (∀ z : ZMod (3 ^ (k + 1)), z.val % 3 = 0 → trueFourPointDipole k z = 0) ∧
      ((Finset.univ.filter (fun z : ZMod (3 ^ (k + 1)) => trueFourPointDipole k z ≠ 0)).card = 4) ∧
      ((1 / ((3 ^ (k + 1) : ℕ) : ℝ)) * ∑ z : ZMod (3 ^ (k + 1)), (trueFourPointDipole k z) ^ 2 =
        ((3 ^ (k - 1) : ℕ) : ℝ))) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ z : ZMod (3 ^ (k + 2)),
      trueFourPointDipole (k + 1) z - trueFourPointDipole (k + 1) (2 * z) =
        3 * (if (2 * z).val % 3 = 1 then
          trueFourPointDipole k (((2 * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1))) else 0)) ∧
    (∀ z : ZMod 9,
      let g0 : ZMod 3 → ℝ := fun x => if x.val % 3 = 0 then 0 else 3 / 2
      let raw : ZMod 9 → ℝ := fun w =>
        if (2 * w).val % 3 = 1 then 3 * g0 (((2 * w).val / 3 : ℕ) : ZMod 3) else 0
      trueFourPointDipole 1 z - trueFourPointDipole 1 (2 * z) =
        raw z - (1 / 3 : ℝ) * ∑ j : Fin 3, raw (((z.val % 3 + j.val * 3 : ℕ) : ZMod 9))) ∧
    (∀ v_min : ℕ,
      (∀ k : ℕ, 1 ≤ k → ∀ z : ZMod (3 ^ (k + 2)),
        trueFourPointDipole (k + 1) z - trueFourPointDipole (k + 1) (2 * z) =
          3 * (if ((2 : ZMod (3 ^ (k + 2))) ^ v_min * z).val % 3 = 1 then
            trueFourPointDipole k ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
          else 0)) ↔ v_min = 1) ∧
    (let ps1Shift : ZMod 9 → ℝ := fun x =>
       if x.val = 2 ∨ x.val = 4 then (3 / 2 : ℝ)
       else if x.val = 1 ∨ x.val = 5 then -(3 / 2 : ℝ) else 0
     let ps1V2 : ZMod 9 → ℝ := fun x =>
       if x.val = 1 ∨ x.val = 5 then (3 / 2 : ℝ)
       else if x.val = 7 ∨ x.val = 8 then -(3 / 2 : ℝ) else 0
     (∀ x : ZMod 9, ∑ j : Fin 3, pureShellShiftZ27 (((x.val + j.val * 9 : ℕ) : ZMod 27)) = 0) ∧
     (∀ z : ZMod 27, pureShellShiftZ27 z - pureShellShiftZ27 (2 * z) =
       3 * (if z.val % 3 = 1 then ps1Shift ((z.val / 3 : ℕ) : ZMod 9) else 0)) ∧
     ((Finset.univ.filter (fun z : ZMod 27 => pureShellShiftZ27 z ≠ 0)).card = 8) ∧
     ((1 / 27 : ℝ) * ∑ z : ZMod 27, (pureShellShiftZ27 z) ^ 2 = 6) ∧
     (∀ x : ZMod 9, ∑ j : Fin 3, pureShellVGe2Z27 (((x.val + j.val * 9 : ℕ) : ZMod 27)) = 0) ∧
     (∀ z : ZMod 27, pureShellVGe2Z27 z - pureShellVGe2Z27 (2 * z) =
       3 * (if (4 * z).val % 3 = 1 then ps1V2 (((4 * z).val / 3 : ℕ) : ZMod 9) else 0)) ∧
     ((Finset.univ.filter (fun z : ZMod 27 => pureShellVGe2Z27 z ≠ 0)).card = 12) ∧
     ((1 / 27 : ℝ) * ∑ z : ZMod 27, (pureShellVGe2Z27 z) ^ 2 = 9)) :=
  ⟨dipole_props_w14, dipole_telescoping_w14, dipole_base_zmod9_w14, dipole_unique_vmin_w14,
    shift_v2_zmod27_separation_w14⟩

-- ============================================================================
-- §4. `[JT1B]` UNIVERSAL `(m, p)` `L^q(ℤ_m)` PHASE DIAGRAM & EXACT `e / 2` LAW
-- ============================================================================

/-- Exact geometric-distribution Shannon entropy rate `H(p) = (-p log p - (1 - p) log(1 - p)) / p`. -/
noncomputable def geomEntropy (p : ℝ) : ℝ :=
  (-p * Real.log p - (1 - p) * Real.log (1 - p)) / p

/-- Universal `L^2` criticality threshold `p_2(m) = 2 / (m + 1)` (`Λ(m, p_2(m)) = 1`). -/
noncomputable def l2CritP (m : ℝ) : ℝ := 2 / (m + 1)

private theorem geomEntropy_hasDerivAt_w14 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt geomEntropy (Real.log (1 - p) / p ^ 2) p := by
  have hpne : p ≠ 0 := hp0.ne'
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1mp_ne : 1 - p ≠ 0 := h1mp_pos.ne'
  have h_eq : ∀ᶠ x in 𝓝 p, geomEntropy x = -Real.log x - (x⁻¹ - 1) * Real.log (1 - x) := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝 p := Ioo_mem_nhds hp0 hp1
    filter_upwards [hmem] with x hx
    have hxne : x ≠ 0 := hx.1.ne'
    unfold geomEntropy
    field_simp [hxne]
  have hd1 : HasDerivAt (fun x : ℝ => -Real.log x) (-p⁻¹) p := (Real.hasDerivAt_log hpne).neg
  have hd2 : HasDerivAt (fun x : ℝ => x⁻¹ - 1) (-(p ^ 2)⁻¹) p := (hasDerivAt_inv hpne).sub_const 1
  have hd3 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - p)) p := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := (hasDerivAt_id p).const_sub 1
    exact hsub.log h1mp_ne
  have hd_prod : HasDerivAt (fun x : ℝ => (x⁻¹ - 1) * Real.log (1 - x))
      ((-(p ^ 2)⁻¹) * Real.log (1 - p) + (p⁻¹ - 1) * (-1 / (1 - p))) p := hd2.mul hd3
  have hd_sub := hd1.sub hd_prod
  have hsimp : -p⁻¹ - ((-(p ^ 2)⁻¹) * Real.log (1 - p) + (p⁻¹ - 1) * (-1 / (1 - p))) =
      Real.log (1 - p) / p ^ 2 := by
    field_simp [hpne, h1mp_ne]; ring
  rw [hsimp] at hd_sub
  exact hd_sub.congr_of_eventuallyEq h_eq

private theorem geomEntropy_strictAntiOn_w14 : StrictAntiOn geomEntropy (Set.Ioo (0 : ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro p hp
    exact (geomEntropy_hasDerivAt_w14 hp.1 hp.2).continuousAt.continuousWithinAt
  · intro p hp
    rw [interior_Ioo] at hp
    rw [(geomEntropy_hasDerivAt_w14 hp.1 hp.2).deriv]
    have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg (by linarith [hp.2]) (by linarith [hp.1])
    exact div_neg_of_neg_of_pos hlog_neg (sq_pos_of_pos hp.1)

private theorem geomEntropy_sandwich_w14 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    -Real.log p + (1 - p) ≤ geomEntropy p ∧ geomEntropy p ≤ -Real.log p + 1 := by
  have hpne : p ≠ 0 := hp0.ne'
  have h1mp : 0 < 1 - p := by linarith
  have hrew : geomEntropy p = -Real.log p + ((1 - p) / p) * (-Real.log (1 - p)) := by
    unfold geomEntropy; field_simp [hpne]; ring
  rw [hrew]
  constructor
  · have hlog : Real.log (1 - p) ≤ -p := by
      have := Real.log_le_sub_one_of_pos h1mp; linarith
    have hmul : 1 - p ≤ ((1 - p) / p) * (-Real.log (1 - p)) := by
      calc 1 - p = ((1 - p) / p) * p := by field_simp [hpne]
        _ ≤ ((1 - p) / p) * (-Real.log (1 - p)) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg h1mp.le hp0.le)
    linarith
  · have hlog : -Real.log (1 - p) ≤ p / (1 - p) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp)
      rw [Real.log_inv] at h1
      have heq : (1 - p)⁻¹ - 1 = p / (1 - p) := by field_simp [h1mp.ne']; ring
      linarith
    have hmul : ((1 - p) / p) * (-Real.log (1 - p)) ≤ 1 := by
      calc ((1 - p) / p) * (-Real.log (1 - p))
          ≤ ((1 - p) / p) * (p / (1 - p)) :=
            mul_le_mul_of_nonneg_left hlog (div_nonneg h1mp.le hp0.le)
        _ = 1 := by field_simp [hpne, h1mp.ne']
    linarith

private theorem exists_unique_entropyCritP_w14 {m : ℝ} (hm : 1 < m) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1, geomEntropy p = Real.log m := by
  have hlogm_pos : 0 < Real.log m := Real.log_pos hm
  -- Upper endpoint b = 1 - u with geomEntropy b < Real.log m
  let u : ℝ := min (1 / 2) ((Real.log m / 7) ^ 2)
  have hu_pos : 0 < u := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hu_le_half : u ≤ 1 / 2 := min_le_left _ _
  have hu_le_sq : u ≤ (Real.log m / 7) ^ 2 := min_le_right _ _
  let b : ℝ := 1 - u
  have hb0 : 0 < b := by dsimp only [b]; linarith
  have hb1 : b < 1 := by dsimp only [b]; linarith
  have hb_ge_half : (1 / 2 : ℝ) ≤ b := by dsimp only [b]; linarith
  have hHb_lt : geomEntropy b < Real.log m := by
    have hrew : geomEntropy b = -Real.log (1 - u) + (u / (1 - u)) * (-Real.log u) := by
      unfold geomEntropy; dsimp only [b]
      have hne : 1 - u ≠ 0 := by linarith
      have h1m : 1 - (1 - u) = u := by ring
      rw [h1m]; field_simp [hne]; ring
    have h1mu : 0 < 1 - u := hb0
    have h1 : -Real.log (1 - u) ≤ 2 * u := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mu)
      rw [Real.log_inv] at hinv
      have hne : 1 - u ≠ 0 := h1mu.ne'
      have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hne]; ring
      have hdiv : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ h1mu]; nlinarith
      linarith
    have h2 : -Real.log u ≤ 2 / Real.sqrt u := by
      have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
      have hlog_sq : Real.log (Real.sqrt u) = Real.log u / 2 := by
        have := Real.log_mul hsq_pos.ne' hsq_pos.ne'
        rw [Real.mul_self_sqrt hu_pos.le] at this; linarith
      rw [Real.log_inv, hlog_sq] at hinv
      have hdiv : 2 * (Real.sqrt u)⁻¹ = 2 / Real.sqrt u := by ring
      linarith
    have h3 : (u / (1 - u)) * (-Real.log u) ≤ 4 * Real.sqrt u := by
      have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ h1mu]; nlinarith
      have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
      have hnn : 0 ≤ -Real.log u := by
        have := Real.log_neg hu_pos (by linarith); linarith
      calc (u / (1 - u)) * (-Real.log u)
          ≤ (2 * u) * (2 / Real.sqrt u) := mul_le_mul hdiv h2 hnn (by positivity)
        _ = 4 * ((Real.sqrt u * Real.sqrt u) / Real.sqrt u) := by
            rw [Real.mul_self_sqrt hu_pos.le]; ring
        _ = 4 * Real.sqrt u := by field_simp [hsq_pos.ne']
    have hu_le_sqrt : u ≤ Real.sqrt u := by
      have h1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      calc u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu_pos.le).symm
        _ ≤ Real.sqrt u * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg u)
        _ = Real.sqrt u := mul_one _
    have hsqrt_le : Real.sqrt u ≤ Real.log m / 7 := by
      calc Real.sqrt u ≤ Real.sqrt ((Real.log m / 7) ^ 2) := Real.sqrt_le_sqrt hu_le_sq
        _ = Real.log m / 7 := Real.sqrt_sq (by positivity)
    rw [hrew]; linarith
  -- Lower endpoint a = min (Real.exp (-m)) (b / 2) with geomEntropy a > Real.log m!
  let a : ℝ := min (Real.exp (-m)) (b / 2)
  have ha0 : 0 < a := lt_min (Real.exp_pos _) (by linarith)
  have ha_lt_b : a < b := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have ha1 : a < 1 := lt_trans ha_lt_b hb1
  have hHa_gt : Real.log m < geomEntropy a := by
    have hsand := (geomEntropy_sandwich_w14 ha0 ha1).1
    have hloga : Real.log a ≤ -m := by
      calc Real.log a ≤ Real.log (Real.exp (-m)) := Real.log_le_log ha0 (min_le_left _ _)
        _ = -m := Real.log_exp (-m)
    have hlogm : Real.log m ≤ m - 1 := Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hcont : ContinuousOn geomEntropy (Set.Icc a b) := fun x hx =>
    (geomEntropy_hasDerivAt_w14 (lt_of_lt_of_le ha0 hx.1) (lt_of_le_of_lt hx.2 hb1)).continuousAt.continuousWithinAt
  have hmem : Real.log m ∈ Set.Icc (geomEntropy b) (geomEntropy a) := ⟨hHb_lt.le, hHa_gt.le⟩
  obtain ⟨p, hp_icc, hp_eq⟩ := intermediate_value_Icc' ha_lt_b.le hcont hmem
  exact ⟨p, ⟨lt_of_lt_of_le ha0 hp_icc.1, lt_of_le_of_lt hp_icc.2 hb1⟩, hp_eq⟩

/-- Unique entropy-critical probability `p_ent(m) ∈ (0, 1)` solving `geomEntropy (p_ent(m)) = log m` (`m > 1`). -/
noncomputable def entropyCritP (m : ℝ) : ℝ :=
  @dite ℝ (∃ p ∈ Set.Ioo (0 : ℝ) 1, geomEntropy p = Real.log m)
    (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 0)

private theorem log_add_div_sub_gt_w14 {m : ℝ} (hm : 2 ≤ m) :
    2 / m < Real.log ((m + 1) / (m - 1)) := by
  have hm_pos : 0 < m := by linarith
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have h_eq : ∀ᶠ x in 𝓝 t, f x = Real.log (1 + x) - Real.log (1 - x) - 2 * x := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      dsimp only [f]
      rw [Real.log_div (by linarith [hx.1]) (by linarith [hx.2])]
    have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log h1pt.ne'
    have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t :=
      ((hasDerivAt_id t).const_sub 1).log h1mt.ne'
    have hd3 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      have h := (hasDerivAt_id t).const_mul (2 : ℝ); rwa [mul_one] at h
    have hd := (hd1.sub hd2).sub hd3
    have hsimp : 1 / (1 + t) - -1 / (1 - t) - 2 = 2 * t ^ 2 / (1 - t ^ 2) := by
      have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [h1pt.ne', h1mt.ne', hne]; ring
    rw [hsimp] at hd
    exact hd.congr_of_eventuallyEq h_eq
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) (1 / m)) := by
    intro t ht
    have h1pt : 1 + t ≠ 0 := by linarith [ht.1]
    have h1mt : 1 - t ≠ 0 := by
      have hinv : 1 / m ≤ 1 / 2 := by rw [div_le_div_iff₀ hm_pos (by norm_num)]; linarith
      linarith [ht.2]
    have hq_ne : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1pt h1mt
    have h_div : ContinuousAt (fun x : ℝ => (1 + x) / (1 - x)) t :=
      (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1mt
    have h_log : ContinuousAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) t :=
      ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => (1 + x) / (1 - x))
        (Real.continuousAt_log hq_ne) h_div
    exact (h_log.sub (continuousAt_const.mul continuousAt_id)).continuousWithinAt
  have hmono : StrictMonoOn f (Set.Icc (0 : ℝ) (1 / m)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / m)) hcont
    intro t ht
    rw [interior_Icc] at ht
    have ht1 : t < 1 := lt_trans ht.2 (by rw [div_lt_one hm_pos]; linarith)
    rw [(hderiv t ⟨ht.1, ht1⟩).deriv]
    exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos ht.1)) (by nlinarith [ht.1, ht1])
  have hlt : f 0 < f (1 / m) := hmono (Set.left_mem_Icc.mpr (by positivity))
    (Set.right_mem_Icc.mpr (by positivity)) (by positivity)
  have hf0 : f 0 = 0 := by dsimp only [f]; norm_num
  have hfm : f (1 / m) = Real.log ((m + 1) / (m - 1)) - 2 / m := by
    dsimp only [f]
    have hmne : m ≠ 0 := hm_pos.ne'
    have hm1 : m - 1 ≠ 0 := by linarith
    have hquot : (1 + 1 / m) / (1 - 1 / m) = (m + 1) / (m - 1) := by
      field_simp [hmne, hm1]
    rw [hquot]; ring
  rw [hf0, hfm] at hlt; linarith

private theorem quadratic_le_exp_of_nonneg_w14 {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  let g : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hd : ∀ t : ℝ, HasDerivAt g (Real.exp t - (1 + t)) t := fun t => by
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => 1 + s + s ^ 2 / 2) (1 + t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have hsq := hasDerivAt_pow 2 t
        convert hsq.div_const 2 using 1; ring
      exact ha.add hb
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hd t).deriv]
      linarith [Real.add_one_le_exp t]
  have hge := hmono (Set.self_mem_Ici) hx hx
  dsimp only [g] at hge
  rw [Real.exp_zero] at hge; linarith

/-- **UNIVERSAL `(m, p)` `L^q(ℤ_m)` PHASE DIAGRAM & EXACT `e / 2` LAW (`[JT1B]`, ALL REAL `m ≥ 2`)**:
1. **Strict Anti-Monotonicity**: `StrictAntiOn geomEntropy (Set.Ioo 0 1)`.
2. **`2`-Line Universal Sandwich**: `∀ p ∈ (0, 1)`, `-log p + (1 - p) ≤ geomEntropy p ≤ -log p + 1`.
3. **Unique Entropy-Critical Threshold**: `∀ m > 1`, `entropyCritP m` is the unique `p ∈ (0, 1)` solving
   `geomEntropy p = log m`.
4. **Universal Entropy–`L^2` Chasm (`∀ real m ≥ 2`)**: `l2CritP m = 2 / (m + 1) < entropyCritP m`!
5. **Exact Finite-`m` `e / 2` Sandwich (`∀ real m ≥ 2`)**:
   `(e / 2) · ((m + 1) / m) · exp(-e / m) ≤ entropyCritP m / l2CritP m ≤ (e / 2) · ((m + 1) / m)`.
6. **Exact `e / 2` Asymptotic Law**:
   `Tendsto (fun m : ℕ => entropyCritP m / l2CritP m) atTop (𝓝 (Real.exp 1 / 2))`.
7. **Exact Collatz `m = 3` Phase-Diagram Bracket**:
   `l2CritP 3 = 1 / 2 ∧ 3 / 5 < entropyCritP 3 ∧ entropyCritP 3 < 61 / 100`. -/
theorem universal_mp_phase_diagram_and_e_over_two_law :
    StrictAntiOn geomEntropy (Set.Ioo (0 : ℝ) 1) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, -Real.log p + (1 - p) ≤ geomEntropy p ∧ geomEntropy p ≤ -Real.log p + 1) ∧
    (∀ m : ℝ, 1 < m →
      entropyCritP m ∈ Set.Ioo (0 : ℝ) 1 ∧
      geomEntropy (entropyCritP m) = Real.log m ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, geomEntropy p = Real.log m → p = entropyCritP m)) ∧
    (∀ m : ℝ, 2 ≤ m → l2CritP m < entropyCritP m) ∧
    (∀ m : ℝ, 2 ≤ m →
      (Real.exp 1 / 2) * ((m + 1) / m) * Real.exp (-Real.exp 1 / m) ≤ entropyCritP m / l2CritP m ∧
      entropyCritP m / l2CritP m ≤ (Real.exp 1 / 2) * ((m + 1) / m)) ∧
    Tendsto (fun m : ℕ => entropyCritP (m : ℝ) / l2CritP (m : ℝ)) atTop (𝓝 (Real.exp 1 / 2)) ∧
    (l2CritP 3 = 1 / 2 ∧ (3 / 5 : ℝ) < entropyCritP 3 ∧ entropyCritP 3 < 61 / 100) := by
  have huniq : ∀ m : ℝ, 1 < m →
      entropyCritP m ∈ Set.Ioo (0 : ℝ) 1 ∧
      geomEntropy (entropyCritP m) = Real.log m ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, geomEntropy p = Real.log m → p = entropyCritP m) := by
    intro m hm
    have hex : ∃ p ∈ Set.Ioo (0 : ℝ) 1, geomEntropy p = Real.log m :=
      exists_unique_entropyCritP_w14 hm
    have hspec := Classical.choose_spec hex
    have hval : entropyCritP m = Classical.choose hex := by
      unfold entropyCritP; simp only [hex, ↓reduceDIte]
    rw [hval]
    refine ⟨hspec.1, hspec.2, fun p hp hpeq => ?_⟩
    exact geomEntropy_strictAntiOn_w14.injOn hp hspec.1 (hpeq.trans hspec.2.symm)
  have hchasm : ∀ m : ℝ, 2 ≤ m → l2CritP m < entropyCritP m := by
    intro m hm
    have hm1 : 1 < m := by linarith
    have hu := huniq m hm1
    have hp_mem : l2CritP m ∈ Set.Ioo (0 : ℝ) 1 := by
      unfold l2CritP
      exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
    -- By strict anti-monotonicity, it suffices to show Real.log m < geomEntropy (2 / (m + 1))!
    suffices hlt : Real.log m < geomEntropy (l2CritP m) by
      by_contra hge
      have hle : entropyCritP m ≤ l2CritP m := le_of_not_gt hge
      rcases lt_or_eq_of_le hle with hlt' | heq'
      · have := geomEntropy_strictAntiOn_w14 hu.1 hp_mem hlt'
        rw [hu.2.1] at this; linarith
      · rw [← heq', hu.2.1] at hlt; exact lt_irrefl _ hlt
    have hH_eval : geomEntropy (l2CritP m) =
        Real.log ((m + 1) / 2) + ((m - 1) / 2) * Real.log ((m + 1) / (m - 1)) := by
      unfold geomEntropy l2CritP
      have hm1_ne : m + 1 ≠ 0 := by linarith
      have hmm1_ne : m - 1 ≠ 0 := by linarith
      have h1mp : 1 - 2 / (m + 1) = (m - 1) / (m + 1) := by field_simp [hm1_ne]; ring
      rw [h1mp]
      have hlog1 : -Real.log (2 / (m + 1)) = Real.log ((m + 1) / 2) := by
        rw [← Real.log_inv, inv_div]
      have hlog2 : -Real.log ((m - 1) / (m + 1)) = Real.log ((m + 1) / (m - 1)) := by
        rw [← Real.log_inv, inv_div]
      calc (-(2 / (m + 1)) * Real.log (2 / (m + 1)) - (m - 1) / (m + 1) * Real.log ((m - 1) / (m + 1))) /
            (2 / (m + 1))
          = -Real.log (2 / (m + 1)) + ((m - 1) / 2) * (-Real.log ((m - 1) / (m + 1))) := by
            field_simp [hm1_ne]; ring
        _ = Real.log ((m + 1) / 2) + ((m - 1) / 2) * Real.log ((m + 1) / (m - 1)) := by
            rw [hlog1, hlog2]
    rw [hH_eval]
    have hlog_gt := log_add_div_sub_gt_w14 hm
    have hmul_gt : (m - 1) / m < ((m - 1) / 2) * Real.log ((m + 1) / (m - 1)) := by
      calc (m - 1) / m = ((m - 1) / 2) * (2 / m) := by ring
        _ < ((m - 1) / 2) * Real.log ((m + 1) / (m - 1)) :=
          mul_lt_mul_of_pos_left hlog_gt (by linarith)
    have hexp_gt : 2 * m / (m + 1) < Real.exp ((m - 1) / m) := by
      have hq := quadratic_le_exp_of_nonneg_w14 (show (0 : ℝ) ≤ (m - 1) / m by positivity)
      have hpoly : 2 * m / (m + 1) < 1 + (m - 1) / m + ((m - 1) / m) ^ 2 / 2 := by
        have hpos : (0 : ℝ) < 2 * m ^ 2 * (m + 1) := by positivity
        have hdiff : (1 + (m - 1) / m + ((m - 1) / m) ^ 2 / 2) - 2 * m / (m + 1) =
            ((m - 2) * (m ^ 2 + 3 * m + 3) + 7) / (2 * m ^ 2 * (m + 1)) := by
          field_simp [show m ≠ 0 by linarith, show m + 1 ≠ 0 by linarith]; ring
        have hnum : (0 : ℝ) < (m - 2) * (m ^ 2 + 3 * m + 3) + 7 := by nlinarith
        linarith [div_pos hnum hpos]
      linarith
    have hlog_lt : Real.log (2 * m / (m + 1)) < (m - 1) / m := by
      rw [← Real.log_exp ((m - 1) / m)]
      exact Real.log_lt_log (by positivity) hexp_gt
    have hlog_split : Real.log (2 * m / (m + 1)) = Real.log m - Real.log ((m + 1) / 2) := by
      rw [← Real.log_div (by linarith) (by positivity)]
      congr 1; field_simp [show m + 1 ≠ 0 by linarith]
    linarith
  have hsand_e2 : ∀ m : ℝ, 2 ≤ m →
      (Real.exp 1 / 2) * ((m + 1) / m) * Real.exp (-Real.exp 1 / m) ≤ entropyCritP m / l2CritP m ∧
      entropyCritP m / l2CritP m ≤ (Real.exp 1 / 2) * ((m + 1) / m) := by
    intro m hm
    have hu := huniq m (by linarith)
    have hp0 : 0 < entropyCritP m := hu.1.1
    have hp1 : entropyCritP m < 1 := hu.1.2
    have hsand := geomEntropy_sandwich_w14 hp0 hp1
    rw [hu.2.1] at hsand
    have hm_pos : 0 < m := by linarith
    have hmp_pos : 0 < m * entropyCritP m := mul_pos hm_pos hp0
    have hlog_prod : Real.log (m * entropyCritP m) = Real.log m + Real.log (entropyCritP m) :=
      Real.log_mul hm_pos.ne' hp0.ne'
    have hup : entropyCritP m ≤ Real.exp 1 / m := by
      have h1 : Real.log (m * entropyCritP m) ≤ 1 := by linarith [hsand.2]
      have h2 : m * entropyCritP m ≤ Real.exp 1 := by
        rw [← Real.exp_log hmp_pos]; exact Real.exp_le_exp.mpr h1
      exact (le_div_iff₀ hm_pos).mpr (by linarith)
    have hlo : (Real.exp 1 / m) * Real.exp (-Real.exp 1 / m) ≤ entropyCritP m := by
      have h1 : 1 - Real.exp 1 / m ≤ Real.log (m * entropyCritP m) := by linarith [hsand.1, hup]
      have h2 : Real.exp (1 - Real.exp 1 / m) ≤ m * entropyCritP m := by
        rw [← Real.exp_log hmp_pos]; exact Real.exp_le_exp.mpr h1
      rw [sub_eq_add_neg, Real.exp_add, ← neg_div] at h2
      have h3 : Real.exp 1 * Real.exp (-Real.exp 1 / m) / m ≤ entropyCritP m :=
        (div_le_iff₀ hm_pos).mpr (by linarith)
      calc (Real.exp 1 / m) * Real.exp (-Real.exp 1 / m)
          = Real.exp 1 * Real.exp (-Real.exp 1 / m) / m := by ring
        _ ≤ entropyCritP m := h3
    have hl2_pos : 0 < l2CritP m := by unfold l2CritP; positivity
    have hdiv_eq : ∀ x : ℝ, x / l2CritP m = x * ((m + 1) / 2) := fun x => by
      unfold l2CritP; field_simp [show m + 1 ≠ 0 by linarith]
    constructor
    · rw [hdiv_eq]
      calc (Real.exp 1 / 2) * ((m + 1) / m) * Real.exp (-Real.exp 1 / m)
          = ((Real.exp 1 / m) * Real.exp (-Real.exp 1 / m)) * ((m + 1) / 2) := by ring
        _ ≤ entropyCritP m * ((m + 1) / 2) := mul_le_mul_of_nonneg_right hlo (by linarith)
    · rw [hdiv_eq]
      calc entropyCritP m * ((m + 1) / 2)
          ≤ (Real.exp 1 / m) * ((m + 1) / 2) := mul_le_mul_of_nonneg_right hup (by linarith)
        _ = (Real.exp 1 / 2) * ((m + 1) / m) := by ring
  have hlim : Tendsto (fun m : ℕ => entropyCritP (m : ℝ) / l2CritP (m : ℝ)) atTop (𝓝 (Real.exp 1 / 2)) := by
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr (fun m => (one_div _).symm)
    have hratio : Tendsto (fun m : ℕ => ((m : ℝ) + 1) / (m : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) + 1 / (m : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hmne]
    have hexp_lim : Tendsto (fun m : ℕ => Real.exp (-Real.exp 1 / (m : ℝ))) atTop (𝓝 1) := by
      have harg : Tendsto (fun m : ℕ => (-Real.exp 1) * (1 / (m : ℝ))) atTop (𝓝 ((-Real.exp 1) * 0)) :=
        tendsto_const_nhds.mul hinv
      rw [mul_zero] at harg
      have harg' : Tendsto (fun m : ℕ => -Real.exp 1 / (m : ℝ)) atTop (𝓝 0) :=
        harg.congr (fun m => by ring)
      have hcomp := (Real.continuous_exp.tendsto 0).comp harg'
      rw [Real.exp_zero] at hcomp
      exact hcomp
    have hup_lim : Tendsto (fun m : ℕ => (Real.exp 1 / 2) * (((m : ℝ) + 1) / (m : ℝ))) atTop (𝓝 (Real.exp 1 / 2)) := by
      simpa [mul_one] using tendsto_const_nhds.mul hratio
    have hlo_lim : Tendsto (fun m : ℕ => (Real.exp 1 / 2) * (((m : ℝ) + 1) / (m : ℝ)) *
        Real.exp (-Real.exp 1 / (m : ℝ))) atTop (𝓝 (Real.exp 1 / 2)) := by
      simpa [mul_one] using hup_lim.mul hexp_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hup_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
      exact (hsand_e2 (m : ℝ) (by exact_mod_cast hm)).1
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
      exact (hsand_e2 (m : ℝ) (by exact_mod_cast hm)).2
  have hcollatz : l2CritP 3 = 1 / 2 ∧ (3 / 5 : ℝ) < entropyCritP 3 ∧ entropyCritP 3 < 61 / 100 := by
    have hu3 := huniq 3 (by norm_num)
    refine ⟨by unfold l2CritP; norm_num, ?_, ?_⟩
    · -- 3/5 < entropyCritP 3 ↔ log 3 < geomEntropy (3/5) ↔ 3^6 * 2^2 = 2916 < 3125 = 5^5!
      have hH_gt : Real.log 3 < geomEntropy (3 / 5) := by
        have hrew : geomEntropy (3 / 5) = (5 * Real.log 5 - 3 * Real.log 3 - 2 * Real.log 2) / 3 := by
          unfold geomEntropy
          rw [show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num,
            Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
          ring
        rw [hrew]
        have hpow : (3 : ℝ) ^ 6 * (2 : ℝ) ^ 2 < (5 : ℝ) ^ 5 := by norm_num
        have hlog := Real.log_lt_log (by positivity) hpow
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog; linarith
      by_contra hge
      have hle : entropyCritP 3 ≤ 3 / 5 := le_of_not_gt hge
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := geomEntropy_strictAntiOn_w14 hu3.1 ⟨by norm_num, by norm_num⟩ hlt
        rw [hu3.2.1] at this; linarith
      · rw [← heq, hu3.2.1] at hH_gt; exact lt_irrefl _ hH_gt
    · -- entropyCritP 3 < 61/100 ↔ geomEntropy (61/100) < log 3 ↔ 100^100 < 3^61 * 61^61 * 39^39!
      have hH_lt : geomEntropy (61 / 100) < Real.log 3 := by
        have hrew : geomEntropy (61 / 100) =
            (100 * Real.log 100 - 61 * Real.log 61 - 39 * Real.log 39) / 61 := by
          unfold geomEntropy
          rw [show (1 : ℝ) - 61 / 100 = 39 / 100 by norm_num,
            Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
          ring
        rw [hrew]
        have hpow : (100 : ℝ) ^ 100 < (3 : ℝ) ^ 61 * (61 : ℝ) ^ 61 * (39 : ℝ) ^ 39 := by norm_num
        have hlog := Real.log_lt_log (by positivity) hpow
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
        push_cast at hlog; linarith
      by_contra hge
      have hle : 61 / 100 ≤ entropyCritP 3 := le_of_not_gt hge
      rcases lt_or_eq_of_le hle with hlt | heq
      · have := geomEntropy_strictAntiOn_w14 ⟨by norm_num, by norm_num⟩ hu3.1 hlt
        rw [hu3.2.1] at this; linarith
      · rw [heq, hu3.2.1] at hH_lt; exact lt_irrefl _ hH_lt
  exact ⟨geomEntropy_strictAntiOn_w14, fun p hp => geomEntropy_sandwich_w14 hp.1 hp.2,
    huniq, hchasm, hsand_e2, hlim, hcollatz⟩

-- ============================================================================
-- §5. MASTER CAPSTONE
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 14 MASTER CAPSTONE (`[JV1A]` + `[JX1B]` + `[JW1B]` + `[JR1B]` + `[JT1B]`)**:
Combines all four unconditional Wall-1 breakthroughs:
1. Complete `3`-adic stationary-phase amplitude + phase closed form across ALL `b : ℕ`
   (odd `N`: `ε = +1`; cubic Airy–Gauss `N = 2`: `ε = exp(± i π / 6)`; even `N ≥ 4`: `ε = ∓ i`).
2. Exact `2`-step fixed-`v_1` Jacobi–Hadamard semigroup (`Prod = Direct`, affine `9`-lift,
   zero leakage, `v_1`-parity sign law, and flat constant modulus `1 / (4 · 3^b)` for ALL `v_1, b`).
3. Unique-`TRUE` (`v_min = 1`) `4`-point dipole telescoping theorem across ALL `k ≥ 1` & ALL `v_min : ℕ`,
   plus explicit `ZMod 27` `SHIFT` (`8, 6`) vs `TRUE` (`4, 3`) vs `V ≥ 2` (`12, 9`) separation.
4. Universal `(m, p)` `L^q(ℤ_m)` phase diagram, universal entropy–`L^2` chasm `2 / (m + 1) < p_ent(m)`
   for ALL real `m ≥ 2`, exact `e / 2` asymptotic law, and Collatz bracket `1/2 < 3/5 < p_ent(3) < 61/100`. -/
theorem wall_one_three_adic_stationary_phase_closed_form_two_step_semigroup_dipole_and_phase_diagram_master :
    (∀ (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      k.val % 3 ≠ 0 → r.val % 3 ≠ 0 →
      ‖stationaryPhaseEps b r‖ = 1 ∧
      jacobiHadamardKernel b k r =
        (stationaryPhaseEps b r / (2 * ((Real.sqrt ((3 ^ b : ℕ) : ℝ) : ℝ) : ℂ))) *
          (e3 (b + 2) (k * dlogFourThreeAdic b (stationaryDlog2 b k r)) *
            charTwoThreePow b (-(r * stationaryDlog2 b k r))) ∧
      ‖jacobiHadamardKernel b k r‖ ^ 2 = 1 / (4 * ((3 ^ b : ℕ) : ℝ))) ∧
    (∀ (v1 b : ℕ) (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod (2 * 3 ^ (b + 1))),
      k2.val % 3 ≠ 0 → r1.val % 3 ≠ 0 →
      twoStepSemigroupProd v1 b k2 r1 = twoStepSemigroupDirect v1 b k2 r1 ∧
      ‖twoStepSemigroupProd v1 b k2 r1‖ ^ 2 = 1 / (4 * ((3 ^ b : ℕ) : ℝ))) ∧
    (∀ v_min : ℕ,
      (∀ k : ℕ, 1 ≤ k → ∀ z : ZMod (3 ^ (k + 2)),
        trueFourPointDipole (k + 1) z - trueFourPointDipole (k + 1) (2 * z) =
          3 * (if ((2 : ZMod (3 ^ (k + 2))) ^ v_min * z).val % 3 = 1 then
            trueFourPointDipole k ((((2 : ZMod (3 ^ (k + 2))) ^ v_min * z).val / 3 : ℕ) : ZMod (3 ^ (k + 1)))
          else 0)) ↔ v_min = 1) ∧
    ((∀ m : ℝ, 2 ≤ m → l2CritP m < entropyCritP m) ∧
      Tendsto (fun m : ℕ => entropyCritP (m : ℝ) / l2CritP (m : ℝ)) atTop (𝓝 (Real.exp 1 / 2)) ∧
      l2CritP 3 = 1 / 2 ∧ (3 / 5 : ℝ) < entropyCritP 3 ∧ entropyCritP 3 < 61 / 100) := by
  refine ⟨?_, ?_, unique_true_four_point_dipole_telescoping.2.2.2.1, ?_⟩
  · intro b k r hk hr
    have h := complete_three_adic_stationary_phase_amplitude_and_phase_closed_form b k r hk hr
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩
  · intro v1 b k2 r1 hk2 hr1
    have h := exact_two_step_fixed_val_jacobi_hadamard_semigroup v1 b
    exact ⟨h.1 k2 r1 hr1, h.2.2.2.2.2 k2 r1 hk2 hr1⟩
  · have h := universal_mp_phase_diagram_and_e_over_two_law
    exact ⟨h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram

end
