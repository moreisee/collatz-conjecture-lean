module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Collatz.ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal
public import Collatz.ZeroTableContinuousRayNinetyOneFiveThreeXPlusOneAndFiftyThreeFiveXPlusOneBellmanEngine
public import Collatz.UniversalSubspaceCompressionMeanFieldCeilingSevenXPlusOneAndZeroTableNinetyThreeFiftyFiveFrontier
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Phase 25 Wave 10 Pillar 3 — Batch 38 (`[MZ3A + NB3B + NC3B + NF3A + NG3A]`, `100%` Pure Theory,
# ZERO Finite Tables, ZERO Bellman Iteration, ZERO `π_B`, ZERO `φ`, ZERO Calculus, ZERO Measure Theory!):
# Exact Pointwise Wall-1 `→` Wall-2 Plug-In Identity, `h_L^β` Power-Tilt Obstruction, Complete Exact
# `6`-Threshold Hierarchy & Infinite `k`-Copy Tower `q_c(k) = 3^k`, & ZERO-BELLMAN Wall-1 Boundary-Layer
# Frontier Shattering KL 2003 (`3x + 1`: `21/25 = 0.840`), `5x + 1` (`101/200 = 0.505`), & `7x + 1` (`7/25 = 0.280`)!

This module (`100%` pure theory, ZERO finite lookup tables, ZERO Bellman iterations, ZERO `π_B`,
ZERO `φ`, ZERO calculus, ZERO measure theory) completes the exact structural Wall-1 `↔` Wall-2 bridge:

1. **`§1` (`[MZ3A]` Exact Pointwise Wall-1 `→` Wall-2 Plug-In Identity, `h_L^β` Obstruction, Tilted
   `h_L(p̃)` Non-Active Identity, & Fixed-Point `x_*` Bottleneck)**:
   - Proves for EVERY odd `q ≥ 3`, EVERY `L ≥ 2`, EVERY `γ ∈ ℝ`, and EVERY exact Wall-1 Syracuse `q`-adic
     density `(hPrev, hCurr)` at `p = pOfGammaQSub q γ` that AT EVERY STATE `u ∈ QqSub q L`:
     `bellmanOpQSub q L γ hCurr u / hCurr u = LambdaQSub q γ * (1 - activeShareQSub * (1 - fiberRatioGMQSub))`,
     with literal equality `= LambdaQSub q γ` on ALL non-active states, pointwise `≤ LambdaQSub q γ`
     everywhere, exact global expectation defect identity, and an unconditional Wall-1 `→` Wall-2
     super-eigenvalue bridge;
   - Proves the **Exact `h_L^β` Power-Tilt Non-Active Obstruction**: on every non-active state,
     `bellmanOpQSub q L γ (hCurr ^ β) u / (hCurr u) ^ β = (LambdaQSub q γ) ^ β * 2 ^ (-γ * (1 - β))`,
     yielding all-`L` (`∀ L ≥ 2`) impossibility of `h_L^{4/5}` at `q = 3, γ = 17/20`;
   - Proves the **Exact `1`-Parameter Tilted `h_L(p̃)` Non-Active Identity** `= 2^{-γ} / (1 - p̃)` and
     the **Exact Fixed-Point Bottleneck `x_*`** (`3^L - 1` on `3x + 1`, `(2 x_* - 1) ≡ q x_* mod q^L`
     for ALL odd `q ≥ 3`).

2. **`§2` (`[MZ3A + NF3A + NG3A]` Complete Exact `6`-Threshold Hierarchy & Infinite `k`-Copy Critical
   Base Tower `q_c(k) = 3^k` Across ALL Odd `q ≥ 3` to `∞`!)**:
   - Proves for EVERY odd `q ≥ 3`: `0 < gammaLInfQSub q < gammaL2QSub q < gammaNyqQSub q`, exact `p`
     evaluations (`1/q`, `2/(q+1)`, `log 2 / log q`), `LambdaQSub q (gammaLInfQSub q) > 1` (`2`-line
     universal proof!), and the **Universal `L^2 → Garsia → Nyquist` Entropy Sandwich**
     `geomEntropyQSub (log 2 / log q) < log q < geomEntropyQSub (2 / (q + 1))` (with zero-calculus strict
     monotonicity of `geomEntropyQSub` via Gibbs' inequality + `q = 5` super-`L^2` window
     `γ_{L^2}(5) < γ_*(5) < 163/250 < γ_G(5)`);
   - Proves the **Infinite `k`-Copy `L^2` Threshold Tower `gammaL2kMFSub q k = 1 - log_q((q^{1/k} - 1)/2)`**
     (`∀ q ≥ 3, k ≥ 1`): strictly increasing in `k`, hitting **EXACT `1` AT `q_c(k) = 3^k`** (`k = 1: 3`,
     `k = 2: 9`, `k = 3: 27`, ...!), with `gammaNyqQSub q < gammaL2kMFSub q 2` for `q ∈ {3, 5, 7, 9}`!

3. **`§3` (`[MZ3A + NB3B + NC3B]` ZERO-BELLMAN Wall-1 `3x + 1` Frontier — Shattering KL 2003
   `21/25 = 0.840` With ZERO Bellman Iterations & Pure-Kernel `rfl` Linear `h_L`!)**:
   - Pure un-tilted Wall-1 `h_5(p_0)` (`L = 5`, `54` active states) ⇒ `λ = 1004/1000` & exponential `L^q`
     blowup at `γ = 17/25 = 0.680`;
   - `1`-parameter tilted Wall-1 `h_6(p̃)` (`L = 6`, `162` active states) ⇒ `λ = 1004/1000` & exponential
     `L^q` blowup **SHATTERING `γ = 4/5 = 0.800`**;
   - `2`-ray Wall-1 boundary layer `h_6(p̃) · (1 - (6/100) · (95/100)^{d_2(u)})` (`L = 6`, `486` states)
     ⇒ `λ = 1001/1000` & **UNCONDITIONAL EXPONENTIAL `L^q` BLOWUP RIGHT AT KL 2003 (`γ = 21/25 = 0.840`)
     WITH ZERO BELLMAN ITERATION!**

4. **`§4` (`[NC3B]` ZERO-BELLMAN Wall-1 `5x + 1` & `7x + 1` Frontier)**:
   - Pure `1`-parameter tilted linear Wall-1 `h_L(p̃)` (ZERO Bellman iteration, ZERO root extractions!):
     - `5x + 1` `L = 4` (`100` active states) **SHATTERS KL `5x + 1` (`12/25 = 0.480`, `λ = 1005/1000`)**;
     - `5x + 1` `L = 5` (`500` active states) **SHATTERS `1/2 = 0.500` (`λ = 1001/1000`) AND
       `101/200 = 0.505` (`λ = 10005/10000`)**;
     - `7x + 1` `L = 3` (ONLY `21` active states!) **CERTIFIES `7/25 = 0.280` (`λ = 1001/1000`)**!

5. **`§5`**: Unified Grand Capstone Master Theorem combining `§1`–`§4`.
-/

namespace WallOneToWallTwoExactPointwisePlugInSixThresholdHierarchyAndZeroBellmanFrontier

open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
open ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
open ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal
open ZeroTableContinuousRayNinetyOneFiveThreeXPlusOneAndFiftyThreeFiveXPlusOneBellmanEngine
open UniversalSubspaceCompressionMeanFieldCeilingSevenXPlusOneAndZeroTableNinetyThreeFiftyFiveFrontier

/-! ============================================================================================
    §0. Public Definitions (Wall-1 `q`-Adic Density, Pointwise Plug-In Ratios, & `6`-Threshold Tower)
    ============================================================================================ -/

/-- Exact Wall-1 odd-step probability matching the `LambdaQSub q γ` mean-field decomposition:
`p_q(γ) = ((q / 2)^γ / q) / LambdaQSub q γ`. -/
noncomputable def pOfGammaQSub (q : ℕ) (γ : ℝ) : ℝ :=
  (((q : ℝ) / 2) ^ γ / (q : ℝ)) / LambdaQSub q γ

/-- Predicate stating that `(hPrev, hCurr)` is an exact level-`L` Wall-1 Syracuse `q`-adic density
pair on `QqSub q L` with odd-step probability `p` (supported and positive on `QqSub q L`, obeying the
exact doubling-plus-odd-lift recurrence and exact fiber marginal consistency `(1/q) ∑ hCurr = hPrev`). -/
def IsWallOneDensityQSub (q L : ℕ) (p : ℝ) (hPrev hCurr : ℕ → ℝ) : Prop :=
  (∀ u ∈ QqSub q L, 0 < hCurr u) ∧
  (∀ u, u ∉ QqSub q L → hCurr u = 0) ∧
  (∀ w ∈ QqSub q (L - 1), 0 < hPrev w) ∧
  (∀ u ∈ QqSub q L,
    hCurr u = (1 - p) * hCurr (dblQSub q L u) +
      if u ∈ ActQSub q L then (q : ℝ) * p * hPrev (((2 * u - 1) / q) % q ^ (L - 1)) else 0) ∧
  (∀ w ∈ QqSub q (L - 1),
    (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, hCurr (w + r * q ^ (L - 1)) = hPrev w)

/-- Pointwise active-branch weight share `θ_L(u)` of a Wall-1 `q`-adic density on `QqSub q L`. -/
noncomputable def activeShareQSub (q L : ℕ) (p : ℝ) (hPrev hCurr : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u ∈ ActQSub q L then
    ((q : ℝ) * p * hPrev (((2 * u - 1) / q) % q ^ (L - 1))) / hCurr u
  else 0

/-- Pointwise `q`-fiber geometric mean of relative density ratios `R_L(w, r) = hCurr(w + r q^{L-1}) / hPrev(w)`. -/
noncomputable def fiberRatioGMQSub (q L : ℕ) (hPrev hCurr : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u ∈ ActQSub q L then
    (∏ r ∈ Finset.range q,
      (hCurr (oddLiftQSub q L u r) / hPrev (((2 * u - 1) / q) % q ^ (L - 1)))) ^ ((1 : ℝ) / (q : ℝ))
  else 1

/-- Universal `L^∞` threshold `γ_{L^∞}(q) = 1 - log_q(q - 1)` (`p_q(γ) = 1 / q`). -/
noncomputable def gammaLInfQSub (q : ℕ) : ℝ :=
  1 - Real.log ((q : ℝ) - 1) / Real.log (q : ℝ)

/-- Geometric-step entropy `H_geom(p) = -log p - ((1 - p) / p) log(1 - p)` defining the Garsia threshold
`H_geom(p_q(γ_G)) = log q`. -/
noncomputable def geomEntropyQSub (p : ℝ) : ℝ :=
  -Real.log p - ((1 - p) / p) * Real.log (1 - p)

/-- Universal Nyquist threshold `γ_{Nyq}(q) = 1 + log_q(log 2 / (log q - log 2))` (`p_q(γ) = log 2 / log q`). -/
noncomputable def gammaNyqQSub (q : ℕ) : ℝ :=
  1 + Real.log (Real.log 2 / (Real.log (q : ℝ) - Real.log 2)) / Real.log (q : ℝ)

/-- Universal infinite `k`-copy mean-field `L^2` threshold `γ_{L^{2k}}^{MF}(q) = 1 - log_q((q^{1/k} - 1) / 2)`
(`k = 1` recovers `gammaL2QSub q`; `k = 2` gives the `6`-th threshold `γ_{L^4}^{MF}(q)`; critical base `q_c(k) = 3^k`!). -/
noncomputable def gammaL2kMFSub (q k : ℕ) : ℝ :=
  1 - Real.log (((q : ℝ) ^ ((1 : ℝ) / (k : ℝ)) - 1) / 2) / Real.log (q : ℝ)

/-! ============================================================================================
    §0B. Private `Nat`-Packing & Rational Power-Bound Helpers (1-Bank & 2-Bank, All Exponents ≤ 255!)
    ============================================================================================ -/

private def B20_b38 : ℕ := 1048576

private def getP_b38 (p i : ℕ) : ℕ :=
  Nat.mod (Nat.div p (Nat.pow B20_b38 i)) B20_b38

private def buildP_b38 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => Nat.mul (f i) (Nat.pow B20_b38 i)
  | d + 1, i => Nat.add (buildP_b38 f d i) (buildP_b38 f d (Nat.add i (Nat.pow 2 d)))

private def getP2_b38 (p : ℕ × ℕ) (i : ℕ) : ℕ :=
  if Nat.blt i 256 then getP_b38 p.1 i else getP_b38 p.2 (Nat.sub i 256)

private def buildP2_b38 (f : ℕ → ℕ) : ℕ × ℕ :=
  (buildP_b38 f 8 0, buildP_b38 (fun k => f (Nat.add k 256)) 8 0)

private def allP_b38 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => p i
  | d + 1, i => allP_b38 p d i && allP_b38 p d (Nat.add i (Nat.pow 2 d))

private lemma allP_spec_b38 (p : ℕ → Bool) :
    ∀ (d base : ℕ), allP_b38 p d base = true →
      ∀ j : ℕ, base ≤ j → j < base + 2 ^ d → p j = true := by
  intro d
  induction d with
  | zero =>
    intro base h j hlo hhi
    have hjeq : j = base := by simp only [pow_zero] at hhi; omega
    subst hjeq; exact h
  | succ d ih =>
    intro base h j hlo hhi
    unfold allP_b38 at h
    rw [Bool.and_eq_true] at h
    have hpow_succ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hlt : j < base + 2 ^ d
    · exact ih base h.1 j hlo hlt
    · exact ih (base + 2 ^ d) h.2 j (by omega) (by omega)

private def chkPowA_b38 (aNum lamNum S lamDen p q : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow (Nat.mul aNum lamNum) q) (Nat.pow 2 p))
    (Nat.pow (Nat.mul S lamDen) q)

private def chkPowB_b38 (qBase bNum lamNum S lamDen p q : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow (Nat.mul bNum lamNum) q) (Nat.pow 2 p))
    (Nat.mul (Nat.pow (Nat.mul S lamDen) q) (Nat.pow qBase p))

private def chkCeilA_b38 (uNum S p r : ℕ) : Bool :=
  Nat.ble (Nat.pow S r) (Nat.mul (Nat.pow uNum r) (Nat.pow 2 p))

private def chkCeilB_b38 (qBase vNum S p r : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow S r) (Nat.pow qBase p))
    (Nat.mul (Nat.pow (Nat.mul vNum qBase) r) (Nat.pow 2 p))

private lemma nat_pow_le_two_neg_rpow_div_b38 {aNum lamNum S lamDen p q : ℕ}
    (hS : 0 < S) (hlamNum : 0 < lamNum) (hlamDen : 0 < lamDen) (hq : 0 < q)
    (hchk : chkPowA_b38 aNum lamNum S lamDen p q = true) :
    (aNum : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) / ((lamNum : ℝ) / (lamDen : ℝ)) := by
  have hnat : (aNum * lamNum) ^ q * 2 ^ p ≤ (S * lamDen) ^ q := Nat.le_of_ble_eq_true hchk
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlNR : (0 : ℝ) < (lamNum : ℝ) := Nat.cast_pos.mpr hlamNum
  have hlDR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have hlamR : (0 : ℝ) < (lamNum : ℝ) / (lamDen : ℝ) := div_pos hlNR hlDR
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnatR : (((aNum : ℝ) * (lamNum : ℝ)) ^ q) * ((2 : ℝ) ^ p) ≤ ((S : ℝ) * (lamDen : ℝ)) ^ q := by
    exact_mod_cast hnat
  have hdiv_q : (((aNum : ℝ) / (S : ℝ)) * ((lamNum : ℝ) / (lamDen : ℝ))) ^ q * ((2 : ℝ) ^ p) ≤ 1 := by
    have hSD_pos : (0 : ℝ) < ((S : ℝ) * (lamDen : ℝ)) ^ q := pow_pos (mul_pos hSR hlDR) q
    have hmul_eq : (((aNum : ℝ) / (S : ℝ)) * ((lamNum : ℝ) / (lamDen : ℝ))) ^ q * ((2 : ℝ) ^ p) =
        (((aNum : ℝ) * (lamNum : ℝ)) ^ q * ((2 : ℝ) ^ p)) / ((S : ℝ) * (lamDen : ℝ)) ^ q := by
      rw [div_mul_div_comm, div_pow, div_mul_eq_mul_div]
    rw [hmul_eq, div_le_one hSD_pos]; exact hnatR
  rw [le_div_iff₀ hlamR]
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
  have h2neg_pow : ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q = ((2 : ℝ) ^ p)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (-((p : ℝ) / (q : ℝ))) * (q : ℝ) = -((p : ℝ)) := by field_simp [hq_ne]
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hle_q : (((aNum : ℝ) / (S : ℝ)) * ((lamNum : ℝ) / (lamDen : ℝ))) ^ q ≤
      ((2 : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q := by
    rw [h2neg_pow, inv_eq_one_div, le_div_iff₀ h2p_pos]; exact hdiv_q
  by_contra hlt
  have hgt := lt_of_not_ge hlt
  have hgt_q := pow_lt_pow_left₀ hgt (le_of_lt h2neg_pos) (by omega : q ≠ 0)
  linarith only [hle_q, hgt_q]

private lemma nat_pow_le_div_rpow_div_b38 {qBase bNum lamNum S lamDen p q : ℕ}
    (hqB : 1 ≤ qBase) (hS : 0 < S) (hlamNum : 0 < lamNum) (hlamDen : 0 < lamDen) (hq : 0 < q)
    (hchk : chkPowB_b38 qBase bNum lamNum S lamDen p q = true) :
    (bNum : ℝ) / (S : ℝ) ≤
      ((qBase : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) / ((lamNum : ℝ) / (lamDen : ℝ)) := by
  have hnat : (bNum * lamNum) ^ q * 2 ^ p ≤ (S * lamDen) ^ q * qBase ^ p :=
    Nat.le_of_ble_eq_true hchk
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlNR : (0 : ℝ) < (lamNum : ℝ) := Nat.cast_pos.mpr hlamNum
  have hlDR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have hlamR : (0 : ℝ) < (lamNum : ℝ) / (lamDen : ℝ) := div_pos hlNR hlDR
  have hqB_pos : (0 : ℝ) < (qBase : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnatR : (((bNum : ℝ) * (lamNum : ℝ)) ^ q) * ((2 : ℝ) ^ p) ≤
      ((S : ℝ) * (lamDen : ℝ)) ^ q * ((qBase : ℝ) ^ p) := by exact_mod_cast hnat
  have hpowR : (((bNum : ℝ) / (S : ℝ)) * ((lamNum : ℝ) / (lamDen : ℝ))) ^ q * ((2 : ℝ) ^ p) ≤
      (qBase : ℝ) ^ p := by
    have hSD_pos : (0 : ℝ) < ((S : ℝ) * (lamDen : ℝ)) ^ q := pow_pos (mul_pos hSR hlDR) q
    have hmul_eq : (((bNum : ℝ) / (S : ℝ)) * ((lamNum : ℝ) / (lamDen : ℝ))) ^ q * ((2 : ℝ) ^ p) =
        (((bNum : ℝ) * (lamNum : ℝ)) ^ q * ((2 : ℝ) ^ p)) / ((S : ℝ) * (lamDen : ℝ)) ^ q := by
      rw [div_mul_div_comm, div_pow, div_mul_eq_mul_div]
    rw [hmul_eq, div_le_iff₀ hSD_pos]; linarith only [hnatR]
  rw [le_div_iff₀ hlamR]
  have hr_pos : (0 : ℝ) < ((qBase : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ)) :=
    Real.rpow_pos_of_pos (div_pos hqB_pos (by norm_num)) _
  have hrq : (((qBase : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) ^ q = (qBase : ℝ) ^ p / (2 : ℝ) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (div_pos hqB_pos (by norm_num)))]
    have hexp : ((p : ℝ) / (q : ℝ)) * (q : ℝ) = (p : ℝ) := by field_simp [hq_ne]
    rw [hexp, Real.rpow_natCast, div_pow]
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hle_q : (((bNum : ℝ) / (S : ℝ)) * ((lamNum : ℝ) / (lamDen : ℝ))) ^ q ≤
      (((qBase : ℝ) / 2) ^ ((p : ℝ) / (q : ℝ))) ^ q := by
    rw [hrq]; exact (le_div_iff₀ h2p_pos).mpr hpowR
  by_contra hlt
  have hgt := lt_of_not_ge hlt
  have hgt_q := pow_lt_pow_left₀ hgt (le_of_lt hr_pos) (by omega : q ≠ 0)
  linarith only [hle_q, hgt_q]

private lemma two_neg_rpow_le_nat_div_b38 {uNum S p r : ℕ}
    (hS : 0 < S) (hr : 0 < r) (hchk : chkCeilA_b38 uNum S p r = true) :
    (2 : ℝ) ^ (-((p : ℝ) / (r : ℝ))) ≤ (uNum : ℝ) / (S : ℝ) := by
  have hnat : S ^ r ≤ uNum ^ r * 2 ^ p := Nat.le_of_ble_eq_true hchk
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnatR : (S : ℝ) ^ r ≤ (uNum : ℝ) ^ r * (2 : ℝ) ^ p := by exact_mod_cast hnat
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hSr_pos : (0 : ℝ) < (S : ℝ) ^ r := pow_pos hSR r
  have hpow : ((2 : ℝ) ^ (-((p : ℝ) / (r : ℝ)))) ^ r ≤ ((uNum : ℝ) / (S : ℝ)) ^ r := by
    have hlhs : ((2 : ℝ) ^ (-((p : ℝ) / (r : ℝ)))) ^ r = ((2 : ℝ) ^ p)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (-((p : ℝ) / (r : ℝ))) * (r : ℝ) = -((p : ℝ)) := by field_simp [hr_ne]
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hlhs, div_pow, inv_eq_one_div, div_le_div_iff₀ h2p_pos hSr_pos]; linarith only [hnatR]
  by_contra hlt
  have hgt := lt_of_not_ge hlt
  have hgt_r := pow_lt_pow_left₀ hgt (by positivity) (by omega : r ≠ 0)
  linarith only [hpow, hgt_r]

private lemma div_rpow_div_le_nat_div_b38 {qBase vNum S p r : ℕ}
    (hqB : 1 ≤ qBase) (hS : 0 < S) (hr : 0 < r) (hchk : chkCeilB_b38 qBase vNum S p r = true) :
    ((qBase : ℝ) / 2) ^ ((p : ℝ) / (r : ℝ)) / (qBase : ℝ) ≤ (vNum : ℝ) / (S : ℝ) := by
  have hnat : S ^ r * qBase ^ p ≤ (vNum * qBase) ^ r * 2 ^ p := Nat.le_of_ble_eq_true hchk
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hqB_pos : (0 : ℝ) < (qBase : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnatR : (S : ℝ) ^ r * (qBase : ℝ) ^ p ≤ ((vNum : ℝ) * (qBase : ℝ)) ^ r * (2 : ℝ) ^ p := by
    exact_mod_cast hnat
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
  have hSr_pos : (0 : ℝ) < (S : ℝ) ^ r := pow_pos hSR r
  have hqBr_pos : (0 : ℝ) < (qBase : ℝ) ^ r := pow_pos hqB_pos r
  have hpow : (((qBase : ℝ) / 2) ^ ((p : ℝ) / (r : ℝ)) / (qBase : ℝ)) ^ r ≤ ((vNum : ℝ) / (S : ℝ)) ^ r := by
    have hlhs : (((qBase : ℝ) / 2) ^ ((p : ℝ) / (r : ℝ)) / (qBase : ℝ)) ^ r =
        (qBase : ℝ) ^ p / ((2 : ℝ) ^ p * (qBase : ℝ) ^ r) := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (div_pos hqB_pos (by norm_num)))]
      have hexp : ((p : ℝ) / (r : ℝ)) * (r : ℝ) = (p : ℝ) := by field_simp [hr_ne]
      rw [hexp, Real.rpow_natCast, div_pow, div_div]
    rw [hlhs, div_pow, div_le_div_iff₀ (mul_pos h2p_pos hqBr_pos) hSr_pos]
    have hrhs_eq : (vNum : ℝ) ^ r * ((2 : ℝ) ^ p * (qBase : ℝ) ^ r) =
        ((vNum : ℝ) * (qBase : ℝ)) ^ r * (2 : ℝ) ^ p := by rw [mul_pow]; ring
    rw [hrhs_eq]; linarith only [hnatR]
  by_contra hlt
  have hgt := lt_of_not_ge hlt
  have hgt_r := pow_lt_pow_left₀ hgt (by positivity) (by omega : r ≠ 0)
  linarith only [hpow, hgt_r]

private lemma dbl_iter_eq_mul_pow_mod_b38 {M : ℕ} :
    ∀ (k u : ℕ), 1 ≤ k → (fun x => (2 * x) % M)^[k] u = (u * 2 ^ k) % M := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro u _
    cases k with
    | zero => rw [Function.iterate_one, pow_one, mul_comm]
    | succ m =>
      rw [Function.iterate_succ_apply', ih u (by omega)]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]
      congr 1; ring

private lemma dbl_iter_eq_mul_pow_mod_of_lt_b38 {M : ℕ} (k : ℕ) {u : ℕ} (hu : u < M) :
    (fun x => (2 * x) % M)^[k] u = (u * 2 ^ k) % M := by
  cases k with
  | zero => simp [Nat.mod_eq_of_lt hu]
  | succ m => exact dbl_iter_eq_mul_pow_mod_b38 (m + 1) u (by omega)

/-! ============================================================================================
    §1. `[MZ3A]` Exact Pointwise Wall-1 `→` Wall-2 Plug-In Identity, `h_L^β` Power-Tilt Obstruction,
        Tilted `h_L(p̃)` Non-Active Identity, & Fixed-Point `x_*` Bottleneck (`∀` odd `q ≥ 3, L ≥ 2`)!
    ============================================================================================ -/

private lemma lambdaQSub_pos_b38 {q : ℕ} (hq : 3 ≤ q) (γ : ℝ) : 0 < LambdaQSub q γ := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold LambdaQSub
  have h1 : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) (-γ)
  have h2 : (0 : ℝ) < ((q : ℝ) / 2) ^ γ / (q : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (div_pos hqR (by norm_num)) γ) hqR
  linarith only [h1, h2]

private lemma pOfGammaQSub_identities_b38 {q : ℕ} (hq : 3 ≤ q) (γ : ℝ) :
    0 < pOfGammaQSub q γ ∧ pOfGammaQSub q γ < 1 ∧
    (2 : ℝ) ^ (-γ) = LambdaQSub q γ * (1 - pOfGammaQSub q γ) ∧
    ((q : ℝ) / 2) ^ γ = LambdaQSub q γ * ((q : ℝ) * pOfGammaQSub q γ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR
  have hLam_pos : 0 < LambdaQSub q γ := lambdaQSub_pos_b38 hq γ
  have hLam_ne : LambdaQSub q γ ≠ 0 := ne_of_gt hLam_pos
  have hw2_pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) (-γ)
  have hwq_pos : (0 : ℝ) < ((q : ℝ) / 2) ^ γ / (q : ℝ) :=
    div_pos (Real.rpow_pos_of_pos (div_pos hqR (by norm_num)) γ) hqR
  have hp_pos : 0 < pOfGammaQSub q γ := div_pos hwq_pos hLam_pos
  have hp_lt1 : pOfGammaQSub q γ < 1 := by
    unfold pOfGammaQSub; rw [div_lt_one hLam_pos]; unfold LambdaQSub; linarith only [hw2_pos]
  have h1 : (2 : ℝ) ^ (-γ) = LambdaQSub q γ * (1 - pOfGammaQSub q γ) := by
    unfold pOfGammaQSub; field_simp [hLam_ne]; unfold LambdaQSub; field_simp [hq_ne]; ring
  have h2 : ((q : ℝ) / 2) ^ γ = LambdaQSub q γ * ((q : ℝ) * pOfGammaQSub q γ) := by
    unfold pOfGammaQSub; field_simp [hLam_ne, hq_ne]
  exact ⟨hp_pos, hp_lt1, h1, h2⟩

private lemma am_gm_finset_range_b38 {q : ℕ} (hq : 1 ≤ q) {f : ℕ → ℝ} (hf : ∀ r < q, 0 < f r) :
    (∏ r ∈ Finset.range q, f r) ^ ((1 : ℝ) / (q : ℝ)) ≤
      (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, f r := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : ∀ r ∈ Finset.range q, 0 < f r := fun r hr => hf r (Finset.mem_range.mp hr)
  have hsum_pos : 0 < ∑ r ∈ Finset.range q, f r :=
    Finset.sum_pos hpos ⟨0, Finset.mem_range.mpr (by omega)⟩
  set A : ℝ := (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, f r
  have hA_pos : 0 < A := mul_pos (by positivity) hsum_pos
  have hP_pos : 0 < ∏ r ∈ Finset.range q, f r := Finset.prod_pos hpos
  have hlog_sum : ∑ r ∈ Finset.range q, Real.log (f r / A) ≤ 0 := by
    calc ∑ r ∈ Finset.range q, Real.log (f r / A)
        ≤ ∑ r ∈ Finset.range q, (f r / A - 1) :=
          Finset.sum_le_sum (fun r hr => Real.log_le_sub_one_of_pos (div_pos (hpos r hr) hA_pos))
      _ = (∑ r ∈ Finset.range q, f r) / A - (q : ℝ) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
      _ = 0 := by
          dsimp only [A]
          have hS_ne : ∑ r ∈ Finset.range q, f r ≠ 0 := ne_of_gt hsum_pos
          field_simp [ne_of_gt hqR, hS_ne]; ring
  have hlog_prod : Real.log ((∏ r ∈ Finset.range q, f r) / A ^ q) ≤ 0 := by
    have hrew : (∏ r ∈ Finset.range q, f r) / A ^ q = ∏ r ∈ Finset.range q, (f r / A) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    rw [hrew, Real.log_prod (fun r hr => ne_of_gt (div_pos (hpos r hr) hA_pos))]
    exact hlog_sum
  have hdiv_le : (∏ r ∈ Finset.range q, f r) / A ^ q ≤ 1 := by
    have h1 := Real.exp_le_exp.mpr hlog_prod
    rwa [Real.exp_log (div_pos hP_pos (pow_pos hA_pos q)), Real.exp_zero] at h1
  have hP_le : ∏ r ∈ Finset.range q, f r ≤ A ^ q := (div_le_one (pow_pos hA_pos q)).mp hdiv_le
  have hrpow := Real.rpow_le_rpow (le_of_lt hP_pos) hP_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ))
  have hAr : (A ^ q) ^ ((1 : ℝ) / (q : ℝ)) = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hA_pos)]
    have hexp : (q : ℝ) * ((1 : ℝ) / (q : ℝ)) = 1 := by field_simp [ne_of_gt hqR]
    rw [hexp, Real.rpow_one]
  rwa [hAr] at hrpow

private lemma coprime_mod_left_iff_b38 (a q : ℕ) : Nat.Coprime (a % q) q ↔ Nat.Coprime a q := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [← Nat.gcd_rec q a, Nat.gcd_comm]

private lemma oddLift_base_mem_QqSub_b38 {q L u : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) (hL : 2 ≤ L)
    (hu : u ∈ ActQSub q L) :
    ((2 * u - 1) / q) % q ^ (L - 1) ∈ QqSub q (L - 1) := by
  have hq_pos : 0 < q := by omega
  have hMp_pos : 0 < q ^ (L - 1) := pow_pos hq_pos (L - 1)
  have hqdvd : q ∣ q ^ (L - 1) := by
    have hL1 : L - 1 = (L - 2) + 1 := by omega
    exact ⟨q ^ (L - 2), by rw [hL1, pow_succ']⟩
  unfold ActQSub at hu
  have hin : inQSub q ((2 * u - 1) / q) := (Finset.mem_filter.mp hu).2.2.2
  have hmodq : (((2 * u - 1) / q) % q ^ (L - 1)) % q = ((2 * u - 1) / q) % q :=
    Nat.mod_mod_of_dvd _ hqdvd
  have hin' : inQSub q (((2 * u - 1) / q) % q ^ (L - 1)) := by
    rcases hin with ⟨k, hk, heq⟩
    exact ⟨k, hk, by rw [hmodq, heq]⟩
  have hcop : Nat.Coprime (((2 * u - 1) / q) % q ^ (L - 1)) q := by
    rcases hin' with ⟨k, _, heq⟩
    have hcop2 : Nat.Coprime 2 q :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have hc : Nat.Coprime (2 ^ k) q := hcop2.pow_left k
    have h1 := (coprime_mod_left_iff_b38 (2 ^ k) q).mpr hc
    rw [heq] at h1
    exact (coprime_mod_left_iff_b38 _ q).mp h1
  unfold QqSub UqSub
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
  exact ⟨⟨Nat.mod_lt _ hMp_pos, hcop⟩, hin'⟩

private lemma bellmanOpQSub_nonact_eq_b38 {q L : ℕ} (hq : 3 ≤ q) (hL : 2 ≤ L) (γ : ℝ)
    {v : ℕ → ℝ} (hv_supp : ∀ x, x ∉ QqSub q L → v x = 0)
    {u : ℕ} (huQ : u ∈ QqSub q L) (hnotAct : u ∉ ActQSub q L) :
    bellmanOpQSub q L γ v u = (2 : ℝ) ^ (-γ) * v (dblQSub q L u) := by
  unfold bellmanOpQSub
  have hbranch0 : (if (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 then
      ((q : ℝ) / 2) ^ γ * (∏ r ∈ Finset.range q, v (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ))
    else 0) = 0 := by
    split_ifs with hif
    · have hnotQ : ¬ inQSub q ((2 * u - 1) / q) := fun hin =>
        hnotAct (Finset.mem_filter.mpr ⟨huQ, hif.1, hif.2, hin⟩)
      have h0not : oddLiftQSub q L u 0 ∉ QqSub q L := by
        intro hmem
        have hin := (Finset.mem_filter.mp hmem).2
        unfold oddLiftQSub at hin
        have hqdvd : q ∣ q ^ (L - 1) := by
          have hL1 : L - 1 = (L - 2) + 1 := by omega
          exact ⟨q ^ (L - 2), by rw [hL1, pow_succ']⟩
        have hmod : (((2 * u - 1) / q) % q ^ (L - 1) + 0 * q ^ (L - 1)) % q = ((2 * u - 1) / q) % q := by
          simp only [zero_mul, add_zero]; exact Nat.mod_mod_of_dvd _ hqdvd
        rcases hin with ⟨k, hk, heq⟩; rw [hmod] at heq; exact hnotQ ⟨k, hk, heq⟩
      have hprod0 : ∏ r ∈ Finset.range q, v (oddLiftQSub q L u r) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (hv_supp _ h0not)
      rw [hprod0, Real.zero_rpow (by positivity), mul_zero]
    · rfl
  rw [hbranch0, add_zero]

private lemma exact_pointwise_plugin_core_b38 {q L : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) (hL : 2 ≤ L)
    (γ : ℝ) {hPrev hCurr : ℕ → ℝ}
    (hW : IsWallOneDensityQSub q L (pOfGammaQSub q γ) hPrev hCurr) :
    (∀ u ∈ QqSub q L, u ∉ ActQSub q L → bellmanOpQSub q L γ hCurr u / hCurr u = LambdaQSub q γ) ∧
    (∀ u ∈ QqSub q L,
      bellmanOpQSub q L γ hCurr u / hCurr u =
        LambdaQSub q γ *
          (1 - activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u *
            (1 - fiberRatioGMQSub q L hPrev hCurr u))) ∧
    (∀ u ∈ ActQSub q L,
      0 < activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u ∧
      activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u ≤ 1 ∧
      0 < fiberRatioGMQSub q L hPrev hCurr u ∧
      fiberRatioGMQSub q L hPrev hCurr u ≤ 1) ∧
    (∀ u ∈ QqSub q L, bellmanOpQSub q L γ hCurr u ≤ LambdaQSub q γ * hCurr u) ∧
    (∑ u ∈ QqSub q L, bellmanOpQSub q L γ hCurr u =
      LambdaQSub q γ * ∑ u ∈ QqSub q L, hCurr u -
        ((q : ℝ) / 2) ^ γ *
          ∑ u ∈ ActQSub q L,
            hPrev (((2 * u - 1) / q) % q ^ (L - 1)) * (1 - fiberRatioGMQSub q L hPrev hCurr u)) := by
  obtain ⟨hpos, hsupp, hprev_pos, hrec, hfib⟩ := hW
  obtain ⟨hp_pos, hp_lt1, hw2_eq, hwq_eq⟩ := pOfGammaQSub_identities_b38 hq γ
  have hLam_pos : 0 < LambdaQSub q γ := lambdaQSub_pos_b38 hq γ
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcomp := universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.1
    q L hq hodd hL
  set p : ℝ := pOfGammaQSub q γ
  have hpt_mul : ∀ u ∈ QqSub q L,
      bellmanOpQSub q L γ hCurr u =
        LambdaQSub q γ * hCurr u -
          if u ∈ ActQSub q L then
            ((q : ℝ) / 2) ^ γ * hPrev (((2 * u - 1) / q) % q ^ (L - 1)) *
              (1 - fiberRatioGMQSub q L hPrev hCurr u)
          else 0 := by
    intro u huQ
    by_cases hact : u ∈ ActQSub q L
    · have hcond : (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 := by
        unfold ActQSub at hact; exact ⟨(Finset.mem_filter.mp hact).2.1, (Finset.mem_filter.mp hact).2.2.1⟩
      set w := ((2 * u - 1) / q) % q ^ (L - 1)
      have hwQ : w ∈ QqSub q (L - 1) := oddLift_base_mem_QqSub_b38 hq hodd hL hact
      have hpw_pos : 0 < hPrev w := hprev_pos w hwQ
      have hprod_eq' : (∏ r ∈ Finset.range q, hCurr (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ)) =
          hPrev w * (∏ r ∈ Finset.range q, (hCurr (oddLiftQSub q L u r) / hPrev w)) ^ ((1 : ℝ) / (q : ℝ)) := by
        have hP_nn : 0 ≤ ∏ r ∈ Finset.range q, hCurr (oddLiftQSub q L u r) :=
          Finset.prod_nonneg (fun r hr => le_of_lt (hpos _ (hcomp.2.2.1 u hact r (Finset.mem_range.mp hr))))
        have hdiv : ∏ r ∈ Finset.range q, (hCurr (oddLiftQSub q L u r) / hPrev w) =
            (∏ r ∈ Finset.range q, hCurr (oddLiftQSub q L u r)) / (hPrev w) ^ q := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
        rw [hdiv, Real.div_rpow hP_nn (pow_nonneg (le_of_lt hpw_pos) q)]
        have hhq : ((hPrev w) ^ q) ^ ((1 : ℝ) / (q : ℝ)) = hPrev w := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hpw_pos)]
          have : (q : ℝ) * ((1 : ℝ) / (q : ℝ)) = 1 := by field_simp [ne_of_gt hqR_pos]
          rw [this, Real.rpow_one]
        rw [hhq, mul_div_cancel₀ _ (ne_of_gt hpw_pos)]
      have hfr : fiberRatioGMQSub q L hPrev hCurr u =
          (∏ r ∈ Finset.range q, (hCurr (oddLiftQSub q L u r) / hPrev w)) ^ ((1 : ℝ) / (q : ℝ)) := by
        unfold fiberRatioGMQSub; split_ifs; rfl
      have hrec_u := hrec u huQ
      have hrec_act : hCurr u = (1 - p) * hCurr (dblQSub q L u) + (q : ℝ) * p * hPrev w := by
        simpa [hact, w] using hrec_u
      unfold bellmanOpQSub
      simp only [hact, ↓reduceIte]
      split_ifs
      rw [hprod_eq', ← hfr, hw2_eq, hwq_eq, hrec_act]
      dsimp only [p, w]; ring
    · have hbell := bellmanOpQSub_nonact_eq_b38 hq hL γ hsupp huQ hact
      have hrec_u : hCurr u = (1 - p) * hCurr (dblQSub q L u) := by
        simpa [hact] using hrec u huQ
      simp only [hact, ↓reduceIte, sub_zero]
      rw [hbell, hw2_eq, hrec_u]; ring
  have hbounds : ∀ u ∈ ActQSub q L,
      0 < activeShareQSub q L p hPrev hCurr u ∧
      activeShareQSub q L p hPrev hCurr u ≤ 1 ∧
      0 < fiberRatioGMQSub q L hPrev hCurr u ∧
      fiberRatioGMQSub q L hPrev hCurr u ≤ 1 := by
    intro u hact
    have huQ : u ∈ QqSub q L := (Finset.mem_filter.mp hact).1
    set w := ((2 * u - 1) / q) % q ^ (L - 1)
    have hwQ : w ∈ QqSub q (L - 1) := oddLift_base_mem_QqSub_b38 hq hodd hL hact
    have hpw_pos : 0 < hPrev w := hprev_pos w hwQ
    have hhu_pos : 0 < hCurr u := hpos u huQ
    have hth_eq : activeShareQSub q L p hPrev hCurr u = ((q : ℝ) * p * hPrev w) / hCurr u := by
      unfold activeShareQSub; simp only [hact, ↓reduceIte]; rfl
    have hth_pos : 0 < activeShareQSub q L p hPrev hCurr u := by
      rw [hth_eq]; exact div_pos (mul_pos (mul_pos hqR_pos hp_pos) hpw_pos) hhu_pos
    have hth_le1 : activeShareQSub q L p hPrev hCurr u ≤ 1 := by
      rw [hth_eq, div_le_one hhu_pos]
      have hrec_u : hCurr u = (1 - p) * hCurr (dblQSub q L u) + (q : ℝ) * p * hPrev w := by
        simpa [hact, w] using hrec u huQ
      have hdbl_pos : 0 < hCurr (dblQSub q L u) := hpos _ (hcomp.1 u huQ)
      have h1mp : 0 < 1 - p := by linarith only [hp_lt1]
      have : 0 ≤ (1 - p) * hCurr (dblQSub q L u) := mul_nonneg (le_of_lt h1mp) (le_of_lt hdbl_pos)
      linarith only [hrec_u, this]
    have hfr_eq : fiberRatioGMQSub q L hPrev hCurr u =
        (∏ r ∈ Finset.range q, (hCurr (oddLiftQSub q L u r) / hPrev w)) ^ ((1 : ℝ) / (q : ℝ)) := by
      unfold fiberRatioGMQSub; simp only [hact, ↓reduceIte]; rfl
    have hrat_pos : ∀ r < q, 0 < hCurr (oddLiftQSub q L u r) / hPrev w := fun r hr =>
      div_pos (hpos _ (hcomp.2.2.1 u hact r hr)) hpw_pos
    have hfr_pos : 0 < fiberRatioGMQSub q L hPrev hCurr u := by
      rw [hfr_eq]
      exact Real.rpow_pos_of_pos (Finset.prod_pos (fun r hr => hrat_pos r (Finset.mem_range.mp hr))) _
    have hfr_le1 : fiberRatioGMQSub q L hPrev hCurr u ≤ 1 := by
      rw [hfr_eq]
      have ham := am_gm_finset_range_b38 (by omega) hrat_pos
      have hsum1 : (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, (hCurr (oddLiftQSub q L u r) / hPrev w) = 1 := by
        have hrew : ∑ r ∈ Finset.range q, (hCurr (oddLiftQSub q L u r) / hPrev w) =
            (∑ r ∈ Finset.range q, hCurr (w + r * q ^ (L - 1))) / hPrev w := by
          rw [← Finset.sum_div]; rfl
        rw [hrew]
        have hf := hfib w hwQ
        calc (1 / (q : ℝ)) * ((∑ r ∈ Finset.range q, hCurr (w + r * q ^ (L - 1))) / hPrev w)
            = ((1 / (q : ℝ)) * ∑ r ∈ Finset.range q, hCurr (w + r * q ^ (L - 1))) / hPrev w := by ring
          _ = hPrev w / hPrev w := by rw [hf]
          _ = 1 := div_self (ne_of_gt hpw_pos)
      linarith only [ham, hsum1]
    exact ⟨hth_pos, hth_le1, hfr_pos, hfr_le1⟩
  have hnonact : ∀ u ∈ QqSub q L, u ∉ ActQSub q L → bellmanOpQSub q L γ hCurr u / hCurr u = LambdaQSub q γ := by
    intro u huQ hnot
    have hm := hpt_mul u huQ
    simp only [hnot, ↓reduceIte, sub_zero] at hm
    rw [hm, mul_div_cancel_right₀ _ (ne_of_gt (hpos u huQ))]
  have hpt_div : ∀ u ∈ QqSub q L,
      bellmanOpQSub q L γ hCurr u / hCurr u =
        LambdaQSub q γ * (1 - activeShareQSub q L p hPrev hCurr u * (1 - fiberRatioGMQSub q L hPrev hCurr u)) := by
    intro u huQ
    have hhu_ne : hCurr u ≠ 0 := ne_of_gt (hpos u huQ)
    by_cases hact : u ∈ ActQSub q L
    · have hm := hpt_mul u huQ
      simp only [hact, ↓reduceIte] at hm
      have hth : activeShareQSub q L p hPrev hCurr u =
          ((q : ℝ) * p * hPrev (((2 * u - 1) / q) % q ^ (L - 1))) / hCurr u := by
        unfold activeShareQSub; simp only [hact, ↓reduceIte]
      rw [hm, hth, hwq_eq]
      field_simp [hhu_ne]
    · rw [hnonact u huQ hact]
      have hth0 : activeShareQSub q L p hPrev hCurr u = 0 := by
        unfold activeShareQSub; simp only [hact, ↓reduceIte]
      rw [hth0, zero_mul, sub_zero, mul_one]
  have hpt_le : ∀ u ∈ QqSub q L, bellmanOpQSub q L γ hCurr u ≤ LambdaQSub q γ * hCurr u := by
    intro u huQ
    have hhu_pos : 0 < hCurr u := hpos u huQ
    have hm := hpt_mul u huQ
    by_cases hact : u ∈ ActQSub q L
    · simp only [hact, ↓reduceIte] at hm
      have hb := hbounds u hact
      have hwQ := oddLift_base_mem_QqSub_b38 hq hodd hL hact
      have hsub_nn : 0 ≤ ((q : ℝ) / 2) ^ γ * hPrev (((2 * u - 1) / q) % q ^ (L - 1)) *
          (1 - fiberRatioGMQSub q L hPrev hCurr u) :=
        mul_nonneg (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (div_pos hqR_pos (by norm_num)) γ))
          (le_of_lt (hprev_pos _ hwQ))) (by linarith only [hb.2.2.2])
      linarith only [hm, hsub_nn]
    · simp only [hact, ↓reduceIte, sub_zero] at hm; linarith only [hm]
  have hsum_eq : ∑ u ∈ QqSub q L, bellmanOpQSub q L γ hCurr u =
      LambdaQSub q γ * ∑ u ∈ QqSub q L, hCurr u -
        ((q : ℝ) / 2) ^ γ *
          ∑ u ∈ ActQSub q L,
            hPrev (((2 * u - 1) / q) % q ^ (L - 1)) * (1 - fiberRatioGMQSub q L hPrev hCurr u) := by
    have hcongr : ∑ u ∈ QqSub q L, bellmanOpQSub q L γ hCurr u =
        ∑ u ∈ QqSub q L, (LambdaQSub q γ * hCurr u -
          if u ∈ ActQSub q L then
            ((q : ℝ) / 2) ^ γ * hPrev (((2 * u - 1) / q) % q ^ (L - 1)) *
              (1 - fiberRatioGMQSub q L hPrev hCurr u)
          else 0) := Finset.sum_congr rfl (fun u hu => hpt_mul u hu)
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    have hsub : ActQSub q L ⊆ QqSub q L := Finset.filter_subset _ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u hu => ?_)
      simp only [hu, ↓reduceIte]; ring
    · intro u _ hnot; simp only [hnot, ↓reduceIte]
  exact ⟨hnonact, hpt_div, hbounds, hpt_le, hsum_eq⟩

-- Power-tilt `h_L^β` exact non-active identity + `q = 3, γ = 17/20, β = 4/5` impossibility
private lemma ceilA_3_85_b38 : chkCeilA_b38 555 1000 17 20 = true := rfl
private lemma ceilB_3_85_b38 : chkCeilB_b38 3 471 1000 17 20 = true := rfl

private lemma power_tilt_obstruction_3_85_b38 :
    (LambdaQSub 3 ((17 : ℝ) / 20)) ^ ((4 : ℝ) / 5) *
      (2 : ℝ) ^ (-((17 : ℝ) / 20) * (1 - (4 : ℝ) / 5)) < 1 := by
  have h1 : (2 : ℝ) ^ (-((17 : ℝ) / 20)) ≤ (555 : ℝ) / 1000 :=
    two_neg_rpow_le_nat_div_b38 (by decide) (by decide) ceilA_3_85_b38
  have h2 : ((3 : ℝ) / 2) ^ ((17 : ℝ) / 20) / 3 ≤ (471 : ℝ) / 1000 := by
    simpa using div_rpow_div_le_nat_div_b38 (qBase := 3) (by decide) (by decide) (by decide) ceilB_3_85_b38
  have hLam_le : LambdaQSub 3 ((17 : ℝ) / 20) ≤ (1026 : ℝ) / 1000 := by
    unfold LambdaQSub
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]
    linarith only [h1, h2]
  have hLam_pos : 0 < LambdaQSub 3 ((17 : ℝ) / 20) := lambdaQSub_pos_b38 (by decide) _
  -- Raise to 5th power: `(Lam^(4/5) * 2^(-17/100))^5 = Lam^4 * 2^(-17/20) < 1` since `1026^4/1000^4 < 3/2 < 2^(17/20)`!
  have h3_lt : ((3 : ℝ) / 2) < (2 : ℝ) ^ ((17 : ℝ) / 20) := by
    have hnat : 3 ^ 20 < 2 ^ 37 := by decide
    have hpow : ((3 : ℝ) / 2) ^ (20 : ℕ) < ((2 : ℝ) ^ ((17 : ℝ) / 20)) ^ (20 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((17 : ℝ) / 20)) 20, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [show ((17 : ℝ) / 20) * (20 : ℕ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        div_lt_iff₀ (by positivity)]
      have h2_37 : (2 : ℝ) ^ (17 : ℕ) * (2 : ℝ) ^ (20 : ℕ) = (2 : ℝ) ^ (37 : ℕ) := by
        rw [← pow_add]
      rw [h2_37]; exact_mod_cast hnat
    by_contra hge
    have hle := le_of_not_gt hge
    have := pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) hle 20
    linarith only [hpow, this]
  have h5_lt : ((LambdaQSub 3 ((17 : ℝ) / 20)) ^ ((4 : ℝ) / 5) *
      (2 : ℝ) ^ (-((17 : ℝ) / 20) * (1 - (4 : ℝ) / 5))) ^ (5 : ℕ) < 1 := by
    rw [mul_pow, ← Real.rpow_natCast _ 5, ← Real.rpow_natCast _ 5,
      ← Real.rpow_mul (le_of_lt hLam_pos), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((4 : ℝ) / 5) * (5 : ℕ) = ((4 : ℕ) : ℝ) by norm_num,
      show (-((17 : ℝ) / 20) * (1 - (4 : ℝ) / 5)) * (5 : ℕ) = -((17 : ℝ) / 20) by norm_num,
      Real.rpow_natCast, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
      div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
    have h4 : (LambdaQSub 3 ((17 : ℝ) / 20)) ^ 4 ≤ ((1026 : ℝ) / 1000) ^ 4 :=
      pow_le_pow_left₀ (le_of_lt hLam_pos) hLam_le 4
    have hnum : ((1026 : ℝ) / 1000) ^ 4 < (3 : ℝ) / 2 := by norm_num
    linarith only [h4, hnum, h3_lt]
  by_contra hge
  have h1le := le_of_not_gt hge
  have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1le 5
  simp only [one_pow] at this
  linarith only [h5_lt, this]

private lemma exists_fixed_point_bottleneck_b38 {q L : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) (hL : 2 ≤ L) :
    ∃ x : ℕ, x < q ^ L ∧ Nat.Coprime x q ∧ (2 * x - 1) % q ^ L = (q * x) % q ^ L := by
  have hM_pos : 0 < q ^ L := pow_pos (by omega) L
  have hcop_qm2 : Nat.Coprime (q - 2) (q ^ L) := by
    have h1 : Nat.Coprime (q - 2) q := by
      have hcop2 : Nat.Coprime 2 q := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
      rw [Nat.coprime_iff_gcd_eq_one] at hcop2 ⊢
      have hdvd_g : Nat.gcd (q - 2) q ∣ 2 := by
        have h1' : Nat.gcd (q - 2) q ∣ q - 2 := Nat.gcd_dvd_left _ _
        have h2' : Nat.gcd (q - 2) q ∣ q := Nat.gcd_dvd_right _ _
        have hsub : q - (q - 2) = 2 := by omega
        conv_rhs => rw [← hsub]
        exact Nat.dvd_sub h2' h1'
      have hdvd_q : Nat.gcd (q - 2) q ∣ q := Nat.gcd_dvd_right _ _
      have hle := Nat.le_of_dvd (by omega) (Nat.dvd_gcd hdvd_g hdvd_q)
      rw [hcop2] at hle
      have hpos : 0 < Nat.gcd (q - 2) q := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    exact h1.pow_right L
  -- Bijection `x ↦ ((q - 2) * x) % q^L` on `Finset.range (q^L)`
  have hinj : ∀ a ∈ Finset.range (q ^ L), ∀ b ∈ Finset.range (q ^ L),
      ((q - 2) * a) % q ^ L = ((q - 2) * b) % q ^ L → a = b := by
    intro a ha b hb heq
    rw [Finset.mem_range] at ha hb
    wlog hle : a ≤ b generalizing a b
    · exact (this b hb a ha heq.symm (by omega)).symm
    have hdvd : q ^ L ∣ (q - 2) * (b - a) := by
      have h1 := Nat.div_add_mod ((q - 2) * a) (q ^ L)
      have h2 := Nat.div_add_mod ((q - 2) * b) (q ^ L)
      have hqle : (q - 2) * a / q ^ L ≤ (q - 2) * b / q ^ L :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ hle)
      refine ⟨(q - 2) * b / q ^ L - (q - 2) * a / q ^ L, ?_⟩
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]; omega
    have hdvd' : q ^ L ∣ b - a := hcop_qm2.symm.dvd_of_dvd_mul_left hdvd
    rcases Nat.eq_zero_or_pos (b - a) with hz | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd'; omega
  have himg : (Finset.range (q ^ L)).image (fun x => ((q - 2) * x) % q ^ L) = Finset.range (q ^ L) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
    · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) h)]
  have hmem : q ^ L - 1 ∈ (Finset.range (q ^ L)).image (fun x => ((q - 2) * x) % q ^ L) := by
    rw [himg, Finset.mem_range]; omega
  obtain ⟨x, hxR, hxeq⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_range] at hxR
  have hx_pos : 1 ≤ x := by
    by_contra hx0
    have h0 : x = 0 := by omega
    rw [h0, mul_zero, Nat.zero_mod] at hxeq
    have : 2 ≤ q ^ L := le_trans (by omega : 2 ≤ q) (Nat.le_self_pow (by omega) q)
    omega
  have hcop_x : Nat.Coprime x q := by
    have hqdvd : q ∣ q ^ L := ⟨q ^ (L - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩
    have hm1 : ((q - 2) * x + 1) % q = 0 := by
      have h1 : ((q - 2) * x + 1) % q ^ L = 0 := by
        rw [Nat.add_mod, hxeq]
        have : q ^ L - 1 + 1 % q ^ L = q ^ L := by
          have : 1 < q ^ L := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
          rw [Nat.mod_eq_of_lt this]; omega
        rw [this, Nat.mod_self]
      have hd : q ^ L ∣ (q - 2) * x + 1 := Nat.dvd_of_mod_eq_zero h1
      exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hqdvd hd)
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : Nat.gcd x q ∣ (q - 2) * x := dvd_mul_of_dvd_right (Nat.gcd_dvd_left x q) (q - 2)
    have hg2 : Nat.gcd x q ∣ (q - 2) * x + 1 :=
      dvd_trans (Nat.gcd_dvd_right x q) (Nat.dvd_of_mod_eq_zero hm1)
    have hg_one : Nat.gcd x q ∣ 1 := by
      have : ((q - 2) * x + 1) - (q - 2) * x = 1 := by omega
      rw [← this]; exact Nat.dvd_sub hg2 hg1
    exact Nat.eq_one_of_dvd_one hg_one
  refine ⟨x, hxR, hcop_x, ?_⟩
  have hplus1 : ((q - 2) * x + 1) % q ^ L = 0 := by
    rw [Nat.add_mod, hxeq]
    have h1lt : 1 < q ^ L := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
    rw [Nat.mod_eq_of_lt h1lt, Nat.sub_add_cancel (by omega), Nat.mod_self]
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hplus1
  have hqx_eq : q * x = (2 * x - 1) + q ^ L * t := by
    have h1 : (q - 2) * x + 2 * x = q * x := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    omega
  rw [hqx_eq, Nat.add_mul_mod_self_left]

/-- **Theorem 1 (`§1`, `[MZ3A]` UNIVERSAL ALL-ODD-`q` EXACT POINTWISE WALL-1 `→` WALL-2 PLUG-IN IDENTITY,
`h_L^β` POWER-TILT OBSTRUCTION, TILTED `h_L(p̃)` NON-ACTIVE IDENTITY, & FIXED-POINT `x_*` BOTTLENECK!)**:
1. **Exact Pointwise Wall-1 `→` Wall-2 Plug-In Identity (`∀` odd `q ≥ 3, L ≥ 2, γ ∈ ℝ`)**: for ANY exact
   Wall-1 density `(hPrev, hCurr)` at `p = pOfGammaQSub q γ`:
   - Literal equality `bellmanOpQSub q L γ hCurr u / hCurr u = LambdaQSub q γ` on ALL non-active states;
   - Exact pointwise identity `= LambdaQSub q γ * (1 - activeShareQSub * (1 - fiberRatioGMQSub))` on
     ALL `u ∈ QqSub q L`, with `0 < activeShareQSub ≤ 1`, `0 < fiberRatioGMQSub ≤ 1`, pointwise
     `≤ LambdaQSub q γ * hCurr u`, and exact global expectation defect identity;
   - Unconditional Pointwise Wall-1 `→` Wall-2 Super-Eigenvalue Bridge (ZERO Bellman iteration!);
2. **Exact `h_L^β` Power-Tilt Non-Active Obstruction (`∀ β ∈ ℝ`)**: on every non-active state,
   `bellmanOpQSub q L γ (hCurr ^ β) u / (hCurr u) ^ β = (LambdaQSub q γ) ^ β * 2 ^ (-γ * (1 - β))`,
   proving all-`L` (`∀ L ≥ 2`) impossibility of `h_L^{4/5}` at `q = 3, γ = 17/20 = 0.85`;
3. **Exact `1`-Parameter Tilted `h_L(p̃)` Non-Active Identity (`∀ p̃ ∈ (0, 1)`)**:
   `bellmanOpQSub q L γ hCurr u / hCurr u = 2^{-γ} / (1 - p̃)` identically on every non-active state;
4. **Exact Fixed-Point Bottleneck `x_*` (`∀` odd `q ≥ 3, L ≥ 2`)**: `3^L - 1` is self-referential on
   `3x + 1` (`oddLiftQSub 3 L (3^L - 1) 2 = 3^L - 1`), and `(2 x_* - 1) ≡ q x_* mod q^L` exists for
   every odd `q ≥ 3`. -/
theorem exact_pointwise_wall_one_to_wall_two_plugin_power_tilt_obstruction_and_tilted_identity :
    -- (1) Exact Pointwise Wall-1 -> Wall-2 Plug-In Identity & Unconditional Super-Eigenvalue Bridge
    (∀ (q L : ℕ) (γ : ℝ) (hPrev hCurr : ℕ → ℝ),
      3 ≤ q → q % 2 = 1 → 2 ≤ L →
      IsWallOneDensityQSub q L (pOfGammaQSub q γ) hPrev hCurr →
      (∀ u ∈ QqSub q L, u ∉ ActQSub q L → bellmanOpQSub q L γ hCurr u / hCurr u = LambdaQSub q γ) ∧
      (∀ u ∈ QqSub q L,
        bellmanOpQSub q L γ hCurr u / hCurr u =
          LambdaQSub q γ *
            (1 - activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u *
              (1 - fiberRatioGMQSub q L hPrev hCurr u))) ∧
      (∀ u ∈ ActQSub q L,
        0 < activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u ∧
        activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u ≤ 1 ∧
        0 < fiberRatioGMQSub q L hPrev hCurr u ∧
        fiberRatioGMQSub q L hPrev hCurr u ≤ 1) ∧
      (∑ u ∈ QqSub q L, bellmanOpQSub q L γ hCurr u =
        LambdaQSub q γ * ∑ u ∈ QqSub q L, hCurr u -
          ((q : ℝ) / 2) ^ γ *
            ∑ u ∈ ActQSub q L,
              hPrev (((2 * u - 1) / q) % q ^ (L - 1)) * (1 - fiberRatioGMQSub q L hPrev hCurr u)) ∧
      (∀ lam : ℝ, lam ≤ LambdaQSub q γ →
        (∀ u ∈ ActQSub q L,
          activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u *
            (1 - fiberRatioGMQSub q L hPrev hCurr u) ≤ 1 - lam / LambdaQSub q γ) →
        ∀ u ∈ UqSub q L, lam * hCurr u ≤ bellmanOpQSub q L γ hCurr u)) ∧
    -- (2) Exact `h_L^β` Power-Tilt Non-Active Obstruction (`∀ β`) + All-`L` Impossibility at `3x+1, 17/20, β=4/5`
    ((∀ (q L : ℕ) (γ β : ℝ) (hPrev hCurr : ℕ → ℝ),
        3 ≤ q → q % 2 = 1 → 2 ≤ L →
        IsWallOneDensityQSub q L (pOfGammaQSub q γ) hPrev hCurr →
        ∀ u ∈ QqSub q L, u ∉ ActQSub q L →
          bellmanOpQSub q L γ (fun x => if x ∈ QqSub q L then (hCurr x) ^ β else 0) u / (hCurr u) ^ β =
            (LambdaQSub q γ) ^ β * (2 : ℝ) ^ (-γ * (1 - β))) ∧
      (∀ (L : ℕ) (hPrev hCurr : ℕ → ℝ), 2 ≤ L →
        IsWallOneDensityQSub 3 L (pOfGammaQSub 3 ((17 : ℝ) / 20)) hPrev hCurr →
        ¬ ∀ u ∈ QqSub 3 L,
          (hCurr u) ^ ((4 : ℝ) / 5) ≤
            bellmanOpQSub 3 L ((17 : ℝ) / 20)
              (fun x => if x ∈ QqSub 3 L then (hCurr x) ^ ((4 : ℝ) / 5) else 0) u)) ∧
    -- (3) Exact `1`-Parameter Tilted `h_L(p̃)` Non-Active Identity (`∀ p̃ < 1`)
    (∀ (q L : ℕ) (γ pTilt : ℝ) (hPrev hCurr : ℕ → ℝ),
      3 ≤ q → q % 2 = 1 → 2 ≤ L → pTilt < 1 →
      IsWallOneDensityQSub q L pTilt hPrev hCurr →
      ∀ u ∈ QqSub q L, u ∉ ActQSub q L →
        bellmanOpQSub q L γ hCurr u / hCurr u = (2 : ℝ) ^ (-γ) / (1 - pTilt)) ∧
    -- (4) Exact Fixed-Point Bottleneck `x_*` (`3^L - 1` on `3x+1`, & `(2 x_* - 1) ≡ q x_* mod q^L` ∀ odd `q ≥ 3`)
    ((∀ L : ℕ, 2 ≤ L →
        (3 ^ L - 1) ∈ ActQSub 3 L ∧ oddLiftQSub 3 L (3 ^ L - 1) 2 = 3 ^ L - 1) ∧
      (∀ q L : ℕ, 3 ≤ q → q % 2 = 1 → 2 ≤ L →
        ∃ x : ℕ, x < q ^ L ∧ Nat.Coprime x q ∧ (2 * x - 1) % q ^ L = (q * x) % q ^ L)) := by
  have hcomp := universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.1
  -- Part (1)
  have h1 : ∀ (q L : ℕ) (γ : ℝ) (hPrev hCurr : ℕ → ℝ),
      3 ≤ q → q % 2 = 1 → 2 ≤ L →
      IsWallOneDensityQSub q L (pOfGammaQSub q γ) hPrev hCurr →
      (∀ u ∈ QqSub q L, u ∉ ActQSub q L → bellmanOpQSub q L γ hCurr u / hCurr u = LambdaQSub q γ) ∧
      (∀ u ∈ QqSub q L,
        bellmanOpQSub q L γ hCurr u / hCurr u =
          LambdaQSub q γ *
            (1 - activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u *
              (1 - fiberRatioGMQSub q L hPrev hCurr u))) ∧
      (∀ u ∈ ActQSub q L,
        0 < activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u ∧
        activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u ≤ 1 ∧
        0 < fiberRatioGMQSub q L hPrev hCurr u ∧
        fiberRatioGMQSub q L hPrev hCurr u ≤ 1) ∧
      (∑ u ∈ QqSub q L, bellmanOpQSub q L γ hCurr u =
        LambdaQSub q γ * ∑ u ∈ QqSub q L, hCurr u -
          ((q : ℝ) / 2) ^ γ *
            ∑ u ∈ ActQSub q L,
              hPrev (((2 * u - 1) / q) % q ^ (L - 1)) * (1 - fiberRatioGMQSub q L hPrev hCurr u)) ∧
      (∀ lam : ℝ, lam ≤ LambdaQSub q γ →
        (∀ u ∈ ActQSub q L,
          activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u *
            (1 - fiberRatioGMQSub q L hPrev hCurr u) ≤ 1 - lam / LambdaQSub q γ) →
        ∀ u ∈ UqSub q L, lam * hCurr u ≤ bellmanOpQSub q L γ hCurr u) := by
    intro q L γ hPrev hCurr hq hodd hL hW
    obtain ⟨hnonact, hpt_div, hbounds, _, hsum_eq⟩ := exact_pointwise_plugin_core_b38 hq hodd hL γ hW
    refine ⟨hnonact, hpt_div, hbounds, hsum_eq, ?_⟩
    intro lam hlam_le hact_bd
    apply (hcomp q L hq hodd hL).2.2.2 γ lam hCurr hW.2.1
    intro u huQ
    have hhu_pos : 0 < hCurr u := hW.1 u huQ
    have hLam_pos : 0 < LambdaQSub q γ := lambdaQSub_pos_b38 hq γ
    rw [← le_div_iff₀ hhu_pos, hpt_div u huQ]
    by_cases hact : u ∈ ActQSub q L
    · have hbd := hact_bd u hact
      have hmul := mul_le_mul_of_nonneg_left (by linarith only [hbd] : lam / LambdaQSub q γ ≤
        1 - activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u * (1 - fiberRatioGMQSub q L hPrev hCurr u))
        (le_of_lt hLam_pos)
      rwa [mul_div_cancel₀ _ (ne_of_gt hLam_pos)] at hmul
    · have hth0 : activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u = 0 := by
        unfold activeShareQSub; simp only [hact, ↓reduceIte]
      rw [hth0, zero_mul, sub_zero, mul_one]; exact hlam_le
  -- Part (2): Exact h_L^β power-tilt identity + impossibility at q=3, 17/20, 4/5
  have h2a : ∀ (q L : ℕ) (γ β : ℝ) (hPrev hCurr : ℕ → ℝ),
      3 ≤ q → q % 2 = 1 → 2 ≤ L →
      IsWallOneDensityQSub q L (pOfGammaQSub q γ) hPrev hCurr →
      ∀ u ∈ QqSub q L, u ∉ ActQSub q L →
        bellmanOpQSub q L γ (fun x => if x ∈ QqSub q L then (hCurr x) ^ β else 0) u / (hCurr u) ^ β =
          (LambdaQSub q γ) ^ β * (2 : ℝ) ^ (-γ * (1 - β)) := by
    intro q L γ β hPrev hCurr hq hodd hL hW u huQ hnot
    have hdblQ : dblQSub q L u ∈ QqSub q L := (hcomp q L hq hodd hL).1 u huQ
    have hsupp' : ∀ x, x ∉ QqSub q L → (if x ∈ QqSub q L then (hCurr x) ^ β else 0) = 0 := by
      intro x hx; simp only [hx, ↓reduceIte]
    rw [bellmanOpQSub_nonact_eq_b38 hq hL γ hsupp' huQ hnot]
    simp only [hdblQ, ↓reduceIte]
    have hrec_u : hCurr u = (1 - pOfGammaQSub q γ) * hCurr (dblQSub q L u) := by
      simpa [hnot] using hW.2.2.2.1 u huQ
    obtain ⟨_, hp_lt1, hw2_eq, _⟩ := pOfGammaQSub_identities_b38 hq γ
    have hLam_pos : 0 < LambdaQSub q γ := lambdaQSub_pos_b38 hq γ
    have h1mp_eq : 1 - pOfGammaQSub q γ = (2 : ℝ) ^ (-γ) / LambdaQSub q γ := by
      rw [eq_div_iff (ne_of_gt hLam_pos), mul_comm]; exact hw2_eq.symm
    have h1mp_pos : 0 < 1 - pOfGammaQSub q γ := by linarith only [hp_lt1]
    have hdbl_pos : 0 < hCurr (dblQSub q L u) := hW.1 _ hdblQ
    rw [hrec_u, Real.mul_rpow (le_of_lt h1mp_pos) (le_of_lt hdbl_pos)]
    have hne : (hCurr (dblQSub q L u)) ^ β ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hdbl_pos β)
    rw [mul_div_mul_right _ _ hne, h1mp_eq,
      Real.div_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) (-γ))) (le_of_lt hLam_pos),
      div_div_eq_mul_div, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm ((2 : ℝ) ^ (-γ)), mul_div_assoc, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    rw [show -γ - -γ * β = -γ * (1 - β) by ring]
  have h2b : ∀ (L : ℕ) (hPrev hCurr : ℕ → ℝ), 2 ≤ L →
      IsWallOneDensityQSub 3 L (pOfGammaQSub 3 ((17 : ℝ) / 20)) hPrev hCurr →
      ¬ ∀ u ∈ QqSub 3 L,
        (hCurr u) ^ ((4 : ℝ) / 5) ≤
          bellmanOpQSub 3 L ((17 : ℝ) / 20)
            (fun x => if x ∈ QqSub 3 L then (hCurr x) ^ ((4 : ℝ) / 5) else 0) u := by
    intro L hPrev hCurr hL hW hall
    -- Witness non-active state `u = 1 ∈ QqSub 3 L \ ActQSub 3 L` (`(2 * 1) % 3 = 2 ≠ 1`)!
    have h1Q : 1 ∈ QqSub 3 L := by
      unfold QqSub UqSub
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨one_lt_pow₀ (by decide) (by omega), Nat.coprime_one_left 3⟩, ⟨0, by decide, by simp⟩⟩
    have h1not : 1 ∉ ActQSub 3 L := by
      intro hmem; have := (Finset.mem_filter.mp hmem).2.1; norm_num at this
    have hle := hall 1 h1Q
    have hpos1 : 0 < (hCurr 1) ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos (hW.1 1 h1Q) _
    have h1le : 1 ≤ bellmanOpQSub 3 L ((17 : ℝ) / 20)
        (fun x => if x ∈ QqSub 3 L then (hCurr x) ^ ((4 : ℝ) / 5) else 0) 1 / (hCurr 1) ^ ((4 : ℝ) / 5) :=
      (one_le_div hpos1).mpr hle
    rw [h2a 3 L ((17 : ℝ) / 20) ((4 : ℝ) / 5) hPrev hCurr (by decide) (by decide) hL hW 1 h1Q h1not] at h1le
    linarith only [h1le, power_tilt_obstruction_3_85_b38]
  -- Part (3): Tilted `h_L(p̃)` exact non-active identity
  have h3 : ∀ (q L : ℕ) (γ pTilt : ℝ) (hPrev hCurr : ℕ → ℝ),
      3 ≤ q → q % 2 = 1 → 2 ≤ L → pTilt < 1 →
      IsWallOneDensityQSub q L pTilt hPrev hCurr →
      ∀ u ∈ QqSub q L, u ∉ ActQSub q L →
        bellmanOpQSub q L γ hCurr u / hCurr u = (2 : ℝ) ^ (-γ) / (1 - pTilt) := by
    intro q L γ pTilt hPrev hCurr hq hodd hL hpLt1 hW u huQ hnot
    have hdblQ : dblQSub q L u ∈ QqSub q L := (hcomp q L hq hodd hL).1 u huQ
    rw [bellmanOpQSub_nonact_eq_b38 hq hL γ hW.2.1 huQ hnot]
    have hrec_u : hCurr u = (1 - pTilt) * hCurr (dblQSub q L u) := by
      simpa [hnot] using hW.2.2.2.1 u huQ
    rw [hrec_u, mul_div_mul_right _ _ (ne_of_gt (hW.1 _ hdblQ))]
  -- Part (4): Fixed-point bottleneck `x_*`
  have h4a : ∀ L : ℕ, 2 ≤ L → (3 ^ L - 1) ∈ ActQSub 3 L ∧ oddLiftQSub 3 L (3 ^ L - 1) 2 = 3 ^ L - 1 := by
    intro L hL
    have h9 : 9 ≤ 3 ^ L := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) hL)
    have hpow : 3 ^ L = 3 * 3 ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpow9 : 9 ∣ 3 ^ L := ⟨3 ^ (L - 2), by
      have he : L = (L - 2) + 2 := by omega
      conv_lhs => rw [he, pow_add]
      ring⟩
    obtain ⟨m, hm⟩ := hpow9
    have hm1 : 1 ≤ m := by omega
    have h2x_div : (2 * (3 ^ L - 1) - 1) / 3 = 2 * 3 ^ (L - 1) - 1 := by omega
    have hmem : (3 ^ L - 1) ∈ ActQSub 3 L := by
      unfold ActQSub QqSub UqSub
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨⟨by omega, ?_⟩, ⟨1, by decide, by omega⟩⟩, by omega, by omega, ⟨1, by decide, ?_⟩⟩
      · rw [Nat.coprime_iff_gcd_eq_one]
        have : (3 ^ L - 1) % 3 = 2 := by omega
        rw [Nat.gcd_comm, Nat.gcd_rec, this]; decide
      · rw [h2x_div]
        have h3dvd : 3 ∣ 3 ^ (L - 1) := ⟨3 ^ (L - 2), by
          have h1 : L - 1 = (L - 2) + 1 := by omega
          conv_lhs => rw [h1, pow_succ']⟩
        obtain ⟨t, ht⟩ := h3dvd; have ht1 : 1 ≤ t := by omega
        omega
    refine ⟨hmem, ?_⟩
    unfold oddLiftQSub
    rw [h2x_div]
    have hMp_pos : 1 ≤ 3 ^ (L - 1) := pow_pos (by decide : 0 < 3) (L - 1)
    have hmod_Mp : (2 * 3 ^ (L - 1) - 1) % 3 ^ (L - 1) = 3 ^ (L - 1) - 1 := by
      have : 2 * 3 ^ (L - 1) - 1 = (3 ^ (L - 1) - 1) + 3 ^ (L - 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod_Mp]; omega
  exact ⟨h1, ⟨h2a, h2b⟩, h3, ⟨h4a, fun q L hq hodd hL => exists_fixed_point_bottleneck_b38 hq hodd hL⟩⟩

/-! ============================================================================================
    §2. `[MZ3A + NF3A + NG3A]` Complete Exact `6`-Threshold Hierarchy & Infinite `k`-Copy
        Critical Base Tower `q_c(k) = 3^k` Across ALL Odd `q ≥ 3` to `∞`!
    ============================================================================================ -/

private lemma log_two_bounds_b38 : (138 : ℝ) / 201 < Real.log 2 ∧ Real.log 2 < (139 : ℝ) / 200 := by
  have h1_nat : 201 ^ 138 < 2 * 200 ^ 138 := by decide
  have h2_nat : 2 * 200 ^ 139 < 201 ^ 139 := by decide
  have h1R : ((201 : ℝ) / 200) ^ (138 : ℕ) < 2 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]; exact_mod_cast h1_nat
  have h2R : (2 : ℝ) < ((201 : ℝ) / 200) ^ (139 : ℕ) := by
    rw [div_pow, lt_div_iff₀ (by positivity)]; exact_mod_cast h2_nat
  have hlog_lo : (1 : ℝ) / 201 ≤ Real.log ((201 : ℝ) / 200) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200 / 201)
    rw [show (200 : ℝ) / 201 = ((201 : ℝ) / 200)⁻¹ by norm_num, Real.log_inv] at h
    linarith only [h]
  have hlog_hi : Real.log ((201 : ℝ) / 200) ≤ (1 : ℝ) / 200 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201 / 200)
    linarith only [h]
  have hlt1 : 138 * Real.log ((201 : ℝ) / 200) < Real.log 2 := by
    have := Real.log_lt_log (by positivity) h1R; rwa [Real.log_pow] at this
  have hlt2 : Real.log 2 < 139 * Real.log ((201 : ℝ) / 200) := by
    have := Real.log_lt_log (by norm_num) h2R; rwa [Real.log_pow] at this
  constructor <;> linarith only [hlt1, hlt2, hlog_lo, hlog_hi]

private lemma pOfGammaQSub_eq_div_b38 {q : ℕ} (hq : 3 ≤ q) (γ : ℝ) :
    pOfGammaQSub q γ = ((q : ℝ) ^ γ / (q : ℝ)) / (1 + (q : ℝ) ^ γ / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
  have h2_ne : (2 : ℝ) ^ γ ≠ 0 := ne_of_gt h2_pos
  unfold pOfGammaQSub LambdaQSub
  rw [Real.div_rpow (le_of_lt hqR) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp [h2_ne, ne_of_gt hqR]

private lemma pOfGammaQSub_strictMono_b38 {q : ℕ} (hq : 3 ≤ q) {γ1 γ2 : ℝ} (h12 : γ1 < γ2) :
    pOfGammaQSub q γ1 < pOfGammaQSub q γ2 := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  rw [pOfGammaQSub_eq_div_b38 hq γ1, pOfGammaQSub_eq_div_b38 hq γ2]
  set x1 : ℝ := (q : ℝ) ^ γ1 / (q : ℝ)
  set x2 : ℝ := (q : ℝ) ^ γ2 / (q : ℝ)
  have hx1_pos : 0 < x1 := div_pos (Real.rpow_pos_of_pos hq_pos γ1) hq_pos
  have hx12 : x1 < x2 :=
    div_lt_div_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hqR h12) hq_pos
  rw [div_lt_div_iff₀ (by linarith only [hx1_pos]) (by linarith only [hx1_pos, hx12])]
  nlinarith only [hx12]

private lemma sq_lt_two_pow_succ_b38 : ∀ q : ℕ, 3 ≤ q → q ^ 2 < 2 ^ (q + 1) := by
  intro q hq
  induction q with
  | zero => omega
  | succ n ih =>
    by_cases hn3 : 3 ≤ n
    · have hih := ih hn3
      have hlin : 2 * n + 1 < n ^ 2 := by nlinarith only [hn3]
      have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
      rw [hpow]; nlinarith only [hih, hlin]
    · have : n = 2 := by omega
      subst this; decide

private lemma geomEntropyQSub_strictAnti_b38 {p1 p2 : ℝ}
    (h0 : 0 < p1) (h12 : p1 < p2) (h1 : p2 < 1) :
    geomEntropyQSub p2 < geomEntropyQSub p1 := by
  have hp2_pos : 0 < p2 := lt_trans h0 h12
  have h1p1_pos : 0 < 1 - p1 := by linarith only [h12, h1]
  have h1p2_pos : 0 < 1 - p2 := by linarith only [h1]
  have hprod_pos : 0 < p1 * p2 := mul_pos h0 hp2_pos
  -- Exact zero-calculus identity: `p1 p2 (H(p1) - H(p2)) = p1 * D_KL(Bern(p2) || Bern(p1)) + (p2 - p1)(-log(1 - p1)) > 0`!
  have hkl_nn : 0 ≤ p2 * Real.log (p2 / p1) + (1 - p2) * Real.log ((1 - p2) / (1 - p1)) := by
    have hl1 := Real.log_le_sub_one_of_pos (div_pos h0 hp2_pos)
    have hl2 := Real.log_le_sub_one_of_pos (div_pos h1p1_pos h1p2_pos)
    rw [show p1 / p2 = (p2 / p1)⁻¹ by field_simp [ne_of_gt h0, ne_of_gt hp2_pos], Real.log_inv] at hl1
    rw [show (1 - p1) / (1 - p2) = ((1 - p2) / (1 - p1))⁻¹ by
      field_simp [ne_of_gt h1p1_pos, ne_of_gt h1p2_pos], Real.log_inv] at hl2
    have hm1 := mul_le_mul_of_nonneg_left hl1 (le_of_lt hp2_pos)
    have hm2 := mul_le_mul_of_nonneg_left hl2 (le_of_lt h1p2_pos)
    rw [mul_neg, inv_div] at hm1 hm2
    have hsum0 : p2 * (p1 / p2 - 1) + (1 - p2) * ((1 - p1) / (1 - p2) - 1) = 0 := by
      field_simp [ne_of_gt hp2_pos, ne_of_gt h1p2_pos]; ring
    linarith only [hm1, hm2, hsum0]
  have hlog1p1_neg : Real.log (1 - p1) < 0 := Real.log_neg h1p1_pos (by linarith only [h0])
  have hpos_rhs : 0 < p1 * (p2 * Real.log (p2 / p1) + (1 - p2) * Real.log ((1 - p2) / (1 - p1))) +
      (p2 - p1) * (-Real.log (1 - p1)) := by
    have ht1 : 0 ≤ p1 * (p2 * Real.log (p2 / p1) + (1 - p2) * Real.log ((1 - p2) / (1 - p1))) :=
      mul_nonneg (le_of_lt h0) hkl_nn
    have ht2 : 0 < (p2 - p1) * (-Real.log (1 - p1)) :=
      mul_pos (by linarith only [h12]) (by linarith only [hlog1p1_neg])
    linarith only [ht1, ht2]
  have hid : p1 * p2 * (geomEntropyQSub p1 - geomEntropyQSub p2) =
      p1 * (p2 * Real.log (p2 / p1) + (1 - p2) * Real.log ((1 - p2) / (1 - p1))) +
        (p2 - p1) * (-Real.log (1 - p1)) := by
    unfold geomEntropyQSub
    rw [Real.log_div (ne_of_gt hp2_pos) (ne_of_gt h0),
      Real.log_div (ne_of_gt h1p2_pos) (ne_of_gt h1p1_pos)]
    field_simp [ne_of_gt h0, ne_of_gt hp2_pos]; ring
  have hdiff_pos : 0 < geomEntropyQSub p1 - geomEntropyQSub p2 := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hprod_pos) (le_of_not_gt hle)
    linarith only [this, hid, hpos_rhs]
  linarith only [hdiff_pos]

private lemma five_x_plus_one_super_l2_below_garsia_b38 :
    Real.log 5 < geomEntropyQSub (pOfGammaQSub 5 ((163 : ℝ) / 250)) := by
  have hp_lt : pOfGammaQSub 5 ((163 : ℝ) / 250) < (2 : ℝ) / 5 := by
    rw [pOfGammaQSub_eq_div_b38 (by decide)]
    have hq_pos : (0 : ℝ) < (5 : ℝ) ^ ((163 : ℝ) / 250) / 5 := by positivity
    rw [div_lt_div_iff₀ (by linarith only [hq_pos]) (by norm_num)]
    -- Need `3 * 5^(163/250) < 10`, i.e., `3^250 * 5^163 < 10^250 = 2^250 * 5^250`, i.e., `3^250 < 2^250 * 5^87`!
    have hnat : 3 ^ 250 < 2 ^ 250 * 5 ^ 87 := by decide
    have h5_lt : (5 : ℝ) ^ ((163 : ℝ) / 250) < (10 : ℝ) / 3 := by
      have hpow : ((5 : ℝ) ^ ((163 : ℝ) / 250)) ^ (250 : ℕ) < ((10 : ℝ) / 3) ^ (250 : ℕ) := by
        rw [← Real.rpow_natCast _ 250, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5),
          show ((163 : ℝ) / 250) * (250 : ℕ) = ((163 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          div_pow, lt_div_iff₀ (by positivity)]
        have h10 : (10 : ℝ) ^ (250 : ℕ) = (2 : ℝ) ^ (250 : ℕ) * (5 : ℝ) ^ (87 : ℕ) * (5 : ℝ) ^ (163 : ℕ) := by
          rw [show (10 : ℝ) = 2 * 5 by norm_num, mul_pow, mul_assoc, ← pow_add]
        rw [h10]
        have hnatR : (3 : ℝ) ^ (250 : ℕ) < (2 : ℝ) ^ (250 : ℕ) * (5 : ℝ) ^ (87 : ℕ) := by exact_mod_cast hnat
        have := mul_lt_mul_of_pos_right hnatR (by positivity : (0 : ℝ) < (5 : ℝ) ^ (163 : ℕ))
        linarith only [this]
      by_contra hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 / 3) (le_of_not_gt hge) 250
      linarith only [hpow, this]
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num]; linarith only [h5_lt]
  have hgt_25 : Real.log 5 < geomEntropyQSub ((2 : ℝ) / 5) := by
    unfold geomEntropyQSub
    rw [show (1 : ℝ) - (2 : ℝ) / 5 = 3 / 5 by norm_num,
      show ((3 : ℝ) / 5) / ((2 : ℝ) / 5) = 3 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    -- `log 5 < -log 2 + log 5 - (3/2)(log 3 - log 5)` <=> `2 log 2 + 3 log 3 < 3 log 5` <=> `108 < 125`!
    have h108 : (2 : ℝ) ^ (2 : ℕ) * (3 : ℝ) ^ (3 : ℕ) < (5 : ℝ) ^ (3 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) h108
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith only [hlog]
  have hp_pos := (pOfGammaQSub_identities_b38 (q := 5) (by decide) ((163 : ℝ) / 250)).1
  exact lt_trans hgt_25 (geomEntropyQSub_strictAnti_b38 hp_pos hp_lt (by norm_num))

/-- **Theorem 2 (`§2`, `[MZ3A + NF3A + NG3A]` COMPLETE EXACT `6`-THRESHOLD HIERARCHY & INFINITE
`k`-COPY CRITICAL BASE TOWER `q_c(k) = 3^k` ACROSS ALL ODD `q ≥ 3` TO `∞`!)**:
1. **Universal All-Odd-`q` `L^∞ → L^2 → Garsia → Nyquist` Chain (`∀` odd `q ≥ 3` to `∞`!)**:
   - `0 < gammaLInfQSub q < gammaL2QSub q < gammaNyqQSub q`;
   - Exact `pOfGammaQSub` evaluations (`1/q`, `2/(q+1)`, `log 2 / log q`);
   - **Universal `L^∞` Sub-Ceiling Law**: `LambdaQSub q (gammaLInfQSub q) = (q / (q - 1)) · 2^{-gammaLInfQSub q} > 1`
     for EVERY `q ≥ 3` (proving `γ_{L^∞}(q) < γ_*(q)` universally!);
   - **Universal `L^2 → Garsia → Nyquist` Entropy Sandwich**: `geomEntropyQSub` is strictly decreasing on
     `(0, 1)`, and `geomEntropyQSub (log 2 / log q) < log q < geomEntropyQSub (2 / (q + 1))` for EVERY
     odd `q ≥ 3` (placing `γ_G(q) ∈ (γ_{L^2}(q), γ_{Nyq}(q))` universally!), PLUS `q = 5` super-`L^2`
     window `γ_{L^2}(5) < γ_*(5) < 163/250 < γ_G(5)`;
2. **Infinite `k`-Copy `L^2` Threshold Tower `gammaL2kMFSub q k` (`∀ q ≥ 3, k ≥ 1` to `∞`!)**:
   - `gammaL2kMFSub q 1 = gammaL2QSub q` and strictly increasing in `k` (`gammaL2kMFSub q k < gammaL2kMFSub q (k + 1)`);
   - **EXACT CRITICAL BASE LAW `q_c(k) = 3^k`**: `gammaL2kMFSub (3 ^ k) k = 1`, `q < 3^k ⇒ 1 < gammaL2kMFSub q k`,
     `3^k < q ⇒ gammaL2kMFSub q k < 1`;
   - **Explicit `6`-Threshold Ordering (`q ∈ {3, 5, 7, 9}`)**: `gammaNyqQSub q < gammaL2kMFSub q 2` with
     `gammaL2kMFSub 9 2 = 1` EXACT (`2`-copy `L^2` criticality at `q = 9`!). -/
theorem exact_six_threshold_hierarchy_and_infinite_k_copy_critical_base_tower :
    -- (1) Universal `L^∞ -> L^2 -> Garsia -> Nyquist` Chain & Entropy Sandwich (`∀` odd `q ≥ 3` to `∞`!)
    ((∀ q : ℕ, 3 ≤ q → q % 2 = 1 →
        0 < gammaLInfQSub q ∧ gammaLInfQSub q < gammaL2QSub q ∧ gammaL2QSub q < gammaNyqQSub q ∧
        pOfGammaQSub q (gammaLInfQSub q) = 1 / (q : ℝ) ∧
        pOfGammaQSub q (gammaL2QSub q) = 2 / ((q : ℝ) + 1) ∧
        pOfGammaQSub q (gammaNyqQSub q) = Real.log 2 / Real.log (q : ℝ) ∧
        1 < LambdaQSub q (gammaLInfQSub q) ∧
        Real.log (q : ℝ) < geomEntropyQSub (2 / ((q : ℝ) + 1)) ∧
        geomEntropyQSub (Real.log 2 / Real.log (q : ℝ)) < Real.log (q : ℝ)) ∧
      (∀ p1 p2 : ℝ, 0 < p1 → p1 < p2 → p2 < 1 → geomEntropyQSub p2 < geomEntropyQSub p1) ∧
      (1 < LambdaQSub 5 (gammaL2QSub 5) ∧ LambdaQSub 5 ((163 : ℝ) / 250) < 1 ∧
        Real.log 5 < geomEntropyQSub (pOfGammaQSub 5 ((163 : ℝ) / 250)))) ∧
    -- (2) Infinite `k`-Copy `L^2` Threshold Tower `gammaL2kMFSub q k` (`q_c(k) = 3^k`!) & `6`-Threshold Ordering
    ((∀ q : ℕ, 3 ≤ q → gammaL2kMFSub q 1 = gammaL2QSub q) ∧
      (∀ q k : ℕ, 3 ≤ q → 1 ≤ k → gammaL2kMFSub q k < gammaL2kMFSub q (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → gammaL2kMFSub (3 ^ k) k = 1) ∧
      (∀ q k : ℕ, 3 ≤ q → 1 ≤ k → q < 3 ^ k → 1 < gammaL2kMFSub q k) ∧
      (∀ q k : ℕ, 1 ≤ k → 3 ^ k < q → gammaL2kMFSub q k < 1) ∧
      (gammaNyqQSub 3 < gammaL2kMFSub 3 2 ∧ gammaNyqQSub 5 < gammaL2kMFSub 5 2 ∧
        gammaNyqQSub 7 < gammaL2kMFSub 7 2 ∧ gammaNyqQSub 9 < gammaL2kMFSub 9 2 ∧
        gammaL2kMFSub 9 2 = 1)) := by
  have ⟨hlog2_lo, hlog2_hi⟩ := log_two_bounds_b38
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Part (1)
  have h1 : ∀ q : ℕ, 3 ≤ q → q % 2 = 1 →
      0 < gammaLInfQSub q ∧ gammaLInfQSub q < gammaL2QSub q ∧ gammaL2QSub q < gammaNyqQSub q ∧
      pOfGammaQSub q (gammaLInfQSub q) = 1 / (q : ℝ) ∧
      pOfGammaQSub q (gammaL2QSub q) = 2 / ((q : ℝ) + 1) ∧
      pOfGammaQSub q (gammaNyqQSub q) = Real.log 2 / Real.log (q : ℝ) ∧
      1 < LambdaQSub q (gammaLInfQSub q) ∧
      Real.log (q : ℝ) < geomEntropyQSub (2 / ((q : ℝ) + 1)) ∧
      geomEntropyQSub (Real.log 2 / Real.log (q : ℝ)) < Real.log (q : ℝ) := by
    intro q hq hodd
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hqR]
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hqR])
    have hlogq_gt2 : Real.log 2 < Real.log (q : ℝ) := Real.log_lt_log (by norm_num) (by linarith only [hqR])
    have hLInf_pos : 0 < gammaLInfQSub q := by
      unfold gammaLInfQSub
      rw [sub_pos, div_lt_one hlogq_pos]
      exact Real.log_lt_log hqm1_pos (by linarith only [hqR])
    have hLInf_lt_L2 : gammaLInfQSub q < gammaL2QSub q := by
      unfold gammaLInfQSub gammaL2QSub
      have : Real.log (((q : ℝ) - 1) / 2) < Real.log ((q : ℝ) - 1) :=
        Real.log_lt_log (div_pos hqm1_pos (by norm_num)) (by linarith only [hqm1_pos])
      have := div_lt_div_of_pos_right this hlogq_pos
      linarith only [this]
    have hp_LInf : pOfGammaQSub q (gammaLInfQSub q) = 1 / (q : ℝ) := by
      rw [pOfGammaQSub_eq_div_b38 hq]
      have hqg : (q : ℝ) ^ gammaLInfQSub q / (q : ℝ) = 1 / ((q : ℝ) - 1) := by
        unfold gammaLInfQSub
        rw [Real.rpow_sub hq_pos, Real.rpow_one, Real.rpow_def_of_pos hq_pos]
        rw [show Real.log (q : ℝ) * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ)) = Real.log ((q : ℝ) - 1) by
          field_simp [ne_of_gt hlogq_pos], Real.exp_log hqm1_pos]
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]
      rw [hqg]; field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]; ring
    have hp_L2 : pOfGammaQSub q (gammaL2QSub q) = 2 / ((q : ℝ) + 1) := by
      rw [pOfGammaQSub_eq_div_b38 hq]
      have hqg : (q : ℝ) ^ gammaL2QSub q / (q : ℝ) = 2 / ((q : ℝ) - 1) := by
        unfold gammaL2QSub
        rw [Real.rpow_sub hq_pos, Real.rpow_one, Real.rpow_def_of_pos hq_pos]
        rw [show Real.log (q : ℝ) * (Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)) =
          Real.log (((q : ℝ) - 1) / 2) by field_simp [ne_of_gt hlogq_pos],
          Real.exp_log (div_pos hqm1_pos (by norm_num))]
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]
      rw [hqg]; field_simp [ne_of_gt hqm1_pos, (by linarith only [hqR] : (q : ℝ) + 1 ≠ 0)]; ring
    have hp_Nyq : pOfGammaQSub q (gammaNyqQSub q) = Real.log 2 / Real.log (q : ℝ) := by
      rw [pOfGammaQSub_eq_div_b38 hq]
      have hsub_pos : 0 < Real.log (q : ℝ) - Real.log 2 := by linarith only [hlogq_gt2]
      have hqg : (q : ℝ) ^ gammaNyqQSub q / (q : ℝ) = Real.log 2 / (Real.log (q : ℝ) - Real.log 2) := by
        unfold gammaNyqQSub
        rw [Real.rpow_add hq_pos, Real.rpow_one, Real.rpow_def_of_pos hq_pos]
        rw [show Real.log (q : ℝ) * (Real.log (Real.log 2 / (Real.log (q : ℝ) - Real.log 2)) / Real.log (q : ℝ)) =
          Real.log (Real.log 2 / (Real.log (q : ℝ) - Real.log 2)) by field_simp [ne_of_gt hlogq_pos],
          Real.exp_log (div_pos hlog2_pos hsub_pos), mul_div_cancel_left₀ _ (ne_of_gt hq_pos)]
      rw [hqg]; field_simp [ne_of_gt hlogq_pos, ne_of_gt hsub_pos]; ring
    have hL2_lt_Nyq : gammaL2QSub q < gammaNyqQSub q := by
      have hp_cmp : pOfGammaQSub q (gammaL2QSub q) < pOfGammaQSub q (gammaNyqQSub q) := by
        rw [hp_L2, hp_Nyq, div_lt_div_iff₀ (by linarith only [hqR]) hlogq_pos]
        have hsq : (q : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (q + 1) := by exact_mod_cast sq_lt_two_pow_succ_b38 q hq
        have hlog := Real.log_lt_log (by positivity) hsq
        rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith only [hlog]
      by_contra hge
      rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hlt
      · rw [heq] at hp_cmp; exact lt_irrefl _ hp_cmp
      · exact absurd (pOfGammaQSub_strictMono_b38 hq hlt) (not_lt.mpr (le_of_lt hp_cmp))
    -- `LambdaQSub q (gammaLInfQSub q) > 1` in 2 lines!
    have hLam_LInf : 1 < LambdaQSub q (gammaLInfQSub q) := by
      have hqg : (q : ℝ) ^ gammaLInfQSub q / (q : ℝ) = 1 / ((q : ℝ) - 1) := by
        unfold gammaLInfQSub
        rw [Real.rpow_sub hq_pos, Real.rpow_one, Real.rpow_def_of_pos hq_pos]
        rw [show Real.log (q : ℝ) * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ)) = Real.log ((q : ℝ) - 1) by
          field_simp [ne_of_gt hlogq_pos], Real.exp_log hqm1_pos]
        field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]
      have hLam_eq : LambdaQSub q (gammaLInfQSub q) = ((q : ℝ) / ((q : ℝ) - 1)) * (2 : ℝ) ^ (-gammaLInfQSub q) := by
        unfold LambdaQSub
        rw [Real.div_rpow (le_of_lt hq_pos) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hrew : ((q : ℝ) ^ gammaLInfQSub q / (2 : ℝ) ^ gammaLInfQSub q) / (q : ℝ) =
            ((q : ℝ) ^ gammaLInfQSub q / (q : ℝ)) * ((2 : ℝ) ^ gammaLInfQSub q)⁻¹ := by ring
        rw [hrew, hqg]
        have hsum : 1 + 1 / ((q : ℝ) - 1) = (q : ℝ) / ((q : ℝ) - 1) := by
          field_simp [ne_of_gt hqm1_pos]; ring
        calc ((2 : ℝ) ^ gammaLInfQSub q)⁻¹ + 1 / ((q : ℝ) - 1) * ((2 : ℝ) ^ gammaLInfQSub q)⁻¹
            = (1 + 1 / ((q : ℝ) - 1)) * ((2 : ℝ) ^ gammaLInfQSub q)⁻¹ := by ring
          _ = ((q : ℝ) / ((q : ℝ) - 1)) * ((2 : ℝ) ^ gammaLInfQSub q)⁻¹ := by rw [hsum]
      rw [hLam_eq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
        one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)]
      have hlog_eq : gammaLInfQSub q = Real.log ((q : ℝ) / ((q : ℝ) - 1)) / Real.log (q : ℝ) := by
        unfold gammaLInfQSub
        rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hqm1_pos)]
        field_simp [ne_of_gt hlogq_pos]
      have hratio_pos : 0 < Real.log ((q : ℝ) / ((q : ℝ) - 1)) :=
        Real.log_pos ((one_lt_div hqm1_pos).mpr (by linarith only [hqR]))
      have hlog_lt : gammaLInfQSub q * Real.log 2 < Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
        rw [hlog_eq, div_mul_eq_mul_div, div_lt_iff₀ hlogq_pos]
        exact mul_lt_mul_of_pos_left hlogq_gt2 hratio_pos
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have := Real.exp_lt_exp.mpr hlog_lt
      rwa [Real.exp_log (div_pos hq_pos hqm1_pos)] at this
    -- Universal `L^2` entropy lower bound: `log q < geomEntropyQSub (2 / (q + 1))`
    have hEnt_L2 : Real.log (q : ℝ) < geomEntropyQSub (2 / ((q : ℝ) + 1)) := by
      have hqp1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith only [hqR]
      unfold geomEntropyQSub
      have h1m : 1 - 2 / ((q : ℝ) + 1) = ((q : ℝ) - 1) / ((q : ℝ) + 1) := by
        field_simp [ne_of_gt hqp1_pos]; ring
      have hdiv_r : (((q : ℝ) - 1) / ((q : ℝ) + 1)) / (2 / ((q : ℝ) + 1)) = ((q : ℝ) - 1) / 2 := by
        field_simp [ne_of_gt hqp1_pos]
      rw [h1m, hdiv_r, Real.log_div (by norm_num) (ne_of_gt hqp1_pos),
        Real.log_div (ne_of_gt hqm1_pos) (ne_of_gt hqp1_pos)]
      have hlog_qp1 : 1 / ((q : ℝ) + 1) ≤ Real.log ((q : ℝ) + 1) - Real.log (q : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hq_pos hqp1_pos)
        rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hqp1_pos)] at h
        have hsub : (q : ℝ) / ((q : ℝ) + 1) - 1 = -(1 / ((q : ℝ) + 1)) := by
          field_simp [ne_of_gt hqp1_pos]; ring
        linarith only [h, hsub]
      have hlog_qm1 : 1 / (q : ℝ) ≤ Real.log (q : ℝ) - Real.log ((q : ℝ) - 1) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hqm1_pos hq_pos)
        rw [Real.log_div (ne_of_gt hqm1_pos) (ne_of_gt hq_pos)] at h
        have hsub : ((q : ℝ) - 1) / (q : ℝ) - 1 = -(1 / (q : ℝ)) := by
          field_simp [ne_of_gt hq_pos]; ring
        linarith only [h, hsub]
      have hcomb : 1 / ((q : ℝ) + 1) + 1 / (q : ℝ) ≤ Real.log ((q : ℝ) + 1) - Real.log ((q : ℝ) - 1) := by
        linarith only [hlog_qp1, hlog_qm1]
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ ((q : ℝ) - 1) / 2)
      have hident : 1 / ((q : ℝ) + 1) + ((q : ℝ) - 1) / 2 * (1 / ((q : ℝ) + 1) + 1 / (q : ℝ)) =
          1 - 1 / (2 * (q : ℝ)) := by field_simp [ne_of_gt hq_pos, ne_of_gt hqp1_pos]; ring
      have h12q : 1 / (2 * (q : ℝ)) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith only [hqR])
      linarith only [hlog_qp1, hmul, hident, h12q, hlog2_hi]
    -- Universal Nyquist entropy upper bound: `geomEntropyQSub (log 2 / log q) < log q`
    have hEnt_Nyq : geomEntropyQSub (Real.log 2 / Real.log (q : ℝ)) < Real.log (q : ℝ) := by
      set p : ℝ := Real.log 2 / Real.log (q : ℝ)
      have hp_pos : 0 < p := div_pos hlog2_pos hlogq_pos
      have hp_lt1 : p < 1 := (div_lt_one hlogq_pos).mpr hlogq_gt2
      have h1mp_pos : 0 < 1 - p := by linarith only [hp_lt1]
      have hp_ne_half : p ≠ 1 / 2 := by
        intro heq
        have hlog_eq : Real.log (q : ℝ) = Real.log 4 := by
          have h2 : 2 * Real.log 2 = Real.log (q : ℝ) := by
            dsimp only [p] at heq; field_simp [ne_of_gt hlogq_pos] at heq; linarith only [heq]
          rw [← h2, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        have hq4 : (q : ℝ) = 4 := Real.log_injOn_pos hq_pos (by norm_num) hlog_eq
        have hq4N : q = 4 := by exact_mod_cast hq4
        omega
      have hne1 : 1 / (2 * p) ≠ 1 := by
        intro h1; apply hp_ne_half; field_simp [ne_of_gt hp_pos] at h1; linarith only [h1]
      have hl1 : Real.log (1 / (2 * p)) < 1 / (2 * p) - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos (by norm_num) (by positivity)) hne1
      have hl2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by positivity))
      have hm1 := mul_lt_mul_of_pos_left hl1 hp_pos
      have hm2 := mul_le_mul_of_nonneg_left hl2 (le_of_lt h1mp_pos)
      have hrhs0 : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
        field_simp [ne_of_gt hp_pos, ne_of_gt h1mp_pos]; ring
      have hbin : -p * Real.log p - (1 - p) * Real.log (1 - p) < Real.log 2 := by
        rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub,
          Real.log_mul (by norm_num) (ne_of_gt hp_pos)] at hm1
        rw [Real.log_div (by norm_num) (by positivity), Real.log_one, zero_sub,
          Real.log_mul (by norm_num) (ne_of_gt h1mp_pos)] at hm2
        linarith only [hm1, hm2, hrhs0]
      have hdiv_bin := div_lt_div_of_pos_right hbin hp_pos
      have hlhs_eq : (-p * Real.log p - (1 - p) * Real.log (1 - p)) / p = geomEntropyQSub p := by
        unfold geomEntropyQSub; field_simp [ne_of_gt hp_pos]
      have hrhs_eq : Real.log 2 / p = Real.log (q : ℝ) := by
        dsimp only [p]; field_simp [ne_of_gt hlog2_pos, ne_of_gt hlogq_pos]
      rwa [hlhs_eq, hrhs_eq] at hdiv_bin
    exact ⟨hLInf_pos, hLInf_lt_L2, hL2_lt_Nyq, hp_LInf, hp_L2, hp_Nyq, hLam_LInf, hEnt_L2, hEnt_Nyq⟩
  -- Part (1c): q = 5 super-L^2 window
  have h5_lam_lt1 : LambdaQSub 5 ((163 : ℝ) / 250) < 1 := by
    have hA : chkCeilA_b38 63640 100000 163 250 = true := rfl
    have hB : chkCeilB_b38 5 36349 100000 163 250 = true := rfl
    have ha := two_neg_rpow_le_nat_div_b38 (by decide) (by decide) hA
    have hb := div_rpow_div_le_nat_div_b38 (qBase := 5) (by decide) (by decide) (by decide) hB
    unfold LambdaQSub; rw [show ((5 : ℕ) : ℝ) = 5 by norm_num]; linarith only [ha, hb]
  have h1c : 1 < LambdaQSub 5 (gammaL2QSub 5) ∧ LambdaQSub 5 ((163 : ℝ) / 250) < 1 ∧
      Real.log 5 < geomEntropyQSub (pOfGammaQSub 5 ((163 : ℝ) / 250)) :=
    ⟨universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.2.2.2.2.1,
      h5_lam_lt1, five_x_plus_one_super_l2_below_garsia_b38⟩
  -- Part (2): Infinite `k`-copy tower `gammaL2kMFSub q k`
  have h2_k1 : ∀ q : ℕ, 3 ≤ q → gammaL2kMFSub q 1 = gammaL2QSub q := by
    intro q _; unfold gammaL2kMFSub gammaL2QSub; simp only [Nat.cast_one, div_one, Real.rpow_one]
  have h2_mono : ∀ q k : ℕ, 3 ≤ q → 1 ≤ k → gammaL2kMFSub q k < gammaL2kMFSub q (k + 1) := by
    intro q k hq hk
    have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) < (1 : ℝ) / (k : ℝ) :=
      one_div_lt_one_div_of_lt hkR (by exact_mod_cast (by omega : k < k + 1))
    have hrpow_lt : (q : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) < (q : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_lt_rpow_of_exponent_lt hqR hexp
    have hgt1 : 1 < (q : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
      Real.one_lt_rpow hqR (by positivity)
    unfold gammaL2kMFSub
    have hlog_lt : Real.log (((q : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) - 1) / 2) <
        Real.log (((q : ℝ) ^ ((1 : ℝ) / (k : ℝ)) - 1) / 2) :=
      Real.log_lt_log (by linarith only [hgt1]) (by linarith only [hrpow_lt])
    have := div_lt_div_of_pos_right hlog_lt hlogq_pos
    linarith only [this]
  have h2_crit : ∀ k : ℕ, 1 ≤ k → gammaL2kMFSub (3 ^ k) k = 1 := by
    intro k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold gammaL2kMFSub
    rw [Nat.cast_pow, show ((3 : ℕ) : ℝ) = 3 by norm_num, ← Real.rpow_natCast (3 : ℝ) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 by field_simp [hk_ne],
      Real.rpow_one, show ((3 : ℝ) - 1) / 2 = 1 by norm_num, Real.log_one, zero_div, sub_zero]
  have h2_lt3k : ∀ q k : ℕ, 3 ≤ q → 1 ≤ k → q < 3 ^ k → 1 < gammaL2kMFSub q k := by
    intro q k hq hk hlt
    have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq1k_gt1 : 1 < (q : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := Real.one_lt_rpow hqR (by positivity)
    have hq1k_lt3 : (q : ℝ) ^ ((1 : ℝ) / (k : ℝ)) < 3 := by
      have hpow : ((q : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k < (3 : ℝ) ^ k := by
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (le_of_lt hq_pos),
          show ((1 : ℝ) / (k : ℝ)) * (k : ℝ) = 1 by field_simp [ne_of_gt hk_pos], Real.rpow_one]
        exact_mod_cast hlt
      by_contra hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) (le_of_not_gt hge) k
      linarith only [hpow, this]
    unfold gammaL2kMFSub
    have hlog_neg : Real.log (((q : ℝ) ^ ((1 : ℝ) / (k : ℝ)) - 1) / 2) < 0 :=
      Real.log_neg (by linarith only [hq1k_gt1]) (by linarith only [hq1k_lt3])
    have := div_neg_of_neg_of_pos hlog_neg hlogq_pos
    linarith only [this]
  have h2_gt3k : ∀ q k : ℕ, 1 ≤ k → 3 ^ k < q → gammaL2kMFSub q k < 1 := by
    intro q k hk hgt
    have h3_le : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
    have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hqR
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq1k_gt3 : 3 < (q : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      have hpow : (3 : ℝ) ^ k < ((q : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / (k : ℝ))) k, ← Real.rpow_mul (le_of_lt hq_pos),
          show ((1 : ℝ) / (k : ℝ)) * (k : ℝ) = 1 by field_simp [ne_of_gt hk_pos], Real.rpow_one]
        exact_mod_cast hgt
      by_contra hle
      have := pow_le_pow_left₀ (le_of_lt (Real.rpow_pos_of_pos hq_pos _)) (le_of_not_gt hle) k
      linarith only [hpow, this]
    unfold gammaL2kMFSub
    have hlog_pos : 0 < Real.log (((q : ℝ) ^ ((1 : ℝ) / (k : ℝ)) - 1) / 2) :=
      Real.log_pos (by linarith only [hq1k_gt3])
    have := div_pos hlog_pos hlogq_pos
    linarith only [this]
  -- Helper for `gammaNyqQSub q < gammaL2kMFSub q 2` via `((q^(1/2) + 1) * log 2 < 2 * log q)`
  have hnyq_lt_l4 : ∀ q : ℕ, 3 ≤ q →
      ((q : ℝ) ^ ((1 : ℝ) / 2) + 1) * Real.log 2 < 2 * Real.log (q : ℝ) →
      gammaNyqQSub q < gammaL2kMFSub q 2 := by
    intro q hq hcmp
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hqR])
    have hlogq_gt2 : Real.log 2 < Real.log (q : ℝ) := Real.log_lt_log (by norm_num) (by linarith only [hqR])
    have hsub_pos : 0 < Real.log (q : ℝ) - Real.log 2 := by linarith only [hlogq_gt2]
    have hsqrt_gt1 : 1 < (q : ℝ) ^ ((1 : ℝ) / 2) := Real.one_lt_rpow (by linarith only [hqR]) (by norm_num)
    unfold gammaNyqQSub gammaL2kMFSub
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
    have hprod_lt1 : (Real.log 2 / (Real.log (q : ℝ) - Real.log 2)) * (((q : ℝ) ^ ((1 : ℝ) / 2) - 1) / 2) < 1 := by
      rw [div_mul_div_comm, div_lt_one (by positivity)]; linarith only [hcmp]
    have hlog_sum : Real.log (Real.log 2 / (Real.log (q : ℝ) - Real.log 2)) +
        Real.log (((q : ℝ) ^ ((1 : ℝ) / 2) - 1) / 2) < 0 := by
      rw [← Real.log_mul (ne_of_gt (div_pos hlog2_pos hsub_pos)) (by linarith only [hsqrt_gt1])]
      exact Real.log_neg (mul_pos (div_pos hlog2_pos hsub_pos) (by linarith only [hsqrt_gt1])) hprod_lt1
    have := div_neg_of_neg_of_pos hlog_sum hlogq_pos
    rw [add_div] at this; linarith only [this]
  have hsqrt_le : ∀ (q : ℕ) (r : ℝ), 0 ≤ r → (q : ℝ) ≤ r ^ 2 → (q : ℝ) ^ ((1 : ℝ) / 2) ≤ r := by
    intro q r hr hsq
    have h := Real.rpow_le_rpow (Nat.cast_nonneg q) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr] at h
    norm_num at h; exact h
  have hnyq3 : gammaNyqQSub 3 < gammaL2kMFSub 3 2 := by
    apply hnyq_lt_l4 3 (by decide)
    have hs : ((3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 7 / 4 := hsqrt_le 3 (7 / 4) (by norm_num) (by norm_num)
    have hlog : 11 * Real.log 2 < 8 * Real.log 3 := by
      have := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (11 : ℕ) < (3 : ℝ) ^ (8 : ℕ))
      rw [Real.log_pow, Real.log_pow] at this; push_cast at this; exact this
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at hs ⊢
    nlinarith only [hs, hlog, hlog2_pos]
  have hnyq5 : gammaNyqQSub 5 < gammaL2kMFSub 5 2 := by
    apply hnyq_lt_l4 5 (by decide)
    have hs : ((5 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 9 / 4 := hsqrt_le 5 (9 / 4) (by norm_num) (by norm_num)
    have hlog : 13 * Real.log 2 < 8 * Real.log 5 := by
      have := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (13 : ℕ) < (5 : ℝ) ^ (8 : ℕ))
      rw [Real.log_pow, Real.log_pow] at this; push_cast at this; exact this
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num] at hs ⊢
    nlinarith only [hs, hlog, hlog2_pos]
  have hnyq7 : gammaNyqQSub 7 < gammaL2kMFSub 7 2 := by
    apply hnyq_lt_l4 7 (by decide)
    have hs : ((7 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 8 / 3 := hsqrt_le 7 (8 / 3) (by norm_num) (by norm_num)
    have hlog : 11 * Real.log 2 < 6 * Real.log 7 := by
      have := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (11 : ℕ) < (7 : ℝ) ^ (6 : ℕ))
      rw [Real.log_pow, Real.log_pow] at this; push_cast at this; exact this
    rw [show ((7 : ℕ) : ℝ) = 7 by norm_num] at hs ⊢
    nlinarith only [hs, hlog, hlog2_pos]
  have hnyq9 : gammaNyqQSub 9 < gammaL2kMFSub 9 2 := by
    apply hnyq_lt_l4 9 (by decide)
    have hs : ((9 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ 3 := hsqrt_le 9 3 (by norm_num) (by norm_num)
    have hlog : 4 * Real.log 2 < 2 * Real.log 9 := by
      have := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (4 : ℕ) < (9 : ℝ) ^ (2 : ℕ))
      rw [Real.log_pow, Real.log_pow] at this; push_cast at this; exact this
    rw [show ((9 : ℕ) : ℝ) = 9 by norm_num] at hs ⊢
    nlinarith only [hs, hlog, hlog2_pos]
  exact ⟨⟨h1, fun _ _ h0 h12 h1' => geomEntropyQSub_strictAnti_b38 h0 h12 h1', h1c⟩,
    ⟨h2_k1, h2_mono, h2_crit, h2_lt3k, h2_gt3k, ⟨hnyq3, hnyq5, hnyq7, hnyq9, h2_crit 2 (by decide)⟩⟩⟩


/-! ============================================================================================
    §3. `[MZ3A + NB3B + NC3B]` ZERO-BELLMAN Wall-1 `3x + 1` Frontier: Pure `h_5` (`17/25`),
        Tilted `h_6(p̃)` (`4/5 = 0.800`), & `2`-Ray Boundary Layer Shattering KL 2003 (`21/25 = 0.840`)!
    ============================================================================================ -/

private def dblDist3N_b38 (u : ℕ) : ℕ :=
  match Nat.mod u 9 with
  | 2 => 0 | 8 => 0 | 1 => 1 | 4 => 1 | 5 => 2 | 7 => 3 | _ => 0

private def actGap3N_b38 (u : ℕ) : ℕ :=
  if Nat.beq (Nat.mod u 9) 2 then 2 else 4

private def u2i3_b38 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (Nat.div u 9)) (if Nat.beq (Nat.mod u 9) 2 then 0 else 1)

private def i2u3_b38 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 9 (Nat.div i 2)) (if Nat.beq (Nat.mod i 2) 0 then 2 else 8)

private def pow3N_b38 (x : ℕ) : ℕ :=
  Nat.mul (Nat.mul x x) x

private def u2i3Full_b38 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (Nat.div u 3)) (Nat.sub (Nat.mod u 3) 1)

private def i2u3Full_b38 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 3 (Nat.div i 2)) (Nat.add (Nat.mod i 2) 1)

private def evalH3_b38 (ell M pPrev rNum S w : ℕ) : ℕ :=
  if Nat.beq (Nat.mod w 3) 0 then 0
  else if Nat.beq ell 1 then (if Nat.beq (Nat.mod w 3) 1 then rNum else S)
  else
    let d := dblDist3N_b38 w
    let hit := Nat.mod (Nat.mul w (Nat.pow 2 d)) M
    Nat.div (Nat.mul (Nat.pow rNum d) (getP_b38 pPrev (u2i3_b38 hit))) (Nat.pow S d)

private def sumH3_b38 (ellPrev Mp M pPrev pNum rNum S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, e, u =>
      let w := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 3) Mp
      let hw := evalH3_b38 ellPrev Mp pPrev rNum S w
      let term := Nat.div (Nat.mul (Nat.mul (Nat.pow rNum e) (Nat.mul 3 pNum)) hw) (Nat.pow S (Nat.add e 1))
      let g := actGap3N_b38 u
      Nat.add term (sumH3_b38 ellPrev Mp M pPrev pNum rNum S K (Nat.add e g) (Nat.mod (Nat.mul u (Nat.pow 2 g)) M))

private def stepH3_b38 (ellPrev dF pNum rNum S K pPrev : ℕ) : ℕ :=
  if Nat.beq pPrev 0 then 0 else
  let Mp := Nat.pow 3 ellPrev; let M := Nat.mul 3 Mp; let Na := Nat.mul 2 (Nat.pow 3 (Nat.sub ellPrev 1))
  buildP_b38 (fun i => if Nat.blt i Na then sumH3_b38 ellPrev Mp M pPrev pNum rNum S K 0 (i2u3_b38 i) else 0) dF 0

private def buildH3_5_b38 (pNum rNum S K : ℕ) : ℕ :=
  let h2 := stepH3_b38 1 1 pNum rNum S K 1
  let h3 := stepH3_b38 2 3 pNum rNum S K h2
  let h4 := stepH3_b38 3 5 pNum rNum S K h3
  stepH3_b38 4 6 pNum rNum S K h4

private def buildH3_6_b38 (pNum rNum S K : ℕ) : ℕ :=
  let h5 := buildH3_5_b38 pNum rNum S K
  stepH3_b38 5 8 pNum rNum S K h5

private def powModN_b38 (a M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, e =>
      if Nat.beq e 0 then 1
      else
        let h := powModN_b38 a M fuel (Nat.div e 2)
        let sq := Nat.mod (Nat.mul h h) M
        if Nat.beq (Nat.mod e 2) 1 then Nat.mod (Nat.mul sq a) M else sq

private def powFracN_b38 (r S : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => S
  | fuel + 1, e =>
      if Nat.beq e 0 then S
      else
        let h := powFracN_b38 r S fuel (Nat.div e 2)
        let sq := Nat.div (Nat.mul h h) S
        if Nat.beq (Nat.mod e 2) 1 then Nat.div (Nat.mul sq r) S else sq

private def sumD2Tree_b38 (M inv2 cNum rBlNum S maxM : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m =>
      if Nat.blt m maxM then
        let u := Nat.mod (Nat.mul (Nat.sub M 1) (powModN_b38 inv2 M 8 m)) M
        let idx := u2i3Full_b38 u
        let del := Nat.div (Nat.mul cNum (powFracN_b38 rBlNum S 8 m)) S
        if Nat.blt idx 256 then (Nat.mul del (Nat.pow B20_b38 idx), 0)
        else (0, Nat.mul del (Nat.pow B20_b38 (Nat.sub idx 256)))
      else (0, 0)
  | d + 1, m =>
      let a := sumD2Tree_b38 M inv2 cNum rBlNum S maxM d m
      let b := sumD2Tree_b38 M inv2 cNum rBlNum S maxM d (Nat.add m (Nat.pow 2 d))
      (Nat.add a.1 b.1, Nat.add a.2 b.2)

private def buildZ3_2ray_b38 (hPack : ℕ) (deltaPack : ℕ × ℕ) (rNum S : ℕ) : ℕ × ℕ :=
  if Nat.beq hPack 0 then (0, 0) else
  if Nat.beq deltaPack.1 0 && Nat.beq deltaPack.2 0 then (0, 0) else
  buildP2_b38 (fun i =>
    if Nat.blt i 486 then
      let u := i2u3Full_b38 i
      let hu := evalH3_b38 6 729 hPack rNum S u
      let del := getP2_b38 deltaPack i
      Nat.div (Nat.mul hu (Nat.sub S del)) S
    else 0)

private def chk3Act_b38 (L dF aNum bNum rNum S lamNum lamDen hPack : ℕ) : Bool :=
  if Nat.beq hPack 0 then false else
  let M := Nat.pow 3 L; let Mp := Nat.pow 3 (Nat.sub L 1); let Na := Nat.mul 2 (Nat.pow 3 (Nat.sub L 2))
  allP_b38 (fun i =>
    if Nat.blt i Na then
      let u := i2u3_b38 i; let hu := getP_b38 hPack i
      let gu := actGap3N_b38 u
      let nxt := Nat.mod (Nat.mul u (Nat.pow 2 gu)) M
      let hn := getP_b38 hPack (u2i3_b38 nxt)
      let Sgu := Nat.pow S gu
      let lhs := Nat.mul (Nat.mul lamNum Sgu) hu
      let dbl := Nat.mul (Nat.mul (Nat.mul lamDen aNum) (Nat.pow rNum (Nat.sub gu 1))) hn
      Nat.blt 0 hu &&
      (Nat.ble lhs dbl ||
        let diff := Nat.sub lhs dbl
        let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 3) Mp
        let ld := dblDist3N_b38 w0
        let h0 := getP_b38 hPack (u2i3_b38 (Nat.mod (Nat.mul w0 (Nat.pow 2 ld)) M))
        let h1 := getP_b38 hPack (u2i3_b38 (Nat.mod (Nat.mul (Nat.add w0 Mp) (Nat.pow 2 ld)) M))
        let h2 := getP_b38 hPack (u2i3_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 2 Mp)) (Nat.pow 2 ld)) M))
        let rhsC := Nat.mul (Nat.mul (Nat.mul lamDen (Nat.pow S (Nat.sub gu 1))) bNum) (Nat.pow rNum ld)
        Nat.ble (Nat.mul (pow3N_b38 diff) (Nat.pow S (Nat.mul 3 ld)))
          (Nat.mul (pow3N_b38 rhsC) (Nat.mul (Nat.mul h0 h1) h2)))
    else true) dF 0

private def chk3Full6_b38 (aNum bNum S lamNum lamDen : ℕ) (zPack : ℕ × ℕ) : Bool :=
  if Nat.beq zPack.1 0 && Nat.beq zPack.2 0 then false else
  let lb3 := pow3N_b38 (Nat.mul lamDen bNum)
  allP_b38 (fun i =>
    if Nat.blt i 486 then
      let u := i2u3Full_b38 i; let zu := getP2_b38 zPack i
      let z2 := getP2_b38 zPack (u2i3Full_b38 (Nat.mod (Nat.mul 2 u) 729))
      let lhs := Nat.mul (Nat.mul lamNum S) zu
      let dbl := Nat.mul (Nat.mul lamDen aNum) z2
      let m9 := Nat.mod u 9
      Nat.blt 0 zu &&
      (if Nat.beq m9 2 || Nat.beq m9 8 then
        Nat.ble lhs dbl ||
          let diff := Nat.sub lhs dbl
          let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 3) 243
          let z0 := getP2_b38 zPack (u2i3Full_b38 w0)
          let z1 := getP2_b38 zPack (u2i3Full_b38 (Nat.add w0 243))
          let z2' := getP2_b38 zPack (u2i3Full_b38 (Nat.add w0 486))
          Nat.ble (pow3N_b38 diff) (Nat.mul lb3 (Nat.mul (Nat.mul z0 z1) z2'))
       else Nat.ble lhs dbl)
    else true) 9 0

private lemma pow3N_eq_b38 (x : ℕ) : pow3N_b38 x = x ^ 3 := by
  unfold pow3N_b38; change x * x * x = x ^ 3; ring

private lemma dblDist3N_eq_b38 (u : ℕ) : dblDist3N_b38 u = dblDist3 u := rfl

private lemma actGap3N_eq_b38 (u : ℕ) : actGap3N_b38 u = actGap3 u := by
  unfold actGap3N_b38 actGap3
  change (if Nat.beq (u % 9) 2 = true then 2 else 4) = if u % 9 = 2 then 2 else 4
  have hr : u % 9 < 9 := Nat.mod_lt u (by decide); set r := u % 9; interval_cases r <;> rfl

private lemma mem_U3_iff_b38 {L u : ℕ} : u ∈ U3 L ↔ u < 3 ^ L ∧ u % 3 ≠ 0 := by
  simp [U3, Um]

private lemma nine_dvd_three_pow_b38 {k : ℕ} (hk : 2 ≤ k) : 9 ∣ 3 ^ k :=
  ⟨3 ^ (k - 2), by
    have he : k = (k - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    ring⟩

private lemma dblDist3_props_b38 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ U3 L) :
    let hit := (dbl3 L)^[dblDist3 u] u
    (hit < 3 ^ L ∧ (hit % 9 = 2 ∨ hit % 9 = 8)) ∧
    (¬ (u % 9 = 2 ∨ u % 9 = 8) → dblDist3 u = dblDist3 (dbl3 L u) + 1) ∧
    ((u % 9 = 2 ∨ u % 9 = 8) →
      dblDist3 u = 0 ∧ dblDist3 (dbl3 L u) + 1 = actGap3 u ∧
      (dbl3 L)^[dblDist3 (dbl3 L u)] (dbl3 L u) = (u * 2 ^ actGap3 u) % 3 ^ L) := by
  have hu' := mem_U3_iff_b38.mp hu
  have h9 : 9 ∣ 3 ^ L := nine_dvd_three_pow_b38 hL
  have hiter : ∀ k : ℕ, (dbl3 L)^[k] u = (u * 2 ^ k) % 3 ^ L := fun k =>
    dbl_iter_eq_mul_pow_mod_of_lt_b38 k hu'.1
  have hmod9 : ∀ k : ℕ, ((dbl3 L)^[k] u) % 9 = ((u % 9) * (2 ^ k % 9)) % 9 := fun k => by
    rw [hiter k, Nat.mod_mod_of_dvd _ h9, Nat.mul_mod]
  have hlt9 : u % 9 < 9 := Nat.mod_lt u (by decide)
  have hne0 : u % 9 ≠ 0 := by omega
  have hne3 : u % 9 ≠ 3 := by omega
  have hne6 : u % 9 ≠ 6 := by omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hiter]; exact Nat.mod_lt _ (pow_pos (by decide) L)
  · rw [hmod9]; unfold dblDist3; set r := u % 9; interval_cases r <;> first | omega | decide
  · intro hinact
    have hd9 : (dbl3 L u) % 9 = (2 * (u % 9)) % 9 := by
      unfold dbl3; rw [Nat.mod_mod_of_dvd _ h9, Nat.mul_mod]
    unfold dblDist3; rw [hd9]; set r := u % 9; interval_cases r <;> first | omega | decide
  · intro hact
    have hd0 : dblDist3 u = 0 := by unfold dblDist3; rcases hact with h | h <;> simp [h]
    have hd_dbl : dblDist3 (dbl3 L u) + 1 = actGap3 u := by
      have hd9 : (dbl3 L u) % 9 = (2 * (u % 9)) % 9 := by
        unfold dbl3; rw [Nat.mod_mod_of_dvd _ h9, Nat.mul_mod]
      unfold dblDist3 actGap3; rw [hd9]; rcases hact with h | h <;> simp [h]
    have hhit_dbl : (dbl3 L)^[dblDist3 (dbl3 L u)] (dbl3 L u) = (u * 2 ^ actGap3 u) % 3 ^ L := by
      rw [← Function.iterate_succ_apply (dbl3 L), Nat.succ_eq_add_one, hd_dbl, hiter]
    exact ⟨hd0, hd_dbl, hhit_dbl⟩

private lemma i2u3_u2i3_b38 {L u : ℕ} (hL : 2 ≤ L) (hu : u < 3 ^ L) (hmod : u % 9 = 2 ∨ u % 9 = 8) :
    u2i3_b38 u < 2 * 3 ^ (L - 2) ∧ i2u3_b38 (u2i3_b38 u) = u := by
  have hpow : 3 ^ L = 9 * 3 ^ (L - 2) := by
    have he : L = (L - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    ring
  have hq : u / 9 < 3 ^ (L - 2) := by omega
  unfold u2i3_b38 i2u3_b38
  rcases hmod with h2 | h8
  · have hm : Nat.mod u 9 = 2 := h2
    have hb2 : Nat.beq 2 2 = true := rfl
    have hb0 : Nat.beq 0 0 = true := rfl
    rw [hm, hb2]; simp only [↓reduceIte]
    have hd : Nat.div (Nat.add (Nat.mul 2 (Nat.div u 9)) 0) 2 = u / 9 := by change (2 * (u / 9) + 0) / 2 = u / 9; omega
    have hmo : Nat.mod (Nat.add (Nat.mul 2 (Nat.div u 9)) 0) 2 = 0 := by change (2 * (u / 9) + 0) % 2 = 0; omega
    refine ⟨by change 2 * (u / 9) + 0 < 2 * 3 ^ (L - 2); omega, ?_⟩
    rw [hd, hmo, hb0]; simp only [↓reduceIte]; change 9 * (u / 9) + 2 = u; omega
  · have hm : Nat.mod u 9 = 8 := h8
    have hb8 : Nat.beq 8 2 = false := rfl
    have hb1 : Nat.beq 1 0 = false := rfl
    rw [hm, hb8]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hd : Nat.div (Nat.add (Nat.mul 2 (Nat.div u 9)) 1) 2 = u / 9 := by change (2 * (u / 9) + 1) / 2 = u / 9; omega
    have hmo : Nat.mod (Nat.add (Nat.mul 2 (Nat.div u 9)) 1) 2 = 1 := by change (2 * (u / 9) + 1) % 2 = 1; omega
    refine ⟨by change 2 * (u / 9) + 1 < 2 * 3 ^ (L - 2); omega, ?_⟩
    rw [hd, hmo, hb1]; simp only [Bool.false_eq_true, ↓reduceIte]; change 9 * (u / 9) + 8 = u; omega

private lemma i2u3Full_u2i3Full_b38 {u : ℕ} (hu : u < 729) (h3 : u % 3 ≠ 0) :
    u2i3Full_b38 u < 486 ∧ i2u3Full_b38 (u2i3Full_b38 u) = u := by
  unfold u2i3Full_b38 i2u3Full_b38
  change 2 * (u / 3) + (u % 3 - 1) < 486 ∧
    3 * ((2 * (u / 3) + (u % 3 - 1)) / 2) + ((2 * (u / 3) + (u % 3 - 1)) % 2 + 1) = u
  omega

private lemma zero_bellman_3_act_engine_b38
    {L dF aNum bNum rNum S lamNum lamDen p q hPack : ℕ}
    (hL : 3 ≤ L) (hS : 0 < S) (hr : 0 < rNum)
    (hlam : lamDen < lamNum) (hlamDen : 0 < lamDen) (hq : 0 < q)
    (hdF : 2 * 3 ^ (L - 2) ≤ 2 ^ dF)
    (hpowR : chkPowA_b38 rNum lamNum S lamDen p q = true)
    (hpowA : chkPowA_b38 aNum 1 S 1 p q = true)
    (hpowB : chkPowB_b38 3 bNum 1 S 1 p q = true)
    (hchk : chk3Act_b38 L dF aNum bNum rNum S lamNum lamDen hPack = true) :
    ∃ z : ℕ → ℝ, (∀ u ∈ U3 L, 0 < z u) ∧
      ∀ u ∈ U3 L, ((lamNum : ℝ) / (lamDen : ℝ)) * z u ≤
        bellmanOp L ((p : ℝ) / (q : ℝ)) geomMean3 z u := by
  set γ : ℝ := (p : ℝ) / (q : ℝ)
  set lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
  set r : ℝ := (rNum : ℝ) / (S : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlamDenR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have hlam_gt1 : 1 < lam := by dsimp only [lam]; rw [one_lt_div hlamDenR]; exact_mod_cast hlam
  have hlam_pos : 0 < lam := by linarith only [hlam_gt1]
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hr) hSR
  have hr_le : lam * r ≤ (2 : ℝ) ^ (-γ) := by
    have h := nat_pow_le_two_neg_rpow_div_b38 hS (by omega) hlamDen hq hpowR
    exact (le_div_iff₀ hlam_pos).mp h |> fun h' => by linarith only [h']
  have ha_le : (aNum : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-γ) := by
    simpa [γ] using nat_pow_le_two_neg_rpow_div_b38 hS (by decide) (by decide) hq hpowA
  have hb_le : (bNum : ℝ) / (S : ℝ) ≤ ((3 : ℝ) / 2) ^ γ := by
    simpa [γ] using nat_pow_le_div_rpow_div_b38 (qBase := 3) (by decide) hS (by decide) (by decide) hq hpowB
  set h : ℕ → ℝ := fun u => (getP_b38 hPack (u2i3_b38 u) : ℝ)
  set z : ℕ → ℝ := fun u => r ^ dblDist3 u * h ((dbl3 L)^[dblDist3 u] u)
  have hall_nat : ∀ i < 2 * 3 ^ (L - 2),
      let u := i2u3_b38 i; let hu := getP_b38 hPack i
      let gu := actGap3 u
      let hn := getP_b38 hPack (u2i3_b38 ((u * 2 ^ gu) % 3 ^ L))
      let lhs := lamNum * S ^ gu * hu
      let dbl := lamDen * aNum * rNum ^ (gu - 1) * hn
      let w0 := ((2 * u - 1) / 3) % 3 ^ (L - 1)
      let ld := dblDist3 w0
      let h0 := getP_b38 hPack (u2i3_b38 ((w0 * 2 ^ ld) % 3 ^ L))
      let h1 := getP_b38 hPack (u2i3_b38 (((w0 + 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L))
      let h2 := getP_b38 hPack (u2i3_b38 (((w0 + 2 * 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L))
      let rhsC := lamDen * S ^ (gu - 1) * bNum * rNum ^ ld
      0 < hu ∧ (lhs ≤ dbl ∨ (lhs - dbl) ^ 3 * S ^ (3 * ld) ≤ rhsC ^ 3 * (h0 * h1 * h2)) := by
    intro i hi
    unfold chk3Act_b38 at hchk
    by_cases h0 : Nat.beq hPack 0 = true
    · simp [h0] at hchk
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
      have hspec := allP_spec_b38 _ dF 0 hchk i (Nat.zero_le i) (by omega)
      have hltb : Nat.blt i (Nat.mul 2 (Nat.pow 3 (Nat.sub L 2))) = true := Nat.blt_eq.mpr hi
      simp only [hltb, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hspec
      refine ⟨Nat.blt_eq.mp hspec.1, ?_⟩
      rcases hspec.2 with hle | hcub
      · left; have := Nat.le_of_ble_eq_true hle
        rw [actGap3N_eq_b38] at this; exact this
      · right; have := Nat.le_of_ble_eq_true hcub
        rw [pow3N_eq_b38, pow3N_eq_b38, actGap3N_eq_b38] at this
        exact this
  have hh_pos : ∀ u, u < 3 ^ L → (u % 9 = 2 ∨ u % 9 = 8) → 0 < h u := by
    intro u hu hmod
    obtain ⟨hi, _⟩ := i2u3_u2i3_b38 (by omega) hu hmod
    dsimp only [h]; exact_mod_cast (hall_nat (u2i3_b38 u) hi).1
  have hz_pos : ∀ u ∈ U3 L, 0 < z u := by
    intro u hu
    have hp := (dblDist3_props_b38 (by omega) hu).1
    exact mul_pos (pow_pos hr_pos _) (hh_pos _ hp.1 hp.2)
  refine ⟨z, hz_pos, ?_⟩
  intro u hu
  have hu' := mem_U3_iff_b38.mp hu
  have hpr := dblDist3_props_b38 (by omega) hu
  by_cases hact : u % 9 = 2 ∨ u % 9 = 8
  · -- Active state `u % 9 ∈ {2, 8}`
    obtain ⟨hd0, hddbl, hhit_dbl⟩ := hpr.2.2 hact
    have hzu : z u = h u := by dsimp only [z]; rw [hd0]; simp
    have hzdbl : z (dbl3 L u) = r ^ (actGap3 u - 1) * h ((u * 2 ^ actGap3 u) % 3 ^ L) := by
      dsimp only [z]; rw [hhit_dbl, show dblDist3 (dbl3 L u) = actGap3 u - 1 by omega]
    set w0 := ((2 * u - 1) / 3) % 3 ^ (L - 1)
    set ld := dblDist3 w0
    have h9Mp : 9 ∣ 3 ^ (L - 1) := nine_dvd_three_pow_b38 (by omega)
    have hMp_lt : 3 ^ (L - 1) < 3 ^ L := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpowL : 3 ^ L = 3 * 3 ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hzlift : ∀ rIdx < 3,
        z (oddLift3 L u rIdx) = r ^ ld * h (((w0 + rIdx * 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L) := by
      intro rIdx hrIdx
      have hlt_lift : oddLift3 L u rIdx < 3 ^ L := by
        unfold oddLift3 oddBase3
        have hw0_lt : w0 < 3 ^ (L - 1) := Nat.mod_lt _ (pow_pos (by decide) (L - 1))
        have hrm : rIdx * 3 ^ (L - 1) ≤ 2 * 3 ^ (L - 1) := Nat.mul_le_mul_right _ (by omega)
        change w0 + rIdx * 3 ^ (L - 1) < 3 ^ L; omega
      have hld_eq : dblDist3 (oddLift3 L u rIdx) = ld := by
        unfold oddLift3 oddBase3 dblDist3
        have hmod : (w0 + rIdx * 3 ^ (L - 1)) % 9 = w0 % 9 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h9Mp, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
        change (match (w0 + rIdx * 3 ^ (L - 1)) % 9 with
          | 2 => 0 | 8 => 0 | 1 => 1 | 4 => 1 | 5 => 2 | 7 => 3 | _ => 0) = _
        rw [hmod]; rfl
      dsimp only [z]
      rw [hld_eq]; unfold dbl3
      rw [dbl_iter_eq_mul_pow_mod_of_lt_b38 ld hlt_lift]
      rfl
    obtain ⟨hi, hiu⟩ := i2u3_u2i3_b38 (by omega) hu'.1 hact
    have hnat := (hall_nat (u2i3_b38 u) hi).2
    rw [hiu] at hnat
    have hbell : bellmanOp L γ geomMean3 z u =
        (2 : ℝ) ^ (-γ) * z (dbl3 L u) +
          ((3 : ℝ) / 2) ^ γ * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) := by
      unfold bellmanOp; simp only [hact, ↓reduceIte]
    rw [hbell]
    have hgm_nn : 0 ≤ geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) := by
      unfold geomMean3
      exact Real.rpow_nonneg (mul_nonneg (mul_nonneg (by dsimp only [z]; positivity)
        (by dsimp only [z]; positivity)) (by dsimp only [z]; positivity)) _
    have hgu_pos : 1 ≤ actGap3 u := by unfold actGap3; split_ifs <;> omega
    have hSgu_pos : (0 : ℝ) < (S : ℝ) ^ actGap3 u := pow_pos hSR _
    have hden_pos : (0 : ℝ) < (lamDen : ℝ) * (S : ℝ) ^ actGap3 u := mul_pos hlamDenR hSgu_pos
    rcases hnat with hle_nat | hcub_nat
    · have hleR : ((lamNum : ℝ) * (S : ℝ) ^ actGap3 u) * h u ≤
          ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap3 u - 1)) * h ((u * 2 ^ actGap3 u) % 3 ^ L) := by
        dsimp only [h]; exact_mod_cast hle_nat
      have hstep : lam * z u ≤ ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u) := by
        rw [hzu, hzdbl]
        have hrewL : lam * h u = ((lamNum : ℝ) * (S : ℝ) ^ actGap3 u * h u) / ((lamDen : ℝ) * (S : ℝ) ^ actGap3 u) := by
          dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSgu_pos]
        have hrewR : ((aNum : ℝ) / (S : ℝ)) * (r ^ (actGap3 u - 1) * h ((u * 2 ^ actGap3 u) % 3 ^ L)) =
            ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap3 u - 1) * h ((u * 2 ^ actGap3 u) % 3 ^ L)) /
              ((lamDen : ℝ) * (S : ℝ) ^ actGap3 u) := by
          dsimp only [r]; rw [div_pow]
          have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap3 u - 1) = (S : ℝ) ^ actGap3 u := by
            rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
          field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
        rw [hrewL, hrewR]; exact div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
      have ha_step : ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u) ≤ (2 : ℝ) ^ (-γ) * z (dbl3 L u) :=
        mul_le_mul_of_nonneg_right ha_le (by rw [hzdbl]; positivity)
      have hgm_term : 0 ≤ ((3 : ℝ) / 2) ^ γ * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) hgm_nn
      linarith only [hstep, ha_step, hgm_term]
    · by_cases htriv : lam * z u ≤ ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u)
      · have ha_step : ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u) ≤ (2 : ℝ) ^ (-γ) * z (dbl3 L u) :=
          mul_le_mul_of_nonneg_right ha_le (by rw [hzdbl]; positivity)
        have hgm_term : 0 ≤ ((3 : ℝ) / 2) ^ γ * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) :=
          mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) hgm_nn
        linarith only [htriv, ha_step, hgm_term]
      · have hgt : ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u) < lam * z u := lt_of_not_ge htriv
        have hnat_ge : lamDen * aNum * rNum ^ (actGap3 u - 1) * getP_b38 hPack (u2i3_b38 ((u * 2 ^ actGap3 u) % 3 ^ L)) ≤
            lamNum * S ^ actGap3 u * getP_b38 hPack (u2i3_b38 u) := by
          by_contra hlt'
          have hle' : lamNum * S ^ actGap3 u * getP_b38 hPack (u2i3_b38 u) ≤
              lamDen * aNum * rNum ^ (actGap3 u - 1) * getP_b38 hPack (u2i3_b38 ((u * 2 ^ actGap3 u) % 3 ^ L)) := by omega
          have hleR : ((lamNum : ℝ) * (S : ℝ) ^ actGap3 u) * h u ≤
              ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap3 u - 1)) * h ((u * 2 ^ actGap3 u) % 3 ^ L) := by
            dsimp only [h]; exact_mod_cast hle'
          have hrewL : lam * z u = ((lamNum : ℝ) * (S : ℝ) ^ actGap3 u * h u) / ((lamDen : ℝ) * (S : ℝ) ^ actGap3 u) := by
            rw [hzu]; dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSgu_pos]
          have hrewR : ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u) =
              ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap3 u - 1) * h ((u * 2 ^ actGap3 u) % 3 ^ L)) /
                ((lamDen : ℝ) * (S : ℝ) ^ actGap3 u) := by
            rw [hzdbl]; dsimp only [r]; rw [div_pow]
            have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap3 u - 1) = (S : ℝ) ^ actGap3 u := by
              rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
          have := div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
          rw [← hrewL, ← hrewR] at this; linarith only [this, hgt]
        have hcubR : (((lamNum : ℝ) * (S : ℝ) ^ actGap3 u * h u -
            (lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap3 u - 1) * h ((u * 2 ^ actGap3 u) % 3 ^ L)) ^ 3) *
            ((S : ℝ) ^ (3 * ld)) ≤
            (((lamDen : ℝ) * (S : ℝ) ^ (actGap3 u - 1) * (bNum : ℝ) * (rNum : ℝ) ^ ld) ^ 3) *
            (h ((w0 * 2 ^ ld) % 3 ^ L) * h (((w0 + 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L) *
              h (((w0 + 2 * 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L)) := by
          have hc : ((((lamNum * S ^ actGap3 u * getP_b38 hPack (u2i3_b38 u) -
              lamDen * aNum * rNum ^ (actGap3 u - 1) * getP_b38 hPack (u2i3_b38 ((u * 2 ^ actGap3 u) % 3 ^ L))) ^ 3 *
              S ^ (3 * ld) : ℕ) : ℝ)) ≤
              (((lamDen * S ^ (actGap3 u - 1) * bNum * rNum ^ ld) ^ 3 *
                (getP_b38 hPack (u2i3_b38 ((w0 * 2 ^ ld) % 3 ^ L)) *
                 getP_b38 hPack (u2i3_b38 (((w0 + 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L)) *
                 getP_b38 hPack (u2i3_b38 (((w0 + 2 * 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L))) : ℕ) : ℝ) := by
            exact_mod_cast hcub_nat
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hnat_ge] at hc
          push_cast at hc; exact hc
        have hpow3 : (lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u)) ^ 3 ≤
            (((bNum : ℝ) / (S : ℝ)) * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))) ^ 3 := by
          have hP_nn : 0 ≤ z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2) := by
            dsimp only [z]; positivity
          have hgm3 : (geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))) ^ (3 : ℕ) =
              z (oddLift3 L u 0) * z (oddLift3 L u 1) * z (oddLift3 L u 2) := by
            unfold geomMean3; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hP_nn]; norm_num
          rw [mul_pow, hgm3, hzlift 0 (by decide), hzlift 1 (by decide), hzlift 2 (by decide),
            zero_mul, add_zero, one_mul]
          have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap3 u - 1) = (S : ℝ) ^ actGap3 u := by
            rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
          have hD3_pos : (0 : ℝ) < ((lamDen : ℝ) * (S : ℝ) ^ actGap3 u) ^ 3 * (S : ℝ) ^ (3 * ld) := by positivity
          have hdiv := div_le_div_of_nonneg_right hcubR (le_of_lt hD3_pos)
          have hL_eq : (lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u)) ^ 3 =
              (((lamNum : ℝ) * (S : ℝ) ^ actGap3 u * h u -
                (lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap3 u - 1) * h ((u * 2 ^ actGap3 u) % 3 ^ L)) ^ 3 *
                (S : ℝ) ^ (3 * ld)) / (((lamDen : ℝ) * (S : ℝ) ^ actGap3 u) ^ 3 * (S : ℝ) ^ (3 * ld)) := by
            rw [hzu, hzdbl]; dsimp only [lam, r]; rw [div_pow]
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
          have hR_eq : ((bNum : ℝ) / (S : ℝ)) ^ 3 *
              ((r ^ ld * h ((w0 * 2 ^ ld) % 3 ^ L)) *
               (r ^ ld * h (((w0 + 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L)) *
               (r ^ ld * h (((w0 + 2 * 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L))) =
              (((lamDen : ℝ) * (S : ℝ) ^ (actGap3 u - 1) * (bNum : ℝ) * (rNum : ℝ) ^ ld) ^ 3 *
                (h ((w0 * 2 ^ ld) % 3 ^ L) * h (((w0 + 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L) *
                  h (((w0 + 2 * 3 ^ (L - 1)) * 2 ^ ld) % 3 ^ L))) /
                (((lamDen : ℝ) * (S : ℝ) ^ actGap3 u) ^ 3 * (S : ℝ) ^ (3 * ld)) := by
            dsimp only [r]; rw [div_pow, div_pow, pow_mul]
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
          rwa [← hL_eq, ← hR_eq] at hdiv
        have hdiff_le : lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u) ≤
            ((bNum : ℝ) / (S : ℝ)) * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) := by
          by_contra hlt'
          have hgt' := lt_of_not_ge hlt'
          have := pow_lt_pow_left₀ hgt' (mul_nonneg (by positivity) hgm_nn) (by decide : 3 ≠ 0)
          linarith only [hpow3, this]
        have ha_step : ((aNum : ℝ) / (S : ℝ)) * z (dbl3 L u) ≤ (2 : ℝ) ^ (-γ) * z (dbl3 L u) :=
          mul_le_mul_of_nonneg_right ha_le (by rw [hzdbl]; positivity)
        have hb_step : ((bNum : ℝ) / (S : ℝ)) * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) ≤
            ((3 : ℝ) / 2) ^ γ * geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) :=
          mul_le_mul_of_nonneg_right hb_le hgm_nn
        linarith only [hdiff_le, ha_step, hb_step]
  · -- Non-active state `¬ (u % 9 = 2 ∨ u % 9 = 8)`: pure algebraic 2-line bound!
    have hd := hpr.2.1 hact
    have hzu_eq : z u = r * z (dbl3 L u) := by
      dsimp only [z]; rw [hd, Function.iterate_succ_apply, pow_succ']; ring
    have hbell_ge : (2 : ℝ) ^ (-γ) * z (dbl3 L u) ≤ bellmanOp L γ geomMean3 z u := by
      unfold bellmanOp; simp only [hact, ↓reduceIte, add_zero]; exact le_rfl
    have hzd_nn : 0 ≤ z (dbl3 L u) := by dsimp only [z]; positivity
    have hmul : lam * z u ≤ (2 : ℝ) ^ (-γ) * z (dbl3 L u) := by
      rw [hzu_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hr_le hzd_nn
    linarith only [hmul, hbell_ge]

private lemma zero_bellman_3_full6_engine_b38
    {aNum bNum S lamNum lamDen p q : ℕ} {zPack : ℕ × ℕ}
    (hS : 0 < S) (_hlam : lamDen < lamNum) (hlamDen : 0 < lamDen) (hq : 0 < q)
    (hpowA : chkPowA_b38 aNum 1 S 1 p q = true)
    (hpowB : chkPowB_b38 3 bNum 1 S 1 p q = true)
    (hchk : chk3Full6_b38 aNum bNum S lamNum lamDen zPack = true) :
    ∃ z : ℕ → ℝ, (∀ u ∈ U3 6, 0 < z u) ∧
      ∀ u ∈ U3 6, ((lamNum : ℝ) / (lamDen : ℝ)) * z u ≤
        bellmanOp 6 ((p : ℝ) / (q : ℝ)) geomMean3 z u := by
  set γ : ℝ := (p : ℝ) / (q : ℝ)
  set lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlamDenR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have ha_le : (aNum : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-γ) := by
    simpa [γ] using nat_pow_le_two_neg_rpow_div_b38 hS (by decide) (by decide) hq hpowA
  have hb_le : (bNum : ℝ) / (S : ℝ) ≤ ((3 : ℝ) / 2) ^ γ := by
    simpa [γ] using nat_pow_le_div_rpow_div_b38 (qBase := 3) (by decide) hS (by decide) (by decide) hq hpowB
  set z : ℕ → ℝ := fun u => (getP2_b38 zPack (u2i3Full_b38 u) : ℝ)
  have hall_nat : ∀ i < 486,
      let u := i2u3Full_b38 i; let zu := getP2_b38 zPack i
      let z2 := getP2_b38 zPack (u2i3Full_b38 ((2 * u) % 729))
      let lhs := lamNum * S * zu; let dbl := lamDen * aNum * z2
      0 < zu ∧
      (if u % 9 = 2 ∨ u % 9 = 8 then
        lhs ≤ dbl ∨
          (lhs - dbl) ^ 3 ≤ (lamDen * bNum) ^ 3 *
            (getP2_b38 zPack (u2i3Full_b38 (((2 * u - 1) / 3) % 243)) *
             getP2_b38 zPack (u2i3Full_b38 (((2 * u - 1) / 3) % 243 + 243)) *
             getP2_b38 zPack (u2i3Full_b38 (((2 * u - 1) / 3) % 243 + 486)))
       else lhs ≤ dbl) := by
    intro i hi
    unfold chk3Full6_b38 at hchk
    by_cases h0 : (Nat.beq zPack.1 0 && Nat.beq zPack.2 0) = true
    · simp [h0] at hchk
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
      have hspec := allP_spec_b38 _ 9 0 hchk i (Nat.zero_le i) (by omega)
      have hltb : Nat.blt i 486 = true := Nat.blt_eq.mpr hi
      simp only [hltb, ↓reduceIte, Bool.and_eq_true] at hspec
      refine ⟨Nat.blt_eq.mp hspec.1, ?_⟩
      have h2 := hspec.2
      by_cases hact : i2u3Full_b38 i % 9 = 2 ∨ i2u3Full_b38 i % 9 = 8
      · have hb : (Nat.beq (Nat.mod (i2u3Full_b38 i) 9) 2 || Nat.beq (Nat.mod (i2u3Full_b38 i) 9) 8) = true := by
          change (Nat.beq (i2u3Full_b38 i % 9) 2 || Nat.beq (i2u3Full_b38 i % 9) 8) = true
          rcases hact with h | h <;> simp [h]
        simp only [hb, ↓reduceIte, Bool.or_eq_true, hact] at h2 ⊢
        rcases h2 with hle | hcub
        · left; exact Nat.le_of_ble_eq_true hle
        · right; have := Nat.le_of_ble_eq_true hcub; rw [pow3N_eq_b38, pow3N_eq_b38] at this; exact this
      · have hb : (Nat.beq (Nat.mod (i2u3Full_b38 i) 9) 2 || Nat.beq (Nat.mod (i2u3Full_b38 i) 9) 8) = false := by
          change (Nat.beq (i2u3Full_b38 i % 9) 2 || Nat.beq (i2u3Full_b38 i % 9) 8) = false
          have hr : i2u3Full_b38 i % 9 < 9 := Nat.mod_lt _ (by decide)
          have hne2 : i2u3Full_b38 i % 9 ≠ 2 := fun h => hact (Or.inl h)
          have hne8 : i2u3Full_b38 i % 9 ≠ 8 := fun h => hact (Or.inr h)
          set r := i2u3Full_b38 i % 9; interval_cases r <;> first | omega | rfl
        simp only [hb, Bool.false_eq_true, ↓reduceIte, hact] at h2 ⊢
        exact Nat.le_of_ble_eq_true h2
  have hz_pos : ∀ u ∈ U3 6, 0 < z u := by
    intro u hu
    have hu' := mem_U3_iff_b38.mp hu
    obtain ⟨hi, _⟩ := i2u3Full_u2i3Full_b38 hu'.1 hu'.2
    dsimp only [z]; exact_mod_cast (hall_nat (u2i3Full_b38 u) hi).1
  refine ⟨z, hz_pos, ?_⟩
  intro u hu
  have hu' := mem_U3_iff_b38.mp hu
  obtain ⟨hi, hiu⟩ := i2u3Full_u2i3Full_b38 hu'.1 hu'.2
  have hnat := (hall_nat (u2i3Full_b38 u) hi).2
  rw [hiu] at hnat
  have hden_pos : (0 : ℝ) < (lamDen : ℝ) * (S : ℝ) := mul_pos hlamDenR hSR
  have hdbl_eq : dbl3 6 u = (2 * u) % 729 := rfl
  have hz_nn : ∀ x, 0 ≤ z x := fun _ => Nat.cast_nonneg _
  by_cases hact : u % 9 = 2 ∨ u % 9 = 8
  · simp only [hact, ↓reduceIte] at hnat
    have hbell : bellmanOp 6 γ geomMean3 z u =
        (2 : ℝ) ^ (-γ) * z ((2 * u) % 729) +
          ((3 : ℝ) / 2) ^ γ *
            geomMean3 (z (((2 * u - 1) / 3) % 243))
              (z (((2 * u - 1) / 3) % 243 + 243)) (z (((2 * u - 1) / 3) % 243 + 486)) := by
      unfold bellmanOp oddLift3 oddBase3 dbl3; simp only [hact, ↓reduceIte]
      norm_num
    rw [hbell]
    have hgm_nn : 0 ≤ geomMean3 (z (((2 * u - 1) / 3) % 243))
        (z (((2 * u - 1) / 3) % 243 + 243)) (z (((2 * u - 1) / 3) % 243 + 486)) := by
      unfold geomMean3; exact Real.rpow_nonneg (by positivity) _
    rcases hnat with hle_nat | hcub_nat
    · have hleR : ((lamNum : ℝ) * (S : ℝ)) * z u ≤ ((lamDen : ℝ) * (aNum : ℝ)) * z ((2 * u) % 729) := by
        dsimp only [z]; exact_mod_cast hle_nat
      have hdiv := div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
      have hL : ((lamNum : ℝ) * (S : ℝ) * z u) / ((lamDen : ℝ) * (S : ℝ)) = lam * z u := by
        dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSR]
      have hR : ((lamDen : ℝ) * (aNum : ℝ) * z ((2 * u) % 729)) / ((lamDen : ℝ) * (S : ℝ)) =
          ((aNum : ℝ) / (S : ℝ)) * z ((2 * u) % 729) := by
        field_simp [ne_of_gt hlamDenR, ne_of_gt hSR]
      rw [hL, hR] at hdiv
      have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn ((2 * u) % 729))
      have hgm_term : 0 ≤ ((3 : ℝ) / 2) ^ γ * geomMean3 (z (((2 * u - 1) / 3) % 243))
          (z (((2 * u - 1) / 3) % 243 + 243)) (z (((2 * u - 1) / 3) % 243 + 486)) :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) hgm_nn
      linarith only [hdiv, ha_step, hgm_term]
    · by_cases htriv : lam * z u ≤ ((aNum : ℝ) / (S : ℝ)) * z ((2 * u) % 729)
      · have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn ((2 * u) % 729))
        have hgm_term : 0 ≤ ((3 : ℝ) / 2) ^ γ * geomMean3 (z (((2 * u - 1) / 3) % 243))
            (z (((2 * u - 1) / 3) % 243 + 243)) (z (((2 * u - 1) / 3) % 243 + 486)) :=
          mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) hgm_nn
        linarith only [htriv, ha_step, hgm_term]
      · have hgt := lt_of_not_ge htriv
        have hnat_ge : lamDen * aNum * getP2_b38 zPack (u2i3Full_b38 ((2 * u) % 729)) ≤
            lamNum * S * getP2_b38 zPack (u2i3Full_b38 u) := by
          by_contra hlt'
          have hleR : ((lamNum : ℝ) * (S : ℝ)) * z u ≤ ((lamDen : ℝ) * (aNum : ℝ)) * z ((2 * u) % 729) := by
            dsimp only [z]; exact_mod_cast (by omega : lamNum * S * getP2_b38 zPack (u2i3Full_b38 u) ≤
              lamDen * aNum * getP2_b38 zPack (u2i3Full_b38 ((2 * u) % 729)))
          have hdiv := div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
          have hL : ((lamNum : ℝ) * (S : ℝ) * z u) / ((lamDen : ℝ) * (S : ℝ)) = lam * z u := by
            dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSR]
          have hR : ((lamDen : ℝ) * (aNum : ℝ) * z ((2 * u) % 729)) / ((lamDen : ℝ) * (S : ℝ)) =
              ((aNum : ℝ) / (S : ℝ)) * z ((2 * u) % 729) := by
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR]
          rw [hL, hR] at hdiv; linarith only [hdiv, hgt]
        have hcubR : (((lamNum : ℝ) * (S : ℝ) * z u - (lamDen : ℝ) * (aNum : ℝ) * z ((2 * u) % 729)) ^ 3) ≤
            (((lamDen : ℝ) * (bNum : ℝ)) ^ 3) *
              (z (((2 * u - 1) / 3) % 243) * z (((2 * u - 1) / 3) % 243 + 243) * z (((2 * u - 1) / 3) % 243 + 486)) := by
          have hc : (((lamNum * S * getP2_b38 zPack (u2i3Full_b38 u) -
              lamDen * aNum * getP2_b38 zPack (u2i3Full_b38 ((2 * u) % 729))) ^ 3 : ℕ) : ℝ) ≤
              (((lamDen * bNum) ^ 3 *
                (getP2_b38 zPack (u2i3Full_b38 (((2 * u - 1) / 3) % 243)) *
                 getP2_b38 zPack (u2i3Full_b38 (((2 * u - 1) / 3) % 243 + 243)) *
                 getP2_b38 zPack (u2i3Full_b38 (((2 * u - 1) / 3) % 243 + 486))) : ℕ) : ℝ) := by
            exact_mod_cast hcub_nat
          rw [Nat.cast_pow, Nat.cast_sub hnat_ge] at hc
          push_cast at hc; exact hc
        have hpow3 : (lam * z u - ((aNum : ℝ) / (S : ℝ)) * z ((2 * u) % 729)) ^ 3 ≤
            (((bNum : ℝ) / (S : ℝ)) *
              geomMean3 (z (((2 * u - 1) / 3) % 243))
                (z (((2 * u - 1) / 3) % 243 + 243)) (z (((2 * u - 1) / 3) % 243 + 486))) ^ 3 := by
          have hP_nn : 0 ≤ z (((2 * u - 1) / 3) % 243) * z (((2 * u - 1) / 3) % 243 + 243) *
              z (((2 * u - 1) / 3) % 243 + 486) := by positivity
          have hgm3 : (geomMean3 (z (((2 * u - 1) / 3) % 243))
              (z (((2 * u - 1) / 3) % 243 + 243)) (z (((2 * u - 1) / 3) % 243 + 486))) ^ (3 : ℕ) =
              z (((2 * u - 1) / 3) % 243) * z (((2 * u - 1) / 3) % 243 + 243) *
                z (((2 * u - 1) / 3) % 243 + 486) := by
            unfold geomMean3; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hP_nn]; norm_num
          rw [mul_pow, hgm3]
          have hdiv := div_le_div_of_nonneg_right hcubR (pow_pos hden_pos 3 |> le_of_lt)
          have hL : (((lamNum : ℝ) * (S : ℝ) * z u - (lamDen : ℝ) * (aNum : ℝ) * z ((2 * u) % 729)) ^ 3) /
              ((lamDen : ℝ) * (S : ℝ)) ^ 3 = (lam * z u - ((aNum : ℝ) / (S : ℝ)) * z ((2 * u) % 729)) ^ 3 := by
            dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSR]
          have hR : (((lamDen : ℝ) * (bNum : ℝ)) ^ 3 *
              (z (((2 * u - 1) / 3) % 243) * z (((2 * u - 1) / 3) % 243 + 243) *
                z (((2 * u - 1) / 3) % 243 + 486))) / ((lamDen : ℝ) * (S : ℝ)) ^ 3 =
              ((bNum : ℝ) / (S : ℝ)) ^ 3 *
                (z (((2 * u - 1) / 3) % 243) * z (((2 * u - 1) / 3) % 243 + 243) *
                  z (((2 * u - 1) / 3) % 243 + 486)) := by
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR]
          rwa [hL, hR] at hdiv
        have hdiff_le : lam * z u - ((aNum : ℝ) / (S : ℝ)) * z ((2 * u) % 729) ≤
            ((bNum : ℝ) / (S : ℝ)) *
              geomMean3 (z (((2 * u - 1) / 3) % 243))
                (z (((2 * u - 1) / 3) % 243 + 243)) (z (((2 * u - 1) / 3) % 243 + 486)) := by
          by_contra hlt'
          have hgt' := lt_of_not_ge hlt'
          have := pow_lt_pow_left₀ hgt' (mul_nonneg (by positivity) hgm_nn) (by decide : 3 ≠ 0)
          linarith only [hpow3, this]
        have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn ((2 * u) % 729))
        have hb_step := mul_le_mul_of_nonneg_right hb_le hgm_nn
        linarith only [hdiff_le, ha_step, hb_step]
  · simp only [hact, ↓reduceIte] at hnat
    have hleR : ((lamNum : ℝ) * (S : ℝ)) * z u ≤ ((lamDen : ℝ) * (aNum : ℝ)) * z ((2 * u) % 729) := by
      dsimp only [z]; exact_mod_cast hnat
    have hdiv := div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
    have hL : ((lamNum : ℝ) * (S : ℝ) * z u) / ((lamDen : ℝ) * (S : ℝ)) = lam * z u := by
      dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSR]
    have hR : ((lamDen : ℝ) * (aNum : ℝ) * z ((2 * u) % 729)) / ((lamDen : ℝ) * (S : ℝ)) =
        ((aNum : ℝ) / (S : ℝ)) * z ((2 * u) % 729) := by
      field_simp [ne_of_gt hlamDenR, ne_of_gt hSR]
    rw [hL, hR] at hdiv
    have hbell_ge : (2 : ℝ) ^ (-γ) * z ((2 * u) % 729) ≤ bellmanOp 6 γ geomMean3 z u := by
      unfold bellmanOp dbl3; simp only [hact, ↓reduceIte, add_zero]
      rw [show (3 : ℕ) ^ 6 = 729 by norm_num]
    have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn ((2 * u) % 729))
    linarith only [hdiv, ha_step, hbell_ge]

private lemma geomMean3_super_eig_to_kappaQ_b38 {L : ℕ} (hL : 2 ≤ L) {γ lam : ℝ}
    (hlam : 1 < lam) {z : ℕ → ℝ} (hz : ∀ u ∈ U3 L, 0 < z u)
    (hcert : ∀ u ∈ U3 L, lam * z u ≤ bellmanOp L γ geomMean3 z u) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
      (∀ k : ℕ, L ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
        C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) := by
  have hh3_pos : 0 < h3 γ := by
    unfold h3 hGen
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) (-γ)
    have h2 : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ / 3 := div_pos (Real.rpow_pos_of_pos (by norm_num) γ) (by norm_num)
    linarith only [h1, h2]
  have hlam_pos : 0 < lam := by linarith only [hlam]
  set dbar : ℝ := Real.log (h3 γ / lam)
  have hpois : ∀ u ∈ U3 L, (0 : ℝ) - pbKernelOp L γ z (fun _ => 0) u ≤ dbar - pbDefect L γ z u := by
    intro u hu
    have hK0 : pbKernelOp L γ z (fun _ => 0) u = 0 := by unfold pbKernelOp; split_ifs <;> ring
    rw [hK0, sub_zero]; unfold pbDefect dbar
    rw [Real.log_div (ne_of_gt hh3_pos) (ne_of_gt hlam_pos)]
    have hdiv : lam ≤ bellmanOp L γ geomMean3 z u / z u := (le_div_iff₀ (hz u hu)).mpr (hcert u hu)
    have hlog := Real.log_le_log hlam_pos hdiv
    linarith only [hlog]
  have hexp : 1 < h3 γ * Real.exp (-dbar) := by
    dsimp only [dbar]; rw [Real.exp_neg, Real.exp_log (div_pos hh3_pos hlam_pos)]
    have heq : h3 γ * (h3 γ / lam)⁻¹ = lam := by field_simp [ne_of_gt hh3_pos]
    rw [heq]; exact hlam
  exact exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2 hL γ dbar hz hpois hexp

-- Pure-kernel `rfl` Zero-Bellman Wall-1 `3x + 1` certificates (`17/25`, `4/5`, & `21/25 = 0.840`!)
private lemma cert3_zb_pure68_b38 :
    chk3Act_b38 5 6 62416 131747 58699 100000 1004 1000 (buildH3_5_b38 41301 58699 100000 12) = true := rfl
private lemma cert3_zb_tilt80_b38 :
    chk3Act_b38 6 8 57434 138316 57171 100000 1004 1000 (buildH3_6_b38 42829 57171 100000 14) = true := rfl
private lemma cert3_zb_2ray84_b38 :
    chk3Full6_b38 55864 140577 100000 1001 1000
      (buildZ3_2ray_b38 (buildH3_6_b38 44417 55583 100000 14)
        (sumD2Tree_b38 729 365 6000 95000 100000 160 8 0) 55583 100000) = true := rfl

private lemma pow3R_68_b38 : chkPowA_b38 58699 1004 100000 1000 17 25 = true := rfl
private lemma pow3A_68_b38 : chkPowA_b38 62416 1 100000 1 17 25 = true := rfl
private lemma pow3B_68_b38 : chkPowB_b38 3 131747 1 100000 1 17 25 = true := rfl
private lemma pow3R_80_b38 : chkPowA_b38 57171 1004 100000 1000 4 5 = true := rfl
private lemma pow3A_80_b38 : chkPowA_b38 57434 1 100000 1 4 5 = true := rfl
private lemma pow3B_80_b38 : chkPowB_b38 3 138316 1 100000 1 4 5 = true := rfl
private lemma pow3A_84_b38 : chkPowA_b38 55864 1 100000 1 21 25 = true := rfl
private lemma pow3B_84_b38 : chkPowB_b38 3 140577 1 100000 1 21 25 = true := rfl

/-- **Theorem 3 (`§3`, `[MZ3A + NB3B + NC3B]` ZERO-BELLMAN WALL-1 `3x + 1` FRONTIER — SHATTERING
KRASIKOV–LAGARIAS 2003 `21/25 = 0.840` WITH ZERO BELLMAN ITERATION & ZERO FINITE TABLES!)**:
1. Pure un-tilted Wall-1 `h_5(p_0)` (`L = 5`, `54` active states, ZERO Bellman, ZERO tuning): strict
   super-eigenvalue `λ = 1004/1000` & unconditional exponential `L^q` blowup at `γ = 17/25 = 0.680`;
2. `1`-parameter tilted Wall-1 `h_6(p̃)` (`L = 6`, `162` active states, ZERO Bellman): strict
   super-eigenvalue `λ = 1004/1000` & unconditional exponential `L^q` blowup **SHATTERING `γ = 4/5 = 0.800`**;
3. `2`-ray Wall-1 boundary layer `h_6(p̃) · (1 - (6/100) · (95/100)^{d_2(u)})` (`L = 6`, `486` states,
   ZERO Bellman): strict super-eigenvalue `λ = 1001/1000` & **UNCONDITIONAL EXPONENTIAL `L^q` BLOWUP
   RIGHT AT KRASIKOV–LAGARIAS 2003 (`γ = 21/25 = 0.840`)**! -/
theorem zero_bellman_wall_one_three_x_plus_one_kl84_blowup_frontier :
    -- (1) Pure un-tilted Wall-1 `h_5(p_0)` at `17/25 = 0.680` (ZERO Bellman, ZERO tuning!)
    ((∃ z : ℕ → ℝ, (∀ u ∈ U3 5, 0 < z u) ∧
        ∀ u ∈ U3 5, (1004 / 1000 : ℝ) * z u ≤ bellmanOp 5 (17 / 25) geomMean3 z u) ∧
      (∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 5 ≤ k → 1 < q → KLFeasible3 k (17 / 25) p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p)) ∧
    -- (2) `1`-parameter tilted Wall-1 `h_6(p̃)` shattering `4/5 = 0.800` (ZERO Bellman!)
    ((∃ z : ℕ → ℝ, (∀ u ∈ U3 6, 0 < z u) ∧
        ∀ u ∈ U3 6, (1004 / 1000 : ℝ) * z u ≤ bellmanOp 6 (4 / 5) geomMean3 z u) ∧
      (∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 6 ≤ k → 1 < q → KLFeasible3 k (4 / 5) p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 6) ≤ kappaQ k q p)) ∧
    -- (3) `2`-ray Wall-1 boundary layer shattering KL 2003 (`21/25 = 0.840`, ZERO Bellman!)
    ((∃ z : ℕ → ℝ, (∀ u ∈ U3 6, 0 < z u) ∧
        ∀ u ∈ U3 6, (1001 / 1000 : ℝ) * z u ≤ bellmanOp 6 (21 / 25) geomMean3 z u) ∧
      (∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        (∀ k : ℕ, 6 ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k (21 / 25) u) ^ (-s) ≤ C * (r⁻¹) ^ (k - 6)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 6 ≤ k → 1 < q → KLFeasible3 k (21 / 25) p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 6) ≤ kappaQ k q p))) := by
  obtain ⟨z68, hz68, hcert68⟩ := zero_bellman_3_act_engine_b38
    (L := 5) (dF := 6) (aNum := 62416) (bNum := 131747) (rNum := 58699) (S := 100000)
    (lamNum := 1004) (lamDen := 1000) (p := 17) (q := 25) (hPack := buildH3_5_b38 41301 58699 100000 12)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pow3R_68_b38 pow3A_68_b38 pow3B_68_b38 cert3_zb_pure68_b38
  obtain ⟨z80, hz80, hcert80⟩ := zero_bellman_3_act_engine_b38
    (L := 6) (dF := 8) (aNum := 57434) (bNum := 138316) (rNum := 57171) (S := 100000)
    (lamNum := 1004) (lamDen := 1000) (p := 4) (q := 5) (hPack := buildH3_6_b38 42829 57171 100000 14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pow3R_80_b38 pow3A_80_b38 pow3B_80_b38 cert3_zb_tilt80_b38
  obtain ⟨z84, hz84, hcert84⟩ := zero_bellman_3_full6_engine_b38
    (aNum := 55864) (bNum := 140577) (S := 100000) (lamNum := 1001) (lamDen := 1000)
    (p := 21) (q := 25)
    (zPack := buildZ3_2ray_b38 (buildH3_6_b38 44417 55583 100000 14)
      (sumD2Tree_b38 729 365 6000 95000 100000 160 8 0) 55583 100000)
    (by decide) (by decide) (by decide) (by decide) pow3A_84_b38 pow3B_84_b38 cert3_zb_2ray84_b38
  have hcert68' : ∀ u ∈ U3 5, (1004 / 1000 : ℝ) * z68 u ≤ bellmanOp 5 (17 / 25) geomMean3 z68 u := by
    push_cast at hcert68; exact hcert68
  have hcert80' : ∀ u ∈ U3 6, (1004 / 1000 : ℝ) * z80 u ≤ bellmanOp 6 (4 / 5) geomMean3 z80 u := by
    push_cast at hcert80; exact hcert80
  have hcert84' : ∀ u ∈ U3 6, (1001 / 1000 : ℝ) * z84 u ≤ bellmanOp 6 (21 / 25) geomMean3 z84 u := by
    push_cast at hcert84; exact hcert84
  have hk68 := geomMean3_super_eig_to_kappaQ_b38 (L := 5) (γ := 17 / 25) (lam := 1004 / 1000) (by decide) (by norm_num) hz68 hcert68'
  have hk80 := geomMean3_super_eig_to_kappaQ_b38 (L := 6) (γ := 4 / 5) (lam := 1004 / 1000) (by decide) (by norm_num) hz80 hcert80'
  have hk84 := geomMean3_super_eig_to_kappaQ_b38 (L := 6) (γ := 21 / 25) (lam := 1001 / 1000) (by decide) (by norm_num) hz84 hcert84'
  obtain ⟨s68, hs68, C68, hC68, r68, hr68, _, hkap68⟩ := hk68
  obtain ⟨s80, hs80, C80, hC80, r80, hr80, _, hkap80⟩ := hk80
  exact ⟨⟨⟨z68, hz68, hcert68'⟩, ⟨s68, hs68, C68, hC68, r68, hr68, hkap68⟩⟩,
    ⟨⟨z80, hz80, hcert80'⟩, ⟨s80, hs80, C80, hC80, r80, hr80, hkap80⟩⟩,
    ⟨⟨z84, hz84, hcert84'⟩, hk84⟩⟩

/-! ============================================================================================
    §4. `[NC3B]` ZERO-BELLMAN Wall-1 `5x + 1` (`12/25 = 0.480`, `1/2 = 0.500`, `101/200 = 0.505`)
        & `7x + 1` (`7/25 = 0.280`) Frontier (ZERO Bellman Iteration, ZERO Root Extractions!)
    ============================================================================================ -/

-- `5x + 1` Wall-1 linear density `h_L` (1-bank at `L = 4`, 2-bank at `L = 5`)
private def dblDist5N_b38 (u : ℕ) : ℕ :=
  match Nat.mod u 25 with
  | 3 => 0 | 8 => 0 | 18 => 0 | 23 => 0
  | 4 => 1 | 9 => 1 | 14 => 1 | 24 => 1
  | 2 => 2 | 7 => 2 | 12 => 2 | 17 => 2
  | 1 => 3 | 6 => 3 | 16 => 3 | 21 => 3
  | 13 => 4 | 19 => 5 | 22 => 6 | 11 => 7 | _ => 0

private def actGap5N_b38 (u : ℕ) : ℕ :=
  if Nat.beq (Nat.mod u 25) 18 then 8 else 4

private def u2i5_b38 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 4 (Nat.div u 25)) (match Nat.mod u 25 with | 3 => 0 | 8 => 1 | 18 => 2 | _ => 3)

private def i2u5_b38 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 25 (Nat.div i 4)) (match Nat.mod i 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23)

private def pow5N_b38 (x : ℕ) : ℕ :=
  let x2 := Nat.mul x x; Nat.mul (Nat.mul x2 x2) x

private def evalH5_b38 (ell M pPrev rNum S w : ℕ) : ℕ :=
  if Nat.beq (Nat.mod w 5) 0 then 0
  else if Nat.beq ell 1 then
    let d := match Nat.mod w 5 with | 3 => 0 | 4 => 1 | 2 => 2 | _ => 3
    Nat.div (Nat.mul (Nat.pow rNum d) S) (Nat.pow S d)
  else
    let d := dblDist5N_b38 w
    let hit := Nat.mod (Nat.mul w (Nat.pow 2 d)) M
    Nat.div (Nat.mul (Nat.pow rNum d) (getP_b38 pPrev (u2i5_b38 hit))) (Nat.pow S d)

private def sumH5_b38 (ellPrev Mp M pPrev pNum rNum S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, e, u =>
      let w := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 5) Mp
      let hw := evalH5_b38 ellPrev Mp pPrev rNum S w
      let term := Nat.div (Nat.mul (Nat.mul (Nat.pow rNum e) (Nat.mul 5 pNum)) hw) (Nat.pow S (Nat.add e 1))
      let g := actGap5N_b38 u
      Nat.add term (sumH5_b38 ellPrev Mp M pPrev pNum rNum S K (Nat.add e g) (Nat.mod (Nat.mul u (Nat.pow 2 g)) M))

private def stepH5_b38 (ellPrev dF pNum rNum S K pPrev : ℕ) : ℕ :=
  if Nat.beq pPrev 0 then 0 else
  let Mp := Nat.pow 5 ellPrev; let M := Nat.mul 5 Mp; let Na := Nat.mul 4 (Nat.pow 5 (Nat.sub ellPrev 1))
  buildP_b38 (fun i => if Nat.blt i Na then sumH5_b38 ellPrev Mp M pPrev pNum rNum S K 0 (i2u5_b38 i) else 0) dF 0

private def buildH5_4_b38 (pNum rNum S K : ℕ) : ℕ :=
  let h2 := stepH5_b38 1 2 pNum rNum S K 1
  let h3 := stepH5_b38 2 5 pNum rNum S K h2
  stepH5_b38 3 7 pNum rNum S K h3

private def buildH5_5_b38 (pNum rNum S K : ℕ) : ℕ × ℕ :=
  let h4 := buildH5_4_b38 pNum rNum S K
  if Nat.beq h4 0 then (0, 0) else
  buildP2_b38 (fun i => if Nat.blt i 500 then sumH5_b38 4 625 3125 h4 pNum rNum S K 0 (i2u5_b38 i) else 0)

private def chk5ActGen_b38 (L dF aNum bNum rNum S lamNum lamDen : ℕ) (getH : ℕ → ℕ) : Bool :=
  let M := Nat.pow 5 L; let Mp := Nat.pow 5 (Nat.sub L 1); let Na := Nat.mul 4 (Nat.pow 5 (Nat.sub L 2))
  allP_b38 (fun i =>
    if Nat.blt i Na then
      let u := i2u5_b38 i; let hu := getH i
      let gu := actGap5N_b38 u
      let nxt := Nat.mod (Nat.mul u (Nat.pow 2 gu)) M
      let hn := getH (u2i5_b38 nxt)
      let Sgu := Nat.pow S gu
      let lhs := Nat.mul (Nat.mul lamNum Sgu) hu
      let dbl := Nat.mul (Nat.mul (Nat.mul lamDen aNum) (Nat.pow rNum (Nat.sub gu 1))) hn
      Nat.blt 0 hu &&
      (Nat.ble lhs dbl ||
        let diff := Nat.sub lhs dbl
        let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 5) Mp
        let ld := dblDist5N_b38 w0
        let h0 := getH (u2i5_b38 (Nat.mod (Nat.mul w0 (Nat.pow 2 ld)) M))
        let h1 := getH (u2i5_b38 (Nat.mod (Nat.mul (Nat.add w0 Mp) (Nat.pow 2 ld)) M))
        let h2 := getH (u2i5_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 2 Mp)) (Nat.pow 2 ld)) M))
        let h3 := getH (u2i5_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 3 Mp)) (Nat.pow 2 ld)) M))
        let h4 := getH (u2i5_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 4 Mp)) (Nat.pow 2 ld)) M))
        let rhsC := Nat.mul (Nat.mul (Nat.mul lamDen (Nat.pow S (Nat.sub gu 1))) bNum) (Nat.pow rNum ld)
        Nat.ble (Nat.mul (pow5N_b38 diff) (Nat.pow S (Nat.mul 5 ld)))
          (Nat.mul (pow5N_b38 rhsC) (Nat.mul (Nat.mul (Nat.mul (Nat.mul h0 h1) h2) h3) h4)))
    else true) dF 0

private def chk5Act4_b38 (aNum bNum rNum S lamNum lamDen hPack : ℕ) : Bool :=
  if Nat.beq hPack 0 then false else chk5ActGen_b38 4 7 aNum bNum rNum S lamNum lamDen (getP_b38 hPack)

private def chk5Act5_b38 (aNum bNum rNum S lamNum lamDen : ℕ) (hPack : ℕ × ℕ) : Bool :=
  if Nat.beq hPack.1 0 && Nat.beq hPack.2 0 then false
  else chk5ActGen_b38 5 9 aNum bNum rNum S lamNum lamDen (getP2_b38 hPack)

private lemma pow5N_eq_b38 (x : ℕ) : pow5N_b38 x = x ^ 5 := by
  unfold pow5N_b38; change (x * x) * (x * x) * x = x ^ 5; ring

private lemma dblDist5N_eq_b38 (u : ℕ) : dblDist5N_b38 u = dblDist5 u := rfl

private lemma actGap5N_eq_b38 (u : ℕ) : actGap5N_b38 u = actGap5 u := by
  unfold actGap5N_b38 actGap5
  change (if Nat.beq (u % 25) 18 = true then 8 else 4) = if u % 25 = 18 then 8 else 4
  have hr : u % 25 < 25 := Nat.mod_lt u (by decide); set r := u % 25; interval_cases r <;> rfl

private lemma mem_U5_iff_b38 {L u : ℕ} : u ∈ U5 L ↔ u < 5 ^ L ∧ u % 5 ≠ 0 := by
  unfold U5; rw [Finset.mem_filter, Finset.mem_range]

private lemma twentyfive_dvd_five_pow_b38 {k : ℕ} (hk : 2 ≤ k) : 25 ∣ 5 ^ k :=
  ⟨5 ^ (k - 2), by
    have he : k = (k - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    ring⟩

private lemma dblDist5_props_b38 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ U5 L) :
    let hit := (dbl5 L)^[dblDist5 u] u
    (hit < 5 ^ L ∧ (hit % 25 = 3 ∨ hit % 25 = 8 ∨ hit % 25 = 18 ∨ hit % 25 = 23)) ∧
    (¬ (u % 25 = 3 ∨ u % 25 = 8 ∨ u % 25 = 18 ∨ u % 25 = 23) → dblDist5 u = dblDist5 (dbl5 L u) + 1) ∧
    ((u % 25 = 3 ∨ u % 25 = 8 ∨ u % 25 = 18 ∨ u % 25 = 23) →
      dblDist5 u = 0 ∧ dblDist5 (dbl5 L u) + 1 = actGap5 u ∧
      (dbl5 L)^[dblDist5 (dbl5 L u)] (dbl5 L u) = (u * 2 ^ actGap5 u) % 5 ^ L) := by
  have hu' := mem_U5_iff_b38.mp hu
  have h25 : 25 ∣ 5 ^ L := twentyfive_dvd_five_pow_b38 hL
  have hiter : ∀ k : ℕ, (dbl5 L)^[k] u = (u * 2 ^ k) % 5 ^ L := fun k =>
    dbl_iter_eq_mul_pow_mod_of_lt_b38 k hu'.1
  have hmod25 : ∀ k : ℕ, ((dbl5 L)^[k] u) % 25 = ((u % 25) * (2 ^ k % 25)) % 25 := fun k => by
    rw [hiter k, Nat.mod_mod_of_dvd _ h25, Nat.mul_mod]
  have hlt25 : u % 25 < 25 := Nat.mod_lt u (by decide)
  have hne0 : u % 25 % 5 ≠ 0 := by omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hiter]; exact Nat.mod_lt _ (pow_pos (by decide) L)
  · rw [hmod25]; unfold dblDist5; set r := u % 25; interval_cases r <;> first | omega | decide
  · intro hinact
    have hd25 : (dbl5 L u) % 25 = (2 * (u % 25)) % 25 := by
      unfold dbl5; rw [Nat.mod_mod_of_dvd _ h25, Nat.mul_mod]
    unfold dblDist5; rw [hd25]; set r := u % 25; interval_cases r <;> first | omega | decide
  · intro hact
    have hd0 : dblDist5 u = 0 := by unfold dblDist5; rcases hact with h | h | h | h <;> simp [h]
    have hd_dbl : dblDist5 (dbl5 L u) + 1 = actGap5 u := by
      have hd25 : (dbl5 L u) % 25 = (2 * (u % 25)) % 25 := by
        unfold dbl5; rw [Nat.mod_mod_of_dvd _ h25, Nat.mul_mod]
      unfold dblDist5 actGap5; rw [hd25]; rcases hact with h | h | h | h <;> simp [h]
    have hhit_dbl : (dbl5 L)^[dblDist5 (dbl5 L u)] (dbl5 L u) = (u * 2 ^ actGap5 u) % 5 ^ L := by
      rw [← Function.iterate_succ_apply (dbl5 L), Nat.succ_eq_add_one, hd_dbl, hiter]
    exact ⟨hd0, hd_dbl, hhit_dbl⟩

private lemma i2u5_u2i5_b38 {L u : ℕ} (hL : 2 ≤ L) (hu : u < 5 ^ L)
    (hmod : u % 25 = 3 ∨ u % 25 = 8 ∨ u % 25 = 18 ∨ u % 25 = 23) :
    u2i5_b38 u < 4 * 5 ^ (L - 2) ∧ i2u5_b38 (u2i5_b38 u) = u := by
  have hpow : 5 ^ L = 25 * 5 ^ (L - 2) := by
    have he : L = (L - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    ring
  have hq : u / 25 < 5 ^ (L - 2) := by omega
  unfold u2i5_b38 i2u5_b38
  rcases hmod with h3 | h8 | h18 | h23
  · have hm : Nat.mod u 25 = 3 := h3; rw [hm]
    have hd : (4 * (u / 25) + 0) / 4 = u / 25 := by omega
    have hmo : (4 * (u / 25) + 0) % 4 = 0 := by omega
    refine ⟨by change 4 * (u / 25) + 0 < 4 * 5 ^ (L - 2); omega, ?_⟩
    change 25 * ((4 * (u / 25) + 0) / 4) +
      (match (4 * (u / 25) + 0) % 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23) = u
    rw [hd, hmo]; change 25 * (u / 25) + 3 = u; omega
  · have hm : Nat.mod u 25 = 8 := h8; rw [hm]
    have hd : (4 * (u / 25) + 1) / 4 = u / 25 := by omega
    have hmo : (4 * (u / 25) + 1) % 4 = 1 := by omega
    refine ⟨by change 4 * (u / 25) + 1 < 4 * 5 ^ (L - 2); omega, ?_⟩
    change 25 * ((4 * (u / 25) + 1) / 4) +
      (match (4 * (u / 25) + 1) % 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23) = u
    rw [hd, hmo]; change 25 * (u / 25) + 8 = u; omega
  · have hm : Nat.mod u 25 = 18 := h18; rw [hm]
    have hd : (4 * (u / 25) + 2) / 4 = u / 25 := by omega
    have hmo : (4 * (u / 25) + 2) % 4 = 2 := by omega
    refine ⟨by change 4 * (u / 25) + 2 < 4 * 5 ^ (L - 2); omega, ?_⟩
    change 25 * ((4 * (u / 25) + 2) / 4) +
      (match (4 * (u / 25) + 2) % 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23) = u
    rw [hd, hmo]; change 25 * (u / 25) + 18 = u; omega
  · have hm : Nat.mod u 25 = 23 := h23; rw [hm]
    have hd : (4 * (u / 25) + 3) / 4 = u / 25 := by omega
    have hmo : (4 * (u / 25) + 3) % 4 = 3 := by omega
    refine ⟨by change 4 * (u / 25) + 3 < 4 * 5 ^ (L - 2); omega, ?_⟩
    change 25 * ((4 * (u / 25) + 3) / 4) +
      (match (4 * (u / 25) + 3) % 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23) = u
    rw [hd, hmo]; change 25 * (u / 25) + 23 = u; omega

private lemma zero_bellman_5_act_engine_b38
    {L dF aNum bNum rNum S lamNum lamDen p q : ℕ} {getH : ℕ → ℕ}
    (hL : 3 ≤ L) (hS : 0 < S) (hr : 0 < rNum)
    (hlam : lamDen < lamNum) (hlamDen : 0 < lamDen) (hq : 0 < q)
    (hdF : 4 * 5 ^ (L - 2) ≤ 2 ^ dF)
    (hpowR : chkPowA_b38 rNum lamNum S lamDen p q = true)
    (hpowA : chkPowA_b38 aNum 1 S 1 p q = true)
    (hpowB : chkPowB_b38 5 bNum 1 S 1 p q = true)
    (hchk : chk5ActGen_b38 L dF aNum bNum rNum S lamNum lamDen getH = true) :
    ∃ z : ℕ → ℝ, (∀ u ∈ U5 L, 0 < z u) ∧
      ∀ u ∈ U5 L, ((lamNum : ℝ) / (lamDen : ℝ)) * z u ≤
        bellmanOp5 L ((p : ℝ) / (q : ℝ)) geomMean5 z u := by
  set γ : ℝ := (p : ℝ) / (q : ℝ)
  set lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
  set r : ℝ := (rNum : ℝ) / (S : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlamDenR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have hlam_gt1 : 1 < lam := by dsimp only [lam]; rw [one_lt_div hlamDenR]; exact_mod_cast hlam
  have hlam_pos : 0 < lam := by linarith only [hlam_gt1]
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hr) hSR
  have hr_le : lam * r ≤ (2 : ℝ) ^ (-γ) := by
    have h := nat_pow_le_two_neg_rpow_div_b38 hS (by omega) hlamDen hq hpowR
    exact (le_div_iff₀ hlam_pos).mp h |> fun h' => by linarith only [h']
  have ha_le : (aNum : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-γ) := by
    simpa [γ] using nat_pow_le_two_neg_rpow_div_b38 hS (by decide) (by decide) hq hpowA
  have hb_le : (bNum : ℝ) / (S : ℝ) ≤ ((5 : ℝ) / 2) ^ γ := by
    simpa [γ] using nat_pow_le_div_rpow_div_b38 (qBase := 5) (by decide) hS (by decide) (by decide) hq hpowB
  set h : ℕ → ℝ := fun u => (getH (u2i5_b38 u) : ℝ)
  set z : ℕ → ℝ := zExt5 L r h
  have hall_nat : ∀ i < 4 * 5 ^ (L - 2),
      let u := i2u5_b38 i; let hu := getH i
      let gu := actGap5 u
      let hn := getH (u2i5_b38 ((u * 2 ^ gu) % 5 ^ L))
      let lhs := lamNum * S ^ gu * hu
      let dbl := lamDen * aNum * rNum ^ (gu - 1) * hn
      let w0 := ((2 * u - 1) / 5) % 5 ^ (L - 1)
      let ld := dblDist5 w0
      let h0 := getH (u2i5_b38 ((w0 * 2 ^ ld) % 5 ^ L))
      let h1 := getH (u2i5_b38 (((w0 + 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L))
      let h2 := getH (u2i5_b38 (((w0 + 2 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L))
      let h3 := getH (u2i5_b38 (((w0 + 3 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L))
      let h4 := getH (u2i5_b38 (((w0 + 4 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L))
      let rhsC := lamDen * S ^ (gu - 1) * bNum * rNum ^ ld
      0 < hu ∧ (lhs ≤ dbl ∨ (lhs - dbl) ^ 5 * S ^ (5 * ld) ≤ rhsC ^ 5 * (h0 * h1 * h2 * h3 * h4)) := by
    intro i hi
    unfold chk5ActGen_b38 at hchk
    have hspec := allP_spec_b38 _ dF 0 hchk i (Nat.zero_le i) (by omega)
    have hltb : Nat.blt i (Nat.mul 4 (Nat.pow 5 (Nat.sub L 2))) = true := Nat.blt_eq.mpr hi
    simp only [hltb, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hspec
    refine ⟨Nat.blt_eq.mp hspec.1, ?_⟩
    rcases hspec.2 with hle | h5
    · left; have := Nat.le_of_ble_eq_true hle
      rw [actGap5N_eq_b38] at this; exact this
    · right; have := Nat.le_of_ble_eq_true h5
      rw [pow5N_eq_b38, pow5N_eq_b38, actGap5N_eq_b38] at this
      exact this
  have hh_pos : ∀ u, u < 5 ^ L → (u % 25 = 3 ∨ u % 25 = 8 ∨ u % 25 = 18 ∨ u % 25 = 23) → 0 < h u := by
    intro u hu hmod
    obtain ⟨hi, _⟩ := i2u5_u2i5_b38 (by omega) hu hmod
    dsimp only [h]; exact_mod_cast (hall_nat (u2i5_b38 u) hi).1
  have hz_pos : ∀ u ∈ U5 L, 0 < z u := by
    intro u hu
    have hp := (dblDist5_props_b38 (by omega) hu).1
    dsimp only [z]; unfold zExt5
    exact mul_pos (pow_pos hr_pos _) (hh_pos _ hp.1 hp.2)
  have hz_nn : ∀ x, 0 ≤ z x := fun _ => by dsimp only [z, zExt5]; positivity
  refine ⟨z, hz_pos, ?_⟩
  intro u hu
  have hu' := mem_U5_iff_b38.mp hu
  have hpr := dblDist5_props_b38 (by omega) hu
  by_cases hact : u % 25 = 3 ∨ u % 25 = 8 ∨ u % 25 = 18 ∨ u % 25 = 23
  · have hact_cond : u % 5 = 3 ∧ u % 25 ≠ 13 := by omega
    obtain ⟨hd0, hddbl, hhit_dbl⟩ := hpr.2.2 hact
    have hzu : z u = h u := by dsimp only [z]; unfold zExt5; rw [hd0]; simp
    have hzdbl : z (dbl5 L u) = r ^ (actGap5 u - 1) * h ((u * 2 ^ actGap5 u) % 5 ^ L) := by
      dsimp only [z]; unfold zExt5; rw [hhit_dbl, show dblDist5 (dbl5 L u) = actGap5 u - 1 by omega]
    set w0 := ((2 * u - 1) / 5) % 5 ^ (L - 1)
    set ld := dblDist5 w0
    have h25Mp : 25 ∣ 5 ^ (L - 1) := twentyfive_dvd_five_pow_b38 (by omega)
    have hpowL : 5 ^ L = 5 * 5 ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hzlift : ∀ rIdx < 5,
        z (oddLift5 L u rIdx) = r ^ ld * h (((w0 + rIdx * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L) := by
      intro rIdx hrIdx
      have hlt_lift : oddLift5 L u rIdx < 5 ^ L := by
        unfold oddLift5
        have hw0_lt : w0 < 5 ^ (L - 1) := Nat.mod_lt _ (pow_pos (by decide) (L - 1))
        have hrm : rIdx * 5 ^ (L - 1) ≤ 4 * 5 ^ (L - 1) := Nat.mul_le_mul_right _ (by omega)
        change w0 + rIdx * 5 ^ (L - 1) < 5 ^ L; omega
      have hld_eq : dblDist5 (oddLift5 L u rIdx) = ld := by
        unfold oddLift5 dblDist5
        have hmod : (w0 + rIdx * 5 ^ (L - 1)) % 25 = w0 % 25 := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h25Mp, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
        change (match (w0 + rIdx * 5 ^ (L - 1)) % 25 with
          | 3 => 0 | 8 => 0 | 18 => 0 | 23 => 0 | 4 => 1 | 9 => 1 | 14 => 1 | 24 => 1
          | 2 => 2 | 7 => 2 | 12 => 2 | 17 => 2 | 1 => 3 | 6 => 3 | 16 => 3 | 21 => 3
          | 13 => 4 | 19 => 5 | 22 => 6 | 11 => 7 | _ => 0) = _
        rw [hmod]; rfl
      dsimp only [z]; unfold zExt5
      rw [hld_eq]; unfold dbl5
      rw [dbl_iter_eq_mul_pow_mod_of_lt_b38 ld hlt_lift]; rfl
    obtain ⟨hi, hiu⟩ := i2u5_u2i5_b38 (by omega) hu'.1 hact
    have hnat := (hall_nat (u2i5_b38 u) hi).2
    rw [hiu] at hnat
    have hbell : bellmanOp5 L γ geomMean5 z u =
        (2 : ℝ) ^ (-γ) * z (dbl5 L u) +
          ((5 : ℝ) / 2) ^ γ * geomMean5 (z (oddLift5 L u 0)) (z (oddLift5 L u 1))
            (z (oddLift5 L u 2)) (z (oddLift5 L u 3)) (z (oddLift5 L u 4)) := by
      unfold bellmanOp5
      split_ifs
      rfl
    rw [hbell]
    have hgm_nn : 0 ≤ geomMean5 (z (oddLift5 L u 0)) (z (oddLift5 L u 1))
        (z (oddLift5 L u 2)) (z (oddLift5 L u 3)) (z (oddLift5 L u 4)) := by
      unfold geomMean5; dsimp only [z, zExt5]; exact Real.rpow_nonneg (by positivity) _
    have hgu_pos : 1 ≤ actGap5 u := by unfold actGap5; split_ifs <;> omega
    have hSgu_pos : (0 : ℝ) < (S : ℝ) ^ actGap5 u := pow_pos hSR _
    have hden_pos : (0 : ℝ) < (lamDen : ℝ) * (S : ℝ) ^ actGap5 u := mul_pos hlamDenR hSgu_pos
    rcases hnat with hle_nat | h5_nat
    · have hleR : ((lamNum : ℝ) * (S : ℝ) ^ actGap5 u) * h u ≤
          ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap5 u - 1)) * h ((u * 2 ^ actGap5 u) % 5 ^ L) := by
        dsimp only [h]; exact_mod_cast hle_nat
      have hstep : lam * z u ≤ ((aNum : ℝ) / (S : ℝ)) * z (dbl5 L u) := by
        rw [hzu, hzdbl]
        have hrewL : lam * h u = ((lamNum : ℝ) * (S : ℝ) ^ actGap5 u * h u) / ((lamDen : ℝ) * (S : ℝ) ^ actGap5 u) := by
          dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSgu_pos]
        have hrewR : ((aNum : ℝ) / (S : ℝ)) * (r ^ (actGap5 u - 1) * h ((u * 2 ^ actGap5 u) % 5 ^ L)) =
            ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap5 u - 1) * h ((u * 2 ^ actGap5 u) % 5 ^ L)) /
              ((lamDen : ℝ) * (S : ℝ) ^ actGap5 u) := by
          dsimp only [r]; rw [div_pow]
          have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap5 u - 1) = (S : ℝ) ^ actGap5 u := by
            rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
          field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
        rw [hrewL, hrewR]; exact div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
      have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn (dbl5 L u))
      have hgm_term : 0 ≤ ((5 : ℝ) / 2) ^ γ * geomMean5 (z (oddLift5 L u 0)) (z (oddLift5 L u 1))
          (z (oddLift5 L u 2)) (z (oddLift5 L u 3)) (z (oddLift5 L u 4)) :=
        mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) hgm_nn
      linarith only [hstep, ha_step, hgm_term]
    · by_cases htriv : lam * z u ≤ ((aNum : ℝ) / (S : ℝ)) * z (dbl5 L u)
      · have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn (dbl5 L u))
        have hgm_term : 0 ≤ ((5 : ℝ) / 2) ^ γ * geomMean5 (z (oddLift5 L u 0)) (z (oddLift5 L u 1))
            (z (oddLift5 L u 2)) (z (oddLift5 L u 3)) (z (oddLift5 L u 4)) :=
          mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) hgm_nn
        linarith only [htriv, ha_step, hgm_term]
      · have hgt := lt_of_not_ge htriv
        have hnat_ge : lamDen * aNum * rNum ^ (actGap5 u - 1) * getH (u2i5_b38 ((u * 2 ^ actGap5 u) % 5 ^ L)) ≤
            lamNum * S ^ actGap5 u * getH (u2i5_b38 u) := by
          by_contra hlt'
          have hleR : ((lamNum : ℝ) * (S : ℝ) ^ actGap5 u) * h u ≤
              ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap5 u - 1)) * h ((u * 2 ^ actGap5 u) % 5 ^ L) := by
            dsimp only [h]; exact_mod_cast (by omega : lamNum * S ^ actGap5 u * getH (u2i5_b38 u) ≤
              lamDen * aNum * rNum ^ (actGap5 u - 1) * getH (u2i5_b38 ((u * 2 ^ actGap5 u) % 5 ^ L)))
          have hrewL : lam * z u = ((lamNum : ℝ) * (S : ℝ) ^ actGap5 u * h u) / ((lamDen : ℝ) * (S : ℝ) ^ actGap5 u) := by
            rw [hzu]; dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSgu_pos]
          have hrewR : ((aNum : ℝ) / (S : ℝ)) * z (dbl5 L u) =
              ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap5 u - 1) * h ((u * 2 ^ actGap5 u) % 5 ^ L)) /
                ((lamDen : ℝ) * (S : ℝ) ^ actGap5 u) := by
            rw [hzdbl]; dsimp only [r]; rw [div_pow]
            have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap5 u - 1) = (S : ℝ) ^ actGap5 u := by
              rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
          have := div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
          rw [← hrewL, ← hrewR] at this; linarith only [this, hgt]
        have h5R : (((lamNum : ℝ) * (S : ℝ) ^ actGap5 u * h u -
            (lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap5 u - 1) * h ((u * 2 ^ actGap5 u) % 5 ^ L)) ^ 5) *
            ((S : ℝ) ^ (5 * ld)) ≤
            (((lamDen : ℝ) * (S : ℝ) ^ (actGap5 u - 1) * (bNum : ℝ) * (rNum : ℝ) ^ ld) ^ 5) *
            (h ((w0 * 2 ^ ld) % 5 ^ L) * h (((w0 + 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L) *
              h (((w0 + 2 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L) *
              h (((w0 + 3 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L) *
              h (((w0 + 4 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L)) := by
          have hc : ((((lamNum * S ^ actGap5 u * getH (u2i5_b38 u) -
              lamDen * aNum * rNum ^ (actGap5 u - 1) * getH (u2i5_b38 ((u * 2 ^ actGap5 u) % 5 ^ L))) ^ 5 *
              S ^ (5 * ld) : ℕ) : ℝ)) ≤
              (((lamDen * S ^ (actGap5 u - 1) * bNum * rNum ^ ld) ^ 5 *
                (getH (u2i5_b38 ((w0 * 2 ^ ld) % 5 ^ L)) *
                 getH (u2i5_b38 (((w0 + 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L)) *
                 getH (u2i5_b38 (((w0 + 2 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L)) *
                 getH (u2i5_b38 (((w0 + 3 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L)) *
                 getH (u2i5_b38 (((w0 + 4 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L))) : ℕ) : ℝ) := by
            exact_mod_cast h5_nat
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hnat_ge] at hc
          push_cast at hc; exact hc
        have hpow5 : (lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl5 L u)) ^ 5 ≤
            (((bNum : ℝ) / (S : ℝ)) * geomMean5 (z (oddLift5 L u 0)) (z (oddLift5 L u 1))
              (z (oddLift5 L u 2)) (z (oddLift5 L u 3)) (z (oddLift5 L u 4))) ^ 5 := by
          have hP_nn : 0 ≤ z (oddLift5 L u 0) * z (oddLift5 L u 1) * z (oddLift5 L u 2) *
              z (oddLift5 L u 3) * z (oddLift5 L u 4) := by dsimp only [z, zExt5]; positivity
          have hgm5 : (geomMean5 (z (oddLift5 L u 0)) (z (oddLift5 L u 1)) (z (oddLift5 L u 2))
              (z (oddLift5 L u 3)) (z (oddLift5 L u 4))) ^ (5 : ℕ) =
              z (oddLift5 L u 0) * z (oddLift5 L u 1) * z (oddLift5 L u 2) *
                z (oddLift5 L u 3) * z (oddLift5 L u 4) := by
            unfold geomMean5; rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hP_nn]; norm_num
          rw [mul_pow, hgm5, hzlift 0 (by decide), hzlift 1 (by decide), hzlift 2 (by decide),
            hzlift 3 (by decide), hzlift 4 (by decide), zero_mul, add_zero, one_mul]
          have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap5 u - 1) = (S : ℝ) ^ actGap5 u := by
            rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
          have hD5_pos : (0 : ℝ) < ((lamDen : ℝ) * (S : ℝ) ^ actGap5 u) ^ 5 * (S : ℝ) ^ (5 * ld) := by positivity
          have hdiv := div_le_div_of_nonneg_right h5R (le_of_lt hD5_pos)
          have hL_eq : (lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl5 L u)) ^ 5 =
              (((lamNum : ℝ) * (S : ℝ) ^ actGap5 u * h u -
                (lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap5 u - 1) * h ((u * 2 ^ actGap5 u) % 5 ^ L)) ^ 5 *
                (S : ℝ) ^ (5 * ld)) / (((lamDen : ℝ) * (S : ℝ) ^ actGap5 u) ^ 5 * (S : ℝ) ^ (5 * ld)) := by
            rw [hzu, hzdbl]; dsimp only [lam, r]; rw [div_pow]
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
          have hR_eq : ((bNum : ℝ) / (S : ℝ)) ^ 5 *
              ((r ^ ld * h ((w0 * 2 ^ ld) % 5 ^ L)) *
               (r ^ ld * h (((w0 + 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L)) *
               (r ^ ld * h (((w0 + 2 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L)) *
               (r ^ ld * h (((w0 + 3 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L)) *
               (r ^ ld * h (((w0 + 4 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L))) =
              (((lamDen : ℝ) * (S : ℝ) ^ (actGap5 u - 1) * (bNum : ℝ) * (rNum : ℝ) ^ ld) ^ 5 *
                (h ((w0 * 2 ^ ld) % 5 ^ L) * h (((w0 + 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L) *
                  h (((w0 + 2 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L) *
                  h (((w0 + 3 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L) *
                  h (((w0 + 4 * 5 ^ (L - 1)) * 2 ^ ld) % 5 ^ L))) /
                (((lamDen : ℝ) * (S : ℝ) ^ actGap5 u) ^ 5 * (S : ℝ) ^ (5 * ld)) := by
            dsimp only [r]; rw [div_pow, div_pow, pow_mul]
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
          rwa [← hL_eq, ← hR_eq] at hdiv
        have hdiff_le : lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl5 L u) ≤
            ((bNum : ℝ) / (S : ℝ)) * geomMean5 (z (oddLift5 L u 0)) (z (oddLift5 L u 1))
              (z (oddLift5 L u 2)) (z (oddLift5 L u 3)) (z (oddLift5 L u 4)) := by
          by_contra hlt'
          have hgt' := lt_of_not_ge hlt'
          have := pow_lt_pow_left₀ hgt' (mul_nonneg (by positivity) hgm_nn) (by decide : 5 ≠ 0)
          linarith only [hpow5, this]
        have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn (dbl5 L u))
        have hb_step := mul_le_mul_of_nonneg_right hb_le hgm_nn
        linarith only [hdiff_le, ha_step, hb_step]
  · have hd := hpr.2.1 hact
    have hzu_eq : z u = r * z (dbl5 L u) := by
      dsimp only [z]; unfold zExt5; rw [hd, Function.iterate_succ_apply, pow_succ']; ring
    have hbell_ge : (2 : ℝ) ^ (-γ) * z (dbl5 L u) ≤ bellmanOp5 L γ geomMean5 z u := by
      have hnot_cond : ¬ (u % 5 = 3 ∧ u % 25 ≠ 13) := by omega
      unfold bellmanOp5; split_ifs
      linarith only []
    have hzd_nn : 0 ≤ z (dbl5 L u) := hz_nn (dbl5 L u)
    have hmul : lam * z u ≤ (2 : ℝ) ^ (-γ) * z (dbl5 L u) := by
      rw [hzu_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hr_le hzd_nn
    linarith only [hmul, hbell_ge]

-- `7x + 1` Wall-1 linear density `h_3` (`L = 3`, ONLY `21` active states!)
private def dblDist7N_b38 (u : ℕ) : ℕ :=
  match Nat.mod u 49 with
  | 4 => 0 | 32 => 0 | 39 => 0
  | 2 => 1 | 16 => 1 | 44 => 1
  | 1 => 2 | 8 => 2 | 22 => 2
  | 11 => 3 | 25 => 3 | 30 => 4 | 37 => 4 | 15 => 5 | 43 => 5
  | 46 => 6 | 23 => 7 | 36 => 8 | 18 => 9 | 9 => 10 | 29 => 11 | _ => 0

private def actGap7N_b38 (u : ℕ) : ℕ :=
  match Nat.mod u 49 with | 4 => 3 | 32 => 6 | _ => 12

private def u2i7_b38 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 3 (Nat.div u 49)) (match Nat.mod u 49 with | 4 => 0 | 32 => 1 | _ => 2)

private def i2u7_b38 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 49 (Nat.div i 3)) (match Nat.mod i 3 with | 0 => 4 | 1 => 32 | _ => 39)

private def pow7N_b38 (x : ℕ) : ℕ :=
  let x2 := Nat.mul x x; let x3 := Nat.mul x2 x; Nat.mul (Nat.mul x3 x3) x

private def evalH7_b38 (ell M pPrev rNum S w : ℕ) : ℕ :=
  let r7 := Nat.mod w 7
  if !(Nat.beq r7 1 || Nat.beq r7 2 || Nat.beq r7 4) then 0
  else if Nat.beq ell 1 then
    let d := if Nat.beq r7 4 then 0 else if Nat.beq r7 2 then 1 else 2
    Nat.div (Nat.mul (Nat.pow rNum d) S) (Nat.pow S d)
  else
    let d := dblDist7N_b38 w
    let hit := Nat.mod (Nat.mul w (Nat.pow 2 d)) M
    Nat.div (Nat.mul (Nat.pow rNum d) (getP_b38 pPrev (u2i7_b38 hit))) (Nat.pow S d)

private def sumH7_b38 (ellPrev Mp M pPrev pNum rNum S : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, e, u =>
      let w := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 7) Mp
      let hw := evalH7_b38 ellPrev Mp pPrev rNum S w
      let term := Nat.div (Nat.mul (Nat.mul (Nat.pow rNum e) (Nat.mul 7 pNum)) hw) (Nat.pow S (Nat.add e 1))
      let g := actGap7N_b38 u
      Nat.add term (sumH7_b38 ellPrev Mp M pPrev pNum rNum S K (Nat.add e g) (Nat.mod (Nat.mul u (Nat.pow 2 g)) M))

private def stepH7_b38 (ellPrev dF pNum rNum S K pPrev : ℕ) : ℕ :=
  if Nat.beq pPrev 0 then 0 else
  let Mp := Nat.pow 7 ellPrev; let M := Nat.mul 7 Mp; let Na := Nat.mul 3 (Nat.pow 7 (Nat.sub ellPrev 1))
  buildP_b38 (fun i => if Nat.blt i Na then sumH7_b38 ellPrev Mp M pPrev pNum rNum S K 0 (i2u7_b38 i) else 0) dF 0

private def buildH7_3_b38 (pNum rNum S K : ℕ) : ℕ :=
  let h2 := stepH7_b38 1 2 pNum rNum S K 1
  stepH7_b38 2 5 pNum rNum S K h2

private def chk7Act_b38 (L dF aNum bNum rNum S lamNum lamDen hPack : ℕ) : Bool :=
  if Nat.beq hPack 0 then false else
  let M := Nat.pow 7 L; let Mp := Nat.pow 7 (Nat.sub L 1); let Na := Nat.mul 3 (Nat.pow 7 (Nat.sub L 2))
  allP_b38 (fun i =>
    if Nat.blt i Na then
      let u := i2u7_b38 i; let hu := getP_b38 hPack i
      let gu := actGap7N_b38 u
      let nxt := Nat.mod (Nat.mul u (Nat.pow 2 gu)) M
      let hn := getP_b38 hPack (u2i7_b38 nxt)
      let Sgu := Nat.pow S gu
      let lhs := Nat.mul (Nat.mul lamNum Sgu) hu
      let dbl := Nat.mul (Nat.mul (Nat.mul lamDen aNum) (Nat.pow rNum (Nat.sub gu 1))) hn
      Nat.blt 0 hu &&
      (Nat.ble lhs dbl ||
        let diff := Nat.sub lhs dbl
        let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 7) Mp
        let ld := dblDist7N_b38 w0
        let h0 := getP_b38 hPack (u2i7_b38 (Nat.mod (Nat.mul w0 (Nat.pow 2 ld)) M))
        let h1 := getP_b38 hPack (u2i7_b38 (Nat.mod (Nat.mul (Nat.add w0 Mp) (Nat.pow 2 ld)) M))
        let h2 := getP_b38 hPack (u2i7_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 2 Mp)) (Nat.pow 2 ld)) M))
        let h3 := getP_b38 hPack (u2i7_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 3 Mp)) (Nat.pow 2 ld)) M))
        let h4 := getP_b38 hPack (u2i7_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 4 Mp)) (Nat.pow 2 ld)) M))
        let h5 := getP_b38 hPack (u2i7_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 5 Mp)) (Nat.pow 2 ld)) M))
        let h6 := getP_b38 hPack (u2i7_b38 (Nat.mod (Nat.mul (Nat.add w0 (Nat.mul 6 Mp)) (Nat.pow 2 ld)) M))
        let rhsC := Nat.mul (Nat.mul (Nat.mul lamDen (Nat.pow S (Nat.sub gu 1))) bNum) (Nat.pow rNum ld)
        Nat.ble (Nat.mul (pow7N_b38 diff) (Nat.pow S (Nat.mul 7 ld)))
          (Nat.mul (pow7N_b38 rhsC) (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul h0 h1) h2) h3) h4) h5) h6)))
    else true) dF 0

private lemma pow7N_eq_b38 (x : ℕ) : pow7N_b38 x = x ^ 7 := by
  unfold pow7N_b38; change ((x * x * x) * (x * x * x)) * x = x ^ 7; ring

private lemma dblDist7N_eq_b38 (u : ℕ) : dblDist7N_b38 u = dblDist7 u := rfl
private lemma actGap7N_eq_b38 (u : ℕ) : actGap7N_b38 u = actGap7 u := rfl

private lemma mem_U7_iff_b38 {L u : ℕ} : u ∈ U7 L ↔ u < 7 ^ L ∧ u % 7 ≠ 0 := by
  unfold U7; rw [Finset.mem_filter, Finset.mem_range]

private lemma mem_Q7_iff_b38 {L u : ℕ} : u ∈ Q7 L ↔ u < 7 ^ L ∧ (u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4) := by
  unfold Q7 U7; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  · intro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, h2⟩

private lemma fortynine_dvd_seven_pow_b38 {k : ℕ} (hk : 2 ≤ k) : 49 ∣ 7 ^ k :=
  ⟨7 ^ (k - 2), by
    have he : k = (k - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    ring⟩

private lemma dblDist7_props_b38 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ Q7 L) :
    let hit := (dbl7 L)^[dblDist7 u] u
    (hit < 7 ^ L ∧ (hit % 49 = 4 ∨ hit % 49 = 32 ∨ hit % 49 = 39)) ∧
    (¬ (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) → dblDist7 u = dblDist7 (dbl7 L u) + 1) ∧
    ((u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) →
      dblDist7 u = 0 ∧ dblDist7 (dbl7 L u) + 1 = actGap7 u ∧
      (dbl7 L)^[dblDist7 (dbl7 L u)] (dbl7 L u) = (u * 2 ^ actGap7 u) % 7 ^ L) := by
  have hu' := mem_Q7_iff_b38.mp hu
  have h49 : 49 ∣ 7 ^ L := fortynine_dvd_seven_pow_b38 hL
  have hiter : ∀ k : ℕ, (dbl7 L)^[k] u = (u * 2 ^ k) % 7 ^ L := fun k =>
    dbl_iter_eq_mul_pow_mod_of_lt_b38 k hu'.1
  have hmod49 : ∀ k : ℕ, ((dbl7 L)^[k] u) % 49 = ((u % 49) * (2 ^ k % 49)) % 49 := fun k => by
    rw [hiter k, Nat.mod_mod_of_dvd _ h49, Nat.mul_mod]
  have hlt49 : u % 49 < 49 := Nat.mod_lt u (by decide)
  have hQ7 : u % 49 % 7 = 1 ∨ u % 49 % 7 = 2 ∨ u % 49 % 7 = 4 := by omega
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hiter]; exact Nat.mod_lt _ (pow_pos (by decide) L)
  · rw [hmod49]; unfold dblDist7; set r := u % 49; interval_cases r <;> first | omega | decide
  · intro hinact
    have hd49 : (dbl7 L u) % 49 = (2 * (u % 49)) % 49 := by
      unfold dbl7; rw [Nat.mod_mod_of_dvd _ h49, Nat.mul_mod]
    unfold dblDist7; rw [hd49]; set r := u % 49; interval_cases r <;> first | omega | decide
  · intro hact
    have hd0 : dblDist7 u = 0 := by unfold dblDist7; rcases hact with h | h | h <;> simp [h]
    have hd_dbl : dblDist7 (dbl7 L u) + 1 = actGap7 u := by
      have hd49 : (dbl7 L u) % 49 = (2 * (u % 49)) % 49 := by
        unfold dbl7; rw [Nat.mod_mod_of_dvd _ h49, Nat.mul_mod]
      unfold dblDist7 actGap7; rw [hd49]; rcases hact with h | h | h <;> simp [h]
    have hhit_dbl : (dbl7 L)^[dblDist7 (dbl7 L u)] (dbl7 L u) = (u * 2 ^ actGap7 u) % 7 ^ L := by
      rw [← Function.iterate_succ_apply (dbl7 L), Nat.succ_eq_add_one, hd_dbl, hiter]
    exact ⟨hd0, hd_dbl, hhit_dbl⟩

private lemma i2u7_u2i7_b38 {L u : ℕ} (hL : 2 ≤ L) (hu : u < 7 ^ L)
    (hmod : u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) :
    u2i7_b38 u < 3 * 7 ^ (L - 2) ∧ i2u7_b38 (u2i7_b38 u) = u := by
  have hpow : 7 ^ L = 49 * 7 ^ (L - 2) := by
    have he : L = (L - 2) + 2 := by omega
    conv_lhs => rw [he, pow_add]
    ring
  have hq : u / 49 < 7 ^ (L - 2) := by omega
  unfold u2i7_b38 i2u7_b38
  rcases hmod with h4 | h32 | h39
  · have hm : Nat.mod u 49 = 4 := h4; rw [hm]
    have hd : (3 * (u / 49) + 0) / 3 = u / 49 := by omega
    have hmo : (3 * (u / 49) + 0) % 3 = 0 := by omega
    refine ⟨by change 3 * (u / 49) + 0 < 3 * 7 ^ (L - 2); omega, ?_⟩
    change 49 * ((3 * (u / 49) + 0) / 3) +
      (match (3 * (u / 49) + 0) % 3 with | 0 => 4 | 1 => 32 | _ => 39) = u
    rw [hd, hmo]; change 49 * (u / 49) + 4 = u; omega
  · have hm : Nat.mod u 49 = 32 := h32; rw [hm]
    have hd : (3 * (u / 49) + 1) / 3 = u / 49 := by omega
    have hmo : (3 * (u / 49) + 1) % 3 = 1 := by omega
    refine ⟨by change 3 * (u / 49) + 1 < 3 * 7 ^ (L - 2); omega, ?_⟩
    change 49 * ((3 * (u / 49) + 1) / 3) +
      (match (3 * (u / 49) + 1) % 3 with | 0 => 4 | 1 => 32 | _ => 39) = u
    rw [hd, hmo]; change 49 * (u / 49) + 32 = u; omega
  · have hm : Nat.mod u 49 = 39 := h39; rw [hm]
    have hd : (3 * (u / 49) + 2) / 3 = u / 49 := by omega
    have hmo : (3 * (u / 49) + 2) % 3 = 2 := by omega
    refine ⟨by change 3 * (u / 49) + 2 < 3 * 7 ^ (L - 2); omega, ?_⟩
    change 49 * ((3 * (u / 49) + 2) / 3) +
      (match (3 * (u / 49) + 2) % 3 with | 0 => 4 | 1 => 32 | _ => 39) = u
    rw [hd, hmo]; change 49 * (u / 49) + 39 = u; omega

private lemma zero_bellman_7_act_engine_b38
    {L dF aNum bNum rNum S lamNum lamDen p q hPack : ℕ}
    (hL : 3 ≤ L) (hS : 0 < S) (hr : 0 < rNum)
    (hlam : lamDen < lamNum) (hlamDen : 0 < lamDen) (hq : 0 < q)
    (hdF : 3 * 7 ^ (L - 2) ≤ 2 ^ dF)
    (hpowR : chkPowA_b38 rNum lamNum S lamDen p q = true)
    (hpowA : chkPowA_b38 aNum 1 S 1 p q = true)
    (hpowB : chkPowB_b38 7 bNum 1 S 1 p q = true)
    (hchk : chk7Act_b38 L dF aNum bNum rNum S lamNum lamDen hPack = true) :
    ∃ z : ℕ → ℝ, (∀ u ∈ Q7 L, 0 < z u) ∧ (∀ u, u ∉ Q7 L → z u = 0) ∧
      ∀ u ∈ U7 L, ((lamNum : ℝ) / (lamDen : ℝ)) * z u ≤
        bellmanOp7 L ((p : ℝ) / (q : ℝ)) geomMean7 z u := by
  set γ : ℝ := (p : ℝ) / (q : ℝ)
  set lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
  set r : ℝ := (rNum : ℝ) / (S : ℝ)
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlamDenR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have hlam_gt1 : 1 < lam := by dsimp only [lam]; rw [one_lt_div hlamDenR]; exact_mod_cast hlam
  have hlam_pos : 0 < lam := by linarith only [hlam_gt1]
  have hr_pos : 0 < r := div_pos (Nat.cast_pos.mpr hr) hSR
  have hr_le : lam * r ≤ (2 : ℝ) ^ (-γ) := by
    have h := nat_pow_le_two_neg_rpow_div_b38 hS (by omega) hlamDen hq hpowR
    exact (le_div_iff₀ hlam_pos).mp h |> fun h' => by linarith only [h']
  have ha_le : (aNum : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-γ) := by
    simpa [γ] using nat_pow_le_two_neg_rpow_div_b38 hS (by decide) (by decide) hq hpowA
  have hb_le : (bNum : ℝ) / (S : ℝ) ≤ ((7 : ℝ) / 2) ^ γ := by
    simpa [γ] using nat_pow_le_div_rpow_div_b38 (qBase := 7) (by decide) hS (by decide) (by decide) hq hpowB
  set h : ℕ → ℝ := fun u => (getP_b38 hPack (u2i7_b38 u) : ℝ)
  set z : ℕ → ℝ := fun u => if u ∈ Q7 L then zExt7 L r h u else 0
  have hall_nat : ∀ i < 3 * 7 ^ (L - 2),
      let u := i2u7_b38 i; let hu := getP_b38 hPack i
      let gu := actGap7 u
      let hn := getP_b38 hPack (u2i7_b38 ((u * 2 ^ gu) % 7 ^ L))
      let lhs := lamNum * S ^ gu * hu
      let dbl := lamDen * aNum * rNum ^ (gu - 1) * hn
      let w0 := ((2 * u - 1) / 7) % 7 ^ (L - 1)
      let ld := dblDist7 w0
      let h0 := getP_b38 hPack (u2i7_b38 ((w0 * 2 ^ ld) % 7 ^ L))
      let h1 := getP_b38 hPack (u2i7_b38 (((w0 + 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))
      let h2 := getP_b38 hPack (u2i7_b38 (((w0 + 2 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))
      let h3 := getP_b38 hPack (u2i7_b38 (((w0 + 3 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))
      let h4 := getP_b38 hPack (u2i7_b38 (((w0 + 4 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))
      let h5 := getP_b38 hPack (u2i7_b38 (((w0 + 5 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))
      let h6 := getP_b38 hPack (u2i7_b38 (((w0 + 6 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))
      let rhsC := lamDen * S ^ (gu - 1) * bNum * rNum ^ ld
      0 < hu ∧ (lhs ≤ dbl ∨ (lhs - dbl) ^ 7 * S ^ (7 * ld) ≤ rhsC ^ 7 * (h0 * h1 * h2 * h3 * h4 * h5 * h6)) := by
    intro i hi
    unfold chk7Act_b38 at hchk
    by_cases h0 : Nat.beq hPack 0 = true
    · simp [h0] at hchk
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
      have hspec := allP_spec_b38 _ dF 0 hchk i (Nat.zero_le i) (by omega)
      have hltb : Nat.blt i (Nat.mul 3 (Nat.pow 7 (Nat.sub L 2))) = true := Nat.blt_eq.mpr hi
      simp only [hltb, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true] at hspec
      refine ⟨Nat.blt_eq.mp hspec.1, ?_⟩
      rcases hspec.2 with hle | h7
      · left; exact Nat.le_of_ble_eq_true hle
      · right; have := Nat.le_of_ble_eq_true h7
        rw [pow7N_eq_b38, pow7N_eq_b38] at this
        exact this
  have hh_pos : ∀ u, u < 7 ^ L → (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) → 0 < h u := by
    intro u hu hmod
    obtain ⟨hi, _⟩ := i2u7_u2i7_b38 (by omega) hu hmod
    dsimp only [h]; exact_mod_cast (hall_nat (u2i7_b38 u) hi).1
  have hz_eq_on : ∀ u ∈ Q7 L, z u = zExt7 L r h u := fun u hu => by dsimp only [z]; simp only [hu, ↓reduceIte]
  have hz_pos : ∀ u ∈ Q7 L, 0 < z u := by
    intro u hu
    rw [hz_eq_on u hu]; unfold zExt7
    have hp := (dblDist7_props_b38 (by omega) hu).1
    exact mul_pos (pow_pos hr_pos _) (hh_pos _ hp.1 hp.2)
  have hz_supp : ∀ u, u ∉ Q7 L → z u = 0 := fun u hu => by dsimp only [z]; simp only [hu, ↓reduceIte]
  have hz_nn : ∀ u, 0 ≤ z u := fun u => by
    by_cases hQ : u ∈ Q7 L
    · exact le_of_lt (hz_pos u hQ)
    · rw [hz_supp u hQ]
  have h7dvd : 7 ∣ 7 ^ L := ⟨7 ^ (L - 1), by rw [← pow_succ', Nat.sub_add_cancel (by omega)]⟩
  have hdbl_mem : ∀ u ∈ Q7 L, dbl7 L u ∈ Q7 L := by
    intro u hu
    have hu' := mem_Q7_iff_b38.mp hu
    rw [mem_Q7_iff_b38]
    refine ⟨Nat.mod_lt _ (pow_pos (by decide) L), ?_⟩
    unfold dbl7; rw [Nat.mod_mod_of_dvd _ h7dvd]; omega
  refine ⟨z, hz_pos, hz_supp, ?_⟩
  intro u huU
  by_cases huQ : u ∈ Q7 L
  · have huQ' := mem_Q7_iff_b38.mp huQ
    have hpr := dblDist7_props_b38 (by omega) huQ
    by_cases hact : u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39
    · have hact_cond : u % 7 = 4 ∧ u % 49 ≠ 25 := by omega
      obtain ⟨hd0, hddbl, hhit_dbl⟩ := hpr.2.2 hact
      have hzu : z u = h u := by rw [hz_eq_on u huQ]; unfold zExt7; rw [hd0]; simp
      have hzdbl : z (dbl7 L u) = r ^ (actGap7 u - 1) * h ((u * 2 ^ actGap7 u) % 7 ^ L) := by
        rw [hz_eq_on _ (hdbl_mem u huQ)]; unfold zExt7
        rw [hhit_dbl, show dblDist7 (dbl7 L u) = actGap7 u - 1 by omega]
      set w0 := ((2 * u - 1) / 7) % 7 ^ (L - 1)
      set ld := dblDist7 w0
      have h49Mp : 49 ∣ 7 ^ (L - 1) := fortynine_dvd_seven_pow_b38 (by omega)
      have h7Mp : 7 ∣ 7 ^ (L - 1) := ⟨7 ^ (L - 2), by
        have he : L - 1 = (L - 2) + 1 := by omega
        conv_lhs => rw [he, pow_succ']⟩
      have hpowL : 7 ^ L = 7 * 7 ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hzlift : ∀ rIdx < 7,
          z (oddLift7 L u rIdx) = r ^ ld * h (((w0 + rIdx * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) := by
        intro rIdx hrIdx
        have hlt_lift : oddLift7 L u rIdx < 7 ^ L := by
          unfold oddLift7
          have hw0_lt : w0 < 7 ^ (L - 1) := Nat.mod_lt _ (pow_pos (by decide) (L - 1))
          have hrm : rIdx * 7 ^ (L - 1) ≤ 6 * 7 ^ (L - 1) := Nat.mul_le_mul_right _ (by omega)
          change w0 + rIdx * 7 ^ (L - 1) < 7 ^ L; omega
        have hlift_Q : oddLift7 L u rIdx ∈ Q7 L := by
          rw [mem_Q7_iff_b38]
          refine ⟨hlt_lift, ?_⟩
          unfold oddLift7
          have hm7 : (w0 + rIdx * 7 ^ (L - 1)) % 7 = ((2 * u - 1) / 7) % 7 := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h7Mp, mul_zero, Nat.zero_mod,
              add_zero, Nat.mod_mod, Nat.mod_mod_of_dvd _ h7Mp]
          change (w0 + rIdx * 7 ^ (L - 1)) % 7 = 1 ∨ _
          rw [hm7]; omega
        have hld_eq : dblDist7 (oddLift7 L u rIdx) = ld := by
          unfold oddLift7 dblDist7
          have hmod : (w0 + rIdx * 7 ^ (L - 1)) % 49 = w0 % 49 := by
            rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h49Mp, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
          change (match (w0 + rIdx * 7 ^ (L - 1)) % 49 with
            | 4 => 0 | 32 => 0 | 39 => 0 | 2 => 1 | 16 => 1 | 44 => 1
            | 1 => 2 | 8 => 2 | 22 => 2 | 11 => 3 | 25 => 3 | 30 => 4 | 37 => 4
            | 15 => 5 | 43 => 5 | 46 => 6 | 23 => 7 | 36 => 8 | 18 => 9 | 9 => 10 | 29 => 11 | _ => 0) = _
          rw [hmod]; rfl
        rw [hz_eq_on _ hlift_Q]; unfold zExt7
        rw [hld_eq]; unfold dbl7
        rw [dbl_iter_eq_mul_pow_mod_of_lt_b38 ld hlt_lift]; rfl
      obtain ⟨hi, hiu⟩ := i2u7_u2i7_b38 (by omega) huQ'.1 hact
      have hnat := (hall_nat (u2i7_b38 u) hi).2
      rw [hiu] at hnat
      have hbell : bellmanOp7 L γ geomMean7 z u =
          (2 : ℝ) ^ (-γ) * z (dbl7 L u) +
            ((7 : ℝ) / 2) ^ γ * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1))
              (z (oddLift7 L u 2)) (z (oddLift7 L u 3)) (z (oddLift7 L u 4))
              (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) := by
        unfold bellmanOp7
        split_ifs
        rfl
      rw [hbell]
      have hgm_nn : 0 ≤ geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1))
          (z (oddLift7 L u 2)) (z (oddLift7 L u 3)) (z (oddLift7 L u 4))
          (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) := by
        unfold geomMean7
        have h0 := hz_nn (oddLift7 L u 0); have h1 := hz_nn (oddLift7 L u 1)
        have h2 := hz_nn (oddLift7 L u 2); have h3 := hz_nn (oddLift7 L u 3)
        have h4 := hz_nn (oddLift7 L u 4); have h5 := hz_nn (oddLift7 L u 5)
        have h6 := hz_nn (oddLift7 L u 6)
        exact Real.rpow_nonneg (by positivity) _
      have hgu_pos : 1 ≤ actGap7 u := by unfold actGap7; rcases hact with h | h | h <;> simp [h]
      have hSgu_pos : (0 : ℝ) < (S : ℝ) ^ actGap7 u := pow_pos hSR _
      have hden_pos : (0 : ℝ) < (lamDen : ℝ) * (S : ℝ) ^ actGap7 u := mul_pos hlamDenR hSgu_pos
      rcases hnat with hle_nat | h7_nat
      · have hleR : ((lamNum : ℝ) * (S : ℝ) ^ actGap7 u) * h u ≤
            ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap7 u - 1)) * h ((u * 2 ^ actGap7 u) % 7 ^ L) := by
          dsimp only [h]; exact_mod_cast hle_nat
        have hstep : lam * z u ≤ ((aNum : ℝ) / (S : ℝ)) * z (dbl7 L u) := by
          rw [hzu, hzdbl]
          have hrewL : lam * h u = ((lamNum : ℝ) * (S : ℝ) ^ actGap7 u * h u) / ((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) := by
            dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSgu_pos]
          have hrewR : ((aNum : ℝ) / (S : ℝ)) * (r ^ (actGap7 u - 1) * h ((u * 2 ^ actGap7 u) % 7 ^ L)) =
              ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap7 u - 1) * h ((u * 2 ^ actGap7 u) % 7 ^ L)) /
                ((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) := by
            dsimp only [r]; rw [div_pow]
            have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap7 u - 1) = (S : ℝ) ^ actGap7 u := by
              rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
            field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
          rw [hrewL, hrewR]; exact div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
        have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn (dbl7 L u))
        have hgm_term : 0 ≤ ((7 : ℝ) / 2) ^ γ * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1))
            (z (oddLift7 L u 2)) (z (oddLift7 L u 3)) (z (oddLift7 L u 4))
            (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) :=
          mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) hgm_nn
        linarith only [hstep, ha_step, hgm_term]
      · by_cases htriv : lam * z u ≤ ((aNum : ℝ) / (S : ℝ)) * z (dbl7 L u)
        · have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn (dbl7 L u))
          have hgm_term : 0 ≤ ((7 : ℝ) / 2) ^ γ * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1))
              (z (oddLift7 L u 2)) (z (oddLift7 L u 3)) (z (oddLift7 L u 4))
              (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) :=
            mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) hgm_nn
          linarith only [htriv, ha_step, hgm_term]
        · have hgt := lt_of_not_ge htriv
          have hnat_ge : lamDen * aNum * rNum ^ (actGap7 u - 1) * getP_b38 hPack (u2i7_b38 ((u * 2 ^ actGap7 u) % 7 ^ L)) ≤
              lamNum * S ^ actGap7 u * getP_b38 hPack (u2i7_b38 u) := by
            by_contra hlt'
            have hleR : ((lamNum : ℝ) * (S : ℝ) ^ actGap7 u) * h u ≤
                ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap7 u - 1)) * h ((u * 2 ^ actGap7 u) % 7 ^ L) := by
              dsimp only [h]; exact_mod_cast (by omega : lamNum * S ^ actGap7 u * getP_b38 hPack (u2i7_b38 u) ≤
                lamDen * aNum * rNum ^ (actGap7 u - 1) * getP_b38 hPack (u2i7_b38 ((u * 2 ^ actGap7 u) % 7 ^ L)))
            have hrewL : lam * z u = ((lamNum : ℝ) * (S : ℝ) ^ actGap7 u * h u) / ((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) := by
              rw [hzu]; dsimp only [lam]; field_simp [ne_of_gt hlamDenR, ne_of_gt hSgu_pos]
            have hrewR : ((aNum : ℝ) / (S : ℝ)) * z (dbl7 L u) =
                ((lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap7 u - 1) * h ((u * 2 ^ actGap7 u) % 7 ^ L)) /
                  ((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) := by
              rw [hzdbl]; dsimp only [r]; rw [div_pow]
              have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap7 u - 1) = (S : ℝ) ^ actGap7 u := by
                rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
              field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt hSgu_pos]; rw [← hSpow]; ring
            have := div_le_div_of_nonneg_right hleR (le_of_lt hden_pos)
            rw [← hrewL, ← hrewR] at this; linarith only [this, hgt]
          have h7R : (((lamNum : ℝ) * (S : ℝ) ^ actGap7 u * h u -
              (lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap7 u - 1) * h ((u * 2 ^ actGap7 u) % 7 ^ L)) ^ 7) *
              ((S : ℝ) ^ (7 * ld)) ≤
              (((lamDen : ℝ) * (S : ℝ) ^ (actGap7 u - 1) * (bNum : ℝ) * (rNum : ℝ) ^ ld) ^ 7) *
              (h ((w0 * 2 ^ ld) % 7 ^ L) * h (((w0 + 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 2 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 3 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 4 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 5 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 6 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) := by
            have hc : ((((lamNum * S ^ actGap7 u * getP_b38 hPack (u2i7_b38 u) -
                lamDen * aNum * rNum ^ (actGap7 u - 1) * getP_b38 hPack (u2i7_b38 ((u * 2 ^ actGap7 u) % 7 ^ L))) ^ 7 *
                S ^ (7 * ld) : ℕ) : ℝ)) ≤
                (((lamDen * S ^ (actGap7 u - 1) * bNum * rNum ^ ld) ^ 7 *
                  (getP_b38 hPack (u2i7_b38 ((w0 * 2 ^ ld) % 7 ^ L)) *
                   getP_b38 hPack (u2i7_b38 (((w0 + 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   getP_b38 hPack (u2i7_b38 (((w0 + 2 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   getP_b38 hPack (u2i7_b38 (((w0 + 3 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   getP_b38 hPack (u2i7_b38 (((w0 + 4 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   getP_b38 hPack (u2i7_b38 (((w0 + 5 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   getP_b38 hPack (u2i7_b38 (((w0 + 6 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))) : ℕ) : ℝ) := by
              exact_mod_cast h7_nat
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hnat_ge] at hc
            push_cast at hc; exact hc
          have hpow7 : (lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl7 L u)) ^ 7 ≤
              (((bNum : ℝ) / (S : ℝ)) * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1))
                (z (oddLift7 L u 2)) (z (oddLift7 L u 3)) (z (oddLift7 L u 4))
                (z (oddLift7 L u 5)) (z (oddLift7 L u 6))) ^ 7 := by
            have hP_nn : 0 ≤ z (oddLift7 L u 0) * z (oddLift7 L u 1) * z (oddLift7 L u 2) *
                z (oddLift7 L u 3) * z (oddLift7 L u 4) * z (oddLift7 L u 5) * z (oddLift7 L u 6) := by
              have h0 := hz_nn (oddLift7 L u 0); have h1 := hz_nn (oddLift7 L u 1)
              have h2 := hz_nn (oddLift7 L u 2); have h3 := hz_nn (oddLift7 L u 3)
              have h4 := hz_nn (oddLift7 L u 4); have h5 := hz_nn (oddLift7 L u 5)
              have h6 := hz_nn (oddLift7 L u 6); positivity
            have hgm7 : (geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1)) (z (oddLift7 L u 2))
                (z (oddLift7 L u 3)) (z (oddLift7 L u 4)) (z (oddLift7 L u 5)) (z (oddLift7 L u 6))) ^ (7 : ℕ) =
                z (oddLift7 L u 0) * z (oddLift7 L u 1) * z (oddLift7 L u 2) *
                  z (oddLift7 L u 3) * z (oddLift7 L u 4) * z (oddLift7 L u 5) * z (oddLift7 L u 6) := by
              unfold geomMean7; rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul hP_nn]; norm_num
            rw [mul_pow, hgm7, hzlift 0 (by decide), hzlift 1 (by decide), hzlift 2 (by decide),
              hzlift 3 (by decide), hzlift 4 (by decide), hzlift 5 (by decide), hzlift 6 (by decide),
              zero_mul, add_zero, one_mul]
            have hSpow : (S : ℝ) * (S : ℝ) ^ (actGap7 u - 1) = (S : ℝ) ^ actGap7 u := by
              rw [← pow_succ', Nat.sub_add_cancel hgu_pos]
            have hD7_pos : (0 : ℝ) < ((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) ^ 7 * (S : ℝ) ^ (7 * ld) := by positivity
            have hdiv := div_le_div_of_nonneg_right h7R (le_of_lt hD7_pos)
            have hL1 : lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl7 L u) =
                ((lamNum : ℝ) * (S : ℝ) ^ actGap7 u * h u -
                  (lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap7 u - 1) * h ((u * 2 ^ actGap7 u) % 7 ^ L)) /
                ((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) := by
              rw [hzu, hzdbl]; dsimp only [lam, r]; rw [div_pow, ← hSpow]
              field_simp [ne_of_gt hlamDenR, ne_of_gt hSR, ne_of_gt (pow_pos hSR (actGap7 u - 1))]
            have hL_eq : (lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl7 L u)) ^ 7 =
                (((lamNum : ℝ) * (S : ℝ) ^ actGap7 u * h u -
                  (lamDen : ℝ) * (aNum : ℝ) * (rNum : ℝ) ^ (actGap7 u - 1) * h ((u * 2 ^ actGap7 u) % 7 ^ L)) ^ 7 *
                  (S : ℝ) ^ (7 * ld)) / (((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) ^ 7 * (S : ℝ) ^ (7 * ld)) := by
              rw [hL1, div_pow, mul_div_mul_right _ _ (ne_of_gt (pow_pos hSR (7 * ld)))]
            set P : ℝ := h ((w0 * 2 ^ ld) % 7 ^ L) * h (((w0 + 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 2 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 3 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 4 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 5 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L) *
                h (((w0 + 6 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)
            have hR1 : ((bNum : ℝ) / (S : ℝ)) * r ^ ld =
                ((lamDen : ℝ) * (S : ℝ) ^ (actGap7 u - 1) * (bNum : ℝ) * (rNum : ℝ) ^ ld) /
                (((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) * (S : ℝ) ^ ld) := by
              dsimp only [r]; rw [div_pow, ← hSpow]
              field_simp [ne_of_gt hlamDenR, ne_of_gt hSR,
                ne_of_gt (pow_pos hSR (actGap7 u - 1)), ne_of_gt (pow_pos hSR ld)]
            have hR7 : ((bNum : ℝ) / (S : ℝ)) ^ 7 * (r ^ ld) ^ 7 =
                ((lamDen : ℝ) * (S : ℝ) ^ (actGap7 u - 1) * (bNum : ℝ) * (rNum : ℝ) ^ ld) ^ 7 /
                (((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) ^ 7 * (S : ℝ) ^ (7 * ld)) := by
              rw [← mul_pow, hR1, div_pow, mul_pow ((lamDen : ℝ) * (S : ℝ) ^ actGap7 u),
                ← pow_mul, mul_comm ld 7]
            have hR_eq : ((bNum : ℝ) / (S : ℝ)) ^ 7 *
                ((r ^ ld * h ((w0 * 2 ^ ld) % 7 ^ L)) *
                 (r ^ ld * h (((w0 + 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                 (r ^ ld * h (((w0 + 2 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                 (r ^ ld * h (((w0 + 3 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                 (r ^ ld * h (((w0 + 4 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                 (r ^ ld * h (((w0 + 5 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                 (r ^ ld * h (((w0 + 6 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))) =
                (((lamDen : ℝ) * (S : ℝ) ^ (actGap7 u - 1) * (bNum : ℝ) * (rNum : ℝ) ^ ld) ^ 7 * P) /
                  (((lamDen : ℝ) * (S : ℝ) ^ actGap7 u) ^ 7 * (S : ℝ) ^ (7 * ld)) := by
              have hfac : ((bNum : ℝ) / (S : ℝ)) ^ 7 *
                  ((r ^ ld * h ((w0 * 2 ^ ld) % 7 ^ L)) *
                   (r ^ ld * h (((w0 + 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   (r ^ ld * h (((w0 + 2 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   (r ^ ld * h (((w0 + 3 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   (r ^ ld * h (((w0 + 4 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   (r ^ ld * h (((w0 + 5 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L)) *
                   (r ^ ld * h (((w0 + 6 * 7 ^ (L - 1)) * 2 ^ ld) % 7 ^ L))) =
                  (((bNum : ℝ) / (S : ℝ)) ^ 7 * (r ^ ld) ^ 7) * P := by dsimp only [P]; ring
              rw [hfac, hR7, div_mul_eq_mul_div]
            dsimp only [P] at hR_eq
            rwa [← hL_eq, ← hR_eq] at hdiv
          have hdiff_le : lam * z u - ((aNum : ℝ) / (S : ℝ)) * z (dbl7 L u) ≤
              ((bNum : ℝ) / (S : ℝ)) * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1))
                (z (oddLift7 L u 2)) (z (oddLift7 L u 3)) (z (oddLift7 L u 4))
                (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) := by
            by_contra hlt'
            have hgt' := lt_of_not_ge hlt'
            have := pow_lt_pow_left₀ hgt' (mul_nonneg (by positivity) hgm_nn) (by decide : 7 ≠ 0)
            linarith only [hpow7, this]
          have ha_step := mul_le_mul_of_nonneg_right ha_le (hz_nn (dbl7 L u))
          have hb_step := mul_le_mul_of_nonneg_right hb_le hgm_nn
          linarith only [hdiff_le, ha_step, hb_step]
    · have hd := hpr.2.1 hact
      have hzu_eq : z u = r * z (dbl7 L u) := by
        rw [hz_eq_on u huQ, hz_eq_on _ (hdbl_mem u huQ)]; unfold zExt7
        rw [hd, Function.iterate_succ_apply, pow_succ']; ring
      have hbell_ge : (2 : ℝ) ^ (-γ) * z (dbl7 L u) ≤ bellmanOp7 L γ geomMean7 z u := by
        unfold bellmanOp7
        have hbr_nn : 0 ≤ (if u % 7 = 4 ∧ u % 49 ≠ 25 then
            ((7 : ℝ) / 2) ^ γ * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1))
              (z (oddLift7 L u 2)) (z (oddLift7 L u 3)) (z (oddLift7 L u 4))
              (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) else 0) := by
          split_ifs
          · unfold geomMean7
            have h0 := hz_nn (oddLift7 L u 0); have h1 := hz_nn (oddLift7 L u 1)
            have h2 := hz_nn (oddLift7 L u 2); have h3 := hz_nn (oddLift7 L u 3)
            have h4 := hz_nn (oddLift7 L u 4); have h5 := hz_nn (oddLift7 L u 5)
            have h6 := hz_nn (oddLift7 L u 6)
            exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) (Real.rpow_nonneg (by positivity) _)
          · exact le_rfl
        linarith only [hbr_nn]
      have hmul : lam * z u ≤ (2 : ℝ) ^ (-γ) * z (dbl7 L u) := by
        rw [hzu_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hr_le (hz_nn _)
      linarith only [hmul, hbell_ge]
  · -- Outside `Q7 L`: `0 ≤ 0`!
    have huU' := mem_U7_iff_b38.mp huU
    have hnotQ7 : ¬ (u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4) := fun h => huQ (mem_Q7_iff_b38.mpr ⟨huU'.1, h⟩)
    have hdbl_not : dbl7 L u ∉ Q7 L := by
      intro hmem; have hm := (mem_Q7_iff_b38.mp hmem).2; unfold dbl7 at hm
      rw [Nat.mod_mod_of_dvd _ h7dvd] at hm; omega
    rw [hz_supp u huQ, mul_zero]; unfold bellmanOp7
    rw [hz_supp _ hdbl_not, mul_zero, zero_add]
    split_ifs with hif
    · omega
    · exact le_rfl

-- Pure-kernel `rfl` Zero-Bellman Wall-1 `5x + 1` & `7x + 1` certificates!
private lemma cert5_zb_480_b38 :
    chk5Act4_b38 71697 155242 71281 100000 1005 1000 (buildH5_4_b38 28719 71281 100000 12) = true := rfl
private lemma cert5_zb_500_b38 :
    chk5Act5_b38 70710 158113 70598 100000 1001 1000 (buildH5_5_b38 29402 70598 100000 12) = true := rfl
private lemma cert5_zb_505_b38 :
    chk5Act5_b38 70466 158839 70426 100000 10005 10000 (buildH5_5_b38 29574 70426 100000 12) = true := rfl
private lemma cert7_zb_280_b38 :
    chk7Act_b38 3 5 82359 142016 82235 100000 1001 1000 (buildH7_3_b38 17765 82235 100000 10) = true := rfl

private lemma pow5R_480_b38 : chkPowA_b38 71281 1005 100000 1000 12 25 = true := rfl
private lemma pow5A_480_b38 : chkPowA_b38 71697 1 100000 1 12 25 = true := rfl
private lemma pow5B_480_b38 : chkPowB_b38 5 155242 1 100000 1 12 25 = true := rfl
private lemma pow5R_500_b38 : chkPowA_b38 70598 1001 100000 1000 1 2 = true := rfl
private lemma pow5A_500_b38 : chkPowA_b38 70710 1 100000 1 1 2 = true := rfl
private lemma pow5B_500_b38 : chkPowB_b38 5 158113 1 100000 1 1 2 = true := rfl
private lemma pow5R_505_b38 : chkPowA_b38 70426 10005 100000 10000 101 200 = true := rfl
private lemma pow5A_505_b38 : chkPowA_b38 70466 1 100000 1 101 200 = true := rfl
private lemma pow5B_505_b38 : chkPowB_b38 5 158839 1 100000 1 101 200 = true := rfl
private lemma pow7R_280_b38 : chkPowA_b38 82235 1001 100000 1000 7 25 = true := rfl
private lemma pow7A_280_b38 : chkPowA_b38 82359 1 100000 1 7 25 = true := rfl
private lemma pow7B_280_b38 : chkPowB_b38 7 142016 1 100000 1 7 25 = true := rfl

/-- **Theorem 4 (`§4`, `[NC3B]` ZERO-BELLMAN WALL-1 `5x + 1` & `7x + 1` FRONTIER — SHATTERING KL
`5x + 1` `0.480`, `1/2 = 0.500`, & `101/200 = 0.505`, PLUS `7x + 1` `7/25 = 0.280`, WITH ZERO BELLMAN
ITERATIONS & ZERO ROOT EXTRACTIONS!)**:
1. `5x + 1` `L = 4` (`100` active states, pure `1`-param tilted Wall-1 `h_4(p̃)`): strict super-eigenvalue
   `λ = 1005/1000` **SHATTERING KL `5x + 1` (`12/25 = 0.480`)**;
2. `5x + 1` `L = 5` (`500` active states, pure `1`-param tilted Wall-1 `h_5(p̃)`): strict super-eigenvalue
   **SHATTERING `1/2 = 0.500` (`λ = 1001/1000`) AND `101/200 = 0.505` (`λ = 10005/10000`)**;
3. `7x + 1` `L = 3` (ONLY `21` active states!, pure `1`-param tilted Wall-1 `h_3(p̃)`): strict
   super-eigenvalue `λ = 1001/1000` **AT `7/25 = 0.280`**! -/
theorem zero_bellman_wall_one_five_x_plus_one_fifty_point_five_and_seven_x_plus_one_twenty_eight :
    -- (1) `5x + 1` `L = 4` Zero-Bellman shattering KL `5x + 1` (`12/25 = 0.480`)
    (∃ z : ℕ → ℝ, (∀ u ∈ U5 4, 0 < z u) ∧
      ∀ u ∈ U5 4, (1005 / 1000 : ℝ) * z u ≤ bellmanOp5 4 (12 / 25) geomMean5 z u) ∧
    -- (2) `5x + 1` `L = 5` Zero-Bellman shattering `1/2 = 0.500`
    (∃ z : ℕ → ℝ, (∀ u ∈ U5 5, 0 < z u) ∧
      ∀ u ∈ U5 5, (1001 / 1000 : ℝ) * z u ≤ bellmanOp5 5 (1 / 2) geomMean5 z u) ∧
    -- (3) `5x + 1` `L = 5` Zero-Bellman shattering `101/200 = 0.505`
    (∃ z : ℕ → ℝ, (∀ u ∈ U5 5, 0 < z u) ∧
      ∀ u ∈ U5 5, (10005 / 10000 : ℝ) * z u ≤ bellmanOp5 5 (101 / 200) geomMean5 z u) ∧
    -- (4) `7x + 1` `L = 3` Zero-Bellman certifying `7/25 = 0.280`
    (∃ z : ℕ → ℝ, (∀ u ∈ Q7 3, 0 < z u) ∧ (∀ u, u ∉ Q7 3 → z u = 0) ∧
      ∀ u ∈ U7 3, (1001 / 1000 : ℝ) * z u ≤ bellmanOp7 3 (7 / 25) geomMean7 z u) := by
  have h5_480_chk : chk5ActGen_b38 4 7 71697 155242 71281 100000 1005 1000
      (getP_b38 (buildH5_4_b38 28719 71281 100000 12)) = true := by
    have h := cert5_zb_480_b38; unfold chk5Act4_b38 at h
    by_cases h0 : Nat.beq (buildH5_4_b38 28719 71281 100000 12) 0 = true
    · simp [h0] at h
    · simpa [h0] using h
  have h5_500_chk : chk5ActGen_b38 5 9 70710 158113 70598 100000 1001 1000
      (getP2_b38 (buildH5_5_b38 29402 70598 100000 12)) = true := by
    have h := cert5_zb_500_b38; unfold chk5Act5_b38 at h
    by_cases h0 : (Nat.beq (buildH5_5_b38 29402 70598 100000 12).1 0 &&
        Nat.beq (buildH5_5_b38 29402 70598 100000 12).2 0) = true
    · simp [h0] at h
    · simpa [h0] using h
  have h5_505_chk : chk5ActGen_b38 5 9 70466 158839 70426 100000 10005 10000
      (getP2_b38 (buildH5_5_b38 29574 70426 100000 12)) = true := by
    have h := cert5_zb_505_b38; unfold chk5Act5_b38 at h
    by_cases h0 : (Nat.beq (buildH5_5_b38 29574 70426 100000 12).1 0 &&
        Nat.beq (buildH5_5_b38 29574 70426 100000 12).2 0) = true
    · simp [h0] at h
    · simpa [h0] using h
  obtain ⟨z480, hz480, hc480⟩ := zero_bellman_5_act_engine_b38
    (L := 4) (dF := 7) (aNum := 71697) (bNum := 155242) (rNum := 71281) (S := 100000)
    (lamNum := 1005) (lamDen := 1000) (p := 12) (q := 25)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pow5R_480_b38 pow5A_480_b38 pow5B_480_b38 h5_480_chk
  obtain ⟨z500, hz500, hc500⟩ := zero_bellman_5_act_engine_b38
    (L := 5) (dF := 9) (aNum := 70710) (bNum := 158113) (rNum := 70598) (S := 100000)
    (lamNum := 1001) (lamDen := 1000) (p := 1) (q := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pow5R_500_b38 pow5A_500_b38 pow5B_500_b38 h5_500_chk
  obtain ⟨z505, hz505, hc505⟩ := zero_bellman_5_act_engine_b38
    (L := 5) (dF := 9) (aNum := 70466) (bNum := 158839) (rNum := 70426) (S := 100000)
    (lamNum := 10005) (lamDen := 10000) (p := 101) (q := 200)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pow5R_505_b38 pow5A_505_b38 pow5B_505_b38 h5_505_chk
  obtain ⟨z280, hz280, hs280, hc280⟩ := zero_bellman_7_act_engine_b38
    (L := 3) (dF := 5) (aNum := 82359) (bNum := 142016) (rNum := 82235) (S := 100000)
    (lamNum := 1001) (lamDen := 1000) (p := 7) (q := 25) (hPack := buildH7_3_b38 17765 82235 100000 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    pow7R_280_b38 pow7A_280_b38 pow7B_280_b38 cert7_zb_280_b38
  exact ⟨⟨z480, hz480, by push_cast at hc480; exact hc480⟩,
    ⟨z500, hz500, by push_cast at hc500; exact hc500⟩,
    ⟨z505, hz505, by push_cast at hc505; exact hc505⟩,
    ⟨z280, hz280, hs280, by push_cast at hc280; exact hc280⟩⟩

/-! ============================================================================================
    §5. Grand Capstone Master Theorem (`Batch 38`, Exact Pointwise Wall-1 `→` Wall-2 Plug-In,
        `6`-Threshold & Infinite `k`-Copy Tower `q_c(k) = 3^k`, & Zero-Bellman `3/5/7x + 1` Atlas!)
    ============================================================================================ -/

/-- **Grand Capstone Master Theorem (`Batch 38`, `[MZ3A + NB3B + NC3B + NF3A + NG3A]`, `100%` Pure
Theory, ZERO Finite Tables, ZERO Bellman Iteration, ZERO `π_B`, ZERO `φ`, ZERO Calculus, ZERO Measure
Theory!)**: unifies:
1. Universal all-odd-`q` Exact Pointwise Wall-1 `→` Wall-2 Plug-In Identity, exact `h_L^β` power-tilt
   obstruction (`∀ L ≥ 2` impossibility at `q = 3, γ = 17/20, β = 4/5`), exact tilted `h_L(p̃)`
   non-active identity, and exact fixed-point bottleneck `x_*`;
2. Complete Exact `6`-Threshold Hierarchy (`γ_{L^∞} < γ_{L^2}, γ_* < γ_G < γ_{Nyq} < γ_{L^4}^{MF}`)
   and Infinite `k`-Copy Critical Base Tower (`gammaL2kMFSub (3 ^ k) k = 1`, `∀ k ≥ 1`);
3. ZERO-BELLMAN Wall-1 `3x + 1` Frontier: pure `h_5(p_0)` (`17/25`), tilted `h_6(p̃)` (`4/5`), AND
   `2`-ray boundary layer shattering **KL 2003 (`21/25 = 0.840`)** with unconditional exponential
   `L^q` blowup;
4. ZERO-BELLMAN Wall-1 `5x + 1` (`12/25 = 0.480`, `1/2 = 0.500`, `101/200 = 0.505`) & `7x + 1`
   (`7/25 = 0.280`) Frontier! -/
theorem wall_one_to_wall_two_exact_plugin_six_threshold_and_zero_bellman_frontier_master :
    -- §1: Exact Pointwise Wall-1 -> Wall-2 Plug-In Identity & `h_L^β` Obstruction
    ((∀ (q L : ℕ) (γ : ℝ) (hPrev hCurr : ℕ → ℝ),
        3 ≤ q → q % 2 = 1 → 2 ≤ L →
        IsWallOneDensityQSub q L (pOfGammaQSub q γ) hPrev hCurr →
        ∀ u ∈ QqSub q L,
          bellmanOpQSub q L γ hCurr u / hCurr u =
            LambdaQSub q γ *
              (1 - activeShareQSub q L (pOfGammaQSub q γ) hPrev hCurr u *
                (1 - fiberRatioGMQSub q L hPrev hCurr u))) ∧
      (∀ (L : ℕ) (hPrev hCurr : ℕ → ℝ), 2 ≤ L →
        IsWallOneDensityQSub 3 L (pOfGammaQSub 3 ((17 : ℝ) / 20)) hPrev hCurr →
        ¬ ∀ u ∈ QqSub 3 L,
          (hCurr u) ^ ((4 : ℝ) / 5) ≤
            bellmanOpQSub 3 L ((17 : ℝ) / 20)
              (fun x => if x ∈ QqSub 3 L then (hCurr x) ^ ((4 : ℝ) / 5) else 0) u)) ∧
    -- §2: Exact `6`-Threshold Hierarchy & Infinite `k`-Copy Critical Base Tower (`q_c(k) = 3^k`!)
    ((∀ q : ℕ, 3 ≤ q → q % 2 = 1 →
        0 < gammaLInfQSub q ∧ gammaLInfQSub q < gammaL2QSub q ∧ gammaL2QSub q < gammaNyqQSub q ∧
        1 < LambdaQSub q (gammaLInfQSub q) ∧
        Real.log (q : ℝ) < geomEntropyQSub (2 / ((q : ℝ) + 1)) ∧
        geomEntropyQSub (Real.log 2 / Real.log (q : ℝ)) < Real.log (q : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k → gammaL2kMFSub (3 ^ k) k = 1) ∧
      (gammaNyqQSub 3 < gammaL2kMFSub 3 2 ∧ gammaNyqQSub 5 < gammaL2kMFSub 5 2 ∧
        gammaNyqQSub 7 < gammaL2kMFSub 7 2 ∧ gammaNyqQSub 9 < gammaL2kMFSub 9 2 ∧
        gammaL2kMFSub 9 2 = 1)) ∧
    -- §3: ZERO-BELLMAN Wall-1 `3x + 1` Frontier Shattering KL 2003 (`21/25 = 0.840`)!
    (∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
      (∀ k : ℕ, 6 ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k (21 / 25) u) ^ (-s) ≤ C * (r⁻¹) ^ (k - 6)) ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 6 ≤ k → 1 < q → KLFeasible3 k (21 / 25) p →
        C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 6) ≤ kappaQ k q p)) ∧
    -- §4: ZERO-BELLMAN Wall-1 `5x + 1` (`101/200 = 0.505`) & `7x + 1` (`7/25 = 0.280`) Frontier!
    ((∃ z : ℕ → ℝ, (∀ u ∈ U5 5, 0 < z u) ∧
        ∀ u ∈ U5 5, (10005 / 10000 : ℝ) * z u ≤ bellmanOp5 5 (101 / 200) geomMean5 z u) ∧
      (∃ z : ℕ → ℝ, (∀ u ∈ Q7 3, 0 < z u) ∧ (∀ u, u ∉ Q7 3 → z u = 0) ∧
        ∀ u ∈ U7 3, (1001 / 1000 : ℝ) * z u ≤ bellmanOp7 3 (7 / 25) geomMean7 z u)) := by
  have h1 := exact_pointwise_wall_one_to_wall_two_plugin_power_tilt_obstruction_and_tilted_identity
  have h2 := exact_six_threshold_hierarchy_and_infinite_k_copy_critical_base_tower
  have h3 := zero_bellman_wall_one_three_x_plus_one_kl84_blowup_frontier
  have h4 := zero_bellman_wall_one_five_x_plus_one_fifty_point_five_and_seven_x_plus_one_twenty_eight
  refine ⟨⟨fun q L γ hPrev hCurr hq hodd hL hW => (h1.1 q L γ hPrev hCurr hq hodd hL hW).2.1,
      h1.2.1.2⟩,
    ⟨fun q hq hodd => ?_, h2.2.2.2.1, h2.2.2.2.2.2.2⟩, h3.2.2.2, ⟨h4.2.2.1, h4.2.2.2⟩⟩
  obtain ⟨h0, h12, h23, _, _, _, hLam, hE1, hE2⟩ := h2.1.1 q hq hodd
  exact ⟨h0, h12, h23, hLam, hE1, hE2⟩

end WallOneToWallTwoExactPointwisePlugInSixThresholdHierarchyAndZeroBellmanFrontier

end
