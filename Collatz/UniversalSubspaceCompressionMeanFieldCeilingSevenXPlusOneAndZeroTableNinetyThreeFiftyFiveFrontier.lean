module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Collatz.ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
public import Collatz.ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal
public import Collatz.ZeroTableContinuousRayNinetyOneFiveThreeXPlusOneAndFiftyThreeFiveXPlusOneBellmanEngine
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
# Phase 25 Wave 10 Pillar 3 — Batch 37 (`[MW3B + MX3B + MY3B + MZ3A]`, `100%` Pure Theory,
# ZERO Finite Tables, ZERO `π_B`, ZERO `φ`, ZERO Calculus, ZERO Measure Theory!):
# Universal `Q_q = ⟨2⟩ mod q` Subspace Compression, Exact `3`-Line Mean-Field Ceiling
# `λ_min(L, γ) ≤ Λ_q(γ)`, Unique `q = 5` Super-`L²` Trichotomy, FIRST-EVER Zero-Table
# Continuous-Ray `7x + 1` (`∀ γ ≤ 8/25 = 0.320`!), & Multi-Grid Zero-Table Continuous-Ray
# `3x + 1` (`∀ γ ≤ 93/100 = 0.930`!) & `5x + 1` (`∀ γ ≤ 11/20 = 0.550`!)

This module (`100%` pure theory, ZERO finite lookup tables, ZERO `π_B`, ZERO `φ`, ZERO calculus,
ZERO measure theory) establishes the unified all-odd-`q` Pillar 3 Bellman structure and pushes
zero-table continuous-ray frontiers across `3x + 1`, `5x + 1`, and `7x + 1`:

1. **`§1` (`[MW3B + MX3B + MY3B + MZ3A]` Universal `Q_q = ⟨2⟩ mod q` Subspace Compression, Exact
   `3`-Line Mean-Field Ceiling `Λ_q(γ)`, & Unique `q = 5` Super-`L²` Trichotomy)**:
   - Proves for EVERY odd `q ≥ 3` (prime OR composite!) and EVERY `L ≥ 2` that `Q_q(L) = {u ∈ U_q(L) :
     u mod q ∈ ⟨2⟩ mod q}` is closed and permuted bijectively by doubling `dblQSub q L`, contains ALL
     active states `(2u) % q = 1`, and isolates an exact zero-loss Bellman subsystem (setting `v ≡ 0`
     outside `Q_q(L)` preserves super-eigenvalues on all of `U_q(L)`);
   - Proves the **Exact `3`-Line Universal Mean-Field Ceiling Theorem (`∀` odd `q ≥ 3, L ≥ 2, γ, v ≥ 0`)**:
     `∑_{u ∈ Q_q(L)} bellmanOpQSub q L γ v u ≤ Λ_q(γ) ∑_{u ∈ Q_q(L)} v u` (`Λ_q(γ) = 2^{-γ} + (1/q)(q/2)^γ`),
     forcing `lam ≤ Λ_q(γ)` universally and certifying explicit all-`L` (`∀ L ≥ 2`) impossibility bands
     (`3x + 1: (1, 2)`, `5x + 1: [163/250, 1)`, `7x + 1: [3/8, 1)`, `9x + 1: [13/50, 1)`,
     `11x + 1: [49/250, 1)`, `13x + 1: [4/25, 1)`);
   - Proves the **Exact All-`q` Unique `q = 5` Super-`L²` Trichotomy (`∀` odd `q ≥ 3` to `∞`!)**:
     `Λ_q(γ_{L²}(q)) = ((q + 1)/(q - 1)) · 2^{-γ_{L²}(q)}` satisfies `= 1` at `q = 3` (critical degeneracy),
     `> 1` UNIQUELY at `q = 5` (strict super-`L²` window `γ_{L²}(5) < γ_*(5)`), and `< 1` for EVERY
     `q ≥ 7` (`γ_*(q) < γ_{L²}(q)` forever!).

2. **`§2` (`[MW3B]` FIRST-EVER Universal `∀ L ≥ 3` `vTrunc7` Active-Orbit Collapse & Unconditional
   Zero-Table Continuous-Ray `7x + 1` Super-Eigenvalue ALL THE WAY TO `∀ γ ≤ 8/25 = 0.320`!)**:
   - Proves the universal `∀ L ≥ 3` `7x + 1` Active-Orbit Doubling-Distance Collapse Theorem on
     `Act_7(L) = {u ∈ Q_7(L) : u % 49 ∈ {4, 32, 39}}` (`gaps [3, 6, 12]`, sum `21`, exact common
     `liftDist7 ∈ {0..11}` and `7`-lift fiber permutation identity) + universal `vTrunc7` Bellman engine;
   - Certifies the unbounded `L = 2` continuous ray `∀ γ ≤ 27/100` via `(1000, 877, 839)` + pure-kernel
     `rfl` zero-table chains on `L = 3` (`3` fibers / `21` active states, shattering `3/10` to `75/248`)
     and `L = 4` (`21` fibers / `147` active states, pushing all the way to `8/25 = 0.320`!), sharply
     contrasted with Theorem 1's universal all-`L` ceiling `[3/8, 1)`!

3. **`§3` (`[MW3B + MX3B]` Zero-Table Continuous-Ray `3x + 1` `L = 7` Exponential `L^q` Blowup ALL
   THE WAY TO `∀ γ ≤ 93/100 = 0.930` — Matching Stage `629`'s Table World Record With ZERO Tables!)**:
   - Multi-grid top-down continuation pure-kernel `rfl` `L = 7` (`162` fibers / `486` active states)
     chain spanning `[183/200, 93/100]` stitched to Stage `669`'s `∀ γ ≤ 183/200`, proving unconditional
     continuous-ray exponential `L^q` blowup across **`∀ γ ≤ 93/100 = 0.930`** (`+0.090` above KL 2003!).

4. **`§4` (`[MW3B + MX3B]` Zero-Table Continuous-Ray `5x + 1` `L = 5` Super-Eigenvalue ALL THE WAY
   TO `∀ γ ≤ 11/20 = 0.550`!)**:
   - Multi-grid top-down continuation pure-kernel `rfl` `L = 5` (`100` fibers / `500` active states)
     chain spanning `[53/100, 11/20]` stitched to Stage `669`'s `∀ γ ≤ 53/100`, proving unconditional
     continuous-ray `5x + 1` super-eigenvalue across **`∀ γ ≤ 11/20 = 0.550`** (`+0.070` above KL `5x + 1`
     `0.480`!), sharply contrasted with Theorem 1's universal all-`L` ceiling `[163/250, 1)`!

5. **`§5`**: Unified Grand Capstone Master Theorem combining `§1`–`§4`.
-/

namespace UniversalSubspaceCompressionMeanFieldCeilingSevenXPlusOneAndZeroTableNinetyThreeFiftyFiveFrontier

open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
open ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
open ContinuousRayEightySixZeroTableBlowupFiveXPlusOneLInfEntropyAndDualWalkRenewal
open ZeroTableContinuousRayNinetyOneFiveThreeXPlusOneAndFiftyThreeFiveXPlusOneBellmanEngine

/-! ============================================================================================
    §0. Public Definitions (General-`q` `Q_q = ⟨2⟩ mod q` Subsystem & `7x + 1` `vTrunc7` Engine)
    ============================================================================================ -/

/-- Full unit group `U_q(L) = {u < q^L : gcd(u, q) = 1}` for any odd `q ≥ 3`. -/
def UqSub (q L : ℕ) : Finset ℕ :=
  (Finset.range (q ^ L)).filter (fun u => Nat.Coprime u q)

/-- Decidable membership in the doubling subgroup `Q_q = ⟨2⟩ mod q`: `∃ k < q, 2^k % q = u % q`. -/
def inQSub (q u : ℕ) : Prop :=
  ∃ k < q, (2 ^ k) % q = u % q

instance (q u : ℕ) : Decidable (inQSub q u) := by
  unfold inQSub; infer_instance

/-- The doubling-subgroup state space `Q_q(L) = {u ∈ U_q(L) : u mod q ∈ ⟨2⟩ mod q}`. -/
def QqSub (q L : ℕ) : Finset ℕ :=
  (UqSub q L).filter (fun u => inQSub q u)

/-- Active states inside `Q_q(L)`: `(2u) % q = 1` and `((2u - 1) / q) mod q ∈ ⟨2⟩ mod q`. -/
def ActQSub (q L : ℕ) : Finset ℕ :=
  (QqSub q L).filter (fun u => (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 ∧ inQSub q ((2 * u - 1) / q))

/-- General-`q` doubling map `u ↦ (2 u) mod q^L`. -/
def dblQSub (q L u : ℕ) : ℕ :=
  (2 * u) % q ^ L

/-- General-`q` `r`-th `q`-adic odd predecessor lift (`r < q`). -/
def oddLiftQSub (q L u r : ℕ) : ℕ :=
  ((2 * u - 1) / q) % q ^ (L - 1) + r * q ^ (L - 1)

/-- General-`q` level-`L` geometric-mean Bellman transfer operator on `U_q(L)`. -/
noncomputable def bellmanOpQSub (q L : ℕ) (γ : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * v (dblQSub q L u) +
    if (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 then
      ((q : ℝ) / 2) ^ γ * (∏ r ∈ Finset.range q, v (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ))
    else 0

/-- Universal mean-field ceiling function `Λ_q(γ) = 2^{-γ} + (1/q) (q/2)^γ`. -/
noncomputable def LambdaQSub (q : ℕ) (γ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-γ) + ((q : ℝ) / 2) ^ γ / (q : ℝ)

/-- Wall-1 `L²` criticality exponent `γ_{L²}(q) = 1 - log((q - 1)/2) / log q`. -/
noncomputable def gammaL2QSub (q : ℕ) : ℝ :=
  1 - Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)

-- `7x + 1` specialized public definitions (`Q_7 = {1, 2, 4} mod 7`, `Act_7 = {4, 32, 39} mod 49`)

/-- Coprime residues modulo `7^L`. -/
def U7 (L : ℕ) : Finset ℕ :=
  (Finset.range (7 ^ L)).filter (fun u => u % 7 ≠ 0)

/-- `7x + 1` doubling subgroup `Q_7(L) = {u ∈ U_7(L) : u % 7 ∈ {1, 2, 4}}`. -/
def Q7 (L : ℕ) : Finset ℕ :=
  (U7 L).filter (fun u => u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4)

/-- `7x + 1` active states in `Q_7(L)`: `u % 49 ∈ {4, 32, 39}`. -/
def Act7 (L : ℕ) : Finset ℕ :=
  (Q7 L).filter (fun u => u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39)

/-- `7x + 1` doubling map modulo `7^L`. -/
def dbl7 (L u : ℕ) : ℕ :=
  (2 * u) % 7 ^ L

/-- `7x + 1` `r`-th `7`-adic odd predecessor lift (`r ∈ {0..6}`). -/
def oddLift7 (L u r : ℕ) : ℕ :=
  ((2 * u - 1) / 7) % 7 ^ (L - 1) + r * 7 ^ (L - 1)

/-- `7`-point geometric mean `(y0 * y1 * y2 * y3 * y4 * y5 * y6)^{1/7}`. -/
noncomputable def geomMean7 (y0 y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  (y0 * y1 * y2 * y3 * y4 * y5 * y6) ^ ((1 : ℝ) / 7)

/-- `7x + 1` level-`L` Bellman transfer operator with `7`-point fiber mean `M`. -/
noncomputable def bellmanOp7 (L : ℕ) (γ : ℝ)
    (M : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (y : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * y (dbl7 L u) +
    if u % 7 = 4 ∧ u % 49 ≠ 25 then
      ((7 : ℝ) / 2) ^ γ *
        M (y (oddLift7 L u 0)) (y (oddLift7 L u 1)) (y (oddLift7 L u 2))
          (y (oddLift7 L u 3)) (y (oddLift7 L u 4)) (y (oddLift7 L u 5)) (y (oddLift7 L u 6))
    else 0

/-- Universal `mod 49` doubling distance `d_7(u) ∈ {0..11}` from `u ∈ Q_7(L)` to `Act_7(L)` (`∀ L ≥ 2`). -/
def dblDist7 (u : ℕ) : ℕ :=
  match u % 49 with
  | 4 => 0 | 32 => 0 | 39 => 0
  | 2 => 1 | 16 => 1 | 44 => 1
  | 1 => 2 | 8 => 2 | 22 => 2
  | 11 => 3 | 25 => 3
  | 30 => 4 | 37 => 4
  | 15 => 5 | 43 => 5
  | 46 => 6 | 23 => 7 | 36 => 8 | 18 => 9 | 9 => 10 | 29 => 11
  | _ => 0

/-- Universal `mod 49` active-to-active doubling gap (`4 ↦ 3`, `32 ↦ 6`, `39 ↦ 12`, sum `21`). -/
def actGap7 (u : ℕ) : ℕ :=
  match u % 49 with
  | 4 => 3
  | 32 => 6
  | _ => 12

/-- Universal next active state along the `2`-doubling cycle on `Q_7(L)`. -/
def nextAct7 (L u : ℕ) : ℕ :=
  (dbl7 L)^[actGap7 u] u

/-- Universal common doubling distance `liftDist7 L u = dblDist7 (oddLift7 L u 0)` (`∀ L ≥ 3`). -/
def liftDist7 (L u : ℕ) : ℕ :=
  dblDist7 (oddLift7 L u 0)

/-- Universal active-orbit hit `(dbl7 L)^[liftDist7 L u] (oddLift7 L u r)` (`∀ L ≥ 3`). -/
def hitLift7 (L u r : ℕ) : ℕ :=
  (dbl7 L)^[liftDist7 L u] (oddLift7 L u r)

/-- Universal `7^(L - 1)`-fiber representative `hitLift7 L u 0 % 7^(L - 1)` (`∀ L ≥ 3`). -/
def targetFiber7 (L u : ℕ) : ℕ :=
  hitLift7 L u 0 % 7 ^ (L - 1)

/-- Universal `7x + 1` `K`-step truncated telescoping potential `vTrunc7 L a β K u` on `Act_7(L)`. -/
noncomputable def vTrunc7 (L : ℕ) (a : ℝ) (β : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | K + 1, u =>
      a ^ liftDist7 L u * β (targetFiber7 L u) +
        a ^ actGap7 u * vTrunc7 L a β K (nextAct7 L u)

/-- Exact `7x + 1` doubling-orbit extension from `Act_7(L)` to `Q_7(L)`. -/
noncomputable def zExt7 (L : ℕ) (a : ℝ) (v : ℕ → ℝ) (u : ℕ) : ℝ :=
  a ^ dblDist7 u * v ((dbl7 L)^[dblDist7 u] u)

/-! ============================================================================================
    §0B. Private `Nat`-Packing & Rational Power-Bound Helpers
    ============================================================================================ -/

private def B20_b37 : ℕ := 1048576

private def getP_b37 (p i : ℕ) : ℕ :=
  Nat.mod (Nat.div p (Nat.pow B20_b37 i)) B20_b37

private def buildP_b37 (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => Nat.mul (f i) (Nat.pow B20_b37 i)
  | d + 1, i => Nat.add (buildP_b37 f d i) (buildP_b37 f d (Nat.add i (Nat.pow 2 d)))

private def allP_b37 (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => p i
  | d + 1, i => allP_b37 p d i && allP_b37 p d (Nat.add i (Nat.pow 2 d))

private lemma allP_spec_b37 (p : ℕ → Bool) :
    ∀ (d base : ℕ), allP_b37 p d base = true →
      ∀ j : ℕ, base ≤ j → j < base + 2 ^ d → p j = true := by
  intro d
  induction d with
  | zero =>
    intro base h j hlo hhi
    have hjeq : j = base := by simp only [pow_zero] at hhi; omega
    subst hjeq; exact h
  | succ d ih =>
    intro base h j hlo hhi
    unfold allP_b37 at h
    rw [Bool.and_eq_true] at h
    have hpow_succ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hlt : j < base + 2 ^ d
    · exact ih base h.1 j hlo hlt
    · exact ih (base + 2 ^ d) h.2 j (by omega) (by omega)

private def chkPowA_b37 (aNum lamNum S lamDen p q : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow (Nat.mul aNum lamNum) q) (Nat.pow 2 p))
    (Nat.pow (Nat.mul S lamDen) q)

private def chkPowB_b37 (qBase bNum lamNum S lamDen p q : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow (Nat.mul bNum lamNum) q) (Nat.pow 2 p))
    (Nat.mul (Nat.pow (Nat.mul S lamDen) q) (Nat.pow qBase p))

private def chkCeilA_b37 (uNum S p r : ℕ) : Bool :=
  Nat.ble (Nat.pow S r) (Nat.mul (Nat.pow uNum r) (Nat.pow 2 p))

private def chkCeilB_b37 (qBase vNum S p r : ℕ) : Bool :=
  Nat.ble (Nat.mul (Nat.pow S r) (Nat.pow qBase p))
    (Nat.mul (Nat.pow (Nat.mul vNum qBase) r) (Nat.pow 2 p))

private lemma nat_pow_le_two_neg_rpow_div_b37 {aNum lamNum S lamDen p q : ℕ}
    (hS : 0 < S) (hlamNum : 0 < lamNum) (hlamDen : 0 < lamDen) (hq : 0 < q)
    (hchk : chkPowA_b37 aNum lamNum S lamDen p q = true) :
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
    rw [h2neg_pow, inv_eq_one_div, le_div_iff₀ h2p_pos]
    exact hdiv_q
  by_contra hlt
  have hgt : (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) < ((aNum : ℝ) / (S : ℝ)) * ((lamNum : ℝ) / (lamDen : ℝ)) :=
    lt_of_not_ge hlt
  have hgt_q := pow_lt_pow_left₀ hgt (le_of_lt h2neg_pos) (by omega : q ≠ 0)
  linarith only [hle_q, hgt_q]

private lemma nat_pow_le_div_rpow_div_b37 {qBase bNum lamNum S lamDen p q : ℕ}
    (hqB : 1 ≤ qBase) (hS : 0 < S) (hlamNum : 0 < lamNum) (hlamDen : 0 < lamDen) (hq : 0 < q)
    (hchk : chkPowB_b37 qBase bNum lamNum S lamDen p q = true) :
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

private lemma two_neg_rpow_le_nat_div_b37 {uNum S p r : ℕ}
    (hS : 0 < S) (hr : 0 < r) (hchk : chkCeilA_b37 uNum S p r = true) :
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
    rw [hlhs, div_pow, inv_eq_one_div, div_le_div_iff₀ h2p_pos hSr_pos]
    linarith only [hnatR]
  by_contra hlt
  have hgt : (uNum : ℝ) / (S : ℝ) < (2 : ℝ) ^ (-((p : ℝ) / (r : ℝ))) := lt_of_not_ge hlt
  have hgt_r := pow_lt_pow_left₀ hgt (by positivity) (by omega : r ≠ 0)
  linarith only [hpow, hgt_r]

private lemma div_rpow_div_le_nat_div_b37 {qBase vNum S p r : ℕ}
    (hqB : 1 ≤ qBase) (hS : 0 < S) (hr : 0 < r) (hchk : chkCeilB_b37 qBase vNum S p r = true) :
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
  have hgt : (vNum : ℝ) / (S : ℝ) < ((qBase : ℝ) / 2) ^ ((p : ℝ) / (r : ℝ)) / (qBase : ℝ) :=
    lt_of_not_ge hlt
  have hgt_r := pow_lt_pow_left₀ hgt (by positivity) (by omega : r ≠ 0)
  linarith only [hpow, hgt_r]

private lemma dbl_iter_eq_mul_pow_mod_b37 {M : ℕ} :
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

private lemma dbl_iter_eq_mul_pow_mod_of_lt_b37 {M : ℕ} (k : ℕ) {u : ℕ} (hu : u < M) :
    (fun x => (2 * x) % M)^[k] u = (u * 2 ^ k) % M := by
  cases k with
  | zero => simp [Nat.mod_eq_of_lt hu]
  | succ m => exact dbl_iter_eq_mul_pow_mod_b37 (m + 1) u (by omega)

/-! ============================================================================================
    §1. `[MW3B + MX3B + MY3B + MZ3A]` Universal All-Odd-`q` `Q_q = ⟨2⟩ mod q` Subspace Compression,
        Exact `3`-Line Mean-Field Ceiling `Λ_q(γ)`, & Unique `q = 5` Super-`L²` Trichotomy!
    ============================================================================================ -/

private lemma coprime_two_of_odd_b37 {q : ℕ} (hodd : q % 2 = 1) : Nat.Coprime 2 q := by
  rw [Nat.coprime_comm]
  exact Nat.Coprime.symm ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))

private lemma exists_pow_two_mod_eq_one_b37 {q : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) :
    ∃ d : ℕ, 1 ≤ d ∧ d < q ∧ (2 ^ d) % q = 1 := by
  have hmaps : ∀ k ∈ Finset.range q, (2 ^ k) % q ∈ (Finset.range q).erase 0 := by
    intro k _
    rw [Finset.mem_erase, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt _ (by omega)⟩
    intro h0
    have hdvd : q ∣ 2 ^ k := Nat.dvd_of_mod_eq_zero h0
    have hcop : Nat.Coprime (2 ^ k) q := (coprime_two_of_odd_b37 hodd).pow_left k
    have hg : q ∣ Nat.gcd (2 ^ k) q := Nat.dvd_gcd hdvd dvd_rfl
    rw [hcop.gcd_eq_one] at hg
    have := Nat.le_of_dvd (by decide) hg
    omega
  have hcard : ((Finset.range q).erase 0).card < (Finset.range q).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    omega
  obtain ⟨i, hi, j, hj, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at hi hj
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hne.symm heq.symm (by omega)
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hpow_le : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
  have hdiff : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ (j - i) - 1) := by
    have h1 : 2 ^ j = 2 ^ i * 2 ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [h1, Nat.mul_sub_left_distrib, mul_one]
  have hdvd_diff : q ∣ 2 ^ j - 2 ^ i := by
    have h1 := Nat.div_add_mod (2 ^ j) q
    have h2 := Nat.div_add_mod (2 ^ i) q
    refine ⟨2 ^ j / q - 2 ^ i / q, ?_⟩
    have hqle : 2 ^ i / q ≤ 2 ^ j / q := Nat.div_le_div_right hpow_le
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [hdiff] at hdvd_diff
  have hdvd_sub : q ∣ 2 ^ (j - i) - 1 :=
    ((coprime_two_of_odd_b37 hodd).pow_left i).symm.dvd_of_dvd_mul_left hdvd_diff
  have hge1 : 1 ≤ 2 ^ (j - i) := pow_pos (by decide : 0 < 2) (j - i)
  obtain ⟨m, hm⟩ := hdvd_sub
  have heq1 : 2 ^ (j - i) = q * m + 1 := by omega
  rw [heq1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma inQSub_iff_exists_any_b37 {q u : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) :
    inQSub q u ↔ ∃ k : ℕ, (2 ^ k) % q = u % q := by
  constructor
  · rintro ⟨k, _, hk⟩; exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨d, hd1, hdq, hdmod⟩ := exists_pow_two_mod_eq_one_b37 hq hodd
    refine ⟨k % d, lt_trans (Nat.mod_lt k (by omega)) hdq, ?_⟩
    have hdiv := Nat.div_add_mod k d
    have hpow : (2 ^ k) % q = (2 ^ (k % d)) % q := by
      have h1 : 2 ^ k = (2 ^ d) ^ (k / d) * 2 ^ (k % d) := by
        rw [← pow_mul, ← pow_add, hdiv]
      rw [h1, Nat.mul_mod, Nat.pow_mod, hdmod, one_pow, Nat.mod_eq_of_lt (by omega : 1 < q),
        one_mul, Nat.mod_mod]
    rw [← hpow, hk]

private lemma coprime_mod_left_iff_b37 (a q : ℕ) : Nat.Coprime (a % q) q ↔ Nat.Coprime a q := by
  simp only [Nat.coprime_iff_gcd_eq_one]
  rw [← Nat.gcd_rec q a, Nat.gcd_comm]

private lemma inQSub_coprime_b37 {q u : ℕ} (_hq : 3 ≤ q) (hodd : q % 2 = 1) (hu : inQSub q u) :
    Nat.Coprime u q := by
  obtain ⟨k, _, hk⟩ := hu
  have hcop : Nat.Coprime (2 ^ k) q := (coprime_two_of_odd_b37 hodd).pow_left k
  have h1 : Nat.Coprime ((2 ^ k) % q) q := (coprime_mod_left_iff_b37 (2 ^ k) q).mpr hcop
  rw [hk] at h1
  exact (coprime_mod_left_iff_b37 u q).mp h1

private lemma inQSub_of_two_mul_mod_one_b37 {q u : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1)
    (h2u : (2 * u) % q = 1) : inQSub q u := by
  rw [inQSub_iff_exists_any_b37 hq hodd]
  obtain ⟨d, hd1, _, hdmod⟩ := exists_pow_two_mod_eq_one_b37 hq hodd
  refine ⟨d - 1, ?_⟩
  have hmul : (2 ^ (d - 1) * (2 * u)) % q = (2 ^ (d - 1)) % q := by
    rw [Nat.mul_mod, h2u, mul_one, Nat.mod_mod]
  have hmul2 : (2 ^ (d - 1) * (2 * u)) % q = u % q := by
    have heq : 2 ^ (d - 1) * (2 * u) = 2 ^ d * u := by
      have : 2 ^ (d - 1) * 2 = 2 ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel hd1]
      calc 2 ^ (d - 1) * (2 * u) = (2 ^ (d - 1) * 2) * u := by ring
        _ = 2 ^ d * u := by rw [this]
    rw [heq, Nat.mul_mod, hdmod, one_mul, Nat.mod_mod]
  rw [← hmul, hmul2]

private lemma dblQSub_inQSub_iff_b37 {q L u : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) (hL : 1 ≤ L) :
    inQSub q (dblQSub q L u) ↔ inQSub q u := by
  have hqdvd : q ∣ q ^ L := ⟨q ^ (L - 1), by rw [← pow_succ', Nat.sub_add_cancel hL]⟩
  have hmod : dblQSub q L u % q = (2 * u) % q := by
    unfold dblQSub; exact Nat.mod_mod_of_dvd _ hqdvd
  rw [inQSub_iff_exists_any_b37 hq hodd, inQSub_iff_exists_any_b37 hq hodd, hmod]
  obtain ⟨d, hd1, _, hdmod⟩ := exists_pow_two_mod_eq_one_b37 hq hodd
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k + (d - 1), ?_⟩
    have h1 : (2 ^ (k + (d - 1))) % q = (2 ^ (d - 1) * (2 ^ k % q)) % q := by
      rw [pow_add, mul_comm (2 ^ k), Nat.mul_mod (2 ^ (d - 1)) (2 ^ k),
        Nat.mul_mod (2 ^ (d - 1)) (2 ^ k % q), Nat.mod_mod]
    rw [h1, hk, Nat.mul_mod (2 ^ (d - 1)) ((2 * u) % q), Nat.mod_mod, ← Nat.mul_mod]
    have h2 : 2 ^ (d - 1) * (2 * u) = 2 ^ d * u := by
      have : 2 ^ (d - 1) * 2 = 2 ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd1]
      calc 2 ^ (d - 1) * (2 * u) = (2 ^ (d - 1) * 2) * u := by ring
        _ = 2 ^ d * u := by rw [this]
    rw [h2, Nat.mul_mod, hdmod, one_mul, Nat.mod_mod]
  · rintro ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [pow_succ', Nat.mul_mod, hk, ← Nat.mul_mod]

private lemma dblQSub_bij_on_QqSub_b37 {q L : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) (hL : 1 ≤ L) :
    (∀ u ∈ QqSub q L, dblQSub q L u ∈ QqSub q L) ∧
    (∀ u1 ∈ QqSub q L, ∀ u2 ∈ QqSub q L, dblQSub q L u1 = dblQSub q L u2 → u1 = u2) ∧
    (∀ y ∈ QqSub q L, ∃ u ∈ QqSub q L, dblQSub q L u = y) := by
  have hM_pos : 0 < q ^ L := pow_pos (by omega) L
  have hcop2M : Nat.Coprime 2 (q ^ L) := (coprime_two_of_odd_b37 hodd).pow_right L
  have hmaps : ∀ u ∈ QqSub q L, dblQSub q L u ∈ QqSub q L := by
    intro u hu
    unfold QqSub UqSub at hu ⊢
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hu ⊢
    have hin : inQSub q (dblQSub q L u) := (dblQSub_inQSub_iff_b37 hq hodd hL).mpr hu.2
    exact ⟨⟨Nat.mod_lt _ hM_pos, inQSub_coprime_b37 hq hodd hin⟩, hin⟩
  have hinj : ∀ u1 ∈ QqSub q L, ∀ u2 ∈ QqSub q L, dblQSub q L u1 = dblQSub q L u2 → u1 = u2 := by
    intro u1 hu1 u2 hu2 heq
    unfold QqSub UqSub at hu1 hu2
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hu1 hu2
    have h1 : u1 < q ^ L := hu1.1.1
    have h2 : u2 < q ^ L := hu2.1.1
    unfold dblQSub at heq
    wlog hle : u1 ≤ u2 generalizing u1 u2
    · exact (this u2 hu2 u1 hu1 heq.symm h2 h1 (by omega)).symm
    have hdvd : q ^ L ∣ 2 * (u2 - u1) := by
      have hd1 := Nat.div_add_mod (2 * u1) (q ^ L)
      have hd2 := Nat.div_add_mod (2 * u2) (q ^ L)
      have hqle : 2 * u1 / q ^ L ≤ 2 * u2 / q ^ L := Nat.div_le_div_right (by omega)
      refine ⟨2 * u2 / q ^ L - 2 * u1 / q ^ L, ?_⟩
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
      omega
    have hdvd' : q ^ L ∣ u2 - u1 := hcop2M.symm.dvd_of_dvd_mul_left hdvd
    rcases Nat.eq_zero_or_pos (u2 - u1) with hz | hpos
    · omega
    · have := Nat.le_of_dvd hpos hdvd'; omega
  have hsurj : ∀ y ∈ QqSub q L, ∃ u ∈ QqSub q L, dblQSub q L u = y := by
    have himg : (QqSub q L).image (dblQSub q L) = QqSub q L := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        exact hmaps u hu
      · rw [Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)]
    intro y hy
    rw [← himg] at hy
    exact Finset.mem_image.mp hy
  exact ⟨hmaps, hinj, hsurj⟩

private lemma oddLiftQSub_props_b37 {q L : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1) (hL : 2 ≤ L) :
    (∀ u ∈ ActQSub q L, ∀ r < q, oddLiftQSub q L u r ∈ QqSub q L) ∧
    (∀ u1 ∈ ActQSub q L, ∀ r1 < q, ∀ u2 ∈ ActQSub q L, ∀ r2 < q,
      oddLiftQSub q L u1 r1 = oddLiftQSub q L u2 r2 → u1 = u2 ∧ r1 = r2) := by
  have hMp_pos : 0 < q ^ (L - 1) := pow_pos (by omega) (L - 1)
  have hpow : q ^ L = q * q ^ (L - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hqdvd_Mp : q ∣ q ^ (L - 1) := by
    have hL1 : L - 1 = (L - 2) + 1 := by omega
    exact ⟨q ^ (L - 2), by rw [hL1, pow_succ']⟩
  have hmem : ∀ u ∈ ActQSub q L, ∀ r < q, oddLiftQSub q L u r ∈ QqSub q L := by
    intro u hu r hr
    unfold ActQSub QqSub UqSub at hu
    unfold QqSub UqSub
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hu
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
    unfold oddLiftQSub
    have hlt_Mp : ((2 * u - 1) / q) % q ^ (L - 1) < q ^ (L - 1) := Nat.mod_lt _ hMp_pos
    have hlt : ((2 * u - 1) / q) % q ^ (L - 1) + r * q ^ (L - 1) < q ^ L := by
      have hrm : r * q ^ (L - 1) ≤ (q - 1) * q ^ (L - 1) := Nat.mul_le_mul_right _ (by omega)
      rw [hpow]
      have : (q - 1) * q ^ (L - 1) + q ^ (L - 1) = q * q ^ (L - 1) := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have hmodq : (((2 * u - 1) / q) % q ^ (L - 1) + r * q ^ (L - 1)) % q = ((2 * u - 1) / q) % q := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp hqdvd_Mp, mul_zero, Nat.zero_mod,
        add_zero, Nat.mod_mod, Nat.mod_mod_of_dvd _ hqdvd_Mp]
    have hin : inQSub q (((2 * u - 1) / q) % q ^ (L - 1) + r * q ^ (L - 1)) := by
      rcases hu.2.2.2 with ⟨k, hk, heq⟩
      exact ⟨k, hk, by rw [hmodq, heq]⟩
    exact ⟨⟨hlt, inQSub_coprime_b37 hq hodd hin⟩, hin⟩
  have hinj : ∀ u1 ∈ ActQSub q L, ∀ r1 < q, ∀ u2 ∈ ActQSub q L, ∀ r2 < q,
      oddLiftQSub q L u1 r1 = oddLiftQSub q L u2 r2 → u1 = u2 ∧ r1 = r2 := by
    intro u1 hu1 r1 hr1 u2 hu2 r2 hr2 heq
    unfold oddLiftQSub at heq
    have hlt1 : ((2 * u1 - 1) / q) % q ^ (L - 1) < q ^ (L - 1) := Nat.mod_lt _ hMp_pos
    have hlt2 : ((2 * u2 - 1) / q) % q ^ (L - 1) < q ^ (L - 1) := Nat.mod_lt _ hMp_pos
    have hw_eq : ((2 * u1 - 1) / q) % q ^ (L - 1) = ((2 * u2 - 1) / q) % q ^ (L - 1) := by
      have h1 := congrArg (fun x => x % q ^ (L - 1)) heq
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1
      exact h1
    have hr_eq : r1 = r2 := by
      have hmul : r1 * q ^ (L - 1) = r2 * q ^ (L - 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right hMp_pos hmul
    unfold ActQSub at hu1 hu2
    have hu1Q : u1 ∈ QqSub q L := (Finset.mem_filter.mp hu1).1
    have hu2Q : u2 ∈ QqSub q L := (Finset.mem_filter.mp hu2).1
    have h2u1 : (2 * u1) % q = 1 := (Finset.mem_filter.mp hu1).2.1
    have h2u2 : (2 * u2) % q = 1 := (Finset.mem_filter.mp hu2).2.1
    have hu1_pos : 1 ≤ u1 := by
      have hne : u1 ≠ 0 := by intro h0; rw [h0] at h2u1; simp at h2u1
      omega
    have hu2_pos : 1 ≤ u2 := by
      have hne : u2 ≠ 0 := by intro h0; rw [h0] at h2u2; simp at h2u2
      omega
    have hdbl_eq : dblQSub q L u1 = dblQSub q L u2 := by
      have h1_pos : 1 ≤ 2 * u1 := by omega
      have h2_pos : 1 ≤ 2 * u2 := by omega
      have hdiv1 : q * ((2 * u1 - 1) / q) = 2 * u1 - 1 := by
        have h := Nat.div_add_mod (2 * u1) q
        have hsub : 2 * u1 - 1 = q * (2 * u1 / q) := by omega
        rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      have hdiv2 : q * ((2 * u2 - 1) / q) = 2 * u2 - 1 := by
        have h := Nat.div_add_mod (2 * u2) q
        have hsub : 2 * u2 - 1 = q * (2 * u2 / q) := by omega
        rw [hsub, Nat.mul_div_cancel_left _ (by omega)]
      have hcongr1 : (2 * u1 - 1) % q ^ L = q * (((2 * u1 - 1) / q) % q ^ (L - 1)) := by
        conv_lhs => rw [← hdiv1, hpow]
        exact Nat.mul_mod_mul_left q ((2 * u1 - 1) / q) (q ^ (L - 1))
      have hcongr2 : (2 * u2 - 1) % q ^ L = q * (((2 * u2 - 1) / q) % q ^ (L - 1)) := by
        conv_lhs => rw [← hdiv2, hpow]
        exact Nat.mul_mod_mul_left q ((2 * u2 - 1) / q) (q ^ (L - 1))
      have hm_eq : (2 * u1 - 1) % q ^ L = (2 * u2 - 1) % q ^ L := by
        rw [hcongr1, hcongr2, hw_eq]
      unfold dblQSub
      have h1' : 2 * u1 = (2 * u1 - 1) + 1 := by omega
      have h2' : 2 * u2 = (2 * u2 - 1) + 1 := by omega
      rw [h1', h2', Nat.add_mod, hm_eq, ← Nat.add_mod]
    have hu_eq := (dblQSub_bij_on_QqSub_b37 hq hodd (by omega)).2.1 u1 hu1Q u2 hu2Q hdbl_eq
    exact ⟨hu_eq, hr_eq⟩
  exact ⟨hmem, hinj⟩

private lemma am_gm_finset_range_b37 {q : ℕ} (hq : 1 ≤ q) {f : ℕ → ℝ}
    (hf : ∀ r < q, 0 ≤ f r) :
    (∏ r ∈ Finset.range q, f r) ^ ((1 : ℝ) / (q : ℝ)) ≤
      (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, f r := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_nn : 0 ≤ ∑ r ∈ Finset.range q, f r :=
    Finset.sum_nonneg (fun r hr => hf r (Finset.mem_range.mp hr))
  by_cases hex0 : ∃ r < q, f r = 0
  · obtain ⟨r0, hr0, hfr0⟩ := hex0
    have hprod0 : ∏ r ∈ Finset.range q, f r = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hr0) hfr0
    rw [hprod0, Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) hS_nn
  · have hpos : ∀ r ∈ Finset.range q, 0 < f r := by
      intro r hr
      have hlt : r < q := Finset.mem_range.mp hr
      have hnn := hf r hlt
      have hne : f r ≠ 0 := fun h0 => hex0 ⟨r, hlt, h0⟩
      exact lt_of_le_of_ne hnn hne.symm
    have hA_pos : 0 < (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, f r := by
      have hsum_pos : 0 < ∑ r ∈ Finset.range q, f r :=
        Finset.sum_pos hpos ⟨0, Finset.mem_range.mpr (by omega)⟩
      exact mul_pos (by positivity) hsum_pos
    set A : ℝ := (1 / (q : ℝ)) * ∑ r ∈ Finset.range q, f r
    have hP_pos : 0 < ∏ r ∈ Finset.range q, f r := Finset.prod_pos hpos
    have hlog_sum : ∑ r ∈ Finset.range q, Real.log (f r / A) ≤ 0 := by
      calc ∑ r ∈ Finset.range q, Real.log (f r / A)
          ≤ ∑ r ∈ Finset.range q, (f r / A - 1) := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            exact Real.log_le_sub_one_of_pos (div_pos (hpos r hr) hA_pos)
        _ = (∑ r ∈ Finset.range q, f r) / A - (q : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one]
        _ = 0 := by
            dsimp only [A]
            have hS_ne : ∑ r ∈ Finset.range q, f r ≠ 0 := by
              have := Finset.sum_pos hpos ⟨0, Finset.mem_range.mpr (by omega)⟩
              exact ne_of_gt this
            have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR
            field_simp [hq_ne, hS_ne]; ring
    have hlog_prod : Real.log ((∏ r ∈ Finset.range q, f r) / A ^ q) ≤ 0 := by
      have hrew : (∏ r ∈ Finset.range q, f r) / A ^ q = ∏ r ∈ Finset.range q, (f r / A) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
      rw [hrew, Real.log_prod (fun r hr => ne_of_gt (div_pos (hpos r hr) hA_pos))]
      exact hlog_sum
    have hdiv_le : (∏ r ∈ Finset.range q, f r) / A ^ q ≤ 1 := by
      have h1 := Real.exp_le_exp.mpr hlog_prod
      rw [Real.exp_log (div_pos hP_pos (pow_pos hA_pos q)), Real.exp_zero] at h1
      exact h1
    have hP_le : ∏ r ∈ Finset.range q, f r ≤ A ^ q := (div_le_one (pow_pos hA_pos q)).mp hdiv_le
    have hrpow := Real.rpow_le_rpow (le_of_lt hP_pos) hP_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ))
    have hAr : (A ^ q) ^ ((1 : ℝ) / (q : ℝ)) = A := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hA_pos)]
      have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR
      have hexp : (q : ℝ) * ((1 : ℝ) / (q : ℝ)) = 1 := by field_simp [hq_ne]
      rw [hexp, Real.rpow_one]
    rw [hAr] at hrpow
    exact hrpow

/-- **Exact `3`-Line Universal Mean-Field Ceiling Sum Bound (`[MY3B]`, `∀` odd `q ≥ 3, L ≥ 2`)**:
for every nonneg `v` supported on `QqSub q L`, summing `bellmanOpQSub` over `QqSub q L` obeys
`∑_{u ∈ QqSub q L} bellmanOpQSub q L γ v u ≤ LambdaQSub q γ * ∑_{u ∈ QqSub q L} v u`! -/
private lemma universal_mean_field_ceiling_sum_b37 {q L : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1)
    (hL : 2 ≤ L) (γ : ℝ) {v : ℕ → ℝ} (hv_nn : ∀ u ∈ QqSub q L, 0 ≤ v u)
    (hv_supp : ∀ u, u ∉ QqSub q L → v u = 0) :
    ∑ u ∈ QqSub q L, bellmanOpQSub q L γ v u ≤ LambdaQSub q γ * ∑ u ∈ QqSub q L, v u := by
  have hbij := dblQSub_bij_on_QqSub_b37 (L := L) hq hodd (by omega)
  have hoddP := oddLiftQSub_props_b37 hq hodd hL
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_dbl : ∑ u ∈ QqSub q L, v (dblQSub q L u) = ∑ u ∈ QqSub q L, v u := by
    refine Finset.sum_nbij (dblQSub q L) ?_ ?_ ?_ (fun _ _ => rfl)
    · exact fun u hu => hbij.1 u hu
    · exact fun a ha b hb h => hbij.2.1 a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) h
    · intro y hy
      obtain ⟨u, hu, rfl⟩ := hbij.2.2 y (Finset.mem_coe.mp hy)
      exact ⟨u, Finset.mem_coe.mpr hu, rfl⟩
  have hv_all_nn : ∀ x : ℕ, 0 ≤ v x := fun x => by
    by_cases hx : x ∈ QqSub q L
    · exact hv_nn x hx
    · rw [hv_supp x hx]
  -- Bound the active branch sum over `QqSub q L` by `(1 / q) * ∑_{w ∈ QqSub q L} v w`
  have hbranch_le :
      ∑ u ∈ QqSub q L,
        (if (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 then
          ((q : ℝ) / 2) ^ γ * (∏ r ∈ Finset.range q, v (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ))
        else 0) ≤
      (((q : ℝ) / 2) ^ γ / (q : ℝ)) * ∑ w ∈ QqSub q L, v w := by
    have hstep1 :
        ∑ u ∈ QqSub q L,
          (if (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 then
            ((q : ℝ) / 2) ^ γ * (∏ r ∈ Finset.range q, v (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ))
          else 0) =
        ∑ u ∈ ActQSub q L,
          ((q : ℝ) / 2) ^ γ * (∏ r ∈ Finset.range q, v (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ)) := by
      have hsub : ActQSub q L ⊆ QqSub q L := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl (fun u hu => ?_)
        have hcond : (2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0 := by
          unfold ActQSub at hu; exact ⟨(Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).2.2.1⟩
        split_ifs; rfl
      · intro u hu hnotAct
        split_ifs with hif
        · have hnotQ : ¬ inQSub q ((2 * u - 1) / q) := by
            intro hin
            exact hnotAct (Finset.mem_filter.mpr ⟨hu, hif.1, hif.2, hin⟩)
          have hlift0 : v (oddLiftQSub q L u 0) = 0 := by
            apply hv_supp
            intro hmem
            unfold QqSub at hmem
            have hin := (Finset.mem_filter.mp hmem).2
            unfold oddLiftQSub at hin
            have hqdvd : q ∣ q ^ (L - 1) := by
              have hL1 : L - 1 = (L - 2) + 1 := by omega
              exact ⟨q ^ (L - 2), by rw [hL1, pow_succ']⟩
            have hmod : (((2 * u - 1) / q) % q ^ (L - 1) + 0 * q ^ (L - 1)) % q =
                ((2 * u - 1) / q) % q := by
              simp only [zero_mul, add_zero]
              exact Nat.mod_mod_of_dvd _ hqdvd
            rcases hin with ⟨k, hk, heq⟩
            rw [hmod] at heq
            exact hnotQ ⟨k, hk, heq⟩
          have hprod0 : ∏ r ∈ Finset.range q, v (oddLiftQSub q L u r) = 0 :=
            Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) hlift0
          rw [hprod0, Real.zero_rpow (by positivity), mul_zero]
        · rfl
    rw [hstep1, ← Finset.mul_sum]
    have hcoeff_nn : 0 ≤ ((q : ℝ) / 2) ^ γ := le_of_lt (Real.rpow_pos_of_pos (by positivity) γ)
    have hsum_amgm :
        ∑ u ∈ ActQSub q L, (∏ r ∈ Finset.range q, v (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ)) ≤
          (1 / (q : ℝ)) * ∑ w ∈ QqSub q L, v w := by
      calc ∑ u ∈ ActQSub q L, (∏ r ∈ Finset.range q, v (oddLiftQSub q L u r)) ^ ((1 : ℝ) / (q : ℝ))
          ≤ ∑ u ∈ ActQSub q L, ((1 / (q : ℝ)) * ∑ r ∈ Finset.range q, v (oddLiftQSub q L u r)) := by
            refine Finset.sum_le_sum (fun u _ => am_gm_finset_range_b37 (by omega) (fun r _ => hv_all_nn _))
        _ = (1 / (q : ℝ)) * ∑ u ∈ ActQSub q L, ∑ r ∈ Finset.range q, v (oddLiftQSub q L u r) := by
            rw [← Finset.mul_sum]
        _ = (1 / (q : ℝ)) * ∑ p ∈ (ActQSub q L) ×ˢ Finset.range q, v (oddLiftQSub q L p.1 p.2) := by
            rw [Finset.sum_product]
        _ ≤ (1 / (q : ℝ)) * ∑ w ∈ QqSub q L, v w := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hinj_on : Set.InjOn (fun p : ℕ × ℕ => oddLiftQSub q L p.1 p.2)
                ↑((ActQSub q L) ×ˢ Finset.range q) := by
              intro p1 hp1 p2 hp2 heq
              rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp1 hp2
              have ⟨hu, hr⟩ := hoddP.2 p1.1 hp1.1 p1.2 hp1.2 p2.1 hp2.1 p2.2 hp2.2 heq
              exact Prod.ext hu hr
            rw [← Finset.sum_image hinj_on]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w hw _ => hv_nn w hw)
            intro w hw
            rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
            rw [Finset.mem_product, Finset.mem_range] at hp
            exact hoddP.1 p.1 hp.1 p.2 hp.2
    -- Actually rewrite the image step cleanly right below!
    have : ((q : ℝ) / 2) ^ γ * ((1 / (q : ℝ)) * ∑ w ∈ QqSub q L, v w) =
        (((q : ℝ) / 2) ^ γ / (q : ℝ)) * ∑ w ∈ QqSub q L, v w := by ring
    rw [← this]
    exact mul_le_mul_of_nonneg_left hsum_amgm hcoeff_nn
  -- Combine both sums
  unfold bellmanOpQSub LambdaQSub
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dbl, add_mul]
  linarith only [hbranch_le]

/-- Subspace Compression Principle: any nonneg `v` supported on `QqSub q L` has `bellmanOpQSub = 0`
outside `QqSub q L`, so a super-eigenvalue on `QqSub q L` extends zero-loss to ALL of `UqSub q L`! -/
private lemma subspace_compression_support_b37 {q L : ℕ} (hq : 3 ≤ q) (hodd : q % 2 = 1)
    (hL : 2 ≤ L) (γ lam : ℝ) {v : ℕ → ℝ}
    (hv_supp : ∀ u, u ∉ QqSub q L → v u = 0)
    (hv_sub : ∀ u ∈ QqSub q L, lam * v u ≤ bellmanOpQSub q L γ v u) :
    (∀ u ∈ UqSub q L, u ∉ QqSub q L → bellmanOpQSub q L γ v u = 0) ∧
    (∀ u ∈ UqSub q L, lam * v u ≤ bellmanOpQSub q L γ v u) := by
  have hout : ∀ u ∈ UqSub q L, u ∉ QqSub q L → bellmanOpQSub q L γ v u = 0 := by
    intro u hu hnotQ
    have hnot_in : ¬ inQSub q u := fun hin => hnotQ (Finset.mem_filter.mpr ⟨hu, hin⟩)
    have hdbl_not : dblQSub q L u ∉ QqSub q L := by
      intro hmem
      exact hnot_in ((dblQSub_inQSub_iff_b37 hq hodd (by omega)).mp (Finset.mem_filter.mp hmem).2)
    have hnot_act : ¬ ((2 * u) % q = 1 ∧ (2 * u - 1) % q ^ 2 ≠ 0) := by
      rintro ⟨h2u, _⟩
      exact hnot_in (inQSub_of_two_mul_mod_one_b37 hq hodd h2u)
    unfold bellmanOpQSub
    rw [hv_supp _ hdbl_not, mul_zero, zero_add]
    split_ifs; rfl
  refine ⟨hout, ?_⟩
  intro u hu
  by_cases hQ : u ∈ QqSub q L
  · exact hv_sub u hQ
  · rw [hv_supp u hQ, mul_zero, hout u hu hQ]

-- Elementary convexity of `x ↦ c^x` (`c > 0`) and `LambdaQSub q` from `Real.log_le_sub_one_of_pos`!
private lemma rpow_convex_b37 {c : ℝ} (hc : 0 < c) {x1 x2 t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    c ^ (t * x1 + (1 - t) * x2) ≤ t * c ^ x1 + (1 - t) * c ^ x2 := by
  have h1_pos : 0 < c ^ x1 := Real.rpow_pos_of_pos hc x1
  have h2_pos : 0 < c ^ x2 := Real.rpow_pos_of_pos hc x2
  have hM_pos : 0 < t * c ^ x1 + (1 - t) * c ^ x2 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simpa using h2_pos
    · have : 0 < t * c ^ x1 := mul_pos ht_pos h1_pos
      have : 0 ≤ (1 - t) * c ^ x2 := mul_nonneg (by linarith only [ht1]) (le_of_lt h2_pos)
      linarith
  set M : ℝ := t * c ^ x1 + (1 - t) * c ^ x2
  have hlog : Real.log (c ^ (t * x1 + (1 - t) * x2) / M) ≤ 0 := by
    have hsplit : c ^ (t * x1 + (1 - t) * x2) / M =
        (c ^ x1 / M) ^ t * (c ^ x2 / M) ^ (1 - t) := by
      rw [Real.rpow_add hc, Real.div_rpow (le_of_lt h1_pos) (le_of_lt hM_pos),
        Real.div_rpow (le_of_lt h2_pos) (le_of_lt hM_pos),
        ← Real.rpow_mul (le_of_lt hc), ← Real.rpow_mul (le_of_lt hc),
        mul_comm x1 t, mul_comm x2 (1 - t)]
      rw [div_mul_div_comm, ← Real.rpow_add hM_pos]
      have ht_sum : t + (1 - t) = 1 := by ring
      rw [ht_sum, Real.rpow_one]
    rw [hsplit, Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (div_pos h1_pos hM_pos) t))
        (ne_of_gt (Real.rpow_pos_of_pos (div_pos h2_pos hM_pos) (1 - t))),
      Real.log_rpow (div_pos h1_pos hM_pos), Real.log_rpow (div_pos h2_pos hM_pos)]
    have hl1 := Real.log_le_sub_one_of_pos (div_pos h1_pos hM_pos)
    have hl2 := Real.log_le_sub_one_of_pos (div_pos h2_pos hM_pos)
    have hsum : t * (c ^ x1 / M - 1) + (1 - t) * (c ^ x2 / M - 1) = 0 := by
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      have : t * (c ^ x1 / M - 1) + (1 - t) * (c ^ x2 / M - 1) =
          (t * c ^ x1 + (1 - t) * c ^ x2) / M - 1 := by field_simp [hM_ne]; ring
      rw [this]; dsimp only [M]; rw [div_self hM_ne, sub_self]
    have hmul1 := mul_le_mul_of_nonneg_left hl1 ht0
    have hmul2 := mul_le_mul_of_nonneg_left hl2 (sub_nonneg.mpr ht1 : 0 ≤ 1 - t)
    linarith only [hmul1, hmul2, hsum]
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos (Real.rpow_pos_of_pos hc _) hM_pos), Real.exp_zero] at hexp
  exact (div_le_one hM_pos).mp hexp

private lemma lambdaQSub_convex_b37 {q : ℕ} (hq : 3 ≤ q) {x1 x2 t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    LambdaQSub q (t * x1 + (1 - t) * x2) ≤ t * LambdaQSub q x1 + (1 - t) * LambdaQSub q x2 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold LambdaQSub
  have h1 : (2 : ℝ) ^ (-(t * x1 + (1 - t) * x2)) ≤
      t * (2 : ℝ) ^ (-x1) + (1 - t) * (2 : ℝ) ^ (-x2) := by
    have hneg : -(t * x1 + (1 - t) * x2) = t * (-x1) + (1 - t) * (-x2) := by ring
    rw [hneg]
    exact rpow_convex_b37 (by norm_num : (0 : ℝ) < 2) ht0 ht1
  have h2 := rpow_convex_b37 (x1 := x1) (x2 := x2) (div_pos hqR (by norm_num : (0 : ℝ) < 2)) ht0 ht1
  have h2d := div_le_div_of_nonneg_right h2 (le_of_lt hqR)
  have hrew : (t * ((q : ℝ) / 2) ^ x1 + (1 - t) * ((q : ℝ) / 2) ^ x2) / (q : ℝ) =
      t * (((q : ℝ) / 2) ^ x1 / (q : ℝ)) + (1 - t) * (((q : ℝ) / 2) ^ x2 / (q : ℝ)) := by ring
  rw [hrew] at h2d
  linarith only [h1, h2d]

private lemma lambdaQSub_one_eq_one_b37 {q : ℕ} (hq : 1 ≤ q) : LambdaQSub q 1 = 1 := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold LambdaQSub
  rw [Real.rpow_neg_one, Real.rpow_one]
  field_simp [hq_ne]; ring

private lemma lambdaQSub_3_two_eq_one_b37 : LambdaQSub 3 2 = 1 := by
  unfold LambdaQSub
  have h1 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]; norm_num
  have h2 : ((3 : ℝ) / 2) ^ (2 : ℝ) = 9 / 4 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, h1, h2]; norm_num

private lemma lambdaQSub_lt_one_of_chk_b37 {q uNum vNum S p r : ℕ}
    (hq : 3 ≤ q) (hS : 0 < S) (hr : 0 < r) (hsum : uNum + vNum < S)
    (hA : chkCeilA_b37 uNum S p r = true) (hB : chkCeilB_b37 q vNum S p r = true) :
    LambdaQSub q ((p : ℝ) / (r : ℝ)) < 1 := by
  unfold LambdaQSub
  have h1 := two_neg_rpow_le_nat_div_b37 hS hr hA
  have h2 := div_rpow_div_le_nat_div_b37 (by omega) hS hr hB
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  have hlt : ((uNum : ℝ) + (vNum : ℝ)) / (S : ℝ) < 1 := by
    rw [div_lt_one hSR]; exact_mod_cast hsum
  have hadd : (uNum : ℝ) / (S : ℝ) + (vNum : ℝ) / (S : ℝ) = ((uNum : ℝ) + (vNum : ℝ)) / (S : ℝ) := by ring
  linarith only [h1, h2, hlt, hadd]

private lemma lambdaQSub_lt_one_on_Ico_b37 {q : ℕ} (hq : 3 ≤ q) {γ0 : ℝ}
    (hγ0_lt1 : γ0 < 1) (hlam0 : LambdaQSub q γ0 < 1) :
    ∀ γ : ℝ, γ0 ≤ γ → γ < 1 → LambdaQSub q γ < 1 := by
  intro γ hlo hhi
  set t : ℝ := (1 - γ) / (1 - γ0)
  have hden : 0 < 1 - γ0 := by linarith only [hγ0_lt1]
  have ht_pos : 0 < t := div_pos (by linarith only [hhi]) hden
  have ht_le1 : t ≤ 1 := (div_le_one hden).mpr (by linarith only [hlo])
  have hcomb : γ = t * γ0 + (1 - t) * 1 := by
    dsimp only [t]; field_simp [ne_of_gt hden]; ring
  rw [hcomb]
  have hconv := lambdaQSub_convex_b37 (x1 := γ0) (x2 := 1) hq (le_of_lt ht_pos) ht_le1
  rw [lambdaQSub_one_eq_one_b37 (by omega)] at hconv
  have hlt : t * LambdaQSub q γ0 + (1 - t) * 1 < 1 := by
    have : t * LambdaQSub q γ0 < t * 1 := mul_lt_mul_of_pos_left hlam0 ht_pos
    linarith only [this]
  linarith only [hconv, hlt]

private lemma ceilA_3_b37 : chkCeilA_b37 3536 10000 3 2 = true := rfl
private lemma ceilB_3_b37 : chkCeilB_b37 3 6124 10000 3 2 = true := rfl
private lemma ceilA_5_b37 : chkCeilA_b37 63640 100000 163 250 = true := rfl
private lemma ceilB_5_b37 : chkCeilB_b37 5 36349 100000 163 250 = true := rfl
private lemma ceilA_7_b37 : chkCeilA_b37 7712 10000 3 8 = true := rfl
private lemma ceilB_7_b37 : chkCeilB_b37 7 2286 10000 3 8 = true := rfl
private lemma ceilA_9_b37 : chkCeilA_b37 8351 10000 13 50 = true := rfl
private lemma ceilB_9_b37 : chkCeilB_b37 9 1643 10000 13 50 = true := rfl
private lemma ceilA_11_b37 : chkCeilA_b37 87297 100000 49 250 = true := rfl
private lemma ceilB_11_b37 : chkCeilB_b37 11 12698 100000 49 250 = true := rfl
private lemma ceilA_13_b37 : chkCeilA_b37 8951 10000 4 25 = true := rfl
private lemma ceilB_13_b37 : chkCeilB_b37 13 1038 10000 4 25 = true := rfl

private lemma lambdaQSub_3_lt_one_on_Ioo_b37 : ∀ γ : ℝ, 1 < γ → γ < 2 → LambdaQSub 3 γ < 1 := by
  have hmid : LambdaQSub 3 ((3 : ℝ) / 2) < 1 := by
    simpa using lambdaQSub_lt_one_of_chk_b37 (q := 3) (by decide) (by decide) (by decide)
      (by decide) ceilA_3_b37 ceilB_3_b37
  intro γ h1 h2
  by_cases hle : γ ≤ 3 / 2
  · set t : ℝ := (γ - 1) / ((3 : ℝ) / 2 - 1)
    have ht_pos : 0 < t := div_pos (by linarith only [h1]) (by norm_num)
    have ht_le1 : t ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith only [hle])
    have hcomb : γ = t * ((3 : ℝ) / 2) + (1 - t) * 1 := by dsimp only [t]; ring
    rw [hcomb]
    have hconv := lambdaQSub_convex_b37 (x1 := (3 : ℝ) / 2) (x2 := 1) (q := 3) (by decide) (le_of_lt ht_pos) ht_le1
    rw [lambdaQSub_one_eq_one_b37 (by decide)] at hconv
    have hlt : t * LambdaQSub 3 ((3 : ℝ) / 2) < t * 1 := mul_lt_mul_of_pos_left hmid ht_pos
    linarith only [hconv, hlt]
  · set t : ℝ := (2 - γ) / (2 - (3 : ℝ) / 2)
    have ht_pos : 0 < t := div_pos (by linarith only [h2]) (by norm_num)
    have ht_le1 : t ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith only [hle])
    have hcomb : γ = t * ((3 : ℝ) / 2) + (1 - t) * 2 := by dsimp only [t]; ring
    rw [hcomb]
    have hconv := lambdaQSub_convex_b37 (x1 := (3 : ℝ) / 2) (x2 := 2) (q := 3) (by decide) (le_of_lt ht_pos) ht_le1
    rw [lambdaQSub_3_two_eq_one_b37] at hconv
    have hlt : t * LambdaQSub 3 ((3 : ℝ) / 2) < t * 1 := mul_lt_mul_of_pos_left hmid ht_pos
    linarith only [hconv, hlt]

-- Elementary `log 2` bounds (`138 / 201 < log 2 < 139 / 200`) from `201^138 < 2*200^138` & `2*200^139 < 201^139`
private lemma log_two_bounds_b37 : (138 : ℝ) / 201 < Real.log 2 ∧ Real.log 2 < (139 : ℝ) / 200 := by
  have h1_nat : 201 ^ 138 < 2 * 200 ^ 138 := by decide
  have h2_nat : 2 * 200 ^ 139 < 201 ^ 139 := by decide
  have h1R : ((201 : ℝ) / 200) ^ (138 : ℕ) < 2 := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast h1_nat
  have h2R : (2 : ℝ) < ((201 : ℝ) / 200) ^ (139 : ℕ) := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast h2_nat
  have hlog_lo : (1 : ℝ) / 201 ≤ Real.log ((201 : ℝ) / 200) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 200 / 201)
    rw [show (200 : ℝ) / 201 = ((201 : ℝ) / 200)⁻¹ by norm_num, Real.log_inv] at h
    linarith only [h]
  have hlog_hi : Real.log ((201 : ℝ) / 200) ≤ (1 : ℝ) / 200 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 201 / 200)
    linarith only [h]
  have hlt1 : 138 * Real.log ((201 : ℝ) / 200) < Real.log 2 := by
    have := Real.log_lt_log (by positivity) h1R
    rwa [Real.log_pow] at this
  have hlt2 : Real.log 2 < 139 * Real.log ((201 : ℝ) / 200) := by
    have := Real.log_lt_log (by norm_num) h2R
    rwa [Real.log_pow] at this
  constructor <;> linarith only [hlt1, hlt2, hlog_lo, hlog_hi]

/-- Exact `2`-line closed-form identity `LambdaQSub q (gammaL2QSub q) = ((q + 1) / (q - 1)) * 2 ^ (-gammaL2QSub q)`. -/
private lemma lambdaQSub_at_gammaL2QSub_b37 {q : ℕ} (hq : 3 ≤ q) :
    LambdaQSub q (gammaL2QSub q) = (((q : ℝ) + 1) / ((q : ℝ) - 1)) * (2 : ℝ) ^ (-gammaL2QSub q) := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hqR]
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hqR])
  set g : ℝ := gammaL2QSub q
  have hqg : (q : ℝ) ^ g / (q : ℝ) = 2 / ((q : ℝ) - 1) := by
    have hpow : (q : ℝ) ^ g = (q : ℝ) / (((q : ℝ) - 1) / 2) := by
      dsimp only [g, gammaL2QSub]
      rw [Real.rpow_sub hq_pos, Real.rpow_one, Real.rpow_def_of_pos hq_pos]
      have hmul : Real.log (q : ℝ) * (Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)) =
          Real.log (((q : ℝ) - 1) / 2) := by field_simp [ne_of_gt hlogq_pos]
      rw [hmul, Real.exp_log (div_pos hqm1_pos (by norm_num))]
    rw [hpow]
    field_simp [ne_of_gt hq_pos, ne_of_gt hqm1_pos]
  unfold LambdaQSub
  rw [Real.div_rpow (le_of_lt hq_pos) (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hrew : ((q : ℝ) ^ g / (2 : ℝ) ^ g) / (q : ℝ) = ((q : ℝ) ^ g / (q : ℝ)) * ((2 : ℝ) ^ g)⁻¹ := by
    ring
  rw [hrew, hqg]
  have hqm1_ne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hqm1_pos
  have hsum : 1 + 2 / ((q : ℝ) - 1) = ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
    field_simp [hqm1_ne]; ring
  calc ((2 : ℝ) ^ g)⁻¹ + 2 / ((q : ℝ) - 1) * ((2 : ℝ) ^ g)⁻¹
      = (1 + 2 / ((q : ℝ) - 1)) * ((2 : ℝ) ^ g)⁻¹ := by ring
    _ = (((q : ℝ) + 1) / ((q : ℝ) - 1)) * ((2 : ℝ) ^ g)⁻¹ := by rw [hsum]

/-- **Exact All-`q` Unique `q = 5` Super-`L²` Trichotomy (`[MZ3A]`, `∀ q ≥ 3` to `∞`!)**:
- `q = 3`: `gammaL2QSub 3 = 1` and `LambdaQSub 3 (gammaL2QSub 3) = 1` (critical degeneracy);
- `q = 5`: `1 < LambdaQSub 5 (gammaL2QSub 5)` (UNIQUE odd `q ≥ 3` with strict super-`L²` window!);
- `∀ q ≥ 7`: `LambdaQSub q (gammaL2QSub q) < 1` (strictly sub-`L²` forever!). -/
private lemma unique_q5_super_l2_trichotomy_b37 :
    (gammaL2QSub 3 = 1 ∧ LambdaQSub 3 (gammaL2QSub 3) = 1) ∧
    (1 < LambdaQSub 5 (gammaL2QSub 5)) ∧
    (∀ q : ℕ, 7 ≤ q → LambdaQSub q (gammaL2QSub q) < 1) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ⟨hlog2_lo, hlog2_hi⟩ := log_two_bounds_b37
  -- Part 1: q = 3
  have hq3 : gammaL2QSub 3 = 1 ∧ LambdaQSub 3 (gammaL2QSub 3) = 1 := by
    have hg3 : gammaL2QSub 3 = 1 := by
      unfold gammaL2QSub
      rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, show ((3 : ℝ) - 1) / 2 = 1 by norm_num,
        Real.log_one, zero_div, sub_zero]
    exact ⟨hg3, by rw [hg3]; exact lambdaQSub_one_eq_one_b37 (by decide)⟩
  -- Part 2: q = 5 (`1 < LambdaQSub 5 (gammaL2QSub 5)`)
  have hq5 : 1 < LambdaQSub 5 (gammaL2QSub 5) := by
    rw [lambdaQSub_at_gammaL2QSub_b37 (by decide)]
    rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, show ((5 : ℝ) + 1) / ((5 : ℝ) - 1) = (3 : ℝ) / 2 by norm_num]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
      one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)]
    -- Need `2 ^ (gammaL2QSub 5) < 3 / 2`, i.e., `gammaL2QSub 5 * log 2 < log (3 / 2)`,
    -- equivalently `log(4 / 3) * log 5 < (log 2)^2`!
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hlog5_lt : Real.log 5 < (7 : ℝ) / 3 * Real.log 2 := by
      have h5 : ((5 : ℝ) ^ (3 : ℕ)) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
      have h := Real.log_lt_log (by positivity) h5
      rw [Real.log_pow, Real.log_pow] at h
      push_cast at h; linarith only [h]
    have hlog43_le : Real.log ((4 : ℝ) / 3) ≤ (Real.log 2 + (5 : ℝ) / 27) / 3 := by
      have hcube : ((4 : ℝ) / 3) ^ (3 : ℕ) = 2 * ((32 : ℝ) / 27) := by norm_num
      have h3 : 3 * Real.log ((4 : ℝ) / 3) = Real.log 2 + Real.log ((32 : ℝ) / 27) := by
        have := congrArg Real.log hcube
        rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at this
        push_cast at this; exact this
      have h32 : Real.log ((32 : ℝ) / 27) ≤ (5 : ℝ) / 27 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 27)
        linarith only [this]
      linarith only [h3, h32]
    have hprod : Real.log ((4 : ℝ) / 3) * Real.log 5 < Real.log 2 * Real.log 2 := by
      have h43_nn : 0 ≤ Real.log ((4 : ℝ) / 3) := Real.log_nonneg (by norm_num)
      have hstep1 : Real.log ((4 : ℝ) / 3) * Real.log 5 ≤
          ((Real.log 2 + (5 : ℝ) / 27) / 3) * ((7 : ℝ) / 3 * Real.log 2) :=
        mul_le_mul hlog43_le (le_of_lt hlog5_lt) (le_of_lt hlog5_pos) (by linarith only [hlog2_pos])
      have hstep2 : ((Real.log 2 + (5 : ℝ) / 27) / 3) * ((7 : ℝ) / 3 * Real.log 2) <
          Real.log 2 * Real.log 2 := by
        have h35 : (35 : ℝ) / 54 < Real.log 2 := by linarith only [hlog2_lo]
        nlinarith only [h35, hlog2_pos]
      linarith only [hstep1, hstep2]
    have hlog_ineq : gammaL2QSub 5 * Real.log 2 < Real.log ((3 : ℝ) / 2) := by
      unfold gammaL2QSub
      rw [show ((5 : ℕ) : ℝ) = 5 by norm_num, show ((5 : ℝ) - 1) / 2 = 2 by norm_num]
      have h43 : Real.log ((4 : ℝ) / 3) = Real.log 2 - Real.log ((3 : ℝ) / 2) := by
        rw [show (4 : ℝ) / 3 = 2 / ((3 : ℝ) / 2) by norm_num,
          Real.log_div (by norm_num) (by norm_num)]
      have hmul : (1 - Real.log 2 / Real.log 5) * Real.log 2 * Real.log 5 =
          Real.log 2 * Real.log 5 - Real.log 2 * Real.log 2 := by
        field_simp [ne_of_gt hlog5_pos]
      have hlt_mul : (1 - Real.log 2 / Real.log 5) * Real.log 2 * Real.log 5 <
          Real.log ((3 : ℝ) / 2) * Real.log 5 := by
        rw [hmul]; rw [h43] at hprod; linarith only [hprod]
      exact lt_of_mul_lt_mul_right hlt_mul (le_of_lt hlog5_pos)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have := Real.exp_lt_exp.mpr hlog_ineq
    rwa [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at this
  -- Helper reducing `LambdaQSub q (gammaL2QSub q) < 1` to `log q * log((q+1)/(q-1)) < log 2 * log(2q/(q-1))`
  have hred : ∀ q : ℕ, 3 ≤ q →
      Real.log (q : ℝ) * Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) <
        Real.log 2 * Real.log ((2 * (q : ℝ)) / ((q : ℝ) - 1)) →
      LambdaQSub q (gammaL2QSub q) < 1 := by
    intro q hq hlog_cmp
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hqR]
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hqR]
    have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hqR])
    rw [lambdaQSub_at_gammaL2QSub_b37 hq, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos (by norm_num) _)]
    have hlog_lhs : Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) < gammaL2QSub q * Real.log 2 := by
      unfold gammaL2QSub
      have h2q : Real.log (2 * (q : ℝ) / ((q : ℝ) - 1)) =
          Real.log (q : ℝ) - Real.log (((q : ℝ) - 1) / 2) := by
        rw [show 2 * (q : ℝ) / ((q : ℝ) - 1) = (q : ℝ) / (((q : ℝ) - 1) / 2) by
          field_simp [ne_of_gt hqm1_pos]]
        rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt (div_pos hqm1_pos (by norm_num)))]
      rw [h2q] at hlog_cmp
      have hmul : (1 - Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)) * Real.log 2 * Real.log (q : ℝ) =
          Real.log 2 * (Real.log (q : ℝ) - Real.log (((q : ℝ) - 1) / 2)) := by
        field_simp [ne_of_gt hlogq_pos]
      have hlt_m : Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) * Real.log (q : ℝ) <
          (1 - Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)) * Real.log 2 * Real.log (q : ℝ) := by
        rw [hmul]; linarith only [hlog_cmp]
      exact lt_of_mul_lt_mul_right hlt_m (le_of_lt hlogq_pos)
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have := Real.exp_lt_exp.mpr hlog_lhs
    rwa [Real.exp_log (div_pos (by linarith only [hqR]) hqm1_pos)] at this
  -- Part 3: ALL `q ≥ 7`
  have hq7plus : ∀ q : ℕ, 7 ≤ q → LambdaQSub q (gammaL2QSub q) < 1 := by
    intro q hq
    have hlog3_lo : (19 : ℝ) / 12 * Real.log 2 < Real.log 3 := by
      have h : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
      have hl := Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
    have hlog3_hi : Real.log 3 < (8 : ℝ) / 5 * Real.log 2 := by
      have h : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have hl := Real.log_lt_log (by positivity) h
      rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
    by_cases h7 : q = 7
    · subst h7
      apply hred 7 (by decide)
      have hlog7_lo : (14 : ℝ) / 5 * Real.log 2 < Real.log 7 := by
        have h : (2 : ℝ) ^ (14 : ℕ) < (7 : ℝ) ^ (5 : ℕ) := by norm_num
        have hl := Real.log_lt_log (by positivity) h
        rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
      have hlog7_hi : Real.log 7 < (17 : ℝ) / 6 * Real.log 2 := by
        have h : (7 : ℝ) ^ (6 : ℕ) < (2 : ℝ) ^ (17 : ℕ) := by norm_num
        have hl := Real.log_lt_log (by positivity) h
        rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
      rw [show ((7 : ℕ) : ℝ) = 7 by norm_num,
        show ((7 : ℝ) + 1) / ((7 : ℝ) - 1) = (4 : ℝ) / 3 by norm_num,
        show 2 * (7 : ℝ) / ((7 : ℝ) - 1) = (7 : ℝ) / 3 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      have hlog7_pos : 0 < Real.log 7 := Real.log_pos (by norm_num)
      have h43_pos : 0 < 2 * Real.log 2 - Real.log 3 := by linarith only [hlog3_hi, hlog2_pos]
      have h1 : Real.log 7 * (2 * Real.log 2 - Real.log 3) <
          ((17 : ℝ) / 6 * Real.log 2) * ((5 : ℝ) / 12 * Real.log 2) := by
        have hsub : 2 * Real.log 2 - Real.log 3 < (5 : ℝ) / 12 * Real.log 2 := by linarith only [hlog3_lo]
        exact mul_lt_mul hlog7_hi (le_of_lt hsub) h43_pos (by positivity)
      have h2 : (6 : ℝ) / 5 * Real.log 2 * Real.log 2 < Real.log 2 * (Real.log 7 - Real.log 3) := by
        have hsub : (6 : ℝ) / 5 * Real.log 2 < Real.log 7 - Real.log 3 := by linarith only [hlog7_lo, hlog3_hi]
        nlinarith only [hsub, hlog2_pos]
      nlinarith only [h1, h2, hlog2_pos]
    · by_cases h8 : q = 8
      · subst h8
        apply hred 8 (by decide)
        rw [show ((8 : ℕ) : ℝ) = 8 by norm_num,
          show ((8 : ℝ) + 1) / ((8 : ℝ) - 1) = (9 : ℝ) / 7 by norm_num,
          show 2 * (8 : ℝ) / ((8 : ℝ) - 1) = (16 : ℝ) / 7 by norm_num]
        have hlog8 : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
        have hlog97 : Real.log ((9 : ℝ) / 7) ≤ 2 / 7 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 7); linarith only [this]
        have hlog167 : Real.log 2 < Real.log ((16 : ℝ) / 7) := Real.log_lt_log (by norm_num) (by norm_num)
        rw [hlog8]
        -- Need `3 * log 2 * (2 / 7) < log 2 * log(16/7)`? Wait `6/7 = 0.857` vs `log(16/7) = 0.826`!
        -- Tighten `log(9/7) = 2 log 3 - log 7` using `log 3 < 8/5 log 2` & `log 7 > 14/5 log 2`!
        have hlog7_lo : (14 : ℝ) / 5 * Real.log 2 < Real.log 7 := by
          have h : (2 : ℝ) ^ (14 : ℕ) < (7 : ℝ) ^ (5 : ℕ) := by norm_num
          have hl := Real.log_lt_log (by positivity) h
          rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
        have hlog7_hi : Real.log 7 < (17 : ℝ) / 6 * Real.log 2 := by
          have h : (7 : ℝ) ^ (6 : ℕ) < (2 : ℝ) ^ (17 : ℕ) := by norm_num
          have hl := Real.log_lt_log (by positivity) h
          rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
          show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
          Real.log_pow, Real.log_pow]
        push_cast
        nlinarith only [hlog3_hi, hlog7_lo, hlog7_hi, hlog2_pos]
      · by_cases h9 : q = 9
        · subst h9
          apply hred 9 (by decide)
          have hlog5_hi : Real.log 5 < (7 : ℝ) / 3 * Real.log 2 := by
            have h : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
            have hl := Real.log_lt_log (by positivity) h
            rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
          rw [show ((9 : ℕ) : ℝ) = 9 by norm_num,
            show ((9 : ℝ) + 1) / ((9 : ℝ) - 1) = (5 : ℝ) / 4 by norm_num,
            show 2 * (9 : ℝ) / ((9 : ℝ) - 1) = (9 : ℝ) / 4 by norm_num,
            Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
            show (9 : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
            Real.log_pow, Real.log_pow]
          push_cast
          have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
          have h54_pos : 0 < Real.log 5 - 2 * Real.log 2 := by
            have : (4 : ℝ) < 5 := by norm_num
            have := Real.log_lt_log (by norm_num) this
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at this
            push_cast at this; linarith only [this]
          have h1 : Real.log 3 * (Real.log 5 - 2 * Real.log 2) <
              ((8 : ℝ) / 5 * Real.log 2) * ((1 : ℝ) / 3 * Real.log 2) := by
            exact mul_lt_mul hlog3_hi (by linarith only [hlog5_hi]) h54_pos (by positivity)
          have h2 : (7 : ℝ) / 12 * Real.log 2 * Real.log 2 < Real.log 2 * (Real.log 3 - Real.log 2) := by
            nlinarith only [hlog3_lo, hlog2_pos]
          nlinarith only [h1, h2, hlog2_pos]
        · by_cases h10 : q = 10
          · subst h10
            apply hred 10 (by decide)
            rw [show ((10 : ℕ) : ℝ) = 10 by norm_num,
              show ((10 : ℝ) + 1) / ((10 : ℝ) - 1) = (11 : ℝ) / 9 by norm_num,
              show 2 * (10 : ℝ) / ((10 : ℝ) - 1) = (20 : ℝ) / 9 by norm_num]
            have hlog119 : Real.log ((11 : ℝ) / 9) ≤ 2 / 9 := by
              have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 9); linarith only [this]
            have hlog10_hi : Real.log 10 < (10 : ℝ) / 3 * Real.log 2 := by
              have h : (10 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
              have hl := Real.log_lt_log (by positivity) h
              rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
            have hlog209 : (11 : ℝ) / 10 * Real.log 2 < Real.log ((20 : ℝ) / 9) := by
              have h : (2 : ℝ) ^ (11 : ℕ) < ((20 : ℝ) / 9) ^ (10 : ℕ) := by norm_num
              have hl := Real.log_lt_log (by positivity) h
              rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
            have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
            have h1 : Real.log 10 * Real.log ((11 : ℝ) / 9) ≤ (10 : ℝ) / 3 * Real.log 2 * ((2 : ℝ) / 9) := by
              have h119_nn : 0 ≤ Real.log ((11 : ℝ) / 9) := Real.log_nonneg (by norm_num)
              exact mul_le_mul (le_of_lt hlog10_hi) hlog119 h119_nn (by positivity)
            -- `20/27 * log 2 < 11/10 * (log 2)^2` since `200/297 = 0.6734 < 138/201 = 0.6865 < log 2`!
            have h2 : (20 : ℝ) / 27 * Real.log 2 < Real.log 2 * ((11 : ℝ) / 10 * Real.log 2) := by
              nlinarith only [hlog2_lo, hlog2_pos]
            have h3 : Real.log 2 * ((11 : ℝ) / 10 * Real.log 2) < Real.log 2 * Real.log ((20 : ℝ) / 9) :=
              mul_lt_mul_of_pos_left hlog209 hlog2_pos
            linarith only [h1, h2, h3]
          · by_cases h11 : q = 11
            · subst h11
              apply hred 11 (by decide)
              rw [show ((11 : ℕ) : ℝ) = 11 by norm_num,
                show ((11 : ℝ) + 1) / ((11 : ℝ) - 1) = (6 : ℝ) / 5 by norm_num,
                show 2 * (11 : ℝ) / ((11 : ℝ) - 1) = (11 : ℝ) / 5 by norm_num]
              have hlog11 : Real.log 11 < (7 : ℝ) / 2 * Real.log 2 := by
                have h : (11 : ℝ) ^ (2 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
                have hl := Real.log_lt_log (by positivity) h
                rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
              have hlog65 : Real.log ((6 : ℝ) / 5) < (2 : ℝ) / 7 * Real.log 2 := by
                have h : ((6 : ℝ) / 5) ^ (7 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
                have hl := Real.log_lt_log (by positivity) h
                rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
              have hlog115 : (11 : ℝ) / 10 * Real.log 2 < Real.log ((11 : ℝ) / 5) := by
                have h : (2 : ℝ) ^ (11 : ℕ) < ((11 : ℝ) / 5) ^ (10 : ℕ) := by norm_num
                have hl := Real.log_lt_log (by positivity) h
                rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
              have h65_pos : 0 < Real.log ((6 : ℝ) / 5) := Real.log_pos (by norm_num)
              have h1 : Real.log 11 * Real.log ((6 : ℝ) / 5) <
                  ((7 : ℝ) / 2 * Real.log 2) * ((2 : ℝ) / 7 * Real.log 2) :=
                mul_lt_mul hlog11 (le_of_lt hlog65) h65_pos (by positivity)
              have h2 : ((7 : ℝ) / 2 * Real.log 2) * ((2 : ℝ) / 7 * Real.log 2) <
                  Real.log 2 * ((11 : ℝ) / 10 * Real.log 2) := by nlinarith only [hlog2_pos]
              have h3 : Real.log 2 * ((11 : ℝ) / 10 * Real.log 2) < Real.log 2 * Real.log ((11 : ℝ) / 5) :=
                mul_lt_mul_of_pos_left hlog115 hlog2_pos
              linarith only [h1, h2, h3]
            · by_cases h12 : q = 12
              · subst h12
                apply hred 12 (by decide)
                rw [show ((12 : ℕ) : ℝ) = 12 by norm_num,
                  show ((12 : ℝ) + 1) / ((12 : ℝ) - 1) = (13 : ℝ) / 11 by norm_num,
                  show 2 * (12 : ℝ) / ((12 : ℝ) - 1) = (24 : ℝ) / 11 by norm_num]
                have hlog12 : Real.log 12 < (11 : ℝ) / 3 * Real.log 2 := by
                  have h : (12 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (11 : ℕ) := by norm_num
                  have hl := Real.log_lt_log (by positivity) h
                  rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
                have hlog1311 : Real.log ((13 : ℝ) / 11) < (1 : ℝ) / 4 * Real.log 2 := by
                  have h : ((13 : ℝ) / 11) ^ (4 : ℕ) < (2 : ℝ) ^ (1 : ℕ) := by norm_num
                  have hl := Real.log_lt_log (by positivity) h
                  rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
                have hlog2411 : Real.log 2 < Real.log ((24 : ℝ) / 11) :=
                  Real.log_lt_log (by norm_num) (by norm_num)
                have h1311_pos : 0 < Real.log ((13 : ℝ) / 11) := Real.log_pos (by norm_num)
                have h1 : Real.log 12 * Real.log ((13 : ℝ) / 11) <
                    ((11 : ℝ) / 3 * Real.log 2) * ((1 : ℝ) / 4 * Real.log 2) :=
                  mul_lt_mul hlog12 (le_of_lt hlog1311) h1311_pos (by positivity)
                have h2 : ((11 : ℝ) / 3 * Real.log 2) * ((1 : ℝ) / 4 * Real.log 2) <
                    Real.log 2 * Real.log 2 := by nlinarith only [hlog2_pos]
                have h3 : Real.log 2 * Real.log 2 < Real.log 2 * Real.log ((24 : ℝ) / 11) :=
                  mul_lt_mul_of_pos_left hlog2411 hlog2_pos
                linarith only [h1, h2, h3]
              · -- ALL `q ≥ 13` simultaneously!
                have hq13 : 13 ≤ q := by omega
                have hq13R : (13 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq13
                have hqm1_ge12 : (12 : ℝ) ≤ (q : ℝ) - 1 := by linarith only [hq13R]
                have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith only [hq13R]
                apply hred q (by omega)
                have h2q_gt : Real.log 2 < Real.log (2 * (q : ℝ) / ((q : ℝ) - 1)) := by
                  apply Real.log_lt_log (by norm_num)
                  rw [lt_div_iff₀ hqm1_pos]; linarith only [hq13R]
                have hlog_step : Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ≤ 2 / ((q : ℝ) - 1) := by
                  have h := Real.log_le_sub_one_of_pos
                    (div_pos (by linarith only [hq13R] : 0 < (q : ℝ) + 1) hqm1_pos)
                  have hsub : ((q : ℝ) + 1) / ((q : ℝ) - 1) - 1 = 2 / ((q : ℝ) - 1) := by
                    field_simp [ne_of_gt hqm1_pos]; ring
                  rw [hsub] at h; exact h
                have hlog13_hi : Real.log 13 < (15 : ℝ) / 4 * Real.log 2 := by
                  have h : (13 : ℝ) ^ (4 : ℕ) < (2 : ℝ) ^ (15 : ℕ) := by norm_num
                  have hl := Real.log_lt_log (by positivity) h
                  rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl; linarith only [hl]
                have hlogq_hi : Real.log (q : ℝ) ≤ Real.log 13 + ((q : ℝ) - 13) / 13 := by
                  have hsplit : Real.log (q : ℝ) = Real.log 13 + Real.log ((q : ℝ) / 13) := by
                    rw [Real.log_div (by linarith only [hq13R]) (by norm_num)]; ring
                  have hle := Real.log_le_sub_one_of_pos
                    (div_pos (by linarith only [hq13R]) (by norm_num : (0 : ℝ) < 13))
                  have hsub : (q : ℝ) / 13 - 1 = ((q : ℝ) - 13) / 13 := by ring
                  linarith only [hsplit, hle, hsub]
                have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hq13R])
                have hprod_le : Real.log (q : ℝ) * Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ≤
                    Real.log (q : ℝ) * (2 / ((q : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_left hlog_step (le_of_lt hlogq_pos)
                have hrat_le : Real.log (q : ℝ) * (2 / ((q : ℝ) - 1)) ≤
                    2 * ((15 : ℝ) / 4 * ((139 : ℝ) / 200) - 12 / 13) / 12 + 2 / 13 := by
                  have hnum : Real.log (q : ℝ) ≤
                      ((15 : ℝ) / 4 * ((139 : ℝ) / 200) - 12 / 13) + ((q : ℝ) - 1) / 13 := by
                    linarith only [hlogq_hi, hlog13_hi, hlog2_hi]
                  have hmul_le := mul_le_mul_of_nonneg_right hnum (by positivity : 0 ≤ 2 / ((q : ℝ) - 1))
                  have hrew : (((15 : ℝ) / 4 * ((139 : ℝ) / 200) - 12 / 13) + ((q : ℝ) - 1) / 13) *
                        (2 / ((q : ℝ) - 1)) =
                      2 * ((15 : ℝ) / 4 * ((139 : ℝ) / 200) - 12 / 13) / ((q : ℝ) - 1) + 2 / 13 := by
                    field_simp [ne_of_gt hqm1_pos]
                  rw [hrew] at hmul_le
                  have hinv : 1 / ((q : ℝ) - 1) ≤ 1 / 12 :=
                    one_div_le_one_div_of_le (by norm_num) hqm1_ge12
                  have hc_pos : 0 ≤ 2 * ((15 : ℝ) / 4 * ((139 : ℝ) / 200) - 12 / 13) := by norm_num
                  have hdiv_le : 2 * ((15 : ℝ) / 4 * ((139 : ℝ) / 200) - 12 / 13) / ((q : ℝ) - 1) ≤
                      2 * ((15 : ℝ) / 4 * ((139 : ℝ) / 200) - 12 / 13) / 12 := by
                    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hc_pos
                  linarith only [hmul_le, hdiv_le]
                have hnum_cmp : 2 * ((15 : ℝ) / 4 * ((139 : ℝ) / 200) - 12 / 13) / 12 + 2 / 13 <
                    Real.log 2 * Real.log 2 := by nlinarith only [hlog2_lo]
                have hlhs_gt : Real.log 2 * Real.log 2 < Real.log 2 * Real.log (2 * (q : ℝ) / ((q : ℝ) - 1)) :=
                  mul_lt_mul_of_pos_left h2q_gt hlog2_pos
                linarith only [hprod_le, hrat_le, hnum_cmp, hlhs_gt]
  exact ⟨hq3, hq5, hq7plus⟩

/-- **Theorem 1 (`§1`, `[MW3B + MX3B + MY3B + MZ3A]` UNIVERSAL ALL-ODD-`q` `Q_q = ⟨2⟩ mod q` SUBSPACE
COMPRESSION, EXACT `3`-LINE MEAN-FIELD CEILING `λ_min(L, γ) ≤ Λ_q(γ)`, & UNIQUE `q = 5` SUPER-`L²`
TRICHOTOMY!)**:
1. **Universal `Q_q = ⟨2⟩ mod q` Subspace Compression (`∀` odd `q ≥ 3, L ≥ 2`)**: `dblQSub q L` permutes
   `QqSub q L` bijectively, every active state `(2u)%q = 1` lies inside `QqSub q L`, all `q` odd lifts
   of `ActQSub q L` map injectively into `QqSub q L`, and setting `v ≡ 0` outside `QqSub q L` preserves
   super-eigenvalues on all of `UqSub q L` with zero loss;
2. **Exact `3`-Line Universal Mean-Field Ceiling (`∀` odd `q ≥ 3, L ≥ 2, γ, lam, v ≥ 0`)**:
   `∑_{u ∈ QqSub q L} bellmanOpQSub q L γ v u ≤ LambdaQSub q γ * ∑_{u ∈ QqSub q L} v u`, forcing
   `lam ≤ LambdaQSub q γ` universally and proving all-`L` (`∀ L ≥ 2`) impossibility of `lam ≥ 1`
   across `3x + 1: (1, 2)`, `5x + 1: [163/250, 1)`, `7x + 1: [3/8, 1)`, `9x + 1: [13/50, 1)`,
   `11x + 1: [49/250, 1)`, and `13x + 1: [4/25, 1)`;
3. **Exact All-`q` Unique `q = 5` Super-`L²` Trichotomy (`∀ q ≥ 3` to `∞`!)**:
   `LambdaQSub q (gammaL2QSub q) = ((q + 1)/(q - 1)) · 2^{-gammaL2QSub q}` equals `1` at `q = 3`,
   strictly exceeds `1` UNIQUELY at `q = 5`, and is strictly `< 1` for EVERY `q ≥ 7`! -/
theorem universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy :
    -- (1) Universal `Q_q = ⟨2⟩ mod q` Subspace Compression (`∀` odd `q ≥ 3, L ≥ 2`)
    (∀ (q L : ℕ), 3 ≤ q → q % 2 = 1 → 2 ≤ L →
      (∀ u ∈ QqSub q L, dblQSub q L u ∈ QqSub q L) ∧
      (∀ u : ℕ, (2 * u) % q = 1 → inQSub q u) ∧
      (∀ u ∈ ActQSub q L, ∀ r < q, oddLiftQSub q L u r ∈ QqSub q L) ∧
      (∀ (γ lam : ℝ) (v : ℕ → ℝ),
        (∀ u, u ∉ QqSub q L → v u = 0) →
        (∀ u ∈ QqSub q L, lam * v u ≤ bellmanOpQSub q L γ v u) →
        ∀ u ∈ UqSub q L, lam * v u ≤ bellmanOpQSub q L γ v u)) ∧
    -- (2) Exact `3`-Line Universal Mean-Field Ceiling (`∀` odd `q ≥ 3, L ≥ 2`) + Explicit All-`L` Bands
    ((∀ (q L : ℕ) (γ : ℝ) (v : ℕ → ℝ),
        3 ≤ q → q % 2 = 1 → 2 ≤ L →
        (∀ u ∈ QqSub q L, 0 ≤ v u) → (∀ u, u ∉ QqSub q L → v u = 0) →
        ∑ u ∈ QqSub q L, bellmanOpQSub q L γ v u ≤ LambdaQSub q γ * ∑ u ∈ QqSub q L, v u) ∧
      (∀ (q L : ℕ) (γ lam : ℝ) (v : ℕ → ℝ),
        3 ≤ q → q % 2 = 1 → 2 ≤ L →
        (∀ u ∈ QqSub q L, 0 ≤ v u) → (∀ u, u ∉ QqSub q L → v u = 0) →
        0 < ∑ u ∈ QqSub q L, v u →
        (∀ u ∈ QqSub q L, lam * v u ≤ bellmanOpQSub q L γ v u) →
        lam ≤ LambdaQSub q γ) ∧
      (∀ L : ℕ, 2 ≤ L →
        (∀ γ : ℝ, 1 < γ → γ < 2 →
          ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 3 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 3 L → v u = 0) ∧
            ∀ u ∈ QqSub 3 L, v u ≤ bellmanOpQSub 3 L γ v u) ∧
        (∀ γ : ℝ, 163 / 250 ≤ γ → γ < 1 →
          ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 5 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 5 L → v u = 0) ∧
            ∀ u ∈ QqSub 5 L, v u ≤ bellmanOpQSub 5 L γ v u) ∧
        (∀ γ : ℝ, 3 / 8 ≤ γ → γ < 1 →
          ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 7 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 7 L → v u = 0) ∧
            ∀ u ∈ QqSub 7 L, v u ≤ bellmanOpQSub 7 L γ v u) ∧
        (∀ γ : ℝ, 13 / 50 ≤ γ → γ < 1 →
          ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 9 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 9 L → v u = 0) ∧
            ∀ u ∈ QqSub 9 L, v u ≤ bellmanOpQSub 9 L γ v u) ∧
        (∀ γ : ℝ, 49 / 250 ≤ γ → γ < 1 →
          ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 11 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 11 L → v u = 0) ∧
            ∀ u ∈ QqSub 11 L, v u ≤ bellmanOpQSub 11 L γ v u) ∧
        (∀ γ : ℝ, 4 / 25 ≤ γ → γ < 1 →
          ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 13 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 13 L → v u = 0) ∧
            ∀ u ∈ QqSub 13 L, v u ≤ bellmanOpQSub 13 L γ v u))) ∧
    -- (3) Exact All-`q` Unique `q = 5` Super-`L²` Trichotomy (`∀ q ≥ 3` to `∞`!)
    ((∀ q : ℕ, 3 ≤ q →
        LambdaQSub q (gammaL2QSub q) = (((q : ℝ) + 1) / ((q : ℝ) - 1)) * (2 : ℝ) ^ (-gammaL2QSub q)) ∧
      (gammaL2QSub 3 = 1 ∧ LambdaQSub 3 (gammaL2QSub 3) = 1) ∧
      (1 < LambdaQSub 5 (gammaL2QSub 5)) ∧
      (∀ q : ℕ, 7 ≤ q → LambdaQSub q (gammaL2QSub q) < 1)) := by
  have hceil_lam : ∀ (q L : ℕ) (γ lam : ℝ) (v : ℕ → ℝ),
      3 ≤ q → q % 2 = 1 → 2 ≤ L →
      (∀ u ∈ QqSub q L, 0 ≤ v u) → (∀ u, u ∉ QqSub q L → v u = 0) →
      0 < ∑ u ∈ QqSub q L, v u →
      (∀ u ∈ QqSub q L, lam * v u ≤ bellmanOpQSub q L γ v u) →
      lam ≤ LambdaQSub q γ := by
    intro q L γ lam v hq hodd hL hv_nn hv_supp hsum_pos hsub
    have hsum1 : lam * ∑ u ∈ QqSub q L, v u ≤ ∑ u ∈ QqSub q L, bellmanOpQSub q L γ v u := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hsub
    have hsum2 := universal_mean_field_ceiling_sum_b37 hq hodd hL γ hv_nn hv_supp
    have hmul : lam * ∑ u ∈ QqSub q L, v u ≤ LambdaQSub q γ * ∑ u ∈ QqSub q L, v u :=
      le_trans hsum1 hsum2
    exact le_of_mul_le_mul_right hmul hsum_pos
  have hno_sup : ∀ (q L : ℕ) (γ : ℝ),
      3 ≤ q → q % 2 = 1 → 2 ≤ L → LambdaQSub q γ < 1 →
      ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub q L, 0 < v u) ∧ (∀ u, u ∉ QqSub q L → v u = 0) ∧
        ∀ u ∈ QqSub q L, v u ≤ bellmanOpQSub q L γ v u := by
    intro q L γ hq hodd hL hlam_lt ⟨v, hv_pos, hv_supp, hv_sub⟩
    have h1mem : 1 ∈ QqSub q L := by
      unfold QqSub UqSub
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨one_lt_pow₀ (by omega) (by omega), Nat.coprime_one_left q⟩, ⟨0, by omega, by simp⟩⟩
    have hsum_pos : 0 < ∑ u ∈ QqSub q L, v u := Finset.sum_pos hv_pos ⟨1, h1mem⟩
    have hle := hceil_lam q L γ 1 v hq hodd hL (fun u hu => le_of_lt (hv_pos u hu)) hv_supp
      hsum_pos (fun u hu => by simpa only [one_mul] using hv_sub u hu)
    linarith only [hle, hlam_lt]
  have h5_lt : LambdaQSub 5 ((163 : ℝ) / 250) < 1 := by
    simpa using lambdaQSub_lt_one_of_chk_b37 (q := 5) (by decide) (by decide) (by decide)
      (by decide) ceilA_5_b37 ceilB_5_b37
  have h7_lt : LambdaQSub 7 ((3 : ℝ) / 8) < 1 := by
    simpa using lambdaQSub_lt_one_of_chk_b37 (q := 7) (by decide) (by decide) (by decide)
      (by decide) ceilA_7_b37 ceilB_7_b37
  have h9_lt : LambdaQSub 9 ((13 : ℝ) / 50) < 1 := by
    simpa using lambdaQSub_lt_one_of_chk_b37 (q := 9) (by decide) (by decide) (by decide)
      (by decide) ceilA_9_b37 ceilB_9_b37
  have h11_lt : LambdaQSub 11 ((49 : ℝ) / 250) < 1 := by
    simpa using lambdaQSub_lt_one_of_chk_b37 (q := 11) (by decide) (by decide) (by decide)
      (by decide) ceilA_11_b37 ceilB_11_b37
  have h13_lt : LambdaQSub 13 ((4 : ℝ) / 25) < 1 := by
    simpa using lambdaQSub_lt_one_of_chk_b37 (q := 13) (by decide) (by decide) (by decide)
      (by decide) ceilA_13_b37 ceilB_13_b37
  refine ⟨fun q L hq hodd hL => ⟨(dblQSub_bij_on_QqSub_b37 hq hodd (by omega)).1,
      fun u h2u => inQSub_of_two_mul_mod_one_b37 hq hodd h2u,
      (oddLiftQSub_props_b37 hq hodd hL).1,
      fun γ lam v hsupp hsub => (subspace_compression_support_b37 hq hodd hL γ lam hsupp hsub).2⟩,
    ⟨fun q L γ v hq hodd hL hv_nn hv_supp =>
        universal_mean_field_ceiling_sum_b37 hq hodd hL γ hv_nn hv_supp,
      hceil_lam,
      fun L hL => ⟨fun γ h1 h2 => hno_sup 3 L γ (by decide) (by decide) hL (lambdaQSub_3_lt_one_on_Ioo_b37 γ h1 h2),
        fun γ hlo hhi => hno_sup 5 L γ (by decide) (by decide) hL
          (lambdaQSub_lt_one_on_Ico_b37 (q := 5) (by decide) (by norm_num) h5_lt γ hlo hhi),
        fun γ hlo hhi => hno_sup 7 L γ (by decide) (by decide) hL
          (lambdaQSub_lt_one_on_Ico_b37 (q := 7) (by decide) (by norm_num) h7_lt γ hlo hhi),
        fun γ hlo hhi => hno_sup 9 L γ (by decide) (by decide) hL
          (lambdaQSub_lt_one_on_Ico_b37 (q := 9) (by decide) (by norm_num) h9_lt γ hlo hhi),
        fun γ hlo hhi => hno_sup 11 L γ (by decide) (by decide) hL
          (lambdaQSub_lt_one_on_Ico_b37 (q := 11) (by decide) (by norm_num) h11_lt γ hlo hhi),
        fun γ hlo hhi => hno_sup 13 L γ (by decide) (by decide) hL
          (lambdaQSub_lt_one_on_Ico_b37 (q := 13) (by decide) (by norm_num) h13_lt γ hlo hhi)⟩⟩,
    ⟨fun q hq => lambdaQSub_at_gammaL2QSub_b37 hq,
      unique_q5_super_l2_trichotomy_b37.1,
      unique_q5_super_l2_trichotomy_b37.2.1,
      unique_q5_super_l2_trichotomy_b37.2.2⟩⟩

/-! ============================================================================================
    §2. `[MW3B]` FIRST-EVER Universal `∀ L ≥ 3` `vTrunc7` Active-Orbit Collapse & Unconditional
        Zero-Table Continuous-Ray `7x + 1` Super-Eigenvalue ALL THE WAY TO `∀ γ ≤ 8/25 = 0.320`!
    ============================================================================================ -/

private lemma fortynine_dvd_seven_pow_b37 {n : ℕ} (hn : 2 ≤ n) : 49 ∣ 7 ^ n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [pow_add]; exact ⟨7 ^ m, by ring⟩

private lemma seven_dvd_seven_pow_b37 {n : ℕ} (hn : 1 ≤ n) : 7 ∣ 7 ^ n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rw [pow_add]; exact ⟨7 ^ m, by ring⟩

private lemma mem_U7_iff_b37 {L u : ℕ} : u ∈ U7 L ↔ u < 7 ^ L ∧ u % 7 ≠ 0 := by
  unfold U7; simp [Finset.mem_filter, Finset.mem_range]

private lemma mem_Q7_iff_b37 {L u : ℕ} :
    u ∈ Q7 L ↔ u < 7 ^ L ∧ (u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4) := by
  unfold Q7
  rw [Finset.mem_filter, mem_U7_iff_b37]
  constructor
  · rintro ⟨⟨hlt, _⟩, h7⟩; exact ⟨hlt, h7⟩
  · rintro ⟨hlt, h7⟩; exact ⟨⟨hlt, by omega⟩, h7⟩

private lemma mem_Act7_iff_b37 {L u : ℕ} :
    u ∈ Act7 L ↔ u < 7 ^ L ∧ (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) := by
  unfold Act7
  rw [Finset.mem_filter, mem_Q7_iff_b37]
  constructor
  · rintro ⟨⟨hlt, _⟩, h49⟩; exact ⟨hlt, h49⟩
  · rintro ⟨hlt, h49⟩; exact ⟨⟨hlt, by omega⟩, h49⟩

private lemma dbl7_lt_b37 (L u : ℕ) : dbl7 L u < 7 ^ L :=
  Nat.mod_lt _ (pow_pos (by decide : 0 < 7) L)

private lemma dbl7_mod49_b37 {L : ℕ} (hL : 2 ≤ L) (u : ℕ) :
    dbl7 L u % 49 = (2 * (u % 49)) % 49 := by
  unfold dbl7
  rw [Nat.mod_mod_of_dvd _ (fortynine_dvd_seven_pow_b37 hL), Nat.mul_mod]

private lemma dbl7_iter_mod49_b37 {L : ℕ} (hL : 2 ≤ L) :
    ∀ k u, (dbl7 L)^[k] u % 49 = (u % 49 * 2 ^ k) % 49 := by
  intro k
  induction k with
  | zero => intro u; simp
  | succ k ih =>
    intro u
    rw [Function.iterate_succ_apply', dbl7_mod49_b37 hL, ih u]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]
    congr 1; ring

private lemma dbl7_mem_Q7_b37 {L u : ℕ} (hL : 1 ≤ L) (hu : u ∈ Q7 L) : dbl7 L u ∈ Q7 L := by
  rw [mem_Q7_iff_b37] at hu ⊢
  refine ⟨dbl7_lt_b37 L u, ?_⟩
  unfold dbl7
  rw [Nat.mod_mod_of_dvd _ (seven_dvd_seven_pow_b37 hL)]
  omega

private lemma dblDist7_inact_step_b37 {L u : ℕ} (hL : 2 ≤ L)
    (hQ7 : u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4)
    (hinact : ¬ (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39)) :
    dblDist7 u = dblDist7 (dbl7 L u) + 1 := by
  have hmod : dbl7 L u % 49 = (2 * (u % 49)) % 49 := dbl7_mod49_b37 hL u
  unfold dblDist7
  rw [hmod]
  have hr : u % 49 < 49 := Nat.mod_lt u (by decide)
  have h7' : (u % 49) % 7 = 1 ∨ (u % 49) % 7 = 2 ∨ (u % 49) % 7 = 4 := by omega
  set r := u % 49
  interval_cases r <;> simp_all

private lemma dblDist7_hit_act_b37 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ Q7 L) :
    (dbl7 L)^[dblDist7 u] u ∈ Act7 L := by
  rw [mem_Q7_iff_b37] at hu
  rw [mem_Act7_iff_b37]
  have hlt : (dbl7 L)^[dblDist7 u] u < 7 ^ L := by
    cases hd : dblDist7 u with
    | zero => simpa using hu.1
    | succ m => rw [Function.iterate_succ_apply']; exact dbl7_lt_b37 L _
  refine ⟨hlt, ?_⟩
  rw [dbl7_iter_mod49_b37 hL]
  unfold dblDist7
  have hr : u % 49 < 49 := Nat.mod_lt u (by decide)
  have h7' : (u % 49) % 7 = 1 ∨ (u % 49) % 7 = 2 ∨ (u % 49) % 7 = 4 := by omega
  set r := u % 49
  interval_cases r <;> simp_all

private lemma actGap7_step_b37 {L u : ℕ} (hL : 2 ≤ L) (hu : u ∈ Act7 L) :
    dblDist7 (dbl7 L u) + 1 = actGap7 u ∧
    (dbl7 L)^[dblDist7 (dbl7 L u)] (dbl7 L u) = nextAct7 L u ∧
    nextAct7 L u ∈ Act7 L := by
  rw [mem_Act7_iff_b37] at hu
  have hmod : dbl7 L u % 49 = (2 * (u % 49)) % 49 := dbl7_mod49_b37 hL u
  have hd : dblDist7 (dbl7 L u) + 1 = actGap7 u := by
    unfold dblDist7 actGap7
    rw [hmod]
    rcases hu.2 with h | h | h <;> simp [h]
  have hiter : (dbl7 L)^[dblDist7 (dbl7 L u)] (dbl7 L u) = nextAct7 L u := by
    unfold nextAct7
    rw [← hd, Function.iterate_succ_apply]
  have hmem : nextAct7 L u ∈ Act7 L := by
    rw [← hiter]
    exact dblDist7_hit_act_b37 hL (dbl7_mem_Q7_b37 (by omega) (mem_Q7_iff_b37.mpr ⟨hu.1, by omega⟩))
  exact ⟨hd, hiter, hmem⟩

private lemma oddLift7_mem_Q7_b37 {L u r : ℕ} (hL : 2 ≤ L) (hu : u ∈ Act7 L) (hr : r < 7) :
    oddLift7 L u r ∈ Q7 L := by
  rw [mem_Act7_iff_b37] at hu
  rw [mem_Q7_iff_b37]
  unfold oddLift7
  have hpow : 7 ^ L = 7 * 7 ^ (L - 1) := by
    have he : L = (L - 1) + 1 := by omega
    conv_lhs => rw [he, pow_succ']
  have hbase_lt : ((2 * u - 1) / 7) % 7 ^ (L - 1) < 7 ^ (L - 1) :=
    Nat.mod_lt _ (pow_pos (by decide : 0 < 7) (L - 1))
  have hlt : ((2 * u - 1) / 7) % 7 ^ (L - 1) + r * 7 ^ (L - 1) < 7 ^ L := by
    have hrm : r * 7 ^ (L - 1) ≤ 6 * 7 ^ (L - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have h7dvd : 7 ∣ 7 ^ (L - 1) := seven_dvd_seven_pow_b37 (by omega)
  have hmod7 : (((2 * u - 1) / 7) % 7 ^ (L - 1) + r * 7 ^ (L - 1)) % 7 = ((2 * u - 1) / 7) % 7 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h7dvd, mul_zero, Nat.zero_mod,
      add_zero, Nat.mod_mod, Nat.mod_mod_of_dvd _ h7dvd]
  refine ⟨hlt, ?_⟩
  rw [hmod7]
  rcases hu.2 with h | h | h <;> omega

private lemma prod_seven_perm_b37 (g : ℕ → ℝ) (q0 c : ℕ) (hc : c % 7 ≠ 0) :
    g ((q0 + c * 0) % 7) * g ((q0 + c * 1) % 7) * g ((q0 + c * 2) % 7) *
      g ((q0 + c * 3) % 7) * g ((q0 + c * 4) % 7) * g ((q0 + c * 5) % 7) *
      g ((q0 + c * 6) % 7) =
    g 0 * g 1 * g 2 * g 3 * g 4 * g 5 * g 6 := by
  have hprod : ∏ r ∈ Finset.range 7, g ((q0 + c * r) % 7) = ∏ r ∈ Finset.range 7, g r := by
    refine Finset.prod_nbij (fun r => (q0 + c * r) % 7) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    · intro r1 hr1 r2 hr2 heq
      have h1 : r1 < 7 := Finset.mem_range.mp (Finset.mem_coe.mp hr1)
      have h2 : r2 < 7 := Finset.mem_range.mp (Finset.mem_coe.mp hr2)
      have hc7 : c % 7 = 1 ∨ c % 7 = 2 ∨ c % 7 = 3 ∨ c % 7 = 4 ∨ c % 7 = 5 ∨ c % 7 = 6 := by omega
      have hmod : (q0 % 7 + (c % 7) * r1) % 7 = (q0 % 7 + (c % 7) * r2) % 7 := by
        simpa [Nat.add_mod, Nat.mul_mod] using heq
      rcases hc7 with h | h | h | h | h | h <;> rw [h] at hmod <;> omega
    · intro y hy
      have hy7 : y < 7 := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      have hc7 : c % 7 = 1 ∨ c % 7 = 2 ∨ c % 7 = 3 ∨ c % 7 = 4 ∨ c % 7 = 5 ∨ c % 7 = 6 := by omega
      have hex : ∃ r < 7, (q0 + c * r) % 7 = y := by
        have hrew : ∀ r : ℕ, (q0 + c * r) % 7 = (q0 % 7 + (c % 7) * r) % 7 := fun r => by
          have h1 := Nat.div_add_mod q0 7
          have h2 := Nat.div_add_mod c 7
          have heq : q0 + c * r = q0 % 7 + c % 7 * r + 7 * (q0 / 7 + (c / 7) * r) := by
            calc q0 + c * r = (7 * (q0 / 7) + q0 % 7) + (7 * (c / 7) + c % 7) * r := by rw [h1, h2]
              _ = q0 % 7 + c % 7 * r + 7 * (q0 / 7 + (c / 7) * r) := by ring
          rw [heq, Nat.add_mul_mod_self_left]
        rcases hc7 with h | h | h | h | h | h
        · refine ⟨(y + 7 - q0 % 7) % 7, Nat.mod_lt _ (by decide), ?_⟩; rw [hrew, h]; omega
        · refine ⟨(4 * (y + 7 - q0 % 7)) % 7, Nat.mod_lt _ (by decide), ?_⟩; rw [hrew, h]; omega
        · refine ⟨(5 * (y + 7 - q0 % 7)) % 7, Nat.mod_lt _ (by decide), ?_⟩; rw [hrew, h]; omega
        · refine ⟨(2 * (y + 7 - q0 % 7)) % 7, Nat.mod_lt _ (by decide), ?_⟩; rw [hrew, h]; omega
        · refine ⟨(3 * (y + 7 - q0 % 7)) % 7, Nat.mod_lt _ (by decide), ?_⟩; rw [hrew, h]; omega
        · refine ⟨(6 * (y + 7 - q0 % 7)) % 7, Nat.mod_lt _ (by decide), ?_⟩; rw [hrew, h]; omega
      obtain ⟨r, hr7, hr_eq⟩ := hex
      exact ⟨r, Finset.mem_coe.mpr (Finset.mem_range.mpr hr7), hr_eq⟩
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hprod
  exact hprod

/-- **Universal `∀ L ≥ 3` `7x + 1` Active-Orbit Doubling-Distance Collapse Theorem**:
all `7` odd lifts `oddLift7 L u r` (`r = 0..6`) of every `u ∈ Act_7(L)` share the exact same
doubling distance `liftDist7 L u ∈ {0..11}` to `Act_7(L)` and permute the `7^(L - 1)`-fiber! -/
private lemma universal_active_orbit_collapse7_b37 {L u : ℕ} (hL : 3 ≤ L) (hu : u ∈ Act7 L) :
    (∀ r < 7, dblDist7 (oddLift7 L u r) = liftDist7 L u) ∧
    (∀ r < 7, hitLift7 L u r ∈ Act7 L) ∧
    (targetFiber7 L u < 7 ^ (L - 1) ∧
      (targetFiber7 L u % 49 = 4 ∨ targetFiber7 L u % 49 = 32 ∨ targetFiber7 L u % 49 = 39)) ∧
    (∀ f : ℕ → ℝ,
      f (hitLift7 L u 0) * f (hitLift7 L u 1) * f (hitLift7 L u 2) *
        f (hitLift7 L u 3) * f (hitLift7 L u 4) * f (hitLift7 L u 5) * f (hitLift7 L u 6) =
      f (targetFiber7 L u) * f (targetFiber7 L u + 7 ^ (L - 1)) *
        f (targetFiber7 L u + 2 * 7 ^ (L - 1)) * f (targetFiber7 L u + 3 * 7 ^ (L - 1)) *
        f (targetFiber7 L u + 4 * 7 ^ (L - 1)) * f (targetFiber7 L u + 5 * 7 ^ (L - 1)) *
        f (targetFiber7 L u + 6 * 7 ^ (L - 1))) := by
  have h49dvd : 49 ∣ 7 ^ (L - 1) := fortynine_dvd_seven_pow_b37 (by omega)
  have hdist : ∀ r < 7, dblDist7 (oddLift7 L u r) = liftDist7 L u := by
    intro r _
    unfold liftDist7 dblDist7 oddLift7
    simp only [zero_mul, add_zero]
    have hmod49 : (((2 * u - 1) / 7) % 7 ^ (L - 1) + r * 7 ^ (L - 1)) % 49 =
        (((2 * u - 1) / 7) % 7 ^ (L - 1)) % 49 := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h49dvd, mul_zero, Nat.zero_mod,
        add_zero, Nat.mod_mod]
    rw [hmod49]
  have hhit : ∀ r < 7, hitLift7 L u r ∈ Act7 L := by
    intro r hr
    unfold hitLift7
    rw [← hdist r hr]
    exact dblDist7_hit_act_b37 (by omega) (oddLift7_mem_Q7_b37 (by omega) hu hr)
  have htf : targetFiber7 L u < 7 ^ (L - 1) ∧
      (targetFiber7 L u % 49 = 4 ∨ targetFiber7 L u % 49 = 32 ∨ targetFiber7 L u % 49 = 39) := by
    have h0 := mem_Act7_iff_b37.mp (hhit 0 (by decide))
    unfold targetFiber7
    refine ⟨Nat.mod_lt _ (pow_pos (by decide : 0 < 7) (L - 1)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ h49dvd]
    exact h0.2
  have hperm : ∀ f : ℕ → ℝ,
      f (hitLift7 L u 0) * f (hitLift7 L u 1) * f (hitLift7 L u 2) *
        f (hitLift7 L u 3) * f (hitLift7 L u 4) * f (hitLift7 L u 5) * f (hitLift7 L u 6) =
      f (targetFiber7 L u) * f (targetFiber7 L u + 7 ^ (L - 1)) *
        f (targetFiber7 L u + 2 * 7 ^ (L - 1)) * f (targetFiber7 L u + 3 * 7 ^ (L - 1)) *
        f (targetFiber7 L u + 4 * 7 ^ (L - 1)) * f (targetFiber7 L u + 5 * 7 ^ (L - 1)) *
        f (targetFiber7 L u + 6 * 7 ^ (L - 1)) := by
    intro f
    set Mp := 7 ^ (L - 1)
    set M := 7 ^ L
    have hpow : M = 7 * Mp := by
      dsimp only [M, Mp]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hMp_pos : 0 < Mp := pow_pos (by decide : 0 < 7) (L - 1)
    set b0 := ((2 * u - 1) / 7) % Mp
    set d := liftDist7 L u
    set c := 2 ^ d
    have hhit_eq : ∀ r < 7,
        hitLift7 L u r = (b0 * c) % Mp + (((b0 * c) / Mp + c * r) % 7) * Mp := by
      intro r hr
      unfold hitLift7
      have hlt : oddLift7 L u r < M := (mem_Q7_iff_b37.mp (oddLift7_mem_Q7_b37 (by omega) hu hr)).1
      have hiter := dbl_iter_eq_mul_pow_mod_of_lt_b37 d hlt
      change (fun x => (2 * x) % M)^[d] (oddLift7 L u r) = _
      rw [hiter]
      unfold oddLift7
      have hdiv := Nat.div_add_mod (b0 * c) Mp
      have hexp : (b0 + r * Mp) * c = (b0 * c) % Mp + ((b0 * c) / Mp + c * r) * Mp := by
        calc (b0 + r * Mp) * c = b0 * c + (c * r) * Mp := by ring
          _ = (Mp * ((b0 * c) / Mp) + (b0 * c) % Mp) + (c * r) * Mp := by rw [hdiv]
          _ = (b0 * c) % Mp + ((b0 * c) / Mp + c * r) * Mp := by ring
      change (b0 + r * Mp) * c % M = _
      rw [hexp, hpow]
      have hrem_lt : (b0 * c) % Mp < Mp := Nat.mod_lt _ hMp_pos
      have hq_div := Nat.div_add_mod ((b0 * c) / Mp + c * r) 7
      have hrew : (b0 * c) % Mp + ((b0 * c) / Mp + c * r) * Mp =
          ((b0 * c) % Mp + (((b0 * c) / Mp + c * r) % 7) * Mp) +
            (7 * Mp) * (((b0 * c) / Mp + c * r) / 7) := by
        calc (b0 * c) % Mp + ((b0 * c) / Mp + c * r) * Mp
            = (b0 * c) % Mp + (7 * (((b0 * c) / Mp + c * r) / 7) + ((b0 * c) / Mp + c * r) % 7) * Mp := by
              rw [hq_div]
          _ = ((b0 * c) % Mp + (((b0 * c) / Mp + c * r) % 7) * Mp) +
                (7 * Mp) * (((b0 * c) / Mp + c * r) / 7) := by ring
      have hlt' : (b0 * c) % Mp + (((b0 * c) / Mp + c * r) % 7) * Mp < 7 * Mp := by
        have hm : (((b0 * c) / Mp + c * r) % 7) * Mp ≤ 6 * Mp :=
          Nat.mul_le_mul_right Mp (by omega)
        omega
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
    have htf_eq : targetFiber7 L u = (b0 * c) % Mp := by
      unfold targetFiber7
      rw [hhit_eq 0 (by decide), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hMp_pos)]
    have hc7 : c % 7 ≠ 0 := by
      intro h0
      have h7d : 7 ∣ 2 ^ d := Nat.dvd_of_mod_eq_zero h0
      have hcop : Nat.Coprime 7 (2 ^ d) := (by decide : Nat.Coprime 7 2).pow_right d
      have := hcop.gcd_eq_one
      have h7g : 7 ∣ Nat.gcd 7 (2 ^ d) := Nat.dvd_gcd dvd_rfl h7d
      omega
    rw [hhit_eq 0 (by decide), hhit_eq 1 (by decide), hhit_eq 2 (by decide),
      hhit_eq 3 (by decide), hhit_eq 4 (by decide), hhit_eq 5 (by decide),
      hhit_eq 6 (by decide), htf_eq]
    simpa [zero_mul, one_mul, add_zero] using
      prod_seven_perm_b37 (fun t => f ((b0 * c) % Mp + t * Mp)) ((b0 * c) / Mp) c hc7
  exact ⟨hdist, hhit, htf, hperm⟩

private lemma vTrunc7_nonneg_b37 {L : ℕ} {a : ℝ} (ha : 0 ≤ a) {β : ℕ → ℝ} (hβ : ∀ w, 0 ≤ β w) :
    ∀ K u, 0 ≤ vTrunc7 L a β K u := by
  intro K
  induction K with
  | zero => intro u; simp [vTrunc7]
  | succ K ih =>
    intro u; unfold vTrunc7
    exact add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ _)) (mul_nonneg (pow_nonneg ha _) (ih _))

private lemma vTrunc7_mono_a_b37 {L : ℕ} {a1 a2 : ℝ} (ha1 : 0 ≤ a1) (h12 : a1 ≤ a2)
    {β : ℕ → ℝ} (hβ : ∀ w, 0 ≤ β w) :
    ∀ K u, vTrunc7 L a1 β K u ≤ vTrunc7 L a2 β K u := by
  intro K
  have ha2 : 0 ≤ a2 := le_trans ha1 h12
  induction K with
  | zero => intro u; simp [vTrunc7]
  | succ K ih =>
    intro u; unfold vTrunc7
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha1 h12 _) (hβ _))
      (mul_le_mul (pow_le_pow_left₀ ha1 h12 _) (ih _) (vTrunc7_nonneg_b37 ha1 hβ K _) (pow_nonneg ha2 _))

private lemma vTrunc7_le_succ_b37 {L : ℕ} {a : ℝ} (ha : 0 ≤ a) {β : ℕ → ℝ} (hβ : ∀ w, 0 ≤ β w) :
    ∀ K u, vTrunc7 L a β K u ≤ vTrunc7 L a β (K + 1) u := by
  intro K
  induction K with
  | zero =>
    intro u; simp only [vTrunc7]
    exact add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ _)) (mul_nonneg (pow_nonneg ha _) (by norm_num))
  | succ K ih =>
    intro u
    conv_lhs => unfold vTrunc7
    conv_rhs => unfold vTrunc7
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih (nextAct7 L u)) (pow_nonneg ha _))

/-- **Universal `∀ L ≥ 3, K ≥ 1` `vTrunc7` Truncated Telescoping Bellman Engine**:
produces a positive `z` on `Q7 L` (extended by `0` outside `Q7 L`) satisfying literal equality on
`Q7 L \ Act7 L`, strict super-eigenvalue on ALL `U7 L`, and `0` outside `Q7 L`! -/
private lemma universal_vTrunc7_bellman_engine_b37 {L K : ℕ} (hL : 3 ≤ L) (hK : 1 ≤ K)
    (γ lam : ℝ) (hlam : 1 < lam) (β : ℕ → ℝ) (hβ_nn : ∀ w, 0 ≤ β w)
    (hβ_pos : ∀ w, w < 7 ^ (L - 1) → (w % 49 = 4 ∨ w % 49 = 32 ∨ w % 49 = 39) → 0 < β w)
    (htriples : ∀ w, w < 7 ^ (L - 1) → (w % 49 = 4 ∨ w % 49 = 32 ∨ w % 49 = 39) →
      (β w) ^ 7 ≤
        (((7 : ℝ) / 2) ^ γ / lam) ^ 7 *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K w *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 2 * 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 3 * 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 4 * 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 5 * 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 6 * 7 ^ (L - 1))) :
    ∃ z : ℕ → ℝ,
      (∀ u ∈ Q7 L, 0 < z u) ∧
      (∀ u, u ∉ Q7 L → z u = 0) ∧
      (∀ u ∈ Q7 L, ¬ (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) →
        bellmanOp7 L γ geomMean7 z u = lam * z u) ∧
      (∀ u ∈ U7 L, lam * z u ≤ bellmanOp7 L γ geomMean7 z u) := by
  have hlam_pos : 0 < lam := by linarith only [hlam]
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((7 : ℝ) / 2) ^ γ / lam
  have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos (by norm_num) (-γ)) hlam_pos
  have hb_pos : 0 < b := div_pos (Real.rpow_pos_of_pos (by norm_num) γ) hlam_pos
  set v : ℕ → ℝ := vTrunc7 L a β K
  set z : ℕ → ℝ := fun u => if u ∈ Q7 L then zExt7 L a v u else 0
  have hv_pos : ∀ u ∈ Act7 L, 0 < v u := by
    intro u hu
    rcases Nat.exists_eq_add_of_le' hK with ⟨m, rfl⟩
    dsimp only [v]; unfold vTrunc7
    have htf := (universal_active_orbit_collapse7_b37 hL hu).2.2.1
    have ht1 : 0 < a ^ liftDist7 L u * β (targetFiber7 L u) :=
      mul_pos (pow_pos ha_pos _) (hβ_pos _ htf.1 htf.2)
    have ht2 : 0 ≤ a ^ actGap7 u * vTrunc7 L a β m (nextAct7 L u) :=
      mul_nonneg (pow_nonneg (le_of_lt ha_pos) _) (vTrunc7_nonneg_b37 (le_of_lt ha_pos) hβ_nn m _)
    linarith only [ht1, ht2]
  have hz_eq_on : ∀ u ∈ Q7 L, z u = zExt7 L a v u := by
    intro u hu; dsimp only [z]; split_ifs; rfl
  have hz_pos : ∀ u ∈ Q7 L, 0 < z u := by
    intro u hu
    rw [hz_eq_on u hu]; unfold zExt7
    exact mul_pos (pow_pos ha_pos _) (hv_pos _ (dblDist7_hit_act_b37 (by omega) hu))
  have hz_supp : ∀ u, u ∉ Q7 L → z u = 0 := by
    intro u hu; dsimp only [z]; split_ifs; rfl
  have hinact_eq : ∀ u ∈ Q7 L, ¬ (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) →
      bellmanOp7 L γ geomMean7 z u = lam * z u := by
    intro u hu hinact
    have hu' := mem_Q7_iff_b37.mp hu
    have hbranch0 : (if u % 7 = 4 ∧ u % 49 ≠ 25 then
        ((7 : ℝ) / 2) ^ γ * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1))
          (z (oddLift7 L u 2)) (z (oddLift7 L u 3)) (z (oddLift7 L u 4))
          (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) else 0) = 0 := by
      split_ifs with hif
      · have hnotQ : oddLift7 L u 0 ∉ Q7 L := by
          intro hmem
          have hm := (mem_Q7_iff_b37.mp hmem).2
          unfold oddLift7 at hm
          have h7dvd : 7 ∣ 7 ^ (L - 1) := seven_dvd_seven_pow_b37 (by omega)
          have hmod7 : (((2 * u - 1) / 7) % 7 ^ (L - 1) + 0 * 7 ^ (L - 1)) % 7 = ((2 * u - 1) / 7) % 7 := by
            simp only [zero_mul, add_zero]; exact Nat.mod_mod_of_dvd _ h7dvd
          rw [hmod7] at hm
          have : u % 49 = 4 ∨ u % 49 = 11 ∨ u % 49 = 18 ∨ u % 49 = 25 ∨ u % 49 = 32 ∨ u % 49 = 39 ∨ u % 49 = 46 := by omega
          rcases this with h | h | h | h | h | h | h <;> omega
        rw [hz_supp _ hnotQ]
        unfold geomMean7
        simp only [zero_mul]
        rw [Real.zero_rpow (by norm_num), mul_zero]
      · rfl
    unfold bellmanOp7
    rw [hbranch0, add_zero, hz_eq_on u hu, hz_eq_on _ (dbl7_mem_Q7_b37 (by omega) hu)]
    have hd := dblDist7_inact_step_b37 (L := L) (by omega) hu'.2 hinact
    have h2eq : (2 : ℝ) ^ (-γ) = lam * a := by dsimp only [a]; field_simp [hlam_ne]
    unfold zExt7
    have hiter : (dbl7 L)^[dblDist7 u] u = (dbl7 L)^[dblDist7 (dbl7 L u)] (dbl7 L u) := by
      rw [hd, Function.iterate_succ_apply]
    rw [h2eq, hiter, hd, pow_succ']; ring
  refine ⟨z, hz_pos, hz_supp, hinact_eq, ?_⟩
  intro u huU
  by_cases huQ : u ∈ Q7 L
  · by_cases hact : u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39
    · have huAct : u ∈ Act7 L := Finset.mem_filter.mpr ⟨huQ, hact⟩
      have hact7 : u % 7 = 4 ∧ u % 49 ≠ 25 := by omega
      have hdu0 : dblDist7 u = 0 := by unfold dblDist7; rcases hact with h | h | h <;> simp [h]
      have hzu : z u = v u := by rw [hz_eq_on u huQ]; unfold zExt7; rw [hdu0]; simp
      have hgap := actGap7_step_b37 (by omega) huAct
      have hzdbl : a * z (dbl7 L u) = a ^ actGap7 u * v (nextAct7 L u) := by
        rw [hz_eq_on _ (dbl7_mem_Q7_b37 (by omega) huQ)]; unfold zExt7
        rw [hgap.2.1, ← hgap.1, pow_succ']; ring
      have hcol := universal_active_orbit_collapse7_b37 hL huAct
      have hzlift : ∀ r < 7, z (oddLift7 L u r) = a ^ liftDist7 L u * v (hitLift7 L u r) := by
        intro r hr
        rw [hz_eq_on _ (oddLift7_mem_Q7_b37 (by omega) huAct hr)]
        unfold zExt7 hitLift7; rw [hcol.1 r hr]
      have hprod_eq :
          z (oddLift7 L u 0) * z (oddLift7 L u 1) * z (oddLift7 L u 2) *
            z (oddLift7 L u 3) * z (oddLift7 L u 4) * z (oddLift7 L u 5) * z (oddLift7 L u 6) =
          (a ^ liftDist7 L u) ^ 7 *
            (v (targetFiber7 L u) * v (targetFiber7 L u + 7 ^ (L - 1)) *
              v (targetFiber7 L u + 2 * 7 ^ (L - 1)) * v (targetFiber7 L u + 3 * 7 ^ (L - 1)) *
              v (targetFiber7 L u + 4 * 7 ^ (L - 1)) * v (targetFiber7 L u + 5 * 7 ^ (L - 1)) *
              v (targetFiber7 L u + 6 * 7 ^ (L - 1))) := by
        rw [hzlift 0 (by decide), hzlift 1 (by decide), hzlift 2 (by decide),
          hzlift 3 (by decide), hzlift 4 (by decide), hzlift 5 (by decide), hzlift 6 (by decide)]
        have hp := hcol.2.2.2 v
        calc (a ^ liftDist7 L u * v (hitLift7 L u 0)) * (a ^ liftDist7 L u * v (hitLift7 L u 1)) *
              (a ^ liftDist7 L u * v (hitLift7 L u 2)) * (a ^ liftDist7 L u * v (hitLift7 L u 3)) *
              (a ^ liftDist7 L u * v (hitLift7 L u 4)) * (a ^ liftDist7 L u * v (hitLift7 L u 5)) *
              (a ^ liftDist7 L u * v (hitLift7 L u 6))
            = (a ^ liftDist7 L u) ^ 7 *
                (v (hitLift7 L u 0) * v (hitLift7 L u 1) * v (hitLift7 L u 2) *
                  v (hitLift7 L u 3) * v (hitLift7 L u 4) * v (hitLift7 L u 5) * v (hitLift7 L u 6)) := by ring
          _ = _ := by rw [hp]
      have htf := hcol.2.2.1
      have htrip := htriples (targetFiber7 L u) htf.1 htf.2
      have hbeta_le : a ^ liftDist7 L u * β (targetFiber7 L u) ≤
          b * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1)) (z (oddLift7 L u 2))
            (z (oddLift7 L u 3)) (z (oddLift7 L u 4)) (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) := by
        unfold geomMean7
        have hP_nn : 0 ≤ z (oddLift7 L u 0) * z (oddLift7 L u 1) * z (oddLift7 L u 2) *
            z (oddLift7 L u 3) * z (oddLift7 L u 4) * z (oddLift7 L u 5) * z (oddLift7 L u 6) := by
          have h0 := hz_pos _ (oddLift7_mem_Q7_b37 (r := 0) (by omega) huAct (by decide))
          have h1 := hz_pos _ (oddLift7_mem_Q7_b37 (r := 1) (by omega) huAct (by decide))
          have h2 := hz_pos _ (oddLift7_mem_Q7_b37 (r := 2) (by omega) huAct (by decide))
          have h3 := hz_pos _ (oddLift7_mem_Q7_b37 (r := 3) (by omega) huAct (by decide))
          have h4 := hz_pos _ (oddLift7_mem_Q7_b37 (r := 4) (by omega) huAct (by decide))
          have h5 := hz_pos _ (oddLift7_mem_Q7_b37 (r := 5) (by omega) huAct (by decide))
          have h6 := hz_pos _ (oddLift7_mem_Q7_b37 (r := 6) (by omega) huAct (by decide))
          positivity
        have hRHS_nn : 0 ≤ b * (z (oddLift7 L u 0) * z (oddLift7 L u 1) * z (oddLift7 L u 2) *
            z (oddLift7 L u 3) * z (oddLift7 L u 4) * z (oddLift7 L u 5) * z (oddLift7 L u 6)) ^ ((1 : ℝ) / 7) :=
          mul_nonneg (le_of_lt hb_pos) (Real.rpow_nonneg hP_nn _)
        have hpow7 : (a ^ liftDist7 L u * β (targetFiber7 L u)) ^ 7 ≤
            (b * (z (oddLift7 L u 0) * z (oddLift7 L u 1) * z (oddLift7 L u 2) *
              z (oddLift7 L u 3) * z (oddLift7 L u 4) * z (oddLift7 L u 5) * z (oddLift7 L u 6)) ^ ((1 : ℝ) / 7)) ^ 7 := by
          have hrpow7 : ((z (oddLift7 L u 0) * z (oddLift7 L u 1) * z (oddLift7 L u 2) *
              z (oddLift7 L u 3) * z (oddLift7 L u 4) * z (oddLift7 L u 5) * z (oddLift7 L u 6)) ^ ((1 : ℝ) / 7)) ^ (7 : ℕ) =
              z (oddLift7 L u 0) * z (oddLift7 L u 1) * z (oddLift7 L u 2) *
                z (oddLift7 L u 3) * z (oddLift7 L u 4) * z (oddLift7 L u 5) * z (oddLift7 L u 6) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hP_nn]; norm_num
          rw [mul_pow, mul_pow, hrpow7, hprod_eq]
          have hmul := mul_le_mul_of_nonneg_left htrip
            (pow_nonneg (pow_nonneg (le_of_lt ha_pos) (liftDist7 L u)) 7)
          have hrew : b ^ 7 * ((a ^ liftDist7 L u) ^ 7 *
              (v (targetFiber7 L u) * v (targetFiber7 L u + 7 ^ (L - 1)) *
                v (targetFiber7 L u + 2 * 7 ^ (L - 1)) * v (targetFiber7 L u + 3 * 7 ^ (L - 1)) *
                v (targetFiber7 L u + 4 * 7 ^ (L - 1)) * v (targetFiber7 L u + 5 * 7 ^ (L - 1)) *
                v (targetFiber7 L u + 6 * 7 ^ (L - 1)))) =
              (a ^ liftDist7 L u) ^ 7 *
                (b ^ 7 * v (targetFiber7 L u) * v (targetFiber7 L u + 7 ^ (L - 1)) *
                  v (targetFiber7 L u + 2 * 7 ^ (L - 1)) * v (targetFiber7 L u + 3 * 7 ^ (L - 1)) *
                  v (targetFiber7 L u + 4 * 7 ^ (L - 1)) * v (targetFiber7 L u + 5 * 7 ^ (L - 1)) *
                  v (targetFiber7 L u + 6 * 7 ^ (L - 1))) := by ring
          linarith only [hmul, hrew]
        by_contra hlt
        have hgt := lt_of_not_ge hlt
        have hgt7 := pow_lt_pow_left₀ hgt hRHS_nn (by decide : 7 ≠ 0)
        linarith only [hpow7, hgt7]
      have hv_step : v u ≤ a ^ liftDist7 L u * β (targetFiber7 L u) + a ^ actGap7 u * v (nextAct7 L u) :=
        vTrunc7_le_succ_b37 (L := L) (le_of_lt ha_pos) hβ_nn K u
      have hbell : bellmanOp7 L γ geomMean7 z u =
          lam * (a * z (dbl7 L u) +
            b * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1)) (z (oddLift7 L u 2))
              (z (oddLift7 L u 3)) (z (oddLift7 L u 4)) (z (oddLift7 L u 5)) (z (oddLift7 L u 6))) := by
        unfold bellmanOp7
        split_ifs
        have h2eq : (2 : ℝ) ^ (-γ) = lam * a := by dsimp only [a]; field_simp [hlam_ne]
        have h7eq : ((7 : ℝ) / 2) ^ γ = lam * b := by dsimp only [b]; field_simp [hlam_ne]
        rw [h2eq, h7eq]; ring
      rw [hbell, hzu]
      have hineq : v u ≤ a * z (dbl7 L u) +
          b * geomMean7 (z (oddLift7 L u 0)) (z (oddLift7 L u 1)) (z (oddLift7 L u 2))
            (z (oddLift7 L u 3)) (z (oddLift7 L u 4)) (z (oddLift7 L u 5)) (z (oddLift7 L u 6)) := by
        rw [hzdbl]; linarith only [hv_step, hbeta_le]
      exact mul_le_mul_of_nonneg_left hineq (le_of_lt hlam_pos)
    · rw [hinact_eq u huQ hact]
  · -- Outside `Q7 L`: `z u = 0`, `dbl7 L u ∉ Q7 L`, and `u % 7 ≠ 4`!
    have huU' := mem_U7_iff_b37.mp huU
    have hnotQ7 : ¬ (u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4) := fun h =>
      huQ (mem_Q7_iff_b37.mpr ⟨huU'.1, h⟩)
    have hdbl_not : dbl7 L u ∉ Q7 L := by
      intro hmem
      have hm := (mem_Q7_iff_b37.mp hmem).2
      unfold dbl7 at hm
      rw [Nat.mod_mod_of_dvd _ (seven_dvd_seven_pow_b37 (by omega))] at hm
      omega
    rw [hz_supp u huQ, mul_zero]
    unfold bellmanOp7
    rw [hz_supp _ hdbl_not, mul_zero, zero_add]
    split_ifs with hif
    · omega
    · exact le_rfl

-- `7x + 1` `L = 2` Unbounded Continuous Ray `∀ γ ≤ 27/100` (3-number witness `(1000, 877, 839)`!)
private lemma pow7A_L2_b37 : chkPowA_b37 82849 1001 100000 1000 27 100 = true := rfl
private lemma pow7B_L2_b37 : chkPowB_b37 7 140108 1001 100000 1000 27 100 = true := rfl

private lemma seven_x_plus_one_L2_unbounded_ray_b37 (γ : ℝ) (hγ : γ ≤ 27 / 100) :
    ∃ z : ℕ → ℝ, (∀ u ∈ Q7 2, 0 < z u) ∧ (∀ u, u ∉ Q7 2 → z u = 0) ∧
      ∀ u ∈ U7 2, (1001 / 1000 : ℝ) * z u ≤ bellmanOp7 2 γ geomMean7 z u := by
  set lam : ℝ := 1001 / 1000
  have hlam_pos : 0 < lam := by norm_num
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  set a : ℝ := (2 : ℝ) ^ (-γ) / lam
  set b : ℝ := ((7 : ℝ) / 2) ^ γ / lam
  have ha_pos : 0 < a := div_pos (Real.rpow_pos_of_pos (by norm_num) (-γ)) hlam_pos
  have hb_pos : 0 < b := div_pos (Real.rpow_pos_of_pos (by norm_num) γ) hlam_pos
  -- Endpoint `a0 ≤ a(27/100) ≤ a(γ)` and `b0 * a0^m ≤ b(27/100) * a(27/100)^m ≤ b(γ) * a(γ)^m` (`m ∈ {3,4,5}`)!
  have ha0_le : (82849 : ℝ) / 100000 ≤ (2 : ℝ) ^ (-((27 : ℝ) / 100)) / lam := by
    simpa [lam] using nat_pow_le_two_neg_rpow_div_b37 (by decide) (by decide) (by decide) (by decide) pow7A_L2_b37
  have hb0_le : (140108 : ℝ) / 100000 ≤ ((7 : ℝ) / 2) ^ ((27 : ℝ) / 100) / lam := by
    simpa [lam] using nat_pow_le_div_rpow_div_b37 (by decide) (by decide) (by decide) (by decide) (by decide) pow7B_L2_b37
  have ha_le : (82849 : ℝ) / 100000 ≤ a := le_trans ha0_le
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hγ])) (le_of_lt hlam_pos))
  have hba_mono : ∀ m : ℕ, 3 ≤ m →
      ((140108 : ℝ) / 100000) * ((82849 : ℝ) / 100000) ^ m ≤ b * a ^ m := by
    intro m hm
    have hstep1 : ((140108 : ℝ) / 100000) * ((82849 : ℝ) / 100000) ^ m ≤
        (((7 : ℝ) / 2) ^ ((27 : ℝ) / 100) / lam) * ((2 : ℝ) ^ (-((27 : ℝ) / 100)) / lam) ^ m := by
      exact mul_le_mul hb0_le (pow_le_pow_left₀ (by norm_num) ha0_le m) (by positivity) (by positivity)
    have hbase : ∀ x : ℝ, (((7 : ℝ) / 2) ^ x / lam) * ((2 : ℝ) ^ (-x) / lam) ^ m =
        ((7 : ℝ) / (2 : ℝ) ^ (m + 1)) ^ x / lam ^ (m + 1) := fun x => by
      rw [div_pow, div_mul_div_comm, ← pow_succ']
      congr 1
      rw [Real.div_rpow (by norm_num) (by norm_num),
        Real.div_rpow (by norm_num) (by positivity),
        div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
      congr 1
      rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-x)) m,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m + 1)),
        ← Real.rpow_natCast (2 : ℝ) (m + 1),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hlt1 : (7 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h16 : (16 : ℕ) ≤ 2 ^ (m + 1) := by
        have : 4 ≤ m + 1 := by omega
        exact le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) this)
      have h16R : (16 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast h16
      linarith only [h16R]
    have hstep2 : (((7 : ℝ) / 2) ^ ((27 : ℝ) / 100) / lam) * ((2 : ℝ) ^ (-((27 : ℝ) / 100)) / lam) ^ m ≤
        b * a ^ m := by
      dsimp only [b, a]
      rw [hbase ((27 : ℝ) / 100), hbase γ]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_ge (by positivity) hlt1 hγ) (by positivity)
    exact le_trans hstep1 hstep2
  -- Define 3-value active witness `v(4) = 1000, v(32) = 877, v(39) = 839` and extend to `Q7 2`!
  let v : ℕ → ℝ := fun u => if u % 49 = 4 then 1000 else if u % 49 = 32 then 877 else 839
  let z : ℕ → ℝ := fun u => if u ∈ Q7 2 then zExt7 2 a v u else 0
  have hv_pos : ∀ u, 0 < v u := fun u => by dsimp only [v]; split_ifs <;> norm_num
  have hz_eq_on : ∀ u ∈ Q7 2, z u = zExt7 2 a v u := by intro u hu; dsimp only [z]; split_ifs; rfl
  have hz_pos : ∀ u ∈ Q7 2, 0 < z u := by
    intro u hu; rw [hz_eq_on u hu]; unfold zExt7; exact mul_pos (pow_pos ha_pos _) (hv_pos _)
  have hz_supp : ∀ u, u ∉ Q7 2 → z u = 0 := by
    intro u hu; dsimp only [z]; split_ifs; rfl
  have hgm_ge : (933 : ℝ) ≤ ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) ^ ((1 : ℝ) / 7) := by
    have hnat : (933 : ℝ) ^ (7 : ℕ) ≤ (1000 : ℝ) ^ 4 * 877 * 839 ^ 2 := by norm_num
    have h7 := Real.rpow_le_rpow (by positivity) hnat (by norm_num : (0 : ℝ) ≤ 1 / 7)
    have hlhs : ((933 : ℝ) ^ (7 : ℕ)) ^ ((1 : ℝ) / 7) = 933 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 933)]; norm_num
    rwa [hlhs] at h7
  refine ⟨z, hz_pos, hz_supp, ?_⟩
  intro u huU
  by_cases huQ : u ∈ Q7 2
  · have huQ' := mem_Q7_iff_b37.mp huQ
    by_cases hact : u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39
    · -- Only 3 concrete active states `u ∈ {4, 32, 39}`!
      have hu_eq : u = 4 ∨ u = 32 ∨ u = 39 := by omega
      have h2eq : (2 : ℝ) ^ (-γ) = lam * a := by dsimp only [a]; field_simp [hlam_ne]
      have h7eq : ((7 : ℝ) / 2) ^ γ = lam * b := by dsimp only [b]; field_simp [hlam_ne]
      have hQ2_eval : ∀ x : ℕ, x < 49 → (x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4) →
          z x = a ^ dblDist7 x * v ((dbl7 2)^[dblDist7 x] x) := fun x hx h7 =>
        hz_eq_on x (mem_Q7_iff_b37.mpr ⟨hx, h7⟩)
      rcases hu_eq with rfl | rfl | rfl
      · -- u = 4: `dbl7 2 4 = 8` (`d=2, hit=32`), lifts `1,8,15,22,29,36,43` (`sum_d=35`, hits `4^4 * 32 * 39^2`)!
        have hz4 : z 4 = 1000 := by
          rw [hQ2_eval 4 (by decide) (by decide)]; norm_num [dblDist7, v]
        have hz8 : z 8 = a ^ 2 * 877 := by
          rw [hQ2_eval 8 (by decide) (by decide)]; norm_num [dblDist7, dbl7, v]
        have hbell4 : bellmanOp7 2 γ geomMean7 z 4 =
            lam * (a ^ 3 * 877 + b * a ^ 5 * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) ^ ((1 : ℝ) / 7)) := by
          unfold bellmanOp7
          have hcond : (4 % 7 = 4 ∧ 4 % 49 ≠ 25) := by decide
          split_ifs
          unfold geomMean7 oddLift7
          conv_lhs => norm_num only [dbl7]
          rw [hz8, hQ2_eval 1 (by decide) (by decide),
            hQ2_eval 15 (by decide) (by decide), hQ2_eval 22 (by decide) (by decide),
            hQ2_eval 29 (by decide) (by decide), hQ2_eval 36 (by decide) (by decide),
            hQ2_eval 43 (by decide) (by decide)]
          conv_lhs => norm_num only [dblDist7, dbl7, v, Function.iterate_succ_apply, Function.iterate_zero,
            id_eq, pow_one, pow_zero, one_mul, ↓reduceIte]
          have hprod : (a ^ 2 * 1000) * (a ^ 2 * 877) * (a ^ 5 * 839) * (a ^ 2 * 839) *
              (a ^ 11 * 1000) * (a ^ 8 * 1000) * (a ^ 5 * 1000) =
              (a ^ 5) ^ (7 : ℕ) * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) := by ring
          rw [hprod, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (a ^ 5) 7, ← Real.rpow_mul (by positivity)]
          rw [show ((7 : ℕ) : ℝ) * ((1 : ℝ) / 7) = 1 by norm_num, Real.rpow_one, h2eq, h7eq]; ring
        rw [hbell4, hz4]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlam_pos)
        have h1 : ((82849 : ℝ) / 100000) ^ 3 * 877 ≤ a ^ 3 * 877 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha_le 3) (by norm_num)
        have h2 : ((140108 : ℝ) / 100000) * ((82849 : ℝ) / 100000) ^ 5 * 933 ≤
            b * a ^ 5 * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) ^ ((1 : ℝ) / 7) :=
          mul_le_mul (hba_mono 5 (by decide)) hgm_ge (by norm_num) (by positivity)
        have hnum : (1000 : ℝ) ≤ ((82849 : ℝ) / 100000) ^ 3 * 877 +
            ((140108 : ℝ) / 100000) * ((82849 : ℝ) / 100000) ^ 5 * 933 := by norm_num
        linarith only [h1, h2, hnum]
      · -- u = 32: `dbl7 2 32 = 15` (`d=5, hit=39`), lifts `2,9,16,23,30,37,44` (`sum_d=28`, hits `4^4 * 32 * 39^2`)!
        have hz32 : z 32 = 877 := by
          rw [hQ2_eval 32 (by decide) (by decide)]; norm_num [dblDist7, v]
        have hz15 : z 15 = a ^ 5 * 839 := by
          rw [hQ2_eval 15 (by decide) (by decide)]; norm_num [dblDist7, dbl7, v]
        have hbell32 : bellmanOp7 2 γ geomMean7 z 32 =
            lam * (a ^ 6 * 839 + b * a ^ 4 * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) ^ ((1 : ℝ) / 7)) := by
          unfold bellmanOp7
          have hcond : (32 % 7 = 4 ∧ 32 % 49 ≠ 25) := by decide
          split_ifs
          unfold geomMean7 oddLift7
          conv_lhs => norm_num only [dbl7]
          rw [hz15, hQ2_eval 2 (by decide) (by decide), hQ2_eval 9 (by decide) (by decide),
            hQ2_eval 16 (by decide) (by decide), hQ2_eval 23 (by decide) (by decide),
            hQ2_eval 30 (by decide) (by decide), hQ2_eval 37 (by decide) (by decide),
            hQ2_eval 44 (by decide) (by decide)]
          conv_lhs => norm_num only [dblDist7, dbl7, v, Function.iterate_succ_apply, Function.iterate_zero,
            id_eq, pow_one, pow_zero, one_mul, ↓reduceIte]
          have hprod : (a * 1000) * (a ^ 10 * 1000) * (a * 877) * (a ^ 7 * 1000) *
              (a ^ 4 * 839) * (a ^ 4 * 1000) * (a * 839) =
              (a ^ 4) ^ (7 : ℕ) * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) := by ring
          rw [hprod, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (a ^ 4) 7, ← Real.rpow_mul (by positivity)]
          rw [show ((7 : ℕ) : ℝ) * ((1 : ℝ) / 7) = 1 by norm_num, Real.rpow_one, h2eq, h7eq]; ring
        rw [hbell32, hz32]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlam_pos)
        have h1 : ((82849 : ℝ) / 100000) ^ 6 * 839 ≤ a ^ 6 * 839 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha_le 6) (by norm_num)
        have h2 : ((140108 : ℝ) / 100000) * ((82849 : ℝ) / 100000) ^ 4 * 933 ≤
            b * a ^ 4 * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) ^ ((1 : ℝ) / 7) :=
          mul_le_mul (hba_mono 4 (by decide)) hgm_ge (by norm_num) (by positivity)
        have hnum : (877 : ℝ) ≤ ((82849 : ℝ) / 100000) ^ 6 * 839 +
            ((140108 : ℝ) / 100000) * ((82849 : ℝ) / 100000) ^ 4 * 933 := by norm_num
        linarith only [h1, h2, hnum]
      · -- u = 39: `dbl7 2 39 = 29` (`d=11, hit=4`), lifts `4,11,18,25,32,39,46` (`sum_d=21`, hits `4^4 * 32 * 39^2`)!
        have hz39 : z 39 = 839 := by
          rw [hQ2_eval 39 (by decide) (by decide)]; norm_num [dblDist7, v]
        have hz29 : z 29 = a ^ 11 * 1000 := by
          rw [hQ2_eval 29 (by decide) (by decide)]; norm_num [dblDist7, dbl7, v]
        have hbell39 : bellmanOp7 2 γ geomMean7 z 39 =
            lam * (a ^ 12 * 1000 + b * a ^ 3 * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) ^ ((1 : ℝ) / 7)) := by
          unfold bellmanOp7
          have hcond : (39 % 7 = 4 ∧ 39 % 49 ≠ 25) := by decide
          split_ifs
          unfold geomMean7 oddLift7
          conv_lhs => norm_num only [dbl7]
          rw [hz29, hQ2_eval 4 (by decide) (by decide), hQ2_eval 11 (by decide) (by decide),
            hQ2_eval 18 (by decide) (by decide), hQ2_eval 25 (by decide) (by decide),
            hQ2_eval 32 (by decide) (by decide), hQ2_eval 39 (by decide) (by decide),
            hQ2_eval 46 (by decide) (by decide)]
          conv_lhs => norm_num only [dblDist7, dbl7, v, Function.iterate_succ_apply, Function.iterate_zero,
            id_eq, pow_one, pow_zero, one_mul, ↓reduceIte]
          have hprod : (1000 : ℝ) * (a ^ 3 * 839) * (a ^ 9 * 1000) * (a ^ 3 * 1000) *
              877 * 839 * (a ^ 6 * 1000) =
              (a ^ 3) ^ (7 : ℕ) * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) := by ring
          rw [hprod, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast (a ^ 3) 7, ← Real.rpow_mul (by positivity)]
          rw [show ((7 : ℕ) : ℝ) * ((1 : ℝ) / 7) = 1 by norm_num, Real.rpow_one, h2eq, h7eq]; ring
        rw [hbell39, hz39]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hlam_pos)
        have h1 : ((82849 : ℝ) / 100000) ^ 12 * 1000 ≤ a ^ 12 * 1000 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) ha_le 12) (by norm_num)
        have h2 : ((140108 : ℝ) / 100000) * ((82849 : ℝ) / 100000) ^ 3 * 933 ≤
            b * a ^ 3 * ((1000 : ℝ) ^ 4 * 877 * 839 ^ 2) ^ ((1 : ℝ) / 7) :=
          mul_le_mul (hba_mono 3 (by decide)) hgm_ge (by norm_num) (by positivity)
        have hnum : (839 : ℝ) ≤ ((82849 : ℝ) / 100000) ^ 12 * 1000 +
            ((140108 : ℝ) / 100000) * ((82849 : ℝ) / 100000) ^ 3 * 933 := by norm_num
        linarith only [h1, h2, hnum]
    · -- Inactive state inside `Q7 2`: exact equality!
      have hbranch0 : (if u % 7 = 4 ∧ u % 49 ≠ 25 then
          ((7 : ℝ) / 2) ^ γ * geomMean7 (z (oddLift7 2 u 0)) (z (oddLift7 2 u 1))
            (z (oddLift7 2 u 2)) (z (oddLift7 2 u 3)) (z (oddLift7 2 u 4))
            (z (oddLift7 2 u 5)) (z (oddLift7 2 u 6)) else 0) = 0 := by
        split_ifs with hif
        · have hnotQ : oddLift7 2 u 0 ∉ Q7 2 := by
            intro hmem
            have hm := (mem_Q7_iff_b37.mp hmem).2
            unfold oddLift7 at hm
            simp only [zero_mul, add_zero] at hm
            omega
          rw [hz_supp _ hnotQ]; unfold geomMean7; simp only [zero_mul]
          rw [Real.zero_rpow (by norm_num), mul_zero]
        · rfl
      unfold bellmanOp7
      rw [hbranch0, add_zero, hz_eq_on u huQ, hz_eq_on _ (dbl7_mem_Q7_b37 (by decide) huQ)]
      have hd := dblDist7_inact_step_b37 (L := 2) (by decide) huQ'.2 hact
      have h2eq : (2 : ℝ) ^ (-γ) = lam * a := by dsimp only [a]; field_simp [hlam_ne]
      unfold zExt7
      have hiter : (dbl7 2)^[dblDist7 u] u = (dbl7 2)^[dblDist7 (dbl7 2 u)] (dbl7 2 u) := by
        rw [hd, Function.iterate_succ_apply]
      rw [h2eq, hiter, hd, pow_succ']; linarith only []
  · -- Outside `Q7 2`: `0 ≤ 0`!
    have huU' := mem_U7_iff_b37.mp huU
    have hnotQ7 : ¬ (u % 7 = 1 ∨ u % 7 = 2 ∨ u % 7 = 4) := fun h =>
      huQ (mem_Q7_iff_b37.mpr ⟨huU'.1, h⟩)
    have hdbl_not : dbl7 2 u ∉ Q7 2 := by
      intro hmem; have hm := (mem_Q7_iff_b37.mp hmem).2; unfold dbl7 at hm
      rw [Nat.mod_mod_of_dvd _ (seven_dvd_seven_pow_b37 (by decide))] at hm; omega
    rw [hz_supp u huQ, mul_zero]; unfold bellmanOp7
    rw [hz_supp _ hdbl_not, mul_zero, zero_add]
    split_ifs with hif
    · omega
    · exact le_rfl

-- Private `Nat`-packed `7x + 1` zero-table Bellman fixed-point engine (pure kernel `rfl`!)
private def dblDist7N_b37 (u : ℕ) : ℕ :=
  match Nat.mod u 49 with
  | 4 => 0 | 32 => 0 | 39 => 0
  | 2 => 1 | 16 => 1 | 44 => 1
  | 1 => 2 | 8 => 2 | 22 => 2
  | 11 => 3 | 25 => 3
  | 30 => 4 | 37 => 4
  | 15 => 5 | 43 => 5
  | 46 => 6 | 23 => 7 | 36 => 8 | 18 => 9 | 9 => 10 | 29 => 11 | _ => 0

private def actGap7N_b37 (u : ℕ) : ℕ :=
  match Nat.mod u 49 with | 4 => 3 | 32 => 6 | _ => 12

private def actIdxToU7_b37 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 49 (Nat.div i 3)) (match Nat.mod i 3 with | 0 => 4 | 1 => 32 | _ => 39)

private def uToActIdx7_b37 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 3 (Nat.div u 49)) (match Nat.mod u 49 with | 4 => 0 | 32 => 1 | _ => 2)

private def nextU7N_b37 (M u : ℕ) : ℕ :=
  Nat.mod (Nat.mul u (Nat.pow 2 (actGap7N_b37 u))) M

private def vTerm7N_b37 (M Mp aNum S pack u e : ℕ) : ℕ :=
  let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 7) Mp
  let ld := dblDist7N_b37 w0
  Nat.div
    (Nat.mul (Nat.pow aNum (Nat.add e ld))
      (getP_b37 pack (uToActIdx7_b37 (Nat.mod (Nat.mod (Nat.mul w0 (Nat.pow 2 ld)) M) Mp))))
    (Nat.pow S (Nat.add e ld))

private def vTrunc7Nat_b37 (M Mp aNum S pack : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, e, u =>
      Nat.add (vTerm7N_b37 M Mp aNum S pack u e)
        (vTrunc7Nat_b37 M Mp aNum S pack K (Nat.add e (actGap7N_b37 u)) (nextU7N_b37 M u))

private def vSum3_7_b37 (M Mp aNum S pack u0 e0 : ℕ) : ℕ :=
  let u1 := nextU7N_b37 M u0; let e1 := Nat.add e0 (actGap7N_b37 u0)
  Nat.add (vTerm7N_b37 M Mp aNum S pack u0 e0)
    (Nat.add (vTerm7N_b37 M Mp aNum S pack u1 e1)
      (vTerm7N_b37 M Mp aNum S pack (nextU7N_b37 M u1) (Nat.add e1 (actGap7N_b37 u1))))

private def vFast5_7_b37 (M Mp aNum S pack u0 : ℕ) : ℕ :=
  let u1 := nextU7N_b37 M u0; let u2 := nextU7N_b37 M u1; let u3 := nextU7N_b37 M u2
  let e3 := Nat.add (actGap7N_b37 u0) (Nat.add (actGap7N_b37 u1) (actGap7N_b37 u2))
  Nat.add (vSum3_7_b37 M Mp aNum S pack u0 0)
    (Nat.add (vTerm7N_b37 M Mp aNum S pack u3 e3)
      (vTerm7N_b37 M Mp aNum S pack (nextU7N_b37 M u3) (Nat.add e3 (actGap7N_b37 u3))))

private def vFast6_7_b37 (M Mp aNum S pack u0 : ℕ) : ℕ :=
  let u1 := nextU7N_b37 M u0; let u2 := nextU7N_b37 M u1; let u3 := nextU7N_b37 M u2
  let e3 := Nat.add (actGap7N_b37 u0) (Nat.add (actGap7N_b37 u1) (actGap7N_b37 u2))
  Nat.add (vSum3_7_b37 M Mp aNum S pack u0 0) (vSum3_7_b37 M Mp aNum S pack u3 e3)

private def pow7N_b37 (x : ℕ) : ℕ :=
  let x2 := Nat.mul x x; let x3 := Nat.mul x2 x; Nat.mul (Nat.mul x3 x3) x

private def guess7_b37 (n : ℕ) : ℕ :=
  if Nat.blt n (pow7N_b37 80000) then
    if Nat.blt n (pow7N_b37 40000) then (if Nat.blt n (pow7N_b37 28000) then 28000 else 40000)
    else (if Nat.blt n (pow7N_b37 56000) then 56000 else 80000)
  else
    if Nat.blt n (pow7N_b37 160000) then (if Nat.blt n (pow7N_b37 115000) then 115000 else 160000)
    else (if Nat.blt n (pow7N_b37 225000) then 225000 else 320000)

private def n7s_b37 (n x : ℕ) : ℕ :=
  let x' := if Nat.beq x 0 then 1 else x; let x2 := Nat.mul x' x'
  Nat.div (Nat.add (Nat.mul 6 x') (Nat.div n (Nat.mul (Nat.mul x2 x2) x2))) 7

private def i7rt1_b37 (n x0 : ℕ) : ℕ :=
  let x := n7s_b37 n (if Nat.blt x0 10000 then 10000 else x0)
  if Nat.ble (pow7N_b37 x) n then (if Nat.beq x 0 then 1 else x)
  else (if Nat.ble x 1 then 1 else Nat.sub x 1)

private def i7rt2_b37 (n x0 : ℕ) : ℕ :=
  i7rt1_b37 n (n7s_b37 n (if Nat.blt x0 10000 then 10000 else x0))

private def step7_b37 (M Mp Nf b7 S7 aNum S Ki dF isF pack : ℕ) : ℕ :=
  if Nat.beq pack 0 then 0 else
  buildP_b37 (fun wi =>
    if Nat.blt wi Nf then
      let w := actIdxToU7_b37 wi
      let vf := if Nat.beq Ki 5 then vFast5_7_b37 M Mp aNum S pack else vFast6_7_b37 M Mp aNum S pack
      let q := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b7
        (vf w)) (vf (Nat.add w Mp))) (vf (Nat.add w (Nat.mul 2 Mp))))
        (vf (Nat.add w (Nat.mul 3 Mp)))) (vf (Nat.add w (Nat.mul 4 Mp))))
        (vf (Nat.add w (Nat.mul 5 Mp)))) (vf (Nat.add w (Nat.mul 6 Mp)))) S7
      if Nat.beq isF 1 then i7rt2_b37 q (guess7_b37 q) else i7rt1_b37 q (getP_b37 pack wi)
    else 0) dF 0

private def iter7From_b37 (M Mp Nf b7 S7 aNum S Ki dF p0 : ℕ) : ℕ → ℕ
  | 0 => p0
  | n + 1 => step7_b37 M Mp Nf b7 S7 aNum S Ki dF 0 (iter7From_b37 M Mp Nf b7 S7 aNum S Ki dF p0 n)

private def iter7Cold_b37 (M Mp Nf b7 S7 aNum S Ki dF : ℕ) : ℕ → ℕ
  | 0 => buildP_b37 (fun wi => if Nat.blt wi Nf then S else 0) dF 0
  | 1 => step7_b37 M Mp Nf b7 S7 aNum S Ki dF 1 (iter7Cold_b37 M Mp Nf b7 S7 aNum S Ki dF 0)
  | n + 2 => step7_b37 M Mp Nf b7 S7 aNum S Ki dF 0 (iter7Cold_b37 M Mp Nf b7 S7 aNum S Ki dF (n + 1))

private def chk7One_b37 (L dF aNum bNum S Kc pack : ℕ) : Bool :=
  if Nat.beq pack 0 then false else
  let M := Nat.pow 7 L; let Mp := Nat.pow 7 (Nat.sub L 1); let Nf := Nat.mul 3 (Nat.pow 7 (Nat.sub L 3))
  let b7 := pow7N_b37 bNum; let S7 := pow7N_b37 S
  allP_b37 (fun wi =>
    if Nat.blt wi Nf then
      let w := actIdxToU7_b37 wi; let bw := getP_b37 pack wi
      Nat.blt 0 bw && Nat.ble (Nat.mul S7 (pow7N_b37 bw))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b7
          (vTrunc7Nat_b37 M Mp aNum S pack Kc 0 w))
          (vTrunc7Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w Mp)))
          (vTrunc7Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 2 Mp))))
          (vTrunc7Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 3 Mp))))
          (vTrunc7Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 4 Mp))))
          (vTrunc7Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 5 Mp))))
          (vTrunc7Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 6 Mp))))
    else true) dF 0

private lemma dblDist7N_eq_b37 (u : ℕ) : dblDist7N_b37 u = dblDist7 u := rfl
private lemma actGap7N_eq_b37 (u : ℕ) : actGap7N_b37 u = actGap7 u := rfl

private lemma nextU7N_eq_nextAct7_b37 (L u : ℕ) :
    nextU7N_b37 (7 ^ L) u = nextAct7 L u := by
  unfold nextU7N_b37 nextAct7
  rw [actGap7N_eq_b37]
  have hgp : 1 ≤ actGap7 u := by
    unfold actGap7
    have : u % 49 < 49 := Nat.mod_lt u (by decide)
    set r := u % 49
    interval_cases r <;> decide
  exact (dbl_iter_eq_mul_pow_mod_b37 (actGap7 u) u hgp).symm

private lemma targetFiber7_eq_nat_b37 {L : ℕ} (hL : 2 ≤ L) (u : ℕ) :
    let M := 7 ^ L
    let Mp := 7 ^ (L - 1)
    let w0 := ((2 * u - 1) / 7) % Mp
    let ld := dblDist7 w0
    ((w0 * 2 ^ ld) % M) % Mp = targetFiber7 L u := by
  dsimp only
  unfold targetFiber7 hitLift7 liftDist7 oddLift7 dbl7
  simp only [zero_mul, add_zero]
  have hMp_lt : 7 ^ (L - 1) < 7 ^ L := Nat.pow_lt_pow_right (by decide : 1 < 7) (by omega)
  have hw0_lt : ((2 * u - 1) / 7) % 7 ^ (L - 1) < 7 ^ L :=
    lt_trans (Nat.mod_lt _ (pow_pos (by decide : 0 < 7) (L - 1))) hMp_lt
  rw [dbl_iter_eq_mul_pow_mod_of_lt_b37 _ hw0_lt]

private lemma vTrunc7Nat_le_vTrunc7_b37 {L aNum S : ℕ} (hL : 2 ≤ L) (hS : 0 < S) (pack : ℕ) :
    ∀ (K e u : ℕ),
      (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack K e u : ℝ) ≤
        ((aNum : ℝ) / (S : ℝ)) ^ e *
          vTrunc7 L ((aNum : ℝ) / (S : ℝ)) (fun w => (getP_b37 pack (uToActIdx7_b37 w) : ℝ)) K u := by
  intro K
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  induction K with
  | zero => intro e u; simp [vTrunc7Nat_b37, vTrunc7]
  | succ K ih =>
    intro e u
    unfold vTrunc7Nat_b37 vTrunc7
    have hterm :
        (vTerm7N_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack u e : ℝ) ≤
          ((aNum : ℝ) / (S : ℝ)) ^ e *
            (((aNum : ℝ) / (S : ℝ)) ^ liftDist7 L u *
              (getP_b37 pack (uToActIdx7_b37 (targetFiber7 L u)) : ℝ)) := by
      unfold vTerm7N_b37; dsimp only
      have hld : dblDist7N_b37 (((2 * u - 1) / 7) % 7 ^ (L - 1)) = liftDist7 L u := by
        unfold liftDist7 oddLift7; simp [dblDist7N_eq_b37]
      have htf : ((((2 * u - 1) / 7) % 7 ^ (L - 1) * 2 ^ dblDist7N_b37 (((2 * u - 1) / 7) % 7 ^ (L - 1))) %
          7 ^ L) % 7 ^ (L - 1) = targetFiber7 L u := by
        rw [dblDist7N_eq_b37]; exact targetFiber7_eq_nat_b37 hL u
      have hdiv_le :
          ((Nat.div (Nat.mul (Nat.pow aNum (Nat.add e (liftDist7 L u)))
              (getP_b37 pack (uToActIdx7_b37 (targetFiber7 L u))))
              (Nat.pow S (Nat.add e (liftDist7 L u))) : ℕ) : ℝ) ≤
            ((Nat.mul (Nat.pow aNum (Nat.add e (liftDist7 L u)))
              (getP_b37 pack (uToActIdx7_b37 (targetFiber7 L u))) : ℕ) : ℝ) /
            ((Nat.pow S (Nat.add e (liftDist7 L u)) : ℕ) : ℝ) := Nat.cast_div_le
      change ((Nat.div (Nat.mul (Nat.pow aNum (Nat.add e (dblDist7N_b37 (((2 * u - 1) / 7) % 7 ^ (L - 1)))))
          (getP_b37 pack (uToActIdx7_b37 ((((2 * u - 1) / 7) % 7 ^ (L - 1) *
            2 ^ dblDist7N_b37 (((2 * u - 1) / 7) % 7 ^ (L - 1))) % 7 ^ L % 7 ^ (L - 1)))))
          (Nat.pow S (Nat.add e (dblDist7N_b37 (((2 * u - 1) / 7) % 7 ^ (L - 1))))) : ℕ) : ℝ) ≤ _
      rw [htf, hld]
      refine le_trans hdiv_le ?_
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.add_eq, Nat.pow_eq, Nat.mul_eq]
      rw [pow_add, pow_add, div_pow, div_pow]
      field_simp [ne_of_gt hSR]; exact le_rfl
    have hrec' :
        (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap7N_b37 u)) (nextU7N_b37 (7 ^ L) u) : ℝ) ≤
          ((aNum : ℝ) / (S : ℝ)) ^ e *
            (((aNum : ℝ) / (S : ℝ)) ^ actGap7 u *
              vTrunc7 L ((aNum : ℝ) / (S : ℝ)) (fun w => (getP_b37 pack (uToActIdx7_b37 w) : ℝ)) K
                (nextAct7 L u)) := by
      have he_eq : Nat.add e (actGap7N_b37 u) = e + actGap7 u := by
        change e + actGap7N_b37 u = e + actGap7 u; rw [actGap7N_eq_b37]
      rw [he_eq, nextU7N_eq_nextAct7_b37 L u, ← mul_assoc, ← pow_add]
      exact ih (e + actGap7 u) (nextAct7 L u)
    have hadd : (Nat.add (vTerm7N_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack u e)
        (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap7N_b37 u)) (nextU7N_b37 (7 ^ L) u)) : ℝ) =
        (vTerm7N_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack u e : ℝ) +
        (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap7N_b37 u)) (nextU7N_b37 (7 ^ L) u) : ℝ) := by exact_mod_cast rfl
    rw [hadd, mul_add]
    linarith only [hterm, hrec']

private lemma actIdxToU7_uToActIdx7_b37 {L w : ℕ} (hL : 3 ≤ L) (hw : w < 7 ^ (L - 1))
    (hmod : w % 49 = 4 ∨ w % 49 = 32 ∨ w % 49 = 39) :
    uToActIdx7_b37 w < 3 * 7 ^ (L - 3) ∧ actIdxToU7_b37 (uToActIdx7_b37 w) = w := by
  have hpow : 7 ^ (L - 1) = 49 * 7 ^ (L - 3) := by
    have he : L - 1 = (L - 3) + 2 := by omega
    rw [he, pow_add]; ring
  have hq : w / 49 < 7 ^ (L - 3) := by omega
  unfold uToActIdx7_b37 actIdxToU7_b37
  rcases hmod with h4 | h32 | h39
  · have hm : Nat.mod w 49 = 4 := h4
    rw [hm]
    have hd : (3 * (w / 49) + 0) / 3 = w / 49 := by omega
    have hmo : (3 * (w / 49) + 0) % 3 = 0 := by omega
    refine ⟨by change 3 * (w / 49) + 0 < 3 * 7 ^ (L - 3); omega, ?_⟩
    change 49 * ((3 * (w / 49) + 0) / 3) +
      (match (3 * (w / 49) + 0) % 3 with | 0 => 4 | 1 => 32 | _ => 39) = w
    rw [hd, hmo]; change 49 * (w / 49) + 4 = w; omega
  · have hm : Nat.mod w 49 = 32 := h32
    rw [hm]
    have hd : (3 * (w / 49) + 1) / 3 = w / 49 := by omega
    have hmo : (3 * (w / 49) + 1) % 3 = 1 := by omega
    refine ⟨by change 3 * (w / 49) + 1 < 3 * 7 ^ (L - 3); omega, ?_⟩
    change 49 * ((3 * (w / 49) + 1) / 3) +
      (match (3 * (w / 49) + 1) % 3 with | 0 => 4 | 1 => 32 | _ => 39) = w
    rw [hd, hmo]; change 49 * (w / 49) + 32 = w; omega
  · have hm : Nat.mod w 49 = 39 := h39
    rw [hm]
    have hd : (3 * (w / 49) + 2) / 3 = w / 49 := by omega
    have hmo : (3 * (w / 49) + 2) % 3 = 2 := by omega
    refine ⟨by change 3 * (w / 49) + 2 < 3 * 7 ^ (L - 3); omega, ?_⟩
    change 49 * ((3 * (w / 49) + 2) / 3) +
      (match (3 * (w / 49) + 2) % 3 with | 0 => 4 | 1 => 32 | _ => 39) = w
    rw [hd, hmo]; change 49 * (w / 49) + 39 = w; omega

private lemma pow7N_eq_b37 (x : ℕ) : pow7N_b37 x = x ^ 7 := by
  unfold pow7N_b37; change ((x * x * x) * (x * x * x)) * x = x ^ 7; ring

private lemma universal_nat_pack7_interval_engine_b37
    {L dF aNum bNum S Kc pack lamNum lamDen pLo qLo pHi qHi : ℕ}
    (hL : 3 ≤ L) (hKc : 1 ≤ Kc) (hS : 0 < S)
    (hlam : lamDen < lamNum) (hlamDen : 0 < lamDen)
    (hqLo : 0 < qLo) (hqHi : 0 < qHi)
    (hdF : 3 * 7 ^ (L - 3) ≤ 2 ^ dF)
    (hpowA : chkPowA_b37 aNum lamNum S lamDen pHi qHi = true)
    (hpowB : chkPowB_b37 7 bNum lamNum S lamDen pLo qLo = true)
    (hchk : chk7One_b37 L dF aNum bNum S Kc pack = true)
    (γ : ℝ) (hlo : (pLo : ℝ) / (qLo : ℝ) ≤ γ) (hhi : γ ≤ (pHi : ℝ) / (qHi : ℝ)) :
    ∃ z : ℕ → ℝ, (∀ u ∈ Q7 L, 0 < z u) ∧ (∀ u, u ∉ Q7 L → z u = 0) ∧
      ∀ u ∈ U7 L, ((lamNum : ℝ) / (lamDen : ℝ)) * z u ≤ bellmanOp7 L γ geomMean7 z u := by
  set lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
  have hlamDenR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have hlamNum_pos : 0 < lamNum := by omega
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam]; rw [one_lt_div hlamDenR]; exact_mod_cast hlam
  have hlam_pos : 0 < lam := by linarith only [hlam_gt1]
  set β : ℕ → ℝ := fun w => (getP_b37 pack (uToActIdx7_b37 w) : ℝ)
  have hβ_nn : ∀ w, 0 ≤ β w := fun w => Nat.cast_nonneg _
  have ha_le : (aNum : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-γ) / lam :=
    le_trans (nat_pow_le_two_neg_rpow_div_b37 hS hlamNum_pos hlamDen hqHi hpowA)
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hhi])) (le_of_lt hlam_pos))
  have hb_le : (bNum : ℝ) / (S : ℝ) ≤ ((7 : ℝ) / 2) ^ γ / lam :=
    le_trans (nat_pow_le_div_rpow_div_b37 (by decide) hS hlamNum_pos hlamDen hqLo hpowB)
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo) (le_of_lt hlam_pos))
  have hall_nat : ∀ wi : ℕ, wi < 3 * 7 ^ (L - 3) →
      let w := actIdxToU7_b37 wi
      let bw := getP_b37 pack wi
      0 < bw ∧
      S ^ 7 * bw ^ 7 ≤
        bNum ^ 7 *
          vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 w *
          vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 7 ^ (L - 1)) *
          vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 7 ^ (L - 1)) *
          vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 7 ^ (L - 1)) *
          vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 7 ^ (L - 1)) *
          vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 5 * 7 ^ (L - 1)) *
          vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 6 * 7 ^ (L - 1)) := by
    intro wi hwi
    unfold chk7One_b37 at hchk
    by_cases h0 : Nat.beq pack 0 = true
    · simp [h0] at hchk
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
      have hspec := allP_spec_b37 _ dF 0 hchk wi (Nat.zero_le wi) (by omega)
      have hltb : Nat.blt wi (Nat.mul 3 (Nat.pow 7 (Nat.sub L 3))) = true := Nat.blt_eq.mpr hwi
      simp only [hltb, ↓reduceIte, Bool.and_eq_true] at hspec
      refine ⟨Nat.blt_eq.mp hspec.1, ?_⟩
      have hle := Nat.le_of_ble_eq_true hspec.2
      rw [← pow7N_eq_b37 S, ← pow7N_eq_b37 (getP_b37 pack wi), ← pow7N_eq_b37 bNum]
      exact hle
  have hβ_pos : ∀ w, w < 7 ^ (L - 1) → (w % 49 = 4 ∨ w % 49 = 32 ∨ w % 49 = 39) → 0 < β w := by
    intro w hw hmod
    obtain ⟨hwi, _⟩ := actIdxToU7_uToActIdx7_b37 hL hw hmod
    dsimp only [β]; exact_mod_cast (hall_nat (uToActIdx7_b37 w) hwi).1
  have htriples : ∀ w, w < 7 ^ (L - 1) → (w % 49 = 4 ∨ w % 49 = 32 ∨ w % 49 = 39) →
      (β w) ^ 7 ≤
        (((7 : ℝ) / 2) ^ γ / lam) ^ 7 *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β Kc w *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 2 * 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 3 * 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 4 * 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 5 * 7 ^ (L - 1)) *
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 6 * 7 ^ (L - 1)) := by
    intro w hw hmod
    obtain ⟨hwi, hact⟩ := actIdxToU7_uToActIdx7_b37 hL hw hmod
    have hnat := (hall_nat (uToActIdx7_b37 w) hwi).2
    rw [hact] at hnat
    have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hnatR : ((S : ℝ) ^ 7) * (β w) ^ 7 ≤
        ((bNum : ℝ) ^ 7) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 5 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 6 * 7 ^ (L - 1)) : ℝ) := by
      dsimp only [β]; exact_mod_cast hnat
    have hdivR : (β w) ^ 7 ≤
        ((bNum : ℝ) / (S : ℝ)) ^ 7 *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 5 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 6 * 7 ^ (L - 1)) : ℝ) := by
      have hS7 : (0 : ℝ) < (S : ℝ) ^ 7 := pow_pos hSR 7
      rw [div_pow]
      have hlhs : (bNum : ℝ) ^ 7 / (S : ℝ) ^ 7 *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 5 * 7 ^ (L - 1)) : ℝ) *
          (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 6 * 7 ^ (L - 1)) : ℝ) =
          ((bNum : ℝ) ^ 7 *
            (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
            (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 7 ^ (L - 1)) : ℝ) *
            (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 7 ^ (L - 1)) : ℝ) *
            (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 7 ^ (L - 1)) : ℝ) *
            (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 7 ^ (L - 1)) : ℝ) *
            (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 5 * 7 ^ (L - 1)) : ℝ) *
            (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 (w + 6 * 7 ^ (L - 1)) : ℝ)) /
            (S : ℝ) ^ 7 := by ring
      rw [hlhs, le_div_iff₀ hS7]; linarith only [hnatR]
    have ha0_nn : (0 : ℝ) ≤ (aNum : ℝ) / (S : ℝ) := by positivity
    have ha_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-γ) / lam := le_trans ha0_nn ha_le
    have hb0_nn : (0 : ℝ) ≤ (bNum : ℝ) / (S : ℝ) := by positivity
    have hv_le : ∀ u : ℕ,
        (vTrunc7Nat_b37 (7 ^ L) (7 ^ (L - 1)) aNum S pack Kc 0 u : ℝ) ≤
          vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β Kc u := fun u => by
      have h1 := vTrunc7Nat_le_vTrunc7_b37 (L := L) (aNum := aNum) (by omega) hS pack Kc 0 u
      simp only [pow_zero, one_mul] at h1
      exact le_trans h1 (vTrunc7_mono_a_b37 ha0_nn ha_le hβ_nn Kc u)
    have hb7 : ((bNum : ℝ) / (S : ℝ)) ^ 7 ≤ (((7 : ℝ) / 2) ^ γ / lam) ^ 7 :=
      pow_le_pow_left₀ hb0_nn hb_le 7
    have hbR_nn : 0 ≤ (((7 : ℝ) / 2) ^ γ / lam) ^ 7 := pow_nonneg (le_trans hb0_nn hb_le) 7
    have hn0 := vTrunc7_nonneg_b37 (L := L) ha_nn hβ_nn Kc w
    have hn1 := vTrunc7_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 7 ^ (L - 1))
    have hn2 := vTrunc7_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 2 * 7 ^ (L - 1))
    have hn3 := vTrunc7_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 3 * 7 ^ (L - 1))
    have hn4 := vTrunc7_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 4 * 7 ^ (L - 1))
    have hn5 := vTrunc7_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 5 * 7 ^ (L - 1))
    exact le_trans hdivR
      (mul_le_mul
        (mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul
                (mul_le_mul
                  (mul_le_mul hb7 (hv_le w) (Nat.cast_nonneg _) hbR_nn)
                  (hv_le (w + 7 ^ (L - 1))) (Nat.cast_nonneg _) (mul_nonneg hbR_nn hn0))
                (hv_le (w + 2 * 7 ^ (L - 1))) (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hbR_nn hn0) hn1))
              (hv_le (w + 3 * 7 ^ (L - 1))) (Nat.cast_nonneg _)
                (mul_nonneg (mul_nonneg (mul_nonneg hbR_nn hn0) hn1) hn2))
            (hv_le (w + 4 * 7 ^ (L - 1))) (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hbR_nn hn0) hn1) hn2) hn3))
          (hv_le (w + 5 * 7 ^ (L - 1))) (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hbR_nn hn0) hn1) hn2) hn3) hn4))
        (hv_le (w + 6 * 7 ^ (L - 1))) (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hbR_nn hn0) hn1) hn2) hn3) hn4) hn5))
  obtain ⟨z, hz_pos, hz_supp, _, hcert⟩ :=
    universal_vTrunc7_bellman_engine_b37 hL hKc γ lam hlam_gt1 β hβ_nn hβ_pos htriples
  exact ⟨z, hz_pos, hz_supp, hcert⟩

-- Pure-kernel `rfl` zero-table `7x + 1` continuation packs (`27/100 -> 8/25 = 0.320`!)
private def pack7_L3_b37 : ℕ :=
  iter7Cold_b37 343 49 3 (pow7N_b37 145000) (pow7N_b37 100000) 81150 100000 6 2 7
private def pack7_L4a_b37 : ℕ :=
  iter7Cold_b37 2401 343 21 (pow7N_b37 145915) (pow7N_b37 100000) 80583 100000 5 5 6
private def pack7_L4b_b37 : ℕ :=
  iter7From_b37 2401 343 21 (pow7N_b37 147381) (pow7N_b37 100000) 80289 100000 5 5 pack7_L4a_b37 2
private def pack7_L4c_b37 : ℕ :=
  iter7From_b37 2401 343 21 (pow7N_b37 148538) (pow7N_b37 100000) 80090 100000 5 5 pack7_L4b_b37 3

private lemma cert7_all_b37 :
    (chk7One_b37 3 2 81708 140108 100000 7 pack7_L3_b37 &&
     chk7One_b37 3 2 81466 143735 100000 8 pack7_L3_b37 &&
     chk7One_b37 3 2 81208 144681 100000 8 pack7_L3_b37 &&
     chk7One_b37 3 2 81081 145605 100000 9 pack7_L3_b37 &&
     chk7One_b37 4 5 80583 145915 100000 8 pack7_L4a_b37 &&
     chk7One_b37 4 5 80289 147381 100000 8 pack7_L4b_b37 &&
     chk7One_b37 4 5 80090 148538 100000 9 pack7_L4c_b37) = true := rfl

private lemma pow7A_iv1_b37 : chkPowA_b37 81708 1001 100000 1000 29 100 = true := rfl
private lemma pow7B_iv1_b37 : chkPowB_b37 7 140108 1001 100000 1000 27 100 = true := rfl
private lemma pow7A_iv2_b37 : chkPowA_b37 81466 10005 100000 10000 59 200 = true := rfl
private lemma pow7B_iv2_b37 : chkPowB_b37 7 143735 10005 100000 10000 29 100 = true := rfl
private lemma pow7A_iv3_b37 : chkPowA_b37 81208 10002 100000 10000 3 10 = true := rfl
private lemma pow7B_iv3_b37 : chkPowB_b37 7 144681 10002 100000 10000 59 200 = true := rfl
private lemma pow7A_iv4_b37 : chkPowA_b37 81081 10001 100000 10000 75 248 = true := rfl
private lemma pow7B_iv4_b37 : chkPowB_b37 7 145605 10001 100000 10000 3 10 = true := rfl
private lemma pow7A_iv5_b37 : chkPowA_b37 80583 1001 100000 1000 31 100 = true := rfl
private lemma pow7B_iv5_b37 : chkPowB_b37 7 145915 1001 100000 1000 75 248 = true := rfl
private lemma pow7A_iv6_b37 : chkPowA_b37 80289 10005 100000 10000 79 250 = true := rfl
private lemma pow7B_iv6_b37 : chkPowB_b37 7 147381 10005 100000 10000 31 100 = true := rfl
private lemma pow7A_iv7_b37 : chkPowA_b37 80090 10002 100000 10000 8 25 = true := rfl
private lemma pow7B_iv7_b37 : chkPowB_b37 7 148538 10002 100000 10000 79 250 = true := rfl

/-- **Theorem 2 (`§2`, `[MW3B]` FIRST-EVER UNIVERSAL `∀ L ≥ 3` `vTrunc7` ACTIVE-ORBIT COLLAPSE &
UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `7x + 1` SUPER-EIGENVALUE ALL THE WAY TO `∀ γ ≤ 8/25 = 0.320`!)**:
1. Universal `∀ L ≥ 3` `7x + 1` Active-Orbit Doubling-Distance Collapse Theorem (`Act7 L`, `liftDist7`,
   `hitLift7`, `targetFiber7`, exact `7`-lift fiber permutation identity);
2. Universal `∀ L ≥ 3, K ≥ 1` `vTrunc7` Truncated Telescoping Bellman Engine (literal equality on
   `Q7 L \ Act7 L`, zero-loss extension to ALL `U7 L`);
3. Unconditional `L = 2` continuous ray `∀ γ ≤ 27/100`, `L = 3` (`3` fibers / `21` active states)
   shattering `3/10 = 0.300` & `75/248 > 0.302` across `[27/100, 75/248]`, and `L = 4` (`21` fibers /
   `147` active states) pushing all the way to `8/25 = 0.320` across `[75/248, 8/25]`;
4. **UNCONDITIONAL CONTINUOUS-RAY `7x + 1` SUPER-EIGENVALUE FOR ALL `γ ≤ 8/25 = 0.320`** (sharply
   contrasted against Theorem 1's universal all-`L` mean-field ceiling `[3/8, 1)`!). -/
theorem zero_table_universal_vtrunc7_collapse_and_continuous_ray_seven_x_plus_one_thirty_two :
    -- (1) Universal `∀ L ≥ 3` `7x + 1` Active-Orbit Doubling-Distance Collapse
    (∀ (L u : ℕ), 3 ≤ L → u ∈ Act7 L →
      (∀ r < 7, dblDist7 (oddLift7 L u r) = liftDist7 L u) ∧
      (∀ r < 7, hitLift7 L u r ∈ Act7 L) ∧
      (targetFiber7 L u < 7 ^ (L - 1) ∧
        (targetFiber7 L u % 49 = 4 ∨ targetFiber7 L u % 49 = 32 ∨ targetFiber7 L u % 49 = 39)) ∧
      (∀ f : ℕ → ℝ,
        f (hitLift7 L u 0) * f (hitLift7 L u 1) * f (hitLift7 L u 2) *
          f (hitLift7 L u 3) * f (hitLift7 L u 4) * f (hitLift7 L u 5) * f (hitLift7 L u 6) =
        f (targetFiber7 L u) * f (targetFiber7 L u + 7 ^ (L - 1)) *
          f (targetFiber7 L u + 2 * 7 ^ (L - 1)) * f (targetFiber7 L u + 3 * 7 ^ (L - 1)) *
          f (targetFiber7 L u + 4 * 7 ^ (L - 1)) * f (targetFiber7 L u + 5 * 7 ^ (L - 1)) *
          f (targetFiber7 L u + 6 * 7 ^ (L - 1)))) ∧
    -- (2) Universal `∀ L ≥ 3, K ≥ 1` `vTrunc7` Truncated Telescoping Bellman Engine
    (∀ (L K : ℕ) (γ lam : ℝ) (β : ℕ → ℝ),
      3 ≤ L → 1 ≤ K → 1 < lam → (∀ w, 0 ≤ β w) →
      (∀ w, w < 7 ^ (L - 1) → (w % 49 = 4 ∨ w % 49 = 32 ∨ w % 49 = 39) → 0 < β w) →
      (∀ w, w < 7 ^ (L - 1) → (w % 49 = 4 ∨ w % 49 = 32 ∨ w % 49 = 39) →
        (β w) ^ 7 ≤
          (((7 : ℝ) / 2) ^ γ / lam) ^ 7 *
            vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K w *
            vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 7 ^ (L - 1)) *
            vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 2 * 7 ^ (L - 1)) *
            vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 3 * 7 ^ (L - 1)) *
            vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 4 * 7 ^ (L - 1)) *
            vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 5 * 7 ^ (L - 1)) *
            vTrunc7 L ((2 : ℝ) ^ (-γ) / lam) β K (w + 6 * 7 ^ (L - 1))) →
      ∃ z : ℕ → ℝ, (∀ u ∈ Q7 L, 0 < z u) ∧ (∀ u, u ∉ Q7 L → z u = 0) ∧
        (∀ u ∈ Q7 L, ¬ (u % 49 = 4 ∨ u % 49 = 32 ∨ u % 49 = 39) →
          bellmanOp7 L γ geomMean7 z u = lam * z u) ∧
        (∀ u ∈ U7 L, lam * z u ≤ bellmanOp7 L γ geomMean7 z u)) ∧
    -- (3) Explicit zero-table `L = 3` (`[27/100, 75/248]`, shattering `3/10` & `0.302`) & `L = 4` (`[75/248, 8/25]`)
    ((∀ γ : ℝ, 27 / 100 ≤ γ → γ ≤ 75 / 248 →
        ∃ lam : ℝ, 1 < lam ∧ ∃ z : ℕ → ℝ, (∀ u ∈ Q7 3, 0 < z u) ∧ (∀ u, u ∉ Q7 3 → z u = 0) ∧
          ∀ u ∈ U7 3, lam * z u ≤ bellmanOp7 3 γ geomMean7 z u) ∧
      (∀ γ : ℝ, 75 / 248 ≤ γ → γ ≤ 8 / 25 →
        ∃ lam : ℝ, 1 < lam ∧ ∃ z : ℕ → ℝ, (∀ u ∈ Q7 4, 0 < z u) ∧ (∀ u, u ∉ Q7 4 → z u = 0) ∧
          ∀ u ∈ U7 4, lam * z u ≤ bellmanOp7 4 γ geomMean7 z u)) ∧
    -- (4) UNCONDITIONAL CONTINUOUS-RAY `7x + 1` SUPER-EIGENVALUE FOR ALL `γ ≤ 8/25 = 0.320`
    --     (+ contrast with universal ALL-`L` mean-field ceiling `[3/8, 1)`!)
    ((∀ γ : ℝ, γ ≤ 8 / 25 →
        ∃ L : ℕ, 2 ≤ L ∧ L ≤ 4 ∧ ∃ lam : ℝ, 1 < lam ∧
          ∃ z : ℕ → ℝ, (∀ u ∈ Q7 L, 0 < z u) ∧ (∀ u, u ∉ Q7 L → z u = 0) ∧
            ∀ u ∈ U7 L, lam * z u ≤ bellmanOp7 L γ geomMean7 z u) ∧
      (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 3 / 8 ≤ γ → γ < 1 →
        ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 7 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 7 L → v u = 0) ∧
          ∀ u ∈ QqSub 7 L, v u ≤ bellmanOpQSub 7 L γ v u)) := by
  have hall := cert7_all_b37
  simp only [Bool.and_eq_true] at hall
  have hc1 := hall.1.1.1.1.1.1
  have hc2 := hall.1.1.1.1.1.2
  have hc3 := hall.1.1.1.1.2
  have hc4 := hall.1.1.1.2
  have hc5 := hall.1.1.2
  have hc6 := hall.1.2
  have hc7 := hall.2
  have hL3 : ∀ γ : ℝ, 27 / 100 ≤ γ → γ ≤ 75 / 248 →
      ∃ lam : ℝ, 1 < lam ∧ ∃ z : ℕ → ℝ, (∀ u ∈ Q7 3, 0 < z u) ∧ (∀ u, u ∉ Q7 3 → z u = 0) ∧
        ∀ u ∈ U7 3, lam * z u ≤ bellmanOp7 3 γ geomMean7 z u := by
    intro γ hlo hhi
    by_cases h1 : γ ≤ 29 / 100
    · obtain ⟨z, hz, hs, hcert⟩ := universal_nat_pack7_interval_engine_b37
        (L := 3) (dF := 2) (aNum := 81708) (bNum := 140108) (S := 100000) (Kc := 7) (pack := pack7_L3_b37)
        (lamNum := 1001) (lamDen := 1000) (pLo := 27) (qLo := 100) (pHi := 29) (qHi := 100)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pow7A_iv1_b37 pow7B_iv1_b37 hc1 γ (by simpa using hlo) (by simpa using h1)
      exact ⟨1001 / 1000, by norm_num, z, hz, hs, by simpa using hcert⟩
    · by_cases h2 : γ ≤ 59 / 200
      · obtain ⟨z, hz, hs, hcert⟩ := universal_nat_pack7_interval_engine_b37
          (L := 3) (dF := 2) (aNum := 81466) (bNum := 143735) (S := 100000) (Kc := 8) (pack := pack7_L3_b37)
          (lamNum := 10005) (lamDen := 10000) (pLo := 29) (qLo := 100) (pHi := 59) (qHi := 200)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pow7A_iv2_b37 pow7B_iv2_b37 hc2 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
        exact ⟨10005 / 10000, by norm_num, z, hz, hs, by simpa using hcert⟩
      · by_cases h3 : γ ≤ 3 / 10
        · obtain ⟨z, hz, hs, hcert⟩ := universal_nat_pack7_interval_engine_b37
            (L := 3) (dF := 2) (aNum := 81208) (bNum := 144681) (S := 100000) (Kc := 8) (pack := pack7_L3_b37)
            (lamNum := 10002) (lamDen := 10000) (pLo := 59) (qLo := 200) (pHi := 3) (qHi := 10)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            pow7A_iv3_b37 pow7B_iv3_b37 hc3 γ (by simpa using le_of_not_ge h2) (by simpa using h3)
          exact ⟨10002 / 10000, by norm_num, z, hz, hs, by simpa using hcert⟩
        · obtain ⟨z, hz, hs, hcert⟩ := universal_nat_pack7_interval_engine_b37
            (L := 3) (dF := 2) (aNum := 81081) (bNum := 145605) (S := 100000) (Kc := 9) (pack := pack7_L3_b37)
            (lamNum := 10001) (lamDen := 10000) (pLo := 3) (qLo := 10) (pHi := 75) (qHi := 248)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            pow7A_iv4_b37 pow7B_iv4_b37 hc4 γ (by simpa using le_of_not_ge h3) (by simpa using hhi)
          exact ⟨10001 / 10000, by norm_num, z, hz, hs, by simpa using hcert⟩
  have hL4 : ∀ γ : ℝ, 75 / 248 ≤ γ → γ ≤ 8 / 25 →
      ∃ lam : ℝ, 1 < lam ∧ ∃ z : ℕ → ℝ, (∀ u ∈ Q7 4, 0 < z u) ∧ (∀ u, u ∉ Q7 4 → z u = 0) ∧
        ∀ u ∈ U7 4, lam * z u ≤ bellmanOp7 4 γ geomMean7 z u := by
    intro γ hlo hhi
    by_cases h1 : γ ≤ 31 / 100
    · obtain ⟨z, hz, hs, hcert⟩ := universal_nat_pack7_interval_engine_b37
        (L := 4) (dF := 5) (aNum := 80583) (bNum := 145915) (S := 100000) (Kc := 8) (pack := pack7_L4a_b37)
        (lamNum := 1001) (lamDen := 1000) (pLo := 75) (qLo := 248) (pHi := 31) (qHi := 100)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pow7A_iv5_b37 pow7B_iv5_b37 hc5 γ (by simpa using hlo) (by simpa using h1)
      exact ⟨1001 / 1000, by norm_num, z, hz, hs, by simpa using hcert⟩
    · by_cases h2 : γ ≤ 79 / 250
      · obtain ⟨z, hz, hs, hcert⟩ := universal_nat_pack7_interval_engine_b37
          (L := 4) (dF := 5) (aNum := 80289) (bNum := 147381) (S := 100000) (Kc := 8) (pack := pack7_L4b_b37)
          (lamNum := 10005) (lamDen := 10000) (pLo := 31) (qLo := 100) (pHi := 79) (qHi := 250)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pow7A_iv6_b37 pow7B_iv6_b37 hc6 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
        exact ⟨10005 / 10000, by norm_num, z, hz, hs, by simpa using hcert⟩
      · obtain ⟨z, hz, hs, hcert⟩ := universal_nat_pack7_interval_engine_b37
          (L := 4) (dF := 5) (aNum := 80090) (bNum := 148538) (S := 100000) (Kc := 9) (pack := pack7_L4c_b37)
          (lamNum := 10002) (lamDen := 10000) (pLo := 79) (qLo := 250) (pHi := 8) (qHi := 25)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pow7A_iv7_b37 pow7B_iv7_b37 hc7 γ (by simpa using le_of_not_ge h2) (by simpa using hhi)
        exact ⟨10002 / 10000, by norm_num, z, hz, hs, by simpa using hcert⟩
  refine ⟨fun L u hL hu => universal_active_orbit_collapse7_b37 hL hu,
    fun L K γ lam β hL hK hlam hnn hpos htrip =>
      universal_vTrunc7_bellman_engine_b37 hL hK γ lam hlam β hnn hpos htrip,
    ⟨hL3, hL4⟩, ⟨?_, fun L hL => (universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.2.1.2.2 L hL).2.2.1⟩⟩
  intro γ hγ
  by_cases h27 : γ ≤ 27 / 100
  · obtain ⟨z, hz, hs, hcert⟩ := seven_x_plus_one_L2_unbounded_ray_b37 γ h27
    exact ⟨2, le_rfl, by decide, 1001 / 1000, by norm_num, z, hz, hs, hcert⟩
  · by_cases h75 : γ ≤ 75 / 248
    · obtain ⟨lam, hlam, z, hz, hs, hcert⟩ := hL3 γ (le_of_not_ge h27) h75
      exact ⟨3, by decide, by decide, lam, hlam, z, hz, hs, hcert⟩
    · obtain ⟨lam, hlam, z, hz, hs, hcert⟩ := hL4 γ (le_of_not_ge h75) hγ
      exact ⟨4, by decide, le_rfl, lam, hlam, z, hz, hs, hcert⟩


/-! ============================================================================================
    §3. `[MW3B + MX3B]` Multi-Grid Top-Down Continuation Zero-Table `3x + 1` `L = 7` Bellman Engine
        & Unconditional Continuous-Ray Exponential `L^q` Blowup ALL THE WAY TO `∀ γ ≤ 93/100 = 0.930`!
    ============================================================================================ -/

private def dblDist3N_b37 (u : ℕ) : ℕ :=
  match Nat.mod u 9 with
  | 2 => 0 | 8 => 0 | 1 => 1 | 4 => 1 | 5 => 2 | 7 => 3 | _ => 0

private def actGap3N_b37 (u : ℕ) : ℕ :=
  if Nat.beq (Nat.mod u 9) 2 then 2 else 4

private def actIdxToU3_b37 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 9 (Nat.div i 2)) (if Nat.beq (Nat.mod i 2) 0 then 2 else 8)

private def uToActIdx3_b37 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 2 (Nat.div u 9)) (if Nat.beq (Nat.mod u 9) 2 then 0 else 1)

private def nextU3N_b37 (M u : ℕ) : ℕ :=
  Nat.mod (Nat.mul u (Nat.pow 2 (actGap3N_b37 u))) M

private def vTerm3N_b37 (M Mp aNum S pack u e : ℕ) : ℕ :=
  let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 3) Mp
  let ld := dblDist3N_b37 w0
  Nat.div
    (Nat.mul (Nat.pow aNum (Nat.add e ld))
      (getP_b37 pack (uToActIdx3_b37 (Nat.mod (Nat.mod (Nat.mul w0 (Nat.pow 2 ld)) M) Mp))))
    (Nat.pow S (Nat.add e ld))

private def vTrunc3Nat_b37 (M Mp aNum S pack : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, e, u =>
      Nat.add (vTerm3N_b37 M Mp aNum S pack u e)
        (vTrunc3Nat_b37 M Mp aNum S pack K (Nat.add e (actGap3N_b37 u)) (nextU3N_b37 M u))

private def vSum3_3_b37 (M Mp aNum S pack u0 e0 : ℕ) : ℕ :=
  let u1 := nextU3N_b37 M u0; let e1 := Nat.add e0 (actGap3N_b37 u0)
  Nat.add (vTerm3N_b37 M Mp aNum S pack u0 e0)
    (Nat.add (vTerm3N_b37 M Mp aNum S pack u1 e1)
      (vTerm3N_b37 M Mp aNum S pack (nextU3N_b37 M u1) (Nat.add e1 (actGap3N_b37 u1))))

private def vFast7_3_b37 (M Mp aNum S pack u0 : ℕ) : ℕ :=
  let u1 := nextU3N_b37 M u0; let u2 := nextU3N_b37 M u1; let u3 := nextU3N_b37 M u2
  let e3 := Nat.add (actGap3N_b37 u0) (Nat.add (actGap3N_b37 u1) (actGap3N_b37 u2))
  let u4 := nextU3N_b37 M u3; let u5 := nextU3N_b37 M u4; let u6 := nextU3N_b37 M u5
  let e6 := Nat.add e3 (Nat.add (actGap3N_b37 u3) (Nat.add (actGap3N_b37 u4) (actGap3N_b37 u5)))
  Nat.add (Nat.add (vSum3_3_b37 M Mp aNum S pack u0 0) (vSum3_3_b37 M Mp aNum S pack u3 e3))
    (vTerm3N_b37 M Mp aNum S pack u6 e6)

private def pow3N_b37 (x : ℕ) : ℕ :=
  Nat.mul (Nat.mul x x) x

private def guess3_b37 (n : ℕ) : ℕ :=
  if Nat.blt n (pow3N_b37 200000) then
    if Nat.blt n (pow3N_b37 120000) then 120000 else 200000
  else
    if Nat.blt n (pow3N_b37 360000) then 360000 else 700000

private def n3s_b37 (n x : ℕ) : ℕ :=
  let x' := if Nat.beq x 0 then 1 else x
  Nat.div (Nat.add (Nat.mul 2 x') (Nat.div n (Nat.mul x' x'))) 3

private def icbrt1_b37 (n x0 : ℕ) : ℕ :=
  let x := n3s_b37 n (if Nat.blt x0 10000 then 10000 else x0)
  if Nat.ble (pow3N_b37 x) n then (if Nat.beq x 0 then 1 else x)
  else (if Nat.ble x 1 then 1 else Nat.sub x 1)

private def icbrt2_b37 (n x0 : ℕ) : ℕ :=
  icbrt1_b37 n (n3s_b37 n (if Nat.blt x0 10000 then 10000 else x0))

private def step3_b37 (M Mp Nf b3 S3 aNum S dF isF pack : ℕ) : ℕ :=
  if Nat.beq pack 0 then 0 else
  buildP_b37 (fun wi =>
    if Nat.blt wi Nf then
      let w := actIdxToU3_b37 wi
      let p := Nat.div (Nat.mul (Nat.mul (Nat.mul b3
        (vFast7_3_b37 M Mp aNum S pack w))
        (vFast7_3_b37 M Mp aNum S pack (Nat.add w Mp)))
        (vFast7_3_b37 M Mp aNum S pack (Nat.add w (Nat.mul 2 Mp)))) S3
      if Nat.beq isF 1 then icbrt2_b37 p (guess3_b37 p) else icbrt1_b37 p (getP_b37 pack wi)
    else 0) dF 0

private def iter3From_b37 (M Mp Nf b3 S3 aNum S dF p0 : ℕ) : ℕ → ℕ
  | 0 => p0
  | n + 1 => step3_b37 M Mp Nf b3 S3 aNum S dF 0 (iter3From_b37 M Mp Nf b3 S3 aNum S dF p0 n)

private def iter3Cold_b37 (M Mp Nf b3 S3 aNum S dF : ℕ) : ℕ → ℕ
  | 0 => buildP_b37 (fun wi => if Nat.blt wi Nf then S else 0) dF 0
  | 1 => step3_b37 M Mp Nf b3 S3 aNum S dF 1 (iter3Cold_b37 M Mp Nf b3 S3 aNum S dF 0)
  | n + 2 => step3_b37 M Mp Nf b3 S3 aNum S dF 0 (iter3Cold_b37 M Mp Nf b3 S3 aNum S dF (n + 1))

private def lift3_b37 (MpOld NfNew dF pOld : ℕ) : ℕ :=
  if Nat.beq pOld 0 then 0 else
  buildP_b37 (fun wi =>
    if Nat.blt wi NfNew then
      getP_b37 pOld (uToActIdx3_b37 (Nat.mod (actIdxToU3_b37 wi) MpOld))
    else 0) dF 0

private def chk3One_b37 (L dF aNum bNum S Kc pack : ℕ) : Bool :=
  if Nat.beq pack 0 then false else
  let M := Nat.pow 3 L; let Mp := Nat.pow 3 (Nat.sub L 1); let Nf := Nat.mul 2 (Nat.pow 3 (Nat.sub L 3))
  let b3 := pow3N_b37 bNum; let S3 := pow3N_b37 S
  allP_b37 (fun wi =>
    if Nat.blt wi Nf then
      let w := actIdxToU3_b37 wi; let bw := getP_b37 pack wi
      Nat.blt 0 bw && Nat.ble (Nat.mul S3 (pow3N_b37 bw))
        (Nat.mul (Nat.mul (Nat.mul b3
          (vTrunc3Nat_b37 M Mp aNum S pack Kc 0 w))
          (vTrunc3Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w Mp)))
          (vTrunc3Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 2 Mp))))
    else true) dF 0

private lemma dblDist3N_eq_b37 (u : ℕ) : dblDist3N_b37 u = dblDist3 u := rfl

private lemma actGap3N_eq_b37 (u : ℕ) : actGap3N_b37 u = actGap3 u := by
  unfold actGap3N_b37 actGap3
  change (if Nat.beq (u % 9) 2 = true then 2 else 4) = if u % 9 = 2 then 2 else 4
  have hr : u % 9 < 9 := Nat.mod_lt u (by decide)
  set r := u % 9
  interval_cases r <;> rfl

private lemma nextU3N_eq_nextAct3_b37 (L u : ℕ) :
    nextU3N_b37 (3 ^ L) u = nextAct3 L u := by
  unfold nextU3N_b37 nextAct3
  rw [actGap3N_eq_b37]
  have hgp : 1 ≤ actGap3 u := by unfold actGap3; split_ifs <;> omega
  exact (dbl_iter_eq_mul_pow_mod_b37 (actGap3 u) u hgp).symm

private lemma targetFiber3_eq_nat_b37 {L : ℕ} (hL : 2 ≤ L) (u : ℕ) :
    let M := 3 ^ L
    let Mp := 3 ^ (L - 1)
    let w0 := ((2 * u - 1) / 3) % Mp
    let ld := dblDist3 w0
    ((w0 * 2 ^ ld) % M) % Mp = targetFiber3 L u := by
  dsimp only
  unfold targetFiber3 hitLift3 liftDist3 oddLift3 oddBase3 dbl3
  simp only [zero_mul, add_zero]
  have hMp_lt : 3 ^ (L - 1) < 3 ^ L := Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega)
  have hw0_lt : ((2 * u - 1) / 3) % 3 ^ (L - 1) < 3 ^ L :=
    lt_trans (Nat.mod_lt _ (pow_pos (by decide : 0 < 3) (L - 1))) hMp_lt
  rw [dbl_iter_eq_mul_pow_mod_of_lt_b37 _ hw0_lt]

private lemma vTrunc3Nat_le_vTrunc3_b37 {L aNum S : ℕ} (hL : 2 ≤ L) (hS : 0 < S) (pack : ℕ) :
    ∀ (K e u : ℕ),
      (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack K e u : ℝ) ≤
        ((aNum : ℝ) / (S : ℝ)) ^ e *
          vTrunc3 L ((aNum : ℝ) / (S : ℝ)) (fun w => (getP_b37 pack (uToActIdx3_b37 w) : ℝ)) K u := by
  intro K
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  induction K with
  | zero => intro e u; simp [vTrunc3Nat_b37, vTrunc3]
  | succ K ih =>
    intro e u
    unfold vTrunc3Nat_b37 vTrunc3
    have hterm :
        (vTerm3N_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack u e : ℝ) ≤
          ((aNum : ℝ) / (S : ℝ)) ^ e *
            (((aNum : ℝ) / (S : ℝ)) ^ liftDist3 L u *
              (getP_b37 pack (uToActIdx3_b37 (targetFiber3 L u)) : ℝ)) := by
      unfold vTerm3N_b37; dsimp only
      have hld : dblDist3N_b37 (((2 * u - 1) / 3) % 3 ^ (L - 1)) = liftDist3 L u := by
        unfold liftDist3 oddLift3 oddBase3; simp [dblDist3N_eq_b37]
      have htf : ((((2 * u - 1) / 3) % 3 ^ (L - 1) * 2 ^ dblDist3N_b37 (((2 * u - 1) / 3) % 3 ^ (L - 1))) %
          3 ^ L) % 3 ^ (L - 1) = targetFiber3 L u := by
        rw [dblDist3N_eq_b37]; exact targetFiber3_eq_nat_b37 hL u
      have hdiv_le :
          ((Nat.div (Nat.mul (Nat.pow aNum (Nat.add e (liftDist3 L u)))
              (getP_b37 pack (uToActIdx3_b37 (targetFiber3 L u))))
              (Nat.pow S (Nat.add e (liftDist3 L u))) : ℕ) : ℝ) ≤
            ((Nat.mul (Nat.pow aNum (Nat.add e (liftDist3 L u)))
              (getP_b37 pack (uToActIdx3_b37 (targetFiber3 L u))) : ℕ) : ℝ) /
            ((Nat.pow S (Nat.add e (liftDist3 L u)) : ℕ) : ℝ) := Nat.cast_div_le
      change ((Nat.div (Nat.mul (Nat.pow aNum (Nat.add e (dblDist3N_b37 (((2 * u - 1) / 3) % 3 ^ (L - 1)))))
          (getP_b37 pack (uToActIdx3_b37 ((((2 * u - 1) / 3) % 3 ^ (L - 1) *
            2 ^ dblDist3N_b37 (((2 * u - 1) / 3) % 3 ^ (L - 1))) % 3 ^ L % 3 ^ (L - 1)))))
          (Nat.pow S (Nat.add e (dblDist3N_b37 (((2 * u - 1) / 3) % 3 ^ (L - 1))))) : ℕ) : ℝ) ≤ _
      rw [htf, hld]
      refine le_trans hdiv_le ?_
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.add_eq, Nat.pow_eq, Nat.mul_eq]
      rw [pow_add, pow_add, div_pow, div_pow]
      field_simp [ne_of_gt hSR]; exact le_rfl
    have hrec' :
        (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap3N_b37 u)) (nextU3N_b37 (3 ^ L) u) : ℝ) ≤
          ((aNum : ℝ) / (S : ℝ)) ^ e *
            (((aNum : ℝ) / (S : ℝ)) ^ actGap3 u *
              vTrunc3 L ((aNum : ℝ) / (S : ℝ)) (fun w => (getP_b37 pack (uToActIdx3_b37 w) : ℝ)) K
                (nextAct3 L u)) := by
      have he_eq : Nat.add e (actGap3N_b37 u) = e + actGap3 u := by
        change e + actGap3N_b37 u = e + actGap3 u; rw [actGap3N_eq_b37]
      rw [he_eq, nextU3N_eq_nextAct3_b37 L u, ← mul_assoc, ← pow_add]
      exact ih (e + actGap3 u) (nextAct3 L u)
    have hadd : (Nat.add (vTerm3N_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack u e)
        (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap3N_b37 u)) (nextU3N_b37 (3 ^ L) u)) : ℝ) =
        (vTerm3N_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack u e : ℝ) +
        (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap3N_b37 u)) (nextU3N_b37 (3 ^ L) u) : ℝ) := by exact_mod_cast rfl
    rw [hadd, mul_add]
    linarith only [hterm, hrec']

private lemma vTrunc3_nonneg_b37 {L : ℕ} {a : ℝ} (ha : 0 ≤ a) {β : ℕ → ℝ} (hβ : ∀ w, 0 ≤ β w) :
    ∀ K u, 0 ≤ vTrunc3 L a β K u := by
  intro K
  induction K with
  | zero => intro u; simp [vTrunc3]
  | succ K ih =>
    intro u; unfold vTrunc3
    exact add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ _)) (mul_nonneg (pow_nonneg ha _) (ih _))

private lemma vTrunc3_mono_a_b37 {L : ℕ} {a1 a2 : ℝ} (ha1 : 0 ≤ a1) (h12 : a1 ≤ a2)
    {β : ℕ → ℝ} (hβ : ∀ w, 0 ≤ β w) :
    ∀ K u, vTrunc3 L a1 β K u ≤ vTrunc3 L a2 β K u := by
  intro K
  have ha2 : 0 ≤ a2 := le_trans ha1 h12
  induction K with
  | zero => intro u; simp [vTrunc3]
  | succ K ih =>
    intro u; unfold vTrunc3
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha1 h12 _) (hβ _))
      (mul_le_mul (pow_le_pow_left₀ ha1 h12 _) (ih _) (vTrunc3_nonneg_b37 ha1 hβ K _) (pow_nonneg ha2 _))

private lemma actIdxToU3_uToActIdx3_b37 {L w : ℕ} (hL : 3 ≤ L) (hw : w < 3 ^ (L - 1))
    (hmod : w % 9 = 2 ∨ w % 9 = 8) :
    uToActIdx3_b37 w < 2 * 3 ^ (L - 3) ∧ actIdxToU3_b37 (uToActIdx3_b37 w) = w := by
  have hpow : 3 ^ (L - 1) = 9 * 3 ^ (L - 3) := by
    have he : L - 1 = (L - 3) + 2 := by omega
    rw [he, pow_add]; ring
  have hq : w / 9 < 3 ^ (L - 3) := by omega
  unfold uToActIdx3_b37 actIdxToU3_b37
  rcases hmod with h2 | h8
  · have h2' : Nat.mod w 9 = 2 := h2
    have hb2 : Nat.beq 2 2 = true := rfl
    have hb0 : Nat.beq 0 0 = true := rfl
    rw [h2', hb2]; simp only [↓reduceIte]
    have hdiv2 : Nat.div (Nat.add (Nat.mul 2 (Nat.div w 9)) 0) 2 = w / 9 := by
      change (2 * (w / 9) + 0) / 2 = w / 9; omega
    have hmod2 : Nat.mod (Nat.add (Nat.mul 2 (Nat.div w 9)) 0) 2 = 0 := by
      change (2 * (w / 9) + 0) % 2 = 0; omega
    refine ⟨by change 2 * (w / 9) + 0 < 2 * 3 ^ (L - 3); omega, ?_⟩
    rw [hdiv2, hmod2, hb0]; simp only [↓reduceIte]; change 9 * (w / 9) + 2 = w; omega
  · have h8' : Nat.mod w 9 = 8 := h8
    have hne : Nat.beq 8 2 = false := rfl
    rw [h8', hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hdiv2 : Nat.div (Nat.add (Nat.mul 2 (Nat.div w 9)) 1) 2 = w / 9 := by
      change (2 * (w / 9) + 1) / 2 = w / 9; omega
    have hmod2 : Nat.mod (Nat.add (Nat.mul 2 (Nat.div w 9)) 1) 2 = 1 := by
      change (2 * (w / 9) + 1) % 2 = 1; omega
    have hne1 : Nat.beq 1 0 = false := rfl
    refine ⟨by change 2 * (w / 9) + 1 < 2 * 3 ^ (L - 3); omega, ?_⟩
    rw [hdiv2, hmod2, hne1]; simp only [Bool.false_eq_true, ↓reduceIte]; change 9 * (w / 9) + 8 = w; omega

private lemma pow3N_eq_b37 (x : ℕ) : pow3N_b37 x = x ^ 3 := by
  unfold pow3N_b37; change x * x * x = x ^ 3; ring

private lemma universal_nat_pack3_interval_engine_b37
    {L dF aNum bNum S Kc pack lamNum lamDen pLo qLo pHi qHi : ℕ}
    (hL : 3 ≤ L) (hKc : 1 ≤ Kc) (hS : 0 < S)
    (hlam : lamDen < lamNum) (hlamDen : 0 < lamDen)
    (hqLo : 0 < qLo) (hqHi : 0 < qHi)
    (hdF : 2 * 3 ^ (L - 3) ≤ 2 ^ dF)
    (hpowA : chkPowA_b37 aNum lamNum S lamDen pHi qHi = true)
    (hpowB : chkPowB_b37 3 bNum lamNum S lamDen pLo qLo = true)
    (hchk : chk3One_b37 L dF aNum bNum S Kc pack = true)
    (γ : ℝ) (hlo : (pLo : ℝ) / (qLo : ℝ) ≤ γ) (hhi : γ ≤ (pHi : ℝ) / (qHi : ℝ)) :
    ∃ z : ℕ → ℝ, (∀ u ∈ U3 L, 0 < z u) ∧
      (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) →
        bellmanOp L γ geomMean3 z u = ((lamNum : ℝ) / (lamDen : ℝ)) * z u) ∧
      (∀ u ∈ U3 L, ((lamNum : ℝ) / (lamDen : ℝ)) * z u ≤ bellmanOp L γ geomMean3 z u) := by
  set lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
  have hlamDenR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have hlamNum_pos : 0 < lamNum := by omega
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam]; rw [one_lt_div hlamDenR]; exact_mod_cast hlam
  have hlam_pos : 0 < lam := by linarith only [hlam_gt1]
  set β : ℕ → ℝ := fun w => (getP_b37 pack (uToActIdx3_b37 w) : ℝ)
  have hβ_nn : ∀ w, 0 ≤ β w := fun w => Nat.cast_nonneg _
  have ha_le : (aNum : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-γ) / lam :=
    le_trans (nat_pow_le_two_neg_rpow_div_b37 hS hlamNum_pos hlamDen hqHi hpowA)
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hhi])) (le_of_lt hlam_pos))
  have hb_le : (bNum : ℝ) / (S : ℝ) ≤ ((3 : ℝ) / 2) ^ γ / lam :=
    le_trans (nat_pow_le_div_rpow_div_b37 (by decide) hS hlamNum_pos hlamDen hqLo hpowB)
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo) (le_of_lt hlam_pos))
  have hall_nat : ∀ wi : ℕ, wi < 2 * 3 ^ (L - 3) →
      let w := actIdxToU3_b37 wi
      let bw := getP_b37 pack wi
      0 < bw ∧
      S ^ 3 * bw ^ 3 ≤
        bNum ^ 3 *
          vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 w *
          vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 3 ^ (L - 1)) *
          vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 3 ^ (L - 1)) := by
    intro wi hwi
    unfold chk3One_b37 at hchk
    by_cases h0 : Nat.beq pack 0 = true
    · simp [h0] at hchk
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
      have hspec := allP_spec_b37 _ dF 0 hchk wi (Nat.zero_le wi) (by omega)
      have hltb : Nat.blt wi (Nat.mul 2 (Nat.pow 3 (Nat.sub L 3))) = true := Nat.blt_eq.mpr hwi
      simp only [hltb, ↓reduceIte, Bool.and_eq_true] at hspec
      refine ⟨Nat.blt_eq.mp hspec.1, ?_⟩
      have hle := Nat.le_of_ble_eq_true hspec.2
      rw [← pow3N_eq_b37 S, ← pow3N_eq_b37 (getP_b37 pack wi), ← pow3N_eq_b37 bNum]
      exact hle
  have hβ_pos : ∀ w, w < 3 ^ (L - 1) → (w % 9 = 2 ∨ w % 9 = 8) → 0 < β w := by
    intro w hw hmod
    obtain ⟨hwi, _⟩ := actIdxToU3_uToActIdx3_b37 hL hw hmod
    dsimp only [β]; exact_mod_cast (hall_nat (uToActIdx3_b37 w) hwi).1
  have htriples : ∀ w, w < 3 ^ (L - 1) → (w % 9 = 2 ∨ w % 9 = 8) →
      (β w) ^ 3 ≤
        (((3 : ℝ) / 2) ^ γ / lam) ^ 3 *
          vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β Kc w *
          vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 3 ^ (L - 1)) *
          vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 2 * 3 ^ (L - 1)) := by
    intro w hw hmod
    obtain ⟨hwi, hact⟩ := actIdxToU3_uToActIdx3_b37 hL hw hmod
    have hnat := (hall_nat (uToActIdx3_b37 w) hwi).2
    rw [hact] at hnat
    have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hnatR : ((S : ℝ) ^ 3) * (β w) ^ 3 ≤
        ((bNum : ℝ) ^ 3) *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 3 ^ (L - 1)) : ℝ) *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 3 ^ (L - 1)) : ℝ) := by
      dsimp only [β]; exact_mod_cast hnat
    have hdivR : (β w) ^ 3 ≤
        ((bNum : ℝ) / (S : ℝ)) ^ 3 *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 3 ^ (L - 1)) : ℝ) *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 3 ^ (L - 1)) : ℝ) := by
      have hS3 : (0 : ℝ) < (S : ℝ) ^ 3 := pow_pos hSR 3
      rw [div_pow]
      have hlhs : (bNum : ℝ) ^ 3 / (S : ℝ) ^ 3 *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 3 ^ (L - 1)) : ℝ) *
          (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 3 ^ (L - 1)) : ℝ) =
          ((bNum : ℝ) ^ 3 *
            (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
            (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 3 ^ (L - 1)) : ℝ) *
            (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 3 ^ (L - 1)) : ℝ)) /
            (S : ℝ) ^ 3 := by ring
      rw [hlhs, le_div_iff₀ hS3]; linarith only [hnatR]
    have ha0_nn : (0 : ℝ) ≤ (aNum : ℝ) / (S : ℝ) := by positivity
    have ha_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-γ) / lam := le_trans ha0_nn ha_le
    have hb0_nn : (0 : ℝ) ≤ (bNum : ℝ) / (S : ℝ) := by positivity
    have hv_le : ∀ u : ℕ,
        (vTrunc3Nat_b37 (3 ^ L) (3 ^ (L - 1)) aNum S pack Kc 0 u : ℝ) ≤
          vTrunc3 L ((2 : ℝ) ^ (-γ) / lam) β Kc u := fun u => by
      have h1 := vTrunc3Nat_le_vTrunc3_b37 (L := L) (aNum := aNum) (by omega) hS pack Kc 0 u
      simp only [pow_zero, one_mul] at h1
      exact le_trans h1 (vTrunc3_mono_a_b37 ha0_nn ha_le hβ_nn Kc u)
    have hb3 : ((bNum : ℝ) / (S : ℝ)) ^ 3 ≤ (((3 : ℝ) / 2) ^ γ / lam) ^ 3 :=
      pow_le_pow_left₀ hb0_nn hb_le 3
    have hbR_nn : 0 ≤ (((3 : ℝ) / 2) ^ γ / lam) ^ 3 := pow_nonneg (le_trans hb0_nn hb_le) 3
    have hn0 := vTrunc3_nonneg_b37 (L := L) ha_nn hβ_nn Kc w
    have hn1 := vTrunc3_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 3 ^ (L - 1))
    exact le_trans hdivR
      (mul_le_mul
        (mul_le_mul
          (mul_le_mul hb3 (hv_le w) (Nat.cast_nonneg _) hbR_nn)
          (hv_le (w + 3 ^ (L - 1))) (Nat.cast_nonneg _) (mul_nonneg hbR_nn hn0))
        (hv_le (w + 2 * 3 ^ (L - 1))) (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hbR_nn hn0) hn1))
  exact unconditional_zero_table_continuous_ray_eighty_six_shattering_kl84.2.1 L Kc γ lam β
    hL hKc hlam_gt1 hβ_nn hβ_pos htriples

private lemma geomMean3_super_eig_to_kappaQ_b37 {L : ℕ} (hL : 2 ≤ L) {γ lam : ℝ}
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
    have h2 : (0 : ℝ) < ((3 : ℝ) / 2) ^ γ / 3 :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) γ) (by norm_num)
    linarith only [h1, h2]
  have hlam_pos : 0 < lam := by linarith only [hlam]
  set dbar : ℝ := Real.log (h3 γ / lam)
  have hpois : ∀ u ∈ U3 L,
      (0 : ℝ) - pbKernelOp L γ z (fun _ => 0) u ≤ dbar - pbDefect L γ z u := by
    intro u hu
    have hK0 : pbKernelOp L γ z (fun _ => 0) u = 0 := by unfold pbKernelOp; split_ifs <;> ring
    rw [hK0, sub_zero]
    unfold pbDefect dbar
    rw [Real.log_div (ne_of_gt hh3_pos) (ne_of_gt hlam_pos)]
    have hdiv : lam ≤ bellmanOp L γ geomMean3 z u / z u := (le_div_iff₀ (hz u hu)).mpr (hcert u hu)
    have hlog : Real.log lam ≤ Real.log (bellmanOp L γ geomMean3 z u / z u) :=
      Real.log_le_log hlam_pos hdiv
    linarith only [hlog]
  have hexp : 1 < h3 γ * Real.exp (-dbar) := by
    dsimp only [dbar]
    rw [Real.exp_neg, Real.exp_log (div_pos hh3_pos hlam_pos)]
    have heq : h3 γ * (h3 γ / lam)⁻¹ = lam := by field_simp [ne_of_gt hh3_pos]
    rw [heq]; exact hlam
  exact exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2 hL γ dbar hz hpois hexp

-- Pure-kernel `rfl` zero-table multi-grid top-down continuation `3x + 1` `L = 7` chain (`183/200 -> 93/100`!)
private def pack3_6_b37 : ℕ :=
  iter3Cold_b37 729 243 54 (pow3N_b37 145786) (pow3N_b37 100000) 52485 100000 6 6
private def pack3_1_b37 : ℕ :=
  iter3From_b37 2187 729 162 (pow3N_b37 145786) (pow3N_b37 100000) 52485 100000 8
    (lift3_b37 243 162 8 pack3_6_b37) 9
private def pack3_2_b37 : ℕ :=
  iter3From_b37 2187 729 162 (pow3N_b37 145772) (pow3N_b37 100000) 52494 100000 8 pack3_1_b37 1
private def pack3_3_b37 : ℕ :=
  iter3From_b37 2187 729 162 (pow3N_b37 145682) (pow3N_b37 100000) 52502 100000 8 pack3_2_b37 4
private def pack3_4_b37 : ℕ :=
  iter3From_b37 2187 729 162 (pow3N_b37 145505) (pow3N_b37 100000) 52558 100000 8 pack3_3_b37 5
private def pack3_5_b37 : ℕ :=
  iter3From_b37 2187 729 162 (pow3N_b37 145211) (pow3N_b37 100000) 52667 100000 8 pack3_4_b37 5
private def pack3_6p_b37 : ℕ :=
  iter3From_b37 2187 729 162 (pow3N_b37 144916) (pow3N_b37 100000) 52850 100000 8 pack3_5_b37 4

private lemma cert3_L7_all_b37 :
    (chk3One_b37 7 8 52485 145786 100000 14 pack3_1_b37 &&
     chk3One_b37 7 8 52494 145772 100000 14 pack3_2_b37 &&
     chk3One_b37 7 8 52502 145682 100000 13 pack3_3_b37 &&
     chk3One_b37 7 8 52558 145505 100000 12 pack3_4_b37 &&
     chk3One_b37 7 8 52667 145211 100000 11 pack3_5_b37 &&
     chk3One_b37 7 8 52850 144916 100000 11 pack3_6p_b37) = true := rfl

private lemma pow3A_iv1_b37 : chkPowA_b37 52485 100001 100000 100000 93 100 = true := rfl
private lemma pow3B_iv1_b37 : chkPowB_b37 3 145786 100001 100000 100000 225 242 = true := rfl
private lemma pow3A_iv2_b37 : chkPowA_b37 52494 100001 100000 100000 225 242 = true := rfl
private lemma pow3B_iv2_b37 : chkPowB_b37 3 145772 100001 100000 100000 211 227 = true := rfl
private lemma pow3A_iv3_b37 : chkPowA_b37 52502 100001 100000 100000 211 227 = true := rfl
private lemma pow3B_iv3_b37 : chkPowB_b37 3 145682 100001 100000 100000 116 125 = true := rfl
private lemma pow3A_iv4_b37 : chkPowA_b37 52558 100001 100000 100000 116 125 = true := rfl
private lemma pow3B_iv4_b37 : chkPowB_b37 3 145505 100001 100000 100000 37 40 = true := rfl
private lemma pow3A_iv5_b37 : chkPowA_b37 52667 100001 100000 100000 37 40 = true := rfl
private lemma pow3B_iv5_b37 : chkPowB_b37 3 145211 100001 100000 100000 23 25 = true := rfl
private lemma pow3A_iv6_b37 : chkPowA_b37 52850 100001 100000 100000 23 25 = true := rfl
private lemma pow3B_iv6_b37 : chkPowB_b37 3 144916 100001 100000 100000 183 200 = true := rfl

/-- **Theorem 3 (`§3`, `[MW3B + MX3B]` ZERO-TABLE CONTINUOUS-RAY `3x + 1` `L = 7` EXPONENTIAL `L^q`
BLOWUP ALL THE WAY TO `∀ γ ≤ 93/100 = 0.930` — MATCHING STAGE `629`'S TABLE RECORD WITH ZERO TABLES!)**:
1. Multi-grid top-down continuation pure-kernel `rfl` `L = 7` (`162` fibers / `486` active states)
   strict super-eigenvalue across `[183/200, 93/100]` (`λ = 100001/100000`, ZERO finite tables!);
2. **UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `3x + 1` EXPONENTIAL `L^q` BLOWUP ACROSS THE ENTIRE
   UNBOUNDED RAY `∀ γ ≤ 93/100 = 0.930`** (`+0.090` above Krasikov–Lagarias 2003 `0.84` — stitched
   seamlessly onto Stage `669`'s `∀ γ ≤ 183/200`);
3. Contrasted sharply with Theorem 1's universal all-`L` (`∀ L ≥ 2`) mean-field ceiling on `(1, 2)`! -/
theorem zero_table_continuous_ray_three_x_plus_one_ninety_three_blowup :
    -- (1) Explicit zero-table `L = 7` (`486` active states) strict super-eigenvalue across `[183/200, 93/100]`
    (∀ γ : ℝ, 183 / 200 ≤ γ → γ ≤ 93 / 100 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U3 7, 0 < z u) ∧
        ∀ u ∈ U3 7, (100001 / 100000 : ℝ) * z u ≤ bellmanOp 7 γ geomMean3 z u) ∧
    -- (2) UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `3x + 1` EXPONENTIAL `L^q` BLOWUP FOR ALL `γ ≤ 93/100`!
    (∀ γ : ℝ, γ ≤ 93 / 100 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 7 ∧
        ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          (∀ k : ℕ, L ≤ k →
            (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
          (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    -- (3) Contrast with universal ALL-`L` (`∀ L ≥ 2`) impossibility on `(1, 2)`
    (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 1 < γ → γ < 2 →
      ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 3 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 3 L → v u = 0) ∧
        ∀ u ∈ QqSub 3 L, v u ≤ bellmanOpQSub 3 L γ v u) := by
  have hall := cert3_L7_all_b37
  simp only [Bool.and_eq_true] at hall
  have hc1 := hall.1.1.1.1.1
  have hc2 := hall.1.1.1.1.2
  have hc3 := hall.1.1.1.2
  have hc4 := hall.1.1.2
  have hc5 := hall.1.2
  have hc6 := hall.2
  have hL7 : ∀ γ : ℝ, 183 / 200 ≤ γ → γ ≤ 93 / 100 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U3 7, 0 < z u) ∧
        ∀ u ∈ U3 7, (100001 / 100000 : ℝ) * z u ≤ bellmanOp 7 γ geomMean3 z u := by
    intro γ hlo hhi
    by_cases h1 : γ ≤ 23 / 25
    · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack3_interval_engine_b37
        (L := 7) (dF := 8) (aNum := 52850) (bNum := 144916) (S := 100000) (Kc := 11) (pack := pack3_6p_b37)
        (lamNum := 100001) (lamDen := 100000) (pLo := 183) (qLo := 200) (pHi := 23) (qHi := 25)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pow3A_iv6_b37 pow3B_iv6_b37 hc6 γ (by simpa using hlo) (by simpa using h1)
      exact ⟨z, hz, by simpa using hcert⟩
    · by_cases h2 : γ ≤ 37 / 40
      · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack3_interval_engine_b37
          (L := 7) (dF := 8) (aNum := 52667) (bNum := 145211) (S := 100000) (Kc := 11) (pack := pack3_5_b37)
          (lamNum := 100001) (lamDen := 100000) (pLo := 23) (qLo := 25) (pHi := 37) (qHi := 40)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pow3A_iv5_b37 pow3B_iv5_b37 hc5 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
        exact ⟨z, hz, by simpa using hcert⟩
      · by_cases h3 : γ ≤ 116 / 125
        · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack3_interval_engine_b37
            (L := 7) (dF := 8) (aNum := 52558) (bNum := 145505) (S := 100000) (Kc := 12) (pack := pack3_4_b37)
            (lamNum := 100001) (lamDen := 100000) (pLo := 37) (qLo := 40) (pHi := 116) (qHi := 125)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            pow3A_iv4_b37 pow3B_iv4_b37 hc4 γ (by simpa using le_of_not_ge h2) (by simpa using h3)
          exact ⟨z, hz, by simpa using hcert⟩
        · by_cases h4 : γ ≤ 211 / 227
          · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack3_interval_engine_b37
              (L := 7) (dF := 8) (aNum := 52502) (bNum := 145682) (S := 100000) (Kc := 13) (pack := pack3_3_b37)
              (lamNum := 100001) (lamDen := 100000) (pLo := 116) (qLo := 125) (pHi := 211) (qHi := 227)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              pow3A_iv3_b37 pow3B_iv3_b37 hc3 γ (by simpa using le_of_not_ge h3) (by simpa using h4)
            exact ⟨z, hz, by simpa using hcert⟩
          · by_cases h5 : γ ≤ 225 / 242
            · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack3_interval_engine_b37
                (L := 7) (dF := 8) (aNum := 52494) (bNum := 145772) (S := 100000) (Kc := 14) (pack := pack3_2_b37)
                (lamNum := 100001) (lamDen := 100000) (pLo := 211) (qLo := 227) (pHi := 225) (qHi := 242)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                pow3A_iv2_b37 pow3B_iv2_b37 hc2 γ (by simpa using le_of_not_ge h4) (by simpa using h5)
              exact ⟨z, hz, by simpa using hcert⟩
            · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack3_interval_engine_b37
                (L := 7) (dF := 8) (aNum := 52485) (bNum := 145786) (S := 100000) (Kc := 14) (pack := pack3_1_b37)
                (lamNum := 100001) (lamDen := 100000) (pLo := 225) (qLo := 242) (pHi := 93) (qHi := 100)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                pow3A_iv1_b37 pow3B_iv1_b37 hc1 γ (by simpa using le_of_not_ge h5) (by simpa using hhi)
              exact ⟨z, hz, by simpa using hcert⟩
  refine ⟨hL7, ?_, fun L hL =>
    (universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.2.1.2.2 L hL).1⟩
  intro γ hγ
  by_cases h915 : γ ≤ 183 / 200
  · obtain ⟨L, hL2, hL6, s, hs, C, hC, r, hr, hg, hkap⟩ :=
      zero_table_continuous_ray_three_x_plus_one_ninety_one_five_blowup.2.2 γ h915
    exact ⟨L, hL2, by omega, s, hs, C, hC, r, hr, hg, hkap⟩
  · obtain ⟨z, hz, hcert⟩ := hL7 γ (le_of_not_ge h915) hγ
    exact ⟨7, by decide, le_rfl,
      geomMean3_super_eig_to_kappaQ_b37 (L := 7) (by decide) (by norm_num) hz hcert⟩

/-! ============================================================================================
    §4. `[MW3B + MX3B]` Multi-Grid Top-Down Continuation Zero-Table `5x + 1` `L = 5` Bellman Engine
        & Unconditional Continuous-Ray Super-Eigenvalue ALL THE WAY TO `∀ γ ≤ 11/20 = 0.550`!
    ============================================================================================ -/

private def dblDist5N_b37 (u : ℕ) : ℕ :=
  match Nat.mod u 25 with
  | 3 => 0 | 8 => 0 | 18 => 0 | 23 => 0
  | 4 => 1 | 9 => 1 | 14 => 1 | 24 => 1
  | 2 => 2 | 7 => 2 | 12 => 2 | 17 => 2
  | 1 => 3 | 6 => 3 | 16 => 3 | 21 => 3
  | 13 => 4 | 19 => 5 | 22 => 6 | 11 => 7
  | _ => 0

private def actGap5N_b37 (u : ℕ) : ℕ :=
  if Nat.beq (Nat.mod u 25) 18 then 8 else 4

private def actIdxToU5_b37 (i : ℕ) : ℕ :=
  Nat.add (Nat.mul 25 (Nat.div i 4)) (match Nat.mod i 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23)

private def uToActIdx5_b37 (u : ℕ) : ℕ :=
  Nat.add (Nat.mul 4 (Nat.div u 25)) (match Nat.mod u 25 with | 3 => 0 | 8 => 1 | 18 => 2 | _ => 3)

private def nextU5N_b37 (M u : ℕ) : ℕ :=
  Nat.mod (Nat.mul u (Nat.pow 2 (actGap5N_b37 u))) M

private def vTerm5N_b37 (M Mp aNum S pack u e : ℕ) : ℕ :=
  let w0 := Nat.mod (Nat.div (Nat.sub (Nat.mul 2 u) 1) 5) Mp
  let ld := dblDist5N_b37 w0
  Nat.div
    (Nat.mul (Nat.pow aNum (Nat.add e ld))
      (getP_b37 pack (uToActIdx5_b37 (Nat.mod (Nat.mod (Nat.mul w0 (Nat.pow 2 ld)) M) Mp))))
    (Nat.pow S (Nat.add e ld))

private def vTrunc5Nat_b37 (M Mp aNum S pack : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | K + 1, e, u =>
      Nat.add (vTerm5N_b37 M Mp aNum S pack u e)
        (vTrunc5Nat_b37 M Mp aNum S pack K (Nat.add e (actGap5N_b37 u)) (nextU5N_b37 M u))

private def vSum3_5_b37 (M Mp aNum S pack u0 e0 : ℕ) : ℕ :=
  let u1 := nextU5N_b37 M u0; let e1 := Nat.add e0 (actGap5N_b37 u0)
  Nat.add (vTerm5N_b37 M Mp aNum S pack u0 e0)
    (Nat.add (vTerm5N_b37 M Mp aNum S pack u1 e1)
      (vTerm5N_b37 M Mp aNum S pack (nextU5N_b37 M u1) (Nat.add e1 (actGap5N_b37 u1))))

private def vFast6_5_b37 (M Mp aNum S pack u0 : ℕ) : ℕ :=
  let u1 := nextU5N_b37 M u0; let u2 := nextU5N_b37 M u1; let u3 := nextU5N_b37 M u2
  let e3 := Nat.add (actGap5N_b37 u0) (Nat.add (actGap5N_b37 u1) (actGap5N_b37 u2))
  Nat.add (vSum3_5_b37 M Mp aNum S pack u0 0) (vSum3_5_b37 M Mp aNum S pack u3 e3)

private def pow5N_b37 (x : ℕ) : ℕ :=
  let x2 := Nat.mul x x; Nat.mul (Nat.mul x2 x2) x

private def guess5_b37 (n : ℕ) : ℕ :=
  if Nat.blt n (pow5N_b37 200000) then
    if Nat.blt n (pow5N_b37 120000) then 120000 else 200000
  else
    if Nat.blt n (pow5N_b37 400000) then 400000 else 800000

private def n5s_b37 (n x : ℕ) : ℕ :=
  let x' := if Nat.beq x 0 then 1 else x; let x2 := Nat.mul x' x'
  Nat.div (Nat.add (Nat.mul 4 x') (Nat.div n (Nat.mul x2 x2))) 5

private def i5rt1_b37 (n x0 : ℕ) : ℕ :=
  let x := n5s_b37 n (if Nat.blt x0 10000 then 10000 else x0)
  if Nat.ble (pow5N_b37 x) n then (if Nat.beq x 0 then 1 else x)
  else (if Nat.ble x 1 then 1 else Nat.sub x 1)

private def i5rt2_b37 (n x0 : ℕ) : ℕ :=
  i5rt1_b37 n (n5s_b37 n (if Nat.blt x0 10000 then 10000 else x0))

private def step5_b37 (M Mp Nf b5 S5 aNum S dF isF pack : ℕ) : ℕ :=
  if Nat.beq pack 0 then 0 else
  buildP_b37 (fun wi =>
    if Nat.blt wi Nf then
      let w := actIdxToU5_b37 wi
      let q := Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b5
        (vFast6_5_b37 M Mp aNum S pack w))
        (vFast6_5_b37 M Mp aNum S pack (Nat.add w Mp)))
        (vFast6_5_b37 M Mp aNum S pack (Nat.add w (Nat.mul 2 Mp))))
        (vFast6_5_b37 M Mp aNum S pack (Nat.add w (Nat.mul 3 Mp))))
        (vFast6_5_b37 M Mp aNum S pack (Nat.add w (Nat.mul 4 Mp)))) S5
      if Nat.beq isF 1 then i5rt2_b37 q (guess5_b37 q) else i5rt1_b37 q (getP_b37 pack wi)
    else 0) dF 0

private def iter5From_b37 (M Mp Nf b5 S5 aNum S dF p0 : ℕ) : ℕ → ℕ
  | 0 => p0
  | n + 1 => step5_b37 M Mp Nf b5 S5 aNum S dF 0 (iter5From_b37 M Mp Nf b5 S5 aNum S dF p0 n)

private def iter5Cold_b37 (M Mp Nf b5 S5 aNum S dF : ℕ) : ℕ → ℕ
  | 0 => buildP_b37 (fun wi => if Nat.blt wi Nf then S else 0) dF 0
  | 1 => step5_b37 M Mp Nf b5 S5 aNum S dF 1 (iter5Cold_b37 M Mp Nf b5 S5 aNum S dF 0)
  | n + 2 => step5_b37 M Mp Nf b5 S5 aNum S dF 0 (iter5Cold_b37 M Mp Nf b5 S5 aNum S dF (n + 1))

private def lift5_b37 (MpOld NfNew dF pOld : ℕ) : ℕ :=
  if Nat.beq pOld 0 then 0 else
  buildP_b37 (fun wi =>
    if Nat.blt wi NfNew then
      getP_b37 pOld (uToActIdx5_b37 (Nat.mod (actIdxToU5_b37 wi) MpOld))
    else 0) dF 0

private def chk5One_b37 (L dF aNum bNum S Kc pack : ℕ) : Bool :=
  if Nat.beq pack 0 then false else
  let M := Nat.pow 5 L; let Mp := Nat.pow 5 (Nat.sub L 1); let Nf := Nat.mul 4 (Nat.pow 5 (Nat.sub L 3))
  let b5 := pow5N_b37 bNum; let S5 := pow5N_b37 S
  allP_b37 (fun wi =>
    if Nat.blt wi Nf then
      let w := actIdxToU5_b37 wi; let bw := getP_b37 pack wi
      Nat.blt 0 bw && Nat.ble (Nat.mul S5 (pow5N_b37 bw))
        (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul b5
          (vTrunc5Nat_b37 M Mp aNum S pack Kc 0 w))
          (vTrunc5Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w Mp)))
          (vTrunc5Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 2 Mp))))
          (vTrunc5Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 3 Mp))))
          (vTrunc5Nat_b37 M Mp aNum S pack Kc 0 (Nat.add w (Nat.mul 4 Mp))))
    else true) dF 0

private lemma dblDist5N_eq_b37 (u : ℕ) : dblDist5N_b37 u = dblDist5 u := rfl

private lemma actGap5N_eq_b37 (u : ℕ) : actGap5N_b37 u = actGap5 u := by
  unfold actGap5N_b37 actGap5
  change (if Nat.beq (u % 25) 18 = true then 8 else 4) = if u % 25 = 18 then 8 else 4
  have hr : u % 25 < 25 := Nat.mod_lt u (by decide)
  set r := u % 25
  interval_cases r <;> rfl

private lemma nextU5N_eq_nextAct5_b37 (L u : ℕ) :
    nextU5N_b37 (5 ^ L) u = nextAct5 L u := by
  unfold nextU5N_b37 nextAct5
  rw [actGap5N_eq_b37]
  have hgp : 1 ≤ actGap5 u := by unfold actGap5; split_ifs <;> omega
  exact (dbl_iter_eq_mul_pow_mod_b37 (actGap5 u) u hgp).symm

private lemma targetFiber5_eq_nat_b37 {L : ℕ} (hL : 2 ≤ L) (u : ℕ) :
    let M := 5 ^ L
    let Mp := 5 ^ (L - 1)
    let w0 := ((2 * u - 1) / 5) % Mp
    let ld := dblDist5 w0
    ((w0 * 2 ^ ld) % M) % Mp = targetFiber5 L u := by
  dsimp only
  unfold targetFiber5 hitLift5 liftDist5 oddLift5 dbl5
  simp only [zero_mul, add_zero]
  have hMp_lt : 5 ^ (L - 1) < 5 ^ L := Nat.pow_lt_pow_right (by decide : 1 < 5) (by omega)
  have hw0_lt : ((2 * u - 1) / 5) % 5 ^ (L - 1) < 5 ^ L :=
    lt_trans (Nat.mod_lt _ (pow_pos (by decide : 0 < 5) (L - 1))) hMp_lt
  rw [dbl_iter_eq_mul_pow_mod_of_lt_b37 _ hw0_lt]

private lemma vTrunc5Nat_le_vTrunc5_b37 {L aNum S : ℕ} (hL : 2 ≤ L) (hS : 0 < S) (pack : ℕ) :
    ∀ (K e u : ℕ),
      (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack K e u : ℝ) ≤
        ((aNum : ℝ) / (S : ℝ)) ^ e *
          vTrunc5 L ((aNum : ℝ) / (S : ℝ)) (fun w => (getP_b37 pack (uToActIdx5_b37 w) : ℝ)) K u := by
  intro K
  have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
  induction K with
  | zero => intro e u; simp [vTrunc5Nat_b37, vTrunc5]
  | succ K ih =>
    intro e u
    unfold vTrunc5Nat_b37 vTrunc5
    have hterm :
        (vTerm5N_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack u e : ℝ) ≤
          ((aNum : ℝ) / (S : ℝ)) ^ e *
            (((aNum : ℝ) / (S : ℝ)) ^ liftDist5 L u *
              (getP_b37 pack (uToActIdx5_b37 (targetFiber5 L u)) : ℝ)) := by
      unfold vTerm5N_b37; dsimp only
      have hld : dblDist5N_b37 (((2 * u - 1) / 5) % 5 ^ (L - 1)) = liftDist5 L u := by
        unfold liftDist5 oddLift5; simp [dblDist5N_eq_b37]
      have htf : ((((2 * u - 1) / 5) % 5 ^ (L - 1) * 2 ^ dblDist5N_b37 (((2 * u - 1) / 5) % 5 ^ (L - 1))) %
          5 ^ L) % 5 ^ (L - 1) = targetFiber5 L u := by
        rw [dblDist5N_eq_b37]; exact targetFiber5_eq_nat_b37 hL u
      have hdiv_le :
          ((Nat.div (Nat.mul (Nat.pow aNum (Nat.add e (liftDist5 L u)))
              (getP_b37 pack (uToActIdx5_b37 (targetFiber5 L u))))
              (Nat.pow S (Nat.add e (liftDist5 L u))) : ℕ) : ℝ) ≤
            ((Nat.mul (Nat.pow aNum (Nat.add e (liftDist5 L u)))
              (getP_b37 pack (uToActIdx5_b37 (targetFiber5 L u))) : ℕ) : ℝ) /
            ((Nat.pow S (Nat.add e (liftDist5 L u)) : ℕ) : ℝ) := Nat.cast_div_le
      change ((Nat.div (Nat.mul (Nat.pow aNum (Nat.add e (dblDist5N_b37 (((2 * u - 1) / 5) % 5 ^ (L - 1)))))
          (getP_b37 pack (uToActIdx5_b37 ((((2 * u - 1) / 5) % 5 ^ (L - 1) *
            2 ^ dblDist5N_b37 (((2 * u - 1) / 5) % 5 ^ (L - 1))) % 5 ^ L % 5 ^ (L - 1)))))
          (Nat.pow S (Nat.add e (dblDist5N_b37 (((2 * u - 1) / 5) % 5 ^ (L - 1))))) : ℕ) : ℝ) ≤ _
      rw [htf, hld]
      refine le_trans hdiv_le ?_
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.add_eq, Nat.pow_eq, Nat.mul_eq]
      rw [pow_add, pow_add, div_pow, div_pow]
      field_simp [ne_of_gt hSR]; exact le_rfl
    have hrec' :
        (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap5N_b37 u)) (nextU5N_b37 (5 ^ L) u) : ℝ) ≤
          ((aNum : ℝ) / (S : ℝ)) ^ e *
            (((aNum : ℝ) / (S : ℝ)) ^ actGap5 u *
              vTrunc5 L ((aNum : ℝ) / (S : ℝ)) (fun w => (getP_b37 pack (uToActIdx5_b37 w) : ℝ)) K
                (nextAct5 L u)) := by
      have he_eq : Nat.add e (actGap5N_b37 u) = e + actGap5 u := by
        change e + actGap5N_b37 u = e + actGap5 u; rw [actGap5N_eq_b37]
      rw [he_eq, nextU5N_eq_nextAct5_b37 L u, ← mul_assoc, ← pow_add]
      exact ih (e + actGap5 u) (nextAct5 L u)
    have hadd : (Nat.add (vTerm5N_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack u e)
        (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap5N_b37 u)) (nextU5N_b37 (5 ^ L) u)) : ℝ) =
        (vTerm5N_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack u e : ℝ) +
        (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack K
          (Nat.add e (actGap5N_b37 u)) (nextU5N_b37 (5 ^ L) u) : ℝ) := by exact_mod_cast rfl
    rw [hadd, mul_add]
    linarith only [hterm, hrec']

private lemma vTrunc5_nonneg_b37 {L : ℕ} {a : ℝ} (ha : 0 ≤ a) {β : ℕ → ℝ} (hβ : ∀ w, 0 ≤ β w) :
    ∀ K u, 0 ≤ vTrunc5 L a β K u := by
  intro K
  induction K with
  | zero => intro u; simp [vTrunc5]
  | succ K ih =>
    intro u; unfold vTrunc5
    exact add_nonneg (mul_nonneg (pow_nonneg ha _) (hβ _)) (mul_nonneg (pow_nonneg ha _) (ih _))

private lemma vTrunc5_mono_a_b37 {L : ℕ} {a1 a2 : ℝ} (ha1 : 0 ≤ a1) (h12 : a1 ≤ a2)
    {β : ℕ → ℝ} (hβ : ∀ w, 0 ≤ β w) :
    ∀ K u, vTrunc5 L a1 β K u ≤ vTrunc5 L a2 β K u := by
  intro K
  have ha2 : 0 ≤ a2 := le_trans ha1 h12
  induction K with
  | zero => intro u; simp [vTrunc5]
  | succ K ih =>
    intro u; unfold vTrunc5
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha1 h12 _) (hβ _))
      (mul_le_mul (pow_le_pow_left₀ ha1 h12 _) (ih _) (vTrunc5_nonneg_b37 ha1 hβ K _) (pow_nonneg ha2 _))

private lemma actIdxToU5_uToActIdx5_b37 {L w : ℕ} (hL : 3 ≤ L) (hw : w < 5 ^ (L - 1))
    (hmod : w % 25 = 3 ∨ w % 25 = 8 ∨ w % 25 = 18 ∨ w % 25 = 23) :
    uToActIdx5_b37 w < 4 * 5 ^ (L - 3) ∧ actIdxToU5_b37 (uToActIdx5_b37 w) = w := by
  have hpow : 5 ^ (L - 1) = 25 * 5 ^ (L - 3) := by
    have he : L - 1 = (L - 3) + 2 := by omega
    rw [he, pow_add]; ring
  have hq : w / 25 < 5 ^ (L - 3) := by omega
  unfold uToActIdx5_b37 actIdxToU5_b37
  rcases hmod with h3 | h8 | h18 | h23
  · have hm : Nat.mod w 25 = 3 := h3
    rw [hm]
    have hd : (4 * (w / 25) + 0) / 4 = w / 25 := by omega
    have hmo : (4 * (w / 25) + 0) % 4 = 0 := by omega
    refine ⟨by change 4 * (w / 25) + 0 < 4 * 5 ^ (L - 3); omega, ?_⟩
    change 25 * ((4 * (w / 25) + 0) / 4) +
      (match (4 * (w / 25) + 0) % 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23) = w
    rw [hd, hmo]; change 25 * (w / 25) + 3 = w; omega
  · have hm : Nat.mod w 25 = 8 := h8
    rw [hm]
    have hd : (4 * (w / 25) + 1) / 4 = w / 25 := by omega
    have hmo : (4 * (w / 25) + 1) % 4 = 1 := by omega
    refine ⟨by change 4 * (w / 25) + 1 < 4 * 5 ^ (L - 3); omega, ?_⟩
    change 25 * ((4 * (w / 25) + 1) / 4) +
      (match (4 * (w / 25) + 1) % 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23) = w
    rw [hd, hmo]; change 25 * (w / 25) + 8 = w; omega
  · have hm : Nat.mod w 25 = 18 := h18
    rw [hm]
    have hd : (4 * (w / 25) + 2) / 4 = w / 25 := by omega
    have hmo : (4 * (w / 25) + 2) % 4 = 2 := by omega
    refine ⟨by change 4 * (w / 25) + 2 < 4 * 5 ^ (L - 3); omega, ?_⟩
    change 25 * ((4 * (w / 25) + 2) / 4) +
      (match (4 * (w / 25) + 2) % 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23) = w
    rw [hd, hmo]; change 25 * (w / 25) + 18 = w; omega
  · have hm : Nat.mod w 25 = 23 := h23
    rw [hm]
    have hd : (4 * (w / 25) + 3) / 4 = w / 25 := by omega
    have hmo : (4 * (w / 25) + 3) % 4 = 3 := by omega
    refine ⟨by change 4 * (w / 25) + 3 < 4 * 5 ^ (L - 3); omega, ?_⟩
    change 25 * ((4 * (w / 25) + 3) / 4) +
      (match (4 * (w / 25) + 3) % 4 with | 0 => 3 | 1 => 8 | 2 => 18 | _ => 23) = w
    rw [hd, hmo]; change 25 * (w / 25) + 23 = w; omega

private lemma pow5N_eq_b37 (x : ℕ) : pow5N_b37 x = x ^ 5 := by
  unfold pow5N_b37; change (x * x) * (x * x) * x = x ^ 5; ring

private lemma universal_nat_pack5_interval_engine_b37
    {L dF aNum bNum S Kc pack lamNum lamDen pLo qLo pHi qHi : ℕ}
    (hL : 3 ≤ L) (hKc : 1 ≤ Kc) (hS : 0 < S)
    (hlam : lamDen < lamNum) (hlamDen : 0 < lamDen)
    (hqLo : 0 < qLo) (hqHi : 0 < qHi)
    (hdF : 4 * 5 ^ (L - 3) ≤ 2 ^ dF)
    (hpowA : chkPowA_b37 aNum lamNum S lamDen pHi qHi = true)
    (hpowB : chkPowB_b37 5 bNum lamNum S lamDen pLo qLo = true)
    (hchk : chk5One_b37 L dF aNum bNum S Kc pack = true)
    (γ : ℝ) (hlo : (pLo : ℝ) / (qLo : ℝ) ≤ γ) (hhi : γ ≤ (pHi : ℝ) / (qHi : ℝ)) :
    ∃ z : ℕ → ℝ, (∀ u ∈ U5 L, 0 < z u) ∧
      (∀ u ∈ U5 L, ¬ (u % 5 = 3 ∧ u % 25 ≠ 13) →
        bellmanOp5 L γ geomMean5 z u = ((lamNum : ℝ) / (lamDen : ℝ)) * z u) ∧
      (∀ u ∈ U5 L, ((lamNum : ℝ) / (lamDen : ℝ)) * z u ≤ bellmanOp5 L γ geomMean5 z u) := by
  set lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
  have hlamDenR : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hlamDen
  have hlamNum_pos : 0 < lamNum := by omega
  have hlam_gt1 : 1 < lam := by
    dsimp only [lam]; rw [one_lt_div hlamDenR]; exact_mod_cast hlam
  have hlam_pos : 0 < lam := by linarith only [hlam_gt1]
  set β : ℕ → ℝ := fun w => (getP_b37 pack (uToActIdx5_b37 w) : ℝ)
  have hβ_nn : ∀ w, 0 ≤ β w := fun w => Nat.cast_nonneg _
  have ha_le : (aNum : ℝ) / (S : ℝ) ≤ (2 : ℝ) ^ (-γ) / lam :=
    le_trans (nat_pow_le_two_neg_rpow_div_b37 hS hlamNum_pos hlamDen hqHi hpowA)
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hhi])) (le_of_lt hlam_pos))
  have hb_le : (bNum : ℝ) / (S : ℝ) ≤ ((5 : ℝ) / 2) ^ γ / lam :=
    le_trans (nat_pow_le_div_rpow_div_b37 (by decide) hS hlamNum_pos hlamDen hqLo hpowB)
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo) (le_of_lt hlam_pos))
  have hall_nat : ∀ wi : ℕ, wi < 4 * 5 ^ (L - 3) →
      let w := actIdxToU5_b37 wi
      let bw := getP_b37 pack wi
      0 < bw ∧
      S ^ 5 * bw ^ 5 ≤
        bNum ^ 5 *
          vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 w *
          vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 5 ^ (L - 1)) *
          vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 5 ^ (L - 1)) *
          vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 5 ^ (L - 1)) *
          vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 5 ^ (L - 1)) := by
    intro wi hwi
    unfold chk5One_b37 at hchk
    by_cases h0 : Nat.beq pack 0 = true
    · simp [h0] at hchk
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hchk
      have hspec := allP_spec_b37 _ dF 0 hchk wi (Nat.zero_le wi) (by omega)
      have hltb : Nat.blt wi (Nat.mul 4 (Nat.pow 5 (Nat.sub L 3))) = true := Nat.blt_eq.mpr hwi
      simp only [hltb, ↓reduceIte, Bool.and_eq_true] at hspec
      refine ⟨Nat.blt_eq.mp hspec.1, ?_⟩
      have hle := Nat.le_of_ble_eq_true hspec.2
      rw [← pow5N_eq_b37 S, ← pow5N_eq_b37 (getP_b37 pack wi), ← pow5N_eq_b37 bNum]
      exact hle
  have hβ_pos : ∀ w, w < 5 ^ (L - 1) →
      (w % 25 = 3 ∨ w % 25 = 8 ∨ w % 25 = 18 ∨ w % 25 = 23) → 0 < β w := by
    intro w hw hmod
    obtain ⟨hwi, _⟩ := actIdxToU5_uToActIdx5_b37 hL hw hmod
    dsimp only [β]; exact_mod_cast (hall_nat (uToActIdx5_b37 w) hwi).1
  have htriples : ∀ w, w < 5 ^ (L - 1) →
      (w % 25 = 3 ∨ w % 25 = 8 ∨ w % 25 = 18 ∨ w % 25 = 23) →
      (β w) ^ 5 ≤
        (((5 : ℝ) / 2) ^ γ / lam) ^ 5 *
          vTrunc5 L ((2 : ℝ) ^ (-γ) / lam) β Kc w *
          vTrunc5 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 5 ^ (L - 1)) *
          vTrunc5 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 2 * 5 ^ (L - 1)) *
          vTrunc5 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 3 * 5 ^ (L - 1)) *
          vTrunc5 L ((2 : ℝ) ^ (-γ) / lam) β Kc (w + 4 * 5 ^ (L - 1)) := by
    intro w hw hmod
    obtain ⟨hwi, hact⟩ := actIdxToU5_uToActIdx5_b37 hL hw hmod
    have hnat := (hall_nat (uToActIdx5_b37 w) hwi).2
    rw [hact] at hnat
    have hSR : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hnatR : ((S : ℝ) ^ 5) * (β w) ^ 5 ≤
        ((bNum : ℝ) ^ 5) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 5 ^ (L - 1)) : ℝ) := by
      dsimp only [β]; exact_mod_cast hnat
    have hdivR : (β w) ^ 5 ≤
        ((bNum : ℝ) / (S : ℝ)) ^ 5 *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 5 ^ (L - 1)) : ℝ) := by
      have hS5 : (0 : ℝ) < (S : ℝ) ^ 5 := pow_pos hSR 5
      rw [div_pow]
      have hlhs : (bNum : ℝ) ^ 5 / (S : ℝ) ^ 5 *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 5 ^ (L - 1)) : ℝ) *
          (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 5 ^ (L - 1)) : ℝ) =
          ((bNum : ℝ) ^ 5 *
            (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 w : ℝ) *
            (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 5 ^ (L - 1)) : ℝ) *
            (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 2 * 5 ^ (L - 1)) : ℝ) *
            (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 3 * 5 ^ (L - 1)) : ℝ) *
            (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 (w + 4 * 5 ^ (L - 1)) : ℝ)) /
            (S : ℝ) ^ 5 := by ring
      rw [hlhs, le_div_iff₀ hS5]; linarith only [hnatR]
    have ha0_nn : (0 : ℝ) ≤ (aNum : ℝ) / (S : ℝ) := by positivity
    have ha_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-γ) / lam := le_trans ha0_nn ha_le
    have hb0_nn : (0 : ℝ) ≤ (bNum : ℝ) / (S : ℝ) := by positivity
    have hv_le : ∀ u : ℕ,
        (vTrunc5Nat_b37 (5 ^ L) (5 ^ (L - 1)) aNum S pack Kc 0 u : ℝ) ≤
          vTrunc5 L ((2 : ℝ) ^ (-γ) / lam) β Kc u := fun u => by
      have h1 := vTrunc5Nat_le_vTrunc5_b37 (L := L) (aNum := aNum) (by omega) hS pack Kc 0 u
      simp only [pow_zero, one_mul] at h1
      exact le_trans h1 (vTrunc5_mono_a_b37 ha0_nn ha_le hβ_nn Kc u)
    have hb5 : ((bNum : ℝ) / (S : ℝ)) ^ 5 ≤ (((5 : ℝ) / 2) ^ γ / lam) ^ 5 :=
      pow_le_pow_left₀ hb0_nn hb_le 5
    have hbR_nn : 0 ≤ (((5 : ℝ) / 2) ^ γ / lam) ^ 5 := pow_nonneg (le_trans hb0_nn hb_le) 5
    have hn0 := vTrunc5_nonneg_b37 (L := L) ha_nn hβ_nn Kc w
    have hn1 := vTrunc5_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 5 ^ (L - 1))
    have hn2 := vTrunc5_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 2 * 5 ^ (L - 1))
    have hn3 := vTrunc5_nonneg_b37 (L := L) ha_nn hβ_nn Kc (w + 3 * 5 ^ (L - 1))
    exact le_trans hdivR
      (mul_le_mul
        (mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul hb5 (hv_le w) (Nat.cast_nonneg _) hbR_nn)
              (hv_le (w + 5 ^ (L - 1))) (Nat.cast_nonneg _) (mul_nonneg hbR_nn hn0))
            (hv_le (w + 2 * 5 ^ (L - 1))) (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hbR_nn hn0) hn1))
          (hv_le (w + 3 * 5 ^ (L - 1))) (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hbR_nn hn0) hn1) hn2))
        (hv_le (w + 4 * 5 ^ (L - 1))) (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hbR_nn hn0) hn1) hn2) hn3))
  exact zero_table_universal_vtrunc5_collapse_and_continuous_ray_five_x_plus_one_fifty_three.2.1
    L Kc γ lam β hL hKc hlam_gt1 hβ_nn hβ_pos htriples

-- Pure-kernel `rfl` zero-table multi-grid top-down continuation `5x + 1` `L = 5` chain (`53/100 -> 11/20`!)
private def pack5_4_b37 : ℕ :=
  iter5Cold_b37 625 125 20 (pow5N_b37 165461) (pow5N_b37 100000) 68301 100000 5 6
private def pack5_0_b37 : ℕ :=
  lift5_b37 125 100 7 pack5_4_b37
private def pack5_1_b37 : ℕ :=
  iter5From_b37 3125 625 100 (pow5N_b37 165461) (pow5N_b37 100000) 68301 100000 7 pack5_0_b37 10
private def pack5_2_b37 : ℕ :=
  iter5From_b37 3125 625 100 (pow5N_b37 165363) (pow5N_b37 100000) 68320 100000 7 pack5_1_b37 2
private def pack5_3_b37 : ℕ :=
  iter5From_b37 3125 625 100 (pow5N_b37 165221) (pow5N_b37 100000) 68351 100000 7 pack5_2_b37 2
private def pack5_4p_b37 : ℕ :=
  iter5From_b37 3125 625 100 (pow5N_b37 165011) (pow5N_b37 100000) 68396 100000 7 pack5_3_b37 2
private def pack5_5_b37 : ℕ :=
  iter5From_b37 3125 625 100 (pow5N_b37 164768) (pow5N_b37 100000) 68462 100000 7 pack5_4p_b37 1
private def pack5_6_b37 : ℕ :=
  iter5From_b37 3125 625 100 (pow5N_b37 164014) (pow5N_b37 100000) 68538 100000 7 pack5_5_b37 3
private def pack5_7_b37 : ℕ :=
  iter5From_b37 3125 625 100 (pow5N_b37 163265) (pow5N_b37 100000) 68776 100000 7 pack5_6_b37 3

private lemma cert5_L5_all_b37 :
    (chk5One_b37 5 7 68301 165461 100000 11 pack5_1_b37 &&
     chk5One_b37 5 7 68320 165363 100000 10 pack5_2_b37 &&
     chk5One_b37 5 7 68351 165221 100000 10 pack5_3_b37 &&
     chk5One_b37 5 7 68396 165011 100000 10 pack5_4p_b37 &&
     chk5One_b37 5 7 68462 164768 100000 10 pack5_5_b37 &&
     chk5One_b37 5 7 68538 164014 100000 9 pack5_6_b37 &&
     chk5One_b37 5 7 68776 163265 100000 9 pack5_7_b37 &&
     chk5One_b37 5 7 69015 162518 100000 8 pack5_7_b37) = true := rfl

private lemma pow5A_iv1_b37 : chkPowA_b37 68301 100001 100000 100000 11 20 = true := rfl
private lemma pow5B_iv1_b37 : chkPowB_b37 5 165461 100001 100000 100000 133 242 = true := rfl
private lemma pow5A_iv2_b37 : chkPowA_b37 68320 100001 100000 100000 133 242 = true := rfl
private lemma pow5B_iv2_b37 : chkPowB_b37 5 165363 100001 100000 100000 129 235 = true := rfl
private lemma pow5A_iv3_b37 : chkPowA_b37 68351 100001 100000 100000 129 235 = true := rfl
private lemma pow5B_iv3_b37 : chkPowB_b37 5 165221 100001 100000 100000 137 250 = true := rfl
private lemma pow5A_iv4_b37 : chkPowA_b37 68396 100001 100000 100000 137 250 = true := rfl
private lemma pow5B_iv4_b37 : chkPowB_b37 5 165011 100001 100000 100000 129 236 = true := rfl
private lemma pow5A_iv5_b37 : chkPowA_b37 68462 100001 100000 100000 129 236 = true := rfl
private lemma pow5B_iv5_b37 : chkPowB_b37 5 164768 100001 100000 100000 109 200 = true := rfl
private lemma pow5A_iv6_b37 : chkPowA_b37 68538 100001 100000 100000 109 200 = true := rfl
private lemma pow5B_iv6_b37 : chkPowB_b37 5 164014 100001 100000 100000 27 50 = true := rfl
private lemma pow5A_iv7_b37 : chkPowA_b37 68776 100001 100000 100000 27 50 = true := rfl
private lemma pow5B_iv7_b37 : chkPowB_b37 5 163265 100001 100000 100000 107 200 = true := rfl
private lemma pow5A_iv8_b37 : chkPowA_b37 69015 100001 100000 100000 107 200 = true := rfl
private lemma pow5B_iv8_b37 : chkPowB_b37 5 162518 100001 100000 100000 53 100 = true := rfl

/-- **Theorem 4 (`§4`, `[MW3B + MX3B]` ZERO-TABLE CONTINUOUS-RAY `5x + 1` `L = 5` SUPER-EIGENVALUE
ALL THE WAY TO `∀ γ ≤ 11/20 = 0.550` — `+0.070` ABOVE KL `5x + 1` `0.480`!)**:
1. Multi-grid top-down continuation pure-kernel `rfl` `L = 5` (`100` fibers / `500` active states)
   strict super-eigenvalue across `[53/100, 11/20]` (`λ = 100001/100000`, ZERO finite tables!);
2. **UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `5x + 1` SUPER-EIGENVALUE ACROSS THE ENTIRE UNBOUNDED
   RAY `∀ γ ≤ 11/20 = 0.550`** (stitched seamlessly onto Stage `669`'s `∀ γ ≤ 53/100`);
3. Contrasted sharply with Theorem 1's universal all-`L` (`∀ L ≥ 2`) mean-field ceiling `[163/250, 1)`! -/
theorem zero_table_continuous_ray_five_x_plus_one_fifty_five :
    -- (1) Explicit zero-table `L = 5` (`500` active states) strict super-eigenvalue across `[53/100, 11/20]`
    (∀ γ : ℝ, 53 / 100 ≤ γ → γ ≤ 11 / 20 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U5 5, 0 < z u) ∧
        ∀ u ∈ U5 5, (100001 / 100000 : ℝ) * z u ≤ bellmanOp5 5 γ geomMean5 z u) ∧
    -- (2) UNCONDITIONAL ZERO-TABLE CONTINUOUS-RAY `5x + 1` SUPER-EIGENVALUE FOR ALL `γ ≤ 11/20 = 0.550`!
    (∀ γ : ℝ, γ ≤ 11 / 20 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 5 ∧ ∃ lam : ℝ, 1 < lam ∧
        ∃ z : ℕ → ℝ, (∀ u ∈ U5 L, 0 < z u) ∧
          ∀ u ∈ U5 L, lam * z u ≤ bellmanOp5 L γ geomMean5 z u) ∧
    -- (3) Contrast with universal ALL-`L` (`∀ L ≥ 2`) mean-field ceiling `[163/250, 1)`
    (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 163 / 250 ≤ γ → γ < 1 →
      ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 5 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 5 L → v u = 0) ∧
        ∀ u ∈ QqSub 5 L, v u ≤ bellmanOpQSub 5 L γ v u) := by
  have hall := cert5_L5_all_b37
  simp only [Bool.and_eq_true] at hall
  have hc1 := hall.1.1.1.1.1.1.1
  have hc2 := hall.1.1.1.1.1.1.2
  have hc3 := hall.1.1.1.1.1.2
  have hc4 := hall.1.1.1.1.2
  have hc5 := hall.1.1.1.2
  have hc6 := hall.1.1.2
  have hc7 := hall.1.2
  have hc8 := hall.2
  have hL5 : ∀ γ : ℝ, 53 / 100 ≤ γ → γ ≤ 11 / 20 →
      ∃ z : ℕ → ℝ, (∀ u ∈ U5 5, 0 < z u) ∧
        ∀ u ∈ U5 5, (100001 / 100000 : ℝ) * z u ≤ bellmanOp5 5 γ geomMean5 z u := by
    intro γ hlo hhi
    by_cases h1 : γ ≤ 107 / 200
    · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack5_interval_engine_b37
        (L := 5) (dF := 7) (aNum := 69015) (bNum := 162518) (S := 100000) (Kc := 8) (pack := pack5_7_b37)
        (lamNum := 100001) (lamDen := 100000) (pLo := 53) (qLo := 100) (pHi := 107) (qHi := 200)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pow5A_iv8_b37 pow5B_iv8_b37 hc8 γ (by simpa using hlo) (by simpa using h1)
      exact ⟨z, hz, by simpa using hcert⟩
    · by_cases h2 : γ ≤ 27 / 50
      · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack5_interval_engine_b37
          (L := 5) (dF := 7) (aNum := 68776) (bNum := 163265) (S := 100000) (Kc := 9) (pack := pack5_7_b37)
          (lamNum := 100001) (lamDen := 100000) (pLo := 107) (qLo := 200) (pHi := 27) (qHi := 50)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pow5A_iv7_b37 pow5B_iv7_b37 hc7 γ (by simpa using le_of_not_ge h1) (by simpa using h2)
        exact ⟨z, hz, by simpa using hcert⟩
      · by_cases h3 : γ ≤ 109 / 200
        · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack5_interval_engine_b37
            (L := 5) (dF := 7) (aNum := 68538) (bNum := 164014) (S := 100000) (Kc := 9) (pack := pack5_6_b37)
            (lamNum := 100001) (lamDen := 100000) (pLo := 27) (qLo := 50) (pHi := 109) (qHi := 200)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            pow5A_iv6_b37 pow5B_iv6_b37 hc6 γ (by simpa using le_of_not_ge h2) (by simpa using h3)
          exact ⟨z, hz, by simpa using hcert⟩
        · by_cases h4 : γ ≤ 129 / 236
          · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack5_interval_engine_b37
              (L := 5) (dF := 7) (aNum := 68462) (bNum := 164768) (S := 100000) (Kc := 10) (pack := pack5_5_b37)
              (lamNum := 100001) (lamDen := 100000) (pLo := 109) (qLo := 200) (pHi := 129) (qHi := 236)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              pow5A_iv5_b37 pow5B_iv5_b37 hc5 γ (by simpa using le_of_not_ge h3) (by simpa using h4)
            exact ⟨z, hz, by simpa using hcert⟩
          · by_cases h5 : γ ≤ 137 / 250
            · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack5_interval_engine_b37
                (L := 5) (dF := 7) (aNum := 68396) (bNum := 165011) (S := 100000) (Kc := 10) (pack := pack5_4p_b37)
                (lamNum := 100001) (lamDen := 100000) (pLo := 129) (qLo := 236) (pHi := 137) (qHi := 250)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                pow5A_iv4_b37 pow5B_iv4_b37 hc4 γ (by simpa using le_of_not_ge h4) (by simpa using h5)
              exact ⟨z, hz, by simpa using hcert⟩
            · by_cases h6 : γ ≤ 129 / 235
              · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack5_interval_engine_b37
                  (L := 5) (dF := 7) (aNum := 68351) (bNum := 165221) (S := 100000) (Kc := 10) (pack := pack5_3_b37)
                  (lamNum := 100001) (lamDen := 100000) (pLo := 137) (qLo := 250) (pHi := 129) (qHi := 235)
                  (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                  pow5A_iv3_b37 pow5B_iv3_b37 hc3 γ (by simpa using le_of_not_ge h5) (by simpa using h6)
                exact ⟨z, hz, by simpa using hcert⟩
              · by_cases h7 : γ ≤ 133 / 242
                · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack5_interval_engine_b37
                    (L := 5) (dF := 7) (aNum := 68320) (bNum := 165363) (S := 100000) (Kc := 10) (pack := pack5_2_b37)
                    (lamNum := 100001) (lamDen := 100000) (pLo := 129) (qLo := 235) (pHi := 133) (qHi := 242)
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    pow5A_iv2_b37 pow5B_iv2_b37 hc2 γ (by simpa using le_of_not_ge h6) (by simpa using h7)
                  exact ⟨z, hz, by simpa using hcert⟩
                · obtain ⟨z, hz, _, hcert⟩ := universal_nat_pack5_interval_engine_b37
                    (L := 5) (dF := 7) (aNum := 68301) (bNum := 165461) (S := 100000) (Kc := 11) (pack := pack5_1_b37)
                    (lamNum := 100001) (lamDen := 100000) (pLo := 133) (qLo := 242) (pHi := 11) (qHi := 20)
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    pow5A_iv1_b37 pow5B_iv1_b37 hc1 γ (by simpa using le_of_not_ge h7) (by simpa using hhi)
                  exact ⟨z, hz, by simpa using hcert⟩
  refine ⟨hL5, ?_, fun L hL =>
    (universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy.2.1.2.2 L hL).2.1⟩
  intro γ hγ
  by_cases h53 : γ ≤ 53 / 100
  · obtain ⟨L, hL2, hL4, lam, hlam, z, hz, hcert⟩ :=
      zero_table_universal_vtrunc5_collapse_and_continuous_ray_five_x_plus_one_fifty_three.2.2.2.1 γ h53
    exact ⟨L, hL2, by omega, lam, hlam, z, hz, hcert⟩
  · obtain ⟨z, hz, hcert⟩ := hL5 γ (le_of_not_ge h53) hγ
    exact ⟨5, by decide, le_rfl, 100001 / 100000, by norm_num, z, hz, hcert⟩

/-! ============================================================================================
    §5. Grand Capstone Master Theorem (`Batch 37`, Universal `Q_q` + `Λ_q` + `q = 5` Trichotomy +
        Zero-Table Continuous-Ray `3x + 1` `0.930`, `5x + 1` `0.550`, & `7x + 1` `0.320`!)
    ============================================================================================ -/

/-- **Grand Capstone Master Theorem (`Batch 37`, `[MW3B + MX3B + MY3B + MZ3A]`, `100%` Pure Theory,
ZERO Finite Tables, ZERO `π_B`, ZERO `φ`, ZERO Calculus, ZERO Measure Theory!)**: unifies:
1. Universal all-odd-`q` `Q_q = ⟨2⟩ mod q` Subspace Compression + Exact `3`-Line Mean-Field Ceiling
   `lam ≤ LambdaQSub q γ` + Exact All-`q` Unique `q = 5` Super-`L²` Trichotomy (`= 1` at `q = 3`,
   `> 1` UNIQUELY at `q = 5`, `< 1` for EVERY `q ≥ 7`);
2. FIRST-EVER universal `∀ L ≥ 3` `vTrunc7` Active-Orbit Collapse + unconditional zero-table
   continuous-ray `7x + 1` super-eigenvalue across **`∀ γ ≤ 8/25 = 0.320`** (vs all-`L` ceiling `[3/8, 1)`);
3. Unconditional zero-table continuous-ray `3x + 1` exponential `L^q` blowup across
   **`∀ γ ≤ 93/100 = 0.930`** (`+0.090` above KL 2003, matching Stage `629`'s table record with ZERO tables!);
4. Unconditional zero-table continuous-ray `5x + 1` super-eigenvalue across **`∀ γ ≤ 11/20 = 0.550`**
   (`+0.070` above KL `5x + 1` `0.480`, vs all-`L` ceiling `[163/250, 1)`). -/
theorem zero_table_universal_subspace_compression_mean_field_ceiling_and_93_55_32_frontier_master :
    -- §1: Universal `Q_q` Mean-Field Ceiling & Unique `q = 5` Super-`L²` Trichotomy
    ((∀ (q L : ℕ) (γ lam : ℝ) (v : ℕ → ℝ),
        3 ≤ q → q % 2 = 1 → 2 ≤ L →
        (∀ u ∈ QqSub q L, 0 ≤ v u) → (∀ u, u ∉ QqSub q L → v u = 0) →
        0 < ∑ u ∈ QqSub q L, v u →
        (∀ u ∈ QqSub q L, lam * v u ≤ bellmanOpQSub q L γ v u) →
        lam ≤ LambdaQSub q γ) ∧
      (gammaL2QSub 3 = 1 ∧ LambdaQSub 3 (gammaL2QSub 3) = 1) ∧
      (1 < LambdaQSub 5 (gammaL2QSub 5)) ∧
      (∀ q : ℕ, 7 ≤ q → LambdaQSub q (gammaL2QSub q) < 1)) ∧
    -- §2: Zero-Table Continuous-Ray `7x + 1` Super-Eigenvalue ALL THE WAY TO `8/25 = 0.320`!
    ((∀ γ : ℝ, γ ≤ 8 / 25 →
        ∃ L : ℕ, 2 ≤ L ∧ L ≤ 4 ∧ ∃ lam : ℝ, 1 < lam ∧
          ∃ z : ℕ → ℝ, (∀ u ∈ Q7 L, 0 < z u) ∧ (∀ u, u ∉ Q7 L → z u = 0) ∧
            ∀ u ∈ U7 L, lam * z u ≤ bellmanOp7 L γ geomMean7 z u) ∧
      (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 3 / 8 ≤ γ → γ < 1 →
        ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 7 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 7 L → v u = 0) ∧
          ∀ u ∈ QqSub 7 L, v u ≤ bellmanOpQSub 7 L γ v u)) ∧
    -- §3: Zero-Table Continuous-Ray `3x + 1` Exponential `L^q` Blowup ALL THE WAY TO `93/100 = 0.930`!
    (∀ γ : ℝ, γ ≤ 93 / 100 →
      ∃ L : ℕ, 2 ≤ L ∧ L ≤ 7 ∧
        ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
          (∀ k : ℕ, L ≤ k →
            (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
          (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
            C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    -- §4: Zero-Table Continuous-Ray `5x + 1` Super-Eigenvalue ALL THE WAY TO `11/20 = 0.550`!
    ((∀ γ : ℝ, γ ≤ 11 / 20 →
        ∃ L : ℕ, 2 ≤ L ∧ L ≤ 5 ∧ ∃ lam : ℝ, 1 < lam ∧
          ∃ z : ℕ → ℝ, (∀ u ∈ U5 L, 0 < z u) ∧
            ∀ u ∈ U5 L, lam * z u ≤ bellmanOp5 L γ geomMean5 z u) ∧
      (∀ L : ℕ, 2 ≤ L → ∀ γ : ℝ, 163 / 250 ≤ γ → γ < 1 →
        ¬ ∃ v : ℕ → ℝ, (∀ u ∈ QqSub 5 L, 0 < v u) ∧ (∀ u, u ∉ QqSub 5 L → v u = 0) ∧
          ∀ u ∈ QqSub 5 L, v u ≤ bellmanOpQSub 5 L γ v u)) := by
  have h1 := universal_Qq_subspace_compression_mean_field_ceiling_and_unique_q5_super_l2_trichotomy
  have h2 := zero_table_universal_vtrunc7_collapse_and_continuous_ray_seven_x_plus_one_thirty_two
  have h3 := zero_table_continuous_ray_three_x_plus_one_ninety_three_blowup
  have h4 := zero_table_continuous_ray_five_x_plus_one_fifty_five
  exact ⟨⟨h1.2.1.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2⟩,
    h2.2.2.2, h3.2.1, ⟨h4.2.1, h4.2.2⟩⟩

end UniversalSubspaceCompressionMeanFieldCeilingSevenXPlusOneAndZeroTableNinetyThreeFiftyFiveFrontier

end
