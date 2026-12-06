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
public import Collatz.TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier
public import Collatz.UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
public import Collatz.UniversalQBaseHaagerupLarsenSingleRingAndVigesimalLadder
public import Collatz.UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exact `3`-Adic Radial Green's Function, Exact `U^n` Singular Locus Recurrence, Exact Shell-1 `3`-Adic Fourier Cascade, and `46`-Point `{4..184}` `4ℤ` Witness Ladder

This module formalizes four Phase 24 Wall 1 pillars:

1. **§1 Exact `3`-Adic Martingale Tower & Radial Green's Function Identity (`[IJ2]`)**:
   - Proves the exact `3`-adic conditional-expectation martingale tower for Tao's normalized
     `3`-adic Syracuse density `syrDens k` on `ZMod (3^k)` (corresponding to level `k + 1`,
     i.e., `h_{k+1}` in Reports `IG`–`IJ`):
     `∑_{proj_r x = y} syrDens k x = 3^(k - r) · syrDens r y` for ALL `r ≤ k`.
   - Proves exact ultrametric distance equivalence `(x, y) ∈ threeAdicShell k r ↔ 3^r ∣ (x - y).val ∧ ¬ 3^(r+1) ∣ (x - y).val`,
     exact ball/shell cardinalities `|B_{k,r}| = 3^(2k - r)` and `|S_{k,r}| = 2 · 3^(2k - r - 1)`,
     exact ball covariance invariance `E_{|x-y|_3 ≤ 3^{-r}}[h_k(x) h_k(y)] = E[h_r^2]`, and the
     **Exact `3`-Adic Radial Green's Function Identity**:
     `E_{|x-y|_3 = 3^{-r}}[syrDens k x · syrDens k y] = (3/2) E[syrDens r ^ 2] - (1/2) E[syrDens (r+1) ^ 2]`
     `= 1 + (3/5) ∑_{j < r} shellL2 j - (3/10) shellL2 r`
     (with exact `r = 0` evaluation `syrDensRadialGreen k 0 = 6/7` for ALL `k ≥ 1`, linear Green's
     function shell sandwich, and orthogonal martingale-difference decomposition).
2. **§2 Exact `U^n` Singular Locus & `C_k(4, 2)` Identity (`[IJ2]`)**:
   - Defines the singular affine map `singularMapU m i := 4 * i + 2` and proves exact iteration
     `U^t(i) = 4^t i + 2(4^t - 1)/3` (`uShift_closed_form`, `singularMapU_iterate`).
   - Proves the exact algebraic affine-shift correlation identity (`syrDens_affineCorr_four_two_eq`):
     `C_{n+1}(4, 2) = R_n + (1/4) E[h_{n+1}^2] = (9/8) shellL2 n + (1/4) E[h_{n+1}^2]`
     `= (1/4) E[h_n^2] + (51/40) shellL2 n`, equivalently
     `shellL2 n = (40/51) (C_{n+1}(4, 2) - (1/4) E[h_n^2])` and
     `E[h_{n+1}^2] = (15/17) E[h_n^2] + (8/17) C_{n+1}(4, 2)`.
   - Proves the exact `U^t` iteration recurrence (`syrDensUCorr_step`) and closed geometric
     expansion (`syrDensUCorr_closed_form`):
     `uCorr (n+1) t = (1/4)^t E[h_{n+1}^2] + ∑_{j < t} (1/4)^(t - 1 - j) uCross n (j + 1)`,
     explicitly linking `shellL2` to `2`-point autocorrelation along the singular `U^t` locus
     (plus unconditional Cauchy–Schwarz growth bound `E[h_{n+1}^2] ≤ (5/3) E[h_n^2]` and exact
     `n = 0` witness `C_1(4, 2) = 6/7`).
3. **§3 Exact Shell-1 `3`-Adic Fourier Cascade & Cramér-Tilted Damping (`[IG3B]`)**:
   - Defines Shell-1 frequencies `shellOneFreq m c e := c · 3^m + 2^e (mod 3^(m+1))` and proves
     their exact 1-step collapse onto Shell 0: `3 * shellOneFreq m c e = 3 * 2^e`, hence
     `syrCharFun (m + 1) (3 * shellOneFreq m c e) = twoPowChar m e`!
   - Proves the exact alternating cube-root-of-unity 1-step recurrence (`shellOneChar_step_eq`),
     finite `N`-step unrolling (`shellOneChar_finite_unroll`), closed finite-period cascade
     (`shellOneChar_period_cascade`), infinite `tsum` cascade (`shellOneChar_tsum_cascade`), and
     conjugate symmetry linking all 4 sign patterns `±3^m ± 2^e`.
   - Proves the exact Cramér-tilted geometric-twist norm identity (`shellOne_cramer_tilt_ratio_norm`):
     `‖(∑' j, r^j · ω^{(-1)^(j+1) c}) / (∑' j, r^j)‖ = √(1 - r + r^2) / (1 + r)` (`∀ r ∈ [0, 1)`),
     pure-algebra strict antitonicity on `[0, 1]`, and the 6-digit rigorous rational enclosure
     `639751 / 1000000 < shellOneDamping < 639754 / 1000000` at `r = 1 - log_3 2`!
4. **§4 Complete `46`-Point `{4, 8, ..., 184}` `4ℤ` Witness Ladder (`Reports II4B + IJ4B`)**:
   - Certifies `d = +180 (S_{1217}, o = 769)` and `d = +184 (S_{1230}, o = 777 = MIN_O[1230]` tight!),
     assembling **`four_z_witness_46pt_184`**.
5. **§5 Master Capstone**:
   - `three_adic_radial_green_function_un_singular_locus_and_shell_one_cascade_master`.
-/

@[expose] public section

namespace ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade

/-!
## §1. Exact `3`-Adic Martingale Tower & Radial Green's Function Identity (`[IJ2]`)
-/

section ThreeAdicRadialGreenFunction

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder

private theorem three_pow_pos_g (n : ℕ) : 0 < 3 ^ n := Nat.pow_pos (by decide)

/-- Canonical `3`-adic ring projection `ZMod (3^k) →+* ZMod (3^r)` for `r ≤ k`. -/
def projThreePow (r k : ℕ) (h : r ≤ k) : ZMod (3 ^ k) →+* ZMod (3 ^ r) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ r))

/-- Ultrametric `3`-adic ball pair set `{(x, y) ∈ ZMod (3^k)^2 : |x - y|_3 ≤ 3^{-r}}`. -/
def threeAdicBall (k r : ℕ) (h : r ≤ k) : Finset (ZMod (3 ^ k) × ZMod (3 ^ k)) :=
  Finset.univ.filter (fun p => projThreePow r k h p.1 = projThreePow r k h p.2)

/-- Ultrametric `3`-adic shell pair set `{(x, y) ∈ ZMod (3^k)^2 : |x - y|_3 = 3^{-r}}` (`r < k`). -/
def threeAdicShell (k r : ℕ) (h : r < k) : Finset (ZMod (3 ^ k) × ZMod (3 ^ k)) :=
  Finset.univ.filter (fun p =>
    projThreePow r k h.le p.1 = projThreePow r k h.le p.2 ∧
    projThreePow (r + 1) k h p.1 ≠ projThreePow (r + 1) k h p.2)

/-- Exact ultrametric ball covariance `E_{|x-y|_3 ≤ 3^{-r}}[syrDens k x · syrDens k y]`. -/
noncomputable def syrDensBallCov (k r : ℕ) (h : r ≤ k) : ℝ :=
  (((threeAdicBall k r h).card : ℝ)⁻¹) *
    ∑ p ∈ threeAdicBall k r h, syrDens k p.1 * syrDens k p.2

/-- Exact `3`-adic radial Green's function (ultrametric shell covariance)
`E_{|x-y|_3 = 3^{-r}}[syrDens k x · syrDens k y]` (`0 ≤ r < k`, where `syrDens k` is the
level-`(k+1)` density `h_{k+1}` on `ZMod (3^k)`). -/
noncomputable def syrDensRadialGreen (k r : ℕ) (h : r < k) : ℝ :=
  (((threeAdicShell k r h).card : ℝ)⁻¹) *
    ∑ p ∈ threeAdicShell k r h, syrDens k p.1 * syrDens k p.2

/-- Exact `r`-th `3`-adic martingale difference at level `k` (`r < k`):
`Δ_r(x) = syrDens (r + 1) (proj_{r+1} x) - syrDens r (proj_r x)`. -/
noncomputable def syrDensMartDiff (k r : ℕ) (h : r < k) (x : ZMod (3 ^ k)) : ℝ :=
  syrDens (r + 1) (projThreePow (r + 1) k h x) - syrDens r (projThreePow r k h.le x)

theorem projThreePow_self (k : ℕ) (x : ZMod (3 ^ k)) :
    projThreePow k k le_rfl x = x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast]

theorem projThreePow_succ (k : ℕ) (x : ZMod (3 ^ (k + 1))) :
    projThreePow k (k + 1) (Nat.le_succ k) x = projThree k x := rfl

theorem projThreePow_comp {r m k : ℕ} (h1 : r ≤ m) (h2 : m ≤ k) (x : ZMod (3 ^ k)) :
    projThreePow r m h1 (projThreePow m k h2 x) = projThreePow r k (le_trans h1 h2) x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, map_natCast, map_natCast]

theorem projThreePow_natCast {r k : ℕ} (h : r ≤ k) (a : ℕ) :
    projThreePow r k h (a : ZMod (3 ^ k)) = (a : ZMod (3 ^ r)) :=
  map_natCast (projThreePow r k h) a

/-- Exact ultrametric divisibility characterization of `projThreePow`:
`projThreePow r k h x = projThreePow r k h y ↔ 3^r ∣ (x - y).val`. -/
theorem projThreePow_eq_iff_val_dvd {r k : ℕ} (h : r ≤ k) (x y : ZMod (3 ^ k)) :
    projThreePow r k h x = projThreePow r k h y ↔ (3 ^ r : ℕ) ∣ (x - y).val := by
  rw [← sub_eq_zero, ← map_sub]
  have hcast : projThreePow r k h (x - y) = (((x - y).val : ℕ) : ZMod (3 ^ r)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (x - y)]
    exact projThreePow_natCast h (x - y).val
  rw [hcast, ZMod.natCast_eq_zero_iff]

/-- Exact ultrametric shell characterization `|x - y|_3 = 3^{-r}`:
`(x, y) ∈ threeAdicShell k r h ↔ 3^r ∣ (x - y).val ∧ ¬ 3^(r + 1) ∣ (x - y).val`. -/
theorem mem_threeAdicShell_iff_val_dvd {k r : ℕ} (h : r < k) (x y : ZMod (3 ^ k)) :
    (x, y) ∈ threeAdicShell k r h ↔
      (3 ^ r : ℕ) ∣ (x - y).val ∧ ¬ ((3 ^ (r + 1) : ℕ) ∣ (x - y).val) := by
  simp only [threeAdicShell, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  rw [projThreePow_eq_iff_val_dvd h.le, projThreePow_eq_iff_val_dvd (show r + 1 ≤ k from h)]

/-- Exact 1-step `3`-adic martingale conditional expectation of `syrDens`:
for EVERY `n : ℕ` and EVERY `y : ZMod (3^n)`,
`∑_{projThree n z = y} syrDens (n + 1) z = 3 · syrDens n y`. -/
theorem syrDens_martingale_step (n : ℕ) (y : ZMod (3 ^ n)) :
    ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (n + 1)) => projThree n z = y),
      syrDens (n + 1) z = 3 * syrDens n y := by
  unfold syrDens
  rw [← Finset.mul_sum]
  have hbij :
      ∑ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ (n + 1)) => projThree n z = y),
        syrMeasure (n + 2) (3 * (z.val : ZMod (3 ^ (n + 2))) + 2) =
      ∑ w ∈ Finset.univ.filter
          (fun w : ZMod (3 ^ (n + 2)) => projThree (n + 1) w = 3 * (y.val : ZMod (3 ^ (n + 1))) + 2),
        syrMeasure (n + 2) w := by
    refine Finset.sum_bij (fun z _ => 3 * (z.val : ZMod (3 ^ (n + 2))) + 2) ?_ ?_ ?_ ?_
    · intro z hz
      have hzy : projThree n z = y := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmod : z.val % 3 ^ n = y.val := by
        have h1 : projThree n z = ((z.val : ℕ) : ZMod (3 ^ n)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val z]
          exact map_natCast (projThree n) z.val
        rw [h1] at hzy
        have hv := congrArg ZMod.val hzy
        rwa [ZMod.val_natCast] at hv
      have h3mod : (3 * z.val) % 3 ^ (n + 1) = (3 * y.val) % 3 ^ (n + 1) := by
        have h : (3 * z.val) % (3 * 3 ^ n) = (3 * y.val) % (3 * 3 ^ n) := by
          rw [Nat.mul_mod_mul_left, hmod, Nat.mul_mod_mul_left,
            Nat.mod_eq_of_lt (ZMod.val_lt y)]
        simpa [pow_succ'] using h
      have hzcast : ((3 * z.val : ℕ) : ZMod (3 ^ (n + 1))) = ((3 * y.val : ℕ) : ZMod (3 ^ (n + 1))) := by
        rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (3 * y.val), h3mod]
      have hproj : projThree (n + 1) (3 * (z.val : ZMod (3 ^ (n + 2))) + 2) =
          3 * (z.val : ZMod (3 ^ (n + 1))) + 2 := by
        rw [map_add, map_mul, map_ofNat, map_ofNat, map_natCast]
      rw [hproj]
      push_cast at hzcast
      rw [hzcast]
    · intro z₁ _ z₂ _ heq
      have hlt₁ : 3 * z₁.val + 2 < 3 ^ (n + 2) := by
        have h1 := ZMod.val_lt z₁; have hp : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
      have hlt₂ : 3 * z₂.val + 2 < 3 ^ (n + 2) := by
        have h2 := ZMod.val_lt z₂; have hp : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
      have heq' : ((3 * z₁.val + 2 : ℕ) : ZMod (3 ^ (n + 2))) =
          ((3 * z₂.val + 2 : ℕ) : ZMod (3 ^ (n + 2))) := by
        push_cast; exact heq
      have hv := congrArg ZMod.val heq'
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      have hzv : z₁.val = z₂.val := by omega
      rw [← ZMod.natCast_zmod_val z₁, ← ZMod.natCast_zmod_val z₂, hzv]
    · intro w hw
      have hwy : projThree (n + 1) w = 3 * (y.val : ZMod (3 ^ (n + 1))) + 2 :=
        (Finset.mem_filter.mp hw).2
      have hylt : 3 * y.val + 2 < 3 ^ (n + 1) := by
        have hy := ZMod.val_lt y; have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
      have hwmod : w.val % 3 ^ (n + 1) = 3 * y.val + 2 := by
        have h1 : projThree (n + 1) w = ((w.val : ℕ) : ZMod (3 ^ (n + 1))) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val w]
          exact map_natCast (projThree (n + 1)) w.val
        have h2 : (3 * (y.val : ZMod (3 ^ (n + 1))) + 2) = ((3 * y.val + 2 : ℕ) : ZMod (3 ^ (n + 1))) := by
          push_cast; rfl
        rw [h1, h2] at hwy
        have hv := congrArg ZMod.val hwy
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hylt] at hv
      have hwdiv_lt : w.val / 3 < 3 ^ (n + 1) := by
        have h1 := ZMod.val_lt w; have hp : 3 ^ (n + 2) = 3 * 3 ^ (n + 1) := pow_succ' 3 (n + 1); omega
      let z : ZMod (3 ^ (n + 1)) := ((w.val / 3 : ℕ) : ZMod (3 ^ (n + 1)))
      have hzval : z.val = w.val / 3 := ZMod.val_natCast_of_lt hwdiv_lt
      set q := w.val / 3 ^ (n + 1)
      have hw_decomp : w.val = 3 ^ (n + 1) * q + (3 * y.val + 2) := by
        have h : 3 ^ (n + 1) * q + w.val % 3 ^ (n + 1) = w.val := Nat.div_add_mod w.val (3 ^ (n + 1))
        omega
      have hpow3 : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have hw_3 : w.val = 3 * (3 ^ n * q + y.val) + 2 := by
        rw [hw_decomp, hpow3]; ring
      have hz_div : w.val / 3 = 3 ^ n * q + y.val := by omega
      have hw_mod3 : w.val % 3 = 2 := by omega
      refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have hproj : projThree n z = ((w.val / 3 : ℕ) : ZMod (3 ^ n)) := by
          dsimp only [z]; exact map_natCast (projThree n) (w.val / 3)
        rw [hproj, hz_div, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
          ZMod.natCast_zmod_val]
      · rw [hzval]
        have hnat : 3 * (w.val / 3) + 2 = w.val := by omega
        have heq : ((3 * (w.val / 3) + 2 : ℕ) : ZMod (3 ^ (n + 2))) = w := by
          rw [hnat, ZMod.natCast_zmod_val]
        push_cast at heq
        exact heq
    · intro _ _; rfl
  rw [hbij, syrMeasure_proj_eq (n + 1)]
  have hpow : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by push_cast [pow_succ]; ring
  rw [hpow]
  ring

/-- Exact fiber cardinality of `projThreePow r k`: every fiber over `y : ZMod (3^r)` has
cardinality `3^(k - r)`. -/
theorem card_projThreePow_fiber {r k : ℕ} (h : r ≤ k) (y : ZMod (3 ^ r)) :
    (Finset.univ.filter (fun x : ZMod (3 ^ k) => projThreePow r k h x = y)).card = 3 ^ (k - r) := by
  have hpow : 3 ^ k = 3 ^ r * 3 ^ (k - r) := by rw [← pow_add, Nat.add_sub_of_le h]
  refine Finset.card_eq_of_bijective
    (fun q (hq : q < 3 ^ (k - r)) => ((y.val + 3 ^ r * q : ℕ) : ZMod (3 ^ k)))
    ?_ ?_ ?_
  · intro x hx
    have hxy : projThreePow r k h x = y := (Finset.mem_filter.mp hx).2
    have hmod : x.val % 3 ^ r = y.val := by
      have h1 : projThreePow r k h x = ((x.val : ℕ) : ZMod (3 ^ r)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]; exact projThreePow_natCast h x.val
      rw [h1] at hxy
      have hv := congrArg ZMod.val hxy
      rwa [ZMod.val_natCast] at hv
    have hq_lt : x.val / 3 ^ r < 3 ^ (k - r) := by
      have hxlt : x.val < 3 ^ r * 3 ^ (k - r) := by simpa [← hpow] using ZMod.val_lt x
      exact (Nat.div_lt_iff_lt_mul (three_pow_pos_g r)).mpr (by simpa [mul_comm] using hxlt)
    refine ⟨x.val / 3 ^ r, hq_lt, ?_⟩
    have hnat : y.val + 3 ^ r * (x.val / 3 ^ r) = x.val := by
      have := Nat.div_add_mod x.val (3 ^ r)
      omega
    rw [hnat, ZMod.natCast_zmod_val]
  · intro q hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [projThreePow_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val]
  · intro q₁ q₂ hq₁ hq₂ heq
    have hlt₁ : y.val + 3 ^ r * q₁ < 3 ^ k := by
      have hy := ZMod.val_lt y
      rw [hpow]
      nlinarith
    have hlt₂ : y.val + 3 ^ r * q₂ < 3 ^ k := by
      have hy := ZMod.val_lt y
      rw [hpow]
      nlinarith
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    have hpos : 0 < 3 ^ r := three_pow_pos_g r
    nlinarith

/-- **Exact Multi-Step `3`-Adic Martingale Tower for `syrDens`**:
for EVERY `r ≤ k` and EVERY `y : ZMod (3^r)`,
`∑_{projThreePow r k h x = y} syrDens k x = 3^(k - r) · syrDens r y`. -/
theorem syrDens_martingale_tower {r k : ℕ} (h : r ≤ k) (y : ZMod (3 ^ r)) :
    ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => projThreePow r k h x = y),
      syrDens k x = ((3 ^ (k - r) : ℕ) : ℝ) * syrDens r y := by
  induction k with
  | zero =>
      have hr0 : r = 0 := by omega
      subst hr0
      have hfilt : Finset.univ.filter (fun x : ZMod (3 ^ 0) => projThreePow 0 0 h x = y) = {y} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, projThreePow_self]
      rw [hfilt, Finset.sum_singleton]; simp
  | succ k ih =>
      rcases eq_or_lt_of_le h with rfl | hlt
      · have hfilt : Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => projThreePow (k + 1) (k + 1) h x = y) = {y} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, projThreePow_self]
        rw [hfilt, Finset.sum_singleton]; simp
      · have hrk : r ≤ k := Nat.le_of_lt_succ hlt
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => projThreePow r (k + 1) h x = y))
          (t := Finset.univ.filter (fun z : ZMod (3 ^ k) => projThreePow r k hrk z = y))
          (g := projThree k)
          (fun x hx => by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hx' : projThreePow r (k + 1) h x = y := (Finset.mem_filter.mp hx).2
            rw [← projThreePow_succ, projThreePow_comp hrk (Nat.le_succ k) x]
            exact hx')
          (fun x => syrDens (k + 1) x)
        rw [← hfib]
        have hinner : ∀ z ∈ Finset.univ.filter (fun z : ZMod (3 ^ k) => projThreePow r k hrk z = y),
            ∑ x ∈ (Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => projThreePow r (k + 1) h x = y)).filter
                (fun x => projThree k x = z), syrDens (k + 1) x = 3 * syrDens k z := by
          intro z hz
          have hzy : projThreePow r k hrk z = y := (Finset.mem_filter.mp hz).2
          have hset :
              (Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => projThreePow r (k + 1) h x = y)).filter
                (fun x => projThree k x = z) =
              Finset.univ.filter (fun x : ZMod (3 ^ (k + 1)) => projThree k x = z) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
            intro hxz
            rw [← projThreePow_comp hrk (Nat.le_succ k) x, projThreePow_succ, hxz, hzy]
          rw [hset]
          exact syrDens_martingale_step k z
        rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ih hrk]
        have hsub : k + 1 - r = (k - r) + 1 := by omega
        rw [hsub, pow_succ']
        push_cast
        ring

/-- Exact `3`-adic ultrametric ball cardinality: `|threeAdicBall k r h| = 3^(2k - r)`. -/
theorem threeAdicBall_card {k r : ℕ} (h : r ≤ k) :
    (threeAdicBall k r h).card = 3 ^ (2 * k - r) := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := threeAdicBall k r h) (t := (Finset.univ : Finset (ZMod (3 ^ r))))
    (f := fun p => projThreePow r k h p.1) (fun _ _ => Finset.mem_univ _)
  rw [hfib]
  have hterm : ∀ u ∈ (Finset.univ : Finset (ZMod (3 ^ r))),
      ((threeAdicBall k r h).filter (fun p => projThreePow r k h p.1 = u)).card = 3 ^ (k - r) * 3 ^ (k - r) := by
    intro u _
    have hprod :
        (threeAdicBall k r h).filter (fun p => projThreePow r k h p.1 = u) =
        (Finset.univ.filter (fun x : ZMod (3 ^ k) => projThreePow r k h x = u)) ×ˢ
        (Finset.univ.filter (fun y : ZMod (3 ^ k) => projThreePow r k h y = u)) := by
      ext ⟨x, y⟩
      simp only [threeAdicBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨hxy, hxu⟩; exact ⟨hxu, hxy.symm.trans hxu⟩
      · rintro ⟨hxu, hyu⟩; exact ⟨hxu.trans hyu.symm, hxu⟩
    rw [hprod, Finset.card_product, card_projThreePow_fiber h u]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- Exact `3`-adic ultrametric shell cardinality: `|threeAdicShell k r h| = 2 · 3^(2k - r - 1)`. -/
theorem threeAdicShell_card {k r : ℕ} (h : r < k) :
    (threeAdicShell k r h).card = 2 * 3 ^ (2 * k - r - 1) := by
  have hsub : threeAdicBall k (r + 1) h ⊆ threeAdicBall k r h.le := by
    intro ⟨x, y⟩ hxy
    simp only [threeAdicBall, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    rw [← projThreePow_comp (Nat.le_succ r) h x, ← projThreePow_comp (Nat.le_succ r) h y, hxy]
  have hsdiff : threeAdicShell k r h = threeAdicBall k r h.le \ threeAdicBall k (r + 1) h := by
    ext ⟨x, y⟩
    simp only [threeAdicShell, threeAdicBall, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    threeAdicBall_card h.le, threeAdicBall_card h]
  set m := 2 * k - r - 1
  have hexp1 : 2 * k - r = m + 1 := by omega
  have hexp2 : 2 * k - (r + 1) = m := by omega
  rw [hexp1, hexp2, pow_succ']
  omega

/-- Exact ball pair-product sum:
`∑_{(x,y) ∈ threeAdicBall k r h} syrDens k x · syrDens k y = 3^(2k - r) · syrDensMoment r 2`. -/
theorem sum_threeAdicBall_mul {k r : ℕ} (h : r ≤ k) :
    ∑ p ∈ threeAdicBall k r h, syrDens k p.1 * syrDens k p.2 =
      ((3 ^ (2 * k - r) : ℕ) : ℝ) * syrDensMoment r 2 := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := threeAdicBall k r h) (t := (Finset.univ : Finset (ZMod (3 ^ r))))
    (g := fun p => projThreePow r k h p.1) (fun _ _ => Finset.mem_univ _)
    (fun p => syrDens k p.1 * syrDens k p.2)
  rw [← hfib]
  have hterm : ∀ u ∈ (Finset.univ : Finset (ZMod (3 ^ r))),
      ∑ p ∈ (threeAdicBall k r h).filter (fun p => projThreePow r k h p.1 = u),
        syrDens k p.1 * syrDens k p.2 =
      ((3 ^ (k - r) : ℕ) : ℝ) ^ 2 * (syrDens r u) ^ (2 : ℝ) := by
    intro u _
    have hprod :
        (threeAdicBall k r h).filter (fun p => projThreePow r k h p.1 = u) =
        (Finset.univ.filter (fun x : ZMod (3 ^ k) => projThreePow r k h x = u)) ×ˢ
        (Finset.univ.filter (fun y : ZMod (3 ^ k) => projThreePow r k h y = u)) := by
      ext ⟨x, y⟩
      simp only [threeAdicBall, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      constructor
      · rintro ⟨hxy, hxu⟩; exact ⟨hxu, hxy.symm.trans hxu⟩
      · rintro ⟨hxu, hyu⟩; exact ⟨hxu.trans hyu.symm, hxu⟩
    rw [hprod, Finset.sum_product, ← Finset.sum_mul_sum, syrDens_martingale_tower h u]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  unfold syrDensMoment
  have hpow : 3 ^ (2 * k - r) = 3 ^ (k - r) * 3 ^ (k - r) * 3 ^ r := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have h3ne : ((3 ^ r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_g r).ne'
  rw [hpow]
  push_cast
  field_simp [h3ne]

/-- **Exact `3`-Adic Ultrametric Ball Covariance Invariance**:
for EVERY `r ≤ k`, `E_{|x-y|_3 ≤ 3^{-r}}[syrDens k x · syrDens k y] = syrDensMoment r 2`
(completely independent of `k ≥ r`!). -/
theorem syrDensBallCov_eq {k r : ℕ} (h : r ≤ k) :
    syrDensBallCov k r h = syrDensMoment r 2 := by
  unfold syrDensBallCov
  rw [threeAdicBall_card h, sum_threeAdicBall_mul h]
  have hne : ((3 ^ (2 * k - r) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_g _).ne'
  field_simp [hne]

/-- Telescoping Parseval identity for `syrDensMoment`:
`syrDensMoment r 2 = 1 + (3 / 5) · ∑_{j < r} shellL2 j`. -/
theorem syrDensMoment_two_eq_one_add_sum_shellL2 (r : ℕ) :
    syrDensMoment r 2 = 1 + (3 / 5 : ℝ) * ∑ j ∈ Finset.range r, shellL2 j := by
  induction r with
  | zero =>
      simp [syrDensMoment_zero]
  | succ r ih =>
      rw [Finset.sum_range_succ, mul_add]
      have hstep := (syrDens_l2_increment_eq_shell r).2.1
      linarith

/-- **EXACT `3`-ADIC RADIAL GREEN'S FUNCTION THEOREM (`[IJ2]`, ALL `0 ≤ r < k`)**:
For EVERY `k : ℕ` and EVERY `r < k` (recalling `syrDens r` is level `r + 1`, i.e., `h_{r+1}` in `[IJ2]`):
1. `E_{|x-y|_3 = 3^{-r}}[syrDens k x · syrDens k y] = (3 / 2) · E[syrDens r ^ 2] - (1 / 2) · E[syrDens (r + 1) ^ 2]`,
2. `E_{|x-y|_3 = 3^{-r}}[syrDens k x · syrDens k y] = E[syrDens r ^ 2] - (3 / 10) · shellL2 r`,
3. `E_{|x-y|_3 = 3^{-r}}[syrDens k x · syrDens k y] = 1 + (3 / 5) · ∑_{j < r} shellL2 j - (3 / 10) · shellL2 r`. -/
theorem syrDensRadialGreen_eq {k r : ℕ} (h : r < k) :
    (syrDensRadialGreen k r h =
      (3 / 2 : ℝ) * syrDensMoment r 2 - (1 / 2 : ℝ) * syrDensMoment (r + 1) 2) ∧
    (syrDensRadialGreen k r h =
      syrDensMoment r 2 - (3 / 10 : ℝ) * shellL2 r) ∧
    (syrDensRadialGreen k r h =
      1 + (3 / 5 : ℝ) * (∑ j ∈ Finset.range r, shellL2 j) - (3 / 10 : ℝ) * shellL2 r) := by
  have hsub : threeAdicBall k (r + 1) h ⊆ threeAdicBall k r h.le := by
    intro ⟨x, y⟩ hxy
    simp only [threeAdicBall, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
    rw [← projThreePow_comp (Nat.le_succ r) h x, ← projThreePow_comp (Nat.le_succ r) h y, hxy]
  have hsdiff : threeAdicShell k r h = threeAdicBall k r h.le \ threeAdicBall k (r + 1) h := by
    ext ⟨x, y⟩
    simp only [threeAdicShell, threeAdicBall, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have hsum_shell :
      ∑ p ∈ threeAdicShell k r h, syrDens k p.1 * syrDens k p.2 =
        ((3 ^ (2 * k - r) : ℕ) : ℝ) * syrDensMoment r 2 -
        ((3 ^ (2 * k - (r + 1)) : ℕ) : ℝ) * syrDensMoment (r + 1) 2 := by
    rw [hsdiff, Finset.sum_sdiff_eq_sub hsub, sum_threeAdicBall_mul h.le, sum_threeAdicBall_mul h]
  have h1 : syrDensRadialGreen k r h =
      (3 / 2 : ℝ) * syrDensMoment r 2 - (1 / 2 : ℝ) * syrDensMoment (r + 1) 2 := by
    unfold syrDensRadialGreen
    rw [threeAdicShell_card h, hsum_shell]
    have hexp1 : 2 * k - r = (2 * k - r - 1) + 1 := by omega
    have hexp2 : 2 * k - (r + 1) = 2 * k - r - 1 := by omega
    rw [hexp1, hexp2, pow_succ']
    have hne : ((3 ^ (2 * k - r - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_g _).ne'
    push_cast
    field_simp [hne]
  have hinc := (syrDens_l2_increment_eq_shell r).2.1
  have h2 : syrDensRadialGreen k r h = syrDensMoment r 2 - (3 / 10 : ℝ) * shellL2 r := by
    linarith
  have h3 : syrDensRadialGreen k r h =
      1 + (3 / 5 : ℝ) * (∑ j ∈ Finset.range r, shellL2 j) - (3 / 10 : ℝ) * shellL2 r := by
    rw [h2, syrDensMoment_two_eq_one_add_sum_shellL2 r]
  exact ⟨h1, h2, h3⟩

/-- Exact `r = 0` ultrametric shell covariance for EVERY level `k ≥ 1`:
`E_{|x-y|_3 = 1}[syrDens k x · syrDens k y] = 6 / 7` identically! -/
theorem syrDensRadialGreen_zero {k : ℕ} (hk : 0 < k) :
    syrDensRadialGreen k 0 hk = 6 / 7 := by
  rw [(syrDensRadialGreen_eq hk).1, syrDensMoment_zero, syrDens_one_exact.2.2.2.1]
  norm_num

/-- **Logarithmic `3`-Adic Green's Function Linear Sandwich**:
whenever `c ≤ shellL2 j ≤ C` for all `j ≤ r`, the radial Green's function grows linearly in
`r = -log_3 |x - y|_3`:
`1 + (3 / 5) c r - (3 / 10) C ≤ syrDensRadialGreen k r h ≤ 1 + (3 / 5) C r - (3 / 10) c`. -/
theorem syrDensRadialGreen_linear_sandwich {k r : ℕ} (h : r < k) {c C : ℝ}
    (hb : ∀ j ≤ r, c ≤ shellL2 j ∧ shellL2 j ≤ C) :
    1 + (3 / 5 : ℝ) * c * (r : ℝ) - (3 / 10 : ℝ) * C ≤ syrDensRadialGreen k r h ∧
    syrDensRadialGreen k r h ≤ 1 + (3 / 5 : ℝ) * C * (r : ℝ) - (3 / 10 : ℝ) * c := by
  rw [(syrDensRadialGreen_eq h).2.2]
  have hlo : (r : ℝ) * c ≤ ∑ j ∈ Finset.range r, shellL2 j := by
    calc (r : ℝ) * c = ∑ _j ∈ Finset.range r, c := by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range r, shellL2 j :=
          Finset.sum_le_sum fun j hj => (hb j (by simp only [Finset.mem_range] at hj; omega)).1
  have hhi : ∑ j ∈ Finset.range r, shellL2 j ≤ (r : ℝ) * C := by
    calc ∑ j ∈ Finset.range r, shellL2 j
        ≤ ∑ _j ∈ Finset.range r, C :=
          Finset.sum_le_sum fun j hj => (hb j (by simp only [Finset.mem_range] at hj; omega)).2
      _ = (r : ℝ) * C := by simp [nsmul_eq_mul]
  have hr := hb r le_rfl
  constructor <;> linarith

/-- **Exact Orthogonal Martingale-Difference Decomposition of `syrDens k`**:
1. Pointwise telescoping: `syrDens k x = 1 + ∑_{r < k} Δ_r(x)`,
2. Zero mean: `E[Δ_r] = 0`,
3. Exact orthogonality: for `r < s < k`, `E[Δ_r · Δ_s] = 0`,
4. Exact shell energy: `E[Δ_r^2] = (3 / 5) · shellL2 r`. -/
theorem syrDens_martingale_diff_properties (k : ℕ) :
    (∀ x : ZMod (3 ^ k),
      syrDens k x = 1 + ∑ r : Fin k, syrDensMartDiff k r.val r.isLt x) ∧
    (∀ r (hr : r < k),
      (((3 ^ k : ℕ) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ k), syrDensMartDiff k r hr x = 0) ∧
    (∀ r s (hrs : r < s) (hs : s < k),
      (((3 ^ k : ℕ) : ℝ)⁻¹) *
        ∑ x : ZMod (3 ^ k), syrDensMartDiff k r (lt_trans hrs hs) x * syrDensMartDiff k s hs x = 0) ∧
    (∀ r (hr : r < k),
      (((3 ^ k : ℕ) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ k), (syrDensMartDiff k r hr x) ^ 2 =
        (3 / 5 : ℝ) * shellL2 r) := by
  have hpull_eq : ∀ {m : ℕ} (hm : m ≤ k) (f : ZMod (3 ^ m) → ℝ),
      ∑ x : ZMod (3 ^ k), f (projThreePow m k hm x) =
        ((3 ^ (k - m) : ℕ) : ℝ) * ∑ y : ZMod (3 ^ m), f y := by
    intro m hm f
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ m))))
      (g := projThreePow m k hm) (fun _ _ => Finset.mem_univ _)]
    have hterm : ∀ y ∈ (Finset.univ : Finset (ZMod (3 ^ m))),
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => projThreePow m k hm x = y),
          f (projThreePow m k hm x) = ((3 ^ (k - m) : ℕ) : ℝ) * f y := by
      intro y _
      have hcongr :
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => projThreePow m k hm x = y),
            f (projThreePow m k hm x) =
          ∑ _x ∈ Finset.univ.filter (fun x : ZMod (3 ^ k) => projThreePow m k hm x = y), f y :=
        Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_projThreePow_fiber hm y]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcross_mart : ∀ {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k),
      (((3 ^ k : ℕ) : ℝ)⁻¹) *
        ∑ x : ZMod (3 ^ k),
          syrDens a (projThreePow a k (le_trans hab hb) x) *
            syrDens b (projThreePow b k hb x) =
      syrDensMoment a 2 := by
    intro a b hab hb
    have hcomp :
        ∑ x : ZMod (3 ^ k),
          syrDens a (projThreePow a k (le_trans hab hb) x) * syrDens b (projThreePow b k hb x) =
        ∑ x : ZMod (3 ^ k),
          (fun y : ZMod (3 ^ b) => syrDens a (projThreePow a b hab y) * syrDens b y)
            (projThreePow b k hb x) :=
      Finset.sum_congr rfl fun x _ => by dsimp only; rw [projThreePow_comp hab hb x]
    rw [hcomp, hpull_eq hb (fun y : ZMod (3 ^ b) => syrDens a (projThreePow a b hab y) * syrDens b y)]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (ZMod (3 ^ b))))
      (t := (Finset.univ : Finset (ZMod (3 ^ a))))
      (g := projThreePow a b hab) (fun _ _ => Finset.mem_univ _)
      (fun y => syrDens a (projThreePow a b hab y) * syrDens b y)
    rw [← hfib]
    have hinner : ∀ u ∈ (Finset.univ : Finset (ZMod (3 ^ a))),
        ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ b) => projThreePow a b hab y = u),
          syrDens a (projThreePow a b hab y) * syrDens b y =
        ((3 ^ (b - a) : ℕ) : ℝ) * (syrDens a u) ^ (2 : ℝ) := by
      intro u _
      have hcongr :
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ b) => projThreePow a b hab y = u),
            syrDens a (projThreePow a b hab y) * syrDens b y =
          ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ b) => projThreePow a b hab y = u),
            syrDens a u * syrDens b y :=
        Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2]
      rw [hcongr, ← Finset.mul_sum, syrDens_martingale_tower hab u,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    unfold syrDensMoment
    have hpow : 3 ^ k = 3 ^ (k - b) * 3 ^ (b - a) * 3 ^ a := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hne : ((3 ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_g k).ne'
    have hnea : ((3 ^ a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_g a).ne'
    rw [hpow] at hne ⊢
    push_cast at hne ⊢
    field_simp [hne, hnea]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    have htele : ∀ m : ℕ, (hm : m ≤ k) →
        ∑ r : Fin m, syrDensMartDiff k r.val (lt_of_lt_of_le r.isLt hm) x =
          syrDens m (projThreePow m k hm x) - syrDens 0 (projThreePow 0 k (Nat.zero_le k) x) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          rw [Fin.sum_univ_castSucc]
          have hcongr :
              ∑ i : Fin m, syrDensMartDiff k (i.castSucc).val (lt_of_lt_of_le i.castSucc.isLt hm) x =
              ∑ r : Fin m, syrDensMartDiff k r.val (lt_of_lt_of_le r.isLt (Nat.le_of_succ_le hm)) x :=
            Finset.sum_congr rfl fun _ _ => rfl
          rw [hcongr, ih (Nat.le_of_succ_le hm)]
          dsimp only [syrDensMartDiff, Fin.val_last]
          ring
    have h := htele k le_rfl
    rw [projThreePow_self, syrDens_zero_eval] at h
    linarith
  · intro r hr
    unfold syrDensMartDiff
    rw [Finset.sum_sub_distrib, hpull_eq hr, hpull_eq hr.le]
    have hm1 := syrDens_mean_eq_one (r + 1)
    have hm0 := syrDens_mean_eq_one r
    have hne1 : ((3 ^ (r + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_g _).ne'
    have hne0 : ((3 ^ r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_g _).ne'
    have hs1 : ∑ y : ZMod (3 ^ (r + 1)), syrDens (r + 1) y = ((3 ^ (r + 1) : ℕ) : ℝ) := by
      field_simp [hne1] at hm1; linarith
    have hs0 : ∑ y : ZMod (3 ^ r), syrDens r y = ((3 ^ r : ℕ) : ℝ) := by
      field_simp [hne0] at hm0; linarith
    rw [hs1, hs0]
    have hp1 : 3 ^ (k - (r + 1)) * 3 ^ (r + 1) = 3 ^ k := by rw [← pow_add]; congr 1; omega
    have hp0 : 3 ^ (k - r) * 3 ^ r = 3 ^ k := by rw [← pow_add]; congr 1; omega
    have hp1R : ((3 ^ (k - (r + 1)) : ℕ) : ℝ) * ((3 ^ (r + 1) : ℕ) : ℝ) = ((3 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hp1
    have hp0R : ((3 ^ (k - r) : ℕ) : ℝ) * ((3 ^ r : ℕ) : ℝ) = ((3 ^ k : ℕ) : ℝ) := by
      exact_mod_cast hp0
    rw [hp1R, hp0R, sub_self, mul_zero]
  · intro r s hrs hs
    have hpt : ∀ x : ZMod (3 ^ k),
        syrDensMartDiff k r (lt_trans hrs hs) x * syrDensMartDiff k s hs x =
          syrDens (r + 1) (projThreePow (r + 1) k (lt_trans hrs hs) x) *
            syrDens (s + 1) (projThreePow (s + 1) k hs x) -
          syrDens (r + 1) (projThreePow (r + 1) k (lt_trans hrs hs) x) *
            syrDens s (projThreePow s k hs.le x) -
          syrDens r (projThreePow r k (lt_trans hrs hs).le x) *
            syrDens (s + 1) (projThreePow (s + 1) k hs x) +
          syrDens r (projThreePow r k (lt_trans hrs hs).le x) *
            syrDens s (projThreePow s k hs.le x) := fun x => by
      unfold syrDensMartDiff; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub]
    rw [hcross_mart (by omega : r + 1 ≤ s + 1) hs,
      hcross_mart (by omega : r + 1 ≤ s) hs.le,
      hcross_mart (by omega : r ≤ s + 1) hs,
      hcross_mart (by omega : r ≤ s) hs.le]
    ring
  · intro r hr
    have hpt : ∀ x : ZMod (3 ^ k),
        (syrDensMartDiff k r hr x) ^ 2 =
          syrDens (r + 1) (projThreePow (r + 1) k hr x) *
            syrDens (r + 1) (projThreePow (r + 1) k hr x) -
          2 * (syrDens r (projThreePow r k hr.le x) *
            syrDens (r + 1) (projThreePow (r + 1) k hr x)) +
          syrDens r (projThreePow r k hr.le x) *
            syrDens r (projThreePow r k hr.le x) := fun x => by
      unfold syrDensMartDiff; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 := hcross_mart (le_rfl : r + 1 ≤ r + 1) hr
    have h2 := hcross_mart (Nat.le_succ r) hr
    have h3 := hcross_mart (le_rfl : r ≤ r) hr.le
    have hinc := (syrDens_l2_increment_eq_shell r).2.1
    calc (((3 ^ k : ℕ) : ℝ)⁻¹) *
            ((∑ x : ZMod (3 ^ k),
                syrDens (r + 1) (projThreePow (r + 1) k hr x) *
                  syrDens (r + 1) (projThreePow (r + 1) k hr x)) -
              2 * (∑ x : ZMod (3 ^ k),
                syrDens r (projThreePow r k hr.le x) *
                  syrDens (r + 1) (projThreePow (r + 1) k hr x)) +
              (∑ x : ZMod (3 ^ k),
                syrDens r (projThreePow r k hr.le x) *
                  syrDens r (projThreePow r k hr.le x)))
        = ((((3 ^ k : ℕ) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ k),
              syrDens (r + 1) (projThreePow (r + 1) k hr x) *
                syrDens (r + 1) (projThreePow (r + 1) k hr x)) -
          2 * ((((3 ^ k : ℕ) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ k),
              syrDens r (projThreePow r k hr.le x) *
                syrDens (r + 1) (projThreePow (r + 1) k hr x)) +
          ((((3 ^ k : ℕ) : ℝ)⁻¹) * ∑ x : ZMod (3 ^ k),
              syrDens r (projThreePow r k hr.le x) *
                syrDens r (projThreePow r k hr.le x)) := by ring
      _ = syrDensMoment (r + 1) 2 - 2 * syrDensMoment r 2 + syrDensMoment r 2 := by
          rw [h1, h2, h3]
      _ = syrDensMoment (r + 1) 2 - syrDensMoment r 2 := by ring
      _ = (3 / 5 : ℝ) * shellL2 r := hinc

end ThreeAdicRadialGreenFunction

/-!
## §2. Exact `U^n` Singular Locus, `C_k(4, 2)` Identity, & `shellL2` Bridge (`[IJ2]`)
-/

section UnSingularLocus

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder

/-- The singular affine map `U(i) = 4i + 2` on `ZMod (3^m)`. -/
def singularMapU (m : ℕ) (i : ZMod (3 ^ m)) : ZMod (3 ^ m) := 4 * i + 2

/-- Exact natural-number orbit shift `uShift t = 2(4^t - 1)/3` (`0, 2, 10, 42, ...`) in
`U^t(i) = 4^t i + uShift t`. -/
def uShift : ℕ → ℕ
  | 0 => 0
  | t + 1 => 4 * uShift t + 2

/-- General `2`-point affine-shift autocorrelation `C_m(a, b) = E[syrDens m i · syrDens m (a*i + b)]`. -/
noncomputable def syrDensAffineCorr (m : ℕ) (a b : ZMod (3 ^ m)) : ℝ :=
  (((3 ^ m : ℕ) : ℝ)⁻¹) * ∑ i : ZMod (3 ^ m), syrDens m i * syrDens m (a * i + b)

/-- `2`-point autocorrelation along the `t`-th iterate of the singular map `U(i) = 4i + 2`:
`syrDensUCorr m t = E[syrDens m i · syrDens m (U^t(i))]`. -/
noncomputable def syrDensUCorr (m t : ℕ) : ℝ :=
  (((3 ^ m : ℕ) : ℝ)⁻¹) * ∑ i : ZMod (3 ^ m), syrDens m i * syrDens m ((singularMapU m)^[t] i)

/-- Source-density cross-correlation along the `t`-th iterate of `U`:
`syrDensUCross n t = E[syrDensRhs n i · syrDens (n + 1) (U^t(i))]`. -/
noncomputable def syrDensUCross (n t : ℕ) : ℝ :=
  (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
    ∑ i : ZMod (3 ^ (n + 1)), syrDensRhs n i * syrDens (n + 1) ((singularMapU (n + 1))^[t] i)

private def singularMapUEquiv (m : ℕ) : ZMod (3 ^ m) ≃ ZMod (3 ^ m) where
  toFun := singularMapU m
  invFun x := inv2ModThreePow m ^ 2 * (x - 2)
  left_inv i := by
    dsimp only [singularMapU]
    have h4 : inv2ModThreePow m ^ 2 * (4 : ZMod (3 ^ m)) = 1 := by
      calc inv2ModThreePow m ^ 2 * (4 : ZMod (3 ^ m))
          = (2 * inv2ModThreePow m) ^ 2 := by ring
        _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]
    calc inv2ModThreePow m ^ 2 * (4 * i + 2 - 2)
        = (inv2ModThreePow m ^ 2 * 4) * i := by ring
      _ = i := by rw [h4, one_mul]
  right_inv x := by
    dsimp only [singularMapU]
    have h4 : (4 : ZMod (3 ^ m)) * inv2ModThreePow m ^ 2 = 1 := by
      calc (4 : ZMod (3 ^ m)) * inv2ModThreePow m ^ 2
          = (2 * inv2ModThreePow m) ^ 2 := by ring
        _ = 1 := by rw [two_mul_inv2ModThreePow, one_pow]
    calc 4 * (inv2ModThreePow m ^ 2 * (x - 2)) + 2
        = (4 * inv2ModThreePow m ^ 2) * (x - 2) + 2 := by ring
      _ = x := by rw [h4, one_mul]; ring

/-- Closed-form identity for `uShift t`: `3 * uShift t = 2 * (4^t - 1)` and
`uShift t = 2 * (4^t - 1) / 3`. -/
theorem uShift_closed_form (t : ℕ) :
    3 * uShift t = 2 * (4 ^ t - 1) ∧ uShift t = 2 * (4 ^ t - 1) / 3 := by
  have h3 : 3 * uShift t = 2 * (4 ^ t - 1) := by
    induction t with
    | zero => rfl
    | succ t ih =>
        have h1 : 1 ≤ 4 ^ t := Nat.one_le_pow t 4 (by decide)
        have h2 : 1 ≤ 4 ^ (t + 1) := Nat.one_le_pow (t + 1) 4 (by decide)
        dsimp only [uShift]
        rw [pow_succ']
        omega
  exact ⟨h3, by omega⟩

/-- Exact closed form of the `t`-th iterate of `U(i) = 4i + 2`:
`U^t(i) = 4^t i + 2(4^t - 1)/3` in `ZMod (3^m)`. -/
theorem singularMapU_iterate (m t : ℕ) (i : ZMod (3 ^ m)) :
    (singularMapU m)^[t] i = (4 : ZMod (3 ^ m)) ^ t * i + (uShift t : ZMod (3 ^ m)) := by
  induction t with
  | zero => simp [uShift]
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [singularMapU, uShift]
      push_cast
      rw [pow_succ']
      ring

theorem syrDensUCorr_eq_affineCorr (m t : ℕ) :
    syrDensUCorr m t = syrDensAffineCorr m ((4 : ZMod (3 ^ m)) ^ t) (uShift t : ZMod (3 ^ m)) := by
  unfold syrDensUCorr syrDensAffineCorr
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singularMapU_iterate]

theorem syrDensUCorr_zero (m : ℕ) : syrDensUCorr m 0 = syrDensMoment m 2 := by
  unfold syrDensUCorr syrDensMoment
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.iterate_zero, id_eq]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]

theorem syrDensUCorr_one (m : ℕ) : syrDensUCorr m 1 = syrDensAffineCorr m 4 2 := by
  rw [syrDensUCorr_eq_affineCorr]
  simp [uShift]

theorem syrDensUCross_one (n : ℕ) : syrDensUCross n 1 = syrDensCross n := by
  unfold syrDensUCross syrDensCross
  rfl

/-- **Exact `U^t` Singular Locus Iteration Recurrence (`[IJ2]`, ALL `n t : ℕ`)**:
`C_{n+1}(U^{t+1}) = E[rhs_n(i) · h_{n+1}(U^{t+1}(i))] + (1 / 4) · C_{n+1}(U^t)`. -/
theorem syrDensUCorr_step (n t : ℕ) :
    syrDensUCorr (n + 1) (t + 1) =
      syrDensUCross n (t + 1) + (1 / 4 : ℝ) * syrDensUCorr (n + 1) t := by
  unfold syrDensUCorr syrDensUCross
  have hpt : ∀ i : ZMod (3 ^ (n + 1)),
      syrDens (n + 1) i * syrDens (n + 1) ((singularMapU (n + 1))^[t + 1] i) =
        syrDensRhs n i * syrDens (n + 1) ((singularMapU (n + 1))^[t + 1] i) +
        (1 / 4 : ℝ) *
          (syrDens (n + 1) (singularMapU (n + 1) i) *
            syrDens (n + 1) ((singularMapU (n + 1))^[t] (singularMapU (n + 1) i))) := by
    intro i
    rw [syrDens_recurrence n i, Function.iterate_succ_apply]
    dsimp only [singularMapU]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hbij :
      ∑ i : ZMod (3 ^ (n + 1)),
          syrDens (n + 1) (singularMapU (n + 1) i) *
            syrDens (n + 1) ((singularMapU (n + 1))^[t] (singularMapU (n + 1) i)) =
      ∑ j : ZMod (3 ^ (n + 1)),
          syrDens (n + 1) j * syrDens (n + 1) ((singularMapU (n + 1))^[t] j) :=
    Fintype.sum_equiv (singularMapUEquiv (n + 1)) _ _ fun _ => rfl
  rw [hbij]
  ring

/-- **EXACT `C_k(4, 2)` SINGULAR-LOCUS IDENTITY & `shellL2` BRIDGE (`[IJ2]`, ALL `n : ℕ`)**:
1. `C_{n+1}(4, 2) = R_n + (1 / 4) E[h_{n+1}^2]`,
2. `C_{n+1}(4, 2) = (9 / 8) shellL2 n + (1 / 4) E[h_{n+1}^2]`,
3. `C_{n+1}(4, 2) = (1 / 4) E[h_n^2] + (51 / 40) shellL2 n`,
4. `shellL2 n = (8 / 9) (C_{n+1}(4, 2) - (1 / 4) E[h_{n+1}^2])`,
5. `shellL2 n = (40 / 51) (C_{n+1}(4, 2) - (1 / 4) E[h_n^2])`,
6. `E[h_{n+1}^2] = (15 / 17) E[h_n^2] + (8 / 17) C_{n+1}(4, 2)`. -/
theorem syrDens_affineCorr_four_two_eq (n : ℕ) :
    (syrDensAffineCorr (n + 1) 4 2 = syrDensCross n + (1 / 4 : ℝ) * syrDensMoment (n + 1) 2) ∧
    (syrDensAffineCorr (n + 1) 4 2 = (9 / 8 : ℝ) * shellL2 n + (1 / 4 : ℝ) * syrDensMoment (n + 1) 2) ∧
    (syrDensAffineCorr (n + 1) 4 2 = (1 / 4 : ℝ) * syrDensMoment n 2 + (51 / 40 : ℝ) * shellL2 n) ∧
    (shellL2 n = (8 / 9 : ℝ) * (syrDensAffineCorr (n + 1) 4 2 - (1 / 4 : ℝ) * syrDensMoment (n + 1) 2)) ∧
    (shellL2 n = (40 / 51 : ℝ) * (syrDensAffineCorr (n + 1) 4 2 - (1 / 4 : ℝ) * syrDensMoment n 2)) ∧
    (syrDensMoment (n + 1) 2 = (15 / 17 : ℝ) * syrDensMoment n 2 + (8 / 17 : ℝ) * syrDensAffineCorr (n + 1) 4 2) := by
  have h1 : syrDensAffineCorr (n + 1) 4 2 = syrDensCross n + (1 / 4 : ℝ) * syrDensMoment (n + 1) 2 := by
    have hstep := syrDensUCorr_step n 0
    rwa [syrDensUCorr_one, syrDensUCross_one, syrDensUCorr_zero] at hstep
  have hinc := syrDens_l2_increment_eq_shell n
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hinc.1, hinc.2.1, hinc.2.2]

/-- **Exact Closed `U^t` Geometric Singular-Locus Expansion (`[IJ2]`, ALL `n t : ℕ`)**:
`C_{n+1}(4^t, 2(4^t-1)/3) = (1 / 4)^t · E[h_{n+1}^2] + ∑_{j < t} (1 / 4)^(t - 1 - j) · uCross n (j + 1)`,
explaining the exact `4^{-t}` geometric slope decay along the singular `U^t` orbit! -/
theorem syrDensUCorr_closed_form (n t : ℕ) :
    syrDensUCorr (n + 1) t =
      (1 / 4 : ℝ) ^ t * syrDensMoment (n + 1) 2 +
      ∑ j ∈ Finset.range t, (1 / 4 : ℝ) ^ (t - 1 - j) * syrDensUCross n (j + 1) := by
  induction t with
  | zero =>
      simp [syrDensUCorr_zero]
  | succ t ih =>
      rw [syrDensUCorr_step, ih, Finset.sum_range_succ]
      have hsub_t : t + 1 - 1 - t = 0 := by omega
      rw [hsub_t, pow_zero, one_mul, mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
      have hcongr :
          ∑ j ∈ Finset.range t, (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (t - 1 - j) * syrDensUCross n (j + 1)) =
          ∑ j ∈ Finset.range t, (1 / 4 : ℝ) ^ (t + 1 - 1 - j) * syrDensUCross n (j + 1) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjt : j < t := Finset.mem_range.mp hj
        have hexp : t + 1 - 1 - j = (t - 1 - j) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hcongr]
      ring

/-- Explicit singular-locus identities at `U^1(i) = 4i + 2`, `U^2(i) = 16i + 10`, and
`U^3(i) = 64i + 42` showing exact `1/4`, `1/16`, `1/64` diagonal coefficients. -/
theorem syrDensUCorr_one_two_three (n : ℕ) :
    (syrDensAffineCorr (n + 1) 4 2 =
      (1 / 4 : ℝ) * syrDensMoment (n + 1) 2 + syrDensUCross n 1) ∧
    (syrDensAffineCorr (n + 1) 16 10 =
      (1 / 16 : ℝ) * syrDensMoment (n + 1) 2 +
      (1 / 4 : ℝ) * syrDensUCross n 1 + syrDensUCross n 2) ∧
    (syrDensAffineCorr (n + 1) 64 42 =
      (1 / 64 : ℝ) * syrDensMoment (n + 1) 2 +
      (1 / 16 : ℝ) * syrDensUCross n 1 + (1 / 4 : ℝ) * syrDensUCross n 2 + syrDensUCross n 3) := by
  have h1 := syrDensUCorr_closed_form n 1
  have h2 := syrDensUCorr_closed_form n 2
  have h3 := syrDensUCorr_closed_form n 3
  rw [syrDensUCorr_eq_affineCorr] at h1 h2 h3
  have ha1 : ((4 : ZMod (3 ^ (n + 1))) ^ 1) = 4 := by norm_num
  have ha2 : ((4 : ZMod (3 ^ (n + 1))) ^ 2) = 16 := by norm_num
  have ha3 : ((4 : ZMod (3 ^ (n + 1))) ^ 3) = 64 := by norm_num
  have hb1 : (uShift 1 : ZMod (3 ^ (n + 1))) = 2 := by simp [uShift]
  have hb2 : (uShift 2 : ZMod (3 ^ (n + 1))) = 10 := by norm_num [uShift]
  have hb3 : (uShift 3 : ZMod (3 ^ (n + 1))) = 42 := by norm_num [uShift]
  rw [ha1, hb1, Finset.sum_range_one] at h1
  rw [ha2, hb2, Finset.sum_range_succ, Finset.sum_range_one] at h2
  rw [ha3, hb3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
  norm_num at h1 h2 h3
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Unconditional Cauchy–Schwarz upper bound along every iterate `U^t` and immediate growth
bound `E[h_{n+1}^2] ≤ (5 / 3) E[h_n^2]` (`shellL2 n ≤ (10 / 9) E[h_n^2]`). -/
theorem syrDensUCorr_le_moment_and_growth_bound (m t : ℕ) :
    syrDensUCorr m t ≤ syrDensMoment m 2 ∧
    syrDensMoment (m + 1) 2 ≤ (5 / 3 : ℝ) * syrDensMoment m 2 ∧
    shellL2 m ≤ (10 / 9 : ℝ) * syrDensMoment m 2 := by
  have hcs : ∀ k s : ℕ, syrDensUCorr k s ≤ syrDensMoment k 2 := by
    intro k s
    have hbij :
        ∑ i : ZMod (3 ^ k), (syrDens k ((singularMapU k)^[s] i)) ^ (2 : ℝ) =
          ∑ i : ZMod (3 ^ k), (syrDens k i) ^ (2 : ℝ) := by
      have heq : (singularMapU k)^[s] = ((singularMapUEquiv k) ^ s : Equiv.Perm (ZMod (3 ^ k))) := by
        induction s with
        | zero => rfl
        | succ s ih =>
            ext i
            rw [Function.iterate_succ_apply', ih, pow_succ']
            rfl
      rw [heq]
      exact Fintype.sum_equiv ((singularMapUEquiv k) ^ s) _ _ fun _ => rfl
    have hpt : ∀ i : ZMod (3 ^ k),
        2 * (syrDens k i * syrDens k ((singularMapU k)^[s] i)) ≤
          (syrDens k i) ^ (2 : ℝ) + (syrDens k ((singularMapU k)^[s] i)) ^ (2 : ℝ) := by
      intro i
      have h2r : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := fun x => by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2r, h2r]
      nlinarith [sq_nonneg (syrDens k i - syrDens k ((singularMapU k)^[s] i))]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod (3 ^ k)))) fun i _ => hpt i
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hbij] at hsum
    unfold syrDensUCorr syrDensMoment
    have hinv_nn : (0 : ℝ) ≤ (((3 ^ k : ℕ) : ℝ)⁻¹) := by positivity
    nlinarith
  have h1 := hcs m t
  have h1m : syrDensAffineCorr (m + 1) 4 2 ≤ syrDensMoment (m + 1) 2 := by
    rw [← syrDensUCorr_one]; exact hcs (m + 1) 1
  have hrel := (syrDens_affineCorr_four_two_eq m).2.2.2.2.2
  have hinc := (syrDens_l2_increment_eq_shell m).2.1
  exact ⟨h1, by linarith, by linarith⟩

/-- Exact `n = 0` (`ZMod 3`) witness: `C_1(4, 2) = 6 / 7 = syrDensRadialGreen 1 0`. -/
theorem syrDens_affineCorr_one_four_two_exact :
    syrDensAffineCorr 1 4 2 = 6 / 7 := by
  rw [(syrDens_affineCorr_four_two_eq 0).1, syrDens_one_exact.2.2.2.2.2.1,
    syrDens_one_exact.2.2.2.1]
  norm_num

end UnSingularLocus

/-!
## §3. Exact Shell-1 `3`-Adic Fourier Cascade & Cramér-Tilted Damping (`[IG3B]`)
-/

section ShellOneFourierCascade

open scoped BigOperators
open TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier
open KirchhoffIntegralityGaltonWatsonPhaseTransitionAndDoubleMillenniumLadder

/-- Shell-1 `3`-adic frequency at level `m + 1`:
`shellOneFreq m c e = c · 3^m + 2^e (mod 3^(m+1))` (with `c = ±1` giving `±3^m + 2^e`,
and negation giving all four combinations `±3^m ± 2^e`). -/
def shellOneFreq (m : ℕ) (c e : ℤ) : ZMod (3 ^ (m + 1)) :=
  (c : ZMod (3 ^ (m + 1))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + twoZPow3 (m + 1) e

/-- Restriction of Tao's `3`-adic Syracuse characteristic function `syrCharFun (m + 1)` to
the Shell-1 frequency `c · 3^m + 2^e (mod 3^(m+1))`. -/
noncomputable def shellOneChar (m : ℕ) (c e : ℤ) : ℂ :=
  syrCharFun (m + 1) (shellOneFreq m c e)

/-- Cramér saddle-point exponential tilt parameter `r = 1 - log_3 2 ≈ 0.369070`. -/
noncomputable def cramerTiltR : ℝ :=
  1 - Real.log 2 / Real.log 3

/-- Asymptotic Shell-1 / Shell-0 Cramér-tilted damping profile `r ↦ √(1 - r + r^2) / (1 + r)`. -/
noncomputable def shellOneDampingFn (r : ℝ) : ℝ :=
  Real.sqrt (1 - r + r ^ 2) / (1 + r)

/-- Exact Cramér-tilted Shell-1 damping constant `√(1 - r + r^2) / (1 + r) ≈ 0.639753` at
`r = 1 - log_3 2`. -/
noncomputable def shellOneDamping : ℝ :=
  shellOneDampingFn cramerTiltR

theorem shellOneFreq_zero (m : ℕ) (e : ℤ) :
    shellOneFreq m 0 e = twoZPow3 (m + 1) e := by
  simp [shellOneFreq]

theorem shellOneChar_zero (m : ℕ) (e : ℤ) :
    shellOneChar m 0 e = twoPowChar (m + 1) e := by
  simp [shellOneChar, shellOneFreq_zero, twoPowChar]

/-- Exact annihilation of the Shell-1 perturbation `c · 3^m` under multiplication by `3` in
`ZMod (3^(m+1))`: `3 · (c · 3^m + 2^e) = 3 · 2^e`. -/
theorem three_mul_shellOneFreq (m : ℕ) (c e : ℤ) :
    (3 : ZMod (3 ^ (m + 1))) * shellOneFreq m c e = 3 * twoZPow3 (m + 1) e := by
  unfold shellOneFreq
  have hzero : (3 : ZMod (3 ^ (m + 1))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
    have hnat : ((3 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
      rw [← pow_succ', ZMod.natCast_self]
    rw [Nat.cast_mul, Nat.cast_ofNat] at hnat
    exact hnat
  calc (3 : ZMod (3 ^ (m + 1))) *
          ((c : ZMod (3 ^ (m + 1))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) + twoZPow3 (m + 1) e)
      = (c : ZMod (3 ^ (m + 1))) *
          ((3 : ZMod (3 ^ (m + 1))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) +
        3 * twoZPow3 (m + 1) e := by ring
    _ = 3 * twoZPow3 (m + 1) e := by rw [hzero, mul_zero, zero_add]

/-- **Exact 1-Step Collapse of Shell-1 Frequencies Onto Shell 0**:
for EVERY `m : ℕ` and EVERY `c e : ℤ`,
`syrCharFun (m + 1) (3 · shellOneFreq m c e) = twoPowChar m e`! -/
theorem syrCharFun_three_mul_shellOneFreq (m : ℕ) (c e : ℤ) :
    syrCharFun (m + 1) (3 * shellOneFreq m c e) = twoPowChar m e := by
  rw [three_mul_shellOneFreq, syrCharFun_three_mul, projThree_twoZPow3]
  rfl

/-- Exact sign-flip action of multiplication by `2` on Shell-1 frequencies (`2 ≡ -1 mod 3`):
`2 · shellOneFreq m c e = shellOneFreq m (-c) (e + 1)`. -/
theorem two_mul_shellOneFreq (m : ℕ) (c e : ℤ) :
    (2 : ZMod (3 ^ (m + 1))) * shellOneFreq m c e = shellOneFreq m (-c) (e + 1) := by
  unfold shellOneFreq
  have h23 : (2 : ZMod (3 ^ (m + 1))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) =
      -((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) := by
    have h3 : (3 : ZMod (3 ^ (m + 1))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
      have hnat : ((3 * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))) = 0 := by
        rw [← pow_succ', ZMod.natCast_self]
      rw [Nat.cast_mul, Nat.cast_ofNat] at hnat
      exact hnat
    linear_combination h3
  rw [mul_add, ← twoZPow3_add_one, Int.cast_neg]
  linear_combination (c : ZMod (3 ^ (m + 1))) * h23

/-- Exact additive character factorization on Shell-1 frequencies:
`e_{3^(m+1)}(c · 3^m + 2^e) = e_3(c) · e_{3^(m+1)}(2^e)`. -/
theorem e3_shellOneFreq (m : ℕ) (c e : ℤ) :
    e3 (m + 1) (shellOneFreq m c e) =
      e3 1 (c : ZMod 3) * e3 (m + 1) (twoZPow3 (m + 1) e) := by
  unfold shellOneFreq
  rw [e3_add]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit :
          (c : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) =
            3 * ((c : ZMod (3 ^ (m + 2))) * ((3 ^ m : ℕ) : ZMod (3 ^ (m + 2)))) := by
        rw [pow_succ']; push_cast; ring
      rw [hsplit, e3_three_mul, map_mul, map_intCast, map_natCast]
      exact ih

/-- Exact conjugate symmetry for all four Shell-1 sign patterns `±3^m ± 2^e`:
`syrCharFun (m + 1) (-(shellOneFreq m c e)) = starRingEnd ℂ (shellOneChar m c e)`. -/
theorem syrCharFun_neg_shellOneFreq (m : ℕ) (c e : ℤ) :
    syrCharFun (m + 1) (-(shellOneFreq m c e)) = starRingEnd ℂ (shellOneChar m c e) ∧
    ‖syrCharFun (m + 1) (-(shellOneFreq m c e))‖ = ‖shellOneChar m c e‖ := by
  have hconj : syrCharFun (m + 1) (-(shellOneFreq m c e)) = starRingEnd ℂ (shellOneChar m c e) := by
    unfold shellOneChar syrCharFun
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_ofReal, e3_conj, neg_mul]
  exact ⟨hconj, by rw [hconj, Complex.norm_conj]⟩

/-- **Exact 1-Step Shell-1 `3`-Adic Fourier Cascade Recurrence (`∀ m : ℕ, ∀ c e : ℤ`)**:
`shellOneChar m c (e + 1) = (1/2) shellOneChar m (-c) e + (1/2) e_3(-c) e_{3^(m+1)}(2^e) twoPowChar m e`. -/
theorem shellOneChar_step_eq (m : ℕ) (c e : ℤ) :
    shellOneChar m c (e + 1) =
      (1 / 2 : ℂ) * shellOneChar m (-c) e +
      (1 / 2 : ℂ) * e3 1 ((-c : ℤ) : ZMod 3) *
        e3 (m + 1) (twoZPow3 (m + 1) e) * twoPowChar m e := by
  unfold shellOneChar
  have h2 : shellOneFreq m c (e + 1) = 2 * shellOneFreq m (-c) e := by
    rw [two_mul_shellOneFreq, neg_neg]
  rw [h2, syrCharFun_two_mul, syrCharFun_three_mul_shellOneFreq, e3_shellOneFreq]
  ring

/-- **Exact Finite `N`-Step Unrolling of the Shell-1 Fourier Cascade**:
every step flips `c ↦ -c` while feeding the exact Shell-0 value `twoPowChar m (e - j)` with
alternating cube-root-of-unity twist `e_3((-1)^j c)`. -/
theorem shellOneChar_finite_unroll (m N : ℕ) (c e : ℤ) :
    shellOneChar m c e =
      (1 / 2 : ℂ) ^ N * shellOneChar m ((-1 : ℤ) ^ N * c) (e - (N : ℤ)) +
      ∑ j ∈ Finset.Icc 1 N,
        (1 / 2 : ℂ) ^ j * e3 1 ((((-1 : ℤ) ^ j * c : ℤ) : ZMod 3)) *
          e3 (m + 1) (twoZPow3 (m + 1) (e - (j : ℤ))) *
          twoPowChar m (e - (j : ℤ)) := by
  induction N generalizing c e with
  | zero => simp
  | succ N ih =>
      have hstep : shellOneChar m c e =
          (1 / 2 : ℂ) * shellOneChar m (-c) (e - 1) +
          (1 / 2 : ℂ) * e3 1 ((-c : ℤ) : ZMod 3) *
            e3 (m + 1) (twoZPow3 (m + 1) (e - 1)) * twoPowChar m (e - 1) := by
        have h := shellOneChar_step_eq m c (e - 1)
        rwa [sub_add_cancel] at h
      rw [hstep, ih (-c) (e - 1)]
      have hsplit : Finset.Icc 1 (N + 1) = insert 1 (Finset.Icc 2 (N + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift :
          (1 / 2 : ℂ) *
            ∑ j ∈ Finset.Icc 1 N,
              (1 / 2 : ℂ) ^ j * e3 1 ((((-1 : ℤ) ^ j * -c : ℤ) : ZMod 3)) *
                e3 (m + 1) (twoZPow3 (m + 1) (e - 1 - (j : ℤ))) *
                twoPowChar m (e - 1 - (j : ℤ)) =
          ∑ j ∈ Finset.Icc 2 (N + 1),
            (1 / 2 : ℂ) ^ j * e3 1 ((((-1 : ℤ) ^ j * c : ℤ) : ZMod 3)) *
              e3 (m + 1) (twoZPow3 (m + 1) (e - (j : ℤ))) *
              twoPowChar m (e - (j : ℤ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ _ j₂ _ h; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro j _
          have heq : e - 1 - (j : ℤ) = e - ((j + 1 : ℕ) : ℤ) := by push_cast; ring
          have hsign : (-1 : ℤ) ^ j * -c = (-1 : ℤ) ^ (j + 1) * c := by rw [pow_succ]; ring
          rw [heq, hsign, pow_succ']; ring
      have heN : e - 1 - (N : ℤ) = e - ((N + 1 : ℕ) : ℤ) := by push_cast; ring
      have hsN : (-1 : ℤ) ^ N * -c = (-1 : ℤ) ^ (N + 1) * c := by rw [pow_succ]; ring
      rw [mul_add, ← mul_assoc, ← pow_succ', heN, hsN, hshift]
      simp only [Nat.cast_one, pow_one, neg_one_mul]
      ring

/-- **Exact Closed Finite-Period Shell-1 Cascade (`[IG3B]`)**:
since `syrPeriod (m + 1) = 2 · 3^m` is even, `(-1)^(syrPeriod (m + 1)) = 1`, eliminating the
remainder term identically! -/
theorem shellOneChar_period_cascade (m : ℕ) (c e : ℤ) :
    (1 - (1 / 2 : ℂ) ^ syrPeriod (m + 1)) * shellOneChar m c e =
      ∑ j ∈ Finset.Icc 1 (syrPeriod (m + 1)),
        (1 / 2 : ℂ) ^ j * e3 1 ((((-1 : ℤ) ^ j * c : ℤ) : ZMod 3)) *
          e3 (m + 1) (twoZPow3 (m + 1) (e - (j : ℤ))) *
          twoPowChar m (e - (j : ℤ)) := by
  have hu := shellOneChar_finite_unroll m (syrPeriod (m + 1)) c e
  have heven : Even (syrPeriod (m + 1)) := ⟨3 ^ m, by unfold syrPeriod; simp; ring⟩
  have hs1 : (-1 : ℤ) ^ syrPeriod (m + 1) = 1 := heven.neg_one_pow
  have hper : shellOneChar m ((-1 : ℤ) ^ syrPeriod (m + 1) * c) (e - (syrPeriod (m + 1) : ℤ)) =
      shellOneChar m c e := by
    rw [hs1, one_mul]
    unfold shellOneChar shellOneFreq
    rw [(twoZPow3_add_syrPeriod (m + 1) e).2]
  rw [hper] at hu
  linear_combination hu

/-- **Exact Infinite 1-Step Shell-1 → Shell-0 Cascade Series (`[IG3B]`)**:
for EVERY `m : ℕ` and EVERY `c e : ℤ`,
`shellOneChar m c e = ∑' j : ℕ, (1/2)^(j+1) · e_3((-1)^(j+1) c) · e_{3^(m+1)}(2^(e-(j+1))) · twoPowChar m (e-(j+1))`. -/
theorem shellOneChar_tsum_cascade (m : ℕ) (c e : ℤ) :
    HasSum
      (fun j : ℕ =>
        (1 / 2 : ℂ) ^ (j + 1) *
          e3 1 ((((-1 : ℤ) ^ (j + 1) * c : ℤ) : ZMod 3)) *
          e3 (m + 1) (twoZPow3 (m + 1) (e - ((j + 1 : ℕ) : ℤ))) *
          twoPowChar m (e - ((j + 1 : ℕ) : ℤ)))
      (shellOneChar m c e) ∧
    shellOneChar m c e =
      ∑' j : ℕ,
        (1 / 2 : ℂ) ^ (j + 1) *
          e3 1 ((((-1 : ℤ) ^ (j + 1) * c : ℤ) : ZMod 3)) *
          e3 (m + 1) (twoZPow3 (m + 1) (e - ((j + 1 : ℕ) : ℤ))) *
          twoPowChar m (e - ((j + 1 : ℕ) : ℤ)) := by
  let f : ℕ → ℂ := fun j =>
    (1 / 2 : ℂ) ^ (j + 1) *
      e3 1 ((((-1 : ℤ) ^ (j + 1) * c : ℤ) : ZMod 3)) *
      e3 (m + 1) (twoZPow3 (m + 1) (e - ((j + 1 : ℕ) : ℤ))) *
      twoPowChar m (e - ((j + 1 : ℕ) : ℤ))
  have hsumm : Summable f := by
    refine Summable.of_norm_bounded (g := fun j : ℕ => ((1 / 2 : ℝ) ^ (j + 1))) ?_ ?_
    · have hgeom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      simpa [pow_succ'] using hgeom.mul_left (1 / 2 : ℝ)
    · intro j
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_mul, e3_norm, e3_norm, mul_one, mul_one, norm_pow]
      have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
      rw [hhalf]
      exact mul_le_of_le_one_right (by positivity) (norm_twoPowChar_le_one _ _)
  have hpart : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, f j =
        shellOneChar m c e -
          (1 / 2 : ℂ) ^ N * shellOneChar m ((-1 : ℤ) ^ N * c) (e - (N : ℤ)) := by
    intro N
    have hu := shellOneChar_finite_unroll m N c e
    have hsum_eq :
        ∑ j ∈ Finset.range N, f j =
          ∑ k ∈ Finset.Icc 1 N,
            (1 / 2 : ℂ) ^ k * e3 1 ((((-1 : ℤ) ^ k * c : ℤ) : ZMod 3)) *
              e3 (m + 1) (twoZPow3 (m + 1) (e - (k : ℤ))) *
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
      Filter.Tendsto
        (fun N : ℕ => (1 / 2 : ℂ) ^ N * shellOneChar m ((-1 : ℤ) ^ N * c) (e - (N : ℤ)))
        Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hpow : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun _ => norm_nonneg _) (fun N => ?_)
    rw [norm_mul, norm_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    rw [hhalf]
    exact mul_le_of_le_one_right (by positivity) (norm_syrCharFun_le_one _ _)
  have hpart_tend :
      Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, f j)
        Filter.atTop (nhds (shellOneChar m c e)) := by
    simp_rw [hpart]
    simpa using (tendsto_const_nhds (x := shellOneChar m c e)).sub hrem_tend
  have hhas : HasSum f (shellOneChar m c e) :=
    tendsto_nhds_unique (hsumm.hasSum.tendsto_sum_nat) hpart_tend ▸ hsumm.hasSum
  exact ⟨hhas, hhas.tsum_eq.symm⟩

private theorem e3_one_add_neg_eq_neg_one {z : ZMod 3} (hz : z ≠ 0) :
    e3 1 z + e3 1 (-z) = -1 := by
  have hsum := sum_e3_eq 1 (1 : ZMod (3 ^ 1))
  have h10 : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
  simp only [h10, ↓reduceIte, one_mul] at hsum
  have hfin : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    e3_zero] at hsum
  have hcases : z = 1 ∨ z = 2 := by
    fin_cases z
    · exact absurd rfl hz
    · left; rfl
    · right; rfl
  rcases hcases with rfl | rfl
  · have hneg1 : -(1 : ZMod 3) = 2 := by decide
    rw [hneg1]; linear_combination hsum
  · have hneg2 : -(2 : ZMod 3) = 1 := by decide
    rw [hneg2]; linear_combination hsum

/-- **Exact Cramér-Tilted Geometric-Twist Damping Formula (`[IG3B]`, ALL `r ∈ [0, 1)`)**:
for ANY geometric tilt `0 ≤ r < 1` and ANY nonzero Shell-1 shift `c ≢ 0 (mod 3)`, the ratio of
the alternating cube-root-twisted geometric sum to the untwisted Shell-0 geometric sum has exact
modulus `√(1 - r + r^2) / (1 + r)`! -/
theorem shellOne_cramer_tilt_ratio_norm {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {c : ℤ} (hc : (c : ZMod 3) ≠ 0) :
    ‖(∑' j : ℕ, (r : ℂ) ^ j * e3 1 ((((-1 : ℤ) ^ (j + 1) * c : ℤ) : ZMod 3))) /
      (∑' j : ℕ, (r : ℂ) ^ j)‖ = shellOneDampingFn r := by
  have hrC_norm : ‖(r : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hr2C_norm : ‖(r : ℂ) ^ 2‖ < 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    nlinarith
  have hden_eq : ∑' j : ℕ, (r : ℂ) ^ j = (1 - (r : ℂ))⁻¹ := tsum_geometric_of_norm_lt_one hrC_norm
  have hsum_sq : HasSum (fun k : ℕ => ((r : ℂ) ^ 2) ^ k) ((1 - (r : ℂ) ^ 2)⁻¹) :=
    hasSum_geometric_of_norm_lt_one hr2C_norm
  let w₁ : ℂ := e3 1 (-(c : ZMod 3))
  let w₂ : ℂ := e3 1 (c : ZMod 3)
  let f : ℕ → ℂ := fun j => (r : ℂ) ^ j * e3 1 ((((-1 : ℤ) ^ (j + 1) * c : ℤ) : ZMod 3))
  have hfeven : ∀ k : ℕ, f (2 * k) = w₁ * ((r : ℂ) ^ 2) ^ k := by
    intro k
    dsimp only [f, w₁]
    have hpow : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hpow, neg_one_mul, Int.cast_neg, pow_mul]
    ring
  have hfodd : ∀ k : ℕ, f (2 * k + 1) = (r : ℂ) * w₂ * ((r : ℂ) ^ 2) ^ k := by
    intro k
    dsimp only [f, w₂]
    have hpow : (-1 : ℤ) ^ (2 * k + 1 + 1) = 1 := by
      have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
      exact hev.neg_one_pow
    rw [hpow, one_mul, pow_succ, pow_mul]
    ring
  have hsumm_f : Summable f := by
    refine Summable.of_norm_bounded (g := fun j : ℕ => r ^ j)
      (summable_geometric_of_lt_one hr0 hr1) fun j => ?_
    dsimp only [f]
    rw [norm_mul, e3_norm, mul_one, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hpart_even : ∀ N : ℕ,
      ∑ j ∈ Finset.range (2 * N), f j =
        (w₁ + (r : ℂ) * w₂) * ∑ k ∈ Finset.range N, ((r : ℂ) ^ 2) ^ k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        have h2N : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
        rw [h2N, Finset.sum_range_succ, Finset.sum_range_succ, ih, hfeven N, hfodd N,
          Finset.sum_range_succ]
        ring
  have htend_full : Filter.Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (2 * N), f j)
      Filter.atTop (nhds (∑' j : ℕ, f j)) :=
    hsumm_f.hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) fun b => ⟨b, by omega⟩)
  have htend_rhs : Filter.Tendsto
      (fun N : ℕ => (w₁ + (r : ℂ) * w₂) * ∑ k ∈ Finset.range N, ((r : ℂ) ^ 2) ^ k)
      Filter.atTop (nhds ((w₁ + (r : ℂ) * w₂) * (1 - (r : ℂ) ^ 2)⁻¹)) :=
    hsum_sq.tendsto_sum_nat.const_mul (w₁ + (r : ℂ) * w₂)
  simp_rw [hpart_even] at htend_full
  have hnum_eq : ∑' j : ℕ, f j = (w₁ + (r : ℂ) * w₂) * (1 - (r : ℂ) ^ 2)⁻¹ :=
    tendsto_nhds_unique htend_full htend_rhs
  have h1mr : (1 - (r : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have h1pr : (1 + (r : ℂ)) ≠ 0 := by
    intro h0
    have := congrArg Complex.re h0
    simp at this
    linarith
  have hratio : (∑' j : ℕ, f j) / (∑' j : ℕ, (r : ℂ) ^ j) = (w₁ + (r : ℂ) * w₂) / (1 + (r : ℂ)) := by
    rw [hnum_eq, hden_eq, div_inv_eq_mul]
    have hfac : (1 - (r : ℂ) ^ 2) = (1 - (r : ℂ)) * (1 + (r : ℂ)) := by ring
    rw [hfac, mul_inv]
    field_simp [h1mr, h1pr]
  rw [hratio, norm_div]
  have hnorm_den : ‖1 + (r : ℂ)‖ = 1 + r := by
    have h : (1 + (r : ℂ)) = ((1 + r : ℝ) : ℂ) := by push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hnorm_num_sq : ‖w₁ + (r : ℂ) * w₂‖ ^ 2 = 1 - r + r ^ 2 := by
    have hC : ((‖w₁ + (r : ℂ) * w₂‖ ^ 2 : ℝ) : ℂ) = ((1 - r + r ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      have hw1c : starRingEnd ℂ w₁ = w₂ := by dsimp only [w₁, w₂]; rw [e3_conj, neg_neg]
      have hw2c : starRingEnd ℂ w₂ = w₁ := by dsimp only [w₁, w₂]; rw [e3_conj]
      have hw12 : w₁ * w₂ = 1 := by dsimp only [w₁, w₂]; rw [← e3_add, neg_add_cancel, e3_zero]
      have hw11 : w₁ * w₁ = w₂ := by
        dsimp only [w₁, w₂]; rw [← e3_add]
        congr 1
        have h3 : (3 : ZMod 3) = 0 := rfl
        linear_combination -(c : ZMod 3) * h3
      have hw22 : w₂ * w₂ = w₁ := by
        dsimp only [w₁, w₂]; rw [← e3_add]
        congr 1
        have h3 : (3 : ZMod 3) = 0 := rfl
        linear_combination (c : ZMod 3) * h3
      have hwsum : w₂ + w₁ = -1 := e3_one_add_neg_eq_neg_one hc
      rw [map_add, map_mul, Complex.conj_ofReal, hw1c, hw2c]
      calc (w₁ + (r : ℂ) * w₂) * (w₂ + (r : ℂ) * w₁)
          = w₁ * w₂ + (r : ℂ) * (w₁ * w₁ + w₂ * w₂) + (r : ℂ) ^ 2 * (w₁ * w₂) := by ring
        _ = 1 + (r : ℂ) * (w₂ + w₁) + (r : ℂ) ^ 2 * 1 := by rw [hw12, hw11, hw22]
        _ = 1 - (r : ℂ) + (r : ℂ) ^ 2 := by rw [hwsum]; ring
        _ = ((1 - r + r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    exact Complex.ofReal_injective hC
  have hnorm_num : ‖w₁ + (r : ℂ) * w₂‖ = Real.sqrt (1 - r + r ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_num_sq]
  rw [hnorm_num, hnorm_den]
  rfl

/-- Pure-algebra monotonicity of `shellOneDampingFn` on `[0, 1]`:
`(1 - r + r^2)/(1 + r)^2 = 1 - 3r/(1 + r)^2`, hence `shellOneDampingFn` is strictly antitone
on `[0, 1]` with `shellOneDampingFn 0 = 1` and `shellOneDampingFn 1 = 1 / 2`. -/
theorem shellOneDampingFn_strictAntiOn :
    StrictAntiOn shellOneDampingFn (Set.Icc (0 : ℝ) 1) ∧
    shellOneDampingFn 0 = 1 ∧
    shellOneDampingFn 1 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hlt
    unfold shellOneDampingFn
    have hp1 : 0 < 1 + r₁ := by linarith [hr₁.1]
    have hp2 : 0 < 1 + r₂ := by linarith [hr₂.1]
    have hq1 : 0 ≤ 1 - r₁ + r₁ ^ 2 := by nlinarith
    have hq2 : 0 ≤ 1 - r₂ + r₂ ^ 2 := by nlinarith
    rw [div_lt_div_iff₀ hp2 hp1]
    have hsq_lt : (Real.sqrt (1 - r₂ + r₂ ^ 2) * (1 + r₁)) ^ 2 <
        (Real.sqrt (1 - r₁ + r₁ ^ 2) * (1 + r₂)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hq2, Real.sq_sqrt hq1]
      have hdiff :
          (1 - r₁ + r₁ ^ 2) * (1 + r₂) ^ 2 - (1 - r₂ + r₂ ^ 2) * (1 + r₁) ^ 2 =
            3 * (r₂ - r₁) * (1 - r₁ * r₂) := by ring
      have hprod_lt : r₁ * r₂ < 1 := by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
      have hpos : 0 < 3 * (r₂ - r₁) * (1 - r₁ * r₂) := by nlinarith
      linarith
    have hnn1 : 0 ≤ Real.sqrt (1 - r₂ + r₂ ^ 2) * (1 + r₁) := by positivity
    have hnn2 : 0 ≤ Real.sqrt (1 - r₁ + r₁ ^ 2) * (1 + r₂) := by positivity
    nlinarith
  · unfold shellOneDampingFn; norm_num
  · unfold shellOneDampingFn; norm_num

private theorem fastPow12_eq_w1 (b e : ℕ) (he : e < 4096) : fastPow12 b e = b ^ e := by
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

private theorem pow_2_1054_lt_3_665_chk : Nat.ble (fastPow12 2 1054 + 1) (fastPow12 3 665) = true := by
  decide +kernel

private theorem pow_3_306_lt_2_485_chk : Nat.ble (fastPow12 3 306 + 1) (fastPow12 2 485) = true := by
  decide +kernel

/-- **Exact Rational Bounds on the Cramér Tilt `r = 1 - log_3 2` and Shell-1 Damping Factor
`√(1 - r + r^2) / (1 + r)` (`[IG3B]`)**:
1. `389 / 1054 < cramerTiltR < 179 / 485` (`r ≈ 0.369070`),
2. `639751 / 1000000 < shellOneDamping < 639754 / 1000000` (`≈ 0.639753`). -/
theorem shellOneDamping_bounds :
    ((389 : ℝ) / 1054 < cramerTiltR ∧ cramerTiltR < (179 : ℝ) / 485) ∧
    ((639751 : ℝ) / 1000000 < shellOneDamping ∧ shellOneDamping < (639754 : ℝ) / 1000000) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h2_lt : (2 : ℕ) ^ 1054 < (3 : ℕ) ^ 665 := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp pow_2_1054_lt_3_665_chk)
    rwa [fastPow12_eq_w1 2 1054 (by decide), fastPow12_eq_w1 3 665 (by decide)] at h
  have h3_lt : (3 : ℕ) ^ 306 < (2 : ℕ) ^ 485 := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp pow_3_306_lt_2_485_chk)
    rwa [fastPow12_eq_w1 3 306 (by decide), fastPow12_eq_w1 2 485 (by decide)] at h
  have h2R : ((2 : ℝ) ^ (1054 : ℕ)) < ((3 : ℝ) ^ (665 : ℕ)) := by exact_mod_cast h2_lt
  have h3R : ((3 : ℝ) ^ (306 : ℕ)) < ((2 : ℝ) ^ (485 : ℕ)) := by exact_mod_cast h3_lt
  have hl2 : (1054 : ℝ) * Real.log 2 < (665 : ℝ) * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) h2R
    simpa [Real.log_pow] using h
  have hl3 : (306 : ℝ) * Real.log 3 < (485 : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) h3R
    simpa [Real.log_pow] using h
  have hr_lo : (389 : ℝ) / 1054 < cramerTiltR := by
    unfold cramerTiltR
    have hdiv : Real.log 2 / Real.log 3 < (665 : ℝ) / 1054 := by
      rw [div_lt_div_iff₀ hlog3 (by norm_num)]; linarith
    linarith
  have hr_hi : cramerTiltR < (179 : ℝ) / 485 := by
    unfold cramerTiltR
    have hdiv : (306 : ℝ) / 485 < Real.log 2 / Real.log 3 := by
      rw [div_lt_div_iff₀ (by norm_num) hlog3]; linarith
    linarith
  have hanti := shellOneDampingFn_strictAntiOn.1
  have hr_mem : cramerTiltR ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlo_mem : ((389 : ℝ) / 1054) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhi_mem : ((179 : ℝ) / 485) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd_lo : shellOneDampingFn (179 / 485) < shellOneDamping :=
    hanti hr_mem hhi_mem hr_hi
  have hd_hi : shellOneDamping < shellOneDampingFn (389 / 1054) :=
    hanti hlo_mem hr_mem hr_lo
  have hq_lo : (639751 : ℝ) / 1000000 < shellOneDampingFn (179 / 485) := by
    unfold shellOneDampingFn
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 + (179 : ℝ) / 485)]
    have hsq : ((639751 : ℝ) / 1000000 * (1 + (179 : ℝ) / 485)) ^ 2 <
        1 - (179 : ℝ) / 485 + ((179 : ℝ) / 485) ^ 2 := by norm_num
    have hsr := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at hsr
  have hq_hi : shellOneDampingFn (389 / 1054) < (639754 : ℝ) / 1000000 := by
    unfold shellOneDampingFn
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 1 + (389 : ℝ) / 1054)]
    have hsq : 1 - (389 : ℝ) / 1054 + ((389 : ℝ) / 1054) ^ 2 <
        ((639754 : ℝ) / 1000000 * (1 + (389 : ℝ) / 1054)) ^ 2 := by norm_num
    have hsr := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by positivity)] at hsr
  exact ⟨⟨hr_lo, hr_hi⟩, ⟨lt_trans hq_lo hd_lo, lt_trans hd_hi hq_hi⟩⟩

end ShellOneFourierCascade

/-!
## §4. Complete `46`-Point `{4, 8, ..., 184}` `4ℤ` Witness Ladder (`Reports II4B + IJ4B`)
-/

section FortySixPointWitnessLadder184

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

private def chunksLen16 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen16 rest

private def chunksLast16 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast16 mid oNext rest

private def trajCheckLoop16 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o, _ => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o, p3o =>
      let odd := Nat.beq (cur % 2) 1
      let cur' := if odd then (Nat.add (Nat.mul 3 cur) 1) / 2 else cur / 2
      let o' := if odd then Nat.add o 1 else o
      let p2' := Nat.mul 2 p2t
      let p3' := if odd then Nat.mul 3 p3o else p3o
      let survHere := Nat.ble p2' p3'
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop16 rem (Nat.add t 1) r0 p2' cur' o' p3'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private def trajCheckChunks16 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop16 k t r0 (fastPow12 2 t) cur o (fastPow12 3 o)
      res.1 && res.2.1 && Nat.beq res.2.2.1 mid && Nat.beq res.2.2.2 oNext &&
        trajCheckChunks16 r0 (Nat.add t k) mid oNext rest

private theorem trajCheckLoop16_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop16 rem t r₀ (2 ^ t) cur o (3 ^ o)
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop16, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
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
        simp only [trajCheckLoop16, hbo, ↓reduceIte, hstep, hpow, hpow3, hadd1, haddo]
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
        simp only [trajCheckLoop16, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow, hadd1]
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

private theorem trajCheckChunks16_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen16 chunks < 4096 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks16 r₀ t cur o chunks = true →
      let K := t + chunksLen16 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast16 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast16 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen16, chunksLast16] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen16] at hlt
      dsimp only [trajCheckChunks16] at hchk
      have ho_lt : o < 4096 := by have := compOddCount_le t r₀; omega
      rw [fastPow12_eq_w1 2 t (by omega), fastPow12_eq_w1 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid_b⟩, hoNext_b⟩, hrest⟩
      have hmid := Nat.eq_of_beq_eq_true hmid_b
      have hoNext := Nat.eq_of_beq_eq_true hoNext_b
      have s := trajCheckLoop16_sound k t r₀ cur o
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
      have hlen_eq : t + (k + chunksLen16 rest) = t + k + chunksLen16 rest := by omega
      simpa only [chunksLen16, chunksLast16, hlen_eq] using hrec

private theorem trajCheckChunks16_sound {r₀ K endVal oEnd : ℕ} {chunks : List (ℕ × ℕ × ℕ)}
    (hK : chunksLen16 chunks = K) (hKlt : K < 4096)
    (hEnd : chunksLast16 r₀ 0 chunks = (endVal, oEnd))
    (hchk : trajCheckChunks16 r₀ 0 r₀ 0 chunks = true) :
    IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
      compIter K r₀ = endVal ∧ compOddCount K r₀ = oEnd := by
  have h := trajCheckChunks16_aux r₀ chunks 0 r₀ 0 (by omega) rfl rfl
    (fun j hj1 hj0 => by omega)
    (fun j hj0 => by
      have hj : j = 0 := Nat.le_zero.mp hj0
      rw [hj, compIter_zero])
    hchk
  rw [Nat.zero_add, hK, hEnd] at h
  exact h

private theorem witness_pair_from_chunks16 {d K oEnd oLo r₁ endVal : ℕ}
    {ca cb : List (ℕ × ℕ × ℕ)}
    (hrpos : 0 < r₁) (hKlt : K < 4096) (hoLolt : oLo < 4096)
    (hca_len : chunksLen16 ca = K) (hcb_len : chunksLen16 cb = K)
    (hca_last : chunksLast16 r₁ 0 ca = (endVal, oEnd))
    (hcb_last : chunksLast16 (r₁ + d) 0 cb = (endVal, oEnd))
    (hchkA : trajCheckChunks16 r₁ 0 r₁ 0 ca = true)
    (hchkB : trajCheckChunks16 (r₁ + d) 0 (r₁ + d) 0 cb = true)
    (hchkR : Nat.ble (r₁ + d + 1) (fastPow12 2 K) = true)
    (hchkO : Nat.ble (fastPow12 3 oLo + 1) (fastPow12 2 K) = true) :
    0 < r₁ ∧ r₁ + d < 2 ^ K ∧
    IsCoeffSurv K r₁ ∧ IsCoeffSurv K (r₁ + d) ∧
    (∀ t ≤ K, r₁ ≤ compIter t r₁ ∧ r₁ + d ≤ compIter t (r₁ + d)) ∧
    compOddCount K r₁ = oEnd ∧ compOddCount K (r₁ + d) = oEnd ∧
    3 ^ oLo < 2 ^ K ∧
    compIter K r₁ = endVal ∧ compIter K (r₁ + d) = endVal ∧
    ∀ q : ℕ, compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + (r₁ + d)) := by
  have ⟨hsA, hndA, hendA, hoA⟩ := trajCheckChunks16_sound hca_len hKlt hca_last hchkA
  have ⟨hsB, hndB, hendB, hoB⟩ := trajCheckChunks16_sound hcb_len hKlt hcb_last hchkB
  have hR : r₁ + d < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkR)
    rwa [fastPow12_eq_w1 2 K hKlt] at h
  have hO : 3 ^ oLo < 2 ^ K := by
    have h := Nat.succ_le_iff.mp (Nat.ble_eq.mp hchkO)
    rwa [fastPow12_eq_w1 3 oLo hoLolt, fastPow12_eq_w1 2 K hKlt] at h
  refine ⟨hrpos, hR, hsA, hsB, fun t ht => ⟨hndA t ht, hndB t ht⟩, hoA, hoB, hO, hendA, hendB, ?_⟩
  intro q
  rw [add_comm (2 ^ K * q) r₁, add_comm (2 ^ K * q) (r₁ + d)]
  change _root_.compStep^[K] (r₁ + 2 ^ K * q) = _root_.compStep^[K] ((r₁ + d) + 2 ^ K * q)
  rw [compIter_add_pow_two, compIter_add_pow_two, hoA, hoB]
  change compIter K r₁ + 3 ^ oEnd * q = compIter K (r₁ + d) + 3 ^ oEnd * q
  rw [hendA, hendB]

def w180R1 : ℕ := 1730834858470932221207045852100158409179230691745923390318664196088643808540783959954755977142242435856702286490062905751447737614077849303196262925094920090338870234901015703740000960163000394532953771539728087683182481985506773681146188988768229488886408636555559231141716625984370306825756555850156307477937948557265965214761540492665948729707848423743161275985991
def w180End : ℕ := 6180104085121997984992657404661208534226012787755411190685738180585515923330247600604286117523823408369942524697974539476703203762714211834543618794512550666139763805919002852666069001368080963170617993010016349862427606054467482646707906503896990832485752975962359382602860427591464843953668245969140162806225062805237454999510547287249034451540730420523027346379283
private def w180ChunksA : List (ℕ × ℕ × ℕ) := [(80, 3083471727783814060701308060599454785939253250335042272009159875407775592978254979978450157604167932316605053929592934075628937325639598120775675955844972758870183615190074920004719570296870694634120234020128549969474998743522589577939664532052328982436891065448471962312467795028813109510560638953723307118741649646473359552231413768886959153442817937025650554075489, 51), (80, 1831062016018780923137368286062728123355132664831847180854581296298289800839632121133505259670419375013328382676662528399183527078067621034426221364476189804410718926468960440293728207716251607730760043728230276779107991264830221689397044527469756191576763735458108079340318829799863319141031896410651235547583941481996043882230516989286983290214063131351258520274811, 101), (80, 3262025796730603618097234380386638605988537422516998451820943618445677244648660284780013138175168060886369865060719901924016425789001877015809853590484976889893356659485500356354992861479877144396023841133904653437810541867263259699587821134292388472718976924676683556753301038971317443396631544164454645895663547064473706614945465666506200522678362071781589907366561, 152), (80, 1937093010403493278785637729411568282961216147312209383068264484546187609611770798811818297632479568190410739397361915500840880215529292926407884795062701175339069328357506572896865736197485355085868897626687971672248842337409828630552609223475715134674679763839858456273837743694300636141026184912992584071654909478218859910523108734607767343336067523943475755493243, 202), (80, 3450919365550274816331163658985579792733087229363290311610818396675936696899200211999649806651068444305988623835568145112415504239607657228365782860234642450427906515798113820791937788943861268361940421766371371105130643044329080688499517021121963272536222881489212164845996833138682595176507633882328272358770701191819988913232844352038234087606883211344000219308705, 253), (80, 2049263923410216736080411403888432952878721936017845470795760547111915996602345391494412199577801084632361025242459556138455234935226872128186431258432130816659921584447134799410626939042594320881804513647650571197237937856986411082870451305169775521462485492296589837004884607026050581353262679895922362352760343840593628325722238698572674333159806658887663577521147, 303), (80, 3650751161890155468639106491572660773022706115885975454253080151928704783375402996049696053615432810041112682518179361661418172434758882901430087471093346896893295842288543755334046428435114387339971166264754602079244582542140561839716904780022842499099667438150641451548307035290433964153816968245231726508186104216094092981013135373706517768693699530762452341837558, 354), (80, 2167930298254439181868540026349186012608997601057055540306027792818040828439628318239957579838405975612003751754783697181615671010934764687193806991050472207418190108839534311179356673264516988649108215440313331228955615136990025209502431267701926297104904744486193987640837160997940669899330078408988044840782099492503277385838641526227801972340078470437237433887851, 404), (80, 3862154583816847235649458170614001838442530654223085715294352936970687242342859504594643076135655814517319437702998382069014465251886640685701540070047725279245527618772749290440263781322485840239412119093450720567312123542021303192196529004172297292068255128881252121890915960687692428278963427355481660797523941305938691990770571901001671809200938860689563855900406, 455), (80, 2293468266531700690173320515157938375314309726061467168445910275653141397657244644973230018966945339765143290985848036091132662355961181404572672553100906493773982175051029242729791469447538902049115632623896890175821807336498258611638699835465858675769017762937872238609474479794988713530399221642765501073365240345699700121732088784549817538887663471269257727503467, 505), (80, 4085799707470253277513757010063655272551805660071683243489240036278987315629086908590109641660555184278148817039434226459204712507735917626425850890394674526665678421813238408636979769857966495675080457809861971655742599111665068421548722653199660621502021385683845256510821693725195329875466298578778543809746028181652621800149382051762738867957250585902849813382902, 556), (80, 2426275740425389110802030367756568683745998119619999198100795202276330986789470377290532204027474785366961375676324670003390569349725001162153555015760844976615078397831031530064681389174748603723950484410814056025251088008343753230987795400172343675509174786175360333992244021562411430055884863281073154208869792715673707865214634798915605291059026262647942521147385, 606), (80, 4322395410974483647006762925961048456306437345612297386002089937226998626876962013374261535075304055590635035793704288278559173002083274140397569715784146450271376519198556491795210437801205185718573826662523225724594276116183063640309340362341461161089919388436955104698381253861040289953122333262607023737686661110891251215945607129593514222137958618827726499916142, 657), (80, 2566773673951508176403303190179670070403459687886240620157113516817658217944614240761321342300733235097635596963371396138179039429567316155302019962681026452480027056755095167318139002353902328673364207767667088888488256715050261728749997389310977926820538568560297808034818116674577678978154905967437321337324301562089916289128880695792455946388208083524310489991673, 707), (80, 4572691621337705520776290828203435141425324437425851160818761112554571870270127145852907415852837371120397786003787356479592893605799009712709225686206083314491756121014838195987778489883075118431016283537451173371087916706301331015875508596130820066925054412805965491916442965250715394710015999907800523967877138376648115416551488052489206385839707235678810481377750, 758), (17, w180End, 769)]
private def w180ChunksB : List (ℕ × ℕ × ℕ) := [(80, 182075922053906436470351539670337205654926965179033911119868881482953740989772978312747503356368512235363211829488533164231813120141692629433682889516689796438525472293358733951358685906459917647450165698654570747147529200806265391987759250953157974083915980523666820902588910828656385303489095169578407562054575669974605408199712751639006051051644956363427639567621497151, 61), (80, 324367142951678984191015379771154098867991686176967232546846512895353143349338311362437056234835781025486083006022736918330164271298444863385501836052863595281945625667196935116713070812310823554680949466324808840588643328590879281611618246907684900069248965445197471930899459742556387395876377353457634423547852481711153185605489393101221228911550641529481393091151699020, 112), (80, 577858083813436239135070778782351869135051438786618724744724699176796386857776223467924987388316496481837762485911348466133737779244315507719668133993642201113938452157877931627217920432575796498322435385347807642547824060160084666002883750476493740776748605275700462028177019150651971145383088154100647156479110371830323705717744406424573903990903805929893307320313154818, 163), (80, 83385502369889272597260566145053274049080525314043577206521705220468549644614815892399473760880308510093085974241946512590272636032309339930353748973206275001192997777462973699157541120552752981967329478713599270631199358671468755717210245064985759677818365558360275646710592952078068774085270835644001041601572896589142839506373225751323605261498907940355620616988345273847, 218), (80, 5501880115642210795997549838284866531889593830780169099478294818643569422410423579595917678689351395331256700719394511820061623965803998895299820027077875855493571199986796221106464631482343728958613939051826503494445202210363872910530615475666231850559768473084525206293764209000163851189595180374175258171852380636246020184112128105874653485255668862159600461649302354771, 266), (80, 4481740200498144001807859740304002867945764874071028044630328316533760284569329371198279480476650972090973562205259049274801598803341169344343725162191070096035248505185883806311041115686153779768506471347411799208359370093229281038237677004406299065438455771652641973529682635565972621419585480932382206465486871979378265148354536033778438766620497162987320244039035089, 310), (80, 23952578373161310029741177691208227331801974826327884955354458876804232083726019057082055807770854666679740310001774791860564629344453030716282803897843448990516914021255135578746678616962785495337550821863054944241923706058984226230382612261729869636592918061706358563608442458540537238813193128656965357620209029761793344048427181186888463080399362621332449814797585830, 362), (80, 4741263562282458490746497037625669809575877753511780466649282782893055291797467131990787227106593868663452205087711945736193472500914330370892855889427382717623581768032061538549253044429498654175599667167965255397725930304597185133181817182464112811768426676191306250970510871102496245069834881480456854066790451590104667642829109017860202913507751614846238267912968081, 411), (80, 228056366019801012417864855516586194558192992601218988402416246575182110973103510886809079002734340191433195476924351462793235158658654245849990239596248130014169160360912072851207136023311466380297046220349171598779213583032815932196012841167369982799338397105309056545536696562647550197444511421913836588432991210174373823363011500182247718661506238784858056127072918471, 465), (80, 10969587621304861918377596651064449353038708676150489561194567025230430057611273762322965010588311584791147641343290595334768698936029295861447551068632489631619649749821646286070067974832025694794956548255487484907360254014443739493450940513338302604584263120581191843229719543150557372165780034741476465903372670251030948991540806961749456244155988865513250363659927611742, 519), (80, 80420795642136995261303279229082926729637190807190941281598711634079307333527317621779128076804707692146803165787183879396526356289766066640940023075638378708360548376549971597201672810114354534372608651071513188099981578314903541741343507982928920013024286934415126183902503397593019677938803154926098077807231072699468554892340286924845989138002563282325792876818005198, 565), (80, 143269156196378801603749091185657624206517442965441332648653855899215068438931436308628636115618358601133702272311295439030209729531911593624005270125662135024143764313524580818789371349379730301295552153974159194235051495804690284536598330584776721695141261948868852361908017229238832533369945291884088682879552390067816775733058970241167576831744441783098357931235145193, 616), (80, 28359236291403587208011371557230438921826535424562283149559712078146337990939747769748529931629069908730156469842493835395626734066668361635148454905259784860230501342461729142668375682413707223499562876732814883979063045598277080544069582117322326677910961107534862441926079406582285342382435628535964682742962183548557499227819128377263046811447146498128713565950242319, 665), (80, 4092266304175390370327843552076822125655855059969854804250749693473279303008111210173312126420931913580567677857433174405210020680466052194669582372961502136797314177206953592444157328649880622357504043820770296157961262910709078430165882087718446261222301512242759682199495324230962708881488864146722572466486892439375881607832824457557915741813487076348729273335028867407, 720), (80, 3333492191955187324645916013760304218099061514883445496236876851052282893426922689326769506156718443546769985996760982873623219438627478080565025525244234736264490212219817044875090519124761761336210870698801905387523091278893670310573245766579367828788364666935548843607086921667771522743601663932786581972582433876576476138666034790264631455277146574809852840924384267, 764), (17, w180End, 769)]
def w184R1 : ℕ := 763975922741002625466001813213033674940901426764234173655914175150935371709870055121971610352610540299196750300874461169093595137530474648428908316248928094857994941993888373679780680071497793956571091801089357070627318189001403744364653140805330875281141547834373544960057517487132041022102255808093580892681001537892135766306485033484774614549995656371108260175800135
def w184End : ℕ := 2184740814923636642807765925032273172782187904090321765313360208979105015259069478628586258587042711143358146803817908417398468226678304996706480472381897514854158482418610473981821618954864561075959519081473732449135909188059447915587367216398271612330935834726675382356057966028224242730375315078116411971672005208179517255276914013983333346856784162553208425637540399
private def w184ChunksA : List (ℕ × ℕ × ℕ) := [(80, 1361018439714417614658637955548413095325731794900013689996919185598836117868759105075070646507953301562234961688203378071742769697954605818656429164165060160180828829500421464033715897211893633470847809581141340525360749346317968212519814293752402781545599970225051929971170034856738744302421990688255688001704488834464985033844485495508183945377069061115588590492084897, 51), (80, 808215345581706581519781102999656549352248538066897188576052359187369003575524366183364284558132536751530629547934929413218377313838844841031224355929396172036467647520199006038691000909342835121972363631652961976258722942197677672464087704383854219745925871537048909053918103209308246474320337854959975186249967667879640342421903784873994118978022550230786881556031355, 101), (80, 1439830701274306375307797591335090356972276053093814473486975027137528325511176187330907231819393756409679752062016770030170743347731354725713559685271531827215738697649945966586659293424441464910781652875814525298412127750047420954984221846835146794507668299848799931522671609733078506116878497345311617926323007505540767376710930218118451573023333896121312425786958497, 152), (80, 855016533099832301309267161527800170101903808617293771255703881942003798240011869199447799030101440332218122929537051560770149061842873996586904625480771133773386108422173393574566823189764483953252334575558632364924333433840116727032875206883672076326196302796148948245247226648510984577488040273782218966405602263796850367185177234170543468960440808488409797810857851, 202), (80, 1523206730958811912913443250327661546219045845003009605910708247315994369328319976130828560916741921260534648961079770541345054986015362128790215608045676343066514128290612628749995473410062290635103964024124378340289679852444960628112897560207842068698668735668890727441991829549469717094800263028304826869439314529394767187638699969726142523873341212089529411798786721, 253), (80, 904527828963562717344577406293933750615780764651705881944438542948533408708306263699145135437618076421163442784953482891699150986292004848295468470914042727226309352648046559021463067973063435199336738468031934537482640183720888544982655908241694605113085118694210832880565428622007541657750163279420448361870509905736829175200115351671966905652519835664607130034775931, 303), (80, 1611410802106663901292567254017994991757029814987251612783021482686477434004126935218285271247023664393631860439928918518621913675807928090119612815541262285462101685776668056457836786033706883287902789442026426075593596746559544085411359855587311594564470206541953680300942628184079450597826646529856378383425416186718395113962318995940757119410268377018134989939625718, 354), (80, 956906166952453566026537777893938754212719637337974455066085376332301449253673934341036310299852417998704822244234846447027214198489072522483401729786960367766472032644120933983393637470496166966254981793007206058851416908573836629365788544668636874206451314153525413136131610982953020807706765547443817308859186214266070231319920410844550862969354608251992715744832619, 404), (80, 1704722491287531073740737867400296775044134113553229526971464446831983597148930888406175182577220334991225359207514766367073408151017578180120026279390815115200702842993423325548051809735435591817043169491949335757537789755221327288219146804999184082211976414927798435098130331946032905611758322651715129654460466781524822770519733912166164943829117519124880489457028854, 455), (80, 1012317568383540622499048831562900430412548369455388584287659622635582423663659172637971964373898465197704280410624204551629326286331152158858332295440596753833954371508606559847577611235585465509584794721594341409418880719246868654994922256834031418477576598657928258682906522103998365283362834679553392286614780865395410398055956689430447717153518817800865350607498347, 505), (80, 1803437564463592798513368941012515167526890455664652332580160464198494443090235216351209939520793195516514510885727181002491174799442408623557499318928550232609036752687372114023721865329325834195085084078349602839047802099628019474666123722394886571706224022270315910732009051899633571945335442537130956729766133408793168665081152894605927231354615895708778804613910262, 556), (80, 1070937668341815286555152386274285334009158154283621490260108696826118423124963929319229070603162959430635594485130983582569867353646888415210027240249150081741048112923565202609243554660216307719761641184610603973413663015104705671237960121784852686102430909765260042586662197978165753993843504573305380288956248125111638358991243139254112476865658473369303505925165049, 606), (80, 1907868914465916923929258481058050168605670623827098235389548639919456328221207785285572895637286573700027134007878233277738526291156646080045402710905229998596885486323591951291920966206007402706845951307499068400191344692903662589523521442347749906747276460920134132011080811944930849904713755584714228719319756671227289553582039278440244003028635740918026603558721750, 657), (80, 1132952272383038141688743873644702549831616797818624284645568340491407081814077481572412021198968465669804984754398342878912255820318971642498721083689426703341847840734840998908361175431050641137902642176837347582586985082716061856306130422028258530266906329850824558806663304201358888731113818892474122071957421395088574161562382267739069816506614705394730493885745657, 707), (80, 2018347552757121586275256827136298974806684866933370641491349830974173900726781209314054655686685432744346932766713852648065449982365808457445772255853097349721025572722726031730987161754739002702100401448398366361760471540682429442802630319235458979103916154183560287047605526350014952246826858810893899035885816906264323892551887619677600353117469473393627108861401302, 758), (30, w184End, 777)]
private def w184ChunksB : List (ℕ × ℕ × ℕ) := [(80, 8929641982966293969775323626353138318432126306338989820069786776713963769336928488397538511738681611549823583636302363528704311988280168776204831746086959710946417950352265225525210001607234129202232478661868335186891876461192189442342501581309514649720681404646565712540846598695062901368190680905645568979183151242924766807053669336029194865618950109979376742218571033139, 59), (80, 196396328976354699309306808028916541492596394750256016823980723282530667868852420982557521147626206430621942980148187847412065687262839296370587518490843269804861638347408358467401913220970308934639284362491669760230869674954035674408773312165276575398259986783502884900102099079861903893259842098755273970258742143294752603208522619724380570911659479706081212218115660705, 106), (80, 85020563079546517155550139970745750488855928659136650844932388377443910093109442685702741131703381922235179679510028253511552223940188765198659985855598682865262154357531659380975644617419844061516745820663971904345937731512550159970863315833768583068883305437771787156482235883128552707695558389743305726931447270194676772827403718449676446935454843232067377430294128871105, 162), (80, 151463613789035992680032749863165216733041953985127739696634175574380146846823382593074579254785379850531443822598700072835749595858279599873380393690042164034554028948662750151553789027597209038866791313056485047549250894804475157843692744273821857304956696451429397734800810459103775384948273870379698743241853224224820651995752591501609263895935207901296330452800062949769, 213), (80, 9993759361820764960625101165399787404743159789064746024380156810640239057163107363394366188174743745390367831833644374521764905763246790926992604604387682486859399195714709457228720301043418688856917107962280046290640589511891386681048720892523651812731965574723592062746908393674070813858984525728707969090391342627359067518097510501373221099132991692519402470811841312734, 261), (80, 1978202361943311662832590787564833112596712532293280763812487093428442564845065798710030411202070733133084449370693267084146043207020614603222189545889011444443938554241277824579939729657089732780949447029585840833474534081797583247877068471324586101382317154584239091509796592396330493605499607092092520567410805163846445406162652274106591622662060880598495793386055254015, 310), (80, 2569109304247102711100469702127731829243043045719919953047065159341152762013761667738022228510368509687048328632168793159364845277355123336423771462912191910744794345972514745776027718219617659284219038971579897700118609945765052004885295479039529383380809833104587217438439753794326101915478772575420210753397959811057431853277746308565255712889537309652684031565514233206782, 367), (80, 4576852532442409880244383368995594349298057431078774341372979306350731530435395564061212100038574819862847204944685699275891307667733080713789913488117408043255634971503818459493618282818621581218421624011517883356098502679784494809321056269705205441586356235605573291742310275251523826979616420703691807429936913028061971668226008407536750596505671041276425347633346859975356, 418), (80, 905959425492336801359851472989081118426229677440841853043242037088836194852424980265466145204020552048071796122600854952883859101184932765621166885945734175637376719583267885552582201817609626350841239037971046944321640525304577395378471597195571387834814957925644128146985481739731673391218454748350140218696124926840333337987777910015498863913490043481245612197532962300438, 467), (80, 59776340095479690217946334454957707515430568667971240513602013057008506534915410485099606524314330471459240053966948654569160087881568203828425663713471797717141171683211708752439610365850086152875472543515424265884775487590808347208795164343792721229682420574152005746966947223718999471617292024992948261132316195320733588594806186554178507250198132672323298088022174965275, 515), (80, 35497061581336897053138640865949336042431784838847351862175298416818966123345099763440865239587772467351555117763768103672033793577424928937482259094470654228443670403145545320328917475277120394461859709914155232680977888726978307319853313227898552390893607430346628070938134168540487596600037515458348621311986803885275938834792332424528465694752904675235893211215598130157, 565), (80, 189713395133747552567385579771330824063720339556880696135107475316656400301317985187113472170138508774258803656257498348701504292096485342089210695528416189530181450060070804946619667977393338263632615450930214662078310162136753295542790921693821298784987328372186520764099448385238128822747395304647328202047732486619151400380221748389448262939320801581952008164125223087166, 617), (80, 1390836438645653437544429432691318572913533884769954613598980958501283663273260475473182640919581912227319780691743232059471385666253194992353098576249912668977129519529898532491810384364179396573290698503166820863739490281126770027762647131471509682018764540010777782236077911907854589580536327821256672736384102613324694084561306633982937878207875455129241393994308207913, 663), (80, 22299899577315339742859545664948680288335713431463981794678721645892365591346487069789785813259296309778771514920822582885629931311338318839302327090258985801877591049183875381513273016009369769517337705966689512468059627383100245517673565096782212651243517290453779790991553816595347006894513297260568144742337925319528405222032370175908111198299697246284480311153132253567, 716), (80, 119181404642755272547967640385571318163359934707548603009422716169193994664015703628785613363643088118120942032941686285015616756008718623603715405935869545403676839043704249447683060914455583370556326605126475135295594084005756776168052517720534617257107144988385051389874058725442032915222879185924473844170021602498002061531296412054342623251233454934420287151156886190867, 768), (30, w184End, 777)]

private theorem w180_chkA : trajCheckChunks16 w180R1 0 w180R1 0 w180ChunksA = true := by decide +kernel
private theorem w180_chkB : trajCheckChunks16 (w180R1 + 180) 0 (w180R1 + 180) 0 w180ChunksB = true := by decide +kernel
private theorem w180_chkR : Nat.ble (w180R1 + 180 + 1) (fastPow12 2 1217) = true := by decide +kernel
private theorem w180_chkO : Nat.ble (fastPow12 3 767 + 1) (fastPow12 2 1217) = true := by decide +kernel

/-- Explicit `d = +180` non-dropping `S_{1217}` collision witness (`o = 769`). -/
theorem witness_d180_s1217 :
    0 < w180R1 ∧ w180R1 + 180 < 2 ^ 1217 ∧
    IsCoeffSurv 1217 w180R1 ∧ IsCoeffSurv 1217 (w180R1 + 180) ∧
    (∀ t ≤ 1217, w180R1 ≤ compIter t w180R1 ∧ w180R1 + 180 ≤ compIter t (w180R1 + 180)) ∧
    compOddCount 1217 w180R1 = 769 ∧ compOddCount 1217 (w180R1 + 180) = 769 ∧
    3 ^ 767 < 2 ^ 1217 ∧
    compIter 1217 w180R1 = w180End ∧ compIter 1217 (w180R1 + 180) = w180End ∧
    ∀ q : ℕ, compIter 1217 (2 ^ 1217 * q + w180R1) = compIter 1217 (2 ^ 1217 * q + (w180R1 + 180)) :=
  witness_pair_from_chunks16 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w180_chkA w180_chkB w180_chkR w180_chkO

private theorem w184_chkA : trajCheckChunks16 w184R1 0 w184R1 0 w184ChunksA = true := by decide +kernel
private theorem w184_chkB : trajCheckChunks16 (w184R1 + 184) 0 (w184R1 + 184) 0 w184ChunksB = true := by decide +kernel
private theorem w184_chkR : Nat.ble (w184R1 + 184 + 1) (fastPow12 2 1230) = true := by decide +kernel
private theorem w184_chkO : Nat.ble (fastPow12 3 776 + 1) (fastPow12 2 1230) = true := by decide +kernel

/-- Explicit `d = +184` non-dropping `S_{1230}` collision witness (`o = 777 = MIN_O[1230]` tight!). -/
theorem witness_d184_s1230 :
    0 < w184R1 ∧ w184R1 + 184 < 2 ^ 1230 ∧
    IsCoeffSurv 1230 w184R1 ∧ IsCoeffSurv 1230 (w184R1 + 184) ∧
    (∀ t ≤ 1230, w184R1 ≤ compIter t w184R1 ∧ w184R1 + 184 ≤ compIter t (w184R1 + 184)) ∧
    compOddCount 1230 w184R1 = 777 ∧ compOddCount 1230 (w184R1 + 184) = 777 ∧
    3 ^ 776 < 2 ^ 1230 ∧
    compIter 1230 w184R1 = w184End ∧ compIter 1230 (w184R1 + 184) = w184End ∧
    ∀ q : ℕ, compIter 1230 (2 ^ 1230 * q + w184R1) = compIter 1230 (2 ^ 1230 * q + (w184R1 + 184)) :=
  witness_pair_from_chunks16 (by decide) (by decide) (by decide) rfl rfl rfl rfl
    w184_chkA w184_chkB w184_chkR w184_chkO

/-- **Complete `46`-Point `{4, 8, ..., 184}` `4ℤ` Witness Ladder**:
extends `four_z_witness_44pt_176` (`d = 4..176`, `44` points) with the `2` new certified
witnesses `d = +180 (S_{1217})` and `d = +184 (S_{1230}, o = 777 = MIN_O[1230]` tight!). -/
theorem four_z_witness_46pt_184 :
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
    (IsCoeffSurv 1217 w180R1 ∧ IsCoeffSurv 1217 (w180R1 + 180) ∧ compIter 1217 w180R1 = compIter 1217 (w180R1 + 180)) ∧
    (IsCoeffSurv 1230 w184R1 ∧ IsCoeffSurv 1230 (w184R1 + 184) ∧ compIter 1230 w184R1 = compIter 1230 (w184R1 + 184)) := by
  rcases four_z_witness_44pt_176 with
    ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
     h37, h38, h39, h40, h41, h42, h43, h44⟩
  have h180 := witness_d180_s1217
  have h184 := witness_d184_s1230
  exact ⟨h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33, h34, h35, h36,
    h37, h38, h39, h40, h41, h42, h43, h44,
    ⟨h180.2.2.1, h180.2.2.2.1, h180.2.2.2.2.2.2.2.2.1.trans h180.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h184.2.2.1, h184.2.2.2.1, h184.2.2.2.2.2.2.2.2.1.trans h184.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end FortySixPointWitnessLadder184

/-!
## §5. Master Capstone
-/

section MasterCapstone

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open TwoPowerFourierTransferTerrasCramerDualityAndKMinFivePrimeTier

/-- **Phase 24 Wall 1 Wave 1 Master Capstone**:
synthesizes:
1. **Exact `3`-Adic Radial Green's Function Theorem (`[IJ2]`)**:
   `syrDensRadialGreen_eq` (`E_{|x-y|_3 = 3^{-r}}[h_k(x) h_k(y)] = (3/2) E[h_r^2] - (1/2) E[h_{r+1}^2]`)
   and exact `r = 0` evaluation `6/7`.
2. **Exact `U^n` Singular Locus & `C_k(4, 2)` Identity (`[IJ2]`)**:
   `syrDens_affineCorr_four_two_eq` (`C_{n+1}(4, 2) = R_n + (1/4) E[h_{n+1}^2] = (1/4) E[h_n^2] + (51/40) shellL2 n`)
   and closed geometric `U^t` recurrence `syrDensUCorr_closed_form`.
3. **Exact Shell-1 `3`-Adic Fourier Cascade & Cramér-Tilted Damping (`[IG3B]`)**:
   1-step Shell-1 → Shell-0 collapse (`syrCharFun_three_mul_shellOneFreq`), exact infinite cascade
   (`shellOneChar_tsum_cascade`), exact Cramér-tilted damping norm identity
   (`shellOne_cramer_tilt_ratio_norm`), and 6-digit enclosure `639751/1000000 < shellOneDamping < 639754/1000000`.
4. **Complete `46`-Point `{4, 8, ..., 184}` `4ℤ` Witness Ladder (`II4B + IJ4B`)**:
   `four_z_witness_46pt_184` (including tight `d = +184, S_{1230}, o = 777 = MIN_O[1230]`). -/
theorem three_adic_radial_green_function_un_singular_locus_and_shell_one_cascade_master :
    (∀ {k r : ℕ} (h : r < k),
      syrDensRadialGreen k r h =
        (3 / 2 : ℝ) * syrDensMoment r 2 - (1 / 2 : ℝ) * syrDensMoment (r + 1) 2 ∧
      syrDensRadialGreen k r h =
        1 + (3 / 5 : ℝ) * (∑ j ∈ Finset.range r, shellL2 j) - (3 / 10 : ℝ) * shellL2 r) ∧
    (∀ n : ℕ,
      syrDensAffineCorr (n + 1) 4 2 = syrDensCross n + (1 / 4 : ℝ) * syrDensMoment (n + 1) 2 ∧
      shellL2 n = (40 / 51 : ℝ) * (syrDensAffineCorr (n + 1) 4 2 - (1 / 4 : ℝ) * syrDensMoment n 2)) ∧
    (∀ n t : ℕ,
      syrDensUCorr (n + 1) t =
        (1 / 4 : ℝ) ^ t * syrDensMoment (n + 1) 2 +
        ∑ j ∈ Finset.range t, (1 / 4 : ℝ) ^ (t - 1 - j) * syrDensUCross n (j + 1)) ∧
    (∀ m : ℕ, ∀ c e : ℤ,
      syrCharFun (m + 1) (3 * shellOneFreq m c e) = twoPowChar m e ∧
      shellOneChar m c e =
        ∑' j : ℕ,
          (1 / 2 : ℂ) ^ (j + 1) *
            e3 1 ((((-1 : ℤ) ^ (j + 1) * c : ℤ) : ZMod 3)) *
            e3 (m + 1) (twoZPow3 (m + 1) (e - ((j + 1 : ℕ) : ℤ))) *
            twoPowChar m (e - ((j + 1 : ℕ) : ℤ))) ∧
    ((639751 : ℝ) / 1000000 < shellOneDamping ∧ shellOneDamping < (639754 : ℝ) / 1000000) ∧
    (IsCoeffSurv 1217 w180R1 ∧ IsCoeffSurv 1217 (w180R1 + 180) ∧
      compIter 1217 w180R1 = compIter 1217 (w180R1 + 180)) ∧
    (IsCoeffSurv 1230 w184R1 ∧ IsCoeffSurv 1230 (w184R1 + 184) ∧
      compIter 1230 w184R1 = compIter 1230 (w184R1 + 184)) :=
  ⟨
    fun h => ⟨(syrDensRadialGreen_eq h).1, (syrDensRadialGreen_eq h).2.2⟩,
    fun n => ⟨(syrDens_affineCorr_four_two_eq n).1, (syrDens_affineCorr_four_two_eq n).2.2.2.2.1⟩,
    fun n t => syrDensUCorr_closed_form n t,
    fun m c e => ⟨syrCharFun_three_mul_shellOneFreq m c e, (shellOneChar_tsum_cascade m c e).2⟩,
    shellOneDamping_bounds.2,
    ⟨witness_d180_s1217.2.2.1, witness_d180_s1217.2.2.2.1,
      witness_d180_s1217.2.2.2.2.2.2.2.2.1.trans witness_d180_s1217.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨witness_d184_s1230.2.2.1, witness_d184_s1230.2.2.2.1,
      witness_d184_s1230.2.2.2.2.2.2.2.2.1.trans witness_d184_s1230.2.2.2.2.2.2.2.2.2.1.symm⟩
  ⟩

end MasterCapstone

end ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade
end
