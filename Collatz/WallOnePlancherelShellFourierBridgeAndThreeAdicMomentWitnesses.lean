module

public import Collatz.LogDensity
public import Collatz.TaoFourier
public import Collatz.ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
public import Collatz.ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Wall 1 Exact Finite Plancherel Bridge, Phase-Free Positive `2`-Point Transfer Operator `L`, `2`-Adic Invariant Cone `𝓡` Theorem, and Pure-`ℚ` `k = 3, 4` Moment Witnesses

This module establishes four Phase 24 Wave 3 Wall-1 pillars:

1. **§1 Exact Finite Plancherel `shellL2 ↔ Primitive Fourier Energy` Bridge & Direct Fourier-to-`L^q` Wall-1 Closure Criteria**:
   - Defines the normalized density DFT `syrDensHat n η := 3^{-n} dft3 n (syrDens n) η`, the density
     Fourier shell energy `densShellL2 n := ∑_{3 ∤ η} ‖syrDensHat (n + 1) η‖^2`, and the primitive
     measure Fourier energy `primFourierL2 m := ∑_{3 ∤ ξ} ‖syrCharFun m ξ‖^2`.
   - Proves `syrDensHat_zero_freq`, `syrDensHat_plancherel` (`∑ ‖syrDensHat n η‖^2 = E[h_n^2]`),
     exact scale compatibility `syrDensHat_three_mul` (`syrDensHat (n+1) (3η) = syrDensHat n (projThree n η)`),
     the **Exact Pointwise Fourier Bridge** (`syrCharFun_eq_of_syrDensHat`):
     `F_{n+1}(ξ) = (2/3) e_{n+1}(2ξ) ĥ_n(proj ξ) + (1/3) e_{n+1}(ξ) ĥ_n(2⁻¹ proj ξ)`,
     the **Exact `3`-Fiber Orthogonality Law** (`syrCharFun_fiber_norm_sq_sum`):
     `∑_{proj ξ = η} ‖F_{n+1}(ξ)‖^2 = (4/3) ‖ĥ_n(η)‖^2 + (1/3) ‖ĥ_n(2⁻¹ η)‖^2`,
     and the exact Plancherel shell identity `densShellL2 n = E[h_{n+1}^2] - E[h_n^2] = (3/5) shellL2 n = (3/5) primFourierL2 (n+2)`.
   - Derives direct unconditional Fourier-to-`L^q` (`∀ q ∈ (1, 2)`) Wall-1 closure criteria from any
     uniform bound on `primFourierL2`, `densShellL2`, or `E[h_{n+1}^2] - E[h_n^2]`.
2. **§2 Exact `[IK1]` Phase-Free Positive `2`-Point Transfer Operator `L`, Exact `shellL2` Convolution Series, Dense Singular Locus `𝓢`, & 6-Line `2`-Adic Invariant Cone `𝓡` Theorem**:
   - Defines `syrMeasTwoPt m a b := 3^m ∑_z μ_m(z) μ_m(a z + b)` (`D_m(a, b)`), proving
     `D_{n+1}(1, 0) = (5/3) E[h_n^2]`, `D_{n+2}(1, 0) - D_{n+1}(1, 0) = shellL2 n`, and the exact
     symmetry `D_{n+1}(4, 1) = D_{n+1}(1, -2⁻¹)`.
   - Proves the exact geometric unrolling `syrMeasure_tsum_unroll` and the **Exact Phase-Free Positive
     `2`-Point Transfer Operator Identity (`syrMeasTwoPt_transfer_L`)**:
     `D_{n+1}(a, b) = 3 ∑'_{j, ℓ} 2^{-(j+ℓ+2)} · 1_{2^{j+1} b + 2^{j-ℓ} a ≡ 1 (mod 3)} · D_n(2^{j-ℓ} a, (2^{j+1} b + 2^{j-ℓ} a - 1)/3)`.
   - Proves the **Exact Nonnegative `shellL2` Convolution Series (`shellL2_eq_two_mul_tsum_twoPt`)**:
     `shellL2 n = 2 ∑'_r 4^{-(r+1)} D_{n+1}(4^{r+1}, (4^{r+1} - 1)/3)` and its unconditional
     `L^q (∀ q ∈ (1, 2))` closure corollary `syrDens_lq_uniform_bound_of_twoPt_bound`.
   - Proves the **6-Line Pure-`ℤ[1/2]` `2`-Adic Invariant Cone `𝓡` Theorem**:
     `𝓡 = {(k, b) ∈ ℤ × (ℚ \ {0}) : ∃ m : ℤ, b = m · 2^{min(0, k)}}` contains every `shellL2` point
     `(2r, (4^r - 1)/3)` (`r ≥ 1`), is `100%` forward-invariant under every dyadic branch `φ_{j,ℓ}` of `L`,
     and is **`100%` disjoint from the entire backward singular locus `𝓢`** of `(1, 0)` (with explicit
     singular witnesses `(1, 0), (1, -1/2), (0, -1/4), (0, 1/4) ∈ 𝓢`).
3. **§3 Exact Pure-`ℚ` `k = 3` (`ZMod 9`) & `k = 4` (`ZMod 27`) Moment & Shell-Energy Witnesses + Exact `D_1, D_2` Witnesses**:
   - Proves contraction uniqueness `syrDens_eq_of_recurrence` for the `1/4`-contractive density recurrence.
   - Certifies exact rational values on `ZMod 9` (`D_3 = 9709`, `E[h_3^2] = 106203/67963`,
     `Δ = 18822/67963 < 2/7`, `shellL2 1 = 31370/67963 < 10/21`, `C_2(4,2) = 61842/67963`,
     `syrDensRadialGreen 2 1 = 77970/67963`) and `ZMod 27` (`D_4 = 222399981598543`,
     `E[h_4^2] = 3975642477956869005/2159281421340253987`, `Δ < 2/7`, `shellL2 2 < 10/21`,
     `C_3(4,2)`, `syrDensRadialGreen 3 2`), plus exact `D_1` and `D_2` evaluations (`D_2(4, 1) = 34/49`).
4. **§4 Master Capstone**:
   - `wall_one_plancherel_shell_fourier_bridge_and_3adic_moment_witnesses_master`.
-/

@[expose] public section

namespace WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses

/-!
## §1. Exact Finite Plancherel `shellL2 ↔ Primitive Fourier Energy` Bridge & Direct Fourier-to-`L^q` Closure
-/

section PlancherelBridge

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade

private theorem three_pow_pos_p (n : ℕ) : 0 < 3 ^ n := Nat.pow_pos (by decide)

private def zmodThreeEquivP (n : ℕ) : Fin 3 × ZMod (3 ^ n) ≃ ZMod (3 ^ (n + 1)) where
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
    have hval : (((z.val / 3 : ℕ) : ZMod (3 ^ n)).val) = z.val / 3 :=
      ZMod.val_natCast_of_lt hlt
    dsimp only
    rw [hval, Nat.div_add_mod, ZMod.natCast_zmod_val]

private def mulTwoEquivP (m : ℕ) : ZMod (3 ^ m) ≃ ZMod (3 ^ m) where
  toFun x := 2 * x
  invFun x := inv2ModThreePow m * x
  left_inv x := by
    dsimp only
    rw [← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]

private def affineTwoAddOneEquivP (m : ℕ) : ZMod (3 ^ m) ≃ ZMod (3 ^ m) where
  toFun i := 2 * i + 1
  invFun x := inv2ModThreePow m * (x - 1)
  left_inv i := by
    dsimp only
    have hsub : (2 * i + 1) - 1 = 2 * i := by ring
    rw [hsub, ← mul_assoc, mul_comm (inv2ModThreePow m) 2, two_mul_inv2ModThreePow, one_mul]
  right_inv x := by
    dsimp only
    rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]
    ring

/-- Normalized `3`-adic discrete Fourier transform of the Syracuse density `syrDens n`:
`ĥ_n(η) = 3^{-n} ∑_{i ∈ ZMod (3^n)} h_n(i) · e_n(η · i)`. -/
noncomputable def syrDensHat (n : ℕ) (η : ZMod (3 ^ n)) : ℂ :=
  (((3 ^ n : ℕ) : ℂ)⁻¹) * dft3 n (fun i => (syrDens n i : ℂ)) η

/-- Primitive density Fourier shell energy at level `n + 1`:
`densShellL2 n = ∑_{η ∈ ZMod (3^(n+1)), η.val % 3 ≠ 0} ‖syrDensHat (n + 1) η‖^2`. -/
noncomputable def densShellL2 (n : ℕ) : ℝ :=
  ∑ η ∈ (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun η => η.val % 3 ≠ 0),
    ‖syrDensHat (n + 1) η‖ ^ 2

/-- Primitive measure Fourier shell energy at level `m`:
`primFourierL2 m = ∑_{ξ ∈ ZMod (3^m), ξ.val % 3 ≠ 0} ‖syrCharFun m ξ‖^2`
(equivalently `¬ (3 ∣ ξ)` by `zmod_three_dvd_iff_val_mod3`). -/
noncomputable def primFourierL2 (m : ℕ) : ℝ :=
  ∑ ξ ∈ (Finset.univ : Finset (ZMod (3 ^ m))).filter (fun ξ => ξ.val % 3 ≠ 0),
    ‖syrCharFun m ξ‖ ^ 2

/-- Exact zero-frequency normalization of `syrDensHat`: `ĥ_n(0) = 1` for every `n : ℕ`. -/
theorem syrDensHat_zero_freq (n : ℕ) : syrDensHat n 0 = 1 := by
  unfold syrDensHat dft3
  have hsum :
      ∑ x : ZMod (3 ^ n), (syrDens n x : ℂ) * e3 n (0 * x) =
        ((∑ x : ZMod (3 ^ n), syrDens n x : ℝ) : ℂ) := by
    simp only [zero_mul, e3_zero, mul_one, Complex.ofReal_sum]
  rw [hsum]
  have hm : ((((3 ^ n : ℕ) : ℝ)⁻¹ * ∑ x : ZMod (3 ^ n), syrDens n x : ℝ) : ℂ) = 1 := by
    rw [syrDens_mean_eq_one n]; simp
  simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using hm

/-- **Exact Plancherel Identity for `syrDensHat`**:
`∑_{η ∈ ZMod (3^n)} ‖syrDensHat n η‖^2 = E[h_n^2]` for every `n : ℕ`. -/
theorem syrDensHat_plancherel (n : ℕ) :
    ∑ η : ZMod (3 ^ n), ‖syrDensHat n η‖ ^ 2 = syrDensMoment n 2 := by
  have hterm : ∀ η : ZMod (3 ^ n),
      ‖syrDensHat n η‖ ^ 2 =
        ((((3 ^ n : ℕ) : ℝ)⁻¹) ^ 2) * ‖dft3 n (fun i => (syrDens n i : ℂ)) η‖ ^ 2 := by
    intro η
    unfold syrDensHat
    rw [norm_mul, mul_pow, norm_inv, Complex.norm_natCast]
  simp_rw [hterm, ← Finset.mul_sum, dft3_plancherel]
  have hnorm : ∀ i : ZMod (3 ^ n), ‖(syrDens n i : ℂ)‖ ^ 2 = (syrDens n i) ^ (2 : ℝ) := by
    intro i
    rw [Complex.norm_real, Real.norm_of_nonneg (syrDens_nonneg n i),
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [hnorm]
  unfold syrDensMoment
  have hne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_p n).ne'
  field_simp [hne]

/-- **Exact `3`-Adic Scale Compatibility of `syrDensHat`** (from `syrDens_martingale_step`):
`syrDensHat (n + 1) (3 * η) = syrDensHat n (projThree n η)` for every `n, η`. -/
theorem syrDensHat_three_mul (n : ℕ) (η : ZMod (3 ^ (n + 1))) :
    syrDensHat (n + 1) (3 * η) = syrDensHat n (projThree n η) := by
  unfold syrDensHat dft3
  have hdft :
      ∑ i : ZMod (3 ^ (n + 1)), (syrDens (n + 1) i : ℂ) * e3 (n + 1) (3 * η * i) =
        3 * ∑ y : ZMod (3 ^ n), (syrDens n y : ℂ) * e3 n (projThree n η * y) := by
    have hrew : ∀ i : ZMod (3 ^ (n + 1)),
        (syrDens (n + 1) i : ℂ) * e3 (n + 1) (3 * η * i) =
          (syrDens (n + 1) i : ℂ) * e3 n (projThree n η * projThree n i) := by
      intro i
      rw [mul_assoc, e3_three_mul, map_mul]
    simp_rw [hrew]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (ZMod (3 ^ n))))
      (g := projThree n) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hfib :
        ∑ i ∈ Finset.univ.filter (fun i : ZMod (3 ^ (n + 1)) => projThree n i = y),
          (syrDens (n + 1) i : ℂ) * e3 n (projThree n η * projThree n i) =
        (∑ i ∈ Finset.univ.filter (fun i : ZMod (3 ^ (n + 1)) => projThree n i = y),
          (syrDens (n + 1) i : ℂ)) * e3 n (projThree n η * y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [hfib, ← Complex.ofReal_sum, syrDens_martingale_step n y]
    push_cast
    ring
  rw [hdft]
  have hpow : ((3 ^ (n + 1) : ℕ) : ℂ) = 3 * ((3 ^ n : ℕ) : ℂ) := by
    push_cast [pow_succ]; ring
  have hne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_p n).ne'
  rw [hpow]
  field_simp [hne]

/-- **EXACT POINTWISE FOURIER BRIDGE (`syrCharFun ↔ syrDensHat`, ALL `n, ξ`)**:
`F_{n+1}(ξ) = (2/3) e_{n+1}(2ξ) ĥ_n(proj ξ) + (1/3) e_{n+1}(ξ) ĥ_n(2⁻¹ proj ξ)`. -/
theorem syrCharFun_eq_of_syrDensHat (n : ℕ) (ξ : ZMod (3 ^ (n + 1))) :
    syrCharFun (n + 1) ξ =
      (2 / 3 : ℂ) * e3 (n + 1) (2 * ξ) * syrDensHat n (projThree n ξ) +
      (1 / 3 : ℂ) * e3 (n + 1) ξ * syrDensHat n (inv2ModThreePow n * projThree n ξ) := by
  unfold syrCharFun
  have hsplit :
      ∑ x : ZMod (3 ^ (n + 1)), (syrMeasure (n + 1) x : ℂ) * e3 (n + 1) (ξ * x) =
        ∑ p : Fin 3 × ZMod (3 ^ n),
          (syrMeasure (n + 1) (zmodThreeEquivP n p) : ℂ) * e3 (n + 1) (ξ * zmodThreeEquivP n p) :=
    (Fintype.sum_equiv (zmodThreeEquivP n) _ _ fun _ => rfl).symm
  rw [hsplit, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hr0 :
      ∑ j : ZMod (3 ^ n),
        (syrMeasure (n + 1) (zmodThreeEquivP n (0, j)) : ℂ) *
          e3 (n + 1) (ξ * zmodThreeEquivP n (0, j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : syrMeasure (n + 1) (zmodThreeEquivP n (0, j)) = 0 := by
      refine syrMeasure_zero_of_three_dvd (by omega) ⟨(j.val : ZMod (3 ^ (n + 1))), ?_⟩
      dsimp only [zmodThreeEquivP, Equiv.coe_fn_mk]; simp
    rw [hz, Complex.ofReal_zero, zero_mul]
  have hneC : ((3 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_p n).ne'
  have hneR : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_p n).ne'
  have he3_3j : ∀ j : ZMod (3 ^ n),
      e3 (n + 1) (ξ * (3 * (j.val : ZMod (3 ^ (n + 1))))) = e3 n (projThree n ξ * j) := by
    intro j
    have h3 : ξ * (3 * (j.val : ZMod (3 ^ (n + 1)))) = 3 * (ξ * (j.val : ZMod (3 ^ (n + 1)))) := by ring
    rw [h3, e3_three_mul, map_mul]
    have hpj : projThree n (j.val : ZMod (3 ^ (n + 1))) = j := by
      rw [map_natCast, ZMod.natCast_zmod_val]
    rw [hpj]
  have hr2 :
      ∑ j : ZMod (3 ^ n),
        (syrMeasure (n + 1) (zmodThreeEquivP n (2, j)) : ℂ) *
          e3 (n + 1) (ξ * zmodThreeEquivP n (2, j)) =
      (2 / 3 : ℂ) * e3 (n + 1) (2 * ξ) * syrDensHat n (projThree n ξ) := by
    unfold syrDensHat dft3
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hx : zmodThreeEquivP n (2, j) = 3 * (j.val : ZMod (3 ^ (n + 1))) + 2 := by
      dsimp only [zmodThreeEquivP, Equiv.coe_fn_mk]; push_cast; rfl
    have hmu : syrMeasure (n + 1) (3 * (j.val : ZMod (3 ^ (n + 1))) + 2) =
        (2 / 3 : ℝ) * (((3 ^ n : ℕ) : ℝ)⁻¹) * syrDens n j := by
      unfold syrDens; field_simp [hneR]
    have he : e3 (n + 1) (ξ * (3 * (j.val : ZMod (3 ^ (n + 1))) + 2)) =
        e3 (n + 1) (2 * ξ) * e3 n (projThree n ξ * j) := by
      rw [mul_add, e3_add, he3_3j j, mul_comm (ξ : ZMod (3 ^ (n + 1))) 2, mul_comm]
    rw [hx, hmu, he]
    push_cast
    ring
  have hr1 :
      ∑ j : ZMod (3 ^ n),
        (syrMeasure (n + 1) (zmodThreeEquivP n (1, j)) : ℂ) *
          e3 (n + 1) (ξ * zmodThreeEquivP n (1, j)) =
      (1 / 3 : ℂ) * e3 (n + 1) ξ * syrDensHat n (inv2ModThreePow n * projThree n ξ) := by
    have hterm : ∀ j : ZMod (3 ^ n),
        (syrMeasure (n + 1) (zmodThreeEquivP n (1, j)) : ℂ) *
            e3 (n + 1) (ξ * zmodThreeEquivP n (1, j)) =
          (1 / 3 : ℂ) * e3 (n + 1) ξ * (((3 ^ n : ℕ) : ℂ)⁻¹) *
            ((syrDens n (2 * j) : ℂ) * e3 n (inv2ModThreePow n * projThree n ξ * (2 * j))) := by
      intro j
      have hx : zmodThreeEquivP n (1, j) = 3 * (j.val : ZMod (3 ^ (n + 1))) + 1 := by
        dsimp only [zmodThreeEquivP, Equiv.coe_fn_mk]; simp
      have hhalf := syrMeasure_three_mul_add_one_eq_half n j
      have hmu : syrMeasure (n + 1) (3 * (j.val : ZMod (3 ^ (n + 1))) + 1) =
          (1 / 3 : ℝ) * (((3 ^ n : ℕ) : ℝ)⁻¹) * syrDens n (2 * j) := by
        rw [hhalf]; unfold syrDens; field_simp [hneR]
      have he : e3 (n + 1) (ξ * (3 * (j.val : ZMod (3 ^ (n + 1))) + 1)) =
          e3 (n + 1) ξ * e3 n (inv2ModThreePow n * projThree n ξ * (2 * j)) := by
        rw [mul_add, mul_one, e3_add, he3_3j j, mul_comm]
        congr 2
        calc projThree n ξ * j
            = (2 * inv2ModThreePow n) * projThree n ξ * j := by
                rw [two_mul_inv2ModThreePow, one_mul]
          _ = inv2ModThreePow n * projThree n ξ * (2 * j) := by ring
      rw [hx, hmu, he]
      push_cast
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hbij :
        ∑ j : ZMod (3 ^ n), (syrDens n (2 * j) : ℂ) * e3 n (inv2ModThreePow n * projThree n ξ * (2 * j)) =
          dft3 n (fun k => (syrDens n k : ℂ)) (inv2ModThreePow n * projThree n ξ) :=
      Fintype.sum_equiv (mulTwoEquivP n) _ _ fun _ => rfl
    rw [hbij]
    unfold syrDensHat
    ring
  rw [hr0, zero_add, hr1, hr2]
  ring

/-- **EXACT `3`-FIBER ORTHOGONALITY LAW (`syrCharFun` ↔ `syrDensHat`, ALL `n, η`)**:
`∑_{projThree n ξ = η} ‖F_{n+1}(ξ)‖^2 = (4/3) ‖ĥ_n(η)‖^2 + (1/3) ‖ĥ_n(2⁻¹ η)‖^2`. -/
theorem syrCharFun_fiber_norm_sq_sum (n : ℕ) (η : ZMod (3 ^ n)) :
    ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (n + 1)) => projThree n ξ = η),
        ‖syrCharFun (n + 1) ξ‖ ^ 2 =
      (4 / 3 : ℝ) * ‖syrDensHat n η‖ ^ 2 +
      (1 / 3 : ℝ) * ‖syrDensHat n (inv2ModThreePow n * η)‖ ^ 2 := by
  let A : ℂ := (2 / 3 : ℂ) * syrDensHat n η
  let B : ℂ := (1 / 3 : ℂ) * syrDensHat n (inv2ModThreePow n * η)
  have hfib_bij :
      ∑ ξ ∈ Finset.univ.filter (fun ξ : ZMod (3 ^ (n + 1)) => projThree n ξ = η),
          ‖syrCharFun (n + 1) ξ‖ ^ 2 =
        ∑ r : ZMod (3 ^ 1),
          ‖A * e3 (n + 1) ((η.val + r.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) + B‖ ^ 2 := by
    refine (Finset.sum_bij (fun (r : ZMod (3 ^ 1)) _ =>
        ((η.val + r.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))) ?_ ?_ ?_ ?_).symm
    · intro r _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
        ZMod.natCast_zmod_val]
    · intro r₁ _ r₂ _ heq
      have hlt₁ : η.val + r₁.val * 3 ^ n < 3 ^ (n + 1) := by
        have hη := ZMod.val_lt η
        have hr : r₁.val < 3 := by simpa using ZMod.val_lt r₁
        have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
        nlinarith
      have hlt₂ : η.val + r₂.val * 3 ^ n < 3 ^ (n + 1) := by
        have hη := ZMod.val_lt η
        have hr : r₂.val < 3 := by simpa using ZMod.val_lt r₂
        have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
        nlinarith
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      have hpos : 0 < 3 ^ n := three_pow_pos_p n
      have hrv : r₁.val = r₂.val := by nlinarith
      rw [← ZMod.natCast_zmod_val r₁, ← ZMod.natCast_zmod_val r₂, hrv]
    · intro ξ hξ
      have hproj : projThree n ξ = η := (Finset.mem_filter.mp hξ).2
      have hmod : ξ.val % 3 ^ n = η.val := by
        have h1 : projThree n ξ = ((ξ.val : ℕ) : ZMod (3 ^ n)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val ξ]
          exact map_natCast (projThree n) ξ.val
        rw [h1] at hproj
        have hv := congrArg ZMod.val hproj
        rwa [ZMod.val_natCast] at hv
      have hqlt : ξ.val / 3 ^ n < 3 ^ 1 := by
        have hlt : ξ.val < 3 * 3 ^ n := by simpa [pow_succ'] using ZMod.val_lt ξ
        have hpos : 0 < 3 ^ n := three_pow_pos_p n
        have : ξ.val / 3 ^ n < 3 := Nat.div_lt_of_lt_mul (by linarith)
        simpa using this
      refine ⟨((ξ.val / 3 ^ n : ℕ) : ZMod (3 ^ 1)), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast_of_lt hqlt]
      have hdecomp : η.val + (ξ.val / 3 ^ n) * 3 ^ n = ξ.val := by
        have h := Nat.div_add_mod ξ.val (3 ^ n)
        rw [hmod] at h
        linarith
      rw [hdecomp, ZMod.natCast_zmod_val]
    · intro r _
      set ξ : ZMod (3 ^ (n + 1)) := ((η.val + r.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1)))
      have hproj : projThree n ξ = η := by
        dsimp only [ξ]
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val]
      rw [syrCharFun_eq_of_syrDensHat n ξ, hproj]
      have hfact :
          (2 / 3 : ℂ) * e3 (n + 1) (2 * ξ) * syrDensHat n η +
            (1 / 3 : ℂ) * e3 (n + 1) ξ * syrDensHat n (inv2ModThreePow n * η) =
          e3 (n + 1) ξ * (A * e3 (n + 1) ξ + B) := by
        have h2 : e3 (n + 1) (2 * ξ) = e3 (n + 1) ξ * e3 (n + 1) ξ := by
          rw [two_mul, e3_add]
        dsimp only [A, B]
        rw [h2]; ring
      rw [hfact, norm_mul, e3_norm, one_mul]
  rw [hfib_bij]
  -- Expand ‖A * w_r + B‖^2 in ℂ and cancel the cross term via ∑_{r : ZMod 3} e3 1 r = 0
  have hC :
      ((∑ r : ZMod (3 ^ 1),
          ‖A * e3 (n + 1) ((η.val + r.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) + B‖ ^ 2 : ℝ) : ℂ) =
      (((4 / 3 : ℝ) * ‖syrDensHat n η‖ ^ 2 +
        (1 / 3 : ℝ) * ‖syrDensHat n (inv2ModThreePow n * η)‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hw_eq : ∀ r : ZMod (3 ^ 1),
        e3 (n + 1) ((η.val + r.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) =
          e3 (n + 1) (η.val : ZMod (3 ^ (n + 1))) * e3 1 r := by
      intro r
      rw [Nat.cast_add, e3_add]
      congr 1
      rw [e3_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val r, e3_natCast]
      congr 1
      have hpow : ((3 ^ (n + 1) : ℕ) : ℂ) = 3 * ((3 ^ n : ℕ) : ℂ) := by
        push_cast [pow_succ]; ring
      have hne : ((3 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_p n).ne'
      rw [hpow]
      push_cast [pow_one]
      field_simp [hne]
    have hsum_e3 : ∑ r : ZMod (3 ^ 1), e3 1 r = 0 := by
      have h := sum_e3_eq 1 (1 : ZMod (3 ^ 1))
      have h1ne : (1 : ZMod (3 ^ 1)) ≠ 0 := by decide
      simpa [h1ne] using h
    have hsum_e3_conj : ∑ r : ZMod (3 ^ 1), starRingEnd ℂ (e3 1 r) = 0 := by
      rw [← map_sum, hsum_e3, map_zero]
    let c0 : ℂ := e3 (n + 1) (η.val : ZMod (3 ^ (n + 1)))
    have hpt : ∀ r : ZMod (3 ^ 1),
        ((‖A * e3 (n + 1) ((η.val + r.val * 3 ^ n : ℕ) : ZMod (3 ^ (n + 1))) + B‖ ^ 2 : ℝ) : ℂ) =
          (A * starRingEnd ℂ A + B * starRingEnd ℂ B) +
          (A * starRingEnd ℂ B * c0) * e3 1 r +
          (starRingEnd ℂ A * B * starRingEnd ℂ c0) * starRingEnd ℂ (e3 1 r) := by
      intro r
      rw [hnorm_sq, hw_eq r]
      have hc0 : c0 * starRingEnd ℂ c0 = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e3_norm]; norm_num
      have her : e3 1 r * starRingEnd ℂ (e3 1 r) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, e3_norm]; norm_num
      have hconj : starRingEnd ℂ (A * (c0 * e3 1 r) + B) =
          starRingEnd ℂ A * (starRingEnd ℂ c0 * starRingEnd ℂ (e3 1 r)) + starRingEnd ℂ B := by
        simp only [map_add, map_mul]
      change (A * (c0 * e3 1 r) + B) * starRingEnd ℂ (A * (c0 * e3 1 r) + B) = _
      rw [hconj]
      calc (A * (c0 * e3 1 r) + B) * (starRingEnd ℂ A * (starRingEnd ℂ c0 * starRingEnd ℂ (e3 1 r)) + starRingEnd ℂ B)
          = (A * starRingEnd ℂ A) * (c0 * starRingEnd ℂ c0) * (e3 1 r * starRingEnd ℂ (e3 1 r)) +
            B * starRingEnd ℂ B +
            (A * starRingEnd ℂ B * c0) * e3 1 r +
            (starRingEnd ℂ A * B * starRingEnd ℂ c0) * starRingEnd ℂ (e3 1 r) := by ring
        _ = (A * starRingEnd ℂ A + B * starRingEnd ℂ B) +
            (A * starRingEnd ℂ B * c0) * e3 1 r +
            (starRingEnd ℂ A * B * starRingEnd ℂ c0) * starRingEnd ℂ (e3 1 r) := by
              rw [hc0, her, mul_one, mul_one]
    rw [Complex.ofReal_sum]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_e3, hsum_e3_conj, mul_zero, mul_zero, add_zero, add_zero]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← hnorm_sq A, ← hnorm_sq B]
    have hA : ‖A‖ ^ 2 = (4 / 9 : ℝ) * ‖syrDensHat n η‖ ^ 2 := by
      dsimp only [A]; rw [norm_mul, mul_pow]; norm_num
    have hB : ‖B‖ ^ 2 = (1 / 9 : ℝ) * ‖syrDensHat n (inv2ModThreePow n * η)‖ ^ 2 := by
      dsimp only [B]; rw [norm_mul, mul_pow]; norm_num
    rw [hA, hB]
    push_cast
    ring
  exact Complex.ofReal_injective hC

/-- Exact coincidence `primFourierL2 (n + 2) = shellL2 n` for all `n : ℕ`. -/
theorem primFourierL2_eq_shellL2 (n : ℕ) : primFourierL2 (n + 2) = shellL2 n := rfl

/-- Exact level-`1` primitive Fourier energy: `primFourierL2 1 = 2 / 3`. -/
theorem primFourierL2_one : primFourierL2 1 = 2 / 3 := by
  unfold primFourierL2
  have hfilt :
      (Finset.univ : Finset (ZMod (3 ^ 1))).filter (fun ξ => ξ.val % 3 ≠ 0) =
        {(1 : ZMod (3 ^ 1)), (2 : ZMod (3 ^ 1))} := by
    decide
  rw [hfilt, Finset.sum_pair (by decide : (1 : ZMod (3 ^ 1)) ≠ 2)]
  have h1 : ‖syrCharFun 1 (1 : ZMod 3)‖ = 1 / Real.sqrt 3 := norm_syrCharFun_one 1 (by decide)
  have h2 : ‖syrCharFun 1 (2 : ZMod 3)‖ = 1 / Real.sqrt 3 := norm_syrCharFun_one 2 (by decide)
  change ‖syrCharFun 1 (1 : ZMod 3)‖ ^ 2 + ‖syrCharFun 1 (2 : ZMod 3)‖ ^ 2 = 2 / 3
  rw [h1, h2, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- **EXACT PLANCHEREL DENSITY SHELL IDENTITY (ALL `n : ℕ`)**:
`densShellL2 n = E[h_{n+1}^2] - E[h_n^2] = (3/5) · shellL2 n = (3/5) · primFourierL2 (n + 2)`. -/
theorem densShellL2_eq_three_fifths_shellL2 (n : ℕ) :
    densShellL2 n = syrDensMoment (n + 1) 2 - syrDensMoment n 2 ∧
    densShellL2 n = (3 / 5 : ℝ) * shellL2 n ∧
    densShellL2 n = (3 / 5 : ℝ) * primFourierL2 (n + 2) := by
  have hsplit :
      ∑ η : ZMod (3 ^ (n + 1)), ‖syrDensHat (n + 1) η‖ ^ 2 =
        ∑ ζ : ZMod (3 ^ n), ‖syrDensHat n ζ‖ ^ 2 + densShellL2 n := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (3 ^ (n + 1))))
      (fun η => η.val % 3 = 0) (fun η => ‖syrDensHat (n + 1) η‖ ^ 2)).symm
    rw [hpart]
    congr 1
    refine Finset.sum_bij (fun η _ => projThree n ((η.val / 3 : ℕ) : ZMod (3 ^ (n + 1)))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro η₁ h₁ η₂ h₂ heq
      have hd₁ : η₁.val % 3 = 0 := (Finset.mem_filter.mp h₁).2
      have hd₂ : η₂.val % 3 = 0 := (Finset.mem_filter.mp h₂).2
      have hlt₁ : η₁.val / 3 < 3 ^ n := by
        have h := ZMod.val_lt η₁; have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
      have hlt₂ : η₂.val / 3 < 3 ^ n := by
        have h := ZMod.val_lt η₂; have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
      rw [map_natCast, map_natCast] at heq
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
      have hveq : η₁.val = η₂.val := by omega
      rw [← ZMod.natCast_zmod_val η₁, ← ZMod.natCast_zmod_val η₂, hveq]
    · intro ζ _
      have hlt : 3 * ζ.val < 3 ^ (n + 1) := by
        have h := ZMod.val_lt ζ; have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
      refine ⟨((3 * ζ.val : ℕ) : ZMod (3 ^ (n + 1))), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [ZMod.val_natCast_of_lt hlt]; omega
      · rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_right _ (by decide : 0 < 3), map_natCast,
          ZMod.natCast_zmod_val]
    · intro η hη
      have hd : η.val % 3 = 0 := (Finset.mem_filter.mp hη).2
      have h3 : η = 3 * ((η.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) := by
        have hnat : 3 * (η.val / 3) = η.val := by omega
        have hz : ((3 * (η.val / 3) : ℕ) : ZMod (3 ^ (n + 1))) = η := by
          rw [hnat, ZMod.natCast_zmod_val]
        push_cast at hz; exact hz.symm
      conv_lhs => rw [h3]
      rw [syrDensHat_three_mul]
  rw [syrDensHat_plancherel (n + 1), syrDensHat_plancherel n] at hsplit
  have h1 : densShellL2 n = syrDensMoment (n + 1) 2 - syrDensMoment n 2 := by linarith
  have hinc := (syrDens_l2_increment_eq_shell n).2.1
  rw [← primFourierL2_eq_shellL2 n] at hinc ⊢
  exact ⟨h1, by linarith, by linarith⟩

/-- **Direct Wall-1 Fourier-to-`L^q` Closure Criterion (Primitive `syrCharFun` Shell Energy)**:
any uniform bound `∀ m ≥ 2, primFourierL2 m ≤ C` unconditionally yields uniform `L^q` moment
bounds `sup_n E[h_n^q] < ∞` for EVERY `q ∈ (1, 2)`. -/
theorem syrDens_lq_uniform_bound_of_primFourierL2_bound {C : ℝ}
    (hbound : ∀ m : ℕ, 2 ≤ m → primFourierL2 m ≤ C)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (n : ℕ) :
    syrDensMoment n q ≤
      max 1 (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((9 / 8 : ℝ) * C) ^ (q / 2)) := by
  refine syrDens_lq_uniform_bound_of_shellL2_bound (fun k => ?_) hq1 hq2 n
  rw [← primFourierL2_eq_shellL2 k]
  exact hbound (k + 2) (by omega)

/-- **Direct Wall-1 Fourier-to-`L^q` Closure Criterion (Density Fourier Shell Energy `densShellL2`)**:
any uniform bound `∀ n, densShellL2 n ≤ D` unconditionally yields uniform `L^q` moment bounds
`sup_n E[h_n^q] < ∞` for EVERY `q ∈ (1, 2)`. -/
theorem syrDens_lq_uniform_bound_of_densShellL2_bound {D : ℝ}
    (hbound : ∀ n : ℕ, densShellL2 n ≤ D)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (n : ℕ) :
    syrDensMoment n q ≤
      max 1 (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((15 / 8 : ℝ) * D) ^ (q / 2)) := by
  have hsh : ∀ k : ℕ, shellL2 k ≤ (5 / 3 : ℝ) * D := fun k => by
    have h := (densShellL2_eq_three_fifths_shellL2 k).2.1
    linarith [hbound k]
  have hres := syrDens_lq_uniform_bound_of_shellL2_bound hsh hq1 hq2 n
  have hmul : (9 / 8 : ℝ) * ((5 / 3 : ℝ) * D) = (15 / 8 : ℝ) * D := by ring
  rwa [hmul] at hres

/-- **Direct Wall-1 `L^2`-Increment-to-`L^q` Closure Criterion**:
any uniform bound `∀ n, E[h_{n+1}^2] - E[h_n^2] ≤ M` unconditionally yields uniform `L^q` moment
bounds `sup_n E[h_n^q] < ∞` for EVERY `q ∈ (1, 2)`. -/
theorem syrDens_lq_uniform_bound_of_l2_increment_bound {M : ℝ}
    (hbound : ∀ n : ℕ, syrDensMoment (n + 1) 2 - syrDensMoment n 2 ≤ M)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (n : ℕ) :
    syrDensMoment n q ≤
      max 1 (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((15 / 8 : ℝ) * M) ^ (q / 2)) :=
  syrDens_lq_uniform_bound_of_densShellL2_bound
    (fun k => by rw [(densShellL2_eq_three_fifths_shellL2 k).1]; exact hbound k) hq1 hq2 n

end PlancherelBridge

/-!
## §2. Exact `[IK1]` Phase-Free Positive `2`-Point Transfer Operator `L`, Exact `shellL2` Convolution Series, Dense Singular Locus `𝓢`, & 6-Line `2`-Adic Invariant Cone `𝓡` Theorem
-/

section PositiveTwoPointTransferAndConeR

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade

/-- Exact `2`-point Syracuse measure correlation on `ZMod (3^m)`:
`D_m(a, b) = 3^m ∑_{z ∈ ZMod (3^m)} μ_m(z) · μ_m(a z + b)`. -/
noncomputable def syrMeasTwoPt (m : ℕ) (a b : ZMod (3 ^ m)) : ℝ :=
  ((3 ^ m : ℕ) : ℝ) * ∑ z : ZMod (3 ^ m), syrMeasure m z * syrMeasure m (a * z + b)

/-- Single geometric-unrolling summand in `μ_{n+1}(x) = ∑'_j syrMeasureStepTerm n x j`. -/
noncomputable def syrMeasureStepTerm (n : ℕ) (x : ZMod (3 ^ (n + 1))) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (j + 1) *
    if ((2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * x).val % 3 = 1 then
      syrMeasure n ((((2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * x).val / 3 : ℕ) : ZMod (3 ^ n))
    else 0

/-- Scaled slope `2^{j-ℓ} a` projected to `ZMod (3^n)` in the positive `2`-point transfer operator `L`. -/
def twoPtScale (n : ℕ) (a : ZMod (3 ^ (n + 1))) (j ℓ : ℕ) : ZMod (3 ^ n) :=
  projThree n ((2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (inv2ModThreePow (n + 1)) ^ (ℓ + 1) * a)

/-- Unshifted compatibility residue `2^{j+1} b + 2^{j-ℓ} a` in `ZMod (3^(n+1))` in the operator `L`. -/
def twoPtShift (n : ℕ) (a b : ZMod (3 ^ (n + 1))) (j ℓ : ℕ) : ZMod (3 ^ (n + 1)) :=
  (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b +
    (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (inv2ModThreePow (n + 1)) ^ (ℓ + 1) * a

theorem syrMeasTwoPt_nonneg (m : ℕ) (a b : ZMod (3 ^ m)) : 0 ≤ syrMeasTwoPt m a b := by
  unfold syrMeasTwoPt
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun z _ => mul_nonneg (syrMeasure_nonneg _ _) (syrMeasure_nonneg _ _))

/-- Exact diagonal Parseval identity: `D_{n+1}(1, 0) = (5 / 3) · E[h_n^2]`. -/
theorem syrMeasTwoPt_one_zero_eq (n : ℕ) :
    syrMeasTwoPt (n + 1) 1 0 = (5 / 3 : ℝ) * syrDensMoment n 2 := by
  have hpl := dft3_plancherel (n + 1) (fun x => (syrMeasure (n + 1) x : ℂ))
  have hdft : ∀ ξ : ZMod (3 ^ (n + 1)),
      dft3 (n + 1) (fun x => (syrMeasure (n + 1) x : ℂ)) ξ = syrCharFun (n + 1) ξ := fun _ => rfl
  simp_rw [hdft] at hpl
  rw [syrCharFun_sum_norm_sq_eq n] at hpl
  have hnorm : ∀ x : ZMod (3 ^ (n + 1)),
      ‖(syrMeasure (n + 1) x : ℂ)‖ ^ 2 = syrMeasure (n + 1) x * syrMeasure (n + 1) (1 * x + 0) := by
    intro x
    rw [Complex.norm_real, Real.norm_of_nonneg (syrMeasure_nonneg _ _), sq, one_mul, add_zero]
  simp_rw [hnorm] at hpl
  exact hpl.symm

/-- Exact diagonal increment identity: `D_{n+2}(1, 0) - D_{n+1}(1, 0) = shellL2 n`. -/
theorem syrMeasTwoPt_one_zero_sub_eq_shellL2 (n : ℕ) :
    syrMeasTwoPt (n + 2) 1 0 - syrMeasTwoPt (n + 1) 1 0 = shellL2 n := by
  rw [syrMeasTwoPt_one_zero_eq (n + 1), syrMeasTwoPt_one_zero_eq n]
  have hinc := (syrDens_l2_increment_eq_shell n).2.1
  linarith

private theorem syrMeasure_eq_half_two_mul_of_mod3_eq_one (n : ℕ) (x : ZMod (3 ^ (n + 1)))
    (hx : x.val % 3 = 1) :
    syrMeasure (n + 1) x = (1 / 2 : ℝ) * syrMeasure (n + 1) (2 * x) := by
  let j : ZMod (3 ^ n) := ((x.val / 3 : ℕ) : ZMod (3 ^ n))
  have hjlt : x.val / 3 < 3 ^ n := by
    have hlt := ZMod.val_lt x; have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
  have hjval : j.val = x.val / 3 := ZMod.val_natCast_of_lt hjlt
  have hx_eq : x = 3 * (j.val : ZMod (3 ^ (n + 1))) + 1 := by
    have hnat : 3 * j.val + 1 = x.val := by omega
    have hz : ((3 * j.val + 1 : ℕ) : ZMod (3 ^ (n + 1))) = x := by
      rw [hnat, ZMod.natCast_zmod_val]
    push_cast at hz; exact hz.symm
  have h2x_eq : 2 * x = 3 * (((2 * j : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) + 2 := by
    have hmod : (3 * (2 * j : ZMod (3 ^ n)).val) % 3 ^ (n + 1) = (3 * (2 * j.val)) % 3 ^ (n + 1) := by
      have h1 : (2 * j : ZMod (3 ^ n)).val = (2 * j.val) % 3 ^ n := by
        have h2 : (2 * j : ZMod (3 ^ n)) = ((2 * j.val : ℕ) : ZMod (3 ^ n)) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [h2, ZMod.val_natCast]
      rw [h1, ← Nat.mul_mod_mul_left 3 (2 * j.val) (3 ^ n), ← pow_succ', Nat.mod_mod]
    have hz : ((3 * (2 * j : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n + 1))) =
        ((3 * (2 * j.val) : ℕ) : ZMod (3 ^ (n + 1))) := by
      rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (3 * (2 * j.val)), hmod]
    push_cast at hz
    rw [hx_eq, hz]; ring
  rw [h2x_eq, hx_eq]
  exact syrMeasure_three_mul_add_one_eq_half n j

/-- **Exact `2`-Point Symmetry Identity (`[IK1]`, ALL `n : ℕ`)**:
`D_{n+1}(4, 1) = D_{n+1}(1, -2⁻¹)`. -/
theorem syrMeasTwoPt_four_one_eq_one_neg_inv2 (n : ℕ) :
    syrMeasTwoPt (n + 1) 4 1 = syrMeasTwoPt (n + 1) 1 (-inv2ModThreePow (n + 1)) := by
  let e : ZMod (3 ^ (n + 1)) ≃ ZMod (3 ^ (n + 1)) :=
    { toFun := fun z => 2 * z + inv2ModThreePow (n + 1)
      invFun := fun x => inv2ModThreePow (n + 1) * (x - inv2ModThreePow (n + 1))
      left_inv := fun z => by
        dsimp only
        have hsub : 2 * z + inv2ModThreePow (n + 1) - inv2ModThreePow (n + 1) = 2 * z := by ring
        rw [hsub, ← mul_assoc, mul_comm (inv2ModThreePow (n + 1)) 2, two_mul_inv2ModThreePow, one_mul]
      right_inv := fun x => by
        dsimp only
        rw [← mul_assoc, two_mul_inv2ModThreePow, one_mul]; ring }
  unfold syrMeasTwoPt
  congr 1
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have he1 : 1 * e z + (-inv2ModThreePow (n + 1)) = 2 * z := by
    dsimp only [e, Equiv.coe_fn_mk]; ring
  have h2e : 2 * e z = 4 * z + 1 := by
    dsimp only [e, Equiv.coe_fn_mk]
    calc 2 * (2 * z + inv2ModThreePow (n + 1))
        = 4 * z + 2 * inv2ModThreePow (n + 1) := by ring
      _ = 4 * z + 1 := by rw [two_mul_inv2ModThreePow]
  rw [he1]
  have hmod3 : z.val % 3 = 0 ∨ z.val % 3 = 1 ∨ z.val % 3 = 2 := by omega
  rcases hmod3 with h0 | h1 | h2
  · have hdvd1 : (3 : ZMod (3 ^ (n + 1))) ∣ z := (zmod_three_dvd_iff_val_mod3 n z).mpr h0
    have hdvd2 : (3 : ZMod (3 ^ (n + 1))) ∣ 2 * z := dvd_mul_of_dvd_right hdvd1 2
    rw [syrMeasure_zero_of_three_dvd (by omega) hdvd1,
      syrMeasure_zero_of_three_dvd (by omega) hdvd2, zero_mul, mul_zero]
  · have hmod_e : (e z).val % 3 = 1 := by
      have h4z : (4 * z + 1).val % 3 = 2 := by
        have hnat : (4 * z + 1 : ZMod (3 ^ (n + 1))) = ((4 * z.val + 1 : ℕ) : ZMod (3 ^ (n + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hnat, ZMod.val_natCast]
        have h3 : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        rw [Nat.mod_mod_of_dvd (4 * z.val + 1) h3]; omega
      have h2ev : (2 * e z).val % 3 = (2 * (e z).val) % 3 := by
        have hnat : (2 * e z : ZMod (3 ^ (n + 1))) = ((2 * (e z).val : ℕ) : ZMod (3 ^ (n + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hnat, ZMod.val_natCast]
        have h3 : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
        exact Nat.mod_mod_of_dvd (2 * (e z).val) h3
      rw [h2e] at h2ev
      omega
    have hz_half := syrMeasure_eq_half_two_mul_of_mod3_eq_one n z h1
    have he_half := syrMeasure_eq_half_two_mul_of_mod3_eq_one n (e z) hmod_e
    rw [h2e] at he_half
    rw [hz_half, he_half]
    ring
  · have h4z_mod : (4 * z + 1).val % 3 = 0 := by
      have hnat : (4 * z + 1 : ZMod (3 ^ (n + 1))) = ((4 * z.val + 1 : ℕ) : ZMod (3 ^ (n + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hnat, ZMod.val_natCast]
      have h3 : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      rw [Nat.mod_mod_of_dvd (4 * z.val + 1) h3]; omega
    have hdvd1 : (3 : ZMod (3 ^ (n + 1))) ∣ 4 * z + 1 :=
      (zmod_three_dvd_iff_val_mod3 n (4 * z + 1)).mpr h4z_mod
    have he_eq : e z = inv2ModThreePow (n + 1) * (4 * z + 1) := by
      rw [← h2e, ← mul_assoc, mul_comm (inv2ModThreePow (n + 1)) 2, two_mul_inv2ModThreePow, one_mul]
    have hdvd2 : (3 : ZMod (3 ^ (n + 1))) ∣ e z := by
      rw [he_eq]; exact dvd_mul_of_dvd_right hdvd1 _
    rw [syrMeasure_zero_of_three_dvd (by omega) hdvd1,
      syrMeasure_zero_of_three_dvd (by omega) hdvd2, mul_zero, zero_mul]

private theorem syrMeasure_le_one (m : ℕ) (x : ZMod (3 ^ m)) : syrMeasure m x ≤ 1 := by
  have hle : syrMeasure m x ≤ ∑ y : ZMod (3 ^ m), syrMeasure m y :=
    Finset.single_le_sum (fun y _ => syrMeasure_nonneg m y) (Finset.mem_univ x)
  rwa [syrMeasure_sum_eq_one m] at hle

/-- **Exact Geometric Unrolling of Tao's `3`-Adic Syracuse Measure `syrMeasure`**:
`μ_{n+1}(x) = ∑'_j 2^{-(j+1)} · 1_{(2^{j+1} x).val % 3 = 1} · μ_n(⌊(2^{j+1} x).val / 3⌋)`. -/
theorem syrMeasure_hasSum_unroll (n : ℕ) (x : ZMod (3 ^ (n + 1))) :
    HasSum (syrMeasureStepTerm n x) (syrMeasure (n + 1) x) := by
  have hnn : ∀ j : ℕ, 0 ≤ syrMeasureStepTerm n x j := by
    intro j
    unfold syrMeasureStepTerm
    split_ifs
    · exact mul_nonneg (by positivity) (syrMeasure_nonneg _ _)
    · positivity
  have hfin : ∀ N : ℕ,
      syrMeasure (n + 1) x =
        (1 / 2 : ℝ) ^ N * syrMeasure (n + 1) ((2 : ZMod (3 ^ (n + 1))) ^ N * x) +
        ∑ j ∈ Finset.range N, syrMeasureStepTerm n x j := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep := syrMeasure_inv2_mul_eq n ((2 : ZMod (3 ^ (n + 1))) ^ (N + 1) * x)
        have hinv : inv2ModThreePow (n + 1) * ((2 : ZMod (3 ^ (n + 1))) ^ (N + 1) * x) =
            (2 : ZMod (3 ^ (n + 1))) ^ N * x := by
          rw [pow_succ' (2 : ZMod (3 ^ (n + 1))) N, ← mul_assoc, ← mul_assoc,
            mul_comm (inv2ModThreePow (n + 1)) 2, two_mul_inv2ModThreePow, one_mul]
        rw [hinv] at hstep
        rw [hstep, pow_succ' (1 / 2 : ℝ) N]
        unfold syrMeasureStepTerm
        split_ifs <;> ring
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hdiff : (fun N => ∑ j ∈ Finset.range N, syrMeasureStepTerm n x j) =
      fun N => syrMeasure (n + 1) x -
        (1 / 2 : ℝ) ^ N * syrMeasure (n + 1) ((2 : ZMod (3 ^ (n + 1))) ^ N * x) := by
    ext N; linarith [hfin N]
  rw [hdiff]
  have hzero : Filter.Tendsto
      (fun N : ℕ => (1 / 2 : ℝ) ^ N * syrMeasure (n + 1) ((2 : ZMod (3 ^ (n + 1))) ^ N * x))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => mul_nonneg (by positivity) (syrMeasure_nonneg _ _))
      (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
    calc (1 / 2 : ℝ) ^ N * syrMeasure (n + 1) ((2 : ZMod (3 ^ (n + 1))) ^ N * x)
        ≤ (1 / 2 : ℝ) ^ N * 1 := mul_le_mul_of_nonneg_left (syrMeasure_le_one _ _) (by positivity)
      _ = (1 / 2 : ℝ) ^ N := mul_one _
  simpa using tendsto_const_nhds.sub hzero

theorem syrMeasure_tsum_unroll (n : ℕ) (x : ZMod (3 ^ (n + 1))) :
    syrMeasure (n + 1) x = ∑' j : ℕ, syrMeasureStepTerm n x j :=
  (syrMeasure_hasSum_unroll n x).tsum_eq.symm

/-- **EXACT PHASE-FREE POSITIVE `2`-POINT TRANSFER OPERATOR `L` (`[IK1]`, ALL `n, a, b`)**:
for EVERY `n : ℕ` and EVERY `a, b : ZMod (3^(n+1))`,
`D_{n+1}(a, b) = 3 ∑'_j ∑'_ℓ 2^{-(j + ℓ + 2)} · 1_{(2^{j+1} b + 2^{j-ℓ} a).val % 3 = 1} · D_n(2^{j-ℓ} a, ⌊(2^{j+1} b + 2^{j-ℓ} a).val / 3⌋)`. -/
theorem syrMeasTwoPt_transfer_L (n : ℕ) (a b : ZMod (3 ^ (n + 1))) :
    syrMeasTwoPt (n + 1) a b =
      3 * ∑' j : ℕ, ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ (j + ℓ + 2) *
        if (twoPtShift n a b j ℓ).val % 3 = 1 then
          syrMeasTwoPt n (twoPtScale n a j ℓ) (((twoPtShift n a b j ℓ).val / 3 : ℕ) : ZMod (3 ^ n))
        else 0 := by
  -- Step 1: For each fixed (j, ℓ), evaluate 3^(n+1) ∑_z stepTerm(a*z+b, j) * stepTerm(z, ℓ)
  have hsingle : ∀ j ℓ : ℕ,
      ((3 ^ (n + 1) : ℕ) : ℝ) *
        ∑ z : ZMod (3 ^ (n + 1)),
          syrMeasureStepTerm n (a * z + b) j * syrMeasureStepTerm n z ℓ =
      3 * ((1 / 2 : ℝ) ^ (j + ℓ + 2) *
        if (twoPtShift n a b j ℓ).val % 3 = 1 then
          syrMeasTwoPt n (twoPtScale n a j ℓ) (((twoPtShift n a b j ℓ).val / 3 : ℕ) : ZMod (3 ^ n))
        else 0) := by
    intro j ℓ
    let eℓ : ZMod (3 ^ (n + 1)) ≃ ZMod (3 ^ (n + 1)) :=
      { toFun := fun z => (2 : ZMod (3 ^ (n + 1))) ^ (ℓ + 1) * z
        invFun := fun u => (inv2ModThreePow (n + 1)) ^ (ℓ + 1) * u
        left_inv := fun z => by
          dsimp only
          have h1 : (inv2ModThreePow (n + 1)) ^ (ℓ + 1) * (2 : ZMod (3 ^ (n + 1))) ^ (ℓ + 1) = 1 := by
            rw [← mul_pow, mul_comm (inv2ModThreePow (n + 1)) 2, two_mul_inv2ModThreePow, one_pow]
          rw [← mul_assoc, h1, one_mul]
        right_inv := fun u => by
          dsimp only
          have h1 : (2 : ZMod (3 ^ (n + 1))) ^ (ℓ + 1) * (inv2ModThreePow (n + 1)) ^ (ℓ + 1) = 1 := by
            rw [← mul_pow, two_mul_inv2ModThreePow, one_pow]
          rw [← mul_assoc, h1, one_mul] }
    let aJL : ZMod (3 ^ (n + 1)) :=
      (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (inv2ModThreePow (n + 1)) ^ (ℓ + 1) * a
    let sJL : ZMod (3 ^ (n + 1)) := twoPtShift n a b j ℓ
    have hcoeff : ∀ z : ZMod (3 ^ (n + 1)),
        syrMeasureStepTerm n (a * z + b) j * syrMeasureStepTerm n z ℓ =
          (1 / 2 : ℝ) ^ (j + ℓ + 2) *
            ((if ((2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (a * z + b)).val % 3 = 1 then
                syrMeasure n ((((2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (a * z + b)).val / 3 : ℕ) : ZMod (3 ^ n))
              else 0) *
             (if ((2 : ZMod (3 ^ (n + 1))) ^ (ℓ + 1) * z).val % 3 = 1 then
                syrMeasure n ((((2 : ZMod (3 ^ (n + 1))) ^ (ℓ + 1) * z).val / 3 : ℕ) : ZMod (3 ^ n))
              else 0)) := by
      intro z
      unfold syrMeasureStepTerm
      have hp : (1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (ℓ + 1) = (1 / 2 : ℝ) ^ (j + ℓ + 2) := by
        rw [← pow_add]; congr 1; omega
      rw [← hp]; ring
    simp_rw [hcoeff, ← Finset.mul_sum]
    have hsum_u :
        ∑ z : ZMod (3 ^ (n + 1)),
          (if ((2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (a * z + b)).val % 3 = 1 then
            syrMeasure n ((((2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (a * z + b)).val / 3 : ℕ) : ZMod (3 ^ n))
          else 0) *
          (if ((2 : ZMod (3 ^ (n + 1))) ^ (ℓ + 1) * z).val % 3 = 1 then
            syrMeasure n ((((2 : ZMod (3 ^ (n + 1))) ^ (ℓ + 1) * z).val / 3 : ℕ) : ZMod (3 ^ n))
          else 0) =
        ∑ u : ZMod (3 ^ (n + 1)),
          (if (aJL * u + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val % 3 = 1 then
            syrMeasure n ((((aJL * u + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val / 3 : ℕ) : ZMod (3 ^ n)))
          else 0) *
          (if u.val % 3 = 1 then
            syrMeasure n ((u.val / 3 : ℕ) : ZMod (3 ^ n))
          else 0) := by
      refine Fintype.sum_equiv eℓ _ _ fun z => ?_
      have harg : aJL * eℓ z + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b =
          (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (a * z + b) := by
        dsimp only [aJL, eℓ, Equiv.coe_fn_mk]
        have h1 : (inv2ModThreePow (n + 1)) ^ (ℓ + 1) * (2 : ZMod (3 ^ (n + 1))) ^ (ℓ + 1) = 1 := by
          rw [← mul_pow, mul_comm (inv2ModThreePow (n + 1)) 2, two_mul_inv2ModThreePow, one_pow]
        calc (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * inv2ModThreePow (n + 1) ^ (ℓ + 1) * a *
              (2 ^ (ℓ + 1) * z) + 2 ^ (j + 1) * b
            = (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) *
                ((inv2ModThreePow (n + 1) ^ (ℓ + 1) * 2 ^ (ℓ + 1)) * (a * z) + b) := by ring
          _ = (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * (a * z + b) := by rw [h1, one_mul]
      rw [harg]
      rfl
    rw [hsum_u]
    -- Reindex u = 3*w + r via zmodThreeEquivP n; only r = 1 survives!
    have hsplit :
        ∑ u : ZMod (3 ^ (n + 1)),
          (if (aJL * u + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val % 3 = 1 then
            syrMeasure n ((((aJL * u + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val / 3 : ℕ) : ZMod (3 ^ n)))
          else 0) *
          (if u.val % 3 = 1 then syrMeasure n ((u.val / 3 : ℕ) : ZMod (3 ^ n)) else 0) =
        ∑ w : ZMod (3 ^ n),
          (if (aJL * (3 * (w.val : ZMod (3 ^ (n + 1))) + 1) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val % 3 = 1 then
            syrMeasure n ((((aJL * (3 * (w.val : ZMod (3 ^ (n + 1))) + 1) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val / 3 : ℕ) : ZMod (3 ^ n)))
          else 0) * syrMeasure n w := by
      rw [(Fintype.sum_equiv (zmodThreeEquivP n) _ _ fun _ => rfl).symm,
        Fintype.sum_prod_type, Fin.sum_univ_three]
      have hval_r : ∀ (r : Fin 3) (w : ZMod (3 ^ n)),
          (zmodThreeEquivP n (r, w)).val = 3 * w.val + r.val := by
        intro r w
        dsimp only [zmodThreeEquivP, Equiv.coe_fn_mk]
        have hlt : 3 * w.val + r.val < 3 ^ (n + 1) := by
          have hw := ZMod.val_lt w; have hr := r.isLt
          have hp : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n; omega
        exact ZMod.val_natCast_of_lt hlt
      have hr0 : ∑ w : ZMod (3 ^ n),
          (if (aJL * zmodThreeEquivP n (0, w) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val % 3 = 1 then
            syrMeasure n ((((aJL * zmodThreeEquivP n (0, w) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val / 3 : ℕ) : ZMod (3 ^ n)))
          else 0) *
          (if (zmodThreeEquivP n (0, w)).val % 3 = 1 then
            syrMeasure n (((zmodThreeEquivP n (0, w)).val / 3 : ℕ) : ZMod (3 ^ n)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        have hne : (zmodThreeEquivP n (0, w)).val % 3 ≠ 1 := by rw [hval_r 0 w]; simp
        simp [hne]
      have hr2 : ∑ w : ZMod (3 ^ n),
          (if (aJL * zmodThreeEquivP n (2, w) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val % 3 = 1 then
            syrMeasure n ((((aJL * zmodThreeEquivP n (2, w) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val / 3 : ℕ) : ZMod (3 ^ n)))
          else 0) *
          (if (zmodThreeEquivP n (2, w)).val % 3 = 1 then
            syrMeasure n (((zmodThreeEquivP n (2, w)).val / 3 : ℕ) : ZMod (3 ^ n)) else 0) = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        have hne : (zmodThreeEquivP n (2, w)).val % 3 ≠ 1 := by rw [hval_r 2 w]; simp
        simp [hne]
      rw [hr0, hr2, zero_add, add_zero]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hv1 := hval_r 1 w
      have hmod1 : (zmodThreeEquivP n (1, w)).val % 3 = 1 := by rw [hv1]; omega
      have hdiv1 : (zmodThreeEquivP n (1, w)).val / 3 = w.val := by rw [hv1]; omega
      have hcast1 : zmodThreeEquivP n (1, w) = 3 * (w.val : ZMod (3 ^ (n + 1))) + 1 := by
        dsimp only [zmodThreeEquivP, Equiv.coe_fn_mk]; simp
      simp only [hmod1, ↓reduceIte, hdiv1, ZMod.natCast_zmod_val]
      rw [hcast1]
    rw [hsplit]
    -- Show for every w, v_w = 3 * (aJL * w) + sJL has v_w.val % 3 = sJL.val % 3 and quotient = a' * w + b'
    have hv_eq : ∀ w : ZMod (3 ^ n),
        aJL * (3 * (w.val : ZMod (3 ^ (n + 1))) + 1) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b =
          3 * (aJL * (w.val : ZMod (3 ^ (n + 1)))) + sJL := by
      intro w; dsimp only [sJL, twoPtShift, aJL]; ring
    have hv_mod : ∀ w : ZMod (3 ^ n),
        (3 * (aJL * (w.val : ZMod (3 ^ (n + 1)))) + sJL).val % 3 = sJL.val % 3 := by
      intro w
      have hnat : (3 * (aJL * (w.val : ZMod (3 ^ (n + 1)))) + sJL : ZMod (3 ^ (n + 1))) =
          ((3 * (aJL.val * w.val) + sJL.val : ℕ) : ZMod (3 ^ (n + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hnat, ZMod.val_natCast]
      have h3 : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      rw [Nat.mod_mod_of_dvd _ h3]; omega
    by_cases hs : (twoPtShift n a b j ℓ).val % 3 = 1
    · have hs' : sJL.val % 3 = 1 := hs
      simp only [hs, ↓reduceIte]
      have hterm_w : ∀ w : ZMod (3 ^ n),
          (if (aJL * (3 * (w.val : ZMod (3 ^ (n + 1))) + 1) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val % 3 = 1 then
            syrMeasure n ((((aJL * (3 * (w.val : ZMod (3 ^ (n + 1))) + 1) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val / 3 : ℕ) : ZMod (3 ^ n)))
          else 0) * syrMeasure n w =
          syrMeasure n w * syrMeasure n (twoPtScale n a j ℓ * w + ((sJL.val / 3 : ℕ) : ZMod (3 ^ n))) := by
        intro w
        rw [hv_eq w, hv_mod w]
        simp only [hs', ↓reduceIte]
        rw [mul_comm]
        congr 2
        set v : ZMod (3 ^ (n + 1)) := 3 * (aJL * (w.val : ZMod (3 ^ (n + 1)))) + sJL
        have hv1 : v.val % 3 = 1 := by rw [hv_mod w]; exact hs'
        have hnat_v : (3 * (v.val / 3) + 1 : ℕ) = v.val := by omega
        have hnat_s : (3 * (sJL.val / 3) + 1 : ℕ) = sJL.val := by omega
        have h3eq : (3 * ((v.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) : ZMod (3 ^ (n + 1))) =
            3 * ((aJL.val * w.val + sJL.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) := by
          have hvz : (3 * ((v.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) + 1 : ZMod (3 ^ (n + 1))) = v := by
            have h : ((3 * (v.val / 3) + 1 : ℕ) : ZMod (3 ^ (n + 1))) = v := by
              rw [hnat_v, ZMod.natCast_zmod_val]
            push_cast at h; exact h
          have hsz : (3 * ((sJL.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) + 1 : ZMod (3 ^ (n + 1))) = sJL := by
            have h : ((3 * (sJL.val / 3) + 1 : ℕ) : ZMod (3 ^ (n + 1))) = sJL := by
              rw [hnat_s, ZMod.natCast_zmod_val]
            push_cast at h; exact h
          have hv_rhs : v = 3 * ((aJL.val * w.val + sJL.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) + 1 := by
            conv_lhs => dsimp only [v]; rw [← hsz]
            push_cast
            rw [ZMod.natCast_zmod_val]
            ring
          have hadd : (3 * ((v.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) + 1 : ZMod (3 ^ (n + 1))) =
              3 * ((aJL.val * w.val + sJL.val / 3 : ℕ) : ZMod (3 ^ (n + 1))) + 1 := by
            rw [hvz, hv_rhs]
          exact add_right_cancel hadd
        have hmod_n : (v.val / 3) % 3 ^ n = (aJL.val * w.val + sJL.val / 3) % 3 ^ n := by
          have h3mod : (3 * (v.val / 3)) % (3 * 3 ^ n) = (3 * (aJL.val * w.val + sJL.val / 3)) % (3 * 3 ^ n) := by
            have hcast : ((3 * (v.val / 3) : ℕ) : ZMod (3 ^ (n + 1))) =
                ((3 * (aJL.val * w.val + sJL.val / 3) : ℕ) : ZMod (3 ^ (n + 1))) := by
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
              exact h3eq
            have hv := congrArg ZMod.val hcast
            rw [ZMod.val_natCast, ZMod.val_natCast] at hv
            simpa [pow_succ'] using hv
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3mod
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3mod
        have hz_n : ((v.val / 3 : ℕ) : ZMod (3 ^ n)) =
            ((aJL.val * w.val + sJL.val / 3 : ℕ) : ZMod (3 ^ n)) := by
          rw [← ZMod.natCast_mod, ← ZMod.natCast_mod (aJL.val * w.val + sJL.val / 3), hmod_n]
        rw [hz_n]
        push_cast
        have hpa : twoPtScale n a j ℓ = (aJL.val : ZMod (3 ^ n)) := by
          dsimp only [twoPtScale, aJL]
          conv_lhs => rw [← ZMod.natCast_zmod_val ((2 : ZMod (3 ^ (n + 1))) ^ (j + 1) *
            inv2ModThreePow (n + 1) ^ (ℓ + 1) * a)]
          exact map_natCast (projThree n) _
        rw [hpa, ZMod.natCast_zmod_val]
      simp_rw [hterm_w]
      unfold syrMeasTwoPt
      have hpow : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by push_cast [pow_succ]; ring
      rw [hpow]; ring
    · have hs' : sJL.val % 3 ≠ 1 := hs
      simp only [hs, ↓reduceIte, mul_zero]
      have hsum0 :
          ∑ w : ZMod (3 ^ n),
            (if (aJL * (3 * (w.val : ZMod (3 ^ (n + 1))) + 1) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val % 3 = 1 then
              syrMeasure n ((((aJL * (3 * (w.val : ZMod (3 ^ (n + 1))) + 1) + (2 : ZMod (3 ^ (n + 1))) ^ (j + 1) * b).val / 3 : ℕ) : ZMod (3 ^ n)))
            else 0) * syrMeasure n w = 0 := by
        refine Finset.sum_eq_zero fun w _ => ?_
        rw [hv_eq w, hv_mod w]
        simp [hs']
      rw [hsum0, mul_zero, mul_zero]
  -- Step 2: Expand μ_{n+1}(z) * μ_{n+1}(a*z+b) as an iterated tsum over j, ℓ and swap finite ∑_z inside
  have hsumm_ℓ : ∀ (z : ZMod (3 ^ (n + 1))) (j : ℕ),
      Summable (fun ℓ : ℕ => syrMeasureStepTerm n (a * z + b) j * syrMeasureStepTerm n z ℓ) := by
    intro z j
    exact (syrMeasure_hasSum_unroll n z).summable.mul_left _
  have hsumm_j : ∀ z : ZMod (3 ^ (n + 1)),
      Summable (fun j : ℕ => ∑' ℓ : ℕ, syrMeasureStepTerm n (a * z + b) j * syrMeasureStepTerm n z ℓ) := by
    intro z
    have heq : (fun j : ℕ => ∑' ℓ : ℕ, syrMeasureStepTerm n (a * z + b) j * syrMeasureStepTerm n z ℓ) =
        fun j : ℕ => syrMeasureStepTerm n (a * z + b) j * syrMeasure (n + 1) z := by
      ext j
      rw [tsum_mul_left, ← syrMeasure_tsum_unroll n z]
    rw [heq]
    exact (syrMeasure_hasSum_unroll n (a * z + b)).summable.mul_right _
  have hprod_eq : ∀ z : ZMod (3 ^ (n + 1)),
      syrMeasure (n + 1) z * syrMeasure (n + 1) (a * z + b) =
        ∑' j : ℕ, ∑' ℓ : ℕ, syrMeasureStepTerm n (a * z + b) j * syrMeasureStepTerm n z ℓ := by
    intro z
    have h1 : ∀ j : ℕ,
        (∑' ℓ : ℕ, syrMeasureStepTerm n (a * z + b) j * syrMeasureStepTerm n z ℓ) =
          syrMeasureStepTerm n (a * z + b) j * syrMeasure (n + 1) z := by
      intro j; rw [tsum_mul_left, ← syrMeasure_tsum_unroll n z]
    simp_rw [h1, tsum_mul_right, ← syrMeasure_tsum_unroll n (a * z + b), mul_comm]
  conv_lhs => unfold syrMeasTwoPt
  simp_rw [hprod_eq]
  rw [← Summable.tsum_finsetSum (fun z _ => hsumm_j z), ← tsum_mul_left]
  have hinner_swap : ∀ j : ℕ,
      ((3 ^ (n + 1) : ℕ) : ℝ) *
        ∑ z : ZMod (3 ^ (n + 1)),
          ∑' ℓ : ℕ, syrMeasureStepTerm n (a * z + b) j * syrMeasureStepTerm n z ℓ =
      3 * ∑' ℓ : ℕ, (1 / 2 : ℝ) ^ (j + ℓ + 2) *
        if (twoPtShift n a b j ℓ).val % 3 = 1 then
          syrMeasTwoPt n (twoPtScale n a j ℓ) (((twoPtShift n a b j ℓ).val / 3 : ℕ) : ZMod (3 ^ n))
        else 0 := by
    intro j
    rw [← Summable.tsum_finsetSum (fun z _ => hsumm_ℓ z j), ← tsum_mul_left]
    simp_rw [hsingle j, tsum_mul_left]
  simp_rw [hinner_swap, tsum_mul_left]

private theorem uShift_even_and_half (t : ℕ) :
    uShift t = 2 * (uShift t / 2) ∧ 3 * (uShift t / 2) = 4 ^ t - 1 := by
  have hev : 2 ∣ uShift t := by
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ t ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨4 * k + 1, by dsimp only [uShift]; omega⟩
  have h1 : uShift t = 2 * (uShift t / 2) := by omega
  have hcf := (uShift_closed_form t).1
  exact ⟨h1, by omega⟩

/-- Exact geometric unrolling of `syrDens (n + 1)` along the singular map `U(i) = 4i + 2`:
`h_{n+1}(x) = ∑'_r (1/4)^r · rhs_n(U^r(x))`. -/
theorem syrDens_hasSum_unroll (n : ℕ) (x : ZMod (3 ^ (n + 1))) :
    HasSum (fun r : ℕ => (1 / 4 : ℝ) ^ r * syrDensRhs n ((singularMapU (n + 1))^[r] x))
      (syrDens (n + 1) x) := by
  have hnn : ∀ r : ℕ, 0 ≤ (1 / 4 : ℝ) ^ r * syrDensRhs n ((singularMapU (n + 1))^[r] x) :=
    fun r => mul_nonneg (by positivity) (syrDensRhs_nonneg n _)
  have hfin : ∀ N : ℕ,
      syrDens (n + 1) x =
        (1 / 4 : ℝ) ^ N * syrDens (n + 1) ((singularMapU (n + 1))^[N] x) +
        ∑ r ∈ Finset.range N, (1 / 4 : ℝ) ^ r * syrDensRhs n ((singularMapU (n + 1))^[r] x) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, Function.iterate_succ_apply']
        have hstep := syrDens_recurrence n ((singularMapU (n + 1))^[N] x)
        dsimp only [singularMapU] at hstep ⊢
        rw [hstep, pow_succ' (1 / 4 : ℝ) N]
        ring
  have hbd : ∀ y : ZMod (3 ^ (n + 1)), syrDens (n + 1) y ≤ (3 / 2 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) := by
    intro y
    unfold syrDens
    calc (3 / 2 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) *
          syrMeasure (n + 2) (3 * (y.val : ZMod (3 ^ (n + 2))) + 2)
        ≤ (3 / 2 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (syrMeasure_le_one _ _) (by positivity)
      _ = (3 / 2 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) := mul_one _
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hdiff : (fun N => ∑ r ∈ Finset.range N, (1 / 4 : ℝ) ^ r * syrDensRhs n ((singularMapU (n + 1))^[r] x)) =
      fun N => syrDens (n + 1) x -
        (1 / 4 : ℝ) ^ N * syrDens (n + 1) ((singularMapU (n + 1))^[N] x) := by
    ext N; linarith [hfin N]
  rw [hdiff]
  have hzero : Filter.Tendsto
      (fun N : ℕ => (1 / 4 : ℝ) ^ N * syrDens (n + 1) ((singularMapU (n + 1))^[N] x))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => mul_nonneg (by positivity) (syrDens_nonneg _ _))
      (fun N => mul_le_mul_of_nonneg_left (hbd _) (by positivity)) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1)).mul_const ((3 / 2 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ))
  simpa using tendsto_const_nhds.sub hzero

/-- **EXACT `[IK1]` NONNEGATIVE `shellL2` CONVOLUTION SERIES (ALL `n : ℕ`)**:
`shellL2 n = 2 ∑'_r 4^{-(r+1)} · D_{n+1}(4^{r+1}, (4^{r+1} - 1)/3)`. -/
theorem shellL2_eq_two_mul_tsum_twoPt (n : ℕ) :
    shellL2 n =
      2 * ∑' r : ℕ, (1 / 4 : ℝ) ^ (r + 1) *
        syrMeasTwoPt (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1))
          ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1))) := by
  have hsumm_i : ∀ i : ZMod (3 ^ (n + 1)),
      Summable (fun r : ℕ =>
        syrDensRhs n i * ((1 / 4 : ℝ) ^ r * syrDensRhs n ((singularMapU (n + 1))^[r + 1] i))) := by
    intro i
    have h := (syrDens_hasSum_unroll n (singularMapU (n + 1) i)).summable.mul_left (syrDensRhs n i)
    have heq : (fun r : ℕ => syrDensRhs n i * ((1 / 4 : ℝ) ^ r *
        syrDensRhs n ((singularMapU (n + 1))^[r] (singularMapU (n + 1) i)))) =
        fun r : ℕ => syrDensRhs n i * ((1 / 4 : ℝ) ^ r *
          syrDensRhs n ((singularMapU (n + 1))^[r + 1] i)) := by
      ext r; rw [Function.iterate_succ_apply]
    rwa [heq] at h
  have hcross :
      syrDensCross n =
        ∑' r : ℕ, (1 / 4 : ℝ) ^ r *
          ((((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
            ∑ i : ZMod (3 ^ (n + 1)),
              syrDensRhs n i * syrDensRhs n ((singularMapU (n + 1))^[r + 1] i)) := by
    unfold syrDensCross
    have hpt : ∀ i : ZMod (3 ^ (n + 1)),
        syrDensRhs n i * syrDens (n + 1) (4 * i + 2) =
          ∑' r : ℕ, syrDensRhs n i *
            ((1 / 4 : ℝ) ^ r * syrDensRhs n ((singularMapU (n + 1))^[r + 1] i)) := by
      intro i
      have hts := (syrDens_hasSum_unroll n (singularMapU (n + 1) i)).tsum_eq.symm
      change syrDensRhs n i * syrDens (n + 1) (singularMapU (n + 1) i) = _
      rw [hts, ← tsum_mul_left]
      congr 1
    simp_rw [hpt]
    rw [← Summable.tsum_finsetSum (fun i _ => hsumm_i i), ← tsum_mul_left]
    congr 1; ext r
    have hfac : ∀ i : ZMod (3 ^ (n + 1)),
        syrDensRhs n i * ((1 / 4 : ℝ) ^ r * syrDensRhs n ((singularMapU (n + 1))^[r + 1] i)) =
          (1 / 4 : ℝ) ^ r * (syrDensRhs n i * syrDensRhs n ((singularMapU (n + 1))^[r + 1] i)) :=
      fun _ => by ring
    simp_rw [hfac, ← Finset.mul_sum]
    ring
  have hterm_r : ∀ r : ℕ,
      (((3 ^ (n + 1) : ℕ) : ℝ)⁻¹) *
        ∑ i : ZMod (3 ^ (n + 1)),
          syrDensRhs n i * syrDensRhs n ((singularMapU (n + 1))^[r + 1] i) =
      (9 / 16 : ℝ) *
        syrMeasTwoPt (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1))
          ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1))) := by
    intro r
    have h2u : ∀ i : ZMod (3 ^ (n + 1)),
        2 * (singularMapU (n + 1))^[r + 1] i + 1 =
          (4 : ZMod (3 ^ (n + 1))) ^ (r + 1) * (2 * i + 1) +
            ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1))) := by
      intro i
      rw [singularMapU_iterate]
      have ⟨hev, h3⟩ := uShift_even_and_half (r + 1)
      have h1le : 1 ≤ 4 ^ (r + 1) := Nat.one_le_pow (r + 1) 4 (by decide)
      have hnat : 2 * uShift (r + 1) + 1 = 4 ^ (r + 1) + uShift (r + 1) / 2 := by omega
      have hcast : ((2 * uShift (r + 1) + 1 : ℕ) : ZMod (3 ^ (n + 1))) =
          ((4 ^ (r + 1) + uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1))) := congrArg Nat.cast hnat
      push_cast at hcast
      linear_combination hcast
    unfold syrDensRhs syrMeasTwoPt
    have hpull :
        ∑ i : ZMod (3 ^ (n + 1)),
          (3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) * syrMeasure (n + 1) (2 * i + 1) *
            ((3 / 4 : ℝ) * ((3 ^ (n + 1) : ℕ) : ℝ) *
              syrMeasure (n + 1) (2 * (singularMapU (n + 1))^[r + 1] i + 1)) =
        (9 / 16 : ℝ) * (((3 ^ (n + 1) : ℕ) : ℝ) ^ 2) *
          ∑ i : ZMod (3 ^ (n + 1)),
            syrMeasure (n + 1) (2 * i + 1) *
              syrMeasure (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1) * (2 * i + 1) +
                ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h2u i]; ring
    rw [hpull]
    have hbij :
        ∑ i : ZMod (3 ^ (n + 1)),
          syrMeasure (n + 1) (2 * i + 1) *
            syrMeasure (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1) * (2 * i + 1) +
              ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1)))) =
        ∑ z : ZMod (3 ^ (n + 1)),
          syrMeasure (n + 1) z *
            syrMeasure (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1) * z +
              ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1)))) :=
      Fintype.sum_equiv (affineTwoAddOneEquivP (n + 1)) _ _ fun _ => rfl
    rw [hbij]
    have hne : ((3 ^ (n + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_p _).ne'
    field_simp [hne]
  simp_rw [hterm_r] at hcross
  have hrew : ∀ r : ℕ,
      (1 / 4 : ℝ) ^ r * ((9 / 16 : ℝ) *
        syrMeasTwoPt (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1))
          ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1)))) =
      (9 / 4 : ℝ) * ((1 / 4 : ℝ) ^ (r + 1) *
        syrMeasTwoPt (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1))
          ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1)))) := fun r => by
    rw [pow_succ']; ring
  simp_rw [hrew, tsum_mul_left] at hcross
  have hrel := (syrDens_l2_increment_eq_shell n).2.2
  linarith

/-- **Direct Wall-1 `2`-Point-Correlation-to-`L^q` Closure Criterion (`[IK1]`)**:
any uniform bound `D_{n+1}(4^{r+1}, (4^{r+1} - 1)/3) ≤ M` yields `shellL2 n ≤ (2/3) M` and
hence uniform `L^q` moment bounds `sup_n E[h_n^q] < ∞` for EVERY `q ∈ (1, 2)`. -/
theorem syrDens_lq_uniform_bound_of_twoPt_bound {M : ℝ}
    (hbound : ∀ n r : ℕ,
      syrMeasTwoPt (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1))
        ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1))) ≤ M) :
    (∀ n : ℕ, shellL2 n ≤ (2 / 3 : ℝ) * M) ∧
    (∀ q : ℝ, 1 < q → q < 2 → ∀ n : ℕ,
      syrDensMoment n q ≤
        max 1 (((1 - (2 : ℝ) ^ (1 - q)) / (1 - lyapunovPhi q)) * ((3 / 4 : ℝ) * M) ^ (q / 2))) := by
  have hsh : ∀ n : ℕ, shellL2 n ≤ (2 / 3 : ℝ) * M := by
    intro n
    rw [shellL2_eq_two_mul_tsum_twoPt n]
    have hgeom : Summable (fun r : ℕ => (1 / 4 : ℝ) ^ (r + 1) * M) := by
      have h1 : Summable (fun r : ℕ => (1 / 4 : ℝ) ^ r) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have heq : (fun r : ℕ => (1 / 4 : ℝ) ^ (r + 1) * M) =
          fun r : ℕ => ((1 / 4 : ℝ) * M) * (1 / 4 : ℝ) ^ r := by
        ext r; rw [pow_succ']; ring
      rw [heq]; exact h1.mul_left _
    have hsumm_lhs : Summable (fun r : ℕ => (1 / 4 : ℝ) ^ (r + 1) *
        syrMeasTwoPt (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1))
          ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1)))) :=
      Summable.of_nonneg_of_le
        (fun r => mul_nonneg (by positivity) (syrMeasTwoPt_nonneg _ _ _))
        (fun r => mul_le_mul_of_nonneg_left (hbound n r) (by positivity))
        hgeom
    have hle : ∑' r : ℕ, (1 / 4 : ℝ) ^ (r + 1) *
          syrMeasTwoPt (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1))
            ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1))) ≤
        ∑' r : ℕ, (1 / 4 : ℝ) ^ (r + 1) * M :=
      hsumm_lhs.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (hbound n r) (by positivity)) hgeom
    have hgeom_val : ∑' r : ℕ, (1 / 4 : ℝ) ^ (r + 1) * M = (1 / 3 : ℝ) * M := by
      have heq : (fun r : ℕ => (1 / 4 : ℝ) ^ (r + 1) * M) =
          fun r : ℕ => ((1 / 4 : ℝ) * M) * (1 / 4 : ℝ) ^ r := by
        ext r; rw [pow_succ']; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    linarith
  refine ⟨hsh, fun q hq1 hq2 n => ?_⟩
  have hres := syrDens_lq_uniform_bound_of_shellL2_bound hsh hq1 hq2 n
  have hmul : (9 / 8 : ℝ) * ((2 / 3 : ℝ) * M) = (3 / 4 : ℝ) * M := by ring
  rwa [hmul] at hres

/-- A rational number is dyadic (`q ∈ ℤ[1/2]`) if `q = u / 2^s` for some `u : ℤ` and `s : ℕ`. -/
def isDyadicRat (q : ℚ) : Prop :=
  ∃ (u : ℤ) (s : ℕ), q = (u : ℚ) / (2 : ℚ) ^ s

/-- The `2`-adic invariant cone `𝓡` (`[IK1]`):
`(k, b) ∈ 𝓡 ⟺ b ≠ 0 ∧ v_2(b) ≥ min(0, k)` (equivalently `b = m · 2^{min(0, k)}` with `m ∈ ℤ \ {0}`). -/
def inTwoAdicConeR (k : ℤ) (b : ℚ) : Prop :=
  b ≠ 0 ∧ ∃ m : ℤ, b = (m : ℚ) * (2 : ℚ) ^ (min (0 : ℤ) k)

/-- Forward branch `φ_{j,ℓ}` of the `2`-point transfer operator `L` in `(k, b)` coordinates (`a = 2^k`):
`k' = k + j - ℓ`, `b' = (2^j b + 2^{k'} - 1) / 3`. -/
def phiBranch (j ℓ : ℕ) (k : ℤ) (b : ℚ) : ℤ × ℚ :=
  (k + (j : ℤ) - (ℓ : ℤ), ((2 : ℚ) ^ j * b + (2 : ℚ) ^ (k + (j : ℤ) - (ℓ : ℤ)) - 1) / 3)

/-- Backward branch `ψ_{j,ℓ}` of the adjoint IFS `L^*` in `(k, b)` coordinates (`a = 2^k`):
`k' = k + ℓ - j`, `b' = (3 b + 1 - 2^k) / 2^j`. -/
def psiBranch (j ℓ : ℕ) (k : ℤ) (b : ℚ) : ℤ × ℚ :=
  (k + (ℓ : ℤ) - (j : ℤ), (3 * b + 1 - (2 : ℚ) ^ k) / (2 : ℚ) ^ j)

/-- The exact backward singular locus `𝓢` of the diagonal `(a = 1, b = 0)` under all branches
`ψ_{j,ℓ}` (`j, ℓ ≥ 1`). -/
inductive InSingularLocus : ℤ × ℚ → Prop
  | origin : InSingularLocus (0, 0)
  | step {p : ℤ × ℚ} (j ℓ : ℕ) (hj : 1 ≤ j) (hℓ : 1 ≤ ℓ) :
      InSingularLocus p → InSingularLocus (psiBranch j ℓ p.1 p.2)

private theorem isDyadicRat_zpow_two (k : ℤ) : isDyadicRat ((2 : ℚ) ^ k) := by
  by_cases hk : 0 ≤ k
  · refine ⟨2 ^ k.toNat, 0, ?_⟩
    have hke : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    rw [pow_zero, div_one, ← hke, zpow_natCast]; norm_cast
  · refine ⟨1, (-k).toNat, ?_⟩
    have hke : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have hneg : k = -((-k).toNat : ℤ) := by omega
    rw [hneg, zpow_neg, zpow_natCast]
    simp only [Int.cast_one, one_div]
    congr 2; omega

private theorem isDyadicRat_psiBranch {k : ℤ} {b : ℚ} (hb : isDyadicRat b) (j ℓ : ℕ) :
    isDyadicRat (psiBranch j ℓ k b).2 := by
  obtain ⟨u, s, rfl⟩ := hb
  obtain ⟨v, t, h2k⟩ := isDyadicRat_zpow_two k
  dsimp only [psiBranch]
  rw [h2k]
  refine ⟨3 * u * 2 ^ t + 2 ^ (s + t) - v * 2 ^ s, s + t + j, ?_⟩
  have h2s : (2 : ℚ) ^ s ≠ 0 := by positivity
  have h2t : (2 : ℚ) ^ t ≠ 0 := by positivity
  have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity
  push_cast
  rw [pow_add, pow_add]
  field_simp [h2s, h2t, h2j]
  rw [pow_add]; ring

theorem InSingularLocus.isDyadicRat {p : ℤ × ℚ} (hp : InSingularLocus p) : isDyadicRat p.2 := by
  induction hp with
  | origin => exact ⟨0, 0, by norm_num⟩
  | step j ℓ _ _ _ ih => exact isDyadicRat_psiBranch ih j ℓ

theorem phiBranch_psiBranch (j ℓ : ℕ) (k : ℤ) (b : ℚ) :
    phiBranch j ℓ (psiBranch j ℓ k b).1 (psiBranch j ℓ k b).2 = (k, b) := by
  dsimp only [phiBranch, psiBranch]
  have hk : k + (ℓ : ℤ) - (j : ℤ) + (j : ℤ) - (ℓ : ℤ) = k := by ring
  rw [hk]
  have h2j : (2 : ℚ) ^ j ≠ 0 := by positivity
  refine Prod.ext rfl ?_
  field_simp [h2j]
  ring

private theorem three_dvd_of_dyadic_three_mul {b' : ℚ} {N e : ℤ}
    (hdyad : isDyadicRat b') (heq : 3 * b' = (N : ℚ) * (2 : ℚ) ^ e) :
    (3 : ℤ) ∣ N := by
  obtain ⟨u, s, rfl⟩ := hdyad
  have h2s : (2 : ℚ) ^ s ≠ 0 := by positivity
  have hcop : ∀ r : ℕ, IsCoprime (3 : ℤ) ((2 : ℤ) ^ r) := fun r =>
    (by decide : Nat.Coprime 3 2).isCoprime.pow_right
  by_cases he : 0 ≤ e
  · set r := e.toNat
    have hre : (r : ℤ) = e := Int.toNat_of_nonneg he
    rw [← hre, zpow_natCast] at heq
    have hQ : (3 * u : ℚ) = (N : ℚ) * (2 : ℚ) ^ (r + s) := by
      rw [pow_add]
      field_simp [h2s] at heq
      linarith
    have hZ : (3 : ℤ) * u = N * (2 : ℤ) ^ (r + s) := by exact_mod_cast hQ
    have hdvd : (3 : ℤ) ∣ N * (2 : ℤ) ^ (r + s) := ⟨u, hZ.symm⟩
    exact (hcop (r + s)).dvd_of_dvd_mul_right hdvd
  · set r := (-e).toNat
    have hre : e = -(r : ℤ) := by omega
    rw [hre, zpow_neg, zpow_natCast] at heq
    have h2r : (2 : ℚ) ^ r ≠ 0 := by positivity
    have hQ : (3 * u : ℚ) * (2 : ℚ) ^ r = (N : ℚ) * (2 : ℚ) ^ s := by
      field_simp [h2s, h2r] at heq
      linarith
    have hZ : (3 : ℤ) * (u * (2 : ℤ) ^ r) = N * (2 : ℤ) ^ s := by
      have : ((3 : ℤ) * u * (2 : ℤ) ^ r : ℤ) = N * (2 : ℤ) ^ s := by exact_mod_cast hQ
      linarith
    have hdvd : (3 : ℤ) ∣ N * (2 : ℤ) ^ s := ⟨u * (2 : ℤ) ^ r, hZ.symm⟩
    exact (hcop s).dvd_of_dvd_mul_right hdvd

/-- **Exact `shellL2` Containment in the `2`-Adic Cone `𝓡` (`[IK1]`, ALL `r ≥ 1`)**:
every `shellL2` evaluation point `(4^r, (4^r - 1)/3)` (`k = 2r`, `b = (4^r - 1)/3`) lies in `𝓡`. -/
theorem shellL2_points_mem_twoAdicConeR {r : ℕ} (hr : 1 ≤ r) :
    inTwoAdicConeR (2 * (r : ℤ)) (((uShift r / 2 : ℕ) : ℚ)) ∧
    3 * ((uShift r / 2 : ℕ) : ℚ) = (4 : ℚ) ^ r - 1 := by
  have ⟨_, h3⟩ := uShift_even_and_half r
  have h4ge : 4 ≤ 4 ^ r := by
    calc 4 = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ r := Nat.pow_le_pow_right (by decide) hr
  have hpos : 0 < uShift r / 2 := by omega
  have hmin : min (0 : ℤ) (2 * (r : ℤ)) = 0 := min_eq_left (by omega)
  refine ⟨⟨Nat.cast_ne_zero.mpr hpos.ne', ⟨(uShift r / 2 : ℤ), by rw [hmin, zpow_zero, mul_one]; norm_cast⟩⟩, ?_⟩
  have h3' : 3 * (uShift r / 2) + 1 = 4 ^ r := by omega
  have hQ : ((3 * (uShift r / 2) + 1 : ℕ) : ℚ) = ((4 ^ r : ℕ) : ℚ) := congrArg Nat.cast h3'
  push_cast at hQ
  linarith

/-- **6-LINE `2`-ADIC INVARIANT CONE `𝓡` FORWARD-INVARIANCE THEOREM (`[IK1]`)**:
for EVERY `(k, b) ∈ 𝓡` and EVERY branch `φ_{j,ℓ}` (`j, ℓ ≥ 1`):
1. The image `(k', b') = φ_{j,ℓ}(k, b)` ALWAYS satisfies `b' ≠ 0`, and
2. Whenever the `mod 3` branch condition holds (`b' ∈ ℤ[1/2]`), `(k', b') ∈ 𝓡`! -/
theorem twoAdicConeR_forward_invariant {k : ℤ} {b : ℚ} {j ℓ : ℕ}
    (hj : 1 ≤ j) (hℓ : 1 ≤ ℓ) (hcone : inTwoAdicConeR k b) :
    (phiBranch j ℓ k b).2 ≠ 0 ∧
    (isDyadicRat (phiBranch j ℓ k b).2 →
      inTwoAdicConeR (phiBranch j ℓ k b).1 (phiBranch j ℓ k b).2) := by
  obtain ⟨hb0, m, rfl⟩ := hcone
  have hm0 : m ≠ 0 := by
    intro h0; apply hb0; simp [h0]
  set k' : ℤ := k + (j : ℤ) - (ℓ : ℤ)
  set e : ℤ := min (0 : ℤ) k'
  have ha1_pos : 1 ≤ (j : ℤ) + min (0 : ℤ) k - e := by omega
  have ha2_nn : 0 ≤ k' - e := by omega
  have ha3_nn : 0 ≤ -e := by omega
  set a1 : ℕ := ((j : ℤ) + min (0 : ℤ) k - e).toNat
  set a2 : ℕ := (k' - e).toNat
  set a3 : ℕ := (-e).toNat
  have ha1_eq : (a1 : ℤ) = (j : ℤ) + min (0 : ℤ) k - e := Int.toNat_of_nonneg (by omega)
  have ha2_eq : (a2 : ℤ) = k' - e := Int.toNat_of_nonneg ha2_nn
  have ha3_eq : (a3 : ℤ) = -e := Int.toNat_of_nonneg ha3_nn
  have ha1_ge1 : 1 ≤ a1 := by omega
  let N : ℤ := m * (2 : ℤ) ^ a1 + (2 : ℤ) ^ a2 - (2 : ℤ) ^ a3
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hnum_eq :
      (2 : ℚ) ^ j * ((m : ℚ) * (2 : ℚ) ^ (min (0 : ℤ) k)) + (2 : ℚ) ^ k' - 1 =
        (N : ℚ) * (2 : ℚ) ^ e := by
    have ht1 : (2 : ℚ) ^ j * ((m : ℚ) * (2 : ℚ) ^ (min (0 : ℤ) k)) =
        (m : ℚ) * (2 : ℚ) ^ a1 * (2 : ℚ) ^ e := by
      have hexp : (j : ℤ) + min (0 : ℤ) k = (a1 : ℤ) + e := by omega
      calc (2 : ℚ) ^ j * ((m : ℚ) * (2 : ℚ) ^ (min (0 : ℤ) k))
          = (m : ℚ) * ((2 : ℚ) ^ (j : ℤ) * (2 : ℚ) ^ (min (0 : ℤ) k)) := by rw [zpow_natCast]; ring
        _ = (m : ℚ) * (2 : ℚ) ^ ((j : ℤ) + min (0 : ℤ) k) := by rw [← zpow_add₀ h2ne]
        _ = (m : ℚ) * ((2 : ℚ) ^ (a1 : ℤ) * (2 : ℚ) ^ e) := by rw [hexp, zpow_add₀ h2ne]
        _ = (m : ℚ) * (2 : ℚ) ^ a1 * (2 : ℚ) ^ e := by rw [zpow_natCast]; ring
    have ht2 : (2 : ℚ) ^ k' = (2 : ℚ) ^ a2 * (2 : ℚ) ^ e := by
      have hexp : k' = (a2 : ℤ) + e := by omega
      rw [hexp, zpow_add₀ h2ne, zpow_natCast]
    have ht3 : (1 : ℚ) = (2 : ℚ) ^ a3 * (2 : ℚ) ^ e := by
      have hexp : (0 : ℤ) = (a3 : ℤ) + e := by omega
      rw [← zpow_zero (2 : ℚ), hexp, zpow_add₀ h2ne, zpow_natCast]
    rw [ht1, ht2]
    conv_lhs => rw [ht3]
    dsimp only [N]
    push_cast
    ring
  have hN_ne : N ≠ 0 := by
    have hpow_even : ∀ t : ℕ, 1 ≤ t → (2 : ℤ) ∣ (2 : ℤ) ^ t := fun t ht => by
      obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' ht
      exact ⟨(2 : ℤ) ^ u, by rw [pow_succ']⟩
    have h1_even : (2 : ℤ) ∣ m * (2 : ℤ) ^ a1 := dvd_mul_of_dvd_right (hpow_even a1 ha1_ge1) m
    rcases lt_trichotomy k' 0 with hk_neg | hk_zero | hk_pos
    · have ha2_0 : a2 = 0 := by omega
      have ha3_1 : 1 ≤ a3 := by omega
      have h3_even : (2 : ℤ) ∣ (2 : ℤ) ^ a3 := hpow_even a3 ha3_1
      obtain ⟨c1, hc1⟩ := h1_even
      obtain ⟨c3, hc3⟩ := h3_even
      dsimp only [N]
      rw [ha2_0, pow_zero, hc1, hc3]
      omega
    · have ha2_0 : a2 = 0 := by omega
      have ha3_0 : a3 = 0 := by omega
      dsimp only [N]
      rw [ha2_0, ha3_0, pow_zero, add_sub_cancel_right]
      exact mul_ne_zero hm0 (pow_ne_zero a1 (by norm_num))
    · have ha2_1 : 1 ≤ a2 := by omega
      have ha3_0 : a3 = 0 := by omega
      have h2_even : (2 : ℤ) ∣ (2 : ℤ) ^ a2 := hpow_even a2 ha2_1
      obtain ⟨c1, hc1⟩ := h1_even
      obtain ⟨c2, hc2⟩ := h2_even
      dsimp only [N]
      rw [ha3_0, pow_zero, hc1, hc2]
      omega
  have hb'_eq : (phiBranch j ℓ k ((m : ℚ) * (2 : ℚ) ^ (min (0 : ℤ) k))).2 =
      (N : ℚ) * (2 : ℚ) ^ e / 3 := by
    dsimp only [phiBranch]
    rw [hnum_eq]
  have hb'_ne : (phiBranch j ℓ k ((m : ℚ) * (2 : ℚ) ^ (min (0 : ℤ) k))).2 ≠ 0 := by
    rw [hb'_eq]
    exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hN_ne) (zpow_ne_zero e h2ne)) (by norm_num)
  refine ⟨hb'_ne, fun hdyad => ⟨hb'_ne, ?_⟩⟩
  have h3eq : 3 * (phiBranch j ℓ k ((m : ℚ) * (2 : ℚ) ^ (min (0 : ℤ) k))).2 =
      (N : ℚ) * (2 : ℚ) ^ e := by
    rw [hb'_eq]; ring
  obtain ⟨m', hm'⟩ := three_dvd_of_dyadic_three_mul hdyad h3eq
  refine ⟨m', ?_⟩
  have hQ : (phiBranch j ℓ k ((m : ℚ) * (2 : ℚ) ^ (min (0 : ℤ) k))).2 =
      (m' : ℚ) * (2 : ℚ) ^ e := by
    rw [hb'_eq, hm']; push_cast; ring
  exact hQ

/-- **100% DISJOINTNESS OF THE `2`-ADIC CONE `𝓡` AND THE BACKWARD SINGULAR LOCUS `𝓢` (`[IK1]`)**:
1. NO point of the singular locus `𝓢` lies in `𝓡` (`∀ p, InSingularLocus p → ¬ inTwoAdicConeR p.1 p.2`).
2. Explicit singular locus witnesses: `(1, 0)`, `(1, -1/2)`, `(0, -1/4)`, `(0, 1/4) ∈ 𝓢`. -/
theorem twoAdicConeR_disjoint_singularLocus :
    (∀ p : ℤ × ℚ, InSingularLocus p → ¬ inTwoAdicConeR p.1 p.2) ∧
    InSingularLocus (1, 0) ∧
    InSingularLocus (1, -1 / 2) ∧
    InSingularLocus (0, -1 / 4) ∧
    InSingularLocus (0, 1 / 4) := by
  have hdisj : ∀ p : ℤ × ℚ, InSingularLocus p → ¬ inTwoAdicConeR p.1 p.2 := by
    intro p hp
    induction hp with
    | origin =>
        intro hcone; exact hcone.1 rfl
    | @step p j ℓ hj hℓ hp ih =>
        intro hcone
        have hinv := (twoAdicConeR_forward_invariant hj hℓ hcone).2
        rw [phiBranch_psiBranch] at hinv
        exact ih (hinv hp.isDyadicRat)
  have h10 : InSingularLocus (1, 0) := by
    have h := InSingularLocus.step 1 2 (by decide) (by decide) InSingularLocus.origin
    simpa [psiBranch] using h
  have h1m : InSingularLocus (1, -1 / 2) := by
    have h := InSingularLocus.step 1 1 (by decide) (by decide) h10
    have heq : psiBranch 1 1 1 0 = (1, -1 / 2) := by
      dsimp only [psiBranch]; norm_num
    rwa [heq] at h
  have h0m : InSingularLocus (0, -1 / 4) := by
    have h := InSingularLocus.step 2 1 (by decide) (by decide) h10
    have heq : psiBranch 2 1 1 0 = (0, -1 / 4) := by
      dsimp only [psiBranch]; norm_num
    rwa [heq] at h
  have hm10 : InSingularLocus (-1, 0) := by
    have h := InSingularLocus.step 2 1 (by decide) (by decide) InSingularLocus.origin
    simpa [psiBranch] using h
  have h0p : InSingularLocus (0, 1 / 4) := by
    have h := InSingularLocus.step 1 2 (by decide) (by decide) hm10
    have heq : psiBranch 1 2 (-1) 0 = (0, 1 / 4) := by
      dsimp only [psiBranch]; norm_num
    rwa [heq] at h
  exact ⟨hdisj, h10, h1m, h0m, h0p⟩

end PositiveTwoPointTransferAndConeR

/-!
## §3. Exact Pure-`ℚ` `k = 3` (`ZMod 9`) & `k = 4` (`ZMod 27`) Moment Witnesses & Exact `D_1, D_2` Witnesses
-/

section ExactThreeAdicMomentWitnesses

open scoped BigOperators
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade

/-- **Contraction Uniqueness for the `3`-Adic Syracuse Density Recurrence**:
any `v : ZMod (3^(n+1)) → ℝ` solving `v(i) = rhs_n(i) + (1/4) v(4i + 2)` coincides identically
with `syrDens (n + 1)`. -/
theorem syrDens_eq_of_recurrence (n : ℕ) (v : ZMod (3 ^ (n + 1)) → ℝ)
    (hv : ∀ i : ZMod (3 ^ (n + 1)), v i = syrDensRhs n i + (1 / 4 : ℝ) * v (4 * i + 2)) :
    ∀ i : ZMod (3 ^ (n + 1)), syrDens (n + 1) i = v i := by
  let f : ZMod (3 ^ (n + 1)) → ℝ := fun i => |syrDens (n + 1) i - v i|
  have hne : (Finset.univ : Finset (ZMod (3 ^ (n + 1)))).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmax⟩ := Finset.exists_max_image Finset.univ f hne
  have hstep : f i₀ = (1 / 4 : ℝ) * f (4 * i₀ + 2) := by
    dsimp only [f]
    have hsub : syrDens (n + 1) i₀ - v i₀ =
        (1 / 4 : ℝ) * (syrDens (n + 1) (4 * i₀ + 2) - v (4 * i₀ + 2)) := by
      linarith [syrDens_recurrence n i₀, hv i₀]
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hle : f (4 * i₀ + 2) ≤ f i₀ := hmax (4 * i₀ + 2) (Finset.mem_univ _)
  have hf0 : f i₀ ≤ 0 := by linarith
  intro i
  have hfi_le : f i ≤ 0 := le_trans (hmax i (Finset.mem_univ _)) hf0
  have hfi_nn : 0 ≤ f i := abs_nonneg _
  have hfi0 : |syrDens (n + 1) i - v i| = 0 := le_antisymm hfi_le hfi_nn
  exact sub_eq_zero.mp (abs_eq_zero.mp hfi0)

/-- Pure-`ℕ` recurrence verifier for common-denominator integer tables of `syrDens (n + 1)`. -/
def checkSyrDensRec (N1 mult : ℕ) (prev curr : List ℕ) : Bool :=
  (List.range (3 * N1)).all fun i =>
    let q := i / 3
    let r := i % 3
    let lhs := 4 * curr.getD i 0
    let shift := curr.getD ((4 * i + 2) % (3 * N1)) 0
    if r == 0 then
      lhs == 3 * mult * prev.getD ((4 * q) % N1) 0 + shift
    else if r == 1 then
      lhs == shift
    else
      lhs == 6 * mult * prev.getD ((2 * q + 1) % N1) 0 + shift

private theorem syrDens_of_checkSyrDensRec {n Dprev mult : ℕ} {prev curr : List ℕ}
    (hD : 0 < Dprev) (hmult : 0 < mult)
    (hprev : ∀ j : ZMod (3 ^ n), syrDens n j = ((prev.getD j.val 0 : ℕ) : ℝ) / (Dprev : ℝ))
    (hchk : checkSyrDensRec (3 ^ n) mult prev curr = true) :
    ∀ i : ZMod (3 ^ (n + 1)),
      syrDens (n + 1) i = ((curr.getD i.val 0 : ℕ) : ℝ) / ((mult * Dprev : ℕ) : ℝ) := by
  refine syrDens_eq_of_recurrence n
    (fun i => ((curr.getD i.val 0 : ℕ) : ℝ) / ((mult * Dprev : ℕ) : ℝ)) fun i => ?_
  have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
  have hilt : i.val < 3 * 3 ^ n := by have h := ZMod.val_lt i; omega
  have hall := List.all_eq_true.mp hchk i.val (List.mem_range.mpr hilt)
  have hqlt : i.val / 3 < 3 ^ n := by omega
  let q : ZMod (3 ^ n) := ((i.val / 3 : ℕ) : ZMod (3 ^ n))
  have hqval : q.val = i.val / 3 := ZMod.val_natCast_of_lt hqlt
  have hshift_val : (4 * i + 2).val = (4 * i.val + 2) % (3 * 3 ^ n) := by
    have hnat : (4 * i + 2 : ZMod (3 ^ (n + 1))) = ((4 * i.val + 2 : ℕ) : ZMod (3 ^ (n + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hnat, ZMod.val_natCast]
    exact congrArg ((4 * i.val + 2) % ·) hpow
  have h4q_val : (4 * q : ZMod (3 ^ n)).val = (4 * (i.val / 3)) % 3 ^ n := by
    have hnat : (4 * q : ZMod (3 ^ n)) = ((4 * q.val : ℕ) : ZMod (3 ^ n)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hnat, ZMod.val_natCast, hqval]
  have h2q1_val : (2 * q + 1 : ZMod (3 ^ n)).val = (2 * (i.val / 3) + 1) % 3 ^ n := by
    have hnat : (2 * q + 1 : ZMod (3 ^ n)) = ((2 * q.val + 1 : ℕ) : ZMod (3 ^ n)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hnat, ZMod.val_natCast, hqval]
  have hDne : (Dprev : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hmne : (mult : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmult.ne'
  have hfib := syrDensRhs_fibers n q
  have hmod : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hi_eq : i = 3 * (q.val : ZMod (3 ^ (n + 1))) := by
      have hnat : 3 * q.val = i.val := by omega
      have hz : ((3 * q.val : ℕ) : ZMod (3 ^ (n + 1))) = i := by
        rw [hnat, ZMod.natCast_zmod_val]
      push_cast at hz; exact hz.symm
    rw [hi_eq, hfib.1, ← hi_eq, hprev (4 * q), h4q_val, hshift_val]
    simp only [h0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
    have hR : ((4 * curr.getD i.val 0 : ℕ) : ℝ) =
        ((3 * mult * prev.getD ((4 * (i.val / 3)) % 3 ^ n) 0 +
          curr.getD ((4 * i.val + 2) % (3 * 3 ^ n)) 0 : ℕ) : ℝ) := congrArg Nat.cast hall
    push_cast at hR ⊢
    field_simp [hDne, hmne]
    linarith
  · have hi_eq : i = 3 * (q.val : ZMod (3 ^ (n + 1))) + 1 := by
      have hnat : 3 * q.val + 1 = i.val := by omega
      have hz : ((3 * q.val + 1 : ℕ) : ZMod (3 ^ (n + 1))) = i := by
        rw [hnat, ZMod.natCast_zmod_val]
      push_cast at hz; exact hz.symm
    rw [hi_eq, hfib.2.1, ← hi_eq, hshift_val]
    simp only [h1, beq_iff_eq, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hall
    have hR : ((4 * curr.getD i.val 0 : ℕ) : ℝ) =
        ((curr.getD ((4 * i.val + 2) % (3 * 3 ^ n)) 0 : ℕ) : ℝ) := congrArg Nat.cast hall
    push_cast at hR ⊢
    field_simp [hDne, hmne]
    linarith
  · have hi_eq : i = 3 * (q.val : ZMod (3 ^ (n + 1))) + 2 := by
      have hnat : 3 * q.val + 2 = i.val := by omega
      have hz : ((3 * q.val + 2 : ℕ) : ZMod (3 ^ (n + 1))) = i := by
        rw [hnat, ZMod.natCast_zmod_val]
      push_cast at hz; exact hz.symm
    rw [hi_eq, hfib.2.2, ← hi_eq, hprev (2 * q + 1), h2q1_val, hshift_val]
    simp only [h2, beq_iff_eq, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hall
    have hR : ((4 * curr.getD i.val 0 : ℕ) : ℝ) =
        ((6 * mult * prev.getD ((2 * (i.val / 3) + 1) % 3 ^ n) 0 +
          curr.getD ((4 * i.val + 2) % (3 * 3 ^ n)) 0 : ℕ) : ℝ) := congrArg Nat.cast hall
    push_cast at hR ⊢
    field_simp [hDne, hmne]
    linarith

private theorem sum_range_eq_list_map_sum (M : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range M, f i = ((List.range M).map f).sum := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]

private theorem syrDensMoment_two_of_list {n D : ℕ} {L : List ℕ} (hD : 0 < D)
    (hval : ∀ i : ZMod (3 ^ n), syrDens n i = ((L.getD i.val 0 : ℕ) : ℝ) / (D : ℝ)) :
    syrDensMoment n 2 =
      ((((List.range (3 ^ n)).map fun i => (L.getD i 0) ^ 2).sum : ℕ) : ℝ) /
        (((3 ^ n * D ^ 2 : ℕ) : ℝ)) := by
  unfold syrDensMoment
  have hsum :
      ∑ i : ZMod (3 ^ n), (syrDens n i) ^ (2 : ℝ) =
        ((((List.range (3 ^ n)).map fun i => (L.getD i 0) ^ 2).sum : ℕ) : ℝ) / (D : ℝ) ^ 2 := by
    have hrew : ∀ i : ZMod (3 ^ n),
        (syrDens n i) ^ (2 : ℝ) = (((L.getD i.val 0) ^ 2 : ℕ) : ℝ) / (D : ℝ) ^ 2 := by
      intro i
      rw [hval i, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
      push_cast; rfl
    simp_rw [hrew, ← Finset.sum_div]
    congr 1
    have hfin : ∑ i : ZMod (3 ^ n), (((L.getD i.val 0) ^ 2 : ℕ) : ℝ) =
        ((∑ i ∈ Finset.range (3 ^ n), (L.getD i 0) ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_bij (fun (i : ZMod (3 ^ n)) _ => i.val) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_range.mpr (ZMod.val_lt i)
      · intro i₁ _ i₂ _ h
        rw [← ZMod.natCast_zmod_val i₁, ← ZMod.natCast_zmod_val i₂, h]
      · intro k hk
        refine ⟨(k : ZMod (3 ^ n)), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩
      · intro _ _; rfl
    rw [hfin, sum_range_eq_list_map_sum]
  rw [hsum]
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have h3ne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_p n).ne'
  push_cast
  field_simp [hDne, h3ne]

/-- Exact numerator list for `syrDens 1` (`k = 2`, `ZMod 3`, common denominator `7`). -/
def syrDens1Num : List ℕ := [8, 2, 11]

/-- Exact numerator list for `syrDens 2` (`k = 3`, `ZMod 9`, common denominator `9709 = 7 * 1387`). -/
def syrDens2Num : List ℕ :=
  [9632, 4316, 5240, 6392, 2408, 17246, 17264, 1598, 23285]

/-- Exact numerator list for `syrDens 3` (`k = 4`, `ZMod 27`, common denominator `222399981598543 = 9709 * 22906579627`). -/
def syrDens3Num : List ℕ :=
  [206304311253152, 150525034686320, 163308720110816,
   129212330435984, 81671712270368, 227685620749124,
   602100138745280, 32303082608996, 600646079023112,
   128917364567168, 60046094422472, 76412887341320,
   178974237051488, 51576077813288, 351372190518488,
   240184377689888, 44743559262872, 191231605683938,
   326686849081472, 86023263901604, 120369824284304,
   131070003439880, 32229341141792, 606082805474114,
   344093055606416, 32767500859970, 808261435137035]

private theorem chk_syrDens2 : checkSyrDensRec 3 1387 syrDens1Num syrDens2Num = true := by decide +kernel
private theorem chk_syrDens3 : checkSyrDensRec 9 22906579627 syrDens2Num syrDens3Num = true := by decide +kernel
private theorem sumSq_syrDens2 :
    ((List.range 9).map fun i => (syrDens2Num.getD i 0) ^ 2).sum = 1325732049 := by decide +kernel
private theorem sumSq_syrDens3 :
    ((List.range 27).map fun i => (syrDens3Num.getD i 0) ^ 2).sum =
      2458846016724670527635300550645 := by decide +kernel

private theorem syrDens_one_table (j : ZMod (3 ^ 1)) :
    syrDens 1 j = ((syrDens1Num.getD j.val 0 : ℕ) : ℝ) / (7 : ℝ) := by
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
    have hlt := ZMod.val_lt j
    have h3 : 3 ^ 1 = 3 := by decide
    omega
  rcases hj with h0 | h1 | h2
  · have heq : j = 0 := by rw [← ZMod.natCast_zmod_val j, h0]; rfl
    rw [heq, syrDens_one_exact.1, show (0 : ZMod (3 ^ 1)).val = 0 by decide]; norm_num [syrDens1Num]
  · have heq : j = 1 := by rw [← ZMod.natCast_zmod_val j, h1]; rfl
    rw [heq, syrDens_one_exact.2.1, show (1 : ZMod (3 ^ 1)).val = 1 by decide]; norm_num [syrDens1Num]
  · have heq : j = 2 := by rw [← ZMod.natCast_zmod_val j, h2]; rfl
    rw [heq, syrDens_one_exact.2.2.1, show (2 : ZMod (3 ^ 1)).val = 2 by decide]; norm_num [syrDens1Num]

/-- Exact rational table for `syrDens 2` (`k = 3`, `ZMod 9`, denominator `9709`). -/
theorem syrDens_two_table (i : ZMod (3 ^ 2)) :
    syrDens 2 i = ((syrDens2Num.getD i.val 0 : ℕ) : ℝ) / (9709 : ℝ) := by
  have h := syrDens_of_checkSyrDensRec (n := 1) (Dprev := 7) (mult := 1387)
    (by decide) (by decide) syrDens_one_table chk_syrDens2 i
  norm_num at h ⊢
  exact h

/-- Exact rational table for `syrDens 3` (`k = 4`, `ZMod 27`, denominator `222399981598543`). -/
theorem syrDens_three_table (i : ZMod (3 ^ 3)) :
    syrDens 3 i = ((syrDens3Num.getD i.val 0 : ℕ) : ℝ) / (222399981598543 : ℝ) := by
  have h := syrDens_of_checkSyrDensRec (n := 2) (Dprev := 9709) (mult := 22906579627)
    (by decide) (by decide) syrDens_two_table chk_syrDens3 i
  norm_num at h ⊢
  exact h

/-- **Exact Pure-`ℚ` `k = 3` (`n = 2`, `ZMod 9`) Wall-1 Moment, Shell-Energy, `U`-Singular-Locus, & Radial Green's Function Witness**:
- `E[h_3^2] = 106203 / 67963`,
- `E[h_3^2] - E[h_2^2] = 18822 / 67963 < 2 / 7`,
- `syrDensCross 1 = 141165 / 271852 < 15 / 28`,
- `shellL2 1 = 31370 / 67963 < 10 / 21`,
- `C_2(4, 2) = 61842 / 67963`,
- `syrDensRadialGreen 2 1 = 77970 / 67963`. -/
theorem syrDens_two_exact :
    syrDensMoment 2 2 = 106203 / 67963 ∧
    syrDensMoment 2 2 - syrDensMoment 1 2 = 18822 / 67963 ∧
    syrDensMoment 2 2 - syrDensMoment 1 2 < 2 / 7 ∧
    syrDensCross 1 = 141165 / 271852 ∧
    shellL2 1 = 31370 / 67963 ∧
    shellL2 1 < 10 / 21 ∧
    syrDensAffineCorr 2 4 2 = 61842 / 67963 ∧
    syrDensRadialGreen 2 1 (by decide) = 77970 / 67963 := by
  have hm2 : syrDensMoment 2 2 = 106203 / 67963 := by
    have h := syrDensMoment_two_of_list (n := 2) (D := 9709) (L := syrDens2Num)
      (by decide) syrDens_two_table
    rw [show (3 ^ 2 : ℕ) = 9 by decide, sumSq_syrDens2] at h
    rw [h]; norm_num
  have hm1 : syrDensMoment 1 2 = 9 / 7 := syrDens_one_exact.2.2.2.1
  have hinc := syrDens_l2_increment_eq_shell 1
  have hc42 := (syrDens_affineCorr_four_two_eq 1).1
  have hrg := (syrDensRadialGreen_eq (k := 2) (r := 1) (by decide)).1
  rw [hm2, hm1] at hinc hrg
  refine ⟨hm2, by linarith, by linarith, by linarith [hinc.1], by linarith [hinc.2.1],
    by linarith [hinc.2.1], ?_, ?_⟩
  · rw [hc42, hm2]; linarith [hinc.1]
  · linarith

/-- **Exact Pure-`ℚ` `k = 4` (`n = 3`, `ZMod 27`) Wall-1 Moment, Shell-Energy, `U`-Singular-Locus, & Radial Green's Function Witness**:
- `E[h_4^2] = 3975642477956869005 / 2159281421340253987`,
- `E[h_4^2] - E[h_3^2] = 85917389795673894 / 308468774477179141 < 2 / 7`,
- `syrDensCross 2 = 644380423467554205 / 1233875097908716564`,
- `shellL2 2 = 143195649659456490 / 308468774477179141 < 10 / 21`,
- `C_3(4, 2) = 2121576360557437110 / 2159281421340253987`,
- `syrDensRadialGreen 3 2 = 3073509885102293118 / 2159281421340253987`. -/
theorem syrDens_three_exact :
    syrDensMoment 3 2 = 3975642477956869005 / 2159281421340253987 ∧
    syrDensMoment 3 2 - syrDensMoment 2 2 = 85917389795673894 / 308468774477179141 ∧
    syrDensMoment 3 2 - syrDensMoment 2 2 < 2 / 7 ∧
    syrDensCross 2 = 644380423467554205 / 1233875097908716564 ∧
    shellL2 2 = 143195649659456490 / 308468774477179141 ∧
    shellL2 2 < 10 / 21 ∧
    syrDensAffineCorr 3 4 2 = 2121576360557437110 / 2159281421340253987 ∧
    syrDensRadialGreen 3 2 (by decide) = 3073509885102293118 / 2159281421340253987 := by
  have hm3 : syrDensMoment 3 2 = 3975642477956869005 / 2159281421340253987 := by
    have h := syrDensMoment_two_of_list (n := 3) (D := 222399981598543) (L := syrDens3Num)
      (by decide) syrDens_three_table
    rw [show (3 ^ 3 : ℕ) = 27 by decide, sumSq_syrDens3] at h
    rw [h]; norm_num
  have hm2 : syrDensMoment 2 2 = 106203 / 67963 := syrDens_two_exact.1
  have hinc := syrDens_l2_increment_eq_shell 2
  have hc42 := (syrDens_affineCorr_four_two_eq 2).1
  have hrg := (syrDensRadialGreen_eq (k := 3) (r := 2) (by decide)).1
  rw [hm3, hm2] at hinc hrg
  refine ⟨hm3, by linarith, by linarith, by linarith [hinc.1], by linarith [hinc.2.1],
    by linarith [hinc.2.1], ?_, ?_⟩
  · rw [hc42, hm3]; linarith [hinc.1]
  · linarith

/-- **Exact `[IK1]` Rational `2`-Point Correlation Witnesses (`D_1` and `D_2`)**:
`D_1(1, 0) = 5/3`, `D_1(1, 1) = 2/3`, `D_1(2, 2) = 1/3`, `D_2(1, 0) = 15/7`,
`D_2(4, 1) = 34/49`, `D_2(1, -2⁻¹) = 34/49`. -/
theorem syrMeasTwoPt_level_one_two_exact :
    syrMeasTwoPt 1 1 0 = 5 / 3 ∧
    syrMeasTwoPt 1 1 1 = 2 / 3 ∧
    syrMeasTwoPt 1 2 2 = 1 / 3 ∧
    syrMeasTwoPt 2 1 0 = 15 / 7 ∧
    syrMeasTwoPt 2 4 1 = 34 / 49 ∧
    syrMeasTwoPt 2 1 (-inv2ModThreePow 2) = 34 / 49 := by
  have h10 : syrMeasTwoPt 1 1 0 = 5 / 3 := by
    rw [syrMeasTwoPt_one_zero_eq 0, syrDensMoment_zero]; norm_num
  have hfin3 : (Finset.univ : Finset (ZMod (3 ^ 1))) = {0, 1, 2} := by decide
  have hm1 := syrMeasure_one_eval
  have h11 : syrMeasTwoPt 1 1 1 = 2 / 3 := by
    unfold syrMeasTwoPt
    rw [hfin3]
    simp only [Finset.sum_insert (by decide : (0 : ZMod (3 ^ 1)) ∉ ({1, 2} : Finset (ZMod (3 ^ 1)))),
      Finset.sum_insert (by decide : (1 : ZMod (3 ^ 1)) ∉ ({2} : Finset (ZMod (3 ^ 1)))),
      Finset.sum_singleton]
    have ha0 : (1 : ZMod (3 ^ 1)) * 0 + 1 = 1 := by decide
    have ha1 : (1 : ZMod (3 ^ 1)) * 1 + 1 = 2 := by decide
    have ha2 : (1 : ZMod (3 ^ 1)) * 2 + 1 = 0 := by decide
    rw [ha0, ha1, ha2]
    change ((3 ^ 1 : ℕ) : ℝ) * (syrMeasure 1 0 * syrMeasure 1 1 +
      (syrMeasure 1 1 * syrMeasure 1 2 + syrMeasure 1 2 * syrMeasure 1 0)) = 2 / 3
    rw [hm1.1, hm1.2.1, hm1.2.2]; norm_num
  have h12 : syrMeasTwoPt 1 2 2 = 1 / 3 := by
    unfold syrMeasTwoPt
    rw [hfin3]
    simp only [Finset.sum_insert (by decide : (0 : ZMod (3 ^ 1)) ∉ ({1, 2} : Finset (ZMod (3 ^ 1)))),
      Finset.sum_insert (by decide : (1 : ZMod (3 ^ 1)) ∉ ({2} : Finset (ZMod (3 ^ 1)))),
      Finset.sum_singleton]
    have ha0 : (2 : ZMod (3 ^ 1)) * 0 + 2 = 2 := by decide
    have ha1 : (2 : ZMod (3 ^ 1)) * 1 + 2 = 1 := by decide
    have ha2 : (2 : ZMod (3 ^ 1)) * 2 + 2 = 0 := by decide
    rw [ha0, ha1, ha2]
    change ((3 ^ 1 : ℕ) : ℝ) * (syrMeasure 1 0 * syrMeasure 1 2 +
      (syrMeasure 1 1 * syrMeasure 1 1 + syrMeasure 1 2 * syrMeasure 1 0)) = 1 / 3
    rw [hm1.1, hm1.2.1, hm1.2.2]; norm_num
  have h20 : syrMeasTwoPt 2 1 0 = 15 / 7 := by
    rw [syrMeasTwoPt_one_zero_eq 1, syrDens_one_exact.2.2.2.1]; norm_num
  have h241 : syrMeasTwoPt 2 4 1 = 34 / 49 := by
    have hmu2_2 : syrMeasure 2 (2 : ZMod (3 ^ 2)) = 16 / 63 := by
      have h := syrDens_one_exact.1; unfold syrDens at h
      have harg : (3 * ((0 : ZMod (3 ^ 1)).val : ZMod (3 ^ 2)) + 2) = 2 := by decide
      rw [harg] at h; norm_num at h; linarith
    have hmu2_5 : syrMeasure 2 (5 : ZMod (3 ^ 2)) = 4 / 63 := by
      have h := syrDens_one_exact.2.1; unfold syrDens at h
      have harg : (3 * ((1 : ZMod (3 ^ 1)).val : ZMod (3 ^ 2)) + 2) = 5 := by decide
      rw [harg] at h; norm_num at h; linarith
    have hmu2_8 : syrMeasure 2 (8 : ZMod (3 ^ 2)) = 22 / 63 := by
      have h := syrDens_one_exact.2.2.1; unfold syrDens at h
      have harg : (3 * ((2 : ZMod (3 ^ 1)).val : ZMod (3 ^ 2)) + 2) = 8 := by decide
      rw [harg] at h; norm_num at h; linarith
    have hmu2_1 : syrMeasure 2 (1 : ZMod (3 ^ 2)) = 8 / 63 := by
      have h := syrMeasure_eq_half_two_mul_of_mod3_eq_one 1 (1 : ZMod (3 ^ 2)) (by decide)
      have h2 : (2 : ZMod (3 ^ 2)) * 1 = 2 := by decide
      rw [h2, hmu2_2] at h; linarith
    have hmu2_4 : syrMeasure 2 (4 : ZMod (3 ^ 2)) = 11 / 63 := by
      have h := syrMeasure_eq_half_two_mul_of_mod3_eq_one 1 (4 : ZMod (3 ^ 2)) (by decide)
      have h2 : (2 : ZMod (3 ^ 2)) * 4 = 8 := by decide
      rw [h2, hmu2_8] at h; linarith
    have hmu2_7 : syrMeasure 2 (7 : ZMod (3 ^ 2)) = 2 / 63 := by
      have h := syrMeasure_eq_half_two_mul_of_mod3_eq_one 1 (7 : ZMod (3 ^ 2)) (by decide)
      have h2 : (2 : ZMod (3 ^ 2)) * 7 = 5 := by decide
      rw [h2, hmu2_5] at h; linarith
    have hmu2_0 : syrMeasure 2 (0 : ZMod (3 ^ 2)) = 0 :=
      syrMeasure_zero_of_three_dvd (by omega) ⟨0, by decide⟩
    have hmu2_3 : syrMeasure 2 (3 : ZMod (3 ^ 2)) = 0 :=
      syrMeasure_zero_of_three_dvd (by omega) ⟨1, by decide⟩
    have hmu2_6 : syrMeasure 2 (6 : ZMod (3 ^ 2)) = 0 :=
      syrMeasure_zero_of_three_dvd (by omega) ⟨2, by decide⟩
    have hfin9 : (Finset.univ : Finset (ZMod (3 ^ 2))) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
    unfold syrMeasTwoPt
    rw [hfin9]
    simp only [Finset.sum_insert (by decide : (0 : ZMod (3 ^ 2)) ∉ ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
      Finset.sum_insert (by decide : (1 : ZMod (3 ^ 2)) ∉ ({2, 3, 4, 5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
      Finset.sum_insert (by decide : (2 : ZMod (3 ^ 2)) ∉ ({3, 4, 5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
      Finset.sum_insert (by decide : (3 : ZMod (3 ^ 2)) ∉ ({4, 5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
      Finset.sum_insert (by decide : (4 : ZMod (3 ^ 2)) ∉ ({5, 6, 7, 8} : Finset (ZMod (3 ^ 2)))),
      Finset.sum_insert (by decide : (5 : ZMod (3 ^ 2)) ∉ ({6, 7, 8} : Finset (ZMod (3 ^ 2)))),
      Finset.sum_insert (by decide : (6 : ZMod (3 ^ 2)) ∉ ({7, 8} : Finset (ZMod (3 ^ 2)))),
      Finset.sum_insert (by decide : (7 : ZMod (3 ^ 2)) ∉ ({8} : Finset (ZMod (3 ^ 2)))),
      Finset.sum_singleton]
    have ha0 : (4 : ZMod (3 ^ 2)) * 0 + 1 = 1 := by decide
    have ha1 : (4 : ZMod (3 ^ 2)) * 1 + 1 = 5 := by decide
    have ha2 : (4 : ZMod (3 ^ 2)) * 2 + 1 = 0 := by decide
    have ha3 : (4 : ZMod (3 ^ 2)) * 3 + 1 = 4 := by decide
    have ha4 : (4 : ZMod (3 ^ 2)) * 4 + 1 = 8 := by decide
    have ha5 : (4 : ZMod (3 ^ 2)) * 5 + 1 = 3 := by decide
    have ha6 : (4 : ZMod (3 ^ 2)) * 6 + 1 = 7 := by decide
    have ha7 : (4 : ZMod (3 ^ 2)) * 7 + 1 = 2 := by decide
    have ha8 : (4 : ZMod (3 ^ 2)) * 8 + 1 = 6 := by decide
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8,
      hmu2_0, hmu2_1, hmu2_2, hmu2_3, hmu2_4, hmu2_5, hmu2_6, hmu2_7, hmu2_8]
    norm_num
  have h2sym : syrMeasTwoPt 2 1 (-inv2ModThreePow 2) = 34 / 49 := by
    rw [← syrMeasTwoPt_four_one_eq_one_neg_inv2 1, h241]
  exact ⟨h10, h11, h12, h20, h241, h2sym⟩

end ExactThreeAdicMomentWitnesses

/-!
## §4. Master Capstone
-/

open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open ThreeAdicRadialGreenFunctionUnSingularLocusAndShellOneCascade

/-- **PHASE 24 WAVE 3 WALL-1 MASTER CAPSTONE**:
bundles the exact finite Plancherel `shellL2 ↔ primFourierL2 ↔ densShellL2` bridge & `3`-fiber
orthogonality, direct Fourier-to-`L^q` closure criteria, the exact `[IK1]` phase-free positive
`2`-point transfer operator `L`, exact nonnegative `shellL2` convolution series & `D(4,1) = D(1,-1/2)`
symmetry, the 6-line `2`-adic invariant cone `𝓡` forward-invariance & `100%` singular-locus `𝓢`
disjointness theorem, and exact pure-`ℚ` `k = 3, 4` moment & `D_1, D_2` witnesses. -/
theorem wall_one_plancherel_shell_fourier_bridge_and_3adic_moment_witnesses_master :
    (∀ n : ℕ, ∑ η : ZMod (3 ^ n), ‖syrDensHat n η‖ ^ 2 = syrDensMoment n 2) ∧
    (∀ n : ℕ, ∀ ξ : ZMod (3 ^ (n + 1)),
      syrCharFun (n + 1) ξ =
        (2 / 3 : ℂ) * e3 (n + 1) (2 * ξ) * syrDensHat n (projThree n ξ) +
        (1 / 3 : ℂ) * e3 (n + 1) ξ * syrDensHat n (inv2ModThreePow n * projThree n ξ)) ∧
    (∀ n : ℕ,
      densShellL2 n = syrDensMoment (n + 1) 2 - syrDensMoment n 2 ∧
      densShellL2 n = (3 / 5 : ℝ) * shellL2 n ∧
      densShellL2 n = (3 / 5 : ℝ) * primFourierL2 (n + 2)) ∧
    (∀ n : ℕ, syrMeasTwoPt (n + 1) 4 1 = syrMeasTwoPt (n + 1) 1 (-inv2ModThreePow (n + 1))) ∧
    (∀ n : ℕ,
      shellL2 n =
        2 * ∑' r : ℕ, (1 / 4 : ℝ) ^ (r + 1) *
          syrMeasTwoPt (n + 1) ((4 : ZMod (3 ^ (n + 1))) ^ (r + 1))
            ((uShift (r + 1) / 2 : ℕ) : ZMod (3 ^ (n + 1)))) ∧
    (∀ r : ℕ, 1 ≤ r → inTwoAdicConeR (2 * (r : ℤ)) (((uShift r / 2 : ℕ) : ℚ))) ∧
    (∀ (k : ℤ) (b : ℚ) (j ℓ : ℕ), 1 ≤ j → 1 ≤ ℓ → inTwoAdicConeR k b →
      (phiBranch j ℓ k b).2 ≠ 0 ∧
      (isDyadicRat (phiBranch j ℓ k b).2 →
        inTwoAdicConeR (phiBranch j ℓ k b).1 (phiBranch j ℓ k b).2)) ∧
    (∀ p : ℤ × ℚ, InSingularLocus p → ¬ inTwoAdicConeR p.1 p.2) ∧
    (syrDensMoment 2 2 = 106203 / 67963 ∧ shellL2 1 = 31370 / 67963 ∧ shellL2 1 < 10 / 21) ∧
    (syrDensMoment 3 2 = 3975642477956869005 / 2159281421340253987 ∧
      shellL2 2 = 143195649659456490 / 308468774477179141 ∧ shellL2 2 < 10 / 21) ∧
    (syrMeasTwoPt 2 1 0 = 15 / 7 ∧ syrMeasTwoPt 2 4 1 = 34 / 49) :=
  ⟨syrDensHat_plancherel,
    syrCharFun_eq_of_syrDensHat,
    densShellL2_eq_three_fifths_shellL2,
    syrMeasTwoPt_four_one_eq_one_neg_inv2,
    shellL2_eq_two_mul_tsum_twoPt,
    fun _ hr => (shellL2_points_mem_twoAdicConeR hr).1,
    fun _ _ _ _ hj hℓ hcone => twoAdicConeR_forward_invariant hj hℓ hcone,
    twoAdicConeR_disjoint_singularLocus.1,
    ⟨syrDens_two_exact.1, syrDens_two_exact.2.2.2.2.1, syrDens_two_exact.2.2.2.2.2.1⟩,
    ⟨syrDens_three_exact.1, syrDens_three_exact.2.2.2.2.1, syrDens_three_exact.2.2.2.2.2.1⟩,
    ⟨syrMeasTwoPt_level_one_two_exact.2.2.2.1, syrMeasTwoPt_level_one_two_exact.2.2.2.2.1⟩⟩

end WallOnePlancherelShellFourierBridgeAndThreeAdicMomentWitnesses
end
