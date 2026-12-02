module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Coalescence
public import Collatz.InfiniteBinaryDiamondsAndSurvivorInjectivity
public import Collatz.AnalyticSurvivorInjectivityAndFourZCrossingLadder
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal All-Primes Frobenius Trace, Complete `k_min ≤ 3` Prime Tier (`ZMod 19, 23, 29`), & `K ≤ 300` `4ℤ` Crossing Ladder

This module establishes three unconditional Phase 21 Wave 2 pillars on standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`):

1. **§1 Universal All-Primes Symbolic Frobenius Identity (`∀ p ≥ 5` prime!, `[GV1]`)**:
   - Proves symbolically for EVERY prime `p ≥ 5` (`L = syrOrder p`):
     * `universal_prime_modMat_gram_trace`:
       `Tr(P_p^T P_p) = 1 + ((p - 1 : ℝ) / 3) * (((2 : ℝ)^L + 1) / ((2 : ℝ)^L - 1))`.
     * `universal_prime_frobenius_trace`:
       `Tr(C_p^T C_p) = ((p - 1 : ℝ) / 3) * (((2 : ℝ)^L + 1) / ((2 : ℝ)^L - 1))`.
     * `universal_prime_frobenius_trace_gt_one`:
       `(p - 1 : ℝ) / 3 < Tr(C_p^T C_p)` AND `1 < Tr(C_p^T C_p)` for EVERY prime `p ≥ 5`
       (proving `k_min(p) ≥ 2` universally across all primes `p ≥ 5`).

2. **§2 Complete `k_min ≤ 3` Prime Tier (`ZMod 19, 23, 29`, `[GT2] + [GU2]`)**:
   - Proves `syrOrder 19 = 18`, `syrOrder 23 = 11`, and `syrOrder 29 = 28`, certifies exact `ℚ`
     Gram traces `Tr(C_p^{k T} C_p^k)` at `k = 1, 2` (`> 1`) and `k = 3` (`< 1`:
     `1287917033331513816694 / 2236876306904805677811 < 58/100` for `p = 19`,
     `571506132234 / 763384846247 < 75/100` for `p = 23`, and
     `1557573166144383240108024967827236 / 1611402449326626912064073472988125 < 97/100` for
     `p = 29`), and deduces unconditional exponential `chiSqDist`, `tvDist`, and `klUnifDist`
     convergence to `0` on `ZMod 19, 23, 29`.

3. **§3 Triple-Century `K ≤ 300` (`2^{300}`) `4ℤ` Crossing Ladder & `{4..36}` Nonet (`[GU3] + [GV3] + [GW3]`)**:
   - Extends the balanced Horner binary-tree `⌊log₂(3^m)⌋` envelope (`maxPow2_9`, `maxPow2Fast`,
     `hornerTree`, `envNum9`) through `K = 300`, proving unconditionally for all `off ≥ 2^K` and
     `IsCoeffSurv K`:
     * `surv_no_diff_ge_32_le_215`: `r₂ - r₁ < 32` (`d ≥ 32` impossible) for `2 ≤ K ≤ 215`.
     * `surv_no_diff_ge_36_le_241`: `r₂ - r₁ < 36` (`d ≥ 36` impossible) for `2 ≤ K ≤ 241`.
     * `surv_no_diff_ge_40_le_267`: `r₂ - r₁ < 40` (`d ≥ 40` impossible) for `2 ≤ K ≤ 267`.
     * `surv_no_diff_ge_44_le_293`: `r₂ - r₁ < 44` (`d ≥ 44` impossible) for `2 ≤ K ≤ 293`.
     * `surv_no_diff_ge_48_le_300`: `r₂ - r₁ < 48` (`d ≥ 48` impossible) for `2 ≤ K ≤ 300`.
     Plus `triple_century_crossing_thresholds` at `K = 216 (o=137)`, `242 (o=154)`, `268 (o=170)`,
     and `294 (o=186)`.
   - Certifies (`IsCoeffSurv` + non-dropping `≤ K` + `compOddCount` + `2^K * q` lift) the new
     `{28, 32, 36}` witnesses `witness_d28_s206` (`K = 206, o = 131`), `witness_d32_s228`
     (`K = 228, o = 145`), and `witness_d36_s249` (`K = 249, o = 158`, first `< 7.0` ratio
     `249 < 7 * 36`), unified with `{4, 8, 12, 16, 20, 24}` into `four_z_witness_nonet`.

4. **§4 Master Capstone**: `universal_prime_frobenius_trace_and_triple_century_ladder_master`.
-/

@[expose] public section

namespace UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open SyracusePrimeModulusSpectralGapAndSingularity
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction

/-!
## §1. Universal All-Primes Symbolic Frobenius Trace Identity (`∀ p ≥ 5` prime!)
-/

section UniversalPrimeFrobeniusTrace

private theorem prime_ge5_coprime23 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime 2 p ∧ Nat.Coprime 3 p ∧ Nat.Coprime p 6 := by
  have hc2 : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun hd => by
      rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
  have hc3 : Nat.Coprime 3 p :=
    (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun hd => by
      rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  have hc6 : Nat.Coprime p 6 := by
    rw [show (6 : ℕ) = 2 * 3 by decide]
    exact (hc2.symm).mul_right hc3.symm
  exact ⟨hc2, hc3, hc6⟩

private theorem syrOrder_pos_of_prime {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : 0 < syrOrder p := by
  have hp : p.Prime := Fact.out
  have hc2 : Nat.Coprime 2 p := (prime_ge5_coprime23 hp hp5).1
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  rcases hu2 with ⟨u, hu⟩
  have hfin : IsOfFinOrder (2 : ZMod p) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf u, orderOf_pos u, ?_⟩
    rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  exact orderOf_pos_iff.mpr hfin

private theorem sum_range_four_pow_mul_three (L : ℕ) :
    (∑ k ∈ Finset.range L, (4 : ℝ) ^ k) * 3 = (4 : ℝ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring

private theorem sum_Icc_two_pow_sub_sq (L : ℕ) (hL : 0 < L) :
    (∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) ^ 2) / (((2 ^ L - 1 : ℕ) : ℝ) ^ 2) =
      ((2 : ℝ) ^ L + 1) / (3 * ((2 : ℝ) ^ L - 1)) := by
  have hsum_pow :
      (∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) ^ 2) =
        ∑ k ∈ Finset.range L, (4 : ℝ) ^ k := by
    refine Finset.sum_bij (fun v _ => L - v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_Icc] at hv
      exact Finset.mem_range.mpr (by omega)
    · intro v₁ hv₁ v₂ hv₂ h
      simp only [Finset.mem_Icc] at hv₁ hv₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨L - k, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro v _
      push_cast
      rw [pow_right_comm]
      norm_num
  have h2L_ge1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    have : (1 : ℕ) < 2 ^ L := Nat.one_lt_pow hL.ne' (by decide)
    exact_mod_cast this
  have hcast_den : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
    rw [Nat.cast_sub h2L_ge1]; push_cast; rfl
  have hsub_ne : (2 : ℝ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  have hgeom := sum_range_four_pow_mul_three L
  have h4pow : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 L, pow_mul]
  rw [hsum_pow, hcast_den]
  have hmul3 : 3 * ∑ k ∈ Finset.range L, (4 : ℝ) ^ k = ((2 : ℝ) ^ L - 1) * ((2 : ℝ) ^ L + 1) := by
    linarith [hgeom, h4pow]
  field_simp [hsub_ne]
  linarith

private theorem syrModMatR_injOn_Icc {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (x : ZMod p) (hx : ((3 : ℕ) : ZMod p) * x + 1 ≠ 0) :
    ∀ v₁ ∈ Finset.Icc 1 (syrOrder p), ∀ v₂ ∈ Finset.Icc 1 (syrOrder p),
      (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v₁ =
        (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v₂ → v₁ = v₂ := by
  have hc2 : Nat.Coprime 2 p := (prime_ge5_coprime23 Fact.out hp5).1
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
  have hstep : ∀ v₁ v₂ : ℕ, 1 ≤ v₁ → v₂ ≤ syrOrder p → v₁ ≤ v₂ →
      (2 : ZMod p)⁻¹ ^ v₁ = (2 : ZMod p)⁻¹ ^ v₂ → v₁ = v₂ := by
    intro v₁ v₂ hv1 hvL hvle heq
    have hmul := congrArg (· * (2 : ZMod p) ^ v₂) heq
    have hR : (2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p) ^ v₂ = 1 := by
      rw [← mul_pow, h2i, one_pow]
    have hL : (2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p) ^ v₂ = (2 : ZMod p) ^ (v₂ - v₁) := by
      calc (2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p) ^ v₂
          = (2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p) ^ (v₁ + (v₂ - v₁)) := by
              rw [show v₁ + (v₂ - v₁) = v₂ by omega]
        _ = ((2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p) ^ v₁) * (2 : ZMod p) ^ (v₂ - v₁) := by
              rw [pow_add]; ring
        _ = (2 : ZMod p) ^ (v₂ - v₁) := by rw [← mul_pow, h2i, one_pow, one_mul]
    rw [hL, hR] at hmul
    have hdvd : syrOrder p ∣ (v₂ - v₁) := orderOf_dvd_of_pow_eq_one hmul
    have hlt : v₂ - v₁ < syrOrder p := by omega
    have hz : v₂ - v₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  intro v₁ hv₁ v₂ hv₂ heq
  simp only [Finset.mem_Icc] at hv₁ hv₂
  have heq' : (2 : ZMod p)⁻¹ ^ v₁ = (2 : ZMod p)⁻¹ ^ v₂ := mul_left_cancel₀ hx heq
  rcases le_total v₁ v₂ with hle | hle
  · exact hstep v₁ v₂ hv₁.1 hv₂.2 hle heq'
  · exact (hstep v₂ v₁ hv₂.1 hv₁.2 hle heq'.symm).symm

private theorem sum_col_sq_of_injOn {p : ℕ} [NeZero p] (s : Finset ℕ)
    (f : ℕ → ZMod p) (w : ℕ → ℝ)
    (hinj : ∀ v₁ ∈ s, ∀ v₂ ∈ s, f v₁ = f v₂ → v₁ = v₂) :
    ∑ y : ZMod p, (∑ v ∈ s, if f v = y then w v else 0) ^ 2 = ∑ v ∈ s, (w v) ^ 2 := by
  have hsq : ∀ y : ZMod p,
      (∑ v ∈ s, if f v = y then w v else 0) ^ 2 =
        ∑ v ∈ s, ∑ u ∈ s, (if f v = y then w v else 0) * (if f u = y then w u else 0) :=
    fun y => by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
  simp_rw [hsq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm]
  have hinner :
      (∑ u ∈ s, ∑ y : ZMod p, (if f v = y then w v else 0) * (if f u = y then w u else 0)) =
        ∑ u ∈ s, if v = u then w v * w u else 0 := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hterm :
        (fun y : ZMod p => (if f v = y then w v else 0) * (if f u = y then w u else 0)) =
          fun y : ZMod p => if y = f v then (if f u = f v then w v * w u else 0) else 0 := by
      funext y
      by_cases hvy : y = f v
      · subst hvy; simp
      · simp [hvy, Ne.symm hvy]
    rw [hterm, Finset.sum_ite_eq' Finset.univ (f v) _]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases hvu : v = u
    · subst hvu; simp
    · have hne : f u ≠ f v := fun h => hvu (hinj u hu v hv h).symm
      simp [hvu, hne]
  rw [hinner, Finset.sum_ite_eq s v (fun u => w v * w u)]
  simp only [hv, ↓reduceIte, sq]

private theorem syrModMatR_nonabsorb_row_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (x : ZMod p) (hx : ((3 : ℕ) : ZMod p) * x + 1 ≠ 0) :
    ∑ y : ZMod p, (syrModMatR p 3 (syrOrder p) x y) ^ 2 =
      ((2 : ℝ) ^ syrOrder p + 1) / (3 * ((2 : ℝ) ^ syrOrder p - 1)) := by
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  unfold syrModMatR
  simp only [Matrix.of_apply]
  rw [sum_col_sq_of_injOn (Finset.Icc 1 (syrOrder p))
    (fun v => (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v)
    (fun v => ((2 ^ (syrOrder p - v) : ℕ) : ℝ) / ((2 ^ syrOrder p - 1 : ℕ) : ℝ))
    (syrModMatR_injOn_Icc hp5 x hx)]
  simp_rw [div_pow, ← Finset.sum_div]
  exact sum_Icc_two_pow_sub_sq (syrOrder p) hL

private theorem syrModMatR_absorb_row_sq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let x₀ : ZMod p := -((3 : ℕ) : ZMod p)⁻¹
    ((3 : ℕ) : ZMod p) * x₀ + 1 = 0 ∧
      (∀ x : ZMod p, ((3 : ℕ) : ZMod p) * x + 1 = 0 → x = x₀) ∧
      ∑ y : ZMod p, (syrModMatR p 3 (syrOrder p) x₀ y) ^ 2 = 1 := by
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have ⟨hc2, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have hu3 : IsUnit ((3 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 3 p).mpr hc3
  have h3m : ((3 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu3
  have h3i : ((3 : ℕ) : ZMod p)⁻¹ * ((3 : ℕ) : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu3
  intro x₀
  have hx₀ : ((3 : ℕ) : ZMod p) * x₀ + 1 = 0 := by
    dsimp only [x₀]
    rw [mul_neg, h3m]
    ring
  have huniq : ∀ x : ZMod p, ((3 : ℕ) : ZMod p) * x + 1 = 0 → x = x₀ := by
    intro x hx
    have hmul : ((3 : ℕ) : ZMod p) * x = ((3 : ℕ) : ZMod p) * x₀ :=
      add_right_cancel (hx.trans hx₀.symm)
    have hinv := congrArg (((3 : ℕ) : ZMod p)⁻¹ * ·) hmul
    rw [← mul_assoc, ← mul_assoc, h3i, one_mul, one_mul] at hinv
    exact hinv
  have hoff0 : ∀ y : ZMod p, y ≠ 0 → syrModMatR p 3 (syrOrder p) x₀ y = 0 := by
    intro y hy
    unfold syrModMatR
    simp only [Matrix.of_apply, hx₀, zero_mul, eq_comm, hy, ↓reduceIte, Finset.sum_const_zero]
  have hrow1 : syrModMatR p 3 (syrOrder p) x₀ 0 = 1 := by
    have hds := (syrModMatR_doublyStochastic hp5 hL hc3 hc2).1.1 x₀
    have hsum0 : ∑ y : ZMod p, syrModMatR p 3 (syrOrder p) x₀ y =
        syrModMatR p 3 (syrOrder p) x₀ 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hrest : ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          syrModMatR p 3 (syrOrder p) x₀ y = 0 :=
        Finset.sum_eq_zero fun y hy => hoff0 y (Finset.ne_of_mem_erase hy)
      rw [hrest, add_zero]
    linarith
  have hsq : ∑ y : ZMod p, (syrModMatR p 3 (syrOrder p) x₀ y) ^ 2 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have hrest : ∑ y ∈ Finset.univ.erase (0 : ZMod p),
        (syrModMatR p 3 (syrOrder p) x₀ y) ^ 2 = 0 :=
      Finset.sum_eq_zero fun y hy => by rw [hoff0 y (Finset.ne_of_mem_erase hy), sq, mul_zero]
    rw [hrest, add_zero, hrow1, one_pow]
  exact ⟨hx₀, huniq, hsq⟩

/-- **All-Primes (`∀ p ≥ 5`) Exact Frobenius Identity for `P_p = syrModMatR p 3 (syrOrder p)`**:
`Tr(P_p^T P_p) = 1 + ((p - 1 : ℝ) / 3) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1))`. -/
theorem universal_prime_modMat_gram_trace {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (gramMat (syrModMatR p 3 (syrOrder p))).trace =
      1 + ((p - 1 : ℝ) / 3) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) := by
  set x₀ : ZMod p := -((3 : ℕ) : ZMod p)⁻¹
  have ⟨_, huniq, habs⟩ := syrModMatR_absorb_row_sq (p := p) hp5
  have htrace :
      (gramMat (syrModMatR p 3 (syrOrder p))).trace =
        ∑ x : ZMod p, ∑ y : ZMod p, (syrModMatR p 3 (syrOrder p) x y) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    exact Finset.sum_comm
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun x : ZMod p => ∑ y : ZMod p, (syrModMatR p 3 (syrOrder p) x y) ^ 2)
    (Finset.mem_univ x₀)
  have hconst :
      ∑ x ∈ Finset.univ.erase x₀, ∑ y : ZMod p, (syrModMatR p 3 (syrOrder p) x y) ^ 2 =
        (((Finset.univ.erase x₀).card : ℕ) : ℝ) *
          (((2 : ℝ) ^ syrOrder p + 1) / (3 * ((2 : ℝ) ^ syrOrder p - 1))) := by
    calc ∑ x ∈ Finset.univ.erase x₀, ∑ y : ZMod p, (syrModMatR p 3 (syrOrder p) x y) ^ 2
        = ∑ _x ∈ Finset.univ.erase x₀,
            (((2 : ℝ) ^ syrOrder p + 1) / (3 * ((2 : ℝ) ^ syrOrder p - 1))) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : ((3 : ℕ) : ZMod p) * x + 1 ≠ 0 := fun h =>
            Finset.ne_of_mem_erase hx (huniq x h)
          exact syrModMatR_nonabsorb_row_sq hp5 x hne
      _ = (((Finset.univ.erase x₀).card : ℕ) : ℝ) *
            (((2 : ℝ) ^ syrOrder p + 1) / (3 * ((2 : ℝ) ^ syrOrder p - 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.erase x₀).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, ZMod.card p]
  have hcast_p1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ syrOrder p := by
    have : (1 : ℕ) < 2 ^ syrOrder p := Nat.one_lt_pow hL.ne' (by decide)
    exact_mod_cast this
  have hden : (2 : ℝ) ^ syrOrder p - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  rw [htrace, ← hsplit, habs, hconst, hcard, hcast_p1]
  field_simp [hden]

/-- **Universal All-Primes (`∀ p ≥ 5`) Symbolic Frobenius Trace Identity (`[GV1]`)**:
For EVERY prime `p ≥ 5` (`L = syrOrder p = orderOf (2 : ZMod p)`), centering removes the
unique absorbing state `3x + 1 = 0` (`+1`) identically, yielding the exact closed formula:
`Tr(C_p^T * C_p) = ((p - 1 : ℝ) / 3) * (((2 : ℝ)^L + 1) / ((2 : ℝ)^L - 1))`. -/
theorem universal_prime_frobenius_trace {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (gramMat (syrCenteredR p 3 (syrOrder p))).trace =
      ((p - 1 : ℝ) / 3) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) := by
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have ⟨hc2, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have hcol := (syrModMatR_doublyStochastic hp5 hL hc3 hc2).1.2
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcent_trace :
      (gramMat (syrCenteredR p 3 (syrOrder p))).trace =
        (gramMat (syrModMatR p 3 (syrOrder p))).trace - 1 := by
    have h1 :
        (gramMat (syrCenteredR p 3 (syrOrder p))).trace =
          ∑ y : ZMod p, ∑ x : ZMod p, (syrModMatR p 3 (syrOrder p) x y - 1 / (p : ℝ)) ^ 2 := by
      unfold gramMat syrCenteredR Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, mul_one, ← sq]
    have h2 :
        (gramMat (syrModMatR p 3 (syrOrder p))).trace =
          ∑ y : ZMod p, ∑ x : ZMod p, (syrModMatR p 3 (syrOrder p) x y) ^ 2 := by
      unfold gramMat Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    have hcol_sq : ∀ y : ZMod p,
        ∑ x : ZMod p, (syrModMatR p 3 (syrOrder p) x y - 1 / (p : ℝ)) ^ 2 =
          (∑ x : ZMod p, (syrModMatR p 3 (syrOrder p) x y) ^ 2) - 1 / (p : ℝ) := by
      intro y
      have hxy : ∀ x : ZMod p,
          (syrModMatR p 3 (syrOrder p) x y - 1 / (p : ℝ)) ^ 2 =
            (syrModMatR p 3 (syrOrder p) x y) ^ 2 -
              (2 / (p : ℝ)) * syrModMatR p 3 (syrOrder p) x y + (1 / (p : ℝ)) ^ 2 :=
        fun x => by ring
      have hexp :
          (∑ x : ZMod p, (syrModMatR p 3 (syrOrder p) x y - 1 / (p : ℝ)) ^ 2) =
            (∑ x : ZMod p, (syrModMatR p 3 (syrOrder p) x y) ^ 2) -
              (2 / (p : ℝ)) * ∑ x : ZMod p, syrModMatR p 3 (syrOrder p) x y +
              ∑ _x : ZMod p, (1 / (p : ℝ)) ^ 2 := by
        simp_rw [hxy, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hexp, hcol y, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
      field_simp [hp0]
      ring
    rw [h1, h2]
    simp_rw [hcol_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p,
      nsmul_eq_mul, mul_one_div, div_self hp0]
  rw [hcent_trace, universal_prime_modMat_gram_trace hp5]
  ring

/-- **Universal `k_min(p) ≥ 2` Theorem (`∀ p ≥ 5` prime!)**:
For EVERY prime `p ≥ 5`:
1. `(p - 1 : ℝ) / 3 < Tr(C_p^T C_p)`, and
2. `1 < Tr(C_p^T C_p)` (so `k = 1` Frobenius norm NEVER contracts below `1` for any prime `p ≥ 5`). -/
theorem universal_prime_frobenius_trace_gt_one {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ((p - 1 : ℝ) / 3 < (gramMat (syrCenteredR p 3 (syrOrder p))).trace) ∧
      (1 < (gramMat (syrCenteredR p 3 (syrOrder p))).trace) := by
  rw [universal_prime_frobenius_trace hp5]
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ syrOrder p := by
    have : (1 : ℕ) < 2 ^ syrOrder p := Nat.one_lt_pow hL.ne' (by decide)
    exact_mod_cast this
  have hden_pos : 0 < (2 : ℝ) ^ syrOrder p - 1 := sub_pos.mpr h2L_gt1
  have hratio_gt1 : 1 < ((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1) := by
    rw [one_lt_div hden_pos]
    linarith
  have hp_ge5 : (5 : ℝ) ≤ p := by exact_mod_cast hp5
  have hp_pos : (0 : ℝ) < ((p : ℝ) - 1) / 3 := by linarith
  have hlt1 : (p - 1 : ℝ) / 3 < ((p - 1 : ℝ) / 3) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) :=
    lt_mul_of_one_lt_right hp_pos hratio_gt1
  have hgt1 : (1 : ℝ) < ((p - 1 : ℝ) / 3) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) := by
    have h43 : (4 : ℝ) / 3 ≤ (p - 1 : ℝ) / 3 := by linarith
    linarith
  exact ⟨hlt1, hgt1⟩

end UniversalPrimeFrobeniusTrace

/-!
## §2. Complete `k_min ≤ 3` Prime Tier: `ZMod 19`, `ZMod 23`, & `ZMod 29` Contraction (`[GT2] + [GU2]`)
-/

section CompleteKMin3PrimeTier

private def syrEntryLoop (p inv2 target cur w : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 =>
      let cur' := (cur * inv2) % p
      (if cur' == target then w else 0) + syrEntryLoop p inv2 target cur' (w / 2) rem

private def syrEntryNat (p L inv2 x y : ℕ) : ℕ :=
  syrEntryLoop p inv2 y ((3 * x + 1) % p) (2 ^ (L - 1)) L

private def centMatList (p L inv2 : ℕ) : List (List ℤ) :=
  (List.range p).map fun x =>
    (List.range p).map fun y =>
      (p : ℤ) * (syrEntryNat p L inv2 x y : ℤ) - ((2 ^ L - 1 : ℕ) : ℤ)

private def dotList : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

private def rowTotalSqList : List ℤ → ℤ
  | [] => 0
  | a :: as => a * a + rowTotalSqList as

private def colList (j : ℕ) (M : List (List ℤ)) : List ℤ :=
  M.map fun row => row.getD j 0

private def transList (p : ℕ) (M : List (List ℤ)) : List (List ℤ) :=
  (List.range p).map fun j => colList j M

private def checkLen (p : ℕ) (M : List (List ℤ)) : Bool :=
  (M.length == p) && M.all (fun row => row.length == p)

private def checkTrans (p : ℕ) (M MT : List (List ℤ)) : Bool :=
  (List.range p).all fun j => MT.getD j [] == colList j M

private def checkRowMul (p : ℕ) (rowA : List ℤ) (BT : List (List ℤ)) (rowC : List ℤ) : Bool :=
  rowC == (List.range p).map fun j => dotList rowA (BT.getD j [])

private def checkMatMul (p : ℕ) (A BT C : List (List ℤ)) : Bool :=
  (List.range p).all fun i => checkRowMul p (A.getD i []) BT (C.getD i [])

private def checkRowTotalsSq (p : ℕ) (A : List (List ℤ)) (rs : List ℤ) : Bool :=
  (List.range p).all fun i => rowTotalSqList (A.getD i []) == rs.getD i 0

private def MatMatchesList {p : ℕ} [NeZero p] (A : Matrix (ZMod p) (ZMod p) ℝ)
    (M : List (List ℤ)) (D : ℝ) : Prop :=
  ∀ x y : Fin p, A (x.val : ZMod p) (y.val : ZMod p) = ((M.getD x.val []).getD y.val 0 : ℝ) / D

private theorem getD_map_nat {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem getD_eq_of_length {p : ℕ} {l : List ℤ} (hl : l.length = p) {k : ℕ} (hk : k < p) :
    l.getD k 0 = l[k]'(hl ▸ hk) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hk)]

private theorem checkLen_spec {p : ℕ} {M : List (List ℤ)} (hM : checkLen p M = true) :
    M.length = p ∧ ∀ i : Fin p, (M.getD i.val []).length = p := by
  dsimp only [checkLen] at hM
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hM
  refine ⟨hM.1, fun i => ?_⟩
  have hi : i.val < M.length := hM.1 ▸ i.isLt
  have hmem := hM.2 (M[i.val]) (List.getElem_mem hi)
  simp only [beq_iff_eq] at hmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hmem

private theorem syrEntryLoop_eq {p : ℕ} [NeZero p] (inv2 : ℕ)
    (hinv2 : (2 : ZMod p)⁻¹ = (inv2 : ZMod p))
    (z₀ : ZMod p) (cur₀ target₀ k : ℕ) (hcur : (cur₀ : ZMod p) = z₀) (hk : 1 ≤ k) :
    (syrEntryLoop p inv2 (target₀ % p) (cur₀ % p) (2 ^ (k - 1)) k : ℝ) =
      ∑ v ∈ Finset.Icc 1 k,
        if z₀ * (2 : ZMod p)⁻¹ ^ v = (target₀ : ZMod p) then ((2 ^ (k - v) : ℕ) : ℝ) else 0 := by
  induction k generalizing z₀ cur₀ with
  | zero => omega
  | succ k ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert 1 (Finset.Icc 2 (k + 1)) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (1 : ℕ) ∉ Finset.Icc 2 (k + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot]
      dsimp only [syrEntryLoop]
      have hcur' : (((cur₀ % p * inv2) % p : ℕ) : ZMod p) = z₀ * (2 : ZMod p)⁻¹ := by
        push_cast [ZMod.natCast_mod]
        rw [hcur, hinv2]
      have ht_eq : ((cur₀ % p * inv2) % p == target₀ % p) = true ↔
          z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p) := by
        rw [pow_one, ← hcur', beq_iff_eq]
        constructor
        · intro he
          have h1 : (((cur₀ % p * inv2) % p : ℕ) : ZMod p) = ((target₀ % p : ℕ) : ZMod p) :=
            congrArg (fun n : ℕ => (n : ZMod p)) he
          simpa [ZMod.natCast_mod] using h1
        · intro hz
          have h1 := congrArg ZMod.val hz
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod] at h1
          exact h1
      have hterm1 :
          ((if ((cur₀ % p * inv2) % p == target₀ % p) then 2 ^ (k + 1 - 1) else 0 : ℕ) : ℝ) =
            if z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p) then ((2 ^ (k + 1 - 1) : ℕ) : ℝ) else 0 := by
        by_cases hc : z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p)
        · have hb := ht_eq.mpr hc
          simp only [hc, hb, ↓reduceIte]
        · have hb : ((cur₀ % p * inv2) % p == target₀ % p) = false :=
            Bool.eq_false_iff.mpr fun h => hc (ht_eq.mp h)
          simp only [hc, hb, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]
      cases k with
      | zero =>
          simp only [syrEntryLoop, add_zero]
          have hIccEmpty : Finset.Icc 2 1 = ∅ := by decide
          rw [hIccEmpty, Finset.sum_empty, add_zero]
          exact hterm1
      | succ k' =>
          have hdiv2 : 2 ^ (k' + 1 + 1 - 1) / 2 = 2 ^ (k' + 1 - 1) := by
            rw [show k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 by omega, pow_succ]
            omega
          have hk1 : 1 ≤ k' + 1 := by omega
          have hrec := ih (z₀ * (2 : ZMod p)⁻¹) ((cur₀ % p * inv2) % p) hcur' hk1
          have htail :
              ∑ v ∈ Finset.Icc 2 (k' + 2),
                (if z₀ * (2 : ZMod p)⁻¹ ^ v = (target₀ : ZMod p) then
                  ((2 ^ (k' + 2 - v) : ℕ) : ℝ) else 0) =
              ∑ v ∈ Finset.Icc 1 (k' + 1),
                (if (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ v = (target₀ : ZMod p) then
                  ((2 ^ (k' + 1 - v) : ℕ) : ℝ) else 0) := by
            refine Finset.sum_bij (fun v _ => v - 1) ?_ ?_ ?_ ?_
            · intro v hv
              simp only [Finset.mem_Icc] at hv ⊢; omega
            · intro v₁ hv₁ v₂ hv₂ h
              simp only [Finset.mem_Icc] at hv₁ hv₂; omega
            · intro v hv
              simp only [Finset.mem_Icc] at hv
              refine ⟨v + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro v hv
              simp only [Finset.mem_Icc] at hv
              have hv1 : v = (v - 1) + 1 := by omega
              have hpowv : z₀ * (2 : ZMod p)⁻¹ ^ v = (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ (v - 1) := by
                conv_lhs => rw [hv1, pow_succ']
                ring
              rw [hpowv, show k' + 2 - v = k' + 1 - (v - 1) by omega]
          rw [Nat.cast_add, hterm1, hdiv2]
          have hmod_idem : ((cur₀ % p * inv2) % p) % p = (cur₀ % p * inv2) % p :=
            Nat.mod_mod _ _
          rw [hmod_idem] at hrec
          rw [hrec, ← htail, show k' + 1 + 1 = k' + 2 by omega]

private theorem centMatList_matches {p L inv2 : ℕ} [Fact p.Prime] (_hp_gt : 1 < p) (hL : 1 ≤ L)
    (h2L : 1 < 2 ^ L) (hinv2 : (2 * inv2) % p = 1) :
    MatMatchesList (syrCenteredR p 3 L) (centMatList p L inv2) ((p * (2 ^ L - 1) : ℕ) : ℝ) := by
  have hinv_z : (2 : ZMod p)⁻¹ = (inv2 : ZMod p) := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : ((2 * inv2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (2 * inv2) p, hinv2]
    simpa using hmul
  intro x y
  unfold centMatList syrEntryNat
  rw [getD_map_nat _ p x.val _ x.isLt, getD_map_nat _ p y.val _ y.isLt]
  have hy_mod : y.val % p = y.val := Nat.mod_eq_of_lt y.isLt
  have hsum := syrEntryLoop_eq (p := p) inv2 hinv_z (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1)
    (3 * x.val + 1) y.val L (by push_cast; rfl) hL
  rw [hy_mod] at hsum
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hden0 : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by
    have hsub : 0 < 2 ^ L - 1 := Nat.sub_pos_of_lt h2L
    exact Nat.cast_ne_zero.mpr hsub.ne'
  dsimp only [syrCenteredR, syrModMatR, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul]
  rw [mul_one]
  have hterm :
      (∑ v ∈ Finset.Icc 1 L,
        if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
          ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
      (∑ v ∈ Finset.Icc 1 L,
        if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
          ((2 ^ (L - v) : ℕ) : ℝ) else 0) / ((2 ^ L - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  rw [hterm, ← hsum]
  push_cast
  field_simp [hp0, hden0]

private theorem dotList_eq_sum {p : ℕ} {a b : List ℤ} (ha : a.length = p) (hb : b.length = p) :
    dotList a b = ∑ k : Fin p, a.getD k.val 0 * b.getD k.val 0 := by
  induction p generalizing a b with
  | zero =>
      have ha0 : a = [] := List.length_eq_zero_iff.mp ha
      have hb0 : b = [] := List.length_eq_zero_iff.mp hb
      subst ha0; subst hb0
      simp [dotList]
  | succ p ih =>
      cases a with
      | nil => simp at ha
      | cons a₀ as =>
          cases b with
          | nil => simp at hb
          | cons b₀ bs =>
              simp only [List.length_cons, Nat.succ.injEq] at ha hb
              rw [Fin.sum_univ_succ]
              dsimp only [dotList]
              have htail := ih ha hb
              simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ] at htail ⊢
              rw [htail]

private theorem rowTotalSqList_eq_sum {p : ℕ} {a : List ℤ} (ha : a.length = p) :
    rowTotalSqList a = ∑ k : Fin p, (a.getD k.val 0) ^ 2 := by
  induction p generalizing a with
  | zero =>
      have ha0 : a = [] := List.length_eq_zero_iff.mp ha
      subst ha0; simp [rowTotalSqList]
  | succ p ih =>
      cases a with
      | nil => simp at ha
      | cons a₀ as =>
          simp only [List.length_cons, Nat.succ.injEq] at ha
          rw [Fin.sum_univ_succ]
          dsimp only [rowTotalSqList]
          have htail := ih ha
          simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ] at htail ⊢
          rw [sq, htail]

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun := fun x => (x.val : ZMod p)
  invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
  left_inv := fun x => Fin.ext (ZMod.val_cast_of_lt x.isLt)
  right_inv := fun z => ZMod.natCast_zmod_val z

private theorem matMul_matches_of_check {p : ℕ} [NeZero p]
    {A B : Matrix (ZMod p) (ZMod p) ℝ} {LA LB LBT LC : List (List ℤ)} {DA DB : ℝ}
    (hA : MatMatchesList A LA DA) (hB : MatMatchesList B LB DB)
    (_hDA : DA ≠ 0) (_hDB : DB ≠ 0)
    (hLenA : checkLen p LA = true) (hLenB : checkLen p LB = true)
    (hT : checkTrans p LB LBT = true) (hMul : checkMatMul p LA LBT LC = true) :
    MatMatchesList (A * B) LC (DA * DB) := by
  have ⟨_, hLenA_row⟩ := checkLen_spec hLenA
  have ⟨_, hLenB_row⟩ := checkLen_spec hLenB
  dsimp only [checkTrans] at hT
  rw [List.all_eq_true] at hT
  have hBT_eq : ∀ j : Fin p, LBT.getD j.val [] = colList j.val LB := fun j => by
    have hj := hT j.val (List.mem_range.mpr j.isLt)
    simpa [beq_iff_eq] using hj
  dsimp only [checkMatMul] at hMul
  rw [List.all_eq_true] at hMul
  intro x y
  have hrow := hMul x.val (List.mem_range.mpr x.isLt)
  dsimp only [checkRowMul] at hrow
  simp only [beq_iff_eq] at hrow
  have hy : (LC.getD x.val []).getD y.val 0 = dotList (LA.getD x.val []) (LBT.getD y.val []) := by
    rw [hrow, getD_map_nat _ p y.val _ y.isLt]
  have hBT_len : (LBT.getD y.val []).length = p := by
    rw [hBT_eq y]
    unfold colList
    rw [List.length_map]
    exact (checkLen_spec hLenB).1
  have hBT_entry : ∀ k : Fin p, (LBT.getD y.val []).getD k.val 0 = (LB.getD k.val []).getD y.val 0 := by
    intro k
    rw [hBT_eq y]
    unfold colList
    have hk_len : k.val < LB.length := (checkLen_spec hLenB).1 ▸ k.isLt
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk_len]
  have hdot : (LC.getD x.val []).getD y.val 0 =
      ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 := by
    rw [hy, dotList_eq_sum (hLenA_row x) hBT_len]
    refine Finset.sum_congr rfl fun k _ => by rw [hBT_entry k]
  rw [Matrix.mul_apply]
  have hsum_zmod :
      ∑ k : ZMod p, A (x.val : ZMod p) k * B k (y.val : ZMod p) =
        ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * B (k.val : ZMod p) (y.val : ZMod p) :=
    (Fintype.sum_equiv (finEquivZMod p)
      (fun k => A (x.val : ZMod p) (k.val : ZMod p) * B (k.val : ZMod p) (y.val : ZMod p))
      (fun k => A (x.val : ZMod p) k * B k (y.val : ZMod p))
      fun _ => rfl).symm
  rw [hsum_zmod]
  simp_rw [hA x _, hB _ y, div_mul_div_comm, ← Finset.sum_div]
  rw [hdot]
  push_cast
  rfl

private theorem trace_gramMat_of_matMatchesList {p : ℕ} [NeZero p]
    {A : Matrix (ZMod p) (ZMod p) ℝ} {LA : List (List ℤ)} {rs : List ℤ} {tot : ℤ} {D : ℝ}
    (hA : MatMatchesList A LA D) (_hD : D ≠ 0) (hLen : checkLen p LA = true)
    (hRS : checkRowTotalsSq p LA rs = true) (hrs_len : rs.length = p)
    (hTot : rs.foldl (· + ·) 0 = tot) :
    (gramMat A).trace = (tot : ℝ) / D ^ 2 := by
  have ⟨_, hLen_row⟩ := checkLen_spec hLen
  dsimp only [checkRowTotalsSq] at hRS
  rw [List.all_eq_true] at hRS
  have htrace : (gramMat A).trace = ∑ x : Fin p, ∑ y : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hx :
        (∑ y : ZMod p, ∑ x : ZMod p, A x y * A x y) =
          ∑ y : Fin p, ∑ x : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
      refine (Fintype.sum_equiv (finEquivZMod p)
        (fun y => ∑ x : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2)
        (fun y => ∑ x : ZMod p, A x y * A x y) fun y => ?_).symm
      exact Fintype.sum_equiv (finEquivZMod p)
        (fun x => (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2)
        (fun x => A x (y.val : ZMod p) * A x (y.val : ZMod p))
        fun x => by simp [finEquivZMod, sq]
    rw [hx, Finset.sum_comm]
  rw [htrace]
  have hsq : ∀ x : Fin p,
      ∑ y : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 = (rs.getD x.val 0 : ℝ) / D ^ 2 := by
    intro x
    simp_rw [hA x _, div_pow, ← Finset.sum_div]
    have hx := hRS x.val (List.mem_range.mpr x.isLt)
    simp only [beq_iff_eq] at hx
    rw [← hx, rowTotalSqList_eq_sum (hLen_row x)]
    push_cast
    rfl
  simp_rw [hsq, ← Finset.sum_div]
  have hsum_rs : (∑ x : Fin p, rs.getD x.val 0) = tot := by
    rw [← hTot, ← List.sum_eq_foldl]
    have hcongr : (∑ x : Fin p, rs.getD x.val 0) = ∑ x : Fin rs.length, rs[x.val] :=
      Fintype.sum_equiv (finCongr hrs_len.symm) _ _ fun x => getD_eq_of_length hrs_len x.isLt
    rw [hcongr, Fin.sum_univ_getElem]
  congr 1
  exact_mod_cast hsum_rs

private theorem syr_prime_contraction_of_trace_le {p L k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hc3 : Nat.Coprime 3 p) (hc2 : Nat.Coprime 2 p) (hc6 : Nat.Coprime p 6)
    (hL : syrOrder p = L) (hL_pos : 0 < L)
    (r : ℝ) (hr_nonneg : 0 ≤ r) (hr_lt1 : r < 1)
    (htrace : (gramMat (syrCenteredR p 3 L ^ k)).trace ≤ r) :
    ∀ (μ : ZMod p → ℝ), (∀ x : ZMod p, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ ∧
        tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) ∧
        klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ) ∧
      Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
  intro μ hnn hsum1
  subst hL
  have hDS := (syrModMatR_doublyStochastic (p := p) (L := syrOrder p) hp5 hL_pos hc3 hc2).1
  have hPnonneg := (syrModMatR_doublyStochastic (p := p) (L := syrOrder p) hp5 hL_pos hc3 hc2).2
  have hadj := syrAdj_eq_vecMul_syrModMatR hc6 μ
  have hchi_nonneg : 0 ≤ chiSqDist p μ := by
    unfold chiSqDist
    positivity
  have hvec_nonneg : ∀ m : ℕ, ∀ y : ZMod p, 0 ≤ Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ m) y := by
    intro m
    induction m with
    | zero => simpa using hnn
    | succ m ih =>
        intro y
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (hPnonneg x y)
  have hchi : ∀ t : ℕ, chiSqDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ := by
    intro t
    have h1 := (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).2.2 t
    change chiSqDist p (Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ (k * t))) ≤
      (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace ^ t * chiSqDist p μ at h1
    rw [← hadj.2 (k * t)] at h1
    have hpow : (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace ^ t ≤ r ^ t := by
      have htnonneg : 0 ≤ (gramMat (syrCenteredR p 3 (syrOrder p) ^ k)).trace := by
        unfold gramMat Matrix.trace Matrix.diag
        refine Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun x _ => ?_
        simpa [Matrix.transpose_apply] using mul_self_nonneg ((syrCenteredR p 3 (syrOrder p) ^ k) x y)
      exact pow_le_pow_left₀ htnonneg htrace t
    exact h1.trans (mul_le_mul_of_nonneg_right hpow hchi_nonneg)
  have htv : ∀ t : ℕ, tvDist p (syrAdjIter p (k * t) μ) ≤ (1 / 2) * Real.sqrt (r ^ t * chiSqDist p μ) := by
    intro t
    exact (four_mul_tvDist_sq_le_chiSqDist (syrAdjIter p (k * t) μ)).2.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hchi t)) (by norm_num))
  have hkl : ∀ t : ℕ, klUnifDist p (syrAdjIter p (k * t) μ) ≤ r ^ t * chiSqDist p μ := by
    intro t
    have hstep_nn : ∀ x : ZMod p, 0 ≤ syrAdjIter p (k * t) μ x := by
      rw [hadj.2 (k * t)]; exact hvec_nonneg (k * t)
    have hstep_sum : ∑ x : ZMod p, syrAdjIter p (k * t) μ x = 1 := by
      rw [hadj.2 (k * t)]
      exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t)
    exact (klUnifDist_nonneg_and_le_chiSqDist _ hstep_nn hstep_sum).2.trans (hchi t)
  have hpow0 : Filter.Tendsto (fun t : ℕ => r ^ t * chiSqDist p μ) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt1).mul_const (chiSqDist p μ)
    simpa using h0
  have hchi0 : Filter.Tendsto (fun t => chiSqDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0 (fun t => ?_) hchi
    unfold chiSqDist; positivity
  have htv0 : Filter.Tendsto (fun t => tvDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun t : ℕ => (1 / 2 : ℝ) * Real.sqrt (r ^ t * chiSqDist p μ))
        Filter.atTop (nhds 0) := by
      have hs := (Filter.Tendsto.sqrt hpow0).const_mul (1 / 2 : ℝ)
      simpa using hs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun t => ?_) htv
    unfold tvDist; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hkl0 : Filter.Tendsto (fun t => klUnifDist p (syrAdjIter p (k * t) μ)) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow0 (fun t => ?_) hkl
    have hstep_nn : ∀ x : ZMod p, 0 ≤ syrAdjIter p (k * t) μ x := by
      rw [hadj.2 (k * t)]; exact hvec_nonneg (k * t)
    have hstep_sum : ∑ x : ZMod p, syrAdjIter p (k * t) μ x = 1 := by
      rw [hadj.2 (k * t)]
      exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t)
    exact (klUnifDist_nonneg_and_le_chiSqDist _ hstep_nn hstep_sum).1
  exact ⟨fun t => ⟨hchi t, htv t, hkl t⟩, hchi0, htv0, hkl0⟩

private def checkSyrOrder (p L : ℕ) : Bool :=
  (2 ^ L % p == 1) && ((List.range L).all fun m => m == 0 || ((2 ^ m) % p != 1))

private theorem syrOrder_eq_of_check {p L : ℕ} (hL : 0 < L) (hp1 : 1 < p)
    (hchk : checkSyrOrder p L = true) : syrOrder p = L := by
  have : NeZero p := ⟨by omega⟩
  dsimp only [checkSyrOrder] at hchk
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

private theorem syrOrder_19_chk : checkSyrOrder 19 18 = true := rfl
private theorem syrOrder_23_chk : checkSyrOrder 23 11 = true := rfl
private theorem syrOrder_29_chk : checkSyrOrder 29 28 = true := rfl

/-- Exact multiplicative orders `ord_p(2)` on `p ∈ {19, 23, 29}`: `syrOrder 19 = 18`,
`syrOrder 23 = 11`, and `syrOrder 29 = 28`. -/
theorem syrOrder_19_23_29 : syrOrder 19 = 18 ∧ syrOrder 23 = 11 ∧ syrOrder 29 = 28 :=
  ⟨syrOrder_eq_of_check (by decide) (by decide) syrOrder_19_chk,
   syrOrder_eq_of_check (by decide) (by decide) syrOrder_23_chk,
   syrOrder_eq_of_check (by decide) (by decide) syrOrder_29_chk⟩

private def c19Lit : List (List ℤ) :=
  [[-262143, -262124, -262105, -106495, -262067, 983041, 49153, -260927, -261991, -257279, 2228225, -184319, 360449, -261535, -259711, -223231, -261839, -242687, -252415], [-262143, 983041, 2228225, -223231, -262124, 49153, -184319, -261839, -262105, -260927, 360449, -242687, -106495, -261991, -261535, -252415, -262067, -257279, -259711], [-262143, -184319, -106495, -259711, 49153, -242687, -257279, -262124, 360449, -262067, -223231, -260927, -252415, 2228225, -262105, -261535, 983041, -261839, -261991], [-262143, -262105, -262067, 49153, -261991, 2228225, 360449, -259711, -261839, -252415, -262124, -106495, 983041, -260927, -257279, -184319, -261535, -223231, -242687], [-262143, -106495, 49153, -257279, 360449, -223231, -252415, -262105, 983041, -261991, -184319, -259711, -242687, -262124, -262067, -260927, 2228225, -261535, -261839], [-262143, 49153, 360449, -252415, 983041, -184319, -242687, -262067, 2228225, -261839, -106495, -257279, -223231, -262105, -261991, -259711, -262124, -260927, -261535], [4718574, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143, -262143], [-262143, -261535, -260927, -262124, -259711, -261991, -262105, -223231, -257279, -106495, -261839, 2228225, -262067, -242687, -184319, 983041, -252415, 360449, 49153], [-262143, -261839, -261535, 2228225, -260927, -262067, -262124, -242687, -259711, -184319, -261991, 983041, -262105, -252415, -223231, 360449, -257279, 49153, -106495], [-262143, -242687, -223231, -261535, -184319, -257279, -260927, 983041, -106495, -262124, -252415, -261839, -259711, 360449, 2228225, -261991, 49153, -262067, -262105], [-262143, -261991, -261839, 983041, -261535, -262105, 2228225, -252415, -260927, -223231, -262067, 360449, -262124, -257279, -242687, 49153, -259711, -106495, -184319], [-262143, -259711, -257279, -262067, -252415, -261535, -261991, -106495, -242687, 360449, -260927, -262105, -261839, -184319, 49153, -262124, -223231, 2228225, 983041], [-262143, -252415, -242687, -261839, -223231, -259711, -261535, 360449, -184319, 2228225, -257279, -261991, -260927, 49153, 983041, -262067, -106495, -262105, -262124], [-262143, 2228225, -262124, -184319, -262105, 360449, -106495, -261535, -262067, -259711, 983041, -223231, 49153, -261839, -260927, -242687, -261991, -252415, -257279], [-262143, -262067, -261991, 360449, -261839, -262124, 983041, -257279, -261535, -242687, -262105, 49153, 2228225, -259711, -252415, -106495, -260927, -184319, -223231], [-262143, 360449, 983041, -242687, 2228225, -106495, -223231, -261991, -262124, -261535, 49153, -252415, -184319, -262067, -261839, -257279, -262105, -259711, -260927], [-262143, -260927, -259711, -262105, -257279, -261839, -262067, -184319, -252415, 49153, -261535, -262124, -261991, -223231, -106495, 2228225, -242687, 983041, 360449], [-262143, -223231, -184319, -260927, -106495, -252415, -259711, 2228225, 49153, -262105, -242687, -261535, -257279, 983041, -262124, -261839, 360449, -261991, -262067], [-262143, -257279, -252415, -261991, -242687, -260927, -261839, 49153, -223231, 983041, -259711, -262067, -261535, -106495, 360449, -262105, -184319, -262124, 2228225]]

private def c19SqLit : List (List ℤ) :=
  [[244817182701, -884729752979, -466827685363, 1858793622605, 371910092182, -812808190835, 5022490272757, -823597160297, 1855670620991, 404555781013, -1095194924755, 279595038973, -1053177591811, -1064533994791, -438439054015, -512275459795, -1184907778415, -715158118259, -986182899907], [-918040776723, 543859428493, 2392621884533, -460037699899, -111005251331, -746375385323, 385395429487, -1184718511169, 1035197178893, -876402721931, -380900334019, -882091829231, -1024503602959, 4956719813078, -1088003133295, -1093686695635, 1825577175085, -1151220981107, -1222383986947], [-1281433889043, 5061999810901, -974158515523, 493039697174, -1030276254323, 292311432199, -809215067585, -1187557346579, -757920688051, -836655907151, 1878169857185, -406262882867, -506579698543, -858989401747, -1070968734595, 2244993068765, -307086109523, 472694762053, -416104132747], [1795294461933, -464556478411, 370490587837, -1178661775187, 2046452004959, -320145552385, -1053177591811, -389986639039, 5010944786641, 1920961998653, -885108287471, -1236104383987, -800789720714, -847634100539, 331877158549, -1269368102291, -1076268564043, -899894779603, -1054325023091], [-1257207681555, -974158515523, -642751568138, 1904120171071, -755081679361, -1210671597535, -1088008678255, -1072482872563, -210559814063, -379764821515, -1139909306027, 299324670893, -1257976579787, -413832844931, -842333924531, 5698741404109, 690730808501, 2202597205661, 449225623549], [-1208755266579, -648713486387, 8043856511, 5113711171427, -228729469679, -1117197236507, -870735794471, -1226924968403, 836088053429, -1004346825731, -977186791459, 1904214804694, -1211050132027, 284184746765, -1154246392147, 299324670893, 2590216883581, -491054609075, -896843214835], [-1305660096531, -1305565462908, -1305470829285, -530421456915, -1305281562039, 4896249020397, 244817182701, -1299603544659, -1304903027547, -1281433889043, 11098158137325, -918040776723, 1795294461933, -1302631820595, -1293546992787, -1111850436627, -1304145958563, -1208755266579, -1257207681555], [-1305470829285, -445819367617, 317116531345, -1217840105939, 1936864883285, -1090652597491, -1154246322835, 926155609805, -1022519253827, 644454972269, -875739732074, -1164845271283, -1004346687107, -186723967427, 57016757677, -1211026476419, -740135480107, 4943565830453, 2594191506577], [-1305565462908, -875645098451, -494082515347, -486511461619, 315980927869, 5003752769917, 320524069549, -183695691491, -1163332606195, -306376354643, -1090652597491, -847633364099, 1945951166645, -743163756043, -612208565683, -1064533626571, -1021383650351, 1915857696913, 692718119999], [-1299603544659, 287201216557, -1220892028819, 694515789533, -1233028791059, -905930630291, 1919453035981, -1215568890323, -1161154554571, -946146974306, -509229439987, 2795382404965, 5096113753517, -1163709663475, -1125856218607, 1520099793833, -1040875220099, 107976917635, -598746955825], [11098158137325, -1090652597491, -899871305939, -896085779075, -494839584331, 1849046336693, -492568013491, -744677894011, -1234496351363, -806018225587, -1198156347011, -1076646730315, 320145535057, -1024411926287, -958934331107, -1185096861551, -1163521873441, 305098800191, -306470988266], [-1304903027547, -991477946827, -1064915116931, -1052042033099, -836283241075, -1226925291859, -895328799619, 6070368380597, -367001019242, 289862785805, -1148569021679, -791231745007, -491054054579, 2394467245777, 1042578623869, -951541090817, 568629782111, -1128505960051, 1883871530173], [-1302631820595, -460777025011, -1166371232723, -304058015531, -1075534783891, -1093682259667, 309924745661, 1840340065037, -845788005743, -1125856218607, -883218560771, 745618223201, 1901283380365, 315792399229, 4986150959359, 107598383143, -398029018699, -598652322202, -952108892555], [-530421456915, 2005759633709, 5315665225981, 373471592989, -466827685363, -283995504067, 2052224748017, -1063871559430, 275099895853, -447523881823, 350049768589, -464580113803, -791799524363, -1184718511169, -870535437305, -884741570675, -1245094670227, -998296003651, -1139864946347], [4896249020397, -1173930139523, -1054313286259, -1100115868819, -803345010479, 277749671953, -897599917043, 525308283961, -1076268564043, 5146069955869, -1239795118027, -1190774878931, -489729004801, -389797371793, 1968657344645, -1245189211795, -846971665178, -500186014547, -806018225587], [-1111850436627, 6718985789, 1318719533617, -870735794471, 842144605301, -929112910975, -435906126034, -1245094670227, 2965723099645, -1090652874739, -649470555371, -1087819411009, -1116629434769, 1825577175085, -1196642347667, -1196645120147, 6461867656205, -1226926400851, -1263264972755], [-1305281562039, 401908257553, 1915666951733, -1130398649839, 5130937448125, -878673374387, -1003589618123, 2382732676525, -836283241075, -506384517395, -451875919489, -1024219713281, -704547415651, 544592841869, -130783667347, -1116487489930, -368420523587, -1211026476419, 292133992757], [-1293546992787, 1879683995153, -1136881030091, -406262882867, -1161911623555, -506295797674, -1057342948435, -1149703891603, -1019677288547, -683538682033, 287011949311, 5345947627229, -905930630291, -1033872334163, -994504755659, 3570621044581, -782146895539, 1133994611993, -85643475023], [-1304145958563, -871105457027, -1211789457139, -804480521539, -1142145025235, -1196642902163, -497110606451, 1042578623869, -978819221185, 1885196400895, -1088382776779, -279831669419, 299325779885, -107314528843, 3390722710646, -598936223071, -658034897711, -952108892555, 5073024622385]]

private def c19SqTLit : List (List ℤ) :=
  [[244817182701, -918040776723, -1281433889043, 1795294461933, -1257207681555, -1208755266579, -1305660096531, -1305470829285, -1305565462908, -1299603544659, 11098158137325, -1304903027547, -1302631820595, -530421456915, 4896249020397, -1111850436627, -1305281562039, -1293546992787, -1304145958563], [-884729752979, 543859428493, 5061999810901, -464556478411, -974158515523, -648713486387, -1305565462908, -445819367617, -875645098451, 287201216557, -1090652597491, -991477946827, -460777025011, 2005759633709, -1173930139523, 6718985789, 401908257553, 1879683995153, -871105457027], [-466827685363, 2392621884533, -974158515523, 370490587837, -642751568138, 8043856511, -1305470829285, 317116531345, -494082515347, -1220892028819, -899871305939, -1064915116931, -1166371232723, 5315665225981, -1054313286259, 1318719533617, 1915666951733, -1136881030091, -1211789457139], [1858793622605, -460037699899, 493039697174, -1178661775187, 1904120171071, 5113711171427, -530421456915, -1217840105939, -486511461619, 694515789533, -896085779075, -1052042033099, -304058015531, 373471592989, -1100115868819, -870735794471, -1130398649839, -406262882867, -804480521539], [371910092182, -111005251331, -1030276254323, 2046452004959, -755081679361, -228729469679, -1305281562039, 1936864883285, 315980927869, -1233028791059, -494839584331, -836283241075, -1075534783891, -466827685363, -803345010479, 842144605301, 5130937448125, -1161911623555, -1142145025235], [-812808190835, -746375385323, 292311432199, -320145552385, -1210671597535, -1117197236507, 4896249020397, -1090652597491, 5003752769917, -905930630291, 1849046336693, -1226925291859, -1093682259667, -283995504067, 277749671953, -929112910975, -878673374387, -506295797674, -1196642902163], [5022490272757, 385395429487, -809215067585, -1053177591811, -1088008678255, -870735794471, 244817182701, -1154246322835, 320524069549, 1919453035981, -492568013491, -895328799619, 309924745661, 2052224748017, -897599917043, -435906126034, -1003589618123, -1057342948435, -497110606451], [-823597160297, -1184718511169, -1187557346579, -389986639039, -1072482872563, -1226924968403, -1299603544659, 926155609805, -183695691491, -1215568890323, -744677894011, 6070368380597, 1840340065037, -1063871559430, 525308283961, -1245094670227, 2382732676525, -1149703891603, 1042578623869], [1855670620991, 1035197178893, -757920688051, 5010944786641, -210559814063, 836088053429, -1304903027547, -1022519253827, -1163332606195, -1161154554571, -1234496351363, -367001019242, -845788005743, 275099895853, -1076268564043, 2965723099645, -836283241075, -1019677288547, -978819221185], [404555781013, -876402721931, -836655907151, 1920961998653, -379764821515, -1004346825731, -1281433889043, 644454972269, -306376354643, -946146974306, -806018225587, 289862785805, -1125856218607, -447523881823, 5146069955869, -1090652874739, -506384517395, -683538682033, 1885196400895], [-1095194924755, -380900334019, 1878169857185, -885108287471, -1139909306027, -977186791459, 11098158137325, -875739732074, -1090652597491, -509229439987, -1198156347011, -1148569021679, -883218560771, 350049768589, -1239795118027, -649470555371, -451875919489, 287011949311, -1088382776779], [279595038973, -882091829231, -406262882867, -1236104383987, 299324670893, 1904214804694, -918040776723, -1164845271283, -847633364099, 2795382404965, -1076646730315, -791231745007, 745618223201, -464580113803, -1190774878931, -1087819411009, -1024219713281, 5345947627229, -279831669419], [-1053177591811, -1024503602959, -506579698543, -800789720714, -1257976579787, -1211050132027, 1795294461933, -1004346687107, 1945951166645, 5096113753517, 320145535057, -491054054579, 1901283380365, -791799524363, -489729004801, -1116629434769, -704547415651, -905930630291, 299325779885], [-1064533994791, 4956719813078, -858989401747, -847634100539, -413832844931, 284184746765, -1302631820595, -186723967427, -743163756043, -1163709663475, -1024411926287, 2394467245777, 315792399229, -1184718511169, -389797371793, 1825577175085, 544592841869, -1033872334163, -107314528843], [-438439054015, -1088003133295, -1070968734595, 331877158549, -842333924531, -1154246392147, -1293546992787, 57016757677, -612208565683, -1125856218607, -958934331107, 1042578623869, 4986150959359, -870535437305, 1968657344645, -1196642347667, -130783667347, -994504755659, 3390722710646], [-512275459795, -1093686695635, 2244993068765, -1269368102291, 5698741404109, 299324670893, -1111850436627, -1211026476419, -1064533626571, 1520099793833, -1185096861551, -951541090817, 107598383143, -884741570675, -1245189211795, -1196645120147, -1116487489930, 3570621044581, -598936223071], [-1184907778415, 1825577175085, -307086109523, -1076268564043, 690730808501, 2590216883581, -1304145958563, -740135480107, -1021383650351, -1040875220099, -1163521873441, 568629782111, -398029018699, -1245094670227, -846971665178, 6461867656205, -368420523587, -782146895539, -658034897711], [-715158118259, -1151220981107, 472694762053, -899894779603, 2202597205661, -491054609075, -1208755266579, 4943565830453, 1915857696913, 107976917635, 305098800191, -1128505960051, -598652322202, -998296003651, -500186014547, -1226926400851, -1211026476419, 1133994611993, -952108892555], [-986182899907, -1222383986947, -416104132747, -1054325023091, 449225623549, -896843214835, -1257207681555, 2594191506577, 692718119999, -598746955825, -306470988266, 1883871530173, -952108892555, -1139864946347, -806018225587, -1263264972755, 292133992757, -85643475023, 5073024622385]]

private def c19CubeLit : List (List ℤ) :=
  [[25015602683855426769, -4338959907571260743, -3375777250209076339, 3465748977556684703, -2344965979349846735, 3849163796850082861, -2311072253257061141, -2293613892649612577, -2138432867415920455, -4065433031936953223, -1559797401900142063, -318177699943154123, 832711473526827053, -2309375240603878924, -1025227587998613451, -3109934007663488839, -228498161000712215, -858675121967502599, -2885286528321797959], [1919545567368202179, 12198656754459225193, -290705128315966540, 1521453446951906159, -3290220157737302561, 760880066521519909, -2113117293360593963, -5006033912651393759, -1133096397851534827, -4191209891924943071, 3813077725570887401, -2189647090921111007, -2329077817767076303, 3455469291107078201, -4278161913946473799, 3451518089918362469, 1451291774356746937, -470965839746788079, -3279657272030744539], [-4030471243776758445, 5409506376713740831, 15097395869528594261, -92534203280908183, 4982403226905792505, 984607305989986129, 3589920049065496201, -443594799773033519, -1216868688668419495, -2315950573531390811, -486476589409421500, -3003710633930912663, -2174792438437909243, -2647801339366601755, -3241548436714399039, -2266609820047990327, -3889657896984745673, -2145045133606332983, -2108771030674786291], [-5245579535552108487, -3245687881724940439, -2269550189115574415, 11394647628410466181, -2225276028749348143, -1511248929254383159, -2168802628063269235, -878197939074439267, 1871811228839826361, -4116317385382900567, 2848082882415302761, 4726117272788027609, 70868638121158237, 483555415052649931, 2725725348831036817, -317235930353265611, 5338176852918012767, -3236961024725922145, -4244127795380329196], [-5419063319932208835, 828891647899292309, 3718967581704780145, -2045224718779209479, 12289943042369730281, 3383715847010048297, -3041710592137995787, 4411653562323444272, -3803932105310105591, -2402911340960974531, -2716452012076141313, -3693479197181288575, -405855525289110215, 605144950060924663, -2147206221741350393, -126572258428306679, -1577851603360478587, 682139609203931801, 1459802654625018217], [-4336888574030215707, -344007995036020883, -2103459789425172271, 1539746334471735605, -975861289073345063, 11143855107276792073, -1084825312267257383, -3044410023776679881, -3442574054982860407, -2283664707595876847, -3182237950062789013, -2285609856688774673, 2697440239860781337, -1502172925453390747, -3643016008205152987, 5307763704525066452, -1320704841742285295, 7396059376958076025, 1464568565247369665], [1219365103770976617, -4406588521068305943, -2325136588558145271, 9258124995600307785, 1852378918602454494, -4048367573831128695, 25015602683855426769, -4102104377442992949, 9242570208370430547, 2014977855939726321, -5454855980040949335, 1392583763728483641, -5245579535552108487, -5302142564933445147, -2183740849796428755, -2551499091283773015, -5901690315383823555, -3562000197300611703, -4911897934676093319], [-5748974282331772695, -1583411401736908885, -2236803564602712611, -4233176478430778279, -2253107025986183833, -5054256498006290689, -3373473926498102599, 13060037185880777189, 1525566106577844757, -214703837304377719, -4042796077080403115, 189871255985175953, -2385136081879788140, 7319752442265925777, 1497571999405179577, -1748267056043460383, 8483364146573270561, -3775015850546155147, 4572958943758760281], [1596439682111886633, -1948617875609354786, -195747397711486741, -5051878609677423679, 3969845632398595885, -3324405446622325367, -4309526731025105543, 5558812051523183113, 13241831995731023177, 4676532122870298241, -4225634985664049911, -2983407431556701363, -3186821528632630039, 1548963433965809657, 1575279102450939605, -4035315171190991515, 1561387506539355865, -4128568538763035249, -339167811137987983], [9560252367012178377, -2126255332993664135, 1543597837946883305, -4279245685451553223, 1656727694167635241, -420209900436533579, -2775109141323899039, 2350536997739714185, -4257731496505247779, 13039033371838825552, -4299606400568502319, -5166825161077227407, -3013890554004067399, -1865190342681784519, 4163271526207184075, -5175565032351529195, -4003278901899396911, 4373721816779265355, 695766337601719415], [-2453341878450853047, -4225634985664049911, -3348964075067692043, -3846878888649365867, -1265696216717803039, 10531212642751179641, -1545080813627064463, -457072708310078695, 3371239651538105989, -852963716331142795, 25525574958799456057, -3777954367437075877, 2877516058961457961, -2469538509806328479, -2433756197411074337, -4786563771178256537, -2467097219878336903, -5074518221926296196, -3300481741594781459], [-4459379372851946823, 3509431156083003665, -4907301404818674779, -2115970061751393443, -4876331744751014599, -3367442203628327875, -2404011907946830372, -2027961044871774583, -5013306602271253409, 1685968955241252617, -1494960768285903767, 14059408463875277303, 912673436056303099, -3666000935663497055, 1564846730083787401, 8445796243170915445, -3915645545650423915, 2252447419937442713, 5817739188043058377], [1543647449434418937, -347893675633766383, -2268659922578199959, -410029542878059031, -2242319883474687031, -2466196995773816113, 3392571612844139669, -1851933819481593703, -5020556863042227593, 4163271526207184075, -3417967064606116499, 4378091752416416249, 11184204926035932145, -3830649423307998047, -722149840682208572, 1197810926244494533, -4593791902762613947, 2455762143025754825, -1143211401987053555], [10221550690268988189, -815075003232945631, 4270597622328236911, 587215692514418560, -1448925860871715531, 65839613395133135, -195763342944429481, -4097180760721870375, 1508795659924242913, -4215273483952478875, -1728477085427126843, -2355813734677546375, -2135025519146157275, 11189321698315269001, -3222131645027142983, -4278638962643279567, 4432092554878561865, -3296290516661908159, -4486817616318249479], [-4470691166014659831, -3260317473672881399, -4579164551101047217, -2680652907795440797, -3311315299467516443, 2541945409714669201, -716682096322763, 4354570169700406417, -420695523531075871, -3230267461951372007, 10563256629225901625, -32120503815030380, 6173635256681439833, -448332969247830643, 11200425325217303033, -2125323337542701503, -2224783559902882043, -4028118010103637515, -4021333344297321697], [-2171125052341686378, 3673324437749527601, -1746034395258780743, 5502668576524072033, -3525534157259592199, -2634566270369106343, -3766090306646401399, -5173883794117380715, -1090917621635978999, -3041355497223334663, -932243966707996979, -349397807042470363, -4297351577157021791, 697142502600441337, -4236794405767371263, 15917668139983964311, 2445813227340711077, 5249773753320725429, -521095785992319953], [-4998595872008734191, 1771448261412517189, 830433697249794305, -3226429317890804575, -340923896335016891, -3997545337120498475, -2287568480144258375, -4114712617740393671, 4879060428711646028, -1873132179535077623, -2364894902210842387, 4320643915266381925, -2324470886199023137, 2713341167547169445, -2197645076930574919, 1242822775143855023, 14134544270679987535, -1929262881264973727, -237113068631153479], [-5266325998100327895, 1594503136747249721, 8338431784089834313, -3079125561106543223, 7314689538893203925, -2223812313713797459, -1079527116633138247, 2084662095314048333, -3154873859515936727, 446948631291673031, -2424144180262919279, -4402737639489881287, -3588579528402712481, -1788910289118853457, -1478782051233842315, -4149194989299101375, -3788031632528421196, 11238728619375020909, 5406081353694444709], [-2475967248430805367, -2343311717120457371, -4152120136085594311, -2208459676338111247, -3965510513564040263, -4213168320753203492, 458302182206667151, 1670427628129670185, -4947889198962558619, 6776450644241862895, -4419446831708243521, 1492164699701411413, 6337530963223704845, -2182576360731659239, 8083040203259202305, -892660450960513687, -3935638752192526367, -1143211401987053555, 12062044288072248245]]

private def c19RowTotals2 : List ℤ := [41688308151022527479485854, 46110072797806007944925118, 44309371441917478414958622, 47789118231471267917289534, 52985050758374038602822846, 48608650765033866983172942, 172749391569272800079024346, 48432263651592954468577326, 42621789748826851326555498, 53920742173596078944194206, 140217491114161312890907134, 60059152580542619745628926, 42527995431376117445689662, 46373805977881580713821222, 67507863956392021543122462, 70936818226028368108005294, 46549355298110662865583870, 58411698764486973502641534, 53452655521749763399439550]

private def c19RowTotals3 : List ℤ := [748429547875888468847872173202313017362, 294670329630814134265667883636915109746, 379992114450686166080159743961001757362, 301401352038997825790591925393969864402, 290782066672407193603439185117262356074, 303290032725021475779396174135731421234, 1034184448448884799749200904861890477006, 461498543750093229737607470083768466226, 383080497922253686769648078392524174174, 458410518918554496926065781460450137514, 928857816543626845174820590133512583394, 475953537612022970016961839555179322786, 277414344191042033662031103204560625042, 380327338502408285697830111226863300394, 422982829771417328929287305168015378802, 447378528109196023123031601548819131998, 351761686915847564162210399507364014610, 414026512292122024959982706149329375906, 435724723310268417425922611111884409394]


private def c23Lit : List (List ℤ) :=
  [[-2047, -2024, -2001, 3841, -1955, -2047, 9729, -2047, -1863, -1311, -2047, -2047, 21505, 897, -2047, -2047, -1679, -2047, -575, -2047, -2047, -2047, -2047], [-2047, 9729, 21505, -575, -2024, -2047, 897, -2047, -2001, -1863, -2047, -2047, 3841, -1311, -2047, -2047, -1955, -2047, -1679, -2047, -2047, -2047, -2047], [-2047, -2047, -2047, -2047, -2047, -1955, -2047, -2024, -2047, -2047, -1863, -575, -2047, -2047, -2001, 21505, -2047, -1311, -2047, 9729, -1679, 3841, 897], [-2047, -2047, -2047, -2047, -2047, 21505, -2047, 3841, -2047, -2047, -2024, -1863, -2047, -2047, 9729, 897, -2047, -1955, -2047, -575, -2001, -1311, -1679], [-2047, -1679, -1311, -2001, -575, -2047, -1955, -2047, 897, 9729, -2047, -2047, -1863, -2024, -2047, -2047, 3841, -2047, 21505, -2047, -2047, -2047, -2047], [-2047, 897, 3841, -1679, 9729, -2047, -1311, -2047, 21505, -2001, -2047, -2047, -575, -1863, -2047, -2047, -2024, -2047, -1955, -2047, -2047, -2047, -2047], [-2047, -2047, -2047, -2047, -2047, -1679, -2047, -1955, -2047, -2047, -1311, 3841, -2047, -2047, -1863, -2001, -2047, 897, -2047, -2024, -575, 21505, 9729], [-2047, -2047, -2047, -2047, -2047, -575, -2047, -1679, -2047, -2047, 897, 21505, -2047, -2047, -1311, -1863, -2047, 9729, -2047, -1955, 3841, -2001, -2024], [-2047, 21505, -2024, 897, -2001, -2047, 3841, -2047, -1955, -1679, -2047, -2047, 9729, -575, -2047, -2047, -1863, -2047, -1311, -2047, -2047, -2047, -2047], [-2047, -2047, -2047, -2047, -2047, -2024, -2047, 9729, -2047, -2047, -2001, -1679, -2047, -2047, 21505, 3841, -2047, -1863, -2047, 897, -1955, -575, -1311], [-2047, 3841, 9729, -1311, 21505, -2047, -575, -2047, -2024, -1955, -2047, -2047, 897, -1679, -2047, -2047, -2001, -2047, -1863, -2047, -2047, -2047, -2047], [-2047, -2047, -2047, -2047, -2047, 897, -2047, -1311, -2047, -2047, 3841, -2024, -2047, -2047, -575, -1679, -2047, 21505, -2047, -1863, 9729, -1955, -2001], [-2047, -2047, -2047, -2047, -2047, -2001, -2047, 21505, -2047, -2047, -1955, -1311, -2047, -2047, -2024, 9729, -2047, -1679, -2047, 3841, -1863, 897, -575], [-2047, -2047, -2047, -2047, -2047, 3841, -2047, -575, -2047, -2047, 9729, -2001, -2047, -2047, 897, -1311, -2047, -2024, -2047, -1679, 21505, -1863, -1955], [-2047, -2047, -2047, -2047, -2047, 9729, -2047, 897, -2047, -2047, 21505, -1955, -2047, -2047, 3841, -575, -2047, -2001, -2047, -1311, -2024, -1679, -1863], [45034, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047, -2047], [-2047, -1863, -1679, -2024, -1311, -2047, -2001, -2047, -575, 3841, -2047, -2047, -1955, 21505, -2047, -2047, 897, -2047, 9729, -2047, -2047, -2047, -2047], [-2047, -1955, -1863, 21505, -1679, -2047, -2024, -2047, -1311, 897, -2047, -2047, -2001, 9729, -2047, -2047, -575, -2047, 3841, -2047, -2047, -2047, -2047], [-2047, -575, 897, -1863, 3841, -2047, -1679, -2047, 9729, -2024, -2047, -2047, -1311, -1955, -2047, -2047, 21505, -2047, -2001, -2047, -2047, -2047, -2047], [-2047, -2001, -1955, 9729, -1863, -2047, 21505, -2047, -1679, -575, -2047, -2047, -2024, 3841, -2047, -2047, -1311, -2047, 897, -2047, -2047, -2047, -2047], [-2047, -2047, -2047, -2047, -2047, -1863, -2047, -2001, -2047, -2047, -1679, 897, -2047, -2047, -1955, -2024, -2047, -575, -2047, 21505, -1311, 9729, 3841], [-2047, -1311, -575, -1955, 897, -2047, -1863, -2047, 3841, 21505, -2047, -2047, -1679, -2001, -2047, -2047, 9729, -2047, -2024, -2047, -2047, -2047, -2047], [-2047, -2047, -2047, -2047, -2047, -1311, -2047, -1863, -2047, -2047, -575, 9729, -2047, -2047, -1679, -1955, -2047, 3841, -2047, -2001, 897, -2024, 21505]]

private def c23SqLit : List (List ℤ) :=
  [[-96374807, -89502039, -91292175, -95515711, -87292406, 65071761, -94656615, 507075595, -78210005, -93018831, -50694599, -8146071, -92938423, -87282355, 1674285, 206433257, -60045203, -52260439, -89662855, 55029225, -5014391, 256540137, 80082665], [-96374807, 43949849, 182108779, -78834225, -93833491, -53847439, -61293643, 55029225, -91292175, -93370087, -80623303, -39666007, -26212479, -85438790, -70779671, 533753065, -86209543, -68020407, -90365367, 218689129, -64871799, 130460393, 17042793], [1012476905, -90077591, -83780375, 60344617, -71185943, -89231191, 182412425, -94588903, -54659983, 61821585, -82087575, -60043087, -93226199, -18015095, -92802999, -95481855, -17276611, -43557331, -57194951, -87265427, -69966069, -91820117, -24794230], [42231657, -26284423, 43805961, -68121975, 183986729, 51787513, -44200595, -59334227, 463265402, -75517395, 199949833, 47855985, -61329615, -82248391, -22293647, -77854517, -85946101, -19927959, -89311599, -86031799, -58151383, -91203303, -85126151], [-96374807, 13589481, -15052695, -82629271, 48943609, -94775111, -68883735, 46963033, 194262025, -42679191, -95341141, -90271205, -41392663, 49104425, 181637969, -7380079, 484898857, -93323006, 11016425, -51877443, -94307475, -71960399, -84167603], [-96374807, 497463665, -17549575, -22144998, -77330807, -85742965, 52084811, -58523799, -58286807, 51645741, -92436931, -82197607, 200544429, -58718471, -89976023, 61157161, -20198807, -89286207, 199666289, -17608823, -88499055, -39666007, -68020407], [-94209081, -73351669, -50328531, -23922967, -4282255, -67800343, -90077591, -89231191, 53158681, 467107529, -39225879, 48952073, -84863238, -60148887, -82087575, -92802999, 185366361, 114895097, -78261847, -59937287, 9260145, -78156047, 189947501], [-87711903, -73585487, -50796167, 184769649, -5217527, -16728567, -88511751, -76463247, -52666711, -60148887, 62917673, -69493143, -84980147, 44197421, -56551687, -86419027, -78261847, 471491881, -26088693, 47209547, 187558537, -24582630, -59937287], [-96374807, 184274505, 460592365, -61293643, -91292175, -15651523, -26212479, 205350394, -86209543, -90365367, -73534703, -52260439, 43949849, -74502773, -47350261, 55029225, -76044279, -74317623, -84355927, -20672791, -50694599, 80082665, -8146071], [180838121, -94800503, -93226199, -57194951, -90077591, 199949833, -26677999, -22293647, -85946101, -56825709, 496274473, 192086777, -95587655, -76784879, 51787513, -59334227, -76600258, 56518889, -86579843, -75688791, -19927959, -86031799, -73877495], [-96374807, -17549575, 60192794, -86521653, -60452533, -75111123, -76668499, -20672791, -24530259, 182340481, -88499055, -68020407, -56962191, -90365367, -83577239, 218689129, 47314289, -82197607, 461055769, 61157161, -80623303, 17042793, -39666007], [-79048999, -50796167, -5217527, 465914105, 85939753, -75688791, -80648695, -91203303, -8958615, -23922967, -55002775, -43694342, -73585487, 184769649, -86031799, -93789055, -60148887, -69493143, 44197421, 182130997, -82933975, 42878095, -25665493], [458051049, -93226199, -90077591, -18015095, -83780375, -58151383, 43018809, -86818951, -75517395, -17276611, -19927959, 476216909, -94800503, -57194951, -77263095, -91596879, -56825709, 207246859, -76784879, -89654391, 55436026, -93014599, -60043087], [-61723191, -9548979, 77276849, -80648695, 250928505, -55002775, -66005446, -86031799, 43805961, -90077591, -13630743, 8986123, -52961893, -88511751, -75688791, -91203303, -93226199, -42611479, -92443279, 460636801, -69493143, 182130997, 45043821], [-27071575, 77276849, 250928505, -64922583, 598231817, -22293647, -35636085, -77854517, 183986729, -83780375, 51787513, -24259411, -9548979, -80648695, -59334227, -87114662, -90077591, -58151383, -88511751, -91203303, -77263095, -93789055, -90750479], [-96374807, -95291944, -94209081, 180838121, -92043355, -96374807, 458051049, -96374807, -87711903, -61723191, -96374807, -96374807, 1012476905, 42231657, -96374807, -96374807, -79048999, -96374807, -27071575, -96374807, -96374807, -96374807, -96374807], [-96374807, -41392663, -55713751, -89502039, -23715599, 43031505, -82629271, 9945729, 48943609, -69526999, 181354954, -92240143, -68883735, -23635191, 111934813, -34551635, 194262025, -94307475, -42679191, -65463221, 459084715, -79836151, -88105479], [-96374807, -68883735, -76044279, -92938423, -60045203, 527754205, -89502039, 95391925, -23715599, -82950903, 43031505, -89976023, -82629271, -60004999, 284992931, 3840011, 48943609, -93175415, -69526999, -46267398, 182437817, -70779671, -83577239], [-96374807, 204875881, -48299287, -58718471, -69526999, -91058886, -21062135, -77449303, -42679191, 116241931, -94405869, -89286207, 54250537, 476879217, -93175415, -17608823, 11016425, -92830507, 328858669, -56991815, -92436931, -68020407, -82197607], [-96374807, -82629271, -86209543, -94656615, -78210005, 224352603, -92938423, 1674285, -60045203, -89662855, -9345843, 45431049, -89502039, -78189903, 98640514, -45184535, -23715599, -25471879, -82950903, -70779671, 77683121, 470848617, 187236905], [-95291944, -83780375, -71185943, 217064041, -45997079, -82087575, 461199657, -92802999, -12945159, 220017977, -67800343, -23711367, -90077591, 60344617, -89231191, -94588903, 61821585, 9260145, -18015095, -78156047, -43557331, -87265427, 46786347], [-96374807, 54250537, -72337047, -77546639, -82950903, -93175415, -58718471, 190300873, -69526999, 9933562, -94307475, -84167603, -21062135, 190252205, 459650745, 81614649, -42679191, -90271205, 116241931, -7380079, -92240143, -47545991, -71960399], [-92043355, -84980147, -73585487, 44197421, -50796167, -39225879, -92443279, -82087575, -74520759, -78261847, 17923049, 194278953, -90677477, -26088693, -67800343, -89231191, -87318327, 326165001, -61231750, -23499767, 114895097, -59937287, 476269809]]

private def c23SqTLit : List (List ℤ) :=
  [[-96374807, -96374807, 1012476905, 42231657, -96374807, -96374807, -94209081, -87711903, -96374807, 180838121, -96374807, -79048999, 458051049, -61723191, -27071575, -96374807, -96374807, -96374807, -96374807, -96374807, -95291944, -96374807, -92043355], [-89502039, 43949849, -90077591, -26284423, 13589481, 497463665, -73351669, -73585487, 184274505, -94800503, -17549575, -50796167, -93226199, -9548979, 77276849, -95291944, -41392663, -68883735, 204875881, -82629271, -83780375, 54250537, -84980147], [-91292175, 182108779, -83780375, 43805961, -15052695, -17549575, -50328531, -50796167, 460592365, -93226199, 60192794, -5217527, -90077591, 77276849, 250928505, -94209081, -55713751, -76044279, -48299287, -86209543, -71185943, -72337047, -73585487], [-95515711, -78834225, 60344617, -68121975, -82629271, -22144998, -23922967, 184769649, -61293643, -57194951, -86521653, 465914105, -18015095, -80648695, -64922583, 180838121, -89502039, -92938423, -58718471, -94656615, 217064041, -77546639, 44197421], [-87292406, -93833491, -71185943, 183986729, 48943609, -77330807, -4282255, -5217527, -91292175, -90077591, -60452533, 85939753, -83780375, 250928505, 598231817, -92043355, -23715599, -60045203, -69526999, -78210005, -45997079, -82950903, -50796167], [65071761, -53847439, -89231191, 51787513, -94775111, -85742965, -67800343, -16728567, -15651523, 199949833, -75111123, -75688791, -58151383, -55002775, -22293647, -96374807, 43031505, 527754205, -91058886, 224352603, -82087575, -93175415, -39225879], [-94656615, -61293643, 182412425, -44200595, -68883735, 52084811, -90077591, -88511751, -26212479, -26677999, -76668499, -80648695, 43018809, -66005446, -35636085, 458051049, -82629271, -89502039, -21062135, -92938423, 461199657, -58718471, -92443279], [507075595, 55029225, -94588903, -59334227, 46963033, -58523799, -89231191, -76463247, 205350394, -22293647, -20672791, -91203303, -86818951, -86031799, -77854517, -96374807, 9945729, 95391925, -77449303, 1674285, -92802999, 190300873, -82087575], [-78210005, -91292175, -54659983, 463265402, 194262025, -58286807, 53158681, -52666711, -86209543, -85946101, -24530259, -8958615, -75517395, 43805961, 183986729, -87711903, 48943609, -23715599, -42679191, -60045203, -12945159, -69526999, -74520759], [-93018831, -93370087, 61821585, -75517395, -42679191, 51645741, 467107529, -60148887, -90365367, -56825709, 182340481, -23922967, -17276611, -90077591, -83780375, -61723191, -69526999, -82950903, 116241931, -89662855, 220017977, 9933562, -78261847], [-50694599, -80623303, -82087575, 199949833, -95341141, -92436931, -39225879, 62917673, -73534703, 496274473, -88499055, -55002775, -19927959, -13630743, 51787513, -96374807, 181354954, 43031505, -94405869, -9345843, -67800343, -94307475, 17923049], [-8146071, -39666007, -60043087, 47855985, -90271205, -82197607, 48952073, -69493143, -52260439, 192086777, -68020407, -43694342, 476216909, 8986123, -24259411, -96374807, -92240143, -89976023, -89286207, 45431049, -23711367, -84167603, 194278953], [-92938423, -26212479, -93226199, -61329615, -41392663, 200544429, -84863238, -84980147, 43949849, -95587655, -56962191, -73585487, -94800503, -52961893, -9548979, 1012476905, -68883735, -82629271, 54250537, -89502039, -90077591, -21062135, -90677477], [-87282355, -85438790, -18015095, -82248391, 49104425, -58718471, -60148887, 44197421, -74502773, -76784879, -90365367, 184769649, -57194951, -88511751, -80648695, 42231657, -23635191, -60004999, 476879217, -78189903, 60344617, 190252205, -26088693], [1674285, -70779671, -92802999, -22293647, 181637969, -89976023, -82087575, -56551687, -47350261, 51787513, -83577239, -86031799, -77263095, -75688791, -59334227, -96374807, 111934813, 284992931, -93175415, 98640514, -89231191, 459650745, -67800343], [206433257, 533753065, -95481855, -77854517, -7380079, 61157161, -92802999, -86419027, 55029225, -59334227, 218689129, -93789055, -91596879, -91203303, -87114662, -96374807, -34551635, 3840011, -17608823, -45184535, -94588903, 81614649, -89231191], [-60045203, -86209543, -17276611, -85946101, 484898857, -20198807, 185366361, -78261847, -76044279, -76600258, 47314289, -60148887, -56825709, -93226199, -90077591, -79048999, 194262025, 48943609, 11016425, -23715599, 61821585, -42679191, -87318327], [-52260439, -68020407, -43557331, -19927959, -93323006, -89286207, 114895097, 471491881, -74317623, 56518889, -82197607, -69493143, 207246859, -42611479, -58151383, -96374807, -94307475, -93175415, -92830507, -25471879, 9260145, -90271205, 326165001], [-89662855, -90365367, -57194951, -89311599, 11016425, 199666289, -78261847, -26088693, -84355927, -86579843, 461055769, 44197421, -76784879, -92443279, -88511751, -27071575, -42679191, -69526999, 328858669, -82950903, -18015095, 116241931, -61231750], [55029225, 218689129, -87265427, -86031799, -51877443, -17608823, -59937287, 47209547, -20672791, -75688791, 61157161, 182130997, -89654391, 460636801, -91203303, -96374807, -65463221, -46267398, -56991815, -70779671, -78156047, -7380079, -23499767], [-5014391, -64871799, -69966069, -58151383, -94307475, -88499055, 9260145, 187558537, -50694599, -19927959, -80623303, -82933975, 55436026, -69493143, -77263095, -96374807, 459084715, 182437817, -92436931, 77683121, -43557331, -92240143, 114895097], [256540137, 130460393, -91820117, -91203303, -71960399, -39666007, -78156047, -24582630, 80082665, -86031799, 17042793, 42878095, -93014599, 182130997, -93789055, -96374807, -79836151, -70779671, -68020407, 470848617, -87265427, -47545991, -59937287], [80082665, 17042793, -24794230, -85126151, -84167603, -68020407, 189947501, -59937287, -8146071, -73877495, -39666007, -25665493, -60043087, 45043821, -90750479, -96374807, -88105479, -83577239, -82197607, 187236905, 46786347, -71960399, 476269809]]

private def c23CubeLit : List (List ℤ) :=
  [[9719084172817, -2993731924639, -2305258603873, -1523923405349, -396671709587, -2012983830231, -587373082139, -3785917799767, 1593408996345, 4467765702353, 471007529129, 12054958464953, -3765577106503, -2175455803896, -3196201706271, -4042022345471, 123174413049, 5835716648101, -3142634785391, -2139052444071, 863188046173, -3297790267443, 236290841711], [25129628053265, -2351603801903, -405080712631, 111663068345, -2879364266031, -3237590628183, 3425794918657, -2525441785457, -1962902803519, 1473263180769, -2763587109141, 1133416507823, -3444513045135, -1973584212819, -3816773847115, 3024210819321, -1390614331479, -367049383872, -3195679401295, -15009174699, -2194796527931, -1450387590391, -323997926579], [-4495381215255, -3260014311847, -3946581964071, 3498554114005, -3652220866271, -68255130119, 9047830928821, -1483999609243, -3439676613967, -2663723560895, -2977595173215, -1820503447607, 22204205426229, 1342576995757, 1421183456633, -2714231722309, -2678259524463, -2323696013327, -1004464193313, -3004152108449, -1585932350511, 2792003636488, 812333246929], [-3665468514877, 11779549659713, 1748100927864, 239252386847, 4733698774991, -2387815665315, 1416733011373, -2929542336735, 53559462509, -457298556551, -1568380625655, -2857050864055, 6883929151465, -1903587997167, -2971625069655, -433556943447, -2331088974535, -301971617135, 3379345595441, -1585691103235, -2087154056903, -1833349658215, -2920586986723], [-347461499399, 3952199638309, -1241651122407, -2880633527471, -3123108599775, 176462466289, -1367526609456, -1432633114647, -1757460940129, 1375705936041, 4243193640529, -634952013969, -292611325029, 9974444779473, -916458262591, -1070664523971, 947185120733, -2442505308287, 6139379417401, -2755377377223, -65309937431, -2999246252379, -3480970584611], [2879340297041, 3909964623217, 10564130406801, -2387534412943, -2292825998263, -2293369084475, -571384914119, 4755457142761, -233628848115, -2261274874539, -3544129518112, -2009397387975, -313728832575, -1669257222655, 69082023773, 1964602801093, 3569606838935, -2939671461571, -2655034473511, -1101010603681, -2852097897361, 675597191505, -1263435795231], [-4369257995919, -176908508509, -2856580877179, 1422665397233, -2259691826169, -1760920845585, -2564045267391, 3060019127677, -2672590043139, -621498256383, -2395524481843, -346108431663, -2306183125535, 5074949519737, 10115484363632, 345250779833, -2153072137495, 979302058625, 2436668336041, 390613833289, -926283845111, -1925164614291, 3508876840145], [-4068694210187, -1815022798123, -1150444175655, 10911749432349, 1163589962137, 3576693654089, -374810384663, -1814269174143, -635047038239, 263288928031, -1545752536391, -2605891279159, -2972293451633, 3613551706871, 372411952621, -2102901756335, -482496413551, -2938848972371, 1683952659092, 3363770862081, -428995097135, -401725443375, -1611816426311], [2590830942225, -462264541935, 3134302410113, -2617758776287, -2407223149679, -2274087552895, -1736569544111, -597543428771, -1352358947415, 35904318153, -1662409099707, 5093721594693, -2499843415151, -3098999737943, -3264289698311, 10543802853897, -1967828540467, 1316623933067, -3698563314559, 4078525219189, -1095520561273, 1422207747695, 519341289472], [-2793514741387, 138012507561, 4322453396303, 1521113424532, 13108209274349, -738766795465, 381261036055, -3103725692751, 2851320085385, -3346130245123, 1215261897101, -1844156192943, 4326026041181, -1042651661183, -1707089000447, -3746454183935, -3711197916703, 3599740677497, -2641797361527, -2342341210807, -7684105351, -1799184040863, -2638705191479], [10296102882449, -855898723471, -556888322963, -1889302819803, -287525105351, -3849848814587, 91339895561, -157187614392, 3591573797753, -268057905351, -3626171684281, -1558321047391, -2696660505919, 169150610303, 2367461685687, 1338374659961, 10719454377469, -2380394914679, -1338507547935, -1228725534291, -3317443379203, -2419177567855, -2143346421711], [-4415682498455, -1238511257719, -2055241962623, -112203112807, -1718949586719, 10716891277249, 3047400439969, 665404360257, -848313523663, 1652895065389, -501919423007, -3154609242616, -2480108589819, -1472036430827, 4795287033961, 209878985785, 1866876921745, -2605891279159, 1287046540083, -1847367745595, 3046624282705, -2822194477445, -2015275776689], [-4312472660199, -3362246312647, -3169058151299, 6098846979287, -1948933627479, -427926396523, 2440304589995, -2541982870625, -2959639017279, -2747796654871, -7684105351, -2546155056595, 9101627562661, 1711717886929, -620663259507, -3391462966248, -3181452771535, 9937306618017, -1116372974223, -390739713071, 3622255564993, 817314416729, -1004787081159], [-4293942708543, 766092612097, -530243225647, 4151227667649, -610910970995, -3413413171107, 10308646378097, -3160338500411, -580072930807, 7211201594921, -3029805132919, -2073057346369, -1069948471687, -118977503735, -3827178116489, 238966413679, 1429439788161, -824990844703, 5847493720085, -1516420125952, -2496106296767, -2312011264539, -95651564019], [-4101445401622, 5476649059569, 2291018931089, -1917136779023, 943766534409, -2962061223639, -1096448295023, -1951419004903, -550674830735, 4063736814705, -2867502317055, -3029759823011, 2101046118497, -3079039920447, -3453262529507, 4931272969501, -51742467063, -2085958576151, 12543156127865, 646824596903, -2941489892723, -515478960491, -2394051131145], [-4537422288367, -4213845498159, -4298126891175, -4496975189591, -4109813766886, 3063643579641, -4456528090815, 23873626088195, -3682205245405, -4379419582311, -2386752415519, -383525168751, -4375633893263, -4109340555755, 78827012085, 9719084172817, -2826988202443, -2460473728559, -4221416876255, 2590830942225, -236082542671, 12078166190097, 3770371950865], [-1626725527435, 1751312079005, 1198310102681, -3338827368383, 4345428172065, -1206561591743, -2237564506291, -2741548121683, 152483754856, -1432618562915, 1800722314673, -105938178503, -1393055104681, 2903611515321, -2239981115831, -2682303616257, -1720998777193, -2224348175543, 893528699401, 9465931925329, -1668558301507, 2787831608689, -680131224055], [180791557891, 256907579871, 1630369276261, -3273039036679, 6503853680057, 615823153905, -2159286359743, -2767531431535, 10981741073209, -2494026518455, 5607280201073, 1073584725641, -2140257354248, -484362490675, -1644794155119, -3173886065567, -2883713579187, -1581288206611, -1655675346559, 2707734398305, -2203191782265, -753055549927, -2343977769643], [-829040995663, 980578328257, 3970535647985, -3300689955551, -1704690057391, -133701398785, -2230826811035, 2611856004905, 1035342603607, -2767337757229, 2497121535581, -3176077780279, -1778421980055, -1391012825063, 2669542477313, 168938636829, 6357828618980, -3689880846023, -2332206732491, -2091542255791, 9381034784777, -1541584316863, -2705764926015], [-2127333092335, -1598281174159, -369574145875, -2199678123003, 3151120416201, -1288142397439, -3200114710807, -3484312567503, 6742252466685, 9748931527197, 1880243295937, 1689148637277, -3067851731263, -1658116119761, -2754779636847, -3771572030743, 2921760031527, 1914043927623, -2670160682583, -57086505471, -883607447760, -2216360199367, 3299470262469], [-4453340142143, -2033588608230, -3457706185581, -1516931346791, -2970948535787, 4400912028129, -3469839580327, 1569423069881, -2749789122791, -2421457566319, -1417768058063, 896415393153, -3260014311847, 696845348297, 7379789201633, -891041156251, -1634813127007, -109969738287, -734371564051, -1470881928531, 1365557587345, 10121429561343, 6162088782225], [3842499289569, -1741362076743, -209323513567, -2996742721791, -2972816559631, 4640068344344, -1743426840977, 781124405249, -1505542888787, -2721374481329, 12931109999447, 2933779883829, -3139392182555, -2503060856631, 2553875188433, -1312288052279, 1375705936041, -514457516507, -3204236160387, -2827523112431, 4221403273549, -2796023722791, -3091995634055], [-4201093703471, -2907986549515, -2307461244551, 6496304105225, -613972188195, 864950022445, -2363566201631, -2839517146359, -2071779446359, -1710678545288, -350958733211, 3270478053517, -3620739873135, 1192634975869, -1409847998081, -3151997729903, -2296765283519, 6208662719855, -599449681329, 1128689165977, 2490190482361, -1611816426311, 10405721225609]]

private def c23RowTotals2 : List ℤ := [478630366440677234, 481670669653362978, 1170056268432158706, 372821523541304018, 396629837128821794, 416482806212900242, 388726315427544962, 369551142486517778, 374970212104052370, 453534893670990458, 382507871266948626, 368156020035376034, 581972574701436018, 400379905233841618, 552089401364521618, 1425776055984408942, 376744642665592434, 500078390973849074, 488240238465629234, 413183563463305634, 402896905775407998, 393676403126486546, 475606771665475026]

private def c23RowTotals3 : List ℤ := [403655611113114861248763094, 747817177396677509720085286, 724960449622293498867489814, 300577436632256692909962262, 237502327563520344994555590, 242685159928673020683154294, 228915140354517928809379782, 219886568547814979629232910, 245573827236198357605055046, 321322310295529585407161070, 314130534334185007938617350, 234469759998612893715617158, 339057877991700969538513878, 297299476552123482168473270, 331523638387402606910973138, 1060941911371369543649008274, 188402157289092735534248390, 277282605385338246937164726, 241889054302076889810039710, 262800840041524541792454838, 311195849332288243531312098, 326315355929575430553332550, 295433045821527288434172454]


private def c29Lit : List (List ℤ) :=
  [[-268435455, -268435426, -268435397, -268434527, -268435339, -146800639, -268433599, -268316671, -268435223, -268405759, -25165823, 704643073, -268431743, -260833279, -268197887, 3623878657, -268434991, -207618047, -268376063, -268420607, 218103809, -264634367, 1677721601, -238026751, -268428031, -266534911, -253231103, -267485183, -267960319], [-268435455, 1677721601, 3623878657, -268435223, -268435426, -238026751, -268434991, -268405759, -268435397, -268428031, -207618047, -25165823, -268434527, -266534911, -268376063, 704643073, -268435339, -253231103, -268420607, -268431743, -146800639, -267485183, 218103809, -260833279, -268433599, -267960319, -264634367, -268197887, -268316671], [-268435455, -266534911, -264634367, -207618047, -260833279, -268405759, -146800639, -268435426, -253231103, 1677721601, -268376063, -268197887, -25165823, -268433599, -268435397, -267485183, -238026751, -268420607, 3623878657, 704643073, -268316671, -268434527, -267960319, -268428031, 218103809, -268434991, -268431743, -268435223, -268435339], [-268435455, -268434527, -268433599, -268405759, -268431743, 3623878657, -268376063, -264634367, -268428031, -267485183, -268435426, -268435339, -268316671, -25165823, -260833279, -268434991, -268420607, 1677721601, -266534911, -267960319, -268435397, -146800639, -268435223, 704643073, -268197887, -207618047, 218103809, -238026751, -253231103], [-268435455, -268405759, -268376063, -267485183, -268316671, -268434991, -266534911, -146800639, -268197887, -238026751, -268434527, -268431743, -264634367, -268435426, -25165823, -268420607, -267960319, -268435223, -207618047, -253231103, -268433599, 3623878657, -268428031, -268435339, -260833279, 1677721601, -268435397, 704643073, 218103809], [-268435455, 218103809, 704643073, -268435397, 1677721601, -260833279, -268435339, -268428031, 3623878657, -268433599, -253231103, -207618047, -268435223, -267960319, -268420607, -25165823, -268435426, -264634367, -268431743, -268434527, -238026751, -268197887, -146800639, -266534911, -268434991, -268316671, -267485183, -268376063, -268405759], [-268435455, -253231103, -238026751, 218103809, -207618047, -268197887, 704643073, -268435223, -146800639, -268435397, -267960319, -266534911, 1677721601, -268420607, -268434991, -260833279, -25165823, -268316671, -268435339, -268435426, -267485183, -268428031, -264634367, -268376063, 3623878657, -268431743, -268405759, -268433599, -268434527], [-268435455, -268435339, -268435223, -268431743, -268434991, 218103809, -268428031, -267960319, -268434527, -268316671, 704643073, 3623878657, -268420607, -238026751, -267485183, -268435397, -268433599, -25165823, -268197887, -268376063, 1677721601, -253231103, -268435426, -146800639, -268405759, -260833279, -207618047, -264634367, -266534911], [-268435455, -268316671, -268197887, -264634367, -267960319, -268433599, -260833279, 218103809, -267485183, -146800639, -268431743, -268420607, -253231103, -268435339, 704643073, -268376063, -266534911, -268434527, -25165823, -207618047, -268428031, -268435397, -268405759, -268434991, -238026751, -268435426, -268435223, 3623878657, 1677721601], [-268435455, -267960319, -267485183, -253231103, -266534911, -268428031, -238026751, 1677721601, -264634367, 218103809, -268420607, -268376063, -207618047, -268434991, 3623878657, -268197887, -260833279, -268431743, 704643073, -25165823, -268405759, -268435223, -268316671, -268433599, -146800639, -268435339, -268434527, -268435397, -268435426], [-268435455, 3623878657, -268435426, -268434991, -268435397, -207618047, -268434527, -268376063, -268435339, -268420607, -146800639, 218103809, -268433599, -264634367, -268316671, 1677721601, -268435223, -238026751, -268405759, -268428031, -25165823, -266534911, 704643073, -253231103, -268431743, -267485183, -260833279, -267960319, -268197887], [-268435455, -268433599, -268431743, -268376063, -268428031, -268435426, -268316671, -260833279, -268420607, -266534911, -268435397, -268435223, -268197887, 218103809, -253231103, -268434527, -268405759, 3623878657, -264634367, -267485183, -268435339, -25165823, -268434991, 1677721601, -267960319, -146800639, 704643073, -207618047, -238026751], [-268435455, 704643073, 1677721601, -268435339, 3623878657, -253231103, -268435223, -268420607, -268435426, -268431743, -238026751, -146800639, -268434991, -267485183, -268405759, 218103809, -268435397, -260833279, -268428031, -268433599, -207618047, -267960319, -25165823, -264634367, -268434527, -268197887, -266534911, -268316671, -268376063], [-268435455, -268435223, -268434991, -268428031, -268434527, 704643073, -268420607, -267485183, -268433599, -268197887, 1677721601, -268435426, -268405759, -207618047, -266534911, -268435339, -268431743, 218103809, -267960319, -268316671, 3623878657, -238026751, -268435397, -25165823, -268376063, -253231103, -146800639, -260833279, -264634367], [-268435455, -267485183, -266534911, -238026751, -264634367, -268420607, -207618047, 3623878657, -260833279, 704643073, -268405759, -268316671, -146800639, -268434527, -268435426, -267960319, -253231103, -268428031, 1677721601, 218103809, -268376063, -268434991, -268197887, -268431743, -25165823, -268435223, -268433599, -268435339, -268435397], [-268435455, -268431743, -268428031, -268316671, -268420607, -268435397, -268197887, -253231103, -268405759, -264634367, -268435339, -268434991, -267960319, 704643073, -238026751, -268433599, -268376063, -268435426, -260833279, -266534911, -268435223, 218103809, -268434527, 3623878657, -267485183, -25165823, 1677721601, -146800639, -207618047], [-268435455, -268434991, -268434527, -268420607, -268433599, 1677721601, -268405759, -266534911, -268431743, -267960319, 3623878657, -268435397, -268376063, -146800639, -264634367, -268435223, -268428031, 704643073, -267485183, -268197887, -268435426, -207618047, -268435339, 218103809, -268316671, -238026751, -25165823, -253231103, -260833279], [-268435455, -268428031, -268420607, -268197887, -268405759, -268435339, -267960319, -238026751, -268376063, -260833279, -268435223, -268434527, -267485183, 1677721601, -207618047, -268431743, -268316671, -268435397, -253231103, -264634367, -268434991, 704643073, -268433599, -268435426, -266534911, 218103809, 3623878657, -25165823, -146800639], [-268435455, -268420607, -268405759, -267960319, -268376063, -268435223, -267485183, -207618047, -268316671, -253231103, -268434991, -268433599, -266534911, 3623878657, -146800639, -268428031, -268197887, -268435339, -238026751, -260833279, -268434527, 1677721601, -268431743, -268435397, -264634367, 704643073, -268435426, 218103809, -25165823], [7516192740, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455, -268435455], [-268435455, -25165823, 218103809, -268435426, 704643073, -264634367, -268435397, -268431743, 1677721601, -268434527, -260833279, -238026751, -268435339, -268197887, -268428031, -146800639, 3623878657, -266534911, -268433599, -268434991, -253231103, -268316671, -207618047, -267485183, -268435223, -268376063, -267960319, -268405759, -268420607], [-268435455, -146800639, -25165823, 3623878657, 218103809, -266534911, -268435426, -268433599, 704643073, -268434991, -264634367, -253231103, -268435397, -268316671, -268431743, -207618047, 1677721601, -267485183, -268434527, -268435223, -260833279, -268376063, -238026751, -267960319, -268435339, -268405759, -268197887, -268420607, -268428031], [-268435455, -260833279, -253231103, -25165823, -238026751, -268316671, 218103809, -268435339, -207618047, -268435426, -268197887, -267485183, 704643073, -268428031, -268435223, -264634367, -146800639, -268376063, -268435397, 3623878657, -267960319, -268431743, -266534911, -268405759, 1677721601, -268433599, -268420607, -268434527, -268434991], [-268435455, -207618047, -146800639, 1677721601, -25165823, -267485183, 3623878657, -268434527, 218103809, -268435223, -266534911, -260833279, -268435426, -268376063, -268433599, -238026751, 704643073, -267960319, -268434991, -268435339, -264634367, -268405759, -253231103, -268197887, -268435397, -268420607, -268316671, -268428031, -268431743], [-268435455, -268435397, -268435339, -268433599, -268435223, -25165823, -268431743, -268197887, -268434991, -268376063, 218103809, 1677721601, -268428031, -253231103, -267960319, -268435426, -268434527, -146800639, -268316671, -268405759, 704643073, -260833279, 3623878657, -207618047, -268420607, -264634367, -238026751, -266534911, -267485183], [-268435455, -264634367, -260833279, -146800639, -253231103, -268376063, -25165823, -268435397, -238026751, 3623878657, -268316671, -267960319, 218103809, -268431743, -268435339, -266534911, -207618047, -268405759, -268435426, 1677721601, -268197887, -268433599, -267485183, -268420607, 704643073, -268434527, -268428031, -268434991, -268435223], [-268435455, -268376063, -268316671, -266534911, -268197887, -268434527, -264634367, -25165823, -267960319, -207618047, -268433599, -268428031, -260833279, -268435397, 218103809, -268405759, -267485183, -268434991, -146800639, -238026751, -268431743, -268435426, -268420607, -268435223, -253231103, 3623878657, -268435339, 1677721601, 704643073], [-268435455, -238026751, -207618047, 704643073, -146800639, -267960319, 1677721601, -268434991, -25165823, -268435339, -267485183, -264634367, 3623878657, -268405759, -268434527, -253231103, 218103809, -268197887, -268435223, -268435397, -266534911, -268420607, -260833279, -268316671, -268435426, -268428031, -268376063, -268431743, -268433599], [-268435455, -268197887, -267960319, -260833279, -267485183, -268431743, -253231103, 704643073, -266534911, -25165823, -268428031, -268405759, -238026751, -268435223, 1677721601, -268316671, -264634367, -268433599, 218103809, -146800639, -268420607, -268435339, -268376063, -268434527, -207618047, -268435397, -268434991, -268435426, 3623878657]]

private def c29SqLit : List (List ℤ) :=
  [[-2089554625371214365, -948083514882634013, -1700260454489088541, -1540522399822214101, -1310850923201741012, -2064371290993595357, -1020964644930250637, -2016071176016184203, -532060531412688139, -2063872825570808477, -2039079594591501949, -1946495081541963901, -188979532861656829, 2291470552160262823, -1944321519052744441, -1518876863206643869, 78667330578040327, 1710506521246823939, -2052870468019201309, 5498283026467165859, -1988492589719832653, 100900621823239859, -1804244640828788957, 14960527244893879027, 1704313631603221027, -935204681220754613, 6672148971213421931, -1512436543358833549, -1799203998893713877], [-2089641314990793885, 1990651249344418723, 5597531801155872611, -1715662352563299229, -1865375276193394973, -2024049781603997453, -1349052007800063773, -2071212546695207837, -1641087564991101181, 5491848128247134467, -1958431157711082421, -1579510830694347829, -667613917702426141, -990679039370900108, -2053217226497519389, -49509481093117501, -1429225372983357917, -1109978178440088469, 13069667710922863139, 3594852594612714611, -1827193006908381737, -1540174512573668089, -1069582622176920653, 2187703077523577383, 752592997574771683, -1800127333643922827, 108196546629414149, -1944898546833070621, -2016822034544104733], [5485384333487243235, -1846131076610515193, -1603054286328134101, -1998617214487413661, -1131233389533852557, -1671602296973480477, -1907571441579138557, 1943325935897851267, -2066560203791525629, -1074021854435667197, -1726975291479925789, -1112345888661290461, -1725530464707343069, 13087637295139777603, 5976321631817920949, -1967900644070584459, -2043681368371276253, -1879711564976552221, -58377109408163149, -1579996654432130701, -1601000825961007133, 5528573598621038099, -135021791546144852, -1980992131151543453, -1361392523917773653, 1719466141815122107, -2035273378261378909, -125921921224813489, -1107795614869298297], [-2085971454428594205, -120602418155654941, 1848465149465126188, 316302202568434693, 5786593286325941141, -1820131418397311449, 1775392798540285991, -1865512527706354621, 13661932094907021127, -1796906723975287189, -1550823797582847893, -1828279364312783357, -1934598736406671253, 1722101257700237411, -1700534957515007837, -1105136314843154333, -886683778726891861, -1954900363455547277, -1977584145483539213, -1943287564736099837, -1012092969794481421, -183770028645278237, -1596478573911389149, -2022283481459359261, -2016247715814498061, 757043516166508259, 5519077698522890467, -666284451142212893, -1318797217703480989], [-1971309984264749085, -1575089659875356117, -1060516332355023469, 14256560577057601091, -31593625498271933, -2015976923630206013, 302573185574268067, -606266337935998877, 1996892903717633699, 5856350888045346307, -1949681149933877341, -1537111705101884884, 2694815679662319239, -1848327220692959993, -1016626100595818269, -1832379935703004921, 6083452406898438643, -2052809119310499949, -1347737102414447581, 1883369234797206131, -1813390845439160477, -1968536371474049419, -1931435016800353163, -2071181872340857157, -95752974162604757, -2029103065748133917, -2080425138918884821, -2058461949363878941, -180302444192792093], [-2089662987395688765, -1069069708594408493, -166829432924067901, -1979523839829547261, -2031515926826430557, -2073256976897154077, -1871226846679470557, 45428295464491267, -1973363448155948629, 338330396110364203, -2056844193772089739, -1962065349106892611, -1667578510236525469, -1814921910543725597, 2180411216300196899, -1579369960062531109, -1916236798414195853, -1844743139682094621, 2765406314475867251, -402228998646526201, -2024018401767743408, 5622758483980707299, -1834518279762851177, -1020324857479137053, -1245949153580154653, 1770242893327086307, -1540202506096657309, 14990395430934010211, 6450478195861117603], [-2089669985776436070, -149216991011421949, 1787537472405750307, -1612761718124780573, 5546384929076249699, 1254750294632327939, -1135911017798627101, -2019682848428675869, -1967669020352640797, -2012978808852277021, 811643528286361123, 5727941889069017827, -182614168704357917, -1872090102588519421, -1949699097394180493, -1119443601271037837, -1847517207725657629, -410062444245043853, -1936316302713760157, -2036529481783227293, 1819193631848901731, -1744159702527777293, 13545552183634948139, -1220276271071372629, 1724427425852007971, -1916799370869776149, -1654510896663255737, -1529793882136596377, -1809728434766142571], [-2089207866892896285, 2417438668348753123, -650506996789736989, -1788691979502399229, 788655314934309127, -1989400121674805753, -1606073974740049373, -2031995427021455537, 3666865255239832619, -2045661007078442708, -1889158928358817621, -1524374429914978429, -2069359556076682141, 284725960117498867, -1981718156716376389, 163884228409049699, 5635873449501370483, 13110573923433064181, -2060831916259184011, -2067665496427439389, -1688662093456911437, -902470319672836189, -962777405401362653, 5510452081705422883, -2078638957439186717, -1259349811069935677, 2657272753214621699, -1674506399232812221, -1874690791177613933], [-1616229302467035165, -1954701697980413693, -1819762080970033501, 1747934764551952739, -1550778639684928157, -1824949461383096477, 5585539289126123893, 3843915934799670517, -1130247295105107229, -605811217433206397, -1589818768052015389, -119855397449447161, 13260745177715419031, -1126176523270768397, 2202447536112097799, -2022185954755533709, -170838826949490653, -1957252043377155421, 878047550910023276, -1347625128322490701, -1104762352981615133, -1606073988849681301, -1937567855877189077, -2023229955135025853, -1689057613110096053, -1847871197173296893, -2056446471265357309, -1965071947249915789, 5547683465627612203], [-195906575276179485, -2025086444944341917, -1960618264517469469, -1948539510868974109, -1835265074606344733, -1038213621684403613, -1807410616241035733, 14069612604637781323, -2054300846745654301, 1952000322570920107, -105117259104058141, 5730177758842341491, -1525165469221347661, 1763840390837388907, -71322759265371469, -2057378328237497821, -2018989275040374557, -1563710744288649949, 5993669953655623319, -68372599842109369, 1820255579689585123, -155517396142513369, -1600083360820457213, -1825765788634136957, -960661178420476907, -1122590191769101067, -1957703551812465421, -1591335173241639316, -1840502579509037693], [-2089612418450934045, 6056177681811253091, 13255143757025922787, -1815095402659563293, -1700260454489088541, -1958660523996219901, -1555315622196710941, -2052755107613979604, -1310865145717453277, -2076742622010871261, -1827654448529268557, -1071200828409071693, -1139321260128672797, 108297684518923589, -2016764692972820363, 1983253735140299683, -1005500988967871389, -130401731508962573, -2071212546695207837, 1704320855738185987, -1565640491561624629, -990686037751647413, -53193789925247101, 6465018573498088811, -192671065828751389, -1510588067824674409, 2306034408249622183, -1800128688169228757, -1943974760574426361], [-2082272697326534685, -1939061897289604637, -1788454034556990859, 2722274165159087801, -1487252305853257913, -1609772738896921493, 5640454905594355087, -1641412636961775197, -886683778726891861, -1504157684689850573, -1130337610900946701, -2040329426158531549, -1779529067316430021, 5530173969829069027, -1311515289658801309, -2014366054410129181, 316302428322652348, -1849720572196916989, -1865526975976284541, -1796912142076510909, -171236182590118397, 1720280775689067491, -2050168754419361693, -1969691779796302877, -1942828832165824877, 3602832554588155363, 13120428094372315619, 756638964608470499, -548155396195186973], [-2089655763260723805, -49393894933678141, 1754161967131488163, -1898967524944916957, -1977060399224266909, -2056858190533584349, -1711963595461239709, -1607000470049312221, -1864454198985362573, 1819449185624145011, -2024047072553385593, -1834576072842570857, -1363847036208301853, -1540174512573668089, -1124561900886849437, -1069532053232165933, -1757598413705976061, -1599823291968500477, 5726719204227913987, 811771305173982763, -1958424385084552771, 13335186727983633013, -1579597520313927349, 49016884504897139, -638948550161464861, 5630155772430608684, -990736606696402133, 1770242893327086307, -159482486782904989], [-2088745522255138845, 6924533099958230051, 788627321411319907, -1488176092111902173, 3666923048319552299, -1889130257573175436, -1123402427224959901, -2033500756145209669, 9423285135850879603, -2016446831034469771, -1688648096695416827, -959080454333044373, -2050898279173740317, -1128405140743297021, -1992126329168003693, 2417431444213788163, 13361185938214515971, -1989400121674805753, -2061583677804190457, -2053058295528344093, -1287654878400039769, -1609034064069492893, 164111788660445939, -2039534715094294429, -2071306460449779229, -1375911228736454749, -170838827057999837, -1732783495998589277, -1896431825356383421], [1697857060978294755, -1967900192562149149, -1846361345912523293, -2044129264739103773, -1610449994498511901, 13127382002407139, -1998591930015036301, -71322759265371469, -2078111595593607197, -1581383688345403021, 1879204521003658723, 13549101039939821827, -1907542545039278717, 5617343769070466579, 1947024467245693132, -2028785202046401437, -2066668565816000029, -1037809070126365853, -1073098971193893557, -1834602260662513493, 5729719026272066531, 1778631807178144507, -1112345888661290461, -1561890262277480029, -1725415781564774329, -155511978041289649, -1825751340364207037, -1093001037969495527, -1591335398995856971], [-2074875183122415645, -1788511376128275229, -1487353443742767353, 7532369163297799567, -885065572494740821, -1129876169280059881, 13366881265617304379, -1429875516924705949, 315840309439112563, -977825271481999741, -171006816304980917, -1990995864921374333, -1476785437306325357, -2000090938847002141, -1006801276850567453, -1939090793829464477, 2721350378900443541, -1609771384371615563, -1759743967687819997, -1533744129438844253, 1747194234282934451, -2044822782109108253, -2010681745577999581, -1849713573816169684, -1810782481209234109, 5507808048198015971, -1969691779796302877, 1709184504493120483, 46477601013042659], [-2087820832979623965, 14044972775192639587, -120602418155654941, -886682198447368276, 1848461763151861363, -1718180360432173307, -157135094427701387, -1977360197299625453, 5786131393196619011, -1943230674673250777, -1346806095493132249, -65211151667244301, -2012127249833697529, -168989448506970077, -1894640239885073341, 5977651281830992931, -1488176092111902173, -1903925060227195861, -2033511592347657109, -2016449991593516941, -603999772535330453, -1129322605883846941, 1944452879787927043, -1996796732862054173, -2052944515402645973, -662614590580013213, 1744293800312594531, -1376127952785403549, -1703309025341552477], [-2060080154714177565, -1960793449789515293, -1831918494082118101, 2004299448090458939, -1574224569713302157, -177479641233585077, -1476785437306325357, -770088046453723133, -1066176442100069629, 134017862532913003, 1732861550512453811, -1951501631945047261, -863900888836214644, -1910974010801107997, 76053209559588899, -2025231830660084509, -42683575686356153, -1133571314314636921, -1429821335912468749, -977818950363905401, 5554468623280046467, -2000206525006441501, -2050053506891250077, -1611606314652715403, -1531895202396249803, 13105170721767246307, -1850638037337466909, 5507981427437175011, 2182596517016879203], [-2030490097897701405, -1832379032686134301, -1575091465909097357, 6083474079303333523, -1060628306446980349, 1734703704928518611, -893490719898473149, -1344269517631266781, -46381429771545053, 1884265027532861171, 5555378864285631427, -1813390845439160477, 302688320225272117, -1732278261579997579, -1545750641859116957, -1961024622108394013, 1996905545953822379, -177476029166102597, -1716854278421520893, -102688143728966357, 13198578561550886819, -1910743064236446932, -2010552388411285789, -1133544223808518321, -1092480420527750521, -2000206525006441501, -1611606766161150713, -2044476023630790173, -1120191299453484829], [-2089670211530653725, -2089669985776436070, -2089669760022218415, -2089662987395688765, -2089669308513783105, -1142788393403416605, -2089655763260723805, -2088745522255138845, -2089668405496912485, -2089439039211775005, -195906575276179485, 5485384333487243235, -2089641314990793885, -2030490097897701405, -2087820832979623965, 28210547968540934115, -2089666599463171245, -1616229302467035165, -2089207866892896285, -2089554625371214365, 1697857060978294755, -2060080154714177565, 13060438878505140195, -1852949756998844445, -2089612418450934045, -2074875183122415645, -1971309984264749085, -2082272697326534685, -2085971454428594205], [-2089666599463171245, -1579368154028789869, -1128246210159878333, -2034539232600380813, -2060585845043577181, 5493590950803993059, -1980332942945622781, -1014723443828962189, -2031502381573371257, -873820529159115001, 13076851887384422188, -2025867554564555513, -1878393188564710877, -1478855151973571101, 60165530793009667, -1834519182779721797, -2002924608432564949, 1820320596902574307, 341566808574666283, -1245024915813075083, -2056844193772089739, 2003264590756836067, -1962093794138317141, 338766101749578851, -1667347337917646749, -41353431835879069, -868054540686418397, 6509542723334630563, 2209994048981708099], [-2089668405496912485, -1834515570712239317, -1608950986710301069, -2061989135906077909, -2075113580017185533, 16852069459672463587, -2034770404919259533, -1537401799271569877, -2060557400012152651, -1478046613242824843, 5493590950803993059, -2057768431539169309, -1983569355409924861, -837380863624875293, -985162283552345869, -1962092891121446521, -2046239616901889657, 7440379737703857251, -866654187273874681, -1665498185120834644, -2073256976897154077, 430238098676709731, -2025881099817614813, 2912075217618411043, -1877584085448635357, -828791367151457117, 414901260145938179, 2328296483167893059, 119342032358479507], [28210547968540934115, -1119443601271037837, -151066369562451709, -1851215964827717149, 1728357358772797987, -417459958449162893, -1612790614664640413, -2054676529979664797, -2028669615941647261, -2051324510191465373, -639013341622146301, 1819135838769182051, -1136142190117505821, -1980880157059586573, -2019684654462417109, -1604556906400845781, -1968593709628155677, -1249866327887848789, -2012993257122206941, -2063099846656940509, -135238289840875997, -1916914957029215509, 5727940986052147207, -1654973241301013177, -182621392839322877, -2003234791200214937, -1872090554096954731, -1809732046833625051, -1949699323148398148], [-2089669308513783105, -1902912777488494201, -1730950371854572757, -182066037463891577, -1845671441242110349, 7382124313346419811, 1725306964283991851, -1813535102384241181, -1601672896707784628, -1783858186632521629, 1703809748187699427, -2066321807330792477, 5538434761547607667, -1463467744498044829, -1537414441507758557, -1996291494509573963, -1121073096089034571, 2675817107724359203, -1478161747893828893, -1877584085448635357, -2077764837111844381, -829687159887112157, -2042980627265896189, 411433675362757379, 13166481941546149379, -1459216341071125501, -837268889532918413, 119320359953584627, -985160477518604629], [-2089439039211775005, 193474285225525859, -1310908490527243037, -992299277389289357, -532147221032267659, -2039072821964972299, 45891543119122691, -2060832367767619321, 1025317976386398727, -2067665496427439389, -1988489880669220793, -1803323563620756557, 1708012388705280547, -902443229166717589, -2035693281106644437, -948097963152563933, 2246542528048976939, 5510683028270083948, -2075250838140701213, 13071441236056747363, -1887316773942752821, -1496055817331815037, -1518826294261889149, 1710506521246823939, 5490899960532976739, -1674502787165329741, 283859063921703667, -1882084693314250493, -1982178695320392589], [13060438878505140195, -1602707527849816021, -1116669533444493197, -1911262974546233117, -173258912174808829, -1253536188450048469, -1732870185831742429, 5502881174262737699, -2044374885327912413, -176733724606585309, -1364283983496680333, -135036014061857117, -1376185746292270493, -2035273378261378909, 13095431657039258503, -1846188869690234873, -1999541903762928541, -1669753821439321337, 1736195538182518147, -1129503210966559997, -1112338664526325501, -2003291681263063997, 1819597731898504181, -1872314502280868491, -662704893121369741, -2046452049856999021, -1980876770746321748, -1949700903427921733, -2019684654462417109], [-1852949756998844445, -2007390926347295629, -1925126089433867453, 302573185574268067, -1761044311974838621, -1957078664137996381, 2694816356924972204, 877123087388726051, -1491598526051975837, 13802368375553863859, -1839282145153577117, -1102913425939020683, 7479301119346856893, -1607908919130781141, 56389113799157347, -2048530568938974677, -893534064708262909, -2023345541294465213, -605811217433206397, 5856406875091324747, -1596291592980619549, -1847864876055202553, -2009920276601861881, -2056392290253120109, 1898163360188573591, -1968767092284492829, -2073029444858145677, -2027369273356543517, 1729007530065349859], [-2089669760022218415, 1791235777999374517, 5664744253325283719, -1135867672988837341, 13182438263649411883, 2705407164540835363, -182180720606460317, -1951544863877727773, -1845671441242110349, -1936749750811657757, -74570004405572509, -1604555100367104541, 1724384081042218211, -1772870220912289757, -1813426740359766781, -149217216765639604, -1605371428055626493, 322663504913328899, -1783887083172381469, -1983619924354679581, -1846997069789439773, -1457829307157853181, -1119443601271037837, -824323239675710093, 5538409477075230307, -1773518587025374733, -1456072036327667029, -984712581150777109, -1537184172205750457], [-1142788393403416605, -2056453638961982941, -2023294859473031837, -1989514804383337757, -1958768885966439709, -1563927468337598749, -1889360300252892409, 9777498469062512279, -2064588014934034973, 878046873647370311, -1097364838777496093, 1820369359815283243, -1689057613110096053, -162914007329761789, 6494558059619884363, -2073061925246318333, -2039534714877276061, -1826683253774686877, 3845763507316959037, -605580496622762987, -134649522840814621, -1122593352328148237, -1844645613856676749, -1957714388014912861, -1288445240443756036, -1606129975895659741, -2023685075637818333, -1840502579509037693, 13185022694515948211]]

private def c29SqTLit : List (List ℤ) :=
  [[-2089554625371214365, -2089641314990793885, 5485384333487243235, -2085971454428594205, -1971309984264749085, -2089662987395688765, -2089669985776436070, -2089207866892896285, -1616229302467035165, -195906575276179485, -2089612418450934045, -2082272697326534685, -2089655763260723805, -2088745522255138845, 1697857060978294755, -2074875183122415645, -2087820832979623965, -2060080154714177565, -2030490097897701405, -2089670211530653725, -2089666599463171245, -2089668405496912485, 28210547968540934115, -2089669308513783105, -2089439039211775005, 13060438878505140195, -1852949756998844445, -2089669760022218415, -1142788393403416605], [-948083514882634013, 1990651249344418723, -1846131076610515193, -120602418155654941, -1575089659875356117, -1069069708594408493, -149216991011421949, 2417438668348753123, -1954701697980413693, -2025086444944341917, 6056177681811253091, -1939061897289604637, -49393894933678141, 6924533099958230051, -1967900192562149149, -1788511376128275229, 14044972775192639587, -1960793449789515293, -1832379032686134301, -2089669985776436070, -1579368154028789869, -1834515570712239317, -1119443601271037837, -1902912777488494201, 193474285225525859, -1602707527849816021, -2007390926347295629, 1791235777999374517, -2056453638961982941], [-1700260454489088541, 5597531801155872611, -1603054286328134101, 1848465149465126188, -1060516332355023469, -166829432924067901, 1787537472405750307, -650506996789736989, -1819762080970033501, -1960618264517469469, 13255143757025922787, -1788454034556990859, 1754161967131488163, 788627321411319907, -1846361345912523293, -1487353443742767353, -120602418155654941, -1831918494082118101, -1575091465909097357, -2089669760022218415, -1128246210159878333, -1608950986710301069, -151066369562451709, -1730950371854572757, -1310908490527243037, -1116669533444493197, -1925126089433867453, 5664744253325283719, -2023294859473031837], [-1540522399822214101, -1715662352563299229, -1998617214487413661, 316302202568434693, 14256560577057601091, -1979523839829547261, -1612761718124780573, -1788691979502399229, 1747934764551952739, -1948539510868974109, -1815095402659563293, 2722274165159087801, -1898967524944916957, -1488176092111902173, -2044129264739103773, 7532369163297799567, -886682198447368276, 2004299448090458939, 6083474079303333523, -2089662987395688765, -2034539232600380813, -2061989135906077909, -1851215964827717149, -182066037463891577, -992299277389289357, -1911262974546233117, 302573185574268067, -1135867672988837341, -1989514804383337757], [-1310850923201741012, -1865375276193394973, -1131233389533852557, 5786593286325941141, -31593625498271933, -2031515926826430557, 5546384929076249699, 788655314934309127, -1550778639684928157, -1835265074606344733, -1700260454489088541, -1487252305853257913, -1977060399224266909, 3666923048319552299, -1610449994498511901, -885065572494740821, 1848461763151861363, -1574224569713302157, -1060628306446980349, -2089669308513783105, -2060585845043577181, -2075113580017185533, 1728357358772797987, -1845671441242110349, -532147221032267659, -173258912174808829, -1761044311974838621, 13182438263649411883, -1958768885966439709], [-2064371290993595357, -2024049781603997453, -1671602296973480477, -1820131418397311449, -2015976923630206013, -2073256976897154077, 1254750294632327939, -1989400121674805753, -1824949461383096477, -1038213621684403613, -1958660523996219901, -1609772738896921493, -2056858190533584349, -1889130257573175436, 13127382002407139, -1129876169280059881, -1718180360432173307, -177479641233585077, 1734703704928518611, -1142788393403416605, 5493590950803993059, 16852069459672463587, -417459958449162893, 7382124313346419811, -2039072821964972299, -1253536188450048469, -1957078664137996381, 2705407164540835363, -1563927468337598749], [-1020964644930250637, -1349052007800063773, -1907571441579138557, 1775392798540285991, 302573185574268067, -1871226846679470557, -1135911017798627101, -1606073974740049373, 5585539289126123893, -1807410616241035733, -1555315622196710941, 5640454905594355087, -1711963595461239709, -1123402427224959901, -1998591930015036301, 13366881265617304379, -157135094427701387, -1476785437306325357, -893490719898473149, -2089655763260723805, -1980332942945622781, -2034770404919259533, -1612790614664640413, 1725306964283991851, 45891543119122691, -1732870185831742429, 2694816356924972204, -182180720606460317, -1889360300252892409], [-2016071176016184203, -2071212546695207837, 1943325935897851267, -1865512527706354621, -606266337935998877, 45428295464491267, -2019682848428675869, -2031995427021455537, 3843915934799670517, 14069612604637781323, -2052755107613979604, -1641412636961775197, -1607000470049312221, -2033500756145209669, -71322759265371469, -1429875516924705949, -1977360197299625453, -770088046453723133, -1344269517631266781, -2088745522255138845, -1014723443828962189, -1537401799271569877, -2054676529979664797, -1813535102384241181, -2060832367767619321, 5502881174262737699, 877123087388726051, -1951544863877727773, 9777498469062512279], [-532060531412688139, -1641087564991101181, -2066560203791525629, 13661932094907021127, 1996892903717633699, -1973363448155948629, -1967669020352640797, 3666865255239832619, -1130247295105107229, -2054300846745654301, -1310865145717453277, -886683778726891861, -1864454198985362573, 9423285135850879603, -2078111595593607197, 315840309439112563, 5786131393196619011, -1066176442100069629, -46381429771545053, -2089668405496912485, -2031502381573371257, -2060557400012152651, -2028669615941647261, -1601672896707784628, 1025317976386398727, -2044374885327912413, -1491598526051975837, -1845671441242110349, -2064588014934034973], [-2063872825570808477, 5491848128247134467, -1074021854435667197, -1796906723975287189, 5856350888045346307, 338330396110364203, -2012978808852277021, -2045661007078442708, -605811217433206397, 1952000322570920107, -2076742622010871261, -1504157684689850573, 1819449185624145011, -2016446831034469771, -1581383688345403021, -977825271481999741, -1943230674673250777, 134017862532913003, 1884265027532861171, -2089439039211775005, -873820529159115001, -1478046613242824843, -2051324510191465373, -1783858186632521629, -2067665496427439389, -176733724606585309, 13802368375553863859, -1936749750811657757, 878046873647370311], [-2039079594591501949, -1958431157711082421, -1726975291479925789, -1550823797582847893, -1949681149933877341, -2056844193772089739, 811643528286361123, -1889158928358817621, -1589818768052015389, -105117259104058141, -1827654448529268557, -1130337610900946701, -2024047072553385593, -1688648096695416827, 1879204521003658723, -171006816304980917, -1346806095493132249, 1732861550512453811, 5555378864285631427, -195906575276179485, 13076851887384422188, 5493590950803993059, -639013341622146301, 1703809748187699427, -1988489880669220793, -1364283983496680333, -1839282145153577117, -74570004405572509, -1097364838777496093], [-1946495081541963901, -1579510830694347829, -1112345888661290461, -1828279364312783357, -1537111705101884884, -1962065349106892611, 5727941889069017827, -1524374429914978429, -119855397449447161, 5730177758842341491, -1071200828409071693, -2040329426158531549, -1834576072842570857, -959080454333044373, 13549101039939821827, -1990995864921374333, -65211151667244301, -1951501631945047261, -1813390845439160477, 5485384333487243235, -2025867554564555513, -2057768431539169309, 1819135838769182051, -2066321807330792477, -1803323563620756557, -135036014061857117, -1102913425939020683, -1604555100367104541, 1820369359815283243], [-188979532861656829, -667613917702426141, -1725530464707343069, -1934598736406671253, 2694815679662319239, -1667578510236525469, -182614168704357917, -2069359556076682141, 13260745177715419031, -1525165469221347661, -1139321260128672797, -1779529067316430021, -1363847036208301853, -2050898279173740317, -1907542545039278717, -1476785437306325357, -2012127249833697529, -863900888836214644, 302688320225272117, -2089641314990793885, -1878393188564710877, -1983569355409924861, -1136142190117505821, 5538434761547607667, 1708012388705280547, -1376185746292270493, 7479301119346856893, 1724384081042218211, -1689057613110096053], [2291470552160262823, -990679039370900108, 13087637295139777603, 1722101257700237411, -1848327220692959993, -1814921910543725597, -1872090102588519421, 284725960117498867, -1126176523270768397, 1763840390837388907, 108297684518923589, 5530173969829069027, -1540174512573668089, -1128405140743297021, 5617343769070466579, -2000090938847002141, -168989448506970077, -1910974010801107997, -1732278261579997579, -2030490097897701405, -1478855151973571101, -837380863624875293, -1980880157059586573, -1463467744498044829, -902443229166717589, -2035273378261378909, -1607908919130781141, -1772870220912289757, -162914007329761789], [-1944321519052744441, -2053217226497519389, 5976321631817920949, -1700534957515007837, -1016626100595818269, 2180411216300196899, -1949699097394180493, -1981718156716376389, 2202447536112097799, -71322759265371469, -2016764692972820363, -1311515289658801309, -1124561900886849437, -1992126329168003693, 1947024467245693132, -1006801276850567453, -1894640239885073341, 76053209559588899, -1545750641859116957, -2087820832979623965, 60165530793009667, -985162283552345869, -2019684654462417109, -1537414441507758557, -2035693281106644437, 13095431657039258503, 56389113799157347, -1813426740359766781, 6494558059619884363], [-1518876863206643869, -49509481093117501, -1967900644070584459, -1105136314843154333, -1832379935703004921, -1579369960062531109, -1119443601271037837, 163884228409049699, -2022185954755533709, -2057378328237497821, 1983253735140299683, -2014366054410129181, -1069532053232165933, 2417431444213788163, -2028785202046401437, -1939090793829464477, 5977651281830992931, -2025231830660084509, -1961024622108394013, 28210547968540934115, -1834519182779721797, -1962092891121446521, -1604556906400845781, -1996291494509573963, -948097963152563933, -1846188869690234873, -2048530568938974677, -149217216765639604, -2073061925246318333], [78667330578040327, -1429225372983357917, -2043681368371276253, -886683778726891861, 6083452406898438643, -1916236798414195853, -1847517207725657629, 5635873449501370483, -170838826949490653, -2018989275040374557, -1005500988967871389, 316302428322652348, -1757598413705976061, 13361185938214515971, -2066668565816000029, 2721350378900443541, -1488176092111902173, -42683575686356153, 1996905545953822379, -2089666599463171245, -2002924608432564949, -2046239616901889657, -1968593709628155677, -1121073096089034571, 2246542528048976939, -1999541903762928541, -893534064708262909, -1605371428055626493, -2039534714877276061], [1710506521246823939, -1109978178440088469, -1879711564976552221, -1954900363455547277, -2052809119310499949, -1844743139682094621, -410062444245043853, 13110573923433064181, -1957252043377155421, -1563710744288649949, -130401731508962573, -1849720572196916989, -1599823291968500477, -1989400121674805753, -1037809070126365853, -1609771384371615563, -1903925060227195861, -1133571314314636921, -177476029166102597, -1616229302467035165, 1820320596902574307, 7440379737703857251, -1249866327887848789, 2675817107724359203, 5510683028270083948, -1669753821439321337, -2023345541294465213, 322663504913328899, -1826683253774686877], [-2052870468019201309, 13069667710922863139, -58377109408163149, -1977584145483539213, -1347737102414447581, 2765406314475867251, -1936316302713760157, -2060831916259184011, 878047550910023276, 5993669953655623319, -2071212546695207837, -1865526975976284541, 5726719204227913987, -2061583677804190457, -1073098971193893557, -1759743967687819997, -2033511592347657109, -1429821335912468749, -1716854278421520893, -2089207866892896285, 341566808574666283, -866654187273874681, -2012993257122206941, -1478161747893828893, -2075250838140701213, 1736195538182518147, -605811217433206397, -1783887083172381469, 3845763507316959037], [5498283026467165859, 3594852594612714611, -1579996654432130701, -1943287564736099837, 1883369234797206131, -402228998646526201, -2036529481783227293, -2067665496427439389, -1347625128322490701, -68372599842109369, 1704320855738185987, -1796912142076510909, 811771305173982763, -2053058295528344093, -1834602260662513493, -1533744129438844253, -2016449991593516941, -977818950363905401, -102688143728966357, -2089554625371214365, -1245024915813075083, -1665498185120834644, -2063099846656940509, -1877584085448635357, 13071441236056747363, -1129503210966559997, 5856406875091324747, -1983619924354679581, -605580496622762987], [-1988492589719832653, -1827193006908381737, -1601000825961007133, -1012092969794481421, -1813390845439160477, -2024018401767743408, 1819193631848901731, -1688662093456911437, -1104762352981615133, 1820255579689585123, -1565640491561624629, -171236182590118397, -1958424385084552771, -1287654878400039769, 5729719026272066531, 1747194234282934451, -603999772535330453, 5554468623280046467, 13198578561550886819, 1697857060978294755, -2056844193772089739, -2073256976897154077, -135238289840875997, -2077764837111844381, -1887316773942752821, -1112338664526325501, -1596291592980619549, -1846997069789439773, -134649522840814621], [100900621823239859, -1540174512573668089, 5528573598621038099, -183770028645278237, -1968536371474049419, 5622758483980707299, -1744159702527777293, -902470319672836189, -1606073988849681301, -155517396142513369, -990686037751647413, 1720280775689067491, 13335186727983633013, -1609034064069492893, 1778631807178144507, -2044822782109108253, -1129322605883846941, -2000206525006441501, -1910743064236446932, -2060080154714177565, 2003264590756836067, 430238098676709731, -1916914957029215509, -829687159887112157, -1496055817331815037, -2003291681263063997, -1847864876055202553, -1457829307157853181, -1122593352328148237], [-1804244640828788957, -1069582622176920653, -135021791546144852, -1596478573911389149, -1931435016800353163, -1834518279762851177, 13545552183634948139, -962777405401362653, -1937567855877189077, -1600083360820457213, -53193789925247101, -2050168754419361693, -1579597520313927349, 164111788660445939, -1112345888661290461, -2010681745577999581, 1944452879787927043, -2050053506891250077, -2010552388411285789, 13060438878505140195, -1962093794138317141, -2025881099817614813, 5727940986052147207, -2042980627265896189, -1518826294261889149, 1819597731898504181, -2009920276601861881, -1119443601271037837, -1844645613856676749], [14960527244893879027, 2187703077523577383, -1980992131151543453, -2022283481459359261, -2071181872340857157, -1020324857479137053, -1220276271071372629, 5510452081705422883, -2023229955135025853, -1825765788634136957, 6465018573498088811, -1969691779796302877, 49016884504897139, -2039534715094294429, -1561890262277480029, -1849713573816169684, -1996796732862054173, -1611606314652715403, -1133544223808518321, -1852949756998844445, 338766101749578851, 2912075217618411043, -1654973241301013177, 411433675362757379, 1710506521246823939, -1872314502280868491, -2056392290253120109, -824323239675710093, -1957714388014912861], [1704313631603221027, 752592997574771683, -1361392523917773653, -2016247715814498061, -95752974162604757, -1245949153580154653, 1724427425852007971, -2078638957439186717, -1689057613110096053, -960661178420476907, -192671065828751389, -1942828832165824877, -638948550161464861, -2071306460449779229, -1725415781564774329, -1810782481209234109, -2052944515402645973, -1531895202396249803, -1092480420527750521, -2089612418450934045, -1667347337917646749, -1877584085448635357, -182621392839322877, 13166481941546149379, 5490899960532976739, -662704893121369741, 1898163360188573591, 5538409477075230307, -1288445240443756036], [-935204681220754613, -1800127333643922827, 1719466141815122107, 757043516166508259, -2029103065748133917, 1770242893327086307, -1916799370869776149, -1259349811069935677, -1847871197173296893, -1122590191769101067, -1510588067824674409, 3602832554588155363, 5630155772430608684, -1375911228736454749, -155511978041289649, 5507808048198015971, -662614590580013213, 13105170721767246307, -2000206525006441501, -2074875183122415645, -41353431835879069, -828791367151457117, -2003234791200214937, -1459216341071125501, -1674502787165329741, -2046452049856999021, -1968767092284492829, -1773518587025374733, -1606129975895659741], [6672148971213421931, 108196546629414149, -2035273378261378909, 5519077698522890467, -2080425138918884821, -1540202506096657309, -1654510896663255737, 2657272753214621699, -2056446471265357309, -1957703551812465421, 2306034408249622183, 13120428094372315619, -990736606696402133, -170838827057999837, -1825751340364207037, -1969691779796302877, 1744293800312594531, -1850638037337466909, -1611606766161150713, -1971309984264749085, -868054540686418397, 414901260145938179, -1872090554096954731, -837268889532918413, 283859063921703667, -1980876770746321748, -2073029444858145677, -1456072036327667029, -2023685075637818333], [-1512436543358833549, -1944898546833070621, -125921921224813489, -666284451142212893, -2058461949363878941, 14990395430934010211, -1529793882136596377, -1674506399232812221, -1965071947249915789, -1591335173241639316, -1800128688169228757, 756638964608470499, 1770242893327086307, -1732783495998589277, -1093001037969495527, 1709184504493120483, -1376127952785403549, 5507981427437175011, -2044476023630790173, -2082272697326534685, 6509542723334630563, 2328296483167893059, -1809732046833625051, 119320359953584627, -1882084693314250493, -1949700903427921733, -2027369273356543517, -984712581150777109, -1840502579509037693], [-1799203998893713877, -2016822034544104733, -1107795614869298297, -1318797217703480989, -180302444192792093, 6450478195861117603, -1809728434766142571, -1874690791177613933, 5547683465627612203, -1840502579509037693, -1943974760574426361, -548155396195186973, -159482486782904989, -1896431825356383421, -1591335398995856971, 46477601013042659, -1703309025341552477, 2182596517016879203, -1120191299453484829, -2085971454428594205, 2209994048981708099, 119342032358479507, -1949699323148398148, -985160477518604629, -1982178695320392589, -2019684654462417109, 1729007530065349859, -1537184172205750457, 13185022694515948211]]

private def c29CubeLit : List (List ℤ) :=
  [[42802089071926230587712794505, -10616760034903797836352998959, -5360043565901420093123145863, 26788067227225008861818845657, -3339609470632785332780495191, -4599656791932614607944967751, 52790660628911792411018466809, -12245698670918252134893927079, -5208083541472787880113296727, -10010508900707917967521541911, 2793080524819841662081242193, -7890716008366030237033565243, -10880820944842975634466432647, -7374013626832475034227584186, -9355577224473280202249740163, -13441582943280607761760510067, 5654195873871716220296697161, -9876198642566505433670878223, -12740797071888762555506970287, -12027941301190678324944192263, 4973765129996484946751264621, -8789250341515263894665308763, -87067496789665151079726901, -10850045148309051703806082339, -9987885731106435621075551239, 21575474330516491915914317891, 1232806072360170242967138883, 8716790458117298324156419393, -2644671860113727765500271311], [27984590864891043266279057145, -5965792063535275947302159311, 3314074281213631983881141473, -4421177533365361638643464947, -8868331279631273289189412039, -11595434133395931020587363279, 3147330869070635342914239461, 471705371392707522955063709, -12539536432141830421245178583, 4004941315232634895359329081, -9835074743927572340879564903, -9376254722556786707343574922, -10735793321437040587137634763, 47169674744610649827798425981, 16926943454637705579078700273, -11116436380824743094953373443, -9322597866325589945158369831, -11945669340163511278678900967, 22023204626539923520186965427, -2160680861123926949131141127, -8544161352319505375304459991, 16324210887649817524105681123, -2628889856272304415391985629, -6165541121300406598705720831, -6331274578782831659612510431, 8583240387571393562371506089, -7403154272509930206388752143, -2096008070661113807669446103, -8898108872535207741607096519], [-12299686504098036368929714695, -12670542524388821109550279399, -11897224502654668645543537943, 16835213543964998299654060777, -9423004974661415686183409251, 2062283321437655952536098589, -9367462826027949706336479751, 18358280477119472331712777781, -5413396842430596093891588047, 8162477024374403162591803454, 19683058561786394763120969073, 8668443157105366552616066377, -3313638453820456430681502167, -6212665052942230244464904071, -9806880923199251862441001493, 15015567509243627625226865713, 2186008686985327100753072921, -3298457923013678287624524653, 2939549440826938293663600043, 3555691289482435652079250657, 55275416725392007873479691481, -7509448196116438383329974343, 2208816441545557492227459689, -9308916380902104818642373079, -5647021569305660841277281979, -11676647360531434358954856799, -11970886014043073876064422087, -13882025094815945336266683227, -11252901036312423049479183571], [-15127771167437530525445104215, -9430366118122895568636373463, -6788145576105380581028603791, -4642181676692066126977581151, -12637446167451069809657546087, -617951763729664035708814007, -7853782006996141636585070087, -2916853340665469738008852178, -10214760465459393597115313839, 5814841295229779442438085873, -3698198571714166199561597149, -14393705204341886634397549951, 35160994059004576644823721, -13505457863100300036023511677, 7404325695523517667538459859, -12834439158116443815546491719, -6260474572657734776148923123, -7425213425747817077768882311, 5736380289667820377164409241, -3306575411977105979242185091, -493893599501828813266573403, 15770509693315164665057779409, -14265088987375166405489960807, -8014144370797116650588550623, 5257098712369779594829965577, 29367238777816083823681348237, -11616158429284458806139112819, 67860150281002348196193112001, 28796902138290138469788613573], [14661329246797905954609463545, -9899826613233145056397079431, -4622110375431006178373929367, -14270584376173650478212371687, 3017266625056645057316060081, 64819067089287846436635394166, -13216845012087422138453974669, 7605886865843911585173035489, -14943604870114088312378223443, -8060366087158179744829763149, 18656110746687621281209427587, -5701847076821506999198165787, -10310309223777317002058207723, -7720628126483752978301188999, 23125829938158936366299565433, -12622870948912758564044265503, -14193578940067113142298110351, 26426611985443594010502344893, -324919238132497430745536483, -11547934787876253831738496967, -10045193636306955399356484211, -3983286377159935795855069967, -6684136125667039035013794559, 6081107737008847378130998649, -4596257518201919685441073951, -10089311285587339195684599031, -4949624006064394742200231703, 2727878757544186208116472137, 662145633426781432587805001], [-3131203203710364703110837195, -12165132835319834836487456599, -8318498367079416486685322093, 33443722600206586405517912002, -8314686538214366799415384051, -13925542749155706891391109461, 23116360972341502935198128699, 13899765018479831531567345081, -3647894388265381314017769647, 10040606347492024525172382029, -12441228402099656180716595027, -5802039313393310009085222023, 54175571598274452797449266733, 3811850879404212865770329129, 10825839405854906699127722857, -14216191122524121608975592887, 8843745941303286615037861721, -14599745993122870589909438303, 6300529955591635627674138193, -2120218188696382330445376743, -9965265794967632035917314719, -6001372641580187659730712743, -11957721016510289356589917111, -13447276957280837112047728279, -8343511729299165478069965679, -8995638248274942771312469999, -13903958207491447117671083687, -12178769492886080612798732327, 19017902470923553891862942129], [-15853624823838450063181326135, 3489611694763233566816724868, 660880294939180301575786751, -8144066372972940024548902039, 2483359385278937474378825557, -12457430102126845707149044823, -2710497949065332163329227943, -14068501293372552020653485767, 6388302177060306208807320929, -7499081884831488966584805503, -12360109861522882037534033911, -6102444957882844974853961239, 4078401167341005898406218769, -7415824447035262457829424703, -12959320021404315546580171399, -6388846097378629815160134391, 3008839832841235185189001753, 16066233913420696384936393721, -76593343031856850325689951, 48974002780368472951818686801, -10337985177036937871437818167, 17880360026087393126933119301, 3517590131070091666625603977, 3675890846126918701057189753, 20065678922101066794541487053, 2500303925493940548093707293, 241853590473167416990977209, -6408633904385627921469882061, -10248348451479679805533135703], [-16096007121317716439262972855, -5906795747075489793803018311, 2892808364387057141693387473, 4289910176218791301411815553, -13033244488536843371013328039, 2442475163568717501057586721, 15605216248113406375329379961, -10725803308004015938861292791, -9957294231246463365145090583, -8849224627376016441521580919, 18809252342942174110334835097, -14725835082090985457794551047, -11686388146213665908741226263, 17064289644456973110416819981, -6024667578690299621680897727, -11085251106452868629612386943, -4427848184166803244338175331, -4712106501642237515076309467, -7894879208129088495032548823, -8172044381486204720742691127, -6254674672555929132432897991, 11601839022615600256653427873, -13633341270879683272320036379, -1718164358226664617542323081, -10337366564251655432745281431, 16143859709547710610473815589, 50171389529381069000557430107, 22344521181376791551710954147, 3875375195734340438027156606], [-10490760570229754163629914695, 1439219028571874134462480001, 15254586063861632492708252857, -10100228334666146334672464423, 45725798078635967977708379849, 6660391393483115398493489189, -7697767812476947996816047151, 11521866307781616763981082681, -11778374639881800719545419347, -7853571335104220391676368571, -286239464185587037339897727, 10281741157001810689707085177, 354557328758811293685631033, -2001268619133273360131644471, 5898497427936716321269322557, -5571262584499095434526498587, -9350196248230684907831469679, 2863680843587608970905092397, -1322152447964789488999039007, -11468408347845741468918297293, 757437820700556703552965881, -7036751870914155503831615543, -9359974051247675403934256461, -6439142477667656536224616429, 16006469143282869749796332921, -11522711526317356669111171399, -10837810959631411822719155762, -10160633243557529946241446527, 16513009939951246689879208529], [-532255268496337142191058955, -6122605988752083641337872131, -11426913198501595839327858767, -7228665272216258477304740087, -7089281360377152385857167719, -3305018345190879797289634759, -13246685437608523144127641219, 357377314593092059747943789, -2305716607013397073996433543, -8095800355888492757656675699, 8558618925000365205067133737, 51937795733772722554221771313, -12280463039549333193301579823, 20865421513865985773460260201, 1269975791908592344221856033, -3823832919116460186074725853, 3470673817770677609526801449, 20651142499327561166683651993, -7452653453500784419340567333, -10275927200440891155383798117, 32834318685882639949917102089, 3289282634393328019529356633, -5651111507245215140826659359, 2317608578773985486537994449, -12172973421786591419249045026, -5975355816248816824624894231, -4927649085019937062466358803, -10983662054418705644956255463, -12655645163917494863600904799], [13267504186906010172554103465, 2439859903577369710299348013, 19107330157892859712147860641, 6716136852180359580761842001, -8930431219971900056183779463, -10178065894945342752638477543, 21144396166235028020462293537, -14184659129879760567094545647, -8991670035183204528911847511, 16370743440551350466121477577, -6226288941732171108202108951, -10093310277648560886902001949, -8038973535981845895800039071, -7543040804457349538746464623, -12669554968162785367709156509, -6913497922858954840246525381, -2735896130831961543078986327, -9258483033142979623871330839, 44500853344921233653239316909, 7978324781850182470667432441, -4625126534644666652461005047, -10389468138658311257433239059, -4206685267135076972350669118, 3090204955634629784580015673, -2064614531413150678453074527, 3781076167220919093223005313, 1037537979926569921802234969, -3211760802986975595253169851, -9172440767261514720522509123], [-13988292925146652669426479255, -10538422040301324963317486791, -12277586044914200885838138887, 6125493742827625348110461593, -9460296172337551434083337559, 14903631190374721171655773001, -1140758744090334647475585559, -6187349071054608814437177421, -5067620193421568739945633023, 8995906249673299378483668161, 8615370160131920787166396807, -13513461171593738980367332757, 13051800676281361438102645897, -12882423449658646009297615939, -2165039240057721028930047587, -13374070394794083996906965183, 2396241863916210773218029089, -489787393793577032243325527, -10054899386964232094882923463, -3481947620243847255373532987, 14768443518596355548909041754, -12230064841441340545722136487, -14249135249865543624916786099, -8085439088002786374124091911, 20213448335236016293864172489, 44953794816239754224692070609, -11242413003599219729383998383, 19025645636156625319417724857, 7379229841847088543052610561], [6319337790149335597293802785, -9113639719726966680683039063, -2470825530447637231391483491, 53280422949261354976708947899, -4557137953733695951299181487, -13644532466778497251522849907, 2751375310271524901885294263, -2123926328291633720213736653, 1502766184266940595336182361, 24797227779061863097685327473, -12506308797481428137649897199, -10671048920478722561487139651, 5121172399395168919936354421, 16390567274409123014141811673, 4506443624083296191562602909, -12690416446125321174596860519, 19017408631678304008308484777, -13963012544650574070605181511, 5765786189818406152892409566, 6250324192836989502739161209, -11330367428140040590844154503, 499943573694969353067456209, -8832196672433316167019608207, -11144460960848966936777731223, -3538337940602075582797917023, -3606286274306234248271241863, -11799245233262336400951440119, -9060184500006914063172393799, -5150848181612915542273979327], [-15982295493348589848029502135, 3281284423339870749986903593, 19708066431647969658715444451, -12612071868179938953321518089, -14488782743849651659879999043, 17416432577896783255224468577, -12698411794489067092443118043, -8673819522686097541904706167, -13012084918566423144433560271, -5989140932789502282130456103, 46417762721572797261466504889, -13568464186220095679446678039, -9519804141173797689261410431, -8921768919872503857351776303, -1839676255329102643417488199, -6489411430693741543219915591, -11317993170001092514100102522, 4975173915911178054491285921, -1267324520540104700853864151, -2355795837825756772058902999, -11176339330116654463191392567, 9811931815485615169610347001, -11306881051598372655409338623, 11896989448008701497969170853, -5550533023566307612563955847, 4241007532784590369097371393, -1794875415158710993991417491, 38798889345426876521080788989, 12017936343931129109366816947], [-14281696484964141917175735135, 3074159346461068272424911793, -8480589805454414848373671399, 1455455764080129595717199561, -1641808286943594141646686743, -6712228478444233766707953623, -10935075786522527925542175743, 1269975791908592344221856033, 11565892905387638199528252329, -3881116664370268259398574303, 2488329351624179016910772489, -1599122504873912989297069639, -9711416599823839903781533831, -1998089657981551525768074503, -12616909980258492059241344674, 8145672647216267952609264509, 23029594022712802226927820553, 49381242746987562165516329321, -6551630399820092243030095051, -6270157915917640393591861099, 21064905090419805041695762633, -7267422045896131077917861599, -2643023847025417753868170823, 16793952130769186920378806553, -10914226502306079378152483897, -10740108703577189373482734907, 4357497191218373544114890609, -13458717411495810860501927161, -12923335913110266862567912253], [-11939627793945356500117513335, -5812796106799872361363487447, -10294367729854804557311820079, -3351738509172674870808261919, -6665839374023187830230158503, 31188875399934893314656992017, 9214708065039555930994469497, -6379849023053094764998819907, -1835453194826150434514676391, 16948533268039250078331416737, 3741057436113176938586992469, -11835207716559550362146541619, 32828748569482680130959579374, -10888624734922752167909056463, -4922124439573261333624502479, -10982463979220208663969799111, 5124759494583846131891592013, 7844856426869775611917936541, -8979171288571693914244068871, 648061730120468984190315221, -13702586015835972010100253557, -8889265572494564026141552279, -12539366168726835101623451183, -3625122219720002788743596237, 52352131254831110366425340563, -12111291868478297379597684647, -8078296963001731829087097511, -4826296245250528542944585431, -2232242700984218048477707463], [-15697313458366404958118751495, 18857362708817361955921563641, 48199110121808423646272287837, -9386012262425290262026213643, -12936670820155171392888779791, -7932697851632055775226761351, -9980667925836312732079325791, -9448394314413757269731093479, -10209679119327131940422329427, -5175913936917138286228859011, -8962904461226143245555380882, -11366302687841251564750867043, -4417015705350795503405443847, -6331200327370536227021759911, -4147718798036609049470737463, 1302226893147897688742435233, -7043962960738705170046067989, -4220171210764653509372214023, -5193619649586724311065377487, 4980464387464452096655959187, -6340911356673055740093194029, 4029193615720427903059584937, -7339591432113075965138286751, 21156810748827392643068037761, 1878613050479290245187576361, 8803936156998775551342493241, 3167731021907845318870068433, 26923408870225903541523054193, 6831890703377042311998382589], [-7611956970608163494937381195, 3187876246662948522471622301, -7113930390824767590802556543, -5286160609752013076879310323, 1036187192153242383666373049, 4910657731198232166296812889, 4998542890884090911544100049, 1357998444536386091295058481, 8797521601226442022087033678, 47783739271619600133723563129, -5781410532431461234435559327, -7584868431828455916144994223, 22542841738053751782592787683, -10384697203552968437610759271, 2123950929614952906825709657, -6424540904842500158131911437, 18976656221638335015519513371, -5140528447714847716145655503, -6451402957718605561534699607, 15912417470307673992756721057, -11230545298111497883415584819, -11319725087102441737773637943, -9174887744600788968414453511, -10453102629041403522994893379, 2208095958543724383405540221, -12863127065649574683727268599, -9638766921749166599699740487, -10581457128833280864551929127, 3204622627922557135015499729], [-799389018964723940908635615, 22002544496956222960456904257, 758530053087440980911524249, -12927740970976440614614969711, 15781449587950189626944265193, 25056445211078046330934188073, -10981057610697140295761491682, -4112080227498953559155490983, 29206583143977537180342991571, -11878827470873757070515778247, 2755306580859696561233895161, -6583965911447967072720031261, -13137894896455098588692322769, -8252421300248483112618648047, 3808933574057921962953820649, 3097967015596733188701395141, 44909142916597567921913145997, 5469935853558735262275169529, -8186790831359397075728835799, -13765115140612421839883999551, -10034554054064600737117585583, -8254509159515373305027494051, -2703293434264525148500572227, -4897955855397744558746913503, -10360304095352461726519917803, -10400134315313119529545823543, -3139770377990414586807917959, -5380598250618550778921196439, -7050435512068918434879675047], [-16266405851657417687168021175, -7380477661170054853465796535, -13235895472859272976120013495, -11992394108685070877971177695, -10204487056198052755103033340, -16070362956817291980523290615, -7947830161022192917206910215, -15694364519942395322987403585, -4141893414281895267601479105, -16066482588832832638999209015, -15873476503906175579582852055, -15152740493200396259396788695, -1471135399792782785447693655, 17838246268359000130536094485, -15135820117363224067538113995, -11823891654051597973941286455, 612395919643198377411219765, 13315657293029392189740360105, -15980833326025120311422307255, 42802089071926230587712794505, -15479675479481576421225451335, 785473825538225312619224505, -14045373701673438682366842615, 116462142202666560456503366265, 13267447949701277459601056265, -7280220729527073379536113535, 51940199002548247726493944545, -11773756158579515647857314055, -14006134178344753855156962015], [-9692056063115965640773765185, 48584879114226091924472949433, -4628671675919553919542491794, 13270615679084309050309885091, 3037450510298512616862772867, -13650469013535632801094850163, 10946561342917815664458661117, -746624462544797816398051127, 20697493597593825108842922749, -2543360975979117942883737743, -11462806553136677957572877791, -3154841941645280626301444359, 19255954538645620976047018289, 1248165426949676475167404057, -1961615212467999395431863319, 16158800792947658593266348329, -1370575812237972067989853007, -14710547349067286297618669599, -4764800860528641072619725031, -8908765823531393644282064119, -7333589727009876056991618527, -7396364620297227725851907119, 1589560847667876561475430137, -14495798551801333536400468007, -12162460743336607548544487207, -7076923236261247516352405267, -162639754607161959022841071, -11445706977033480932398598191, 2879137503725867487168326557], [-12965284130612978851615187580, 23823017064733200286036643969, 4880471122040778286397589433, 7866455361669573589226927113, 24041963880014570991500921681, -13909757685898342609588277359, 12383667089817240416680388681, -7634472941926702339851595111, 63525277690891218838773899257, -8265805861611110538797715799, -11767696606638544256908510463, -8693658514705625373065197487, 2097911334601437476923619977, 7327041716143952741515903601, -7599823794661228269494013767, 3777862738550621184929064697, -4136539678082237826923236951, -14964359918419543629654172307, -10079779078722391169263817783, -12018268495484462084863584167, -7606178597816639741155941811, -4413472983342609171610999667, -5419215635758057419723512959, -15119261779926310693107715951, -13929099779985248271988958551, -591810467734754504320321381, 21400664053854920511641037997, -8316241850642625686969458163, -3693604250348101884723779149], [-16060465235385795578799051255, -6388846097378629815160134391, -7803210918584332499140712087, -12205657891350674203006315607, -6891969616001806015459409959, -10676806425166917309881611399, -9488845560794503915919954959, -15164304289049952928540110271, -4939494705285825853685596823, -11882293970606591623252035739, -6942584855501859384172806743, 18299616292496615692575024793, -6094339765386602172099184403, -11611217456399009520441769339, -14606114471962941062508432287, 106609890507462549454053119017, -6629218847744769776375625511, 1742244857925315690710458273, -8170149904431052157873722763, 16353798464355527632325332813, 1439600385467264880677899529, 921700984869722144098837063, 52594125431877692740525201001, -5374317038062342173954468511, 1899411586402893701874544139, -6825913963073302209241201741, -7552030847059602327350237183, -11309176326836235475983162818, -13243430324794835933994872839], [-14616294010066736024376090615, 11330709134666311707404695957, 9397892864674808303199847649, -2344147490530617893768564311, 33609254189612309851598292493, -2070996582309482688581318627, 1770511076825450526972337993, -11678476494381241978092560783, 24103852978313011223870213921, -11968048726470030913212461447, -2724676756025628712425423739, 17948119707131306551978317389, 338163964049503108436975081, -3623241840023539013252885747, -11388753180001008382110406951, -2468294741308118898946474759, -9259387112045532015276743303, -9078271791800063748364703821, -12576640781633041750956822199, -13935946659661456074022455151, 3277783720419385326885481867, -8995553890111578528689787901, 50013935904905188725249333073, -12309329422698990459086195303, -252536710233217561788808103, -7756690447182937793582121218, 4260455939377704240447666641, -10112559219030840342349253839, -8890833624460916787160084247], [101756309995493006142001699785, -7310623984121174388312516263, 858406422287452877243026109, -5060558909306591967089300251, 210687468800805218813057713, -403647699629082214968990707, 1525120478281833073376567713, -13360348077444238647118222103, -12874866460922816053935107239, -12409011623253531316271786327, 6917385533384623489577639201, -282269470536718383246011551, -10265416336465726042987224679, 821937061447443589598797123, -10873580842413632208126342991, -11788065020251434334115891119, -9876309140318893446680844173, -7220925578849549997911157661, -11782641636933752604282925159, -12116254808436000149770871191, -3653727238347397241088916703, -1660315599645622116719624191, 15478274814218981807791332493, -7300757857214535138641524298, -5879503103979409702873999223, 274710836382789760921733437, 17798930309182371218988094781, 4128215032100346752819020601, -5651154563509547976989713127], [-8792762542433316154805315415, -11076695567002334553979342103, -11532947570089496698784895271, -13687156753366399501326359431, -10589412930540567874930478447, -9379456728482194533700639967, -11779432601963397799517123447, 47181199342870353660365045857, -10465731498937210159486606759, 1656651388564043964396290563, -3880441817252215413760346119, 31453459818171308911615981769, -8983592939563754934908543149, 1059812090796773912585331763, -7580667817342674643617200371, 45296982582841479630222727961, -11173149841813339658079230063, -5215330945444271960380126891, 19244171104160428225756578221, 7910771597929595245067136929, 7804806646612439288518121257, -144472060977135833191500946, 20069035693442201593707140233, -9793612436865027634454085563, -2789489254485538196852024363, -7782430610674751652606992903, -11396012556975281998064691139, -11848564492074155221668638719, -13785529299105560008120213487], [45589950081227769825397441665, -5518631590533275694088416047, 3280864464656067641928181721, -12489349987189159994156699119, 22188520932942461199370023097, -1548960881288982631200247133, -10593758959688809817793616403, 27179875125341016496752952993, -13846536506677679755137851941, -4614688835342004835395277913, -5453341514050379723256843331, 4615267997297730651323735681, -5179268516692557148344359551, -8922557572039851847355691863, 53920781965510049142808307321, -9971578256392439371527271411, -12457943264673777511935141587, -5067365916748963695385102159, 6096742145302020167118157829, -10130585445139528811861806354, -3950852554779861555639567407, -11315816387841778353483605479, 2402458878023735560901863417, -10507207371015348600175160087, 5423778973662896653493942713, -13726789926674848483037584247, -13129100060001889647370820311, -12669164934099750809603254231, 395257916907140947653710137], [-15441743591295205846443386295, 5473098013752366597960455231, 11526695786301627164599201717, -8563451813303092129582183463, 9109287031296562771795696619, -9041436422726952753108719341, -5778244498607845070681328631, -12094188831452685467023615939, 4794885126302708672898334093, 1097843351654738506093361849, -9240565332515962421200009187, 1833313542304327831145402137, -5139439063842414694748785127, -7806463887912448816727027551, -10071524730333786007050241583, -5397102059177739350948377847, -11470818639434173849866191599, -10766150648737884806744926418, 16001869500223770339139120633, -3808304434756060238364326183, -5983910982742680816603248239, 47406958349069803261421406817, 18858678255758652316521164009, -5963875600775554787625980599, -2613256804487264360615581999, 18035989460561191124448062081, -1726030091464866804581136647, 1834061760180786540160686013, -5066172743839916904267824551], [-4714219008351663027402618465, -11065666484162943288477746813, -13588755704176961159885351491, -11358149156394349584327499351, -11168784428780119384153081487, -7739806105073360398675881407, -13977326450735427510765256487, 38235783786713230182192525097, -9188883339563983394964148639, -630265953380785673520078527, 8020830425719893998495801, 33054347188752438239795303849, -12714574278772794283321797079, 9798598269523142744088609673, 25913847788445017569535635409, -9980924616184966100545962394, -6203172814172125789866169223, 3215546269329396763346477489, 11242592788430451850874840441, -7495073104396277091393208291, 15893061106966368977256131497, -2724844613829971819180192791, -10005495881328491825046498707, -6461235021962037625835360723, -11101520284129304484398040023, -9239240255720420011269945863, -10340642491315402632913028869, -12655645163917494863600904799, 44992427127763113728454752173]]

private def c29RowTotals2 : List ℤ := [367715174680801106059906774650691238980, 311444096896707055382846501606761180180, 332523887772182825868184038933033768580, 315032038356239388538442313237358703620, 349277363306820056290278918730689638980, 375179136278450794053049328669082825580, 315677335342801840122363152772541257520, 323376977351483455504215138323919451780, 317980662153950625996658605084529382980, 331615547304255249607000613793674966980, 321337604122883135529187996591133654020, 317109775810920319567670208748837187380, 305105438631092013158303278465325186020, 401678144814854268286982353547232732820, 317562167087852912111601565556542846420, 335797382778707820828475747708898610820, 331137704943291917946779310651823963780, 295775668482356510687198582157141067780, 304124434157326518436999972718129951620, 1097502702817455893224267725501575028000, 312727327061374280191796372176787351620, 449634262345681406541756441573495667780, 902046360948792379948791582319316585380, 327916946136557294501146103345294154820, 299226123251132494138473930967239892420, 439529548333009999109314014582643434820, 358942437058646413499591508354502907620, 301597148907316706818270447543435542580, 394680559139107198805705660365189967620]

private def c29RowTotals3 : List ℤ := [7604540618247728993329475871540755409477988010837227574920, 5536582695065150995389548440348056017435934569540848291720, 6055444455973156634628866231347671462983144846160613535320, 8490749023322361647318475248627418502044726072303789953080, 7897030530539866155888768749453430964086912248406819480520, 7556044203456969292948947572905913551304790707815177616320, 4937492826489606611597503433410076402220656609156466184180, 6122590628446773882634922307707042357519722719083691307720, 4440646345852606146073893049819520634566985003827901707320, 6116278309322326610608825994443856282220143304367933986520, 4650988802580815118588222893275924135634257177338594986080, 5457043999617744404081406558712348276669852573751969021920, 5783732247183787925462311025227178393182393227633042539080, 6675406614890866883676178015556811380305891526305896074680, 5376102500191612527082691952945076650113455127822966090680, 6809135692718877566809768385277385843098215409002678841880, 5391221318508995911179299940859598696101726497909635912920, 4826668164527954934947015941031755207349043878955269639320, 5784105295466237669471338230764973332908202571069853268680, 22283699958889567031846315278844021457513074232518463814500, 5160233832750627590697532527540790450136343468116658709480, 7809969298495309297660617368498470332038824214914248914020, 16879390759937305644906565007567395954771129956915987110920, 6436859437256711032304557967604695744516999817493785026680, 12490819024082395179635455774134722044387896227028444299080, 8066268945851806843659937736108825001132217272910120125880, 8130118478009418582155795130412557309875817906446892603880, 4706480402611243621344598753799130536146749717261413424520, 7639846698438658123742845905799448794871675000305834121080]

private theorem c19_cent : centMatList 19 18 10 = c19Lit := rfl
private theorem c19_len1 : checkLen 19 c19Lit = true := rfl
private theorem c19_len2 : checkLen 19 c19SqLit = true := rfl
private theorem c19_len3 : checkLen 19 c19CubeLit = true := rfl
private theorem c19_trans1 : checkTrans 19 c19Lit (transList 19 c19Lit) = true := rfl
private theorem c19_trans2 : checkTrans 19 c19SqLit c19SqTLit = true := rfl
private theorem c19_mul12 : checkMatMul 19 c19Lit (transList 19 c19Lit) c19SqLit = true := rfl
private theorem c19_mul13 : checkMatMul 19 c19Lit c19SqTLit c19CubeLit = true := rfl
private theorem c19_rs2 : checkRowTotalsSq 19 c19SqLit c19RowTotals2 = true := rfl
private theorem c19_rs3 : checkRowTotalsSq 19 c19CubeLit c19RowTotals3 = true := rfl
private theorem c19_tot2 : c19RowTotals2.foldl (· + ·) 0 = 1185251596159643292375845946 := rfl
private theorem c19_tot3 : c19RowTotals3.foldl (· + ·) 0 = 8790166769681552970701727587851354923426 := rfl

private theorem c23_cent : centMatList 23 11 12 = c23Lit := rfl
private theorem c23_len1 : checkLen 23 c23Lit = true := rfl
private theorem c23_len2 : checkLen 23 c23SqLit = true := rfl
private theorem c23_len3 : checkLen 23 c23CubeLit = true := rfl
private theorem c23_trans1 : checkTrans 23 c23Lit (transList 23 c23Lit) = true := rfl
private theorem c23_trans2 : checkTrans 23 c23SqLit c23SqTLit = true := rfl
private theorem c23_mul12 : checkMatMul 23 c23Lit (transList 23 c23Lit) c23SqLit = true := rfl
private theorem c23_mul13 : checkMatMul 23 c23Lit c23SqTLit c23CubeLit = true := rfl
private theorem c23_rs2 : checkRowTotalsSq 23 c23SqLit c23RowTotals2 = true := rfl
private theorem c23_rs3 : checkRowTotalsSq 23 c23CubeLit c23RowTotals3 = true := rfl
private theorem c23_tot2 : c23RowTotals2.foldl (· + ·) 0 = 11664382779820609342 := rfl
private theorem c23_tot3 : c23RowTotals3.foldl (· + ·) 0 = 8153638115427414660388766982 := rfl

private theorem c29_cent : centMatList 29 28 15 = c29Lit := rfl
private theorem c29_len1 : checkLen 29 c29Lit = true := rfl
private theorem c29_len2 : checkLen 29 c29SqLit = true := rfl
private theorem c29_len3 : checkLen 29 c29CubeLit = true := rfl
private theorem c29_trans1 : checkTrans 29 c29Lit (transList 29 c29Lit) = true := rfl
private theorem c29_trans2 : checkTrans 29 c29SqLit c29SqTLit = true := rfl
private theorem c29_mul12 : checkMatMul 29 c29Lit (transList 29 c29Lit) c29SqLit = true := rfl
private theorem c29_mul13 : checkMatMul 29 c29Lit c29SqTLit c29CubeLit = true := rfl
private theorem c29_rs2 : checkRowTotalsSq 29 c29SqLit c29RowTotals2 = true := rfl
private theorem c29_rs3 : checkRowTotalsSq 29 c29CubeLit c29RowTotals3 = true := rfl
private theorem c29_tot2 : c29RowTotals2.foldl (· + ·) 0 = 11153253956272051880755258188676828148500 := rfl
private theorem c29_tot3 : c29RowTotals3.foldl (· + ·) 0 = 215115491108726482859671681293564851124614769895202224162900 := rfl

private theorem c19_matches1 :
    MatMatchesList (syrCenteredR 19 3 18) c19Lit ((19 * (2 ^ 18 - 1) : ℕ) : ℝ) := by
  rw [← c19_cent]
  exact @centMatList_matches 19 18 10 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem c19_matches2 :
    MatMatchesList (syrCenteredR 19 3 18 ^ 2) c19SqLit (((19 * (2 ^ 18 - 1) : ℕ) : ℝ) ^ 2) := by
  rw [pow_two, sq]
  exact matMul_matches_of_check c19_matches1 c19_matches1 (by positivity) (by positivity)
    c19_len1 c19_len1 c19_trans1 c19_mul12

private theorem c19_matches3 :
    MatMatchesList (syrCenteredR 19 3 18 ^ 3) c19CubeLit (((19 * (2 ^ 18 - 1) : ℕ) : ℝ) ^ 3) := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one,
    show (((19 * (2 ^ 18 - 1) : ℕ) : ℝ) ^ (1 + 2)) =
      ((19 * (2 ^ 18 - 1) : ℕ) : ℝ) * ((19 * (2 ^ 18 - 1) : ℕ) : ℝ) ^ 2 by ring]
  exact matMul_matches_of_check c19_matches1 c19_matches2 (by positivity) (by positivity)
    c19_len1 c19_len2 c19_trans2 c19_mul13

private theorem c23_matches1 :
    MatMatchesList (syrCenteredR 23 3 11) c23Lit ((23 * (2 ^ 11 - 1) : ℕ) : ℝ) := by
  rw [← c23_cent]
  exact @centMatList_matches 23 11 12 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem c23_matches2 :
    MatMatchesList (syrCenteredR 23 3 11 ^ 2) c23SqLit (((23 * (2 ^ 11 - 1) : ℕ) : ℝ) ^ 2) := by
  rw [pow_two, sq]
  exact matMul_matches_of_check c23_matches1 c23_matches1 (by positivity) (by positivity)
    c23_len1 c23_len1 c23_trans1 c23_mul12

private theorem c23_matches3 :
    MatMatchesList (syrCenteredR 23 3 11 ^ 3) c23CubeLit (((23 * (2 ^ 11 - 1) : ℕ) : ℝ) ^ 3) := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one,
    show (((23 * (2 ^ 11 - 1) : ℕ) : ℝ) ^ (1 + 2)) =
      ((23 * (2 ^ 11 - 1) : ℕ) : ℝ) * ((23 * (2 ^ 11 - 1) : ℕ) : ℝ) ^ 2 by ring]
  exact matMul_matches_of_check c23_matches1 c23_matches2 (by positivity) (by positivity)
    c23_len1 c23_len2 c23_trans2 c23_mul13

private theorem c29_matches1 :
    MatMatchesList (syrCenteredR 29 3 28) c29Lit ((29 * (2 ^ 28 - 1) : ℕ) : ℝ) := by
  rw [← c29_cent]
  exact @centMatList_matches 29 28 15 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem c29_matches2 :
    MatMatchesList (syrCenteredR 29 3 28 ^ 2) c29SqLit (((29 * (2 ^ 28 - 1) : ℕ) : ℝ) ^ 2) := by
  rw [pow_two, sq]
  exact matMul_matches_of_check c29_matches1 c29_matches1 (by positivity) (by positivity)
    c29_len1 c29_len1 c29_trans1 c29_mul12

private theorem c29_matches3 :
    MatMatchesList (syrCenteredR 29 3 28 ^ 3) c29CubeLit (((29 * (2 ^ 28 - 1) : ℕ) : ℝ) ^ 3) := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one,
    show (((29 * (2 ^ 28 - 1) : ℕ) : ℝ) ^ (1 + 2)) =
      ((29 * (2 ^ 28 - 1) : ℕ) : ℝ) * ((29 * (2 ^ 28 - 1) : ℕ) : ℝ) ^ 2 by ring]
  exact matMul_matches_of_check c29_matches1 c29_matches2 (by positivity) (by positivity)
    c29_len1 c29_len2 c29_trans2 c29_mul13

/-- **Exact `ℚ` Gram Traces for `p = 19` (`L = 18`), `p = 23` (`L = 11`), & `p = 29` (`L = 28`) (`k = 1, 2, 3`, `[GT2] + [GU2]`)**:
- `p = 19`: `k = 1` (`524290 / 87381 > 1`), `k = 2` (`1191138121066 / 618470572041 > 1`),
  minimal contraction **`k = 3`** (`1287917033331513816694 / 2236876306904805677811 < 58 / 100`).
- `p = 23`: `k = 1` (`15026 / 2047 > 1`), `k = 2` (`9947518 / 4190209 > 1`),
  minimal contraction **`k = 3`** (`571506132234 / 763384846247 < 75 / 100`).
- `p = 29`: `k = 1` (`7516192796 / 805306365 > 1`), `k = 2` (`393914847514713572 / 129703668301902645 > 1`),
  minimal contraction **`k = 3`** (`1557573166144383240108024967827236 / 1611402449326626912064073472988125 < 97 / 100`). -/
theorem syrCent_exact_gram_traces_19_23_29 :
    ((gramMat (syrCenteredR 19 3 18 ^ 1)).trace = (524290 : ℝ) / 87381 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 19 3 18 ^ 1)).trace ∧
     (gramMat (syrCenteredR 19 3 18 ^ 2)).trace = (1191138121066 : ℝ) / 618470572041 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 19 3 18 ^ 2)).trace ∧
     (gramMat (syrCenteredR 19 3 18 ^ 3)).trace =
       (1287917033331513816694 : ℝ) / 2236876306904805677811 ∧
     (gramMat (syrCenteredR 19 3 18 ^ 3)).trace < (58 : ℝ) / 100) ∧
    ((gramMat (syrCenteredR 23 3 11 ^ 1)).trace = (15026 : ℝ) / 2047 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 23 3 11 ^ 1)).trace ∧
     (gramMat (syrCenteredR 23 3 11 ^ 2)).trace = (9947518 : ℝ) / 4190209 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 23 3 11 ^ 2)).trace ∧
     (gramMat (syrCenteredR 23 3 11 ^ 3)).trace = (571506132234 : ℝ) / 763384846247 ∧
     (gramMat (syrCenteredR 23 3 11 ^ 3)).trace < (75 : ℝ) / 100) ∧
    ((gramMat (syrCenteredR 29 3 28 ^ 1)).trace = (7516192796 : ℝ) / 805306365 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 29 3 28 ^ 1)).trace ∧
     (gramMat (syrCenteredR 29 3 28 ^ 2)).trace =
       (393914847514713572 : ℝ) / 129703668301902645 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 29 3 28 ^ 2)).trace ∧
     (gramMat (syrCenteredR 29 3 28 ^ 3)).trace =
       (1557573166144383240108024967827236 : ℝ) / 1611402449326626912064073472988125 ∧
     (gramMat (syrCenteredR 29 3 28 ^ 3)).trace < (97 : ℝ) / 100) := by
  have hp19 : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hp23 : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hp29 : Fact (Nat.Prime 29) := ⟨by decide⟩
  have h19_1 : (gramMat (syrCenteredR 19 3 18 ^ 1)).trace = (524290 : ℝ) / 87381 := by
    have ht := @universal_prime_frobenius_trace 19 hp19 (by decide)
    rw [syrOrder_19_23_29.1] at ht
    rw [pow_one]
    exact ht.trans (by norm_num)
  have h19_2 : (gramMat (syrCenteredR 19 3 18 ^ 2)).trace = (1191138121066 : ℝ) / 618470572041 := by
    have ht := trace_gramMat_of_matMatchesList c19_matches2 (by positivity)
      c19_len2 c19_rs2 (by decide) c19_tot2
    exact ht.trans (by norm_num)
  have h19_3 : (gramMat (syrCenteredR 19 3 18 ^ 3)).trace =
      (1287917033331513816694 : ℝ) / 2236876306904805677811 := by
    have ht := trace_gramMat_of_matMatchesList c19_matches3 (by positivity)
      c19_len3 c19_rs3 (by decide) c19_tot3
    exact ht.trans (by norm_num)
  have h23_1 : (gramMat (syrCenteredR 23 3 11 ^ 1)).trace = (15026 : ℝ) / 2047 := by
    have ht := @universal_prime_frobenius_trace 23 hp23 (by decide)
    rw [syrOrder_19_23_29.2.1] at ht
    rw [pow_one]
    exact ht.trans (by norm_num)
  have h23_2 : (gramMat (syrCenteredR 23 3 11 ^ 2)).trace = (9947518 : ℝ) / 4190209 := by
    have ht := trace_gramMat_of_matMatchesList c23_matches2 (by positivity)
      c23_len2 c23_rs2 (by decide) c23_tot2
    exact ht.trans (by norm_num)
  have h23_3 : (gramMat (syrCenteredR 23 3 11 ^ 3)).trace = (571506132234 : ℝ) / 763384846247 := by
    have ht := trace_gramMat_of_matMatchesList c23_matches3 (by positivity)
      c23_len3 c23_rs3 (by decide) c23_tot3
    exact ht.trans (by norm_num)
  have h29_1 : (gramMat (syrCenteredR 29 3 28 ^ 1)).trace = (7516192796 : ℝ) / 805306365 := by
    have ht := @universal_prime_frobenius_trace 29 hp29 (by decide)
    rw [syrOrder_19_23_29.2.2] at ht
    rw [pow_one]
    exact ht.trans (by norm_num)
  have h29_2 : (gramMat (syrCenteredR 29 3 28 ^ 2)).trace =
      (393914847514713572 : ℝ) / 129703668301902645 := by
    have ht := trace_gramMat_of_matMatchesList c29_matches2 (by positivity)
      c29_len2 c29_rs2 (by decide) c29_tot2
    exact ht.trans (by norm_num)
  have h29_3 : (gramMat (syrCenteredR 29 3 28 ^ 3)).trace =
      (1557573166144383240108024967827236 : ℝ) / 1611402449326626912064073472988125 := by
    have ht := trace_gramMat_of_matMatchesList c29_matches3 (by positivity)
      c29_len3 c29_rs3 (by decide) c29_tot3
    exact ht.trans (by norm_num)
  refine ⟨⟨h19_1, ?_, h19_2, ?_, h19_3, ?_⟩,
    ⟨h23_1, ?_, h23_2, ?_, h23_3, ?_⟩,
    ⟨h29_1, ?_, h29_2, ?_, h29_3, ?_⟩⟩
  · rw [h19_1]; norm_num
  · rw [h19_2]; norm_num
  · rw [h19_3]; norm_num
  · rw [h23_1]; norm_num
  · rw [h23_2]; norm_num
  · rw [h23_3]; norm_num
  · rw [h29_1]; norm_num
  · rw [h29_2]; norm_num
  · rw [h29_3]; norm_num

/-- **Unconditional Exponential `χ²`, `TV`, & `D_KL` Mixing on `ZMod 19`, `ZMod 23`, & `ZMod 29` (`k = 3` Minimal)**:
For EVERY initial probability distribution `μ` on `ZMod 19` (`k = 3` rate `58 / 100`),
`ZMod 23` (`75 / 100`), and `ZMod 29` (`97 / 100`), `(K_p^*)^{3t} μ` contracts exponentially
to uniform in `chiSqDist`, `tvDist`, and `klUnifDist`. -/
theorem syr_prime_chiSq_tv_kl_contraction_19_23_29 :
    (∀ (μ : ZMod 19 → ℝ), (∀ x : ZMod 19, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 19 (syrAdjIter 19 (3 * t) μ) ≤ ((58 : ℝ) / 100) ^ t * chiSqDist 19 μ ∧
        tvDist 19 (syrAdjIter 19 (3 * t) μ) ≤ (1 / 2) * Real.sqrt (((58 : ℝ) / 100) ^ t * chiSqDist 19 μ) ∧
        klUnifDist 19 (syrAdjIter 19 (3 * t) μ) ≤ ((58 : ℝ) / 100) ^ t * chiSqDist 19 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 19 (syrAdjIter 19 (3 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 19 (syrAdjIter 19 (3 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 19 (syrAdjIter 19 (3 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 23 → ℝ), (∀ x : ZMod 23, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 23 (syrAdjIter 23 (3 * t) μ) ≤ ((75 : ℝ) / 100) ^ t * chiSqDist 23 μ ∧
        tvDist 23 (syrAdjIter 23 (3 * t) μ) ≤ (1 / 2) * Real.sqrt (((75 : ℝ) / 100) ^ t * chiSqDist 23 μ) ∧
        klUnifDist 23 (syrAdjIter 23 (3 * t) μ) ≤ ((75 : ℝ) / 100) ^ t * chiSqDist 23 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 23 (syrAdjIter 23 (3 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 23 (syrAdjIter 23 (3 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 23 (syrAdjIter 23 (3 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 29 → ℝ), (∀ x : ZMod 29, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 29 (syrAdjIter 29 (3 * t) μ) ≤ ((97 : ℝ) / 100) ^ t * chiSqDist 29 μ ∧
        tvDist 29 (syrAdjIter 29 (3 * t) μ) ≤ (1 / 2) * Real.sqrt (((97 : ℝ) / 100) ^ t * chiSqDist 29 μ) ∧
        klUnifDist 29 (syrAdjIter 29 (3 * t) μ) ≤ ((97 : ℝ) / 100) ^ t * chiSqDist 29 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 29 (syrAdjIter 29 (3 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 29 (syrAdjIter 29 (3 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 29 (syrAdjIter 29 (3 * t) μ)) Filter.atTop (nhds 0)) := by
  have hG := syrCent_exact_gram_traces_19_23_29
  refine ⟨fun μ hnn hsum1 => ?_, fun μ hnn hsum1 => ?_, fun μ hnn hsum1 => ?_⟩
  · exact @syr_prime_contraction_of_trace_le 19 18 3 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_19_23_29.1 (by decide) (58 / 100) (by norm_num) (by norm_num)
      hG.1.2.2.2.2.2.le μ hnn hsum1
  · exact @syr_prime_contraction_of_trace_le 23 11 3 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_19_23_29.2.1 (by decide) (75 / 100) (by norm_num) (by norm_num)
      hG.2.1.2.2.2.2.2.le μ hnn hsum1
  · exact @syr_prime_contraction_of_trace_le 29 28 3 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_19_23_29.2.2 (by decide) (97 / 100) (by norm_num) (by norm_num)
      hG.2.2.2.2.2.2.2.le μ hnn hsum1

end CompleteKMin3PrimeTier

/-!
## §3. Triple-Century `K ≤ 300` (`2^{300}`) `4ℤ` Crossing Ladder & `{4..36}` Nonet (`[GU3] + [GV3] + [GW3]`)
-/

section TripleCenturyCrossingLadder

/-- Fast `9`-bit binary exponentiation matching `b ^ e` for all `e < 512`. -/
def fastPow9Aux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | d + 1, e, cur, acc =>
      let acc' := if e % 2 == 1 then acc * cur else acc
      fastPow9Aux d (e / 2) (cur * cur) acc'

/-- Fast `9`-bit binary power `b ^ e` (`e < 512`). -/
def fastPow9 (b e : ℕ) : ℕ := fastPow9Aux 9 e b 1

private theorem fastPow9Aux_spec (d e cur acc : ℕ) (he : e < 2 ^ d) :
    fastPow9Aux d e cur acc = acc * cur ^ e := by
  induction d generalizing e cur acc with
  | zero =>
      have he0 : e = 0 := by simpa using he
      subst he0; simp [fastPow9Aux]
  | succ d ih =>
      have hdiv : e / 2 < 2 ^ d := by rw [pow_succ'] at he; omega
      dsimp only [fastPow9Aux]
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
      · have hbo : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbo, Bool.false_eq_true, ↓reduceIte]
        rw [ih (e / 2) (cur * cur) acc hdiv]
        have heq : e = 2 * (e / 2) := by omega
        calc acc * (cur * cur) ^ (e / 2)
            = acc * (cur ^ 2) ^ (e / 2) := by ring
          _ = acc * cur ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = acc * cur ^ e := by rw [← heq]

private theorem fastPow9_eq (b e : ℕ) (he : e < 512) : fastPow9 b e = b ^ e := by
  unfold fastPow9
  rw [fastPow9Aux_spec 9 e b 1 he, one_mul]

/-- Binary-search `9`-bit evaluator returning `⌊log₂(3^m)⌋` for all `m ≤ 300`. -/
def maxPow2_9Aux (p3 : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      if Nat.ble (fastPow9 2 mid) p3 then maxPow2_9Aux p3 d mid else maxPow2_9Aux p3 d lo

/-- Exact integer `⌊log₂(3^m)⌋` (`2^(maxPow2_9 m) ≤ 3^m < 2^(maxPow2_9 m + 1)` for `m ≤ 300`). -/
def maxPow2_9 (m : ℕ) : ℕ := maxPow2_9Aux (fastPow9 3 m) 9 0

private theorem maxPow2_9Aux_spec (p3 d lo : ℕ)
    (hlo : 2 ^ lo ≤ p3) (hhi : p3 < 2 ^ (lo + 2 ^ d)) (hbound : lo + 2 ^ d ≤ 512) :
    2 ^ maxPow2_9Aux p3 d lo ≤ p3 ∧ p3 < 2 ^ (maxPow2_9Aux p3 d lo + 1) := by
  induction d generalizing lo with
  | zero =>
      simpa [maxPow2_9Aux, pow_zero] using ⟨hlo, hhi⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have hmid_lt : lo + 2 ^ d < 512 := by
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [hpow] at hbound; omega
      dsimp only [maxPow2_9Aux]
      rw [fastPow9_eq 2 (lo + 2 ^ d) hmid_lt]
      by_cases hc : 2 ^ (lo + 2 ^ d) ≤ p3
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = true := Nat.ble_eq.mpr hc
        simp only [hb, ↓reduceIte]
        exact ih (lo + 2 ^ d) hc (by rw [Nat.add_assoc, ← hpow]; exact hhi)
          (by rw [Nat.add_assoc, ← hpow]; exact hbound)
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = false :=
          Bool.eq_false_iff.mpr fun ht => hc (Nat.ble_eq.mp ht)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih lo hlo (lt_of_not_ge hc) (by omega)

private theorem p150_lt_256_chk : Nat.ble (fastPow9 3 150 + 1) (fastPow9 2 256) = true := rfl

private theorem p150_lt_256 : 3 ^ 150 < 2 ^ 256 := by
  have h := Nat.ble_eq.mp p150_lt_256_chk
  rw [fastPow9_eq 3 150 (by decide), fastPow9_eq 2 256 (by decide)] at h
  exact Nat.succ_le_iff.mp h

private theorem maxPow2_9_spec {m : ℕ} (hm : m ≤ 300) :
    2 ^ maxPow2_9 m ≤ 3 ^ m ∧ 3 ^ m < 2 ^ (maxPow2_9 m + 1) := by
  unfold maxPow2_9
  rw [fastPow9_eq 3 m (by omega)]
  have h1 : 2 ^ 0 ≤ 3 ^ m := by simp; exact Nat.one_le_pow _ _ (by decide)
  have hhi : 3 ^ m < 2 ^ (0 + 2 ^ 9) := by
    by_cases hm150 : m ≤ 150
    · calc 3 ^ m ≤ 3 ^ 150 := Nat.pow_le_pow_right (by decide) hm150
        _ < 2 ^ 256 := p150_lt_256
        _ ≤ 2 ^ (0 + 2 ^ 9) := Nat.pow_le_pow_right (by decide) (by decide)
    · calc 3 ^ m = 3 ^ 150 * 3 ^ (m - 150) := by
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        _ ≤ 3 ^ 150 * 3 ^ 150 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ < 2 ^ 256 * 2 ^ 256 := by nlinarith [p150_lt_256]
        _ = 2 ^ (0 + 2 ^ 9) := by rw [← pow_add, show 256 + 256 = 0 + 2 ^ 9 by decide]
  exact maxPow2_9Aux_spec (3 ^ m) 9 0 h1 hhi (by decide)

private theorem le_maxPow2_9 {m : ℕ} (hm : m ≤ 300) : m ≤ maxPow2_9 m := by
  have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
  have hlt : 2 ^ m < 2 ^ (maxPow2_9 m + 1) := lt_of_le_of_lt h23 (maxPow2_9_spec hm).2
  have hmlt : m < maxPow2_9 m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-- Depth-`d` balanced binary-tree universal quantifier over `Finset.range (2 ^ d)`. -/
def allTree9 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, b, p => p b
  | d + 1, b, p => allTree9 d b p && allTree9 d (b + 2 ^ d) p

private theorem allTree9_eq (d b : ℕ) (p : ℕ → Bool) :
    allTree9 d b p = true ↔ ∀ i : ℕ, i < 2 ^ d → p (b + i) = true := by
  induction d generalizing b with
  | zero =>
      simp only [allTree9, pow_zero, Nat.lt_one_iff]
      exact ⟨fun h i hi => by subst hi; simpa using h, fun h => by simpa using h 0 rfl⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [allTree9]
      rw [Bool.and_eq_true, ih b, ih (b + 2 ^ d)]
      constructor
      · rintro ⟨hl, hr⟩ i hi
        rw [hpow] at hi
        by_cases hlt : i < 2 ^ d
        · exact hl i hlt
        · have hsub := hr (i - 2 ^ d) (by omega)
          rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at hsub
      · intro hall
        refine ⟨fun i hi => hall i (by rw [hpow]; omega), fun i hi => ?_⟩
        have := hall (2 ^ d + i) (by rw [hpow]; omega)
        rwa [Nat.add_assoc]

/-- `O(1)` decision-tree lookup table matching `maxPow2_9 m` across all `0 ≤ m ≤ 300`. -/
def maxPow2Fast (m : ℕ) : ℕ := (if Nat.ble 256 m then (if Nat.ble 384 m then (if Nat.ble 448 m then (if Nat.ble 480 m then (if Nat.ble 496 m then (if Nat.ble 504 m then (if Nat.ble 508 m then (if Nat.ble 510 m then (if Nat.ble 511 m then 0 else 0) else (if Nat.ble 509 m then 0 else 0)) else (if Nat.ble 506 m then (if Nat.ble 507 m then 0 else 0) else (if Nat.ble 505 m then 0 else 0))) else (if Nat.ble 500 m then (if Nat.ble 502 m then (if Nat.ble 503 m then 0 else 0) else (if Nat.ble 501 m then 0 else 0)) else (if Nat.ble 498 m then (if Nat.ble 499 m then 0 else 0) else (if Nat.ble 497 m then 0 else 0)))) else (if Nat.ble 488 m then (if Nat.ble 492 m then (if Nat.ble 494 m then (if Nat.ble 495 m then 0 else 0) else (if Nat.ble 493 m then 0 else 0)) else (if Nat.ble 490 m then (if Nat.ble 491 m then 0 else 0) else (if Nat.ble 489 m then 0 else 0))) else (if Nat.ble 484 m then (if Nat.ble 486 m then (if Nat.ble 487 m then 0 else 0) else (if Nat.ble 485 m then 0 else 0)) else (if Nat.ble 482 m then (if Nat.ble 483 m then 0 else 0) else (if Nat.ble 481 m then 0 else 0))))) else (if Nat.ble 464 m then (if Nat.ble 472 m then (if Nat.ble 476 m then (if Nat.ble 478 m then (if Nat.ble 479 m then 0 else 0) else (if Nat.ble 477 m then 0 else 0)) else (if Nat.ble 474 m then (if Nat.ble 475 m then 0 else 0) else (if Nat.ble 473 m then 0 else 0))) else (if Nat.ble 468 m then (if Nat.ble 470 m then (if Nat.ble 471 m then 0 else 0) else (if Nat.ble 469 m then 0 else 0)) else (if Nat.ble 466 m then (if Nat.ble 467 m then 0 else 0) else (if Nat.ble 465 m then 0 else 0)))) else (if Nat.ble 456 m then (if Nat.ble 460 m then (if Nat.ble 462 m then (if Nat.ble 463 m then 0 else 0) else (if Nat.ble 461 m then 0 else 0)) else (if Nat.ble 458 m then (if Nat.ble 459 m then 0 else 0) else (if Nat.ble 457 m then 0 else 0))) else (if Nat.ble 452 m then (if Nat.ble 454 m then (if Nat.ble 455 m then 0 else 0) else (if Nat.ble 453 m then 0 else 0)) else (if Nat.ble 450 m then (if Nat.ble 451 m then 0 else 0) else (if Nat.ble 449 m then 0 else 0)))))) else (if Nat.ble 416 m then (if Nat.ble 432 m then (if Nat.ble 440 m then (if Nat.ble 444 m then (if Nat.ble 446 m then (if Nat.ble 447 m then 0 else 0) else (if Nat.ble 445 m then 0 else 0)) else (if Nat.ble 442 m then (if Nat.ble 443 m then 0 else 0) else (if Nat.ble 441 m then 0 else 0))) else (if Nat.ble 436 m then (if Nat.ble 438 m then (if Nat.ble 439 m then 0 else 0) else (if Nat.ble 437 m then 0 else 0)) else (if Nat.ble 434 m then (if Nat.ble 435 m then 0 else 0) else (if Nat.ble 433 m then 0 else 0)))) else (if Nat.ble 424 m then (if Nat.ble 428 m then (if Nat.ble 430 m then (if Nat.ble 431 m then 0 else 0) else (if Nat.ble 429 m then 0 else 0)) else (if Nat.ble 426 m then (if Nat.ble 427 m then 0 else 0) else (if Nat.ble 425 m then 0 else 0))) else (if Nat.ble 420 m then (if Nat.ble 422 m then (if Nat.ble 423 m then 0 else 0) else (if Nat.ble 421 m then 0 else 0)) else (if Nat.ble 418 m then (if Nat.ble 419 m then 0 else 0) else (if Nat.ble 417 m then 0 else 0))))) else (if Nat.ble 400 m then (if Nat.ble 408 m then (if Nat.ble 412 m then (if Nat.ble 414 m then (if Nat.ble 415 m then 0 else 0) else (if Nat.ble 413 m then 0 else 0)) else (if Nat.ble 410 m then (if Nat.ble 411 m then 0 else 0) else (if Nat.ble 409 m then 0 else 0))) else (if Nat.ble 404 m then (if Nat.ble 406 m then (if Nat.ble 407 m then 0 else 0) else (if Nat.ble 405 m then 0 else 0)) else (if Nat.ble 402 m then (if Nat.ble 403 m then 0 else 0) else (if Nat.ble 401 m then 0 else 0)))) else (if Nat.ble 392 m then (if Nat.ble 396 m then (if Nat.ble 398 m then (if Nat.ble 399 m then 0 else 0) else (if Nat.ble 397 m then 0 else 0)) else (if Nat.ble 394 m then (if Nat.ble 395 m then 0 else 0) else (if Nat.ble 393 m then 0 else 0))) else (if Nat.ble 388 m then (if Nat.ble 390 m then (if Nat.ble 391 m then 0 else 0) else (if Nat.ble 389 m then 0 else 0)) else (if Nat.ble 386 m then (if Nat.ble 387 m then 0 else 0) else (if Nat.ble 385 m then 0 else 0))))))) else (if Nat.ble 320 m then (if Nat.ble 352 m then (if Nat.ble 368 m then (if Nat.ble 376 m then (if Nat.ble 380 m then (if Nat.ble 382 m then (if Nat.ble 383 m then 0 else 0) else (if Nat.ble 381 m then 0 else 0)) else (if Nat.ble 378 m then (if Nat.ble 379 m then 0 else 0) else (if Nat.ble 377 m then 0 else 0))) else (if Nat.ble 372 m then (if Nat.ble 374 m then (if Nat.ble 375 m then 0 else 0) else (if Nat.ble 373 m then 0 else 0)) else (if Nat.ble 370 m then (if Nat.ble 371 m then 0 else 0) else (if Nat.ble 369 m then 0 else 0)))) else (if Nat.ble 360 m then (if Nat.ble 364 m then (if Nat.ble 366 m then (if Nat.ble 367 m then 0 else 0) else (if Nat.ble 365 m then 0 else 0)) else (if Nat.ble 362 m then (if Nat.ble 363 m then 0 else 0) else (if Nat.ble 361 m then 0 else 0))) else (if Nat.ble 356 m then (if Nat.ble 358 m then (if Nat.ble 359 m then 0 else 0) else (if Nat.ble 357 m then 0 else 0)) else (if Nat.ble 354 m then (if Nat.ble 355 m then 0 else 0) else (if Nat.ble 353 m then 0 else 0))))) else (if Nat.ble 336 m then (if Nat.ble 344 m then (if Nat.ble 348 m then (if Nat.ble 350 m then (if Nat.ble 351 m then 0 else 0) else (if Nat.ble 349 m then 0 else 0)) else (if Nat.ble 346 m then (if Nat.ble 347 m then 0 else 0) else (if Nat.ble 345 m then 0 else 0))) else (if Nat.ble 340 m then (if Nat.ble 342 m then (if Nat.ble 343 m then 0 else 0) else (if Nat.ble 341 m then 0 else 0)) else (if Nat.ble 338 m then (if Nat.ble 339 m then 0 else 0) else (if Nat.ble 337 m then 0 else 0)))) else (if Nat.ble 328 m then (if Nat.ble 332 m then (if Nat.ble 334 m then (if Nat.ble 335 m then 0 else 0) else (if Nat.ble 333 m then 0 else 0)) else (if Nat.ble 330 m then (if Nat.ble 331 m then 0 else 0) else (if Nat.ble 329 m then 0 else 0))) else (if Nat.ble 324 m then (if Nat.ble 326 m then (if Nat.ble 327 m then 0 else 0) else (if Nat.ble 325 m then 0 else 0)) else (if Nat.ble 322 m then (if Nat.ble 323 m then 0 else 0) else (if Nat.ble 321 m then 0 else 0)))))) else (if Nat.ble 288 m then (if Nat.ble 304 m then (if Nat.ble 312 m then (if Nat.ble 316 m then (if Nat.ble 318 m then (if Nat.ble 319 m then 0 else 0) else (if Nat.ble 317 m then 0 else 0)) else (if Nat.ble 314 m then (if Nat.ble 315 m then 0 else 0) else (if Nat.ble 313 m then 0 else 0))) else (if Nat.ble 308 m then (if Nat.ble 310 m then (if Nat.ble 311 m then 0 else 0) else (if Nat.ble 309 m then 0 else 0)) else (if Nat.ble 306 m then (if Nat.ble 307 m then 0 else 0) else (if Nat.ble 305 m then 0 else 0)))) else (if Nat.ble 296 m then (if Nat.ble 300 m then (if Nat.ble 302 m then (if Nat.ble 303 m then 0 else 0) else (if Nat.ble 301 m then 0 else 475)) else (if Nat.ble 298 m then (if Nat.ble 299 m then 473 else 472) else (if Nat.ble 297 m then 470 else 469))) else (if Nat.ble 292 m then (if Nat.ble 294 m then (if Nat.ble 295 m then 467 else 465) else (if Nat.ble 293 m then 464 else 462)) else (if Nat.ble 290 m then (if Nat.ble 291 m then 461 else 459) else (if Nat.ble 289 m then 458 else 456))))) else (if Nat.ble 272 m then (if Nat.ble 280 m then (if Nat.ble 284 m then (if Nat.ble 286 m then (if Nat.ble 287 m then 454 else 453) else (if Nat.ble 285 m then 451 else 450)) else (if Nat.ble 282 m then (if Nat.ble 283 m then 448 else 446) else (if Nat.ble 281 m then 445 else 443))) else (if Nat.ble 276 m then (if Nat.ble 278 m then (if Nat.ble 279 m then 442 else 440) else (if Nat.ble 277 m then 439 else 437)) else (if Nat.ble 274 m then (if Nat.ble 275 m then 435 else 434) else (if Nat.ble 273 m then 432 else 431)))) else (if Nat.ble 264 m then (if Nat.ble 268 m then (if Nat.ble 270 m then (if Nat.ble 271 m then 429 else 427) else (if Nat.ble 269 m then 426 else 424)) else (if Nat.ble 266 m then (if Nat.ble 267 m then 423 else 421) else (if Nat.ble 265 m then 420 else 418))) else (if Nat.ble 260 m then (if Nat.ble 262 m then (if Nat.ble 263 m then 416 else 415) else (if Nat.ble 261 m then 413 else 412)) else (if Nat.ble 258 m then (if Nat.ble 259 m then 410 else 408) else (if Nat.ble 257 m then 407 else 405)))))))) else (if Nat.ble 128 m then (if Nat.ble 192 m then (if Nat.ble 224 m then (if Nat.ble 240 m then (if Nat.ble 248 m then (if Nat.ble 252 m then (if Nat.ble 254 m then (if Nat.ble 255 m then 404 else 402) else (if Nat.ble 253 m then 400 else 399)) else (if Nat.ble 250 m then (if Nat.ble 251 m then 397 else 396) else (if Nat.ble 249 m then 394 else 393))) else (if Nat.ble 244 m then (if Nat.ble 246 m then (if Nat.ble 247 m then 391 else 389) else (if Nat.ble 245 m then 388 else 386)) else (if Nat.ble 242 m then (if Nat.ble 243 m then 385 else 383) else (if Nat.ble 241 m then 381 else 380)))) else (if Nat.ble 232 m then (if Nat.ble 236 m then (if Nat.ble 238 m then (if Nat.ble 239 m then 378 else 377) else (if Nat.ble 237 m then 375 else 374)) else (if Nat.ble 234 m then (if Nat.ble 235 m then 372 else 370) else (if Nat.ble 233 m then 369 else 367))) else (if Nat.ble 228 m then (if Nat.ble 230 m then (if Nat.ble 231 m then 366 else 364) else (if Nat.ble 229 m then 362 else 361)) else (if Nat.ble 226 m then (if Nat.ble 227 m then 359 else 358) else (if Nat.ble 225 m then 356 else 355))))) else (if Nat.ble 208 m then (if Nat.ble 216 m then (if Nat.ble 220 m then (if Nat.ble 222 m then (if Nat.ble 223 m then 353 else 351) else (if Nat.ble 221 m then 350 else 348)) else (if Nat.ble 218 m then (if Nat.ble 219 m then 347 else 345) else (if Nat.ble 217 m then 343 else 342))) else (if Nat.ble 212 m then (if Nat.ble 214 m then (if Nat.ble 215 m then 340 else 339) else (if Nat.ble 213 m then 337 else 336)) else (if Nat.ble 210 m then (if Nat.ble 211 m then 334 else 332) else (if Nat.ble 209 m then 331 else 329)))) else (if Nat.ble 200 m then (if Nat.ble 204 m then (if Nat.ble 206 m then (if Nat.ble 207 m then 328 else 326) else (if Nat.ble 205 m then 324 else 323)) else (if Nat.ble 202 m then (if Nat.ble 203 m then 321 else 320) else (if Nat.ble 201 m then 318 else 316))) else (if Nat.ble 196 m then (if Nat.ble 198 m then (if Nat.ble 199 m then 315 else 313) else (if Nat.ble 197 m then 312 else 310)) else (if Nat.ble 194 m then (if Nat.ble 195 m then 309 else 307) else (if Nat.ble 193 m then 305 else 304)))))) else (if Nat.ble 160 m then (if Nat.ble 176 m then (if Nat.ble 184 m then (if Nat.ble 188 m then (if Nat.ble 190 m then (if Nat.ble 191 m then 302 else 301) else (if Nat.ble 189 m then 299 else 297)) else (if Nat.ble 186 m then (if Nat.ble 187 m then 296 else 294) else (if Nat.ble 185 m then 293 else 291))) else (if Nat.ble 180 m then (if Nat.ble 182 m then (if Nat.ble 183 m then 290 else 288) else (if Nat.ble 181 m then 286 else 285)) else (if Nat.ble 178 m then (if Nat.ble 179 m then 283 else 282) else (if Nat.ble 177 m then 280 else 278)))) else (if Nat.ble 168 m then (if Nat.ble 172 m then (if Nat.ble 174 m then (if Nat.ble 175 m then 277 else 275) else (if Nat.ble 173 m then 274 else 272)) else (if Nat.ble 170 m then (if Nat.ble 171 m then 271 else 269) else (if Nat.ble 169 m then 267 else 266))) else (if Nat.ble 164 m then (if Nat.ble 166 m then (if Nat.ble 167 m then 264 else 263) else (if Nat.ble 165 m then 261 else 259)) else (if Nat.ble 162 m then (if Nat.ble 163 m then 258 else 256) else (if Nat.ble 161 m then 255 else 253))))) else (if Nat.ble 144 m then (if Nat.ble 152 m then (if Nat.ble 156 m then (if Nat.ble 158 m then (if Nat.ble 159 m then 252 else 250) else (if Nat.ble 157 m then 248 else 247)) else (if Nat.ble 154 m then (if Nat.ble 155 m then 245 else 244) else (if Nat.ble 153 m then 242 else 240))) else (if Nat.ble 148 m then (if Nat.ble 150 m then (if Nat.ble 151 m then 239 else 237) else (if Nat.ble 149 m then 236 else 234)) else (if Nat.ble 146 m then (if Nat.ble 147 m then 232 else 231) else (if Nat.ble 145 m then 229 else 228)))) else (if Nat.ble 136 m then (if Nat.ble 140 m then (if Nat.ble 142 m then (if Nat.ble 143 m then 226 else 225) else (if Nat.ble 141 m then 223 else 221)) else (if Nat.ble 138 m then (if Nat.ble 139 m then 220 else 218) else (if Nat.ble 137 m then 217 else 215))) else (if Nat.ble 132 m then (if Nat.ble 134 m then (if Nat.ble 135 m then 213 else 212) else (if Nat.ble 133 m then 210 else 209)) else (if Nat.ble 130 m then (if Nat.ble 131 m then 207 else 206) else (if Nat.ble 129 m then 204 else 202))))))) else (if Nat.ble 64 m then (if Nat.ble 96 m then (if Nat.ble 112 m then (if Nat.ble 120 m then (if Nat.ble 124 m then (if Nat.ble 126 m then (if Nat.ble 127 m then 201 else 199) else (if Nat.ble 125 m then 198 else 196)) else (if Nat.ble 122 m then (if Nat.ble 123 m then 194 else 193) else (if Nat.ble 121 m then 191 else 190))) else (if Nat.ble 116 m then (if Nat.ble 118 m then (if Nat.ble 119 m then 188 else 187) else (if Nat.ble 117 m then 185 else 183)) else (if Nat.ble 114 m then (if Nat.ble 115 m then 182 else 180) else (if Nat.ble 113 m then 179 else 177)))) else (if Nat.ble 104 m then (if Nat.ble 108 m then (if Nat.ble 110 m then (if Nat.ble 111 m then 175 else 174) else (if Nat.ble 109 m then 172 else 171)) else (if Nat.ble 106 m then (if Nat.ble 107 m then 169 else 168) else (if Nat.ble 105 m then 166 else 164))) else (if Nat.ble 100 m then (if Nat.ble 102 m then (if Nat.ble 103 m then 163 else 161) else (if Nat.ble 101 m then 160 else 158)) else (if Nat.ble 98 m then (if Nat.ble 99 m then 156 else 155) else (if Nat.ble 97 m then 153 else 152))))) else (if Nat.ble 80 m then (if Nat.ble 88 m then (if Nat.ble 92 m then (if Nat.ble 94 m then (if Nat.ble 95 m then 150 else 148) else (if Nat.ble 93 m then 147 else 145)) else (if Nat.ble 90 m then (if Nat.ble 91 m then 144 else 142) else (if Nat.ble 89 m then 141 else 139))) else (if Nat.ble 84 m then (if Nat.ble 86 m then (if Nat.ble 87 m then 137 else 136) else (if Nat.ble 85 m then 134 else 133)) else (if Nat.ble 82 m then (if Nat.ble 83 m then 131 else 129) else (if Nat.ble 81 m then 128 else 126)))) else (if Nat.ble 72 m then (if Nat.ble 76 m then (if Nat.ble 78 m then (if Nat.ble 79 m then 125 else 123) else (if Nat.ble 77 m then 122 else 120)) else (if Nat.ble 74 m then (if Nat.ble 75 m then 118 else 117) else (if Nat.ble 73 m then 115 else 114))) else (if Nat.ble 68 m then (if Nat.ble 70 m then (if Nat.ble 71 m then 112 else 110) else (if Nat.ble 69 m then 109 else 107)) else (if Nat.ble 66 m then (if Nat.ble 67 m then 106 else 104) else (if Nat.ble 65 m then 103 else 101)))))) else (if Nat.ble 32 m then (if Nat.ble 48 m then (if Nat.ble 56 m then (if Nat.ble 60 m then (if Nat.ble 62 m then (if Nat.ble 63 m then 99 else 98) else (if Nat.ble 61 m then 96 else 95)) else (if Nat.ble 58 m then (if Nat.ble 59 m then 93 else 91) else (if Nat.ble 57 m then 90 else 88))) else (if Nat.ble 52 m then (if Nat.ble 54 m then (if Nat.ble 55 m then 87 else 85) else (if Nat.ble 53 m then 84 else 82)) else (if Nat.ble 50 m then (if Nat.ble 51 m then 80 else 79) else (if Nat.ble 49 m then 77 else 76)))) else (if Nat.ble 40 m then (if Nat.ble 44 m then (if Nat.ble 46 m then (if Nat.ble 47 m then 74 else 72) else (if Nat.ble 45 m then 71 else 69)) else (if Nat.ble 42 m then (if Nat.ble 43 m then 68 else 66) else (if Nat.ble 41 m then 64 else 63))) else (if Nat.ble 36 m then (if Nat.ble 38 m then (if Nat.ble 39 m then 61 else 60) else (if Nat.ble 37 m then 58 else 57)) else (if Nat.ble 34 m then (if Nat.ble 35 m then 55 else 53) else (if Nat.ble 33 m then 52 else 50))))) else (if Nat.ble 16 m then (if Nat.ble 24 m then (if Nat.ble 28 m then (if Nat.ble 30 m then (if Nat.ble 31 m then 49 else 47) else (if Nat.ble 29 m then 45 else 44)) else (if Nat.ble 26 m then (if Nat.ble 27 m then 42 else 41) else (if Nat.ble 25 m then 39 else 38))) else (if Nat.ble 20 m then (if Nat.ble 22 m then (if Nat.ble 23 m then 36 else 34) else (if Nat.ble 21 m then 33 else 31)) else (if Nat.ble 18 m then (if Nat.ble 19 m then 30 else 28) else (if Nat.ble 17 m then 26 else 25)))) else (if Nat.ble 8 m then (if Nat.ble 12 m then (if Nat.ble 14 m then (if Nat.ble 15 m then 23 else 22) else (if Nat.ble 13 m then 20 else 19)) else (if Nat.ble 10 m then (if Nat.ble 11 m then 17 else 15) else (if Nat.ble 9 m then 14 else 12))) else (if Nat.ble 4 m then (if Nat.ble 6 m then (if Nat.ble 7 m then 11 else 9) else (if Nat.ble 5 m then 7 else 6)) else (if Nat.ble 2 m then (if Nat.ble 3 m then 4 else 3) else (if Nat.ble 1 m then 1 else 0)))))))))

private theorem maxPow2Fast_ok :
    allTree9 9 0 (fun m => if Nat.ble m 300 then maxPow2Fast m == maxPow2_9 m else true) = true := rfl

private theorem maxPow2Fast_eq {m : ℕ} (hm : m ≤ 300) : maxPow2Fast m = maxPow2_9 m := by
  have h := (allTree9_eq 9 0 _).mp maxPow2Fast_ok m (by omega)
  simp only [Nat.zero_add, Nat.ble_eq.mpr hm, ↓reduceIte, beq_iff_eq] at h
  exact h

/-- Short-circuiting Horner binary-tree evaluator computing `(∑_{m < o} 3^(o-1-m) * f m, 3^o)` on `b = 0`. -/
def hornerTree : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ × ℕ
  | 0, b, o, f => if Nat.ble (b + 1) o then (f b, 3) else (0, 1)
  | d + 1, b, o, f =>
      if Nat.ble o b then (0, 1)
      else
        let l := hornerTree d b o f
        let r := hornerTree d (b + 2 ^ d) o f
        (l.1 * r.2 + r.1, l.2 * r.2)

private theorem hornerTree_eq (d b o : ℕ) (f : ℕ → ℕ) :
    (hornerTree d b o f).1 =
      ∑ m ∈ Finset.Ico (min o b) (min o (b + 2 ^ d)),
        3 ^ (min o (b + 2 ^ d) - 1 - m) * f m ∧
    (hornerTree d b o f).2 = 3 ^ (min o (b + 2 ^ d) - min o b) := by
  induction d generalizing b with
  | zero =>
      dsimp only [hornerTree]
      rw [pow_zero]
      by_cases hbo : b + 1 ≤ o
      · have hble : Nat.ble (b + 1) o = true := Nat.ble_eq.mpr hbo
        have hm1 : min o b = b := min_eq_right (by omega)
        have hm2 : min o (b + 1) = b + 1 := min_eq_right hbo
        simp only [hble, ↓reduceIte, hm1, hm2, Nat.add_sub_cancel_left]
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
        simp
      · have hble : Nat.ble (b + 1) o = false :=
          Bool.eq_false_iff.mpr fun ht => hbo (Nat.ble_eq.mp ht)
        have hm1 : min o b = o := min_eq_left (by omega)
        have hm2 : min o (b + 1) = o := min_eq_left (by omega)
        simp only [hble, Bool.false_eq_true, ↓reduceIte, hm1, hm2, Nat.sub_self, pow_zero,
          Finset.Ico_self, Finset.sum_empty, and_self]
  | succ d ih =>
      dsimp only [hornerTree]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      by_cases hob : o ≤ b
      · have hble : Nat.ble o b = true := Nat.ble_eq.mpr hob
        have hm1 : min o b = o := min_eq_left hob
        have hm2 : min o (b + 2 ^ (d + 1)) = o := min_eq_left (le_trans hob (Nat.le_add_right b _))
        simp only [hble, ↓reduceIte, hm1, hm2, Nat.sub_self, pow_zero,
          Finset.Ico_self, Finset.sum_empty, and_self]
      · have hble : Nat.ble o b = false :=
          Bool.eq_false_iff.mpr fun ht => hob (Nat.ble_eq.mp ht)
        simp only [hble, Bool.false_eq_true, ↓reduceIte]
        have ihl := ih b
        have ihr := ih (b + 2 ^ d)
        set m₁ := min o b
        set m₂ := min o (b + 2 ^ d)
        set m₃ := min o (b + 2 ^ (d + 1))
        have hm23 : min o (b + 2 ^ d + 2 ^ d) = m₃ := by dsimp only [m₃]; rw [hpow, ← Nat.add_assoc]
        rw [hm23] at ihr
        have hle12 : m₁ ≤ m₂ := min_le_min_left o (Nat.le_add_right b _)
        have hle23 : m₂ ≤ m₃ := by
          dsimp only [m₂, m₃]; rw [hpow, ← Nat.add_assoc]
          exact min_le_min_left o (Nat.le_add_right _ _)
        rw [ihl.1, ihl.2, ihr.1, ihr.2, ← pow_add, show (m₂ - m₁) + (m₃ - m₂) = m₃ - m₁ by omega]
        refine ⟨?_, rfl⟩
        rw [Finset.sum_mul]
        have hcongr :
            (∑ m ∈ Finset.Ico m₁ m₂, 3 ^ (m₂ - 1 - m) * f m * 3 ^ (m₃ - m₂)) =
              ∑ m ∈ Finset.Ico m₁ m₂, 3 ^ (m₃ - 1 - m) * f m := by
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmm : m < m₂ := (Finset.mem_Ico.mp hm).2
          rw [mul_assoc, mul_comm (f m) (3 ^ (m₃ - m₂)), ← mul_assoc, ← pow_add,
            show (m₂ - 1 - m) + (m₃ - m₂) = m₃ - 1 - m by omega]
        rw [hcongr]
        exact Finset.sum_Ico_consecutive (fun m => 3 ^ (m₃ - 1 - m) * f m) hle12 hle23

/-- Exact analytic upper-bound total `∑_{m < o} 3^(o - 1 - m) * 2^min(a_m, K - o + m)` (`K ≤ 300`). -/
def upperBound9 (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ min (maxPow2_9 m) (K - o + m)

/-- Exact analytic envelope numerator `∑_{m < o} 3^(o - 1 - m) * (2^min(a_m, K - o + m) - 2^m)` (`K ≤ 300`). -/
def envNum9 (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * (2 ^ min (maxPow2_9 m) (K - o + m) - 2 ^ m)

/-- Fast balanced Horner kernel checker testing `envNum9 K o < D * 3 ^ o` for a single `(K, o)`. -/
def checkEnvFastH (K o D : ℕ) : Bool :=
  let res := hornerTree 9 0 o fun m =>
    let cap := K - o + m
    let a := maxPow2Fast m
    let idx := if Nat.ble a cap then a else cap
    fastPow9 2 idx
  let p3 := res.2
  let lo := p3 - fastPow9 2 o
  Nat.ble (res.1 - lo + 1) (D * p3)

/-- Balanced block checker testing `K = Kmax` across `[b, b + 2^d)`. -/
def checkEnvBlockH (Kmax D d b : ℕ) : Bool :=
  let p2K := fastPow9 2 Kmax
  allTree9 d b fun o =>
    if Nat.ble o Kmax && Nat.ble p2K (fastPow9 3 o) then
      checkEnvFastH Kmax o D
    else true

private theorem ite_ble_eq_min9 (a b : ℕ) : (if Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp [hb, min_eq_left h]
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    simp [hb, min_eq_right (le_of_not_ge h)]

private theorem lowerConst_le_compConst9 (j n : ℕ) :
    3 ^ compOddCount j n - 2 ^ compOddCount j n ≤ compConst j n := by
  induction j with
  | zero => simp [compOddCount, compConst]
  | succ j ih =>
      rw [compOddCount_succ_forward, compConst_succ_forward]
      by_cases he : compIter j n % 2 = 0
      · simp only [he, ↓reduceIte, add_zero]; exact ih
      · simp only [he, ↓reduceIte]
        have ho_le : compOddCount j n ≤ j := compOddCount_le j n
        have h2j : 2 ^ compOddCount j n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) ho_le
        have h23 : 2 ^ compOddCount j n ≤ 3 ^ compOddCount j n :=
          Nat.pow_le_pow_left (by decide) _
        have hpow3 : 3 ^ (compOddCount j n + 1) = 3 * 3 ^ compOddCount j n := pow_succ' 3 _
        have hpow2 : 2 ^ (compOddCount j n + 1) = 2 * 2 ^ compOddCount j n := pow_succ' 2 _
        omega

private theorem lowerConst_eq_total9 (o : ℕ) :
    ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m = 3 ^ o - 2 ^ o := by
  induction o with
  | zero => simp
  | succ o ih =>
      rw [Finset.sum_range_succ, show o + 1 - 1 - o = 0 by omega, pow_zero, one_mul]
      have hcongr : ∑ m ∈ Finset.range o, 3 ^ (o + 1 - 1 - m) * 2 ^ m =
          3 * ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlt : m < o := Finset.mem_range.mp hm
        rw [show o + 1 - 1 - m = (o - 1 - m) + 1 by omega, pow_succ']
        ring
      rw [hcongr, ih]
      have h23 : 2 ^ o ≤ 3 ^ o := Nat.pow_le_pow_left (by decide) o
      have hp3 : 3 ^ (o + 1) = 3 * 3 ^ o := pow_succ' 3 o
      have hp2 : 2 ^ (o + 1) = 2 * 2 ^ o := pow_succ' 2 o
      omega

private theorem upperBound9_sub_eq_envNum9 {K o : ℕ} (hoK : o ≤ K) (hK : K ≤ 300) :
    3 ^ o - 2 ^ o ≤ upperBound9 K o ∧ upperBound9 K o - (3 ^ o - 2 ^ o) = envNum9 K o := by
  have hadd : envNum9 K o + ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m = upperBound9 K o := by
    unfold envNum9 upperBound9
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← mul_add, Nat.sub_add_cancel (by
      have hmlt : m < o := Finset.mem_range.mp hm
      have hma : m ≤ maxPow2_9 m := le_maxPow2_9 (by omega)
      exact Nat.pow_le_pow_right (by decide) (le_min hma (by omega)))]
  rw [lowerConst_eq_total9 o] at hadd
  omega

private theorem compOddCount_sub_le_sub9 (K j n : ℕ) (hj : j ≤ K) :
    compOddCount K n - compOddCount j n ≤ K - j := by
  have hsplit : K = j + (K - j) := by omega
  conv_lhs => rw [hsplit]
  rw [compOddCount_add_right]
  have hle := compOddCount_le (K - j) (compIter j n)
  omega

private theorem compConst_le_prefixUpper9 {K n : ℕ} (hK : K ≤ 300) (hs : IsCoeffSurv K n)
    {j : ℕ} (hj : j ≤ K) :
    compConst j n ≤
      ∑ m ∈ Finset.range (compOddCount j n),
        3 ^ (compOddCount j n - 1 - m) * 2 ^ min (maxPow2_9 m) (K - compOddCount K n + m) := by
  induction j with
  | zero => simp [compConst, compOddCount]
  | succ j ih =>
      have ihj := ih (by omega)
      rw [compConst_succ_forward, compOddCount_succ_forward]
      by_cases he : compIter j n % 2 = 0
      · simp only [he, ↓reduceIte, add_zero]; exact ihj
      · simp only [he, ↓reduceIte]
        rw [Finset.sum_range_succ, show compOddCount j n + 1 - 1 - compOddCount j n = 0 by omega,
          pow_zero, one_mul]
        have hcongr :
            ∑ m ∈ Finset.range (compOddCount j n),
              3 ^ (compOddCount j n + 1 - 1 - m) *
                2 ^ min (maxPow2_9 m) (K - compOddCount K n + m) =
            3 * ∑ m ∈ Finset.range (compOddCount j n),
              3 ^ (compOddCount j n - 1 - m) *
                2 ^ min (maxPow2_9 m) (K - compOddCount K n + m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < compOddCount j n := Finset.mem_range.mp hm
          rw [show compOddCount j n + 1 - 1 - m = (compOddCount j n - 1 - m) + 1 by omega, pow_succ']
          ring
        rw [hcongr]
        have ho_le : compOddCount j n ≤ 300 := le_trans (compOddCount_le j n) (by omega)
        have hj_le_a : j ≤ maxPow2_9 (compOddCount j n) := by
          have h2j : 2 ^ j ≤ 3 ^ compOddCount j n := by
            cases j with
            | zero => simp [compOddCount]
            | succ j' => exact hs (j' + 1) (by omega) (by omega)
          have hlt := lt_of_le_of_lt h2j (maxPow2_9_spec ho_le).2
          have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
          omega
        have hj_le_cap : j ≤ K - compOddCount K n + compOddCount j n := by
          have hdiff := compOddCount_sub_le_sub9 K j n (by omega)
          have hjk : compOddCount j n ≤ compOddCount K n := by
            conv_rhs => rw [show K = j + (K - j) by omega]
            rw [compOddCount_add_right]; omega
          omega
        have h2le : 2 ^ j ≤
            2 ^ min (maxPow2_9 (compOddCount j n)) (K - compOddCount K n + compOddCount j n) :=
          Nat.pow_le_pow_right (by decide) (le_min hj_le_a hj_le_cap)
        omega

/-- Every survivor `IsCoeffSurv K n` (`K ≤ 300`) satisfies
`3^o - 2^o ≤ compConst K n ≤ upperBound9 K o` (`o = compOddCount K n`). -/
theorem compConst_bounds_of_coeffSurv9 {K n : ℕ} (hK : K ≤ 300) (hs : IsCoeffSurv K n) :
    3 ^ compOddCount K n - 2 ^ compOddCount K n ≤ compConst K n ∧
      compConst K n ≤ upperBound9 K (compOddCount K n) :=
  ⟨lowerConst_le_compConst9 K n, compConst_le_prefixUpper9 hK hs le_rfl⟩

/-- Every `Δo = 0` collision `a < b` of `IsCoeffSurv K` (`K ≤ 300`) satisfies
`(b - a) * 3 ^ o ≤ envNum9 K o`. -/
theorem collision_diff_mul_pow3_le_envNum9 {K a b : ℕ} (hK : K ≤ 300)
    (hsa : IsCoeffSurv K a) (hsb : IsCoeffSurv K b) (hab : a < b)
    (hiter : compIter K a = compIter K b) (hodd : compOddCount K a = compOddCount K b) :
    (b - a) * 3 ^ compOddCount K a ≤ envNum9 K (compOddCount K a) := by
  set o := compOddCount K a
  have ha := comp_affine K a
  have hb := comp_affine K b
  change 2 ^ K * compIter K a = 3 ^ o * a + compConst K a at ha
  change 2 ^ K * compIter K b = 3 ^ compOddCount K b * b + compConst K b at hb
  rw [hiter] at ha
  rw [← hodd] at hb
  have hdiff : (b - a) * 3 ^ o = compConst K a - compConst K b := by
    have hmul : (b - a) * 3 ^ o + 3 ^ o * a = 3 ^ o * b := by
      have : b = (b - a) + a := (Nat.sub_add_cancel (le_of_lt hab)).symm
      conv_rhs => rw [this]
      ring
    have heq : 3 ^ o * a + compConst K a = 3 ^ o * b + compConst K b := ha.symm.trans hb
    omega
  have hba : compConst K a ≤ upperBound9 K o := (compConst_bounds_of_coeffSurv9 hK hsa).2
  have hbb : 3 ^ o - 2 ^ o ≤ compConst K b := by
    simpa [← hodd] using (compConst_bounds_of_coeffSurv9 hK hsb).1
  have hoK : o ≤ K := compOddCount_le K a
  have hsub := (upperBound9_sub_eq_envNum9 hoK hK).2
  rw [hdiff, ← hsub]
  omega

private theorem hornerTree_upperBound9 {K o : ℕ} (hK : K ≤ 300) (hoK : o ≤ K) :
    let res := hornerTree 9 0 o fun m =>
      let cap := K - o + m
      let a := maxPow2Fast m
      let idx := if Nat.ble a cap then a else cap
      fastPow9 2 idx
    res.1 = upperBound9 K o ∧ res.2 = 3 ^ o := by
  intro res
  have heq := hornerTree_eq 9 0 o fun m =>
    let cap := K - o + m
    let a := maxPow2Fast m
    let idx := if Nat.ble a cap then a else cap
    fastPow9 2 idx
  have hm0 : min o 0 = 0 := Nat.min_zero o
  have hm1 : min o (0 + 2 ^ 9) = o := min_eq_left (by omega)
  rw [hm0, hm1, Nat.Ico_zero_eq_range] at heq
  dsimp only [res]
  rw [heq.1, heq.2]
  refine ⟨?_, rfl⟩
  unfold upperBound9
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  dsimp only
  rw [maxPow2Fast_eq (by omega), ite_ble_eq_min9]
  have hmin_lt : min (maxPow2_9 m) (K - o + m) < 512 :=
    lt_of_le_of_lt (min_le_right _ _) (by omega)
  rw [fastPow9_eq 2 _ hmin_lt]

private theorem checkEnvFastH_sound {K o D : ℕ} (hK : K ≤ 300) (hoK : o ≤ K)
    (hchk : checkEnvFastH K o D = true) : envNum9 K o < D * 3 ^ o := by
  dsimp only [checkEnvFastH] at hchk
  have hht := hornerTree_upperBound9 hK hoK
  dsimp only at hht
  rw [hht.1, hht.2, fastPow9_eq 2 o (by omega)] at hchk
  have hble := Nat.ble_eq.mp hchk
  have hsub := (upperBound9_sub_eq_envNum9 hoK hK).2
  omega

private theorem checkEnvFastH_false_ge {K o D : ℕ} (hK : K ≤ 300) (hoK : o ≤ K)
    (hchk : checkEnvFastH K o D = false) : D * 3 ^ o ≤ envNum9 K o := by
  dsimp only [checkEnvFastH] at hchk
  have hht := hornerTree_upperBound9 hK hoK
  dsimp only at hht
  rw [hht.1, hht.2, fastPow9_eq 2 o (by omega)] at hchk
  have hnot : ¬ (upperBound9 K o - (3 ^ o - 2 ^ o) + 1 ≤ D * 3 ^ o) := fun h => by
    have : Nat.ble (upperBound9 K o - (3 ^ o - 2 ^ o) + 1) (D * 3 ^ o) = true := Nat.ble_eq.mpr h
    rw [hchk] at this; contradiction
  have hsub := (upperBound9_sub_eq_envNum9 hoK hK).2
  omega

private theorem envNum9_mono_top {K Kmax o : ℕ} (hKKmax : K ≤ Kmax) (hoK : o ≤ K) :
    let o' := Kmax - K + o
    o' ≤ Kmax ∧ Kmax - o' = K - o ∧ 3 ^ (o' - o) * envNum9 K o ≤ envNum9 Kmax o' := by
  intro o'
  have ho'le : o' ≤ Kmax := by dsimp only [o']; omega
  have hgap : Kmax - o' = K - o := by dsimp only [o']; omega
  refine ⟨ho'le, hgap, ?_⟩
  unfold envNum9
  rw [Finset.mul_sum]
  have hsplit : o' = o + (o' - o) := by dsimp only [o']; omega
  conv_rhs => rw [hsplit, Finset.sum_range_add]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine Finset.sum_le_sum fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  have hgap2 : Kmax - (o + (o' - o)) = K - o := by dsimp only [o']; omega
  have hexp : o + (o' - o) - 1 - m = (o' - o) + (o - 1 - m) := by dsimp only [o']; omega
  rw [hgap2, hexp, pow_add]
  ring_nf
  exact le_rfl

private theorem checkEnvBlockH_covers {Kmax D d b o : ℕ} (hKmax : Kmax ≤ 300)
    (hbo : b ≤ o) (holt : o < b + 2 ^ d) (hoK : o ≤ Kmax) (hsurv : 2 ^ Kmax ≤ 3 ^ o)
    (hchk : checkEnvBlockH Kmax D d b = true) : envNum9 Kmax o < D * 3 ^ o := by
  dsimp only [checkEnvBlockH] at hchk
  rw [fastPow9_eq 2 Kmax (by omega), allTree9_eq d b] at hchk
  have hi := hchk (o - b) (by omega)
  rw [Nat.add_sub_cancel' hbo] at hi
  have hcond : (Nat.ble o Kmax && Nat.ble (2 ^ Kmax) (3 ^ o)) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact ⟨hoK, hsurv⟩
  rw [fastPow9_eq 3 o (by omega), hcond] at hi
  simp only [↓reduceIte] at hi
  exact checkEnvFastH_sound hKmax hoK hi

private theorem checkEnvMultiBlockH_sound {Kmax D lo : ℕ} (_hKmax : Kmax ≤ 300)
    (hlo : 1 ≤ lo → 3 ^ (lo - 1) < 2 ^ Kmax)
    (hcovers : ∀ o' : ℕ, lo ≤ o' → o' ≤ Kmax → envNum9 Kmax o' < D * 3 ^ o') :
    ∀ K o : ℕ, 2 ≤ K → K ≤ Kmax → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < D * 3 ^ o := by
  intro K o _ hKKmax hoK hsurv
  set o' := Kmax - K + o
  have ho'le : o' ≤ Kmax := by dsimp only [o']; omega
  have hpow23 : 2 ^ Kmax ≤ 3 ^ o' := by
    have hsplitK : Kmax = (Kmax - K) + K := by omega
    have hsplitO : o' = (Kmax - K) + o := rfl
    conv_lhs => rw [hsplitK, pow_add]
    conv_rhs => rw [hsplitO, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hsurv
  have hge_lo : lo ≤ o' := by
    by_contra hlt
    have ho'lt : o' < lo := Nat.lt_of_not_ge hlt
    have hlo1 : 1 ≤ lo := by omega
    have h3le : 3 ^ o' ≤ 3 ^ (lo - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hbad := hlo hlo1
    omega
  have htop_lt : envNum9 Kmax o' < D * 3 ^ o' := hcovers o' hge_lo ho'le
  have hmono := (envNum9_mono_top hKKmax hoK).2.2
  have hsplit3 : 3 ^ o' = 3 ^ (o' - o) * 3 ^ o := by
    conv_lhs => rw [show o' = (o' - o) + o by dsimp only [o']; omega, pow_add]
  have hmul : 3 ^ (o' - o) * envNum9 K o < 3 ^ (o' - o) * (D * 3 ^ o) := by
    have hlt := lt_of_le_of_lt hmono htop_lt
    dsimp only [o'] at hlt hsplit3 ⊢
    rw [hsplit3] at hlt
    linarith
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem p215_lo_chk : Nat.ble (fastPow9 3 135 + 1) (fastPow9 2 215) = true := rfl
private theorem p215_hi_chk : Nat.ble (fastPow9 2 215) (fastPow9 3 136) = true := rfl
private theorem p241_lo_chk : Nat.ble (fastPow9 3 152 + 1) (fastPow9 2 241) = true := rfl
private theorem p241_hi_chk : Nat.ble (fastPow9 2 241) (fastPow9 3 153) = true := rfl
private theorem p267_lo_chk : Nat.ble (fastPow9 3 168 + 1) (fastPow9 2 267) = true := rfl
private theorem p267_hi_chk : Nat.ble (fastPow9 2 267) (fastPow9 3 169) = true := rfl
private theorem p293_lo_chk : Nat.ble (fastPow9 3 184 + 1) (fastPow9 2 293) = true := rfl
private theorem p293_hi_chk : Nat.ble (fastPow9 2 293) (fastPow9 3 185) = true := rfl
private theorem p300_lo_chk : Nat.ble (fastPow9 3 189 + 1) (fastPow9 2 300) = true := rfl
private theorem p300_hi_chk : Nat.ble (fastPow9 2 300) (fastPow9 3 190) = true := rfl

private theorem p215_lo : 3 ^ 135 < 2 ^ 215 := by
  have h := Nat.ble_eq.mp p215_lo_chk
  rw [fastPow9_eq 3 135 (by decide), fastPow9_eq 2 215 (by decide)] at h
  exact Nat.succ_le_iff.mp h
private theorem p215_hi : 2 ^ 215 ≤ 3 ^ 136 := by
  have h := Nat.ble_eq.mp p215_hi_chk
  rw [fastPow9_eq 2 215 (by decide), fastPow9_eq 3 136 (by decide)] at h; exact h
private theorem p241_lo : 3 ^ 152 < 2 ^ 241 := by
  have h := Nat.ble_eq.mp p241_lo_chk
  rw [fastPow9_eq 3 152 (by decide), fastPow9_eq 2 241 (by decide)] at h
  exact Nat.succ_le_iff.mp h
private theorem p241_hi : 2 ^ 241 ≤ 3 ^ 153 := by
  have h := Nat.ble_eq.mp p241_hi_chk
  rw [fastPow9_eq 2 241 (by decide), fastPow9_eq 3 153 (by decide)] at h; exact h
private theorem p267_lo : 3 ^ 168 < 2 ^ 267 := by
  have h := Nat.ble_eq.mp p267_lo_chk
  rw [fastPow9_eq 3 168 (by decide), fastPow9_eq 2 267 (by decide)] at h
  exact Nat.succ_le_iff.mp h
private theorem p267_hi : 2 ^ 267 ≤ 3 ^ 169 := by
  have h := Nat.ble_eq.mp p267_hi_chk
  rw [fastPow9_eq 2 267 (by decide), fastPow9_eq 3 169 (by decide)] at h; exact h
private theorem p293_lo : 3 ^ 184 < 2 ^ 293 := by
  have h := Nat.ble_eq.mp p293_lo_chk
  rw [fastPow9_eq 3 184 (by decide), fastPow9_eq 2 293 (by decide)] at h
  exact Nat.succ_le_iff.mp h
private theorem p293_hi : 2 ^ 293 ≤ 3 ^ 185 := by
  have h := Nat.ble_eq.mp p293_hi_chk
  rw [fastPow9_eq 2 293 (by decide), fastPow9_eq 3 185 (by decide)] at h; exact h
private theorem p300_lo : 3 ^ 189 < 2 ^ 300 := by
  have h := Nat.ble_eq.mp p300_lo_chk
  rw [fastPow9_eq 3 189 (by decide), fastPow9_eq 2 300 (by decide)] at h
  exact Nat.succ_le_iff.mp h
private theorem p300_hi : 2 ^ 300 ≤ 3 ^ 190 := by
  have h := Nat.ble_eq.mp p300_hi_chk
  rw [fastPow9_eq 2 300 (by decide), fastPow9_eq 3 190 (by decide)] at h; exact h

private theorem e215a : checkEnvBlockH 215 32 5 136 = true := rfl
private theorem e215b : checkEnvBlockH 215 32 5 168 = true := rfl
private theorem e215c : checkEnvBlockH 215 32 4 200 = true := rfl

private theorem e241a : checkEnvBlockH 241 36 5 153 = true := rfl
private theorem e241b : checkEnvBlockH 241 36 5 185 = true := rfl
private theorem e241c : checkEnvBlockH 241 36 5 217 = true := rfl

private theorem e267a : checkEnvBlockH 267 40 5 169 = true := rfl
private theorem e267b : checkEnvBlockH 267 40 5 201 = true := rfl
private theorem e267c : checkEnvBlockH 267 40 5 233 = true := rfl
private theorem e267d : checkEnvBlockH 267 40 2 265 = true := rfl

private theorem e293a : checkEnvBlockH 293 44 5 185 = true := rfl
private theorem e293b : checkEnvBlockH 293 44 5 217 = true := rfl
private theorem e293c : checkEnvBlockH 293 44 5 249 = true := rfl
private theorem e293d : checkEnvBlockH 293 44 4 281 = true := rfl

private theorem e300a : checkEnvBlockH 300 48 5 190 = true := rfl
private theorem e300b : checkEnvBlockH 300 48 5 222 = true := rfl
private theorem e300c : checkEnvBlockH 300 48 5 254 = true := rfl
private theorem e300d : checkEnvBlockH 300 48 4 286 = true := rfl

private theorem c216 : checkEnvFastH 216 137 32 = false := rfl
private theorem c242 : checkEnvFastH 242 154 36 = false := rfl
private theorem c268 : checkEnvFastH 268 170 40 = false := rfl
private theorem c294 : checkEnvFastH 294 186 44 = false := rfl

private theorem env215_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 215 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 32 * 3 ^ o :=
  checkEnvMultiBlockH_sound (by decide) (fun _ => p215_lo) fun o' hlo hoK => by
    have hsurv : 2 ^ 215 ≤ 3 ^ o' := le_trans p215_hi (Nat.pow_le_pow_right (by decide) hlo)
    by_cases h1 : o' < 168
    · exact checkEnvBlockH_covers (by decide) hlo (by omega) hoK hsurv e215a
    · by_cases h2 : o' < 200
      · exact checkEnvBlockH_covers (by decide) (by omega) (by omega) hoK hsurv e215b
      · exact checkEnvBlockH_covers (by decide) (by omega) (by norm_num; omega) hoK hsurv e215c

private theorem env241_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 241 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 36 * 3 ^ o :=
  checkEnvMultiBlockH_sound (by decide) (fun _ => p241_lo) fun o' hlo hoK => by
    have hsurv : 2 ^ 241 ≤ 3 ^ o' := le_trans p241_hi (Nat.pow_le_pow_right (by decide) hlo)
    by_cases h1 : o' < 185
    · exact checkEnvBlockH_covers (by decide) hlo (by omega) hoK hsurv e241a
    · by_cases h2 : o' < 217
      · exact checkEnvBlockH_covers (by decide) (by omega) (by omega) hoK hsurv e241b
      · exact checkEnvBlockH_covers (by decide) (by omega) (by norm_num; omega) hoK hsurv e241c

private theorem env267_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 267 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 40 * 3 ^ o :=
  checkEnvMultiBlockH_sound (by decide) (fun _ => p267_lo) fun o' hlo hoK => by
    have hsurv : 2 ^ 267 ≤ 3 ^ o' := le_trans p267_hi (Nat.pow_le_pow_right (by decide) hlo)
    by_cases h1 : o' < 201
    · exact checkEnvBlockH_covers (by decide) hlo (by omega) hoK hsurv e267a
    · by_cases h2 : o' < 233
      · exact checkEnvBlockH_covers (by decide) (by omega) (by omega) hoK hsurv e267b
      · by_cases h3 : o' < 265
        · exact checkEnvBlockH_covers (by decide) (by omega) (by omega) hoK hsurv e267c
        · exact checkEnvBlockH_covers (by decide) (by omega) (by norm_num; omega) hoK hsurv e267d

private theorem env293_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 293 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 44 * 3 ^ o :=
  checkEnvMultiBlockH_sound (by decide) (fun _ => p293_lo) fun o' hlo hoK => by
    have hsurv : 2 ^ 293 ≤ 3 ^ o' := le_trans p293_hi (Nat.pow_le_pow_right (by decide) hlo)
    by_cases h1 : o' < 217
    · exact checkEnvBlockH_covers (by decide) hlo (by omega) hoK hsurv e293a
    · by_cases h2 : o' < 249
      · exact checkEnvBlockH_covers (by decide) (by omega) (by omega) hoK hsurv e293b
      · by_cases h3 : o' < 281
        · exact checkEnvBlockH_covers (by decide) (by omega) (by omega) hoK hsurv e293c
        · exact checkEnvBlockH_covers (by decide) (by omega) (by norm_num; omega) hoK hsurv e293d

private theorem env300_all :
    ∀ K o : ℕ, 2 ≤ K → K ≤ 300 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < 48 * 3 ^ o :=
  checkEnvMultiBlockH_sound (by decide) (fun _ => p300_lo) fun o' hlo hoK => by
    have hsurv : 2 ^ 300 ≤ 3 ^ o' := le_trans p300_hi (Nat.pow_le_pow_right (by decide) hlo)
    by_cases h1 : o' < 222
    · exact checkEnvBlockH_covers (by decide) hlo (by omega) hoK hsurv e300a
    · by_cases h2 : o' < 254
      · exact checkEnvBlockH_covers (by decide) (by omega) (by omega) hoK hsurv e300b
      · by_cases h3 : o' < 286
        · exact checkEnvBlockH_covers (by decide) (by omega) (by omega) hoK hsurv e300c
        · exact checkEnvBlockH_covers (by decide) (by omega) (by norm_num; omega) hoK hsurv e300d

private theorem surv_collision_diff_lt_of_env9 {Kmax D : ℕ} (hKmax : Kmax ≤ 300)
    (henv : ∀ K o : ℕ, 2 ≤ K → K ≤ Kmax → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum9 K o < D * 3 ^ o)
    {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKKmax : K ≤ Kmax) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < D := by
  have hK1 : 1 ≤ K := by omega
  have hodd : compOddCount K (off + r₁) = compOddCount K (off + r₂) :=
    surv_compIter_eq_forces_deltaO_zero hK1 hoff hr₁ hr₂ hs₁ hs₂ heq
  have hsurvK : 2 ^ K ≤ 3 ^ compOddCount K (off + r₁) := hs₁ K hK1 le_rfl
  have hoK : compOddCount K (off + r₁) ≤ K := compOddCount_le K _
  have hdiff_le := collision_diff_mul_pow3_le_envNum9 (by omega) hs₁ hs₂ (by omega) heq hodd
  have henv_lt := henv K (compOddCount K (off + r₁)) hK2 hKKmax hoK hsurvK
  have hmul : (off + r₂ - (off + r₁)) * 3 ^ compOddCount K (off + r₁) <
      D * 3 ^ compOddCount K (off + r₁) := lt_of_le_of_lt hdiff_le henv_lt
  have hpos : 0 < 3 ^ compOddCount K (off + r₁) := by positivity
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  omega

/-- **`d ≥ 32` Impossibility Theorem (`2 ≤ K ≤ 215`, `2^{215}` Scale!)**:
For ALL `2 ≤ K ≤ 215` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ < 32` and `r₂ - r₁ ∈ {4, 8, 12, 16, 20, 24, 28}`. -/
theorem surv_no_diff_ge_32_le_215 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK215 : K ≤ 215) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 32 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16 ∨
        r₂ - r₁ = 20 ∨ r₂ - r₁ = 24 ∨ r₂ - r₁ = 28) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt32 := surv_collision_diff_lt_of_env9 (by decide) env215_all
    hK2 hK215 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 36` Impossibility Theorem (`2 ≤ K ≤ 241`, `2^{241}` Scale!)**:
For ALL `2 ≤ K ≤ 241` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ < 36` and `r₂ - r₁ ∈ {4, 8, 12, 16, 20, 24, 28, 32}`. -/
theorem surv_no_diff_ge_36_le_241 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK241 : K ≤ 241) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 36 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16 ∨
        r₂ - r₁ = 20 ∨ r₂ - r₁ = 24 ∨ r₂ - r₁ = 28 ∨ r₂ - r₁ = 32) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt36 := surv_collision_diff_lt_of_env9 (by decide) env241_all
    hK2 hK241 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 40` Impossibility Theorem (`2 ≤ K ≤ 267`, `2^{267}` Scale!)**:
For ALL `2 ≤ K ≤ 267` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ < 40` and `r₂ - r₁ ∈ {4, 8, 12, 16, 20, 24, 28, 32, 36}`. -/
theorem surv_no_diff_ge_40_le_267 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK267 : K ≤ 267) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 40 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16 ∨
        r₂ - r₁ = 20 ∨ r₂ - r₁ = 24 ∨ r₂ - r₁ = 28 ∨ r₂ - r₁ = 32 ∨ r₂ - r₁ = 36) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt40 := surv_collision_diff_lt_of_env9 (by decide) env267_all
    hK2 hK267 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 44` Impossibility Theorem (`2 ≤ K ≤ 293`, `2^{293}` Scale!)**:
For ALL `2 ≤ K ≤ 293` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ < 44` and `r₂ - r₁ ∈ {4, 8, 12, 16, 20, 24, 28, 32, 36, 40}`. -/
theorem surv_no_diff_ge_44_le_293 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK293 : K ≤ 293) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 44 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16 ∨ r₂ - r₁ = 20 ∨
        r₂ - r₁ = 24 ∨ r₂ - r₁ = 28 ∨ r₂ - r₁ = 32 ∨ r₂ - r₁ = 36 ∨ r₂ - r₁ = 40) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt44 := surv_collision_diff_lt_of_env9 (by decide) env293_all
    hK2 hK293 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 48` Triple-Century Impossibility Theorem (`2 ≤ K ≤ 300`, `2^{300}` Scale!)**:
For ALL `2 ≤ K ≤ 300` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies
`r₂ - r₁ < 48` (`r₂ - r₁ ∈ {4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44}`). -/
theorem surv_no_diff_ge_48_le_300 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK300 : K ≤ 300) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 48 ∧
      (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16 ∨ r₂ - r₁ = 20 ∨
        r₂ - r₁ = 24 ∨ r₂ - r₁ = 28 ∨ r₂ - r₁ = 32 ∨ r₂ - r₁ = 36 ∨ r₂ - r₁ = 40 ∨ r₂ - r₁ = 44) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt48 := surv_collision_diff_lt_of_env9 (by decide) env300_all
    hK2 hK300 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **Triple-Century Crossing Ladder Thresholds (`K = 216, 242, 268, 294`)**:
`envNum9 K o` first reaches `32 * 3^o` at `(K = 216, o = 137)`, `36 * 3^o` at `(K = 242, o = 154)`,
`40 * 3^o` at `(K = 268, o = 170)`, and `44 * 3^o` at `(K = 294, o = 186)`. -/
theorem triple_century_crossing_thresholds :
    32 * 3 ^ 137 ≤ envNum9 216 137 ∧
    36 * 3 ^ 154 ≤ envNum9 242 154 ∧
    40 * 3 ^ 170 ≤ envNum9 268 170 ∧
    44 * 3 ^ 186 ≤ envNum9 294 186 :=
  ⟨checkEnvFastH_false_ge (by decide) (by decide) c216,
   checkEnvFastH_false_ge (by decide) (by decide) c242,
   checkEnvFastH_false_ge (by decide) (by decide) c268,
   checkEnvFastH_false_ge (by decide) (by decide) c294⟩

/-! ### Chunked `O(K)` Kernel Verifier, `{28, 32, 36}` Witnesses, & `{4..36}` Nonet -/

/-- `O(rem)` kernel loop certifying Terras survival (`2^t ≤ 3^o`), non-dropping (`r0 ≤ cur`),
final state `compIter`, and odd count `compOddCount`. -/
def trajCheckLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o =>
      let odd := cur % 2 == 1
      let cur' := if odd then (3 * cur + 1) / 2 else cur / 2
      let o' := if odd then o + 1 else o
      let p2' := 2 * p2t
      let survHere := Nat.ble p2' (3 ^ o')
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop rem (t + 1) r0 p2' cur' o'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

/-- Chunked kernel verifier checking a list of `(k_i, mid_i, o_i)` segments along a compressed trajectory. -/
def trajCheckChunks (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop k t r0 (fastPow9 2 t) cur o
      res.1 && res.2.1 && (res.2.2.1 == mid) && (res.2.2.2 == oNext) &&
        trajCheckChunks r0 (t + k) mid oNext rest

private def chunksLen : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen rest

private def chunksLast (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast mid oNext rest

private theorem trajCheckLoop_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop rem t r₀ (2 ^ t) cur o
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
      exact ⟨fun _ h1 h0 => by omega, fun _ h1 h0 => by omega⟩
  | succ rem ih =>
      have hpow : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
      have ih_spec := ih (t + 1) (_root_.compStep cur)
      by_cases hodd : cur % 2 = 1
      · have hbo : (cur % 2 == 1) = true := beq_iff_eq.mpr hodd
        have hstep : (3 * cur + 1) / 2 = _root_.compStep cur := (compStep_odd hodd).symm
        have ih' := ih_spec (o + 1)
        dsimp only at ih'
        simp only [trajCheckLoop, hbo, ↓reduceIte, hstep, hpow]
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
            refine ⟨?_, ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            · have h1 := h 1 le_rfl (by omega)
              simpa [compOddCount, show ¬ cur % 2 = 0 by omega] using h1
            · have h1 := h (j + 1) (by omega) (by omega)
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
        have hbo : (cur % 2 == 1) = false := beq_false_of_ne hodd
        have hstep : cur / 2 = _root_.compStep cur := (compStep_even hev).symm
        have ih' := ih_spec o
        dsimp only at ih'
        simp only [trajCheckLoop, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow]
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
            refine ⟨?_, ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            · have h1 := h 1 le_rfl (by omega)
              simpa [compOddCount, hev] using h1
            · have h1 := h (j + 1) (by omega) (by omega)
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

private theorem trajCheckChunks_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen chunks < 512 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks r₀ t cur o chunks = true →
      let K := t + chunksLen chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen, chunksLast] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen] at hlt
      dsimp only [trajCheckChunks] at hchk
      rw [fastPow9_eq 2 t (by omega)] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid⟩, hoNext⟩, hrest⟩
      have s := trajCheckLoop_sound k t r₀ cur o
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
          rw [← hcur, ← compIter_add, Nat.sub_add_cancel (by omega)] at hj
          exact hj
      have hsub := ih (t + k) mid oNext (by omega) hcur_next ho_next hsurv_next hnd_next hrest
      simpa [chunksLen, chunksLast, Nat.add_assoc] using hsub

private theorem witness_chunks_of_checks {a b K target oEnd : ℕ}
    (ca cb : List (ℕ × ℕ × ℕ))
    (hK : chunksLen ca = K) (hKb : chunksLen cb = K) (hK512 : K < 512)
    (hla : chunksLast a 0 ca = (target, oEnd))
    (hlb : chunksLast b 0 cb = (target, oEnd))
    (ha : trajCheckChunks a 0 a 0 ca = true)
    (hb : trajCheckChunks b 0 b 0 cb = true) :
    IsCoeffSurv K a ∧ IsCoeffSurv K b ∧
      (∀ t ≤ K, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount K a = oEnd ∧ compOddCount K b = oEnd ∧
      compIter K a = target ∧ compIter K b = target ∧
      (∀ q : ℕ, compIter K (2 ^ K * q + a) = compIter K (2 ^ K * q + b)) := by
  have hsa0 : IsCoeffSurv 0 a := fun _ h1 h0 => by omega
  have hsb0 : IsCoeffSurv 0 b := fun _ h1 h0 => by omega
  have sa := trajCheckChunks_aux a ca 0 a 0 (by omega) (compIter_zero a) (by simp [compOddCount]) hsa0
    (fun j hj => by rw [Nat.le_zero.mp hj, compIter_zero]) ha
  have sb := trajCheckChunks_aux b cb 0 b 0 (by omega) (compIter_zero b) (by simp [compOddCount]) hsb0
    (fun j hj => by rw [Nat.le_zero.mp hj, compIter_zero]) hb
  rw [Nat.zero_add, hK, hla] at sa
  rw [Nat.zero_add, hKb, hlb] at sb
  refine ⟨sa.1, sb.1, fun t ht => ⟨sa.2.1 t ht, sb.2.1 t ht⟩,
    sa.2.2.2, sb.2.2.2, sa.2.2.1, sb.2.2.1, fun q => ?_⟩
  rw [compIter_add_two_pow_mul, compIter_add_two_pow_mul, sa.2.2.2, sb.2.2.2, sa.2.2.1, sb.2.2.1]

/-- Base residue `r₁` of the certified `d = +20` `S_{151}` collision witness (`[GR3]`). -/
def w20R1 : ℕ := 1029488142938036402403062885006569338182248519
/-- Common compressed step-`151` target of the `d = +20` `S_{151}` witness pair (`[GR3]`). -/
def w20End : ℕ := 2294734562322186313094502732584610042105728105
/-- Base residue `r₁` of the certified `d = +24` `S_{171}` collision witness (`[GS2]`). -/
def w24R1 : ℕ := 1486085296486647113427476721970029120899877203716583
/-- Common compressed step-`171` target of the `d = +24` `S_{171}` witness pair (`[GS2]`). -/
def w24End : ℕ := 5036527889087888172145561751866432087465090342492049
/-- Base residue `r₁` of the certified `d = +28` `S_{206}` collision witness (`[GU3]`). -/
def w28R1 : ℕ := 58985716301218725982620627020165282874326814426408894089623615
/-- Common compressed step-`206` target of the `d = +28` `S_{206}` witness pair (`[GU3]`). -/
def w28End : ℕ := 182579544471282220582315529059026252194712214954103148969857870
/-- Base residue `r₁` of the certified `d = +32` `S_{228}` collision witness (`[GV3]`). -/
def w32R1 : ℕ := 268110310415666258168556724542129648129563185180404946408800980900831
/-- Common compressed step-`228` target of the `d = +32` `S_{228}` witness pair (`[GV3]`). -/
def w32End : ℕ := 946360136954603027824164371493492089558368199503674298207840633536821
/-- Base residue `r₁` of the certified `d = +36` `S_{249}` collision witness (`[GW3]`). -/
def w36R1 : ℕ := 15089884920837414009531396573116564679867915940464903733050974478267047323
/-- Common compressed step-`249` target of the `d = +36` `S_{249}` witness pair (`[GW3]`). -/
def w36End : ℕ := 40492561747876757449502531832921385905811066599537494822486757892519172957

private def w20AChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 1206227675218927703890900559707630554496708315, 38),
   (60, 1413309336726991975257449506100611593816363001, 76),
   (31, w20End, 96)]
private def w20BChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 879339975234598296136466508026862674228100373174, 44),
   (60, 9272722558265794349664126209526112667029157691113, 84),
   (31, w20End, 96)]
private def w24AChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 1741212101037292883013348701525434070202619402790779, 38),
   (60, 2040138333894043460199308116456827578319212848369657, 76),
   (51, w24End, 109)]
private def w24BChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 11424092594905678605450580830708372934599385901710430042, 46),
   (60, 13385347608678819142367660552073245741352355498153388366, 84),
   (51, w24End, 109)]
private def w28AChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 69112212640048553015463305057895521353738709757350652836980603, 38),
   (60, 80977196438735083546969958526917002587333539475356138956771321, 76),
   (60, 94879126171656066801438167959492514586377311235805660754740809, 114),
   (26, w28End, 131)]
private def w28BChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 4081007044182227007010092700363672640416917072461798699370869150750, 48),
   (60, 177097128611513627717223299298367484658498450832603875898458918206, 83),
   (60, 207500648937411818094745273327410129400407179672706980070618162811, 121),
   (26, w28End, 131)]
private def w32AChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 314138709273487313380771920333456111663401600125618835151749711375227, 38),
   (60, 368069129870532267933981517972277578631266194461946142784846496911353, 76),
   (60, 431258168332598295540655080769761269487117833976765608635912956057515, 114),
   (48, w32End, 145)]
private def w32BChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 229007119060372251454582729923089505402619766491576130825625539592561974, 44),
   (60, 804967187026854069971617579805371064466579167288276214270459288745177502, 83),
   (60, 8488454527290532251126713954791211067314940326164677474780674714080291639, 123),
   (48, w32End, 145)]
private def w36AChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 17680472506887738380845873356126917519551874640769241804340213793257039739, 38),
   (60, 20715804640441584168310517712150183119110725699489781787119579689272594425, 76),
   (60, 24272233772811234325327829849693753124026562639192987401007470237915249465, 114),
   (60, 28439220322239917440528527158375513832339185320937170574915253828490832033, 152),
   (9, w36End, 158)]
private def w36BChunks : List (ℕ × ℕ × ℕ) :=
  [(60, 348004740353071354550189325268646117537339548554260986434828428092678313839273, 47),
   (60, 11009227933920915931991109843462805467003323176462549122728616549646716868094618, 88),
   (60, 38697780565369725543259641669453293561957401426606081252136432972123754299369615, 127),
   (60, 6910730538304299938048432099485249861258422032987732449704406680323272184660, 157),
   (9, w36End, 158)]

private theorem w20_a_chk : trajCheckChunks w20R1 0 w20R1 0 w20AChunks = true := rfl
private theorem w20_b_chk : trajCheckChunks (w20R1 + 20) 0 (w20R1 + 20) 0 w20BChunks = true := rfl
private theorem w24_a_chk : trajCheckChunks w24R1 0 w24R1 0 w24AChunks = true := rfl
private theorem w24_b_chk : trajCheckChunks (w24R1 + 24) 0 (w24R1 + 24) 0 w24BChunks = true := rfl
private theorem w28_a_chk : trajCheckChunks w28R1 0 w28R1 0 w28AChunks = true := rfl
private theorem w28_b_chk : trajCheckChunks (w28R1 + 28) 0 (w28R1 + 28) 0 w28BChunks = true := rfl
private theorem w32_a_chk : trajCheckChunks w32R1 0 w32R1 0 w32AChunks = true := rfl
private theorem w32_b_chk : trajCheckChunks (w32R1 + 32) 0 (w32R1 + 32) 0 w32BChunks = true := rfl
private theorem w36_a_chk : trajCheckChunks w36R1 0 w36R1 0 w36AChunks = true := rfl
private theorem w36_b_chk : trajCheckChunks (w36R1 + 36) 0 (w36R1 + 36) 0 w36BChunks = true := rfl

private theorem w20_lt_chk : Nat.ble (w20R1 + 1) (fastPow9 2 151) = true := rfl
private theorem w24_lt_chk : Nat.ble (w24R1 + 1) (fastPow9 2 171) = true := rfl
private theorem w28_lt_chk : Nat.ble (w28R1 + 1) (fastPow9 2 206) = true := rfl
private theorem w32_lt_chk : Nat.ble (w32R1 + 1) (fastPow9 2 228) = true := rfl
private theorem w36_lt_chk : Nat.ble (w36R1 + 1) (fastPow9 2 249) = true := rfl

private theorem w20_pair :
    IsCoeffSurv 151 w20R1 ∧ IsCoeffSurv 151 (w20R1 + 20) ∧
      (∀ t ≤ 151, w20R1 ≤ compIter t w20R1 ∧ w20R1 + 20 ≤ compIter t (w20R1 + 20)) ∧
      compOddCount 151 w20R1 = 96 ∧ compOddCount 151 (w20R1 + 20) = 96 ∧
      compIter 151 w20R1 = w20End ∧ compIter 151 (w20R1 + 20) = w20End ∧
      (∀ q : ℕ, compIter 151 (2 ^ 151 * q + w20R1) = compIter 151 (2 ^ 151 * q + (w20R1 + 20))) :=
  witness_chunks_of_checks w20AChunks w20BChunks rfl rfl (by decide) rfl rfl w20_a_chk w20_b_chk

private theorem w24_pair :
    IsCoeffSurv 171 w24R1 ∧ IsCoeffSurv 171 (w24R1 + 24) ∧
      (∀ t ≤ 171, w24R1 ≤ compIter t w24R1 ∧ w24R1 + 24 ≤ compIter t (w24R1 + 24)) ∧
      compOddCount 171 w24R1 = 109 ∧ compOddCount 171 (w24R1 + 24) = 109 ∧
      compIter 171 w24R1 = w24End ∧ compIter 171 (w24R1 + 24) = w24End ∧
      (∀ q : ℕ, compIter 171 (2 ^ 171 * q + w24R1) = compIter 171 (2 ^ 171 * q + (w24R1 + 24))) :=
  witness_chunks_of_checks w24AChunks w24BChunks rfl rfl (by decide) rfl rfl w24_a_chk w24_b_chk

/-- **Certified Explicit `d = +28` `S_{206}` Witness (`K = 206, o = 131`, `[GU3]`)**:
`r₁ = 58,985,716,301,218,725,982,620,627,020,165,282,874,326,814,426,408,894,089,623,615 < 2^{206}`
(`r₁ % 128 = 63`) and `r₂ = r₁ + 28` both survive Terras coefficients and stay non-dropping through
`t ≤ 206` with `compOddCount 206 = 131` and exact arithmetic-progression collision `2^{206} * q`. -/
theorem witness_d28_s206 :
    let r₁ := w28R1
    let r₂ := r₁ + 28
    r₁ < 2 ^ 206 ∧ r₁ % 128 = 63 ∧
      IsCoeffSurv 206 r₁ ∧ IsCoeffSurv 206 r₂ ∧
      (∀ t ≤ 206, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 206 r₁ = 131 ∧ compOddCount 206 r₂ = 131 ∧
      compIter 206 r₁ = w28End ∧ compIter 206 r₂ = w28End ∧
      (∀ q : ℕ, compIter 206 (2 ^ 206 * q + r₁) = compIter 206 (2 ^ 206 * q + r₂)) := by
  have hlt : w28R1 < 2 ^ 206 := by
    have h := Nat.ble_eq.mp w28_lt_chk
    rw [fastPow9_eq 2 206 (by decide)] at h
    exact Nat.succ_le_iff.mp h
  exact ⟨hlt, by norm_num [w28R1],
    witness_chunks_of_checks w28AChunks w28BChunks rfl rfl (by decide) rfl rfl w28_a_chk w28_b_chk⟩

/-- **Certified Explicit `d = +32` `S_{228}` Witness (`K = 228, o = 145`, `[GV3]`)**:
`r₁ = 268,110,310,415,666,258,168,556,724,542,129,648,129,563,185,180,404,946,408,800,980,900,831 < 2^{228}`
(`r₁ % 128 = 95`) and `r₂ = r₁ + 32` both survive Terras coefficients and stay non-dropping through
`t ≤ 228` with `compOddCount 228 = 145` and exact arithmetic-progression collision `2^{228} * q`. -/
theorem witness_d32_s228 :
    let r₁ := w32R1
    let r₂ := r₁ + 32
    r₁ < 2 ^ 228 ∧ r₁ % 128 = 95 ∧
      IsCoeffSurv 228 r₁ ∧ IsCoeffSurv 228 r₂ ∧
      (∀ t ≤ 228, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 228 r₁ = 145 ∧ compOddCount 228 r₂ = 145 ∧
      compIter 228 r₁ = w32End ∧ compIter 228 r₂ = w32End ∧
      (∀ q : ℕ, compIter 228 (2 ^ 228 * q + r₁) = compIter 228 (2 ^ 228 * q + r₂)) := by
  have hlt : w32R1 < 2 ^ 228 := by
    have h := Nat.ble_eq.mp w32_lt_chk
    rw [fastPow9_eq 2 228 (by decide)] at h
    exact Nat.succ_le_iff.mp h
  exact ⟨hlt, by norm_num [w32R1],
    witness_chunks_of_checks w32AChunks w32BChunks rfl rfl (by decide) rfl rfl w32_a_chk w32_b_chk⟩

/-- **Certified Explicit `d = +36` `S_{249}` Witness (`K = 249, o = 158`, First `< 7.0` Ratio, `[GW3]`)**:
`r₁ = 15,089,884,920,837,414,009,531,396,573,116,564,679,867,915,940,464,903,733,050,974,478,267,047,323 < 2^{249}`
(`r₁ % 128 = 27`, `249 < 7 * 36`) and `r₂ = r₁ + 36` both survive Terras coefficients and stay
non-dropping through `t ≤ 249` with `compOddCount 249 = 158` and exact arithmetic-progression
collision `2^{249} * q`. -/
theorem witness_d36_s249 :
    let r₁ := w36R1
    let r₂ := r₁ + 36
    r₁ < 2 ^ 249 ∧ r₁ % 128 = 27 ∧ (249 : ℕ) < 7 * 36 ∧
      IsCoeffSurv 249 r₁ ∧ IsCoeffSurv 249 r₂ ∧
      (∀ t ≤ 249, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 249 r₁ = 158 ∧ compOddCount 249 r₂ = 158 ∧
      compIter 249 r₁ = w36End ∧ compIter 249 r₂ = w36End ∧
      (∀ q : ℕ, compIter 249 (2 ^ 249 * q + r₁) = compIter 249 (2 ^ 249 * q + r₂)) := by
  have hlt : w36R1 < 2 ^ 249 := by
    have h := Nat.ble_eq.mp w36_lt_chk
    rw [fastPow9_eq 2 249 (by decide)] at h
    exact Nat.succ_le_iff.mp h
  exact ⟨hlt, by norm_num [w36R1], by decide,
    witness_chunks_of_checks w36AChunks w36BChunks rfl rfl (by decide) rfl rfl w36_a_chk w36_b_chk⟩

/-- **Complete `{4, 8, 12, 16, 20, 24, 28, 32, 36}` `4ℤ` Collision Nonet**:
Every nonzero spacing `d ∈ {4, 8, 12, 16, 20, 24, 28, 32, 36}` is realized by a certified
non-dropping `S_K` equal-output collision pair: `(4, K=43)`, `(8, K=67)`, `(12, K=94)`,
`(16, K=119)`, `(20, K=151)`, `(24, K=171)`, `(28, K=206)`, `(32, K=228)`, `(36, K=249)`. -/
theorem four_z_witness_nonet :
    (IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463) ∧
    (IsCoeffSurv 67 143295685806159055079 ∧ IsCoeffSurv 67 143295685806159055087 ∧
      compIter 67 143295685806159055079 = compIter 67 143295685806159055087) ∧
    (IsCoeffSurv 94 2395435434099759426724095835 ∧ IsCoeffSurv 94 2395435434099759426724095847 ∧
      compIter 94 2395435434099759426724095835 = compIter 94 2395435434099759426724095847) ∧
    (IsCoeffSurv 119 28902872408205883882443300800295215 ∧
      IsCoeffSurv 119 28902872408205883882443300800295231 ∧
      compIter 119 28902872408205883882443300800295215 =
        compIter 119 28902872408205883882443300800295231) ∧
    (IsCoeffSurv 151 w20R1 ∧ IsCoeffSurv 151 (w20R1 + 20) ∧
      compIter 151 w20R1 = compIter 151 (w20R1 + 20)) ∧
    (IsCoeffSurv 171 w24R1 ∧ IsCoeffSurv 171 (w24R1 + 24) ∧
      compIter 171 w24R1 = compIter 171 (w24R1 + 24)) ∧
    (IsCoeffSurv 206 w28R1 ∧ IsCoeffSurv 206 (w28R1 + 28) ∧
      compIter 206 w28R1 = compIter 206 (w28R1 + 28)) ∧
    (IsCoeffSurv 228 w32R1 ∧ IsCoeffSurv 228 (w32R1 + 32) ∧
      compIter 228 w32R1 = compIter 228 (w32R1 + 32)) ∧
    (IsCoeffSurv 249 w36R1 ∧ IsCoeffSurv 249 (w36R1 + 36) ∧
      compIter 249 w36R1 = compIter 249 (w36R1 + 36)) := by
  have w4 := witness_d4_9534459
  have w8 := witness_d8_s67
  have w12 := witness_d12_s94
  have w16 := witness_d16_s119
  have w20 := w20_pair
  have w24 := w24_pair
  have w28 := witness_d28_s206
  have w32 := witness_d32_s228
  have w36 := witness_d36_s249
  exact ⟨⟨w4.2.1, w4.2.2.1, w4.2.2.2.2.2.2.1.trans w4.2.2.2.2.2.2.2.1.symm⟩,
    ⟨w8.2.2.2.2.1, w8.2.2.2.2.2.1, w8.2.2.2.2.2.2.2.2.2.1.trans w8.2.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨w12.2.2.2.2.1, w12.2.2.2.2.2.1, w12.2.2.2.2.2.2.2.2.2.1.trans w12.2.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨w16.2.2.2.1, w16.2.2.2.2.1, w16.2.2.2.2.2.2.2.2.1⟩,
    ⟨w20.1, w20.2.1, w20.2.2.2.2.2.1.trans w20.2.2.2.2.2.2.1.symm⟩,
    ⟨w24.1, w24.2.1, w24.2.2.2.2.2.1.trans w24.2.2.2.2.2.2.1.symm⟩,
    ⟨w28.2.2.1, w28.2.2.2.1, w28.2.2.2.2.2.2.2.1.trans w28.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨w32.2.2.1, w32.2.2.2.1, w32.2.2.2.2.2.2.2.1.trans w32.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨w36.2.2.2.1, w36.2.2.2.2.1, w36.2.2.2.2.2.2.2.2.1.trans w36.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end TripleCenturyCrossingLadder

/-!
## §4. Master Capstone Theorem
-/

/-- **Master Capstone (`universal_prime_frobenius_trace_and_triple_century_ladder_master`)**:
Combines all three Phase 21 Wave 2 pillars on standard Lean foundations:
1. Universal all-primes (`∀ p ≥ 5`) symbolic Frobenius identity
   `Tr(C_p^T C_p) = ((p - 1)/3) · (2^L + 1)/(2^L - 1)`, together with `(p - 1)/3 < Tr` and `1 < Tr`
   (`k_min(p) ≥ 2` universally);
2. Complete `k_min ≤ 3` prime tier (`ZMod 19, 23, 29`): exact `syrOrder`, exact `ℚ` Gram traces
   `< 58/100, 75/100, 97/100` at `k = 3` (`> 1` at `k = 1, 2`), and unconditional exponential
   `chiSqDist`, `tvDist`, & `klUnifDist` convergence to `0`;
3. Triple-century `K ≤ 300` (`2^{300}`) `4ℤ` crossing ladder (`d < 32 (≤ 215)`, `d < 36 (≤ 241)`,
   `d < 40 (≤ 267)`, `d < 44 (≤ 293)`, `d < 48 (≤ 300)`), crossing thresholds (`216, 242, 268, 294`),
   and complete `{4, 8, 12, 16, 20, 24, 28, 32, 36}` collision nonet (`{28, 32, 36}` certified
   including `249 < 7 * 36`). -/
theorem universal_prime_frobenius_trace_and_triple_century_ladder_master :
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      (gramMat (syrCenteredR p 3 (syrOrder p))).trace =
        ((p - 1 : ℝ) / 3) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) ∧
      ((p - 1 : ℝ) / 3 < (gramMat (syrCenteredR p 3 (syrOrder p))).trace) ∧
      (1 < (gramMat (syrCenteredR p 3 (syrOrder p))).trace)) ∧
    ((syrOrder 19 = 18 ∧ syrOrder 23 = 11 ∧ syrOrder 29 = 28) ∧
      (∀ (μ : ZMod 19 → ℝ), (∀ x : ZMod 19, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ t : ℕ, chiSqDist 19 (syrAdjIter 19 (3 * t) μ) ≤ ((58 : ℝ) / 100) ^ t * chiSqDist 19 μ ∧
          tvDist 19 (syrAdjIter 19 (3 * t) μ) ≤ (1 / 2) * Real.sqrt (((58 : ℝ) / 100) ^ t * chiSqDist 19 μ) ∧
          klUnifDist 19 (syrAdjIter 19 (3 * t) μ) ≤ ((58 : ℝ) / 100) ^ t * chiSqDist 19 μ)) ∧
      (∀ (μ : ZMod 23 → ℝ), (∀ x : ZMod 23, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ t : ℕ, chiSqDist 23 (syrAdjIter 23 (3 * t) μ) ≤ ((75 : ℝ) / 100) ^ t * chiSqDist 23 μ ∧
          tvDist 23 (syrAdjIter 23 (3 * t) μ) ≤ (1 / 2) * Real.sqrt (((75 : ℝ) / 100) ^ t * chiSqDist 23 μ) ∧
          klUnifDist 23 (syrAdjIter 23 (3 * t) μ) ≤ ((75 : ℝ) / 100) ^ t * chiSqDist 23 μ)) ∧
      (∀ (μ : ZMod 29 → ℝ), (∀ x : ZMod 29, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ t : ℕ, chiSqDist 29 (syrAdjIter 29 (3 * t) μ) ≤ ((97 : ℝ) / 100) ^ t * chiSqDist 29 μ ∧
          tvDist 29 (syrAdjIter 29 (3 * t) μ) ≤ (1 / 2) * Real.sqrt (((97 : ℝ) / 100) ^ t * chiSqDist 29 μ) ∧
          klUnifDist 29 (syrAdjIter 29 (3 * t) μ) ≤ ((97 : ℝ) / 100) ^ t * chiSqDist 29 μ))) ∧
    ((∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 215 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 32) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 241 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 36) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 267 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 40) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 293 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 44) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 300 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 48) ∧
      (32 * 3 ^ 137 ≤ envNum9 216 137 ∧ 36 * 3 ^ 154 ≤ envNum9 242 154 ∧
        40 * 3 ^ 170 ≤ envNum9 268 170 ∧ 44 * 3 ^ 186 ≤ envNum9 294 186) ∧
      ((IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463) ∧
        (IsCoeffSurv 67 143295685806159055079 ∧ IsCoeffSurv 67 143295685806159055087 ∧
          compIter 67 143295685806159055079 = compIter 67 143295685806159055087) ∧
        (IsCoeffSurv 94 2395435434099759426724095835 ∧ IsCoeffSurv 94 2395435434099759426724095847 ∧
          compIter 94 2395435434099759426724095835 = compIter 94 2395435434099759426724095847) ∧
        (IsCoeffSurv 119 28902872408205883882443300800295215 ∧
          IsCoeffSurv 119 28902872408205883882443300800295231 ∧
          compIter 119 28902872408205883882443300800295215 =
            compIter 119 28902872408205883882443300800295231) ∧
        (IsCoeffSurv 151 w20R1 ∧ IsCoeffSurv 151 (w20R1 + 20) ∧
          compIter 151 w20R1 = compIter 151 (w20R1 + 20)) ∧
        (IsCoeffSurv 171 w24R1 ∧ IsCoeffSurv 171 (w24R1 + 24) ∧
          compIter 171 w24R1 = compIter 171 (w24R1 + 24)) ∧
        (IsCoeffSurv 206 w28R1 ∧ IsCoeffSurv 206 (w28R1 + 28) ∧
          compIter 206 w28R1 = compIter 206 (w28R1 + 28)) ∧
        (IsCoeffSurv 228 w32R1 ∧ IsCoeffSurv 228 (w32R1 + 32) ∧
          compIter 228 w32R1 = compIter 228 (w32R1 + 32)) ∧
        (IsCoeffSurv 249 w36R1 ∧ IsCoeffSurv 249 (w36R1 + 36) ∧
          compIter 249 w36R1 = compIter 249 (w36R1 + 36)))) := by
  refine ⟨fun p _ hp5 => ⟨universal_prime_frobenius_trace hp5,
      (universal_prime_frobenius_trace_gt_one hp5).1,
      (universal_prime_frobenius_trace_gt_one hp5).2⟩,
    ⟨syrOrder_19_23_29,
      fun μ hnn hsum1 => (syr_prime_chiSq_tv_kl_contraction_19_23_29.1 μ hnn hsum1).1,
      fun μ hnn hsum1 => (syr_prime_chiSq_tv_kl_contraction_19_23_29.2.1 μ hnn hsum1).1,
      fun μ hnn hsum1 => (syr_prime_chiSq_tv_kl_contraction_19_23_29.2.2 μ hnn hsum1).1⟩,
    ⟨fun K off r₁ r₂ hK2 hK215 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        (surv_no_diff_ge_32_le_215 hK2 hK215 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
      fun K off r₁ r₂ hK2 hK241 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        (surv_no_diff_ge_36_le_241 hK2 hK241 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
      fun K off r₁ r₂ hK2 hK267 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        (surv_no_diff_ge_40_le_267 hK2 hK267 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
      fun K off r₁ r₂ hK2 hK293 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        (surv_no_diff_ge_44_le_293 hK2 hK293 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
      fun K off r₁ r₂ hK2 hK300 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        (surv_no_diff_ge_48_le_300 hK2 hK300 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).1,
      triple_century_crossing_thresholds,
      four_z_witness_nonet⟩⟩

end UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder

end
