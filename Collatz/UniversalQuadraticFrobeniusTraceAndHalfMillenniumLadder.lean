module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Coalescence
public import Collatz.InfiniteBinaryDiamondsAndSurvivorInjectivity
public import Collatz.AnalyticSurvivorInjectivityAndFourZCrossingLadder
public import Collatz.SyracusePrimeModulusSpectralGapAndSingularity
public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
public import Collatz.UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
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
# Universal Quadratic Frobenius Trace Identity (`∀ p ≥ 5`), Exact `k = 3` Coset Breaking (`p = 23` vs `p = 89`), `k_min = 4` Tier (`ZMod 31, 37`), & Half-Millennium `K ≤ 500` `4ℤ` Ladder

This module establishes four unconditional Phase 21 Wave 3 pillars on standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`):

1. **§1 Universal All-Primes Symbolic `k = 2` Frobenius Trace & Complete `k_min(p) = 2` Classification (`[GX2]`)**:
   - `trace_gramMat_syrCenteredR_pow`: for every prime `p ≥ 5` and `k ≥ 1`,
     `Tr(C_p^{k T} C_p^k) = Tr(P_p^{k T} P_p^k) - 1`.
   - `universal_prime_quadratic_frobenius_trace`: unconditionally for EVERY prime `p ≥ 5`
     (`L = syrOrder p`),
     `Tr(C_p^{2 T} C_p^2) = ((p - 1 : ℝ) / 9) * (((2 : ℝ)^L + 1) / ((2 : ℝ)^L - 1))^2 - (2 * 4^L + 6 * (L - 1) * 2^L - 8) / (27 * (2^L - 1)^2)`,
     and isolating `(p - 1) * R(L)^2 - 9 * Tr(C_p^{2 T} C_p^2)` yields the universal `L`-only
     defect `(f2DefectQ L : ℝ)`.
   - `f2Defect_bounds`: `0 < (f2DefectQ L : ℝ) ≤ 16 / 9` for all `L ≥ 2`, `(f2DefectQ L : ℝ) < 1` for all
     `L ≥ 5` (including `f2DefectQ 10 < 1`).
   - `syr_k2_contraction_classification`: exact `Tr(C_5^{2T} C_5^2) = 892 / 2025 < 1`,
     `Tr(C_7^{2T} C_7^2) = 46 / 49 < 1`, and `1 < Tr(C_p^{2T} C_p^2)` for EVERY prime
     `p ≥ 11`, proving `Tr(C_p^{2T} C_p^2) < 1 ↔ p = 5 ∨ p = 7`.

2. **§2 Exact `k = 3` Coset-Breaking Contrast (`L = 11`: `p = 23` vs `p = 89`, `[GY1]`)**:
   - `syrOrder_23_89`: `syrOrder 23 = 11` and `syrOrder 89 = 11`.
   - `f2_same_for_23_89`: identical quadratic defect `F_2(23) = F_2(89) = 2837160 / 4190209`.
   - `syrCent_exact_k3_coset_breaking_23_89`: `(2 : ZMod 23) ^ 8 = 3` (`3 ∈ ⟨2⟩`) vs
     `∀ r < 11, (2 : ZMod 89) ^ r ≠ 3` (`3 ∉ ⟨2⟩`), exact `ℚ` cubic Frobenius traces
     `571506132234 / 763384846247` (`p = 23`) and `624934362880 / 197279229929` (`p = 89`),
     and exact `ℚ` coset-breaking gap `F_3(23) - F_3(89) = -15406184143872 / 17557851463681 ≠ 0`.

3. **§3 First `k_min = 4` Prime Contraction (`ZMod 31` & `ZMod 37`, `[GT2]`)**:
   - `syrOrder_31_37`: `syrOrder 31 = 5`, `syrOrder 37 = 36`.
   - `syrCent_exact_gram_traces_31_37`: `k = 1, 2, 3 > 1` and exact `ℚ` `k = 4` traces `< 40/100`
     (`p = 31`: `11175602 / 28629151`) and `< 39/100`
     (`p = 37`: `9842475088689545262287316248798262812650897375467653130053019844 / 25616503376601619488581482470362874924010502847702481975722703125`),
     yielding unconditional exponential `chiSqDist`, `tvDist`, & `klUnifDist` convergence to `0`.

4. **§4 Half-Millennium `K ≤ 500` (`2^{500}`) `4ℤ` Crossing Ladder & `{4..48}` Dodecet (`[GX3] + [GY3] + [GZ3]`)**:
   - Extends balanced `10`-bit `hornerTree 10` (`fastPow10`, `maxPow2_10`, `maxPow2Fast10`) with
     exact `lo + 2` tail-bound theorem through `K = 500`: `d < 48 (≤ 321)`, `d < 52 (≤ 347)`,
     `d < 56 (≤ 373)`, `d < 60 (≤ 399)`, `d < 64 (≤ 426)`, `d < 68 (≤ 452)`,
     `d < 72 (≤ 479)`, `d < 76 (≤ 500)`, plus `7` crossing thresholds (`322..480`).
   - Certifies `witness_d40_s279` (`K = 279, o = 177`), `witness_d44_s308` (`K = 308, o = 196`),
     and `witness_d48_s330` (`K = 330, o = 209 == MIN_O[330]`), assembling `four_z_witness_dodecet`.

5. **§5 Master Capstone**: `universal_quadratic_frobenius_trace_and_half_millennium_ladder_master`.
-/

@[expose] public section

namespace UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder

open scoped BigOperators
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open SyracusePrimeModulusSpectralGapAndSingularity
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder


/-!
## §1. Universal All-Primes Symbolic `k = 2` Frobenius Trace Identity & Complete `k_min = 2` Classification (`[GX2]`)
-/

section UniversalQuadraticFrobeniusTrace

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
    exact hc2.symm.mul_right hc3.symm
  exact ⟨hc2, hc3, hc6⟩

private theorem syrOrder_pos_of_prime {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : 0 < syrOrder p := by
  have hc2 : Nat.Coprime 2 p := (prime_ge5_coprime23 Fact.out hp5).1
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  rcases hu2 with ⟨u, hu⟩
  have hfin : IsOfFinOrder (2 : ZMod p) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf u, orderOf_pos u, ?_⟩
    rw [← hu, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  exact orderOf_pos_iff.mpr hfin

private theorem isDoublyStochastic_pow {p : ℕ} [NeZero p] {P : Matrix (ZMod p) (ZMod p) ℝ}
    (hP : IsDoublyStochastic P) (k : ℕ) : IsDoublyStochastic (P ^ k) := by
  induction k with
  | zero =>
      constructor
      · intro x; simp [Matrix.one_apply]
      · intro y; simp [Matrix.one_apply]
  | succ k ih =>
      constructor
      · intro x
        rw [pow_succ]
        simp_rw [Matrix.mul_apply]
        calc ∑ y : ZMod p, ∑ z : ZMod p, (P ^ k) x z * P z y
            = ∑ z : ZMod p, ∑ y : ZMod p, (P ^ k) x z * P z y := Finset.sum_comm
          _ = ∑ z : ZMod p, (P ^ k) x z * ∑ y : ZMod p, P z y := by
              refine Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum]
          _ = ∑ z : ZMod p, (P ^ k) x z := by
              refine Finset.sum_congr rfl fun z _ => by rw [hP.1 z, mul_one]
          _ = 1 := ih.1 x
      · intro y
        rw [pow_succ]
        simp_rw [Matrix.mul_apply]
        calc ∑ x : ZMod p, ∑ z : ZMod p, (P ^ k) x z * P z y
            = ∑ z : ZMod p, ∑ x : ZMod p, (P ^ k) x z * P z y := Finset.sum_comm
          _ = ∑ z : ZMod p, (∑ x : ZMod p, (P ^ k) x z) * P z y := by
              refine Finset.sum_congr rfl fun z _ => by rw [← Finset.sum_mul]
          _ = ∑ z : ZMod p, P z y := by
              refine Finset.sum_congr rfl fun z _ => by rw [ih.2 z, one_mul]
          _ = 1 := hP.2 y

/-- For every prime `p ≥ 5` and every `k ≥ 1`, centering `P_p := syrModMatR p 3 L` satisfies
`C_p ^ k = P_p ^ k - (1 / p) • J`, since `P_p` is doubly stochastic. -/
theorem syrCenteredR_pow {p L k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hL : 0 < L) (hk : 1 ≤ k) :
    syrCenteredR p 3 L ^ k =
      syrModMatR p 3 L ^ k - (1 / (p : ℝ)) • Matrix.of (fun _ _ : ZMod p => (1 : ℝ)) := by
  have ⟨hc2, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have hDS : IsDoublyStochastic (syrModMatR p 3 L) :=
    (syrModMatR_doublyStochastic hp5 hL hc3 hc2).1
  set P := syrModMatR p 3 L
  set U : Matrix (ZMod p) (ZMod p) ℝ := (1 / (p : ℝ)) • Matrix.of (fun _ _ => (1 : ℝ))
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPU : ∀ m : ℕ, P ^ m * U = U := fun m => by
    have hmDS := isDoublyStochastic_pow hDS m
    ext x y
    simp only [Matrix.mul_apply, U, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    rw [← Finset.sum_mul, hmDS.1 x, one_mul]
  have hUP : U * P = U := by
    ext x y
    simp only [Matrix.mul_apply, U, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
    rw [← Finset.mul_sum, hDS.2 y, mul_one]
  have hUU : U * U = U := by
    ext x y
    simp only [Matrix.mul_apply, U, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
    field_simp [hp0]
  induction k, hk using Nat.le_induction with
  | base =>
      rw [pow_one, pow_one]
      rfl
  | succ m hm ih =>
      rw [pow_succ, pow_succ, ih]
      change (P ^ m - U) * (P - U) = P ^ m * P - U
      rw [sub_mul, mul_sub, mul_sub, hPU m, hUP, hUU]
      abel

/-- For every prime `p ≥ 5` and every `k ≥ 1`, centering removes the uniform mode (`+1`) from
the Gram trace of `P_p ^ k` identically: `Tr(C_p^{k T} C_p^k) = Tr(P_p^{k T} P_p^k) - 1`. -/
theorem trace_gramMat_syrCenteredR_pow {p L k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hL : 0 < L) (hk : 1 ≤ k) :
    (gramMat (syrCenteredR p 3 L ^ k)).trace = (gramMat (syrModMatR p 3 L ^ k)).trace - 1 := by
  have ⟨hc2, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have hDSk := isDoublyStochastic_pow (syrModMatR_doublyStochastic (p := p) (L := L) hp5 hL hc3 hc2).1 k
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow := syrCenteredR_pow (p := p) (L := L) (k := k) hp5 hL hk
  have h1 :
      (gramMat (syrCenteredR p 3 L ^ k)).trace =
        ∑ y : ZMod p, ∑ x : ZMod p, ((syrModMatR p 3 L ^ k) x y - 1 / (p : ℝ)) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [hpow, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, ← sq]
  have h2 :
      (gramMat (syrModMatR p 3 L ^ k)).trace =
        ∑ y : ZMod p, ∑ x : ZMod p, ((syrModMatR p 3 L ^ k) x y) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  have hcol_sq : ∀ y : ZMod p,
      ∑ x : ZMod p, ((syrModMatR p 3 L ^ k) x y - 1 / (p : ℝ)) ^ 2 =
        (∑ x : ZMod p, ((syrModMatR p 3 L ^ k) x y) ^ 2) - 1 / (p : ℝ) := by
    intro y
    have hxy : ∀ x : ZMod p,
        ((syrModMatR p 3 L ^ k) x y - 1 / (p : ℝ)) ^ 2 =
          ((syrModMatR p 3 L ^ k) x y) ^ 2 -
            (2 / (p : ℝ)) * (syrModMatR p 3 L ^ k) x y + (1 / (p : ℝ)) ^ 2 :=
      fun x => by ring
    have hexp :
        (∑ x : ZMod p, ((syrModMatR p 3 L ^ k) x y - 1 / (p : ℝ)) ^ 2) =
          (∑ x : ZMod p, ((syrModMatR p 3 L ^ k) x y) ^ 2) -
            (2 / (p : ℝ)) * ∑ x : ZMod p, (syrModMatR p 3 L ^ k) x y +
            ∑ _x : ZMod p, (1 / (p : ℝ)) ^ 2 := by
      simp_rw [hxy, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hDSk.2 y, mul_one, Finset.sum_const, Finset.card_univ, ZMod.card p, nsmul_eq_mul]
    field_simp [hp0]
    ring
  rw [h1, h2]
  simp_rw [hcol_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card p,
    nsmul_eq_mul, mul_one_div, div_self hp0]

/-- Universal rational quadratic `k = 2` Frobenius defect
`F_2(L) = (2 * 4^L + 6*(L-1)*2^L - 8) / (3*(2^L - 1)^2)` depending ONLY on `L = ord_p(2)`. -/
def f2DefectQ (L : ℕ) : ℚ :=
  (2 * (4 : ℚ) ^ L + 6 * ((L : ℚ) - 1) * (2 : ℚ) ^ L - 8) / (3 * ((2 : ℚ) ^ L - 1) ^ 2)

private def corrLQ (L s : ℕ) : ℚ :=
  ((2 : ℚ) ^ (L - s) + (2 : ℚ) ^ s) / (3 * ((2 : ℚ) ^ L - 1))

private theorem corrLQ_cast (L s : ℕ) :
    ((corrLQ L s : ℚ) : ℝ) = ((2 : ℝ) ^ (L - s) + (2 : ℝ) ^ s) / (3 * ((2 : ℝ) ^ L - 1)) := by
  unfold corrLQ; push_cast; rfl

private theorem sum_range_two_pow (L : ℕ) :
    ∑ k ∈ Finset.range L, (2 : ℝ) ^ k = (2 : ℝ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_range_four_pow_mul_three (L : ℕ) :
    (∑ k ∈ Finset.range L, (4 : ℝ) ^ k) * 3 = (4 : ℝ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private theorem sum_corrL_eq_one (L : ℕ) (hL : 0 < L) :
    ∑ s ∈ Finset.range L, ((corrLQ L s : ℚ) : ℝ) = 1 := by
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ L)
  have hden : (2 : ℝ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  have hflip : ∑ s ∈ Finset.range L, (2 : ℝ) ^ (L - s) = 2 * ((2 : ℝ) ^ L - 1) := by
    have hbij : ∑ s ∈ Finset.range L, (2 : ℝ) ^ (L - s) =
        ∑ k ∈ Finset.range L, (2 : ℝ) ^ (k + 1) := by
      refine Finset.sum_bij (fun s _ => L - 1 - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_range] at hs₁ hs₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨L - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs; simp only [Finset.mem_range] at hs
        rw [show L - 1 - s + 1 = L - s by omega]
    rw [hbij]
    simp_rw [pow_succ', ← Finset.mul_sum]
    rw [sum_range_two_pow]
  simp_rw [corrLQ_cast]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hflip, sum_range_two_pow]
  field_simp [hden]
  ring

private theorem sum_corrL_sq (L : ℕ) (hL : 0 < L) :
    ∑ s ∈ Finset.range L, ((corrLQ L s : ℚ) : ℝ) ^ 2 =
      (5 * (4 : ℝ) ^ L + 6 * (L : ℝ) * (2 : ℝ) ^ L - 5) / (27 * ((2 : ℝ) ^ L - 1) ^ 2) := by
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ L)
  have hden : (2 : ℝ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  have hflip4 : ∑ s ∈ Finset.range L, (4 : ℝ) ^ (L - s) = 4 * ∑ k ∈ Finset.range L, (4 : ℝ) ^ k := by
    have hbij : ∑ s ∈ Finset.range L, (4 : ℝ) ^ (L - s) =
        ∑ k ∈ Finset.range L, (4 : ℝ) ^ (k + 1) := by
      refine Finset.sum_bij (fun s _ => L - 1 - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_range] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ h; simp only [Finset.mem_range] at hs₁ hs₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨L - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs; simp only [Finset.mem_range] at hs
        rw [show L - 1 - s + 1 = L - s by omega]
    rw [hbij]
    simp_rw [pow_succ', ← Finset.mul_sum]
  have hterm : ∀ s ∈ Finset.range L,
      ((2 : ℝ) ^ (L - s) + (2 : ℝ) ^ s) ^ 2 =
        (4 : ℝ) ^ (L - s) + 2 * (2 : ℝ) ^ L + (4 : ℝ) ^ s := by
    intro s hs
    have hslt : s < L := Finset.mem_range.mp hs
    have h4a : ((2 : ℝ) ^ (L - s)) ^ 2 = (4 : ℝ) ^ (L - s) := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    have h4b : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    have hmid : 2 * (2 : ℝ) ^ (L - s) * (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ L := by
      rw [mul_assoc, ← pow_add, show L - s + s = L by omega]
    calc ((2 : ℝ) ^ (L - s) + (2 : ℝ) ^ s) ^ 2
        = ((2 : ℝ) ^ (L - s)) ^ 2 + 2 * (2 : ℝ) ^ (L - s) * (2 : ℝ) ^ s + ((2 : ℝ) ^ s) ^ 2 := by ring
      _ = (4 : ℝ) ^ (L - s) + 2 * (2 : ℝ) ^ L + (4 : ℝ) ^ s := by rw [h4a, hmid, h4b]
  simp_rw [corrLQ_cast, div_pow, ← Finset.sum_div]
  have hnum :
      ∑ s ∈ Finset.range L, ((2 : ℝ) ^ (L - s) + (2 : ℝ) ^ s) ^ 2 =
        (5 * (4 : ℝ) ^ L + 6 * (L : ℝ) * (2 : ℝ) ^ L - 5) / 3 := by
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_add_distrib, hflip4, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith [sum_range_four_pow_mul_three L]
  rw [hnum]
  field_simp [hden]
  ring

private theorem sum_Icc_corrL (L s : ℕ) (hL : 0 < L) (hs : s < L) :
    (∑ v ∈ Finset.Icc 1 L,
      ((2 ^ (L - v) : ℕ) : ℝ) * ((2 ^ (L - (1 + (v - 1 + s) % L)) : ℕ) : ℝ)) /
        (((2 ^ L - 1 : ℕ) : ℝ) ^ 2) = ((corrLQ L s : ℚ) : ℝ) := by
  have h2L_ge1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ L)
  have hcast_den : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
    rw [Nat.cast_sub h2L_ge1]; push_cast; rfl
  have hden : (2 : ℝ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  rw [hcast_den, corrLQ_cast]
  by_cases hs0 : s = 0
  · subst hs0
    have hsum0 :
        ∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) * ((2 ^ (L - (1 + (v - 1 + 0) % L)) : ℕ) : ℝ) =
          ∑ k ∈ Finset.range L, (4 : ℝ) ^ k := by
      refine Finset.sum_bij (fun v _ => L - v) ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_Icc] at hv; exact Finset.mem_range.mpr (by omega)
      · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Icc] at hv₁ hv₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨L - k, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro v hv
        simp only [Finset.mem_Icc] at hv
        rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), show 1 + (v - 1) = v by omega]
        push_cast
        rw [← pow_add, show L - v + (L - v) = 2 * (L - v) by omega, pow_mul]
        norm_num
    rw [hsum0]
    have hgeom := sum_range_four_pow_mul_three L
    have h4 : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by
      rw [← pow_mul, mul_comm L 2, pow_mul]; norm_num
    simp only [Nat.sub_zero, pow_zero]
    field_simp [hden]
    linarith [hgeom, h4]
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hsplit : Finset.Icc 1 L = Finset.Ico 1 (L - s + 1) ∪ Finset.Ico (L - s + 1) (L + 1) := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico 1 (L - s + 1)) (Finset.Ico (L - s + 1) (L + 1)) :=
      Finset.Ico_disjoint_Ico_consecutive 1 (L - s + 1) (L + 1)
    have hsum1 :
        ∑ v ∈ Finset.Ico 1 (L - s + 1),
          ((2 ^ (L - v) : ℕ) : ℝ) * ((2 ^ (L - (1 + (v - 1 + s) % L)) : ℕ) : ℝ) =
          (2 : ℝ) ^ s * ∑ k ∈ Finset.range (L - s), (4 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun v _ => L - s - v) ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_Ico] at hv; exact Finset.mem_range.mpr (by omega)
      · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Ico] at hv₁ hv₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨L - s - k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro v hv
        simp only [Finset.mem_Ico] at hv
        rw [Nat.mod_eq_of_lt (by omega)]
        push_cast
        rw [← pow_add, show L - v + (L - (1 + (v - 1 + s))) = s + 2 * (L - s - v) by omega,
          pow_add, pow_mul]
        norm_num
    have hsum2 :
        ∑ v ∈ Finset.Ico (L - s + 1) (L + 1),
          ((2 ^ (L - v) : ℕ) : ℝ) * ((2 ^ (L - (1 + (v - 1 + s) % L)) : ℕ) : ℝ) =
          (2 : ℝ) ^ (L - s) * ∑ k ∈ Finset.range s, (4 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun v _ => L - v) ?_ ?_ ?_ ?_
      · intro v hv; simp only [Finset.mem_Ico] at hv; exact Finset.mem_range.mpr (by omega)
      · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Ico] at hv₁ hv₂; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨L - k, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro v hv
        simp only [Finset.mem_Ico] at hv
        have hmod : (v - 1 + s) % L = v - 1 + s - L := by
          calc (v - 1 + s) % L = ((v - 1 + s - L) + L) % L := by congr 1; omega
            _ = (v - 1 + s - L) % L := Nat.add_mod_right _ _
            _ = v - 1 + s - L := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        push_cast
        rw [← pow_add, show L - v + (L - (1 + (v - 1 + s - L))) = (L - s) + 2 * (L - v) by omega,
          pow_add, pow_mul]
        norm_num
    rw [hsplit, Finset.sum_union hdisj, hsum1, hsum2]
    have hg1 := sum_range_four_pow_mul_three (L - s)
    have hg2 := sum_range_four_pow_mul_three s
    have h4L : (4 : ℝ) ^ (L - s) * (2 : ℝ) ^ s = (2 : ℝ) ^ L * (2 : ℝ) ^ (L - s) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
        show 2 * (L - s) + s = L + (L - s) by omega]
    have h4s : (4 : ℝ) ^ s * (2 : ℝ) ^ (L - s) = (2 : ℝ) ^ L * (2 : ℝ) ^ s := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add,
        show 2 * s + (L - s) = L + s by omega]
    have hmul3 :
        3 * ((2 : ℝ) ^ s * ∑ k ∈ Finset.range (L - s), (4 : ℝ) ^ k +
          (2 : ℝ) ^ (L - s) * ∑ k ∈ Finset.range s, (4 : ℝ) ^ k) =
        ((2 : ℝ) ^ L - 1) * ((2 : ℝ) ^ (L - s) + (2 : ℝ) ^ s) := by
      have hm1 : 3 * ((2 : ℝ) ^ s * ∑ k ∈ Finset.range (L - s), (4 : ℝ) ^ k) =
          (2 : ℝ) ^ L * (2 : ℝ) ^ (L - s) - (2 : ℝ) ^ s := by
        linarith [mul_comm ((∑ k ∈ Finset.range (L - s), (4 : ℝ) ^ k) * 3) ((2 : ℝ) ^ s),
          congrArg ((2 : ℝ) ^ s * ·) hg1, h4L]
      have hm2 : 3 * ((2 : ℝ) ^ (L - s) * ∑ k ∈ Finset.range s, (4 : ℝ) ^ k) =
          (2 : ℝ) ^ L * (2 : ℝ) ^ s - (2 : ℝ) ^ (L - s) := by
        linarith [congrArg ((2 : ℝ) ^ (L - s) * ·) hg2, h4s]
      linarith
    field_simp [hden]
    linarith

private theorem pow2_injOn_range {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ a ∈ Finset.range (syrOrder p), ∀ b ∈ Finset.range (syrOrder p),
      (2 : ZMod p) ^ a = (2 : ZMod p) ^ b → a = b := by
  have hstep : ∀ a b : ℕ, b < syrOrder p → a ≤ b →
      (2 : ZMod p) ^ a = (2 : ZMod p) ^ b → a = b := by
    intro a b hb hab heq
    have hu2 : IsUnit (2 : ZMod p) :=
      (ZMod.isUnit_iff_coprime 2 p).mpr (prime_ge5_coprime23 Fact.out hp5).1
    have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
    have hmul := congrArg (· * (2 : ZMod p)⁻¹ ^ a) heq
    have hL : (2 : ZMod p) ^ a * (2 : ZMod p)⁻¹ ^ a = 1 := by
      rw [mul_comm, ← mul_pow, h2i, one_pow]
    have hR : (2 : ZMod p) ^ b * (2 : ZMod p)⁻¹ ^ a = (2 : ZMod p) ^ (b - a) := by
      calc (2 : ZMod p) ^ b * (2 : ZMod p)⁻¹ ^ a
          = (2 : ZMod p) ^ (b - a + a) * (2 : ZMod p)⁻¹ ^ a := by rw [Nat.sub_add_cancel hab]
        _ = (2 : ZMod p) ^ (b - a) * ((2 : ZMod p) ^ a * (2 : ZMod p)⁻¹ ^ a) := by
            rw [pow_add]; ring
        _ = (2 : ZMod p) ^ (b - a) := by rw [hL, mul_one]
    rw [hL, hR] at hmul
    have hdvd : syrOrder p ∣ (b - a) := orderOf_dvd_of_pow_eq_one hmul.symm
    have hz : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  intro a ha b hb heq
  simp only [Finset.mem_range] at ha hb
  rcases le_total a b with hab | hba
  · exact hstep a b hb hab heq
  · exact (hstep b a ha hba heq.symm).symm

private theorem pow2_inv_injOn_Icc {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ v₁ ∈ Finset.Icc 1 (syrOrder p), ∀ v₂ ∈ Finset.Icc 1 (syrOrder p),
      (2 : ZMod p)⁻¹ ^ v₁ = (2 : ZMod p)⁻¹ ^ v₂ → v₁ = v₂ := by
  have hu2 : IsUnit (2 : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).mpr (prime_ge5_coprime23 Fact.out hp5).1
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
    have hz : v₂ - v₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  intro v₁ hv₁ v₂ hv₂ heq
  simp only [Finset.mem_Icc] at hv₁ hv₂
  rcases le_total v₁ v₂ with hle | hle
  · exact hstep v₁ v₂ hv₁.1 hv₂.2 hle heq
  · exact (hstep v₂ v₁ hv₂.1 hv₁.2 hle heq.symm).symm

private theorem modMat_absorb_uniq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (-((3 : ℕ) : ZMod p)⁻¹) ≠ 0 ∧
      ((3 : ℕ) : ZMod p) * (-((3 : ℕ) : ZMod p)⁻¹) + 1 = 0 ∧
      (∀ x : ZMod p, ((3 : ℕ) : ZMod p) * x + 1 = 0 → x = -((3 : ℕ) : ZMod p)⁻¹) := by
  have ⟨_, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have hu3 : IsUnit ((3 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 3 p).mpr hc3
  have h3m : ((3 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu3
  have h3i : ((3 : ℕ) : ZMod p)⁻¹ * ((3 : ℕ) : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu3
  have hx₀ : ((3 : ℕ) : ZMod p) * (-((3 : ℕ) : ZMod p)⁻¹) + 1 = 0 := by
    rw [mul_neg, h3m]; ring
  have hne0 : (-((3 : ℕ) : ZMod p)⁻¹) ≠ 0 :=
    fun h0 => by rw [h0, mul_zero, zero_add] at hx₀; exact one_ne_zero hx₀
  refine ⟨hne0, hx₀, fun x hx => ?_⟩
  have hmul : ((3 : ℕ) : ZMod p) * x = ((3 : ℕ) : ZMod p) * (-((3 : ℕ) : ZMod p)⁻¹) :=
    add_right_cancel (hx.trans hx₀.symm)
  have hinv := congrArg (((3 : ℕ) : ZMod p)⁻¹ * ·) hmul
  rw [← mul_assoc, ← mul_assoc, h3i, one_mul, one_mul] at hinv
  exact hinv

private theorem modMat_entry_x0 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    syrModMatR p 3 (syrOrder p) (-((3 : ℕ) : ZMod p)⁻¹) 0 = 1 ∧
      ∀ y : ZMod p, y ≠ 0 → syrModMatR p 3 (syrOrder p) (-((3 : ℕ) : ZMod p)⁻¹) y = 0 := by
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have ⟨hc2, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have ⟨_, hx₀, _⟩ := modMat_absorb_uniq (p := p) hp5
  have hoff : ∀ y : ZMod p, y ≠ 0 →
      syrModMatR p 3 (syrOrder p) (-((3 : ℕ) : ZMod p)⁻¹) y = 0 := by
    intro y hy
    unfold syrModMatR
    simp only [Matrix.of_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [hx₀, zero_mul]
    simp [hy.symm]
  refine ⟨?_, hoff⟩
  have hds := (syrModMatR_doublyStochastic hp5 hL hc3 hc2).1.1 (-((3 : ℕ) : ZMod p)⁻¹)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))] at hds
  have hrest : ∑ y ∈ Finset.univ.erase (0 : ZMod p),
      syrModMatR p 3 (syrOrder p) (-((3 : ℕ) : ZMod p)⁻¹) y = 0 :=
    Finset.sum_eq_zero fun y hy => hoff y (Finset.ne_of_mem_erase hy)
  linarith

private theorem modMat_row_dot_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ z : ZMod p,
      syrModMatR p 3 (syrOrder p) (-((3 : ℕ) : ZMod p)⁻¹) z *
      syrModMatR p 3 (syrOrder p) (-((3 : ℕ) : ZMod p)⁻¹) z) = 1 ∧
    (∀ y ≠ -((3 : ℕ) : ZMod p)⁻¹,
      (∑ z : ZMod p,
        syrModMatR p 3 (syrOrder p) (-((3 : ℕ) : ZMod p)⁻¹) z *
        syrModMatR p 3 (syrOrder p) y z) = 0 ∧
      (∑ z : ZMod p,
        syrModMatR p 3 (syrOrder p) y z *
        syrModMatR p 3 (syrOrder p) (-((3 : ℕ) : ZMod p)⁻¹) z) = 0) ∧
    (∀ y₁ ≠ -((3 : ℕ) : ZMod p)⁻¹, ∀ y₂ ≠ -((3 : ℕ) : ZMod p)⁻¹,
      (∀ r < syrOrder p,
        ((3 : ℕ) : ZMod p) * y₁ + 1 = (2 : ZMod p) ^ r * (((3 : ℕ) : ZMod p) * y₂ + 1) →
        ∑ z : ZMod p, syrModMatR p 3 (syrOrder p) y₁ z * syrModMatR p 3 (syrOrder p) y₂ z =
          ((corrLQ (syrOrder p) r : ℚ) : ℝ)) ∧
      ((¬ ∃ r < syrOrder p,
        ((3 : ℕ) : ZMod p) * y₁ + 1 = (2 : ZMod p) ^ r * (((3 : ℕ) : ZMod p) * y₂ + 1)) →
        ∑ z : ZMod p, syrModMatR p 3 (syrOrder p) y₁ z * syrModMatR p 3 (syrOrder p) y₂ z = 0)) := by
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have ⟨hc2, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  have h2m : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
  have h2L : (2 : ZMod p) ^ syrOrder p = 1 := pow_orderOf_eq_one _
  have ⟨_, hx₀, huniq⟩ := modMat_absorb_uniq (p := p) hp5
  have ⟨hx0_0, hx0_off⟩ := modMat_entry_x0 (p := p) hp5
  set L := syrOrder p
  set P := syrModMatR p 3 L
  set x₀ : ZMod p := -((3 : ℕ) : ZMod p)⁻¹
  have h00 : ∑ z : ZMod p, P x₀ z * P x₀ z = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    have hrest : ∑ z ∈ Finset.univ.erase (0 : ZMod p), P x₀ z * P x₀ z = 0 :=
      Finset.sum_eq_zero fun z hz => by rw [hx0_off z (Finset.ne_of_mem_erase hz), zero_mul]
    rw [hrest, add_zero, hx0_0, mul_one]
  have hp0_off : ∀ y ≠ x₀, P y 0 = 0 := fun y hy => by
    have hne : ((3 : ℕ) : ZMod p) * y + 1 ≠ 0 := fun h => hy (huniq y h)
    dsimp only [P]
    unfold syrModMatR
    simp only [Matrix.of_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hnv : (((3 : ℕ) : ZMod p) * y + 1) * (2 : ZMod p)⁻¹ ^ v ≠ 0 :=
      mul_ne_zero hne (pow_ne_zero v (inv_ne_zero (by
        intro h0
        have h1 := congrArg (· * (2 : ZMod p)⁻¹) h0
        rw [h2m, zero_mul] at h1
        exact one_ne_zero h1)))
    simp only [hnv, ↓reduceIte]
  have hx0_cross : ∀ y ≠ x₀,
      (∑ z : ZMod p, P x₀ z * P y z) = 0 ∧ (∑ z : ZMod p, P y z * P x₀ z) = 0 := by
    intro y hy
    have hL1 : ∑ z : ZMod p, P x₀ z * P y z = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hrest : ∑ z ∈ Finset.univ.erase (0 : ZMod p), P x₀ z * P y z = 0 :=
        Finset.sum_eq_zero fun z hz => by rw [hx0_off z (Finset.ne_of_mem_erase hz), zero_mul]
      rw [hp0_off y hy, mul_zero, hrest, add_zero]
    refine ⟨hL1, ?_⟩
    simpa [mul_comm] using hL1
  refine ⟨h00, hx0_cross, fun y₁ hy₁ y₂ hy₂ => ?_⟩
  set a₁ := ((3 : ℕ) : ZMod p) * y₁ + 1
  set a₂ := ((3 : ℕ) : ZMod p) * y₂ + 1
  have ha₁ : a₁ ≠ 0 := fun h => hy₁ (huniq y₁ h)
  have ha₂ : a₂ ≠ 0 := fun h => hy₂ (huniq y₂ h)
  have hexp :
      ∑ z : ZMod p, P y₁ z * P y₂ z =
        ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
          if a₁ * (2 : ZMod p)⁻¹ ^ v₁ = a₂ * (2 : ZMod p)⁻¹ ^ v₂ then
            (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
              (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
          else 0 := by
    have hrow : ∀ z : ZMod p,
        P y₁ z * P y₂ z =
          ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
            if a₁ * (2 : ZMod p)⁻¹ ^ v₁ = z ∧ a₂ * (2 : ZMod p)⁻¹ ^ v₂ = z then
              (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
                (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
            else 0 := by
      intro z
      dsimp only [P]
      unfold syrModMatR
      simp only [Matrix.of_apply]
      change (∑ v₁ ∈ Finset.Icc 1 L, if a₁ * (2 : ZMod p)⁻¹ ^ v₁ = z then
          ((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) *
        (∑ v₂ ∈ Finset.Icc 1 L, if a₂ * (2 : ZMod p)⁻¹ ^ v₂ = z then
          ((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      by_cases c1 : a₁ * (2 : ZMod p)⁻¹ ^ v₁ = z
      · by_cases c2 : a₂ * (2 : ZMod p)⁻¹ ^ v₂ = z
        · simp only [c1, c2, and_self, ↓reduceIte]
        · simp only [c1, c2, true_and, ↓reduceIte, mul_zero]
      · by_cases c2 : a₂ * (2 : ZMod p)⁻¹ ^ v₂ = z
        · simp only [c1, c2, false_and, ↓reduceIte, zero_mul]
        · simp only [c1, c2, and_self, ↓reduceIte, zero_mul]
    simp_rw [hrow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    by_cases hmatch : a₁ * (2 : ZMod p)⁻¹ ^ v₁ = a₂ * (2 : ZMod p)⁻¹ ^ v₂
    · have ht :
          (fun z : ZMod p =>
            if a₁ * (2 : ZMod p)⁻¹ ^ v₁ = z ∧ a₂ * (2 : ZMod p)⁻¹ ^ v₂ = z then
              (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
                (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
            else 0) =
          fun z : ZMod p =>
            if z = a₁ * (2 : ZMod p)⁻¹ ^ v₁ then
              (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
                (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
            else 0 := by
        funext z
        by_cases hz : z = a₁ * (2 : ZMod p)⁻¹ ^ v₁
        · subst hz; simp only [hmatch, and_self, ↓reduceIte]
        · simp only [hz, Ne.symm hz, false_and, ↓reduceIte]
      rw [ht, Finset.sum_ite_eq' Finset.univ (a₁ * (2 : ZMod p)⁻¹ ^ v₁)]
      simp only [Finset.mem_univ, ↓reduceIte, hmatch]
    · simp only [hmatch, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hnot : ¬ (a₁ * (2 : ZMod p)⁻¹ ^ v₁ = z ∧ a₂ * (2 : ZMod p)⁻¹ ^ v₂ = z) :=
        fun ⟨h1, h2⟩ => hmatch (h1.trans h2.symm)
      simp only [hnot, ↓reduceIte]
  constructor
  · intro r hr hrel
    rw [hexp]
    have hinner : ∀ v₂ ∈ Finset.Icc 1 L,
        (∑ v₁ ∈ Finset.Icc 1 L,
          if a₁ * (2 : ZMod p)⁻¹ ^ v₁ = a₂ * (2 : ZMod p)⁻¹ ^ v₂ then
            (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
              (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
          else 0) =
        (((2 ^ (L - v₂) : ℕ) : ℝ) * ((2 ^ (L - (1 + (v₂ - 1 + r) % L)) : ℕ) : ℝ)) /
          (((2 ^ L - 1 : ℕ) : ℝ) ^ 2) := by
      intro v₂ hv₂
      have hv2_mem := Finset.mem_Icc.mp hv₂
      set u := 1 + (v₂ - 1 + r) % L
      have hu_mem : u ∈ Finset.Icc 1 L := by
        have hmod := Nat.mod_lt (v₂ - 1 + r) hL
        exact Finset.mem_Icc.mpr ⟨by omega, by dsimp only [u]; omega⟩
      have hinvL : (2 : ZMod p)⁻¹ ^ L = 1 := by
        calc (2 : ZMod p)⁻¹ ^ L = (2 : ZMod p) ^ L * (2 : ZMod p)⁻¹ ^ L := by rw [h2L, one_mul]
          _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ L := by rw [← mul_pow]
          _ = 1 := by rw [h2m, one_pow]
      have hpow_u : (2 : ZMod p)⁻¹ ^ u = (2 : ZMod p)⁻¹ ^ (v₂ + r) := by
        have hq : v₂ + r = L * ((v₂ - 1 + r) / L) + u := by
          have := Nat.div_add_mod (v₂ - 1 + r) L
          dsimp only [u]; omega
        conv_rhs => rw [hq, pow_add, pow_mul, hinvL, one_pow, one_mul]
      have hcond : ∀ v₁ ∈ Finset.Icc 1 L,
          (a₁ * (2 : ZMod p)⁻¹ ^ v₁ = a₂ * (2 : ZMod p)⁻¹ ^ v₂) ↔ v₁ = u := by
        intro v₁ hv₁
        constructor
        · intro heq
          have heq' : a₂ * ((2 : ZMod p) ^ r * (2 : ZMod p)⁻¹ ^ v₁) = a₂ * (2 : ZMod p)⁻¹ ^ v₂ := by
            calc a₂ * ((2 : ZMod p) ^ r * (2 : ZMod p)⁻¹ ^ v₁)
                = ((2 : ZMod p) ^ r * a₂) * (2 : ZMod p)⁻¹ ^ v₁ := by ring
              _ = a₁ * (2 : ZMod p)⁻¹ ^ v₁ := by rw [← hrel]
              _ = a₂ * (2 : ZMod p)⁻¹ ^ v₂ := heq
          have heq'' := mul_left_cancel₀ ha₂ heq'
          have hpow1 : (2 : ZMod p)⁻¹ ^ v₁ = (2 : ZMod p)⁻¹ ^ (v₂ + r) := by
            have hmul := congrArg (· * (2 : ZMod p)⁻¹ ^ r) heq''
            have hrL : ((2 : ZMod p) ^ r * (2 : ZMod p)⁻¹ ^ v₁) * (2 : ZMod p)⁻¹ ^ r =
                (2 : ZMod p)⁻¹ ^ v₁ := by
              calc ((2 : ZMod p) ^ r * (2 : ZMod p)⁻¹ ^ v₁) * (2 : ZMod p)⁻¹ ^ r
                  = ((2 : ZMod p) ^ r * (2 : ZMod p)⁻¹ ^ r) * (2 : ZMod p)⁻¹ ^ v₁ := by ring
                _ = ((2 : ZMod p) * (2 : ZMod p)⁻¹) ^ r * (2 : ZMod p)⁻¹ ^ v₁ := by rw [mul_pow]
                _ = (2 : ZMod p)⁻¹ ^ v₁ := by rw [h2m, one_pow, one_mul]
            have hrR : (2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p)⁻¹ ^ r = (2 : ZMod p)⁻¹ ^ (v₂ + r) := by
              rw [← pow_add]
            rw [hrL, hrR] at hmul
            exact hmul
          exact pow2_inv_injOn_Icc hp5 v₁ hv₁ u hu_mem (hpow1.trans hpow_u.symm)
        · rintro rfl
          calc a₁ * (2 : ZMod p)⁻¹ ^ u
              = ((2 : ZMod p) ^ r * a₂) * (2 : ZMod p)⁻¹ ^ (v₂ + r) := by rw [hrel, hpow_u]
            _ = a₂ * (((2 : ZMod p) ^ r * (2 : ZMod p)⁻¹ ^ r) * (2 : ZMod p)⁻¹ ^ v₂) := by
                rw [pow_add]; ring
            _ = a₂ * (2 : ZMod p)⁻¹ ^ v₂ := by rw [← mul_pow, h2m, one_pow, one_mul]
      have hterm_rw :
          (∑ v₁ ∈ Finset.Icc 1 L,
            if a₁ * (2 : ZMod p)⁻¹ ^ v₁ = a₂ * (2 : ZMod p)⁻¹ ^ v₂ then
              (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
                (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
            else 0) =
          ∑ v₁ ∈ Finset.Icc 1 L,
            if v₁ = u then
              (((2 ^ (L - v₂) : ℕ) : ℝ) * ((2 ^ (L - u) : ℕ) : ℝ)) / (((2 ^ L - 1 : ℕ) : ℝ) ^ 2)
            else 0 := by
        refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
        by_cases hc : a₁ * (2 : ZMod p)⁻¹ ^ v₁ = a₂ * (2 : ZMod p)⁻¹ ^ v₂
        · have hv := (hcond v₁ hv₁).mp hc
          subst hv; simp only [hc, ↓reduceIte]; ring
        · have hv : v₁ ≠ u := fun h => hc ((hcond v₁ hv₁).mpr h)
          simp only [hc, hv, ↓reduceIte]
      rw [hterm_rw, Finset.sum_ite_eq' (Finset.Icc 1 L) u]
      simp only [hu_mem, ↓reduceIte]
    rw [Finset.sum_comm, Finset.sum_congr rfl hinner, ← Finset.sum_div]
    exact sum_Icc_corrL L r hL hr
  · intro hno
    rw [hexp]
    refine Finset.sum_eq_zero fun v₁ hv₁ => Finset.sum_eq_zero fun v₂ hv₂ => ?_
    have hv1_m := Finset.mem_Icc.mp hv₁
    have hv2_m := Finset.mem_Icc.mp hv₂
    by_cases hmatch : a₁ * (2 : ZMod p)⁻¹ ^ v₁ = a₂ * (2 : ZMod p)⁻¹ ^ v₂
    · exfalso
      have hmul := congrArg (· * (2 : ZMod p) ^ v₁) hmatch
      have hL1 : (a₁ * (2 : ZMod p)⁻¹ ^ v₁) * (2 : ZMod p) ^ v₁ = a₁ := by
        rw [mul_assoc, ← mul_pow, h2i, one_pow, mul_one]
      have hinv_v2 : (2 : ZMod p)⁻¹ ^ v₂ = (2 : ZMod p) ^ (L - v₂) := by
        calc (2 : ZMod p)⁻¹ ^ v₂
            = (2 : ZMod p)⁻¹ ^ v₂ * ((2 : ZMod p) ^ v₂ * (2 : ZMod p) ^ (L - v₂)) := by
                rw [← pow_add, show v₂ + (L - v₂) = L by omega, h2L, mul_one]
          _ = ((2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p) ^ v₂) * (2 : ZMod p) ^ (L - v₂) := by ring
          _ = (2 : ZMod p) ^ (L - v₂) := by rw [← mul_pow, h2i, one_pow, one_mul]
      have hv_pow : (2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p) ^ v₁ =
          (2 : ZMod p) ^ ((L - v₂ + v₁) % L) := by
        rw [hinv_v2, ← pow_add]
        have hq := Nat.div_add_mod (L - v₂ + v₁) L
        conv_lhs => rw [← hq, pow_add, pow_mul, h2L, one_pow, one_mul]
      rw [hL1, mul_assoc, hv_pow, mul_comm a₂] at hmul
      exact hno ⟨(L - v₂ + v₁) % L, Nat.mod_lt _ hL, hmul⟩
    · simp only [hmatch, ↓reduceIte]

private theorem modMat_col_dot_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (∑ x : ZMod p, syrModMatR p 3 (syrOrder p) x 0 * syrModMatR p 3 (syrOrder p) x 0) = 1 ∧
    (∀ y ≠ 0,
      (∑ x : ZMod p, syrModMatR p 3 (syrOrder p) x 0 * syrModMatR p 3 (syrOrder p) x y) = 0 ∧
      (∑ x : ZMod p, syrModMatR p 3 (syrOrder p) x y * syrModMatR p 3 (syrOrder p) x 0) = 0) ∧
    (∀ y₁ ≠ 0, ∀ y₂ ≠ 0,
      (∀ s < syrOrder p, y₁ = (2 : ZMod p) ^ s * y₂ →
        ∑ x : ZMod p, syrModMatR p 3 (syrOrder p) x y₁ * syrModMatR p 3 (syrOrder p) x y₂ =
          ((corrLQ (syrOrder p) s : ℚ) : ℝ)) ∧
      ((¬ ∃ s < syrOrder p, y₁ = (2 : ZMod p) ^ s * y₂) →
        ∑ x : ZMod p, syrModMatR p 3 (syrOrder p) x y₁ * syrModMatR p 3 (syrOrder p) x y₂ = 0)) := by
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have ⟨hc2, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  have hu3 : IsUnit ((3 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 3 p).mpr hc3
  have h2m : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
  have h3m : ((3 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu3
  have h3i : ((3 : ℕ) : ZMod p)⁻¹ * ((3 : ℕ) : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu3
  have h2L : (2 : ZMod p) ^ syrOrder p = 1 := pow_orderOf_eq_one _
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun h0 => by
    have h1 := congrArg (· * (2 : ZMod p)⁻¹) h0
    rw [h2m, zero_mul] at h1; exact one_ne_zero h1
  have h2inv_ne0 : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero h2ne0
  have ⟨hx0_ne0, hx₀, huniq⟩ := modMat_absorb_uniq (p := p) hp5
  have ⟨hx0_0, hx0_off⟩ := modMat_entry_x0 (p := p) hp5
  set L := syrOrder p
  set P := syrModMatR p 3 L
  have hnot0 : ∀ x ≠ -((3 : ℕ) : ZMod p)⁻¹, P x 0 = 0 := fun x hx => by
    have hne : ((3 : ℕ) : ZMod p) * x + 1 ≠ 0 := fun h => hx (huniq x h)
    dsimp only [P]
    unfold syrModMatR
    simp only [Matrix.of_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hnv : (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v ≠ 0 :=
      mul_ne_zero hne (pow_ne_zero v h2inv_ne0)
    simp only [hnv, ↓reduceIte]
  have h00 : ∑ x : ZMod p, P x 0 * P x 0 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-((3 : ℕ) : ZMod p)⁻¹))]
    have hrest : ∑ x ∈ Finset.univ.erase (-((3 : ℕ) : ZMod p)⁻¹), P x 0 * P x 0 = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hnot0 x (Finset.ne_of_mem_erase hx), zero_mul]
    rw [hrest, add_zero, hx0_0, mul_one]
  have h0_cross : ∀ y ≠ 0,
      (∑ x : ZMod p, P x 0 * P x y) = 0 ∧ (∑ x : ZMod p, P x y * P x 0) = 0 := by
    intro y hy
    have hL1 : ∑ x : ZMod p, P x 0 * P x y = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-((3 : ℕ) : ZMod p)⁻¹))]
      have hrest : ∑ x ∈ Finset.univ.erase (-((3 : ℕ) : ZMod p)⁻¹), P x 0 * P x y = 0 :=
        Finset.sum_eq_zero fun x hx => by rw [hnot0 x (Finset.ne_of_mem_erase hx), zero_mul]
      rw [hx0_off y hy, mul_zero, hrest, add_zero]
    exact ⟨hL1, by simpa [mul_comm] using hL1⟩
  refine ⟨h00, h0_cross, fun y₁ hy₁ y₂ hy₂ => ?_⟩
  let heqv : (ZMod p) ≃ ZMod p :=
    { toFun := fun x => ((3 : ℕ) : ZMod p) * x + 1
      invFun := fun z => ((3 : ℕ) : ZMod p)⁻¹ * (z - 1)
      left_inv := fun x => by
        calc ((3 : ℕ) : ZMod p)⁻¹ * (((3 : ℕ) : ZMod p) * x + 1 - 1)
            = (((3 : ℕ) : ZMod p)⁻¹ * ((3 : ℕ) : ZMod p)) * x := by ring
          _ = x := by rw [h3i, one_mul]
      right_inv := fun z => by
        calc ((3 : ℕ) : ZMod p) * (((3 : ℕ) : ZMod p)⁻¹ * (z - 1)) + 1
            = (((3 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p)⁻¹) * (z - 1) + 1 := by ring
          _ = z := by rw [h3m, one_mul]; ring }
  have hexp :
      ∑ x : ZMod p, P x y₁ * P x y₂ =
        ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
          if y₁ * (2 : ZMod p) ^ v₁ = y₂ * (2 : ZMod p) ^ v₂ then
            (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
              (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
          else 0 := by
    have hsplit_x :
        ∑ x : ZMod p, P x y₁ * P x y₂ =
          ∑ x ∈ Finset.univ.erase (-((3 : ℕ) : ZMod p)⁻¹), P x y₁ * P x y₂ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-((3 : ℕ) : ZMod p)⁻¹)),
        hx0_off y₁ hy₁, zero_mul, zero_add]
    have hbij_z :
        ∑ x ∈ Finset.univ.erase (-((3 : ℕ) : ZMod p)⁻¹), P x y₁ * P x y₂ =
          ∑ z ∈ Finset.univ.erase (0 : ZMod p),
            (∑ v₁ ∈ Finset.Icc 1 L,
              if z * (2 : ZMod p)⁻¹ ^ v₁ = y₁ then ((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) *
            (∑ v₂ ∈ Finset.Icc 1 L,
              if z * (2 : ZMod p)⁻¹ ^ v₂ = y₂ then ((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) := by
      have heqv_apply : ∀ x : ZMod p, heqv x = ((3 : ℕ) : ZMod p) * x + 1 := fun _ => rfl
      refine Finset.sum_bij (fun x _ => ((3 : ℕ) : ZMod p) * x + 1) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
        exact fun h0 => hx (huniq x h0)
      · intro x₁ _ x₂ _ h
        rw [← heqv_apply x₁, ← heqv_apply x₂] at h
        exact heqv.injective h
      · intro z hz
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hz ⊢
        refine ⟨heqv.symm z, ?_, ?_⟩
        · intro hx
          have h1 : heqv (heqv.symm z) = heqv (-((3 : ℕ) : ZMod p)⁻¹) := congrArg heqv hx
          rw [heqv.apply_symm_apply z, heqv_apply] at h1
          exact hz (h1.trans hx₀)
        · rw [← heqv_apply]
          exact heqv.apply_symm_apply z
      · intro x _; dsimp only [P, syrModMatR]; rfl
    have hz_all :
        (∑ z ∈ Finset.univ.erase (0 : ZMod p),
          (∑ v₁ ∈ Finset.Icc 1 L,
            if z * (2 : ZMod p)⁻¹ ^ v₁ = y₁ then ((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) *
          (∑ v₂ ∈ Finset.Icc 1 L,
            if z * (2 : ZMod p)⁻¹ ^ v₂ = y₂ then ((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0)) =
        ∑ z : ZMod p,
          ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
            if z = y₁ * (2 : ZMod p) ^ v₁ ∧ z = y₂ * (2 : ZMod p) ^ v₂ then
              (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
                (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
            else 0 := by
      let Fz : ZMod p → ℝ := fun z =>
        (∑ v₁ ∈ Finset.Icc 1 L,
          if z * (2 : ZMod p)⁻¹ ^ v₁ = y₁ then ((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) *
        (∑ v₂ ∈ Finset.Icc 1 L,
          if z * (2 : ZMod p)⁻¹ ^ v₂ = y₂ then ((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0)
      have hz0 : Fz 0 = 0 := by
        dsimp only [Fz]
        simp [hy₁.symm]
      have hz_split : ∑ z ∈ Finset.univ.erase (0 : ZMod p), Fz z = ∑ z : ZMod p, Fz z := by
        rw [← Finset.add_sum_erase Finset.univ Fz (Finset.mem_univ (0 : ZMod p)), hz0, zero_add]
      change ∑ z ∈ Finset.univ.erase (0 : ZMod p), Fz z = _
      rw [hz_split]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [Fz]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      have heq1 : (z * (2 : ZMod p)⁻¹ ^ v₁ = y₁) ↔ z = y₁ * (2 : ZMod p) ^ v₁ := by
        constructor
        · intro h
          have h1 := congrArg (· * (2 : ZMod p) ^ v₁) h
          calc z = z * ((2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p) ^ v₁) := by
                rw [← mul_pow, h2i, one_pow, mul_one]
            _ = (z * (2 : ZMod p)⁻¹ ^ v₁) * (2 : ZMod p) ^ v₁ := by ring
            _ = y₁ * (2 : ZMod p) ^ v₁ := h1
        · rintro rfl
          calc y₁ * (2 : ZMod p) ^ v₁ * (2 : ZMod p)⁻¹ ^ v₁
              = y₁ * ((2 : ZMod p) ^ v₁ * (2 : ZMod p)⁻¹ ^ v₁) := by ring
            _ = y₁ := by rw [← mul_pow, h2m, one_pow, mul_one]
      have heq2 : (z * (2 : ZMod p)⁻¹ ^ v₂ = y₂) ↔ z = y₂ * (2 : ZMod p) ^ v₂ := by
        constructor
        · intro h
          have h1 := congrArg (· * (2 : ZMod p) ^ v₂) h
          calc z = z * ((2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p) ^ v₂) := by
                rw [← mul_pow, h2i, one_pow, mul_one]
            _ = (z * (2 : ZMod p)⁻¹ ^ v₂) * (2 : ZMod p) ^ v₂ := by ring
            _ = y₂ * (2 : ZMod p) ^ v₂ := h1
        · rintro rfl
          calc y₂ * (2 : ZMod p) ^ v₂ * (2 : ZMod p)⁻¹ ^ v₂
              = y₂ * ((2 : ZMod p) ^ v₂ * (2 : ZMod p)⁻¹ ^ v₂) := by ring
            _ = y₂ := by rw [← mul_pow, h2m, one_pow, mul_one]
      by_cases c1 : z * (2 : ZMod p)⁻¹ ^ v₁ = y₁ <;> by_cases c2 : z * (2 : ZMod p)⁻¹ ^ v₂ = y₂
      · have hcond12 : z = y₁ * (2 : ZMod p) ^ v₁ ∧ z = y₂ * (2 : ZMod p) ^ v₂ :=
          ⟨heq1.mp c1, heq2.mp c2⟩
        have hL' : (if z * (2 : ZMod p)⁻¹ ^ v₁ = y₁ then
            ((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
            ((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by simp only [c1, ↓reduceIte]
        have hR' : (if z * (2 : ZMod p)⁻¹ ^ v₂ = y₂ then
            ((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
            ((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by simp only [c2, ↓reduceIte]
        rw [hL', hR']
        simp only [eq_true hcond12, ↓reduceIte]
      · have nc2 := mt heq2.mpr c2
        have hnc : ¬ (z = y₁ * (2 : ZMod p) ^ v₁ ∧ z = y₂ * (2 : ZMod p) ^ v₂) := fun ⟨_, h⟩ => nc2 h
        simp only [c2, hnc, ↓reduceIte, mul_zero]
      · have nc1 := mt heq1.mpr c1
        have hnc : ¬ (z = y₁ * (2 : ZMod p) ^ v₁ ∧ z = y₂ * (2 : ZMod p) ^ v₂) := fun ⟨h, _⟩ => nc1 h
        simp only [c1, hnc, ↓reduceIte, zero_mul]
      · have nc1 := mt heq1.mpr c1
        have hnc : ¬ (z = y₁ * (2 : ZMod p) ^ v₁ ∧ z = y₂ * (2 : ZMod p) ^ v₂) := fun ⟨h, _⟩ => nc1 h
        simp only [c1, hnc, ↓reduceIte, zero_mul]
    rw [hsplit_x, hbij_z, hz_all, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ => ?_
    by_cases hmatch : y₁ * (2 : ZMod p) ^ v₁ = y₂ * (2 : ZMod p) ^ v₂
    · have ht :
          (fun z : ZMod p =>
            if z = y₁ * (2 : ZMod p) ^ v₁ ∧ z = y₂ * (2 : ZMod p) ^ v₂ then
              (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
                (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
            else 0) =
          fun z : ZMod p =>
            if z = y₁ * (2 : ZMod p) ^ v₁ then
              (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
                (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
            else 0 := by
        funext z
        by_cases hz : z = y₁ * (2 : ZMod p) ^ v₁
        · subst hz; simp only [hmatch, and_self, ↓reduceIte]
        · simp only [hz, false_and, ↓reduceIte]
      rw [ht, Finset.sum_ite_eq' Finset.univ (y₁ * (2 : ZMod p) ^ v₁)]
      simp only [Finset.mem_univ, ↓reduceIte, hmatch]
    · simp only [hmatch, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hnot : ¬ (z = y₁ * (2 : ZMod p) ^ v₁ ∧ z = y₂ * (2 : ZMod p) ^ v₂) :=
        fun ⟨h1, h2⟩ => hmatch (h1.symm.trans h2)
      simp only [hnot, ↓reduceIte]
  constructor
  · intro s hs hrel
    rw [hexp]
    have hinner : ∀ v₁ ∈ Finset.Icc 1 L,
        (∑ v₂ ∈ Finset.Icc 1 L,
          if y₁ * (2 : ZMod p) ^ v₁ = y₂ * (2 : ZMod p) ^ v₂ then
            (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
              (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
          else 0) =
        (((2 ^ (L - v₁) : ℕ) : ℝ) * ((2 ^ (L - (1 + (v₁ - 1 + s) % L)) : ℕ) : ℝ)) /
          (((2 ^ L - 1 : ℕ) : ℝ) ^ 2) := by
      intro v₁ hv₁
      have hv1_m := Finset.mem_Icc.mp hv₁
      set u := 1 + (v₁ - 1 + s) % L
      have hu_mem : u ∈ Finset.Icc 1 L := by
        have hmod := Nat.mod_lt (v₁ - 1 + s) hL
        exact Finset.mem_Icc.mpr ⟨by omega, by dsimp only [u]; omega⟩
      have hpow_u : (2 : ZMod p) ^ u = (2 : ZMod p) ^ (v₁ + s) := by
        have hq : v₁ + s = L * ((v₁ - 1 + s) / L) + u := by
          have := Nat.div_add_mod (v₁ - 1 + s) L
          dsimp only [u]; omega
        conv_rhs => rw [hq, pow_add, pow_mul, h2L, one_pow, one_mul]
      have hcond : ∀ v₂ ∈ Finset.Icc 1 L,
          (y₁ * (2 : ZMod p) ^ v₁ = y₂ * (2 : ZMod p) ^ v₂) ↔ v₂ = u := by
        intro v₂ hv₂
        constructor
        · intro heq
          have heq' : y₂ * (2 : ZMod p) ^ (v₁ + s) = y₂ * (2 : ZMod p) ^ v₂ := by
            calc y₂ * (2 : ZMod p) ^ (v₁ + s)
                = ((2 : ZMod p) ^ s * y₂) * (2 : ZMod p) ^ v₁ := by rw [pow_add]; ring
              _ = y₁ * (2 : ZMod p) ^ v₁ := by rw [← hrel]
              _ = y₂ * (2 : ZMod p) ^ v₂ := heq
          have hpow := mul_left_cancel₀ hy₂ heq'
          have hinv_eq : (2 : ZMod p)⁻¹ ^ v₂ = (2 : ZMod p)⁻¹ ^ u := by
            have h1 := congrArg (· * ((2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p)⁻¹ ^ u)) hpow
            have hL1 : (2 : ZMod p) ^ (v₁ + s) * ((2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p)⁻¹ ^ u) =
                (2 : ZMod p)⁻¹ ^ v₂ := by
              rw [← hpow_u]
              calc (2 : ZMod p) ^ u * ((2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p)⁻¹ ^ u)
                  = ((2 : ZMod p) ^ u * (2 : ZMod p)⁻¹ ^ u) * (2 : ZMod p)⁻¹ ^ v₂ := by ring
                _ = (2 : ZMod p)⁻¹ ^ v₂ := by rw [← mul_pow, h2m, one_pow, one_mul]
            have hR1 : (2 : ZMod p) ^ v₂ * ((2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p)⁻¹ ^ u) =
                (2 : ZMod p)⁻¹ ^ u := by
              calc (2 : ZMod p) ^ v₂ * ((2 : ZMod p)⁻¹ ^ v₂ * (2 : ZMod p)⁻¹ ^ u)
                  = ((2 : ZMod p) ^ v₂ * (2 : ZMod p)⁻¹ ^ v₂) * (2 : ZMod p)⁻¹ ^ u := by ring
                _ = (2 : ZMod p)⁻¹ ^ u := by rw [← mul_pow, h2m, one_pow, one_mul]
            rw [hL1, hR1] at h1
            exact h1
          exact pow2_inv_injOn_Icc hp5 v₂ hv₂ u hu_mem hinv_eq
        · rintro rfl
          rw [hrel, hpow_u, pow_add]; ring
      have hterm_rw :
          (∑ v₂ ∈ Finset.Icc 1 L,
            if y₁ * (2 : ZMod p) ^ v₁ = y₂ * (2 : ZMod p) ^ v₂ then
              (((2 ^ (L - v₁) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) *
                (((2 ^ (L - v₂) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
            else 0) =
          ∑ v₂ ∈ Finset.Icc 1 L,
            if v₂ = u then
              (((2 ^ (L - v₁) : ℕ) : ℝ) * ((2 ^ (L - u) : ℕ) : ℝ)) / (((2 ^ L - 1 : ℕ) : ℝ) ^ 2)
            else 0 := by
        refine Finset.sum_congr rfl fun v₂ hv₂ => ?_
        by_cases hc : y₁ * (2 : ZMod p) ^ v₁ = y₂ * (2 : ZMod p) ^ v₂
        · have hv := (hcond v₂ hv₂).mp hc
          subst hv; simp only [hc, ↓reduceIte]; ring
        · have hv : v₂ ≠ u := fun h => hc ((hcond v₂ hv₂).mpr h)
          simp only [hc, hv, ↓reduceIte]
      rw [hterm_rw, Finset.sum_ite_eq' (Finset.Icc 1 L) u]
      simp only [hu_mem, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_div]
    exact sum_Icc_corrL L s hL hs
  · intro hno
    rw [hexp]
    refine Finset.sum_eq_zero fun v₁ hv₁ => Finset.sum_eq_zero fun v₂ hv₂ => ?_
    have hv1_m := Finset.mem_Icc.mp hv₁
    have hv2_m := Finset.mem_Icc.mp hv₂
    by_cases hmatch : y₁ * (2 : ZMod p) ^ v₁ = y₂ * (2 : ZMod p) ^ v₂
    · exfalso
      have hmul := congrArg (· * (2 : ZMod p)⁻¹ ^ v₁) hmatch
      have hL1 : (y₁ * (2 : ZMod p) ^ v₁) * (2 : ZMod p)⁻¹ ^ v₁ = y₁ := by
        rw [mul_assoc, ← mul_pow, h2m, one_pow, mul_one]
      have hinv_v1 : (2 : ZMod p)⁻¹ ^ v₁ = (2 : ZMod p) ^ (L - v₁) := by
        calc (2 : ZMod p)⁻¹ ^ v₁
            = (2 : ZMod p)⁻¹ ^ v₁ * ((2 : ZMod p) ^ v₁ * (2 : ZMod p) ^ (L - v₁)) := by
                rw [← pow_add, show v₁ + (L - v₁) = L by omega, h2L, mul_one]
          _ = ((2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p) ^ v₁) * (2 : ZMod p) ^ (L - v₁) := by ring
          _ = (2 : ZMod p) ^ (L - v₁) := by rw [← mul_pow, h2i, one_pow, one_mul]
      have hv_pow : (2 : ZMod p) ^ v₂ * (2 : ZMod p)⁻¹ ^ v₁ =
          (2 : ZMod p) ^ ((v₂ + (L - v₁)) % L) := by
        rw [hinv_v1, ← pow_add]
        have hq := Nat.div_add_mod (v₂ + (L - v₁)) L
        conv_lhs => rw [← hq, pow_add, pow_mul, h2L, one_pow, one_mul]
      rw [hL1, mul_assoc, hv_pow, mul_comm y₂] at hmul
      exact hno ⟨(v₂ + (L - v₁)) % L, Nat.mod_lt _ hL, hmul⟩
    · simp only [hmatch, ↓reduceIte]

/-- **All-Primes (`∀ p ≥ 5`) Exact Quadratic Gram Trace for `P_p ^ 2`**:
`Tr((P_p^2)^T P_p^2) = 1 + ((p - 1 : ℝ) / 9) * (((2 : ℝ)^L + 1)/((2 : ℝ)^L - 1))^2 - (f2DefectQ L : ℝ) / 9`. -/
theorem universal_prime_modMat_quadratic_gram_trace {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (gramMat (syrModMatR p 3 (syrOrder p) ^ 2)).trace =
      1 + ((p - 1 : ℝ) / 9) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) ^ 2 -
        (f2DefectQ (syrOrder p) : ℝ) / 9 := by
  set L := syrOrder p
  set P := syrModMatR p 3 L
  set x₀ : ZMod p := -((3 : ℕ) : ZMod p)⁻¹
  have hL : 0 < L := syrOrder_pos_of_prime hp5
  have ⟨hx0_ne0, hx0_eq, huniq⟩ := modMat_absorb_uniq (p := p) hp5
  have hRow := modMat_row_dot_iff (p := p) hp5
  have hCol := modMat_col_dot_iff (p := p) hp5
  have htrace :
      (gramMat (P ^ 2)).trace =
        ∑ y₁ : ZMod p, ∑ y₂ : ZMod p, (∑ x : ZMod p, P x y₁ * P x y₂) * (∑ z : ZMod p, P y₁ z * P y₂ z) := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]
    have hex : ∀ z x : ZMod p,
        (∑ y : ZMod p, P x y * P y z) * (∑ y : ZMod p, P x y * P y z) =
          ∑ y₁ : ZMod p, ∑ y₂ : ZMod p, (P x y₁ * P x y₂) * (P y₁ z * P y₂ z) := fun z x => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => by ring
    simp_rw [hex]
    calc ∑ z : ZMod p, ∑ x : ZMod p, ∑ y₁ : ZMod p, ∑ y₂ : ZMod p, (P x y₁ * P x y₂) * (P y₁ z * P y₂ z)
        = ∑ x : ZMod p, ∑ z : ZMod p, ∑ y₁ : ZMod p, ∑ y₂ : ZMod p,
            (P x y₁ * P x y₂) * (P y₁ z * P y₂ z) := Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ y₁ : ZMod p, ∑ y₂ : ZMod p, ∑ z : ZMod p,
            (P x y₁ * P x y₂) * (P y₁ z * P y₂ z) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm.trans ?_
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
      _ = ∑ y₁ : ZMod p, ∑ x : ZMod p, ∑ y₂ : ZMod p, ∑ z : ZMod p,
            (P x y₁ * P x y₂) * (P y₁ z * P y₂ z) := Finset.sum_comm
      _ = ∑ y₁ : ZMod p, ∑ y₂ : ZMod p, ∑ x : ZMod p, ∑ z : ZMod p,
            (P x y₁ * P x y₂) * (P y₁ z * P y₂ z) := by
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm
      _ = ∑ y₁ : ZMod p, ∑ y₂ : ZMod p,
            (∑ x : ZMod p, P x y₁ * P x y₂) * (∑ z : ZMod p, P y₁ z * P y₂ z) := by
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  let term : ZMod p → ZMod p → ℝ :=
    fun y₁ y₂ => (∑ x : ZMod p, P x y₁ * P x y₂) * (∑ z : ZMod p, P y₁ z * P y₂ z)
  have hsplit_diag :
      (∑ y₁ : ZMod p, ∑ y₂ : ZMod p, term y₁ y₂) =
        (∑ y : ZMod p, term y y) +
          ∑ y₁ : ZMod p, ∑ y₂ : ZMod p, if y₁ = y₂ then 0 else term y₁ y₂ := by
    have heq : ∀ y₁ y₂ : ZMod p, term y₁ y₂ = (if y₁ = y₂ then term y₁ y₂ else 0) +
        (if y₁ = y₂ then 0 else term y₁ y₂) := fun y₁ y₂ => by by_cases h : y₁ = y₂ <;> simp [h]
    conv_lhs => arg 2; ext y₁; arg 2; ext y₂; rw [heq y₁ y₂]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdiag_0 : term 0 0 = ((corrLQ L 0 : ℚ) : ℝ) := by
    have h1 : (0 : ZMod p) ≠ x₀ := Ne.symm hx0_ne0
    have hr := (hRow.2.2 0 h1 0 h1).1 0 hL (by simp)
    have hc := hCol.1
    dsimp only [term]
    rw [hc, hr, one_mul]
  have hdiag_x0 : term x₀ x₀ = ((corrLQ L 0 : ℚ) : ℝ) := by
    have h1 : x₀ ≠ 0 := hx0_ne0
    have hc := (hCol.2.2 x₀ h1 x₀ h1).1 0 hL (by simp)
    have hr := hRow.1
    dsimp only [term]
    rw [hc, hr, mul_one]
  have hdiag_gen : ∀ y : ZMod p, y ≠ 0 → y ≠ x₀ → term y y = ((corrLQ L 0 : ℚ) : ℝ) ^ 2 := by
    intro y hy0 hyx0
    have hc := (hCol.2.2 y hy0 y hy0).1 0 hL (by simp)
    have hr := (hRow.2.2 y hyx0 y hyx0).1 0 hL (by simp)
    dsimp only [term]
    rw [hc, hr, sq]
  have hdiag_tot :
      ∑ y : ZMod p, term y y = 2 * ((corrLQ L 0 : ℚ) : ℝ) + ((p : ℝ) - 2) * ((corrLQ L 0 : ℚ) : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    have hx0_in : x₀ ∈ Finset.univ.erase (0 : ZMod p) :=
      Finset.mem_erase.mpr ⟨hx0_ne0, Finset.mem_univ x₀⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase (0 : ZMod p)) _ hx0_in]
    have hrest :
        ∑ y ∈ (Finset.univ.erase (0 : ZMod p)).erase x₀, term y y =
          ((((Finset.univ.erase (0 : ZMod p)).erase x₀).card : ℕ) : ℝ) * ((corrLQ L 0 : ℚ) : ℝ) ^ 2 := by
      calc ∑ y ∈ (Finset.univ.erase (0 : ZMod p)).erase x₀, term y y
          = ∑ _y ∈ (Finset.univ.erase (0 : ZMod p)).erase x₀, ((corrLQ L 0 : ℚ) : ℝ) ^ 2 := by
              refine Finset.sum_congr rfl fun y hy => ?_
              have hne1 : y ≠ x₀ := Finset.ne_of_mem_erase hy
              have hne2 : y ≠ 0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
              exact hdiag_gen y hne2 hne1
        _ = ((((Finset.univ.erase (0 : ZMod p)).erase x₀).card : ℕ) : ℝ) * ((corrLQ L 0 : ℚ) : ℝ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase (0 : ZMod p)).erase x₀).card = p - 2 := by
      rw [Finset.card_erase_of_mem hx0_in, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
        Finset.card_univ, ZMod.card p]
      omega
    have hcast_p2 : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ p)]; norm_num
    rw [hdiag_0, hdiag_x0, hrest, hcard, hcast_p2]
    ring
  let S : Finset (ℕ × ℕ) :=
    (Finset.Ico 1 L ×ˢ Finset.Ico 1 L).filter (fun sr => sr.1 ≠ sr.2)
  have hu2 : IsUnit (2 : ZMod p) :=
    (ZMod.isUnit_iff_coprime 2 p).mpr (prime_ge5_coprime23 Fact.out hp5).1
  have hu3 : IsUnit ((3 : ℕ) : ZMod p) :=
    (ZMod.isUnit_iff_coprime 3 p).mpr (prime_ge5_coprime23 Fact.out hp5).2.1
  let offMap : ℕ × ℕ → ZMod p × ZMod p := fun sr =>
    let y₂ := ((2 : ZMod p) ^ sr.2 - 1) * (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ sr.1 - (2 : ZMod p) ^ sr.2))⁻¹
    ((2 : ZMod p) ^ sr.1 * y₂, y₂)
  have hoff_props : ∀ sr ∈ S,
      let y := offMap sr
      y.1 ≠ y.2 ∧ y.1 ≠ 0 ∧ y.2 ≠ 0 ∧ y.1 ≠ x₀ ∧ y.2 ≠ x₀ ∧
        y.1 = (2 : ZMod p) ^ sr.1 * y.2 ∧
        ((3 : ℕ) : ZMod p) * y.1 + 1 = (2 : ZMod p) ^ sr.2 * (((3 : ℕ) : ZMod p) * y.2 + 1) := by
    intro ⟨s, r⟩ hsr
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hsr
    rcases hsr with ⟨⟨hs, hr⟩, hne⟩
    have hdiff_ne0 : (2 : ZMod p) ^ s - (2 : ZMod p) ^ r ≠ 0 := by
      intro h0
      exact hne (pow2_injOn_range hp5 s (Finset.mem_range.mpr hs.2) r (Finset.mem_range.mpr hr.2)
        (sub_eq_zero.mp h0))
    have h2s_ne1 : (2 : ZMod p) ^ s - 1 ≠ 0 := by
      intro h0
      have hs0 := pow2_injOn_range hp5 s (Finset.mem_range.mpr hs.2) 0 (Finset.mem_range.mpr hL)
        (by rw [pow_zero]; exact sub_eq_zero.mp h0)
      omega
    have h2r_ne1 : (2 : ZMod p) ^ r - 1 ≠ 0 := by
      intro h0
      have hr0 := pow2_injOn_range hp5 r (Finset.mem_range.mpr hr.2) 0 (Finset.mem_range.mpr hL)
        (by rw [pow_zero]; exact sub_eq_zero.mp h0)
      omega
    have hden_ne0 : ((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r) ≠ 0 :=
      mul_ne_zero hu3.ne_zero hdiff_ne0
    have hinv_m : (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r)) *
        (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r))⁻¹ = 1 :=
      mul_inv_cancel₀ hden_ne0
    set y₂ := ((2 : ZMod p) ^ r - 1) * (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r))⁻¹
    set y₁ := (2 : ZMod p) ^ s * y₂
    have hy₂0 : y₂ ≠ 0 := mul_ne_zero h2r_ne1 (inv_ne_zero hden_ne0)
    have hy₁0 : y₁ ≠ 0 := mul_ne_zero (pow_ne_zero s hu2.ne_zero) hy₂0
    have hy₁₂ : y₁ ≠ y₂ := fun h => by
      have : ((2 : ZMod p) ^ s - 1) * y₂ = 0 := by
        calc ((2 : ZMod p) ^ s - 1) * y₂ = y₁ - y₂ := by dsimp only [y₁]; ring
          _ = 0 := sub_eq_zero.mpr h
      rcases mul_eq_zero.mp this with h1 | h2
      · exact h2s_ne1 h1
      · exact hy₂0 h2
    have hlin : ((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r) * y₂ = (2 : ZMod p) ^ r - 1 := by
      dsimp only [y₂]
      calc ((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r) *
          (((2 : ZMod p) ^ r - 1) * (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r))⁻¹)
          = (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r) *
              (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r))⁻¹) * ((2 : ZMod p) ^ r - 1) := by ring
        _ = (2 : ZMod p) ^ r - 1 := by rw [hinv_m, one_mul]
    have hrel3 : ((3 : ℕ) : ZMod p) * y₁ + 1 = (2 : ZMod p) ^ r * (((3 : ℕ) : ZMod p) * y₂ + 1) := by
      dsimp only [y₁]
      linear_combination hlin
    have hy₂_x0 : y₂ ≠ x₀ := fun h => by
      have ha20 : ((3 : ℕ) : ZMod p) * y₂ + 1 = 0 := by rw [h]; exact hx0_eq
      rw [ha20, mul_zero] at hrel3
      have hy₁_x0_bad : y₁ = x₀ → False := fun hbad => by
        rw [hbad] at hy₁₂
        exact hy₁₂ h.symm
      exact hy₁_x0_bad (huniq y₁ hrel3)
    have hy₁_x0 : y₁ ≠ x₀ := fun h => by
      have ha10 : ((3 : ℕ) : ZMod p) * y₁ + 1 = 0 := by rw [h]; exact hx0_eq
      rw [ha10] at hrel3
      rcases mul_eq_zero.mp hrel3.symm with h2r | ha20
      · exact pow_ne_zero r hu2.ne_zero h2r
      · exact hy₂_x0 (huniq y₂ ha20)
    exact ⟨hy₁₂, hy₁0, hy₂0, hy₁_x0, hy₂_x0, rfl, hrel3⟩
  have hoff_sum :
      (∑ y₁ : ZMod p, ∑ y₂ : ZMod p, if y₁ = y₂ then 0 else term y₁ y₂) =
        ∑ sr ∈ S, ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ) := by
    rw [← Fintype.sum_prod_type']
    have hsum_eq :
        (∑ p₁₂ ∈ (Finset.univ : Finset (ZMod p × ZMod p)), if p₁₂.1 = p₁₂.2 then 0 else term p₁₂.1 p₁₂.2) =
          ∑ sr ∈ S, term (offMap sr).1 (offMap sr).2 := by
      refine (Finset.sum_of_injOn offMap ?_ ?_ ?_ ?_).symm
      · intro ⟨s₁, r₁⟩ h1 ⟨s₂, r₂⟩ h2 heq
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
        have p1 := hoff_props (s₁, r₁)
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr h1.1.1, Finset.mem_Ico.mpr h1.1.2⟩, h1.2⟩)
        have p2 := hoff_props (s₂, r₂)
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr h2.1.1, Finset.mem_Ico.mpr h2.1.2⟩, h2.2⟩)
        have he1 := congrArg Prod.fst heq
        have he2 := congrArg Prod.snd heq
        dsimp only at he1 he2 p1 p2
        have hs_eq_pow : (2 : ZMod p) ^ s₁ * (offMap (s₂, r₂)).2 = (2 : ZMod p) ^ s₂ * (offMap (s₂, r₂)).2 := by
          conv_lhs => rw [← he2, ← p1.2.2.2.2.2.1, he1, p2.2.2.2.2.2.1]
        have hs_eq : s₁ = s₂ := pow2_injOn_range hp5 s₁ (Finset.mem_range.mpr h1.1.1.2) s₂
          (Finset.mem_range.mpr h2.1.1.2) (mul_right_cancel₀ p2.2.2.1 hs_eq_pow)
        have hr_eq_pow : (2 : ZMod p) ^ r₁ * (((3 : ℕ) : ZMod p) * (offMap (s₂, r₂)).2 + 1) =
            (2 : ZMod p) ^ r₂ * (((3 : ℕ) : ZMod p) * (offMap (s₂, r₂)).2 + 1) := by
          conv_lhs => rw [← he2, ← p1.2.2.2.2.2.2, he1, p2.2.2.2.2.2.2]
        have ha₂_ne : ((3 : ℕ) : ZMod p) * (offMap (s₂, r₂)).2 + 1 ≠ 0 :=
          fun h => p2.2.2.2.2.1 (huniq _ h)
        have hr_eq : r₁ = r₂ := pow2_injOn_range hp5 r₁ (Finset.mem_range.mpr h1.1.2.2) r₂
          (Finset.mem_range.mpr h2.1.2.2) (mul_right_cancel₀ ha₂_ne hr_eq_pow)
        exact Prod.ext hs_eq hr_eq
      · intro sr _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
      · intro ⟨y₁, y₂⟩ _ hnot
        by_cases heq : y₁ = y₂
        · simp [heq]
        · simp only [heq, ↓reduceIte]
          by_cases hy0 : y₁ = 0 ∨ y₂ = 0
          · rcases hy0 with rfl | rfl
            · dsimp only [term]; rw [(hCol.2.1 y₂ (Ne.symm heq)).1, zero_mul]
            · dsimp only [term]; rw [(hCol.2.1 y₁ heq).2, zero_mul]
          · have hy0' : y₁ ≠ 0 ∧ y₂ ≠ 0 := not_or.mp hy0
            by_cases hyx0 : y₁ = x₀ ∨ y₂ = x₀
            · rcases hyx0 with rfl | rfl
              · dsimp only [term]; rw [(hRow.2.1 y₂ (Ne.symm heq)).1, mul_zero]
              · dsimp only [term]; rw [(hRow.2.1 y₁ heq).2, mul_zero]
            · have hyx0' : y₁ ≠ x₀ ∧ y₂ ≠ x₀ := not_or.mp hyx0
              by_cases hcols : ∃ s < L, y₁ = (2 : ZMod p) ^ s * y₂
              · rcases hcols with ⟨s, hs, hcs⟩
                by_cases hrows : ∃ r < L, ((3 : ℕ) : ZMod p) * y₁ + 1 = (2 : ZMod p) ^ r * (((3 : ℕ) : ZMod p) * y₂ + 1)
                · rcases hrows with ⟨r, hr, hrs⟩
                  exfalso
                  rcases eq_or_ne s 0 with rfl | hs0
                  · rw [pow_zero, one_mul] at hcs; exact heq hcs
                  rcases eq_or_ne r 0 with rfl | hr0
                  · rw [pow_zero, one_mul] at hrs
                    exact heq (mul_left_cancel₀ hu3.ne_zero (add_right_cancel hrs))
                  rcases eq_or_ne s r with rfl | hne
                  · have h2s1 : (2 : ZMod p) ^ s = 1 := by
                      have h1 : (2 : ZMod p) ^ s * ((3 : ℕ) : ZMod p) * y₂ + 1 =
                          (2 : ZMod p) ^ s * (((3 : ℕ) : ZMod p) * y₂ + 1) := by
                        calc (2 : ZMod p) ^ s * ((3 : ℕ) : ZMod p) * y₂ + 1
                            = ((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s * y₂) + 1 := by ring
                          _ = ((3 : ℕ) : ZMod p) * y₁ + 1 := by rw [← hcs]
                          _ = (2 : ZMod p) ^ s * (((3 : ℕ) : ZMod p) * y₂ + 1) := hrs
                      linear_combination -h1
                    have := pow2_injOn_range hp5 s (Finset.mem_range.mpr hs) 0 (Finset.mem_range.mpr hL)
                      (by rw [pow_zero]; exact h2s1)
                    omega
                  · have hsr : (s, r) ∈ S := Finset.mem_filter.mpr
                      ⟨Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hs0, hs⟩,
                        Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero hr0, hr⟩⟩, hne⟩
                    have hdiff_ne0 : (2 : ZMod p) ^ s - (2 : ZMod p) ^ r ≠ 0 := by
                      intro h0; exact hne (pow2_injOn_range hp5 s (Finset.mem_range.mpr hs) r
                        (Finset.mem_range.mpr hr) (sub_eq_zero.mp h0))
                    have h2 : ((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s * y₂) + 1 =
                        (2 : ZMod p) ^ r * (((3 : ℕ) : ZMod p) * y₂ + 1) := by
                      rw [← hcs]; exact hrs
                    have hlin : ((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r) * y₂ = (2 : ZMod p) ^ r - 1 := by
                      calc ((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r) * y₂
                          = (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s * y₂) + 1) -
                              (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ r * y₂) + 1) := by ring
                        _ = (2 : ZMod p) ^ r * (((3 : ℕ) : ZMod p) * y₂ + 1) -
                              (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ r * y₂) + 1) := by rw [h2]
                        _ = (2 : ZMod p) ^ r - 1 := by ring
                    have hy₂_eq : y₂ = (offMap (s, r)).2 := by
                      have hden_ne0 : ((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r) ≠ 0 :=
                        mul_ne_zero hu3.ne_zero hdiff_ne0
                      have := congrArg (· * (((3 : ℕ) : ZMod p) * ((2 : ZMod p) ^ s - (2 : ZMod p) ^ r))⁻¹) hlin
                      rw [mul_comm (((3 : ℕ) : ZMod p) * _), mul_assoc, mul_inv_cancel₀ hden_ne0, mul_one] at this
                      exact this
                    have hy₁_eq : y₁ = (offMap (s, r)).1 := by rw [hcs, hy₂_eq]
                    exact hnot ⟨(s, r), hsr, Prod.ext hy₁_eq.symm hy₂_eq.symm⟩
                · dsimp only [term]; rw [(hRow.2.2 y₁ hyx0'.1 y₂ hyx0'.2).2 hrows, mul_zero]
              · dsimp only [term]; rw [(hCol.2.2 y₁ hy0'.1 y₂ hy0'.2).2 hcols, zero_mul]
      · intro sr hsr
        have p1 := hoff_props sr hsr
        simp only [p1.1, ↓reduceIte]
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun sr hsr => ?_
    have p1 := hoff_props sr hsr
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hsr
    dsimp only [term]
    rw [(hCol.2.2 _ p1.2.1 _ p1.2.2.1).1 sr.1 hsr.1.1.2 p1.2.2.2.2.2.1,
        (hRow.2.2 _ p1.2.2.2.1 _ p1.2.2.2.2.1).1 sr.2 hsr.1.2.2 p1.2.2.2.2.2.2]
  have hoff_eval :
      ∑ sr ∈ S, ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ) =
        (1 - ((corrLQ L 0 : ℚ) : ℝ)) ^ 2 -
          (∑ s ∈ Finset.range L, ((corrLQ L s : ℚ) : ℝ) ^ 2 - ((corrLQ L 0 : ℚ) : ℝ) ^ 2) := by
    have hS : S = (Finset.Ico 1 L ×ˢ Finset.Ico 1 L).filter (fun sr => sr.1 ≠ sr.2) := rfl
    have hsplit1 :
        ∑ sr ∈ S, ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ) =
          (∑ sr ∈ Finset.Ico 1 L ×ˢ Finset.Ico 1 L, ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ)) -
            ∑ s ∈ Finset.Ico 1 L, ((corrLQ L s : ℚ) : ℝ) ^ 2 := by
      have htot :
          ∑ sr ∈ Finset.Ico 1 L ×ˢ Finset.Ico 1 L, ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ) =
            (∑ sr ∈ S, ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ)) +
              ∑ s ∈ Finset.Ico 1 L, ((corrLQ L s : ℚ) : ℝ) ^ 2 := by
        rw [Finset.sum_product]
        have hrow_split : ∀ s ∈ Finset.Ico 1 L,
            ∑ r ∈ Finset.Ico 1 L, ((corrLQ L s : ℚ) : ℝ) * ((corrLQ L r : ℚ) : ℝ) =
              (∑ r ∈ Finset.Ico 1 L,
                if s ≠ r then ((corrLQ L s : ℚ) : ℝ) * ((corrLQ L r : ℚ) : ℝ) else 0) +
                ((corrLQ L s : ℚ) : ℝ) ^ 2 := by
          intro s hs
          have heq : ∀ r ∈ Finset.Ico 1 L,
              ((corrLQ L s : ℚ) : ℝ) * ((corrLQ L r : ℚ) : ℝ) =
                (if s ≠ r then ((corrLQ L s : ℚ) : ℝ) * ((corrLQ L r : ℚ) : ℝ) else 0) +
                (if r = s then ((corrLQ L s : ℚ) : ℝ) ^ 2 else 0) := fun r _ => by
            by_cases hrs : r = s
            · subst hrs; simp [sq]
            · simp [hrs, Ne.symm hrs]
          rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, Finset.sum_ite_eq' _ s]
          simp [hs]
        rw [Finset.sum_congr rfl hrow_split, Finset.sum_add_distrib]
        congr 1
        calc ∑ s ∈ Finset.Ico 1 L, ∑ r ∈ Finset.Ico 1 L,
              (if s ≠ r then ((corrLQ L s : ℚ) : ℝ) * ((corrLQ L r : ℚ) : ℝ) else 0)
            = ∑ sr ∈ Finset.Ico 1 L ×ˢ Finset.Ico 1 L,
                if sr.1 ≠ sr.2 then ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ) else 0 :=
              (Finset.sum_product (Finset.Ico 1 L) (Finset.Ico 1 L)
                (fun sr => if sr.1 ≠ sr.2 then ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ) else 0)).symm
          _ = ∑ sr ∈ S, ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ) := by
              rw [hS, Finset.sum_filter]
      linarith
    have hprod :
        ∑ sr ∈ Finset.Ico 1 L ×ˢ Finset.Ico 1 L, ((corrLQ L sr.1 : ℚ) : ℝ) * ((corrLQ L sr.2 : ℚ) : ℝ) =
          (1 - ((corrLQ L 0 : ℚ) : ℝ)) ^ 2 := by
      rw [Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum]
      have hico : ∑ s ∈ Finset.Ico 1 L, ((corrLQ L s : ℚ) : ℝ) = 1 - ((corrLQ L 0 : ℚ) : ℝ) := by
        have hfull := sum_corrL_eq_one L hL
        have hdecomp : Finset.range L = insert 0 (Finset.Ico 1 L) := by
          ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hdecomp, Finset.sum_insert (by simp)] at hfull
        linarith
      rw [hico, sq]
    have hsq_ico : ∑ s ∈ Finset.Ico 1 L, ((corrLQ L s : ℚ) : ℝ) ^ 2 =
        ∑ s ∈ Finset.range L, ((corrLQ L s : ℚ) : ℝ) ^ 2 - ((corrLQ L 0 : ℚ) : ℝ) ^ 2 := by
      have hdecomp : Finset.range L = insert 0 (Finset.Ico 1 L) := by
        ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hdecomp, Finset.sum_insert (by simp)]
      ring
    rw [hsplit1, hprod, hsq_ico]
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ L)
  have hden : (2 : ℝ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  have hc0 : ((corrLQ L 0 : ℚ) : ℝ) = (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1)) / 3 := by
    rw [corrLQ_cast]; simp only [Nat.sub_zero, pow_zero]; field_simp [hden]
  have h4L : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
  rw [htrace, hsplit_diag, hdiag_tot, hoff_sum, hoff_eval, sum_corrL_sq L hL, hc0]
  unfold f2DefectQ
  push_cast
  dsimp only [L] at *
  field_simp [hden]
  rw [h4L]
  ring

/-- **Universal All-Primes (`∀ p ≥ 5`) Symbolic `k = 2` Frobenius Trace Identity (`[GX2]`)**:
For EVERY prime `p ≥ 5` (`L = syrOrder p`),
1. `Tr(C_p^{2 T} C_p^2) = ((p - 1 : ℝ)/9) * ((2^L + 1)/(2^L - 1))^2 - (2*4^L + 6*(L-1)*2^L - 8)/(27*(2^L - 1)^2)`,
2. `(p - 1 : ℝ) * ((2^L + 1)/(2^L - 1))^2 - 9 * Tr(C_p^{2 T} C_p^2) = (f2DefectQ L : ℝ)`
   depends ONLY on `L` (invariant across prime pairs sharing `ord_p(2)`!). -/
theorem universal_prime_quadratic_frobenius_trace {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace =
      ((p - 1 : ℝ) / 9) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) ^ 2 -
        (2 * (4 : ℝ) ^ syrOrder p + 6 * ((syrOrder p : ℝ) - 1) * (2 : ℝ) ^ syrOrder p - 8) /
          (27 * ((2 : ℝ) ^ syrOrder p - 1) ^ 2) ∧
    (p - 1 : ℝ) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) ^ 2 -
        9 * (gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace = (f2DefectQ (syrOrder p) : ℝ) := by
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ syrOrder p := by
    exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ syrOrder p)
  have hden : (2 : ℝ) ^ syrOrder p - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  have h1 := trace_gramMat_syrCenteredR_pow (p := p) (L := syrOrder p) (k := 2) hp5 hL (by decide)
  rw [universal_prime_modMat_quadratic_gram_trace hp5] at h1
  have hmain : (gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace =
      ((p - 1 : ℝ) / 9) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) ^ 2 -
        (2 * (4 : ℝ) ^ syrOrder p + 6 * ((syrOrder p : ℝ) - 1) * (2 : ℝ) ^ syrOrder p - 8) /
          (27 * ((2 : ℝ) ^ syrOrder p - 1) ^ 2) := by
    rw [h1]; unfold f2DefectQ; push_cast; field_simp [hden]; ring
  refine ⟨hmain, ?_⟩
  rw [hmain]; unfold f2DefectQ; push_cast; field_simp [hden]; ring

private theorem nat_six_mul_lt_two_pow {L : ℕ} (hL : 5 ≤ L) : 6 * L < 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

private theorem nat_eighteen_add_le_ten_two_pow {L : ℕ} (hL : 3 ≤ L) : 18 * L + 14 ≤ 10 * 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ]; omega

/-- **Exact Bounds on the Universal Quadratic Defect `(f2DefectQ L : ℝ)`**:
1. `0 < (f2DefectQ L : ℝ)` and `(f2DefectQ L : ℝ) ≤ 16 / 9` for EVERY `L ≥ 2` (`f2DefectQ 2 = 16 / 9`),
2. `(f2DefectQ L : ℝ) < 1` for EVERY `L ≥ 5`, and specifically `f2DefectQ 10 < 1` (`p = 11`). -/
theorem f2Defect_bounds :
    (∀ L : ℕ, 2 ≤ L → 0 < (f2DefectQ L : ℝ) ∧ (f2DefectQ L : ℝ) ≤ 16 / 9) ∧
    (∀ L : ℕ, 5 ≤ L → (f2DefectQ L : ℝ) < 1) ∧
    f2DefectQ 10 < 1 := by
  have hb2 : ∀ L : ℕ, 2 ≤ L → 0 < (f2DefectQ L : ℝ) ∧ (f2DefectQ L : ℝ) ≤ 16 / 9 := by
    intro L hL2
    rcases eq_or_lt_of_le hL2 with rfl | hL3
    · unfold f2DefectQ; norm_num
    · have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
        exact_mod_cast (Nat.one_lt_pow (by omega : L ≠ 0) (by decide) : 1 < 2 ^ L)
      have h2L_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast (show 2 ^ 2 ≤ 2 ^ L from Nat.pow_le_pow_right (by decide) (by omega))
      have hden_pos : 0 < 3 * ((2 : ℝ) ^ L - 1) ^ 2 := by positivity
      have h4L : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
      have hL_ge2 : (2 : ℝ) ≤ L := by exact_mod_cast (by omega : 2 ≤ L)
      have hnum_pos : 0 < 2 * (4 : ℝ) ^ L + 6 * ((L : ℝ) - 1) * (2 : ℝ) ^ L - 8 := by
        nlinarith [h4L, h2L_ge4, hL_ge2]
      have hpos : 0 < (f2DefectQ L : ℝ) := by
        unfold f2DefectQ; push_cast
        exact div_pos hnum_pos hden_pos
      have hineq : (18 * (L : ℝ) + 14) ≤ 10 * (2 : ℝ) ^ L := by
        exact_mod_cast nat_eighteen_add_le_ten_two_pow hL3
      have hnum_ub : 9 * (2 * (4 : ℝ) ^ L + 6 * ((L : ℝ) - 1) * (2 : ℝ) ^ L - 8) ≤
          16 * (3 * ((2 : ℝ) ^ L - 1) ^ 2) := by
        have hrew : 16 * (3 * ((2 : ℝ) ^ L - 1) ^ 2) -
            9 * (2 * (4 : ℝ) ^ L + 6 * ((L : ℝ) - 1) * (2 : ℝ) ^ L - 8) =
            3 * ((2 : ℝ) ^ L * (10 * (2 : ℝ) ^ L - (18 * (L : ℝ) + 14)) + 40) := by
          rw [h4L]; ring
        nlinarith [h2L_ge4]
      have hub : (f2DefectQ L : ℝ) ≤ 16 / 9 := by
        unfold f2DefectQ; push_cast
        rw [div_le_iff₀ hden_pos]
        linarith
      exact ⟨hpos, hub⟩
  have hb5 : ∀ L : ℕ, 5 ≤ L → (f2DefectQ L : ℝ) < 1 := by
    intro L hL5
    have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.one_lt_pow (by omega : L ≠ 0) (by decide) : 1 < 2 ^ L)
    have hden_pos : 0 < 3 * ((2 : ℝ) ^ L - 1) ^ 2 := by positivity
    have h4L : (4 : ℝ) ^ L = ((2 : ℝ) ^ L) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
    have h6L : 6 * (L : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast nat_six_mul_lt_two_pow hL5
    have hgap : 3 * ((2 : ℝ) ^ L - 1) ^ 2 -
        (2 * (4 : ℝ) ^ L + 6 * ((L : ℝ) - 1) * (2 : ℝ) ^ L - 8) =
        (2 : ℝ) ^ L * ((2 : ℝ) ^ L - 6 * (L : ℝ)) + 11 := by
      rw [h4L]; ring
    have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    unfold f2DefectQ; push_cast
    rw [div_lt_one hden_pos]
    nlinarith
  exact ⟨hb2, hb5, by unfold f2DefectQ; norm_num⟩

private theorem syrOrder_five_seven : syrOrder 5 = 4 ∧ syrOrder 7 = 3 := by
  have h5 : syrOrder 5 = 4 := by
    change orderOf (2 : ZMod 5) = 4
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  have h7 : syrOrder 7 = 3 := by
    change orderOf (2 : ZMod 7) = 3
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  exact ⟨h5, h7⟩

private theorem syrOrder_ge5_of_prime_ge11 {p : ℕ} [Fact p.Prime] (hp11 : 11 ≤ p) : 5 ≤ syrOrder p := by
  have hp5 : 5 ≤ p := by omega
  have hpos := syrOrder_pos_of_prime hp5
  by_contra hlt
  have hle : syrOrder p ≤ 4 := by omega
  have h2L : (2 : ZMod p) ^ syrOrder p = 1 := pow_orderOf_eq_one _
  have hpow_nat : (((2 ^ syrOrder p : ℕ) : ZMod p)) = ((1 : ℕ) : ZMod p) := by simpa using h2L
  have hp1 : 1 < p := by omega
  have hval := congrArg ZMod.val hpow_nat
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hp1] at hval
  have hq := Nat.div_add_mod (2 ^ syrOrder p) p
  rw [hval] at hq
  have hge : 1 ≤ 2 ^ syrOrder p := Nat.one_le_two_pow
  have hdvd : p ∣ 2 ^ syrOrder p - 1 := ⟨2 ^ syrOrder p / p, by omega⟩
  interval_cases hL : syrOrder p
  · norm_num at hdvd; omega
  · norm_num at hdvd
    have := Nat.le_of_dvd (show 0 < 3 by decide) hdvd; omega
  · norm_num at hdvd
    have := Nat.le_of_dvd (show 0 < 7 by decide) hdvd; omega
  · norm_num at hdvd
    rcases (Fact.out : p.Prime).dvd_mul.mp (show p ∣ 3 * 5 by simpa using hdvd) with h3 | h5
    · have := Nat.le_of_dvd (show 0 < 3 by decide) h3; omega
    · have := Nat.le_of_dvd (show 0 < 5 by decide) h5; omega

/-- **Complete Universal `k_min(p) = 2` Classification Across ALL Primes `p ≥ 5`**:
1. `p = 5`: `Tr(C_5^{2T} C_5^2) = 892 / 2025 < 1` (`k_min(5) = 2`).
2. `p = 7`: `Tr(C_7^{2T} C_7^2) = 46 / 49 < 1` (`k_min(7) = 2`).
3. **EVERY prime `p ≥ 11`**: `1 < Tr(C_p^{2T} C_p^2)` unconditionally (`k_min(p) ≥ 3` for ALL `p ≥ 11`).
4. `Tr(C_p^{2T} C_p^2) < 1 ↔ p = 5 ∨ p = 7`. -/
theorem syr_k2_contraction_classification :
    let tr5 := (gramMat (syrCenteredR 5 3 (syrOrder 5) ^ 2)).trace
    let tr7 := (gramMat (syrCenteredR 7 3 (syrOrder 7) ^ 2)).trace
    (tr5 = 892 / 2025 ∧ tr5 < 1) ∧
    (tr7 = 46 / 49 ∧ tr7 < 1) ∧
    (∀ (p : ℕ) [Fact p.Prime], 11 ≤ p → 1 < (gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      ((gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace < 1 ↔ p = 5 ∨ p = 7)) := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h5_eq : (gramMat (syrCenteredR 5 3 (syrOrder 5) ^ 2)).trace = 892 / 2025 := by
    have ht := (@universal_prime_quadratic_frobenius_trace 5 hp5 (by decide)).1
    rw [ht, syrOrder_five_seven.1]
    norm_num
  have h7_eq : (gramMat (syrCenteredR 7 3 (syrOrder 7) ^ 2)).trace = 46 / 49 := by
    have ht := (@universal_prime_quadratic_frobenius_trace 7 hp7 (by decide)).1
    rw [ht, syrOrder_five_seven.2]
    norm_num
  have hge11 : ∀ (p : ℕ) [Fact p.Prime], 11 ≤ p →
      1 < (gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace := by
    intro p _ hp11
    have hp5' : 5 ≤ p := by omega
    have hL5 : 5 ≤ syrOrder p := syrOrder_ge5_of_prime_ge11 hp11
    have htr := (@universal_prime_quadratic_frobenius_trace p _ hp5').2
    have hF2 : (f2DefectQ (syrOrder p) : ℝ) < 1 := f2Defect_bounds.2.1 (syrOrder p) hL5
    have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ syrOrder p := by
      exact_mod_cast (Nat.one_lt_pow (by omega : syrOrder p ≠ 0) (by decide) : 1 < 2 ^ syrOrder p)
    have hden_pos : 0 < (2 : ℝ) ^ syrOrder p - 1 := sub_pos.mpr h2L_gt1
    have hR_gt1 : 1 < ((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1) := by
      rw [one_lt_div hden_pos]; linarith
    have hp_ge11 : (11 : ℝ) ≤ p := by exact_mod_cast hp11
    have hsq : 1 < (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) ^ 2 := by
      nlinarith
    have hpR : (10 : ℝ) < ((p : ℝ) - 1) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) ^ 2 := by
      nlinarith
    linarith
  refine ⟨⟨h5_eq, by rw [h5_eq]; norm_num⟩, ⟨h7_eq, by rw [h7_eq]; norm_num⟩, hge11, ?_⟩
  intro p hpP hp5'
  constructor
  · intro hlt
    by_contra hnot
    have hp_prime : p.Prime := Fact.out
    have hp11 : 11 ≤ p := by
      have hp7_or : p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ 11 ≤ p := by omega
      rcases hp7_or with rfl | rfl | rfl | rfl | rfl | rfl | h11
      · exact (hnot (Or.inl rfl)).elim
      · exact absurd hp_prime (by decide)
      · exact (hnot (Or.inr rfl)).elim
      · exact absurd hp_prime (by decide)
      · exact absurd hp_prime (by decide)
      · exact absurd hp_prime (by decide)
      · exact h11
    linarith [@hge11 p hpP hp11]
  · rintro (rfl | rfl)
    · rw [h5_eq]; norm_num
    · rw [h7_eq]; norm_num

end UniversalQuadraticFrobeniusTrace


/-!
## §2. Exact `k = 3` Coset-Breaking Contrast (`L = 11`: `p = 23` vs `p = 89`, `[GY1]`)
-/

section CosetBreakingK3

private def syrEntryLoop (p inv2 target cur w : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 =>
      let cur' := (cur * inv2) % p
      (if cur' == target then w else 0) + syrEntryLoop p inv2 target cur' (w / 2) rem

private def syrEntryNat (p L inv2 x y : ℕ) : ℕ :=
  syrEntryLoop p inv2 y ((3 * x + 1) % p) (2 ^ (L - 1)) L

private def syrSparseLoop (p inv2 cur w : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | rem + 1 =>
      let cur' := (cur * inv2) % p
      (cur', w) :: syrSparseLoop p inv2 cur' (w / 2) rem

private def syrSparseList (p L inv2 x : ℕ) : List (ℕ × ℕ) :=
  let c0 := (3 * x + 1) % p
  if c0 == 0 then [(0, 2 ^ L - 1)]
  else syrSparseLoop p inv2 c0 (2 ^ (L - 1)) L

private def sumSparseCol : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | j, (k, w) :: ts => (if k == j then w else 0) + sumSparseCol j ts

private def syrChunkFromSparse (c0 len : ℕ) (sp : List (ℕ × ℕ)) : List ℕ :=
  (List.range len).map fun u => sumSparseCol (c0 + u) sp

private def addScaled15 : ℕ → List ℕ → List ℕ → List ℕ
  | w, a :: as, b :: bs => (w * a + b) :: addScaled15 w as bs
  | _, _, b => b

private def mulChunk15 (rowOf : ℕ → List ℕ) (terms : List (ℕ × ℕ)) (acc : List ℕ) : List ℕ :=
  match terms with
  | [] => acc
  | (j, w) :: ts => mulChunk15 rowOf ts (addScaled15 w (rowOf j) acc)

private def eqVecNat : List ℕ → List ℕ → Bool
  | a :: as, b :: bs => (a == b) && eqVecNat as bs
  | [], [] => true
  | _, _ => false

private def sqRowNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * x + sqRowNat xs

private def allTree10 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, b, p => p b
  | d + 1, b, p => allTree10 d b p && allTree10 d (b + 2 ^ d) p

private def treeSum : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, b, f => f b
  | d + 1, b, f => treeSum d b f + treeSum d (b + 2 ^ d) f

private theorem allTree10_eq (d b : ℕ) (p : ℕ → Bool) :
    allTree10 d b p = true ↔ ∀ i : ℕ, i < 2 ^ d → p (b + i) = true := by
  induction d generalizing b with
  | zero =>
      simp only [allTree10, pow_zero, Nat.lt_one_iff]
      exact ⟨fun h i hi => by subst hi; simpa using h, fun h => by simpa using h 0 rfl⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [allTree10]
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

private theorem treeSum_eq (d b : ℕ) (f : ℕ → ℕ) :
    treeSum d b f = ∑ i ∈ Finset.range (2 ^ d), f (b + i) := by
  induction d generalizing b with
  | zero => simp [treeSum]
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [treeSum]
      rw [ih b, ih (b + 2 ^ d), hpow, Finset.sum_range_add]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc])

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
      rw [hsplit, Finset.sum_insert (by simp)]
      dsimp only [syrEntryLoop]
      have hcur' : (((cur₀ % p * inv2) % p : ℕ) : ZMod p) = z₀ * (2 : ZMod p)⁻¹ := by
        push_cast [ZMod.natCast_mod]; rw [hcur, hinv2]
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
          simp only [hb, hc, ↓reduceIte]
        · have hb : ((cur₀ % p * inv2) % p == target₀ % p) = false :=
            Bool.eq_false_iff.mpr fun h => hc (ht_eq.mp h)
          simp only [hb, Bool.false_eq_true, hc, ↓reduceIte, Nat.cast_zero]
      cases k with
      | zero =>
          simp only [syrEntryLoop, add_zero]
          have hIccEmpty : Finset.Icc 2 1 = ∅ := by decide
          rw [hIccEmpty, Finset.sum_empty, add_zero]
          exact hterm1
      | succ k' =>
          have hdiv2 : 2 ^ (k' + 1 + 1 - 1) / 2 = 2 ^ (k' + 1 - 1) := by
            rw [show k' + 1 + 1 - 1 = (k' + 1 - 1) + 1 by omega, pow_succ]; omega
          have hrec := ih (z₀ * (2 : ZMod p)⁻¹) ((cur₀ % p * inv2) % p) hcur' (by omega)
          have htail :
              ∑ v ∈ Finset.Icc 2 (k' + 2),
                (if z₀ * (2 : ZMod p)⁻¹ ^ v = (target₀ : ZMod p) then
                  ((2 ^ (k' + 2 - v) : ℕ) : ℝ) else 0) =
              ∑ v ∈ Finset.Icc 1 (k' + 1),
                (if (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ v = (target₀ : ZMod p) then
                  ((2 ^ (k' + 1 - v) : ℕ) : ℝ) else 0) := by
            refine Finset.sum_bij (fun v _ => v - 1) ?_ ?_ ?_ ?_
            · intro v hv; simp only [Finset.mem_Icc] at hv ⊢; omega
            · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Icc] at hv₁ hv₂; omega
            · intro v hv; simp only [Finset.mem_Icc] at hv
              exact ⟨v + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
            · intro v hv
              simp only [Finset.mem_Icc] at hv
              have hpowv : z₀ * (2 : ZMod p)⁻¹ ^ v = (z₀ * (2 : ZMod p)⁻¹) * (2 : ZMod p)⁻¹ ^ (v - 1) := by
                conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
                ring
              rw [hpowv, show k' + 2 - v = k' + 1 - (v - 1) by omega]
          rw [Nat.cast_add, hterm1, hdiv2]
          have hmod_idem : ((cur₀ % p * inv2) % p) % p = (cur₀ % p * inv2) % p := Nat.mod_mod _ _
          rw [hmod_idem] at hrec
          rw [hrec, ← htail, show k' + 1 + 1 = k' + 2 by omega]

private theorem syrSparseLoop_sum {p inv2 cur w : ℕ} (k target : ℕ) :
    sumSparseCol target (syrSparseLoop p inv2 cur w k) =
      syrEntryLoop p inv2 target cur w k := by
  induction k generalizing cur w with
  | zero => rfl
  | succ k ih =>
      dsimp only [syrSparseLoop, sumSparseCol, syrEntryLoop]
      rw [ih]

private theorem syrSparseList_sum {p L inv2 : ℕ} [Fact p.Prime] (_hp : 1 < p) (hL : 0 < L)
    (_hc2 : Nat.Coprime 2 p) (hinv2 : (2 : ZMod p)⁻¹ = (inv2 : ZMod p))
    (x y : ℕ) (hy : y < p) :
    (sumSparseCol y (syrSparseList p L inv2 x) : ℝ) =
      syrModMatR p 3 L (x : ZMod p) (y : ZMod p) * ((2 ^ L - 1 : ℕ) : ℝ) := by
  have hy_mod : y % p = y := Nat.mod_eq_of_lt hy
  have h2L : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by decide)
  have hden0 : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt h2L).ne'
  dsimp only [syrSparseList]
  by_cases hc0 : (3 * x + 1) % p = 0
  · have hb : ((3 * x + 1) % p == 0) = true := beq_iff_eq.mpr hc0
    have hz_eq : ((3 : ℕ) : ZMod p) * (x : ZMod p) + 1 = 0 := by
      have h1 : (((3 * x + 1) % p : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) :=
        congrArg (fun n : ℕ => (n : ZMod p)) hc0
      simpa [ZMod.natCast_mod] using h1
    simp only [hb, ↓reduceIte, sumSparseCol, add_zero]
    unfold syrModMatR
    simp only [Matrix.of_apply, hz_eq, zero_mul]
    by_cases hy0 : y = 0
    · subst hy0
      have hgeom : ∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) = ((2 ^ L - 1 : ℕ) : ℝ) := by
        have hbij : ∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ) = ∑ k ∈ Finset.range L, (2 : ℝ) ^ k := by
          refine Finset.sum_bij (fun v _ => L - v) ?_ ?_ ?_ ?_
          · intro v hv; simp only [Finset.mem_Icc] at hv; exact Finset.mem_range.mpr (by omega)
          · intro v₁ hv₁ v₂ hv₂ h; simp only [Finset.mem_Icc] at hv₁ hv₂; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨L - k, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro v _; push_cast; rfl
        rw [hbij, sum_range_two_pow, Nat.cast_sub (Nat.one_le_two_pow)]
        push_cast; rfl
      simp only [beq_self_eq_true, ↓reduceIte, Nat.cast_zero]
      rw [← Finset.sum_div, hgeom, div_mul_cancel₀ _ hden0]
    · have hyz : (y : ZMod p) ≠ 0 := by
        intro hz
        have hv := congrArg ZMod.val hz
        rw [ZMod.val_natCast, hy_mod, ZMod.val_zero] at hv
        exact hy0 hv
      have hbeq : ((0 : ℕ) == y) = false := beq_false_of_ne (Ne.symm hy0)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, eq_comm, hyz,
        Finset.sum_const_zero, zero_mul]
  · have hb : ((3 * x + 1) % p == 0) = false := beq_false_of_ne hc0
    simp only [hb, Bool.false_eq_true, ↓reduceIte, syrSparseLoop_sum]
    have hloop := syrEntryLoop_eq (p := p) inv2 hinv2 (((3 : ℕ) : ZMod p) * (x : ZMod p) + 1)
      (3 * x + 1) y L (by push_cast; rfl) hL
    rw [hy_mod] at hloop
    rw [hloop]
    unfold syrModMatR
    simp only [Matrix.of_apply]
    have hdiv :
        (∑ v ∈ Finset.Icc 1 L,
          if (((3 : ℕ) : ZMod p) * (x : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y : ZMod p) then
            ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
        (∑ v ∈ Finset.Icc 1 L,
          if (((3 : ℕ) : ZMod p) * (x : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y : ZMod p) then
            ((2 ^ (L - v) : ℕ) : ℝ) else 0) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
    rw [hdiv]
    field_simp [hden0]

private theorem eqVecNat_spec {a b : List ℕ} (h : eqVecNat a b = true) :
    a.length = b.length ∧ ∀ u : ℕ, a.getD u 0 = b.getD u 0 := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => exact ⟨rfl, fun _ => rfl⟩
      | cons _ _ => simp [eqVecNat] at h
  | cons a₀ as ih =>
      cases b with
      | nil => simp [eqVecNat] at h
      | cons b₀ bs =>
          dsimp only [eqVecNat] at h
          rw [Bool.and_eq_true, beq_iff_eq] at h
          have tail := ih h.2
          refine ⟨by simp [tail.1], fun u => ?_⟩
          cases u with
          | zero => simp [h.1]
          | succ u' => simpa using tail.2 u'

private theorem addScaled15_getD (w : ℕ) (a b : List ℕ) (hlen : b.length ≤ a.length) (u : ℕ)
    (hu : u < b.length) :
    (addScaled15 w a b).getD u 0 = w * a.getD u 0 + b.getD u 0 ∧
      (addScaled15 w a b).length = b.length := by
  induction a generalizing b u with
  | nil =>
      cases b with
      | nil => simp at hu
      | cons _ _ => simp at hlen
  | cons a₀ as ih =>
      cases b with
      | nil => simp at hu
      | cons b₀ bs =>
          simp only [List.length_cons] at hlen hu
          dsimp only [addScaled15]
          cases bs with
          | nil =>
              simp at hu
              subst hu
              cases as <;> simp [addScaled15]
          | cons b₁ bs' =>
              have ih_len : ∀ u' < (b₁ :: bs').length,
                  (addScaled15 w as (b₁ :: bs')).getD u' 0 = w * as.getD u' 0 + (b₁ :: bs').getD u' 0 ∧
                    (addScaled15 w as (b₁ :: bs')).length = (b₁ :: bs').length :=
                fun u' hu' => ih (b₁ :: bs') (by simp at hlen ⊢; omega) u' hu'
              have hlen_tail := (ih_len 0 (by simp)).2
              refine ⟨?_, by simp [hlen_tail]⟩
              cases u with
              | zero => simp
              | succ u' => simpa using (ih_len u' (by simp at hu ⊢; omega)).1

private theorem mulChunk15_getD (rowOf : ℕ → List ℕ) (terms : List (ℕ × ℕ)) (acc : List ℕ)
    (hrows : ∀ kw ∈ terms, acc.length ≤ (rowOf kw.1).length) (u : ℕ) (hu : u < acc.length) :
    (mulChunk15 rowOf terms acc).getD u 0 =
      acc.getD u 0 + (terms.map fun kw => kw.2 * (rowOf kw.1).getD u 0).sum ∧
    (mulChunk15 rowOf terms acc).length = acc.length := by
  induction terms generalizing acc with
  | nil => simp [mulChunk15]
  | cons kw ts ih =>
      rcases kw with ⟨j, w⟩
      dsimp only [mulChunk15]
      have hj : acc.length ≤ (rowOf j).length := hrows (j, w) (by simp)
      have hts : ∀ kw' ∈ ts, acc.length ≤ (rowOf kw'.1).length := fun kw' h => hrows kw' (by simp [h])
      have had := addScaled15_getD w (rowOf j) acc hj u hu
      have ih_rec := ih (addScaled15 w (rowOf j) acc) (fun kw' h => by rw [had.2]; exact hts kw' h)
        (by rw [had.2]; exact hu)
      refine ⟨?_, ih_rec.2.trans had.2⟩
      rw [ih_rec.1, had.1]
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem syrChunkFromSparse_spec (c0 len : ℕ) (sp : List (ℕ × ℕ)) :
    (syrChunkFromSparse c0 len sp).length = len ∧
      ∀ u < len, (syrChunkFromSparse c0 len sp).getD u 0 = sumSparseCol (c0 + u) sp := by
  refine ⟨by simp [syrChunkFromSparse], fun u hu => ?_⟩
  unfold syrChunkFromSparse
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hu]
  rfl

private theorem sqRowNat_eq_sum {len : ℕ} {l : List ℕ} (hl : l.length = len) :
    sqRowNat l = ∑ u ∈ Finset.range len, (l.getD u 0) ^ 2 := by
  induction len generalizing l with
  | zero =>
      have hl0 : l = [] := List.length_eq_zero_iff.mp hl
      subst hl0; simp [sqRowNat]
  | succ len ih =>
      cases l with
      | nil => simp at hl
      | cons x xs =>
          simp only [List.length_cons, Nat.succ.injEq] at hl
          rw [Finset.sum_range_succ']
          dsimp only [sqRowNat]
          rw [ih hl]
          have hshift :
              ∑ u ∈ Finset.range len, ((x :: xs).getD (u + 1) 0) ^ 2 =
                ∑ u ∈ Finset.range len, (xs.getD u 0) ^ 2 :=
            Finset.sum_congr rfl fun u _ => rfl
          rw [hshift, sq]
          simp [add_comm]

private theorem sumSparseCol_eq_sum {p : ℕ} (sp : List (ℕ × ℕ)) (hsp : ∀ kw ∈ sp, kw.1 < p)
    (g : ℕ → ℕ) :
    (∑ m ∈ Finset.range p, sumSparseCol m sp * g m) = (sp.map fun kw => kw.2 * g kw.1).sum := by
  induction sp with
  | nil => simp [sumSparseCol]
  | cons kw ts ih =>
      rcases kw with ⟨k, w⟩
      have hk : k < p := hsp (k, w) (by simp)
      have hts := ih fun x hx => hsp x (by simp [hx])
      simp only [sumSparseCol, add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons, ← hts]
      congr 1
      have hterm : (∑ m ∈ Finset.range p, (if k == m then w else 0) * g m) =
          ∑ m ∈ Finset.range p, if m = k then w * g m else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hmk : m = k
        · subst hmk; simp
        · have hb : (k == m) = false := beq_false_of_ne (Ne.symm hmk)
          simp [hmk, hb]
      rw [hterm, Finset.sum_ite_eq' (Finset.range p) k]
      simp [hk]


private theorem syrSparseLoop_lt {p inv2 cur w k : ℕ} (hp : 0 < p) :
    ∀ kw ∈ syrSparseLoop p inv2 cur w k, kw.1 < p := by
  induction k generalizing cur w with
  | zero => simp [syrSparseLoop]
  | succ k ih =>
      intro kw hkw
      dsimp only [syrSparseLoop] at hkw
      rcases List.mem_cons.mp hkw with rfl | htail
      · exact Nat.mod_lt _ hp
      · exact ih _ htail

private theorem syrSparseList_lt {p L inv2 x : ℕ} (hp : 0 < p) :
    ∀ kw ∈ syrSparseList p L inv2 x, kw.1 < p := by
  intro kw hkw
  dsimp only [syrSparseList] at hkw
  by_cases hc : (3 * x + 1) % p = 0
  · have hb : ((3 * x + 1) % p == 0) = true := beq_iff_eq.mpr hc
    simp only [hb, ↓reduceIte, List.mem_singleton] at hkw
    subst hkw; exact hp
  · have hb : ((3 * x + 1) % p == 0) = false := beq_false_of_ne hc
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hkw
    exact syrSparseLoop_lt hp kw hkw

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun := fun x => (x.val : ZMod p)
  invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
  left_inv := fun x => Fin.ext (ZMod.val_cast_of_lt x.isLt)
  right_inv := fun z => ZMod.natCast_zmod_val z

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

private theorem syrOrder_89_chk : checkSyrOrder 89 11 = true := rfl

/-- Exact multiplicative orders on the `L = 11` coset-breaking pair:
`syrOrder 23 = 11` and `syrOrder 89 = 11`. -/
theorem syrOrder_23_89 : syrOrder 23 = 11 ∧ syrOrder 89 = 11 :=
  ⟨syrOrder_19_23_29.2.1, syrOrder_eq_of_check (by decide) (by decide) syrOrder_89_chk⟩

/-- **Identical Quadratic (`k = 2`) Defect Across Both `L = 11` Primes (`p = 23` and `p = 89`, `[GY1]`)**:
`F_2(23) = F_2(89) = 2837160 / 4190209` identically (`k = 2` is blind to `3 ∈ ⟨2⟩` vs `3 ∉ ⟨2⟩`). -/
theorem f2_same_for_23_89 :
    let R23 : ℝ := ((2 : ℝ) ^ syrOrder 23 + 1) / ((2 : ℝ) ^ syrOrder 23 - 1)
    let R89 : ℝ := ((2 : ℝ) ^ syrOrder 89 + 1) / ((2 : ℝ) ^ syrOrder 89 - 1)
    let F2_23 : ℝ := (23 - 1 : ℝ) * R23 ^ 2 - 9 * (gramMat (syrCenteredR 23 3 (syrOrder 23) ^ 2)).trace
    let F2_89 : ℝ := (89 - 1 : ℝ) * R89 ^ 2 - 9 * (gramMat (syrCenteredR 89 3 (syrOrder 89) ^ 2)).trace
    F2_23 = 2837160 / 4190209 ∧ F2_89 = 2837160 / 4190209 ∧ F2_23 = F2_89 := by
  have hp23 : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hp89 : Fact (Nat.Prime 89) := ⟨by decide⟩
  have h23 := (@universal_prime_quadratic_frobenius_trace 23 hp23 (by decide)).2
  have h89 := (@universal_prime_quadratic_frobenius_trace 89 hp89 (by decide)).2
  rw [syrOrder_23_89.1] at h23
  rw [syrOrder_23_89.2] at h89
  have hf11 : (f2DefectQ 11 : ℝ) = 2837160 / 4190209 := by
    unfold f2DefectQ; norm_num
  have e23 : (23 - 1 : ℝ) * (((2 : ℝ) ^ syrOrder 23 + 1) / ((2 : ℝ) ^ syrOrder 23 - 1)) ^ 2 -
      9 * (gramMat (syrCenteredR 23 3 (syrOrder 23) ^ 2)).trace = 2837160 / 4190209 := by
    rw [syrOrder_23_89.1]; exact h23.trans hf11
  have e89 : (89 - 1 : ℝ) * (((2 : ℝ) ^ syrOrder 89 + 1) / ((2 : ℝ) ^ syrOrder 89 - 1)) ^ 2 -
      9 * (gramMat (syrCenteredR 89 3 (syrOrder 89) ^ 2)).trace = 2837160 / 4190209 := by
    rw [syrOrder_23_89.2]; exact h89.trans hf11
  exact ⟨e23, e89, e23.trans e89.symm⟩

private def sp89_0 : List (ℕ × ℕ) := [(45, 1024), (67, 512), (78, 256), (39, 128), (64, 64), (32, 32), (16, 16), (8, 8), (4, 4), (2, 2), (1, 1)]
private def sp89_1 : List (ℕ × ℕ) := [(2, 1024), (1, 512), (45, 256), (67, 128), (78, 64), (39, 32), (64, 16), (32, 8), (16, 4), (8, 2), (4, 1)]
private def sp89_2 : List (ℕ × ℕ) := [(48, 1024), (24, 512), (12, 256), (6, 128), (3, 64), (46, 32), (23, 16), (56, 8), (28, 4), (14, 2), (7, 1)]
private def sp89_3 : List (ℕ × ℕ) := [(5, 1024), (47, 512), (68, 256), (34, 128), (17, 64), (53, 32), (71, 16), (80, 8), (40, 4), (20, 2), (10, 1)]
private def sp89_4 : List (ℕ × ℕ) := [(51, 1024), (70, 512), (35, 256), (62, 128), (31, 64), (60, 32), (30, 16), (15, 8), (52, 4), (26, 2), (13, 1)]
private def sp89_5 : List (ℕ × ℕ) := [(8, 1024), (4, 512), (2, 256), (1, 128), (45, 64), (67, 32), (78, 16), (39, 8), (64, 4), (32, 2), (16, 1)]
private def sp89_6 : List (ℕ × ℕ) := [(54, 1024), (27, 512), (58, 256), (29, 128), (59, 64), (74, 32), (37, 16), (63, 8), (76, 4), (38, 2), (19, 1)]
private def sp89_7 : List (ℕ × ℕ) := [(11, 1024), (50, 512), (25, 256), (57, 128), (73, 64), (81, 32), (85, 16), (87, 8), (88, 4), (44, 2), (22, 1)]
private def sp89_8 : List (ℕ × ℕ) := [(57, 1024), (73, 512), (81, 256), (85, 128), (87, 64), (88, 32), (44, 16), (22, 8), (11, 4), (50, 2), (25, 1)]
private def sp89_9 : List (ℕ × ℕ) := [(14, 1024), (7, 512), (48, 256), (24, 128), (12, 64), (6, 32), (3, 16), (46, 8), (23, 4), (56, 2), (28, 1)]
private def sp89_10 : List (ℕ × ℕ) := [(60, 1024), (30, 512), (15, 256), (52, 128), (26, 64), (13, 32), (51, 16), (70, 8), (35, 4), (62, 2), (31, 1)]
private def sp89_11 : List (ℕ × ℕ) := [(17, 1024), (53, 512), (71, 256), (80, 128), (40, 64), (20, 32), (10, 16), (5, 8), (47, 4), (68, 2), (34, 1)]
private def sp89_12 : List (ℕ × ℕ) := [(63, 1024), (76, 512), (38, 256), (19, 128), (54, 64), (27, 32), (58, 16), (29, 8), (59, 4), (74, 2), (37, 1)]
private def sp89_13 : List (ℕ × ℕ) := [(20, 1024), (10, 512), (5, 256), (47, 128), (68, 64), (34, 32), (17, 16), (53, 8), (71, 4), (80, 2), (40, 1)]
private def sp89_14 : List (ℕ × ℕ) := [(66, 1024), (33, 512), (61, 256), (75, 128), (82, 64), (41, 32), (65, 16), (77, 8), (83, 4), (86, 2), (43, 1)]
private def sp89_15 : List (ℕ × ℕ) := [(23, 1024), (56, 512), (28, 256), (14, 128), (7, 64), (48, 32), (24, 16), (12, 8), (6, 4), (3, 2), (46, 1)]
private def sp89_16 : List (ℕ × ℕ) := [(69, 1024), (79, 512), (84, 256), (42, 128), (21, 64), (55, 32), (72, 16), (36, 8), (18, 4), (9, 2), (49, 1)]
private def sp89_17 : List (ℕ × ℕ) := [(26, 1024), (13, 512), (51, 256), (70, 128), (35, 64), (62, 32), (31, 16), (60, 8), (30, 4), (15, 2), (52, 1)]
private def sp89_18 : List (ℕ × ℕ) := [(72, 1024), (36, 512), (18, 256), (9, 128), (49, 64), (69, 32), (79, 16), (84, 8), (42, 4), (21, 2), (55, 1)]
private def sp89_19 : List (ℕ × ℕ) := [(29, 1024), (59, 512), (74, 256), (37, 128), (63, 64), (76, 32), (38, 16), (19, 8), (54, 4), (27, 2), (58, 1)]
private def sp89_20 : List (ℕ × ℕ) := [(75, 1024), (82, 512), (41, 256), (65, 128), (77, 64), (83, 32), (86, 16), (43, 8), (66, 4), (33, 2), (61, 1)]
private def sp89_21 : List (ℕ × ℕ) := [(32, 1024), (16, 512), (8, 256), (4, 128), (2, 64), (1, 32), (45, 16), (67, 8), (78, 4), (39, 2), (64, 1)]
private def sp89_22 : List (ℕ × ℕ) := [(78, 1024), (39, 512), (64, 256), (32, 128), (16, 64), (8, 32), (4, 16), (2, 8), (1, 4), (45, 2), (67, 1)]
private def sp89_23 : List (ℕ × ℕ) := [(35, 1024), (62, 512), (31, 256), (60, 128), (30, 64), (15, 32), (52, 16), (26, 8), (13, 4), (51, 2), (70, 1)]
private def sp89_24 : List (ℕ × ℕ) := [(81, 1024), (85, 512), (87, 256), (88, 128), (44, 64), (22, 32), (11, 16), (50, 8), (25, 4), (57, 2), (73, 1)]
private def sp89_25 : List (ℕ × ℕ) := [(38, 1024), (19, 512), (54, 256), (27, 128), (58, 64), (29, 32), (59, 16), (74, 8), (37, 4), (63, 2), (76, 1)]
private def sp89_26 : List (ℕ × ℕ) := [(84, 1024), (42, 512), (21, 256), (55, 128), (72, 64), (36, 32), (18, 16), (9, 8), (49, 4), (69, 2), (79, 1)]
private def sp89_27 : List (ℕ × ℕ) := [(41, 1024), (65, 512), (77, 256), (83, 128), (86, 64), (43, 32), (66, 16), (33, 8), (61, 4), (75, 2), (82, 1)]
private def sp89_28 : List (ℕ × ℕ) := [(87, 1024), (88, 512), (44, 256), (22, 128), (11, 64), (50, 32), (25, 16), (57, 8), (73, 4), (81, 2), (85, 1)]
private def sp89_29 : List (ℕ × ℕ) := [(44, 1024), (22, 512), (11, 256), (50, 128), (25, 64), (57, 32), (73, 16), (81, 8), (85, 4), (87, 2), (88, 1)]
private def sp89_30 : List (ℕ × ℕ) := [(1, 1024), (45, 512), (67, 256), (78, 128), (39, 64), (64, 32), (32, 16), (16, 8), (8, 4), (4, 2), (2, 1)]
private def sp89_31 : List (ℕ × ℕ) := [(47, 1024), (68, 512), (34, 256), (17, 128), (53, 64), (71, 32), (80, 16), (40, 8), (20, 4), (10, 2), (5, 1)]
private def sp89_32 : List (ℕ × ℕ) := [(4, 1024), (2, 512), (1, 256), (45, 128), (67, 64), (78, 32), (39, 16), (64, 8), (32, 4), (16, 2), (8, 1)]
private def sp89_33 : List (ℕ × ℕ) := [(50, 1024), (25, 512), (57, 256), (73, 128), (81, 64), (85, 32), (87, 16), (88, 8), (44, 4), (22, 2), (11, 1)]
private def sp89_34 : List (ℕ × ℕ) := [(7, 1024), (48, 512), (24, 256), (12, 128), (6, 64), (3, 32), (46, 16), (23, 8), (56, 4), (28, 2), (14, 1)]
private def sp89_35 : List (ℕ × ℕ) := [(53, 1024), (71, 512), (80, 256), (40, 128), (20, 64), (10, 32), (5, 16), (47, 8), (68, 4), (34, 2), (17, 1)]
private def sp89_36 : List (ℕ × ℕ) := [(10, 1024), (5, 512), (47, 256), (68, 128), (34, 64), (17, 32), (53, 16), (71, 8), (80, 4), (40, 2), (20, 1)]
private def sp89_37 : List (ℕ × ℕ) := [(56, 1024), (28, 512), (14, 256), (7, 128), (48, 64), (24, 32), (12, 16), (6, 8), (3, 4), (46, 2), (23, 1)]
private def sp89_38 : List (ℕ × ℕ) := [(13, 1024), (51, 512), (70, 256), (35, 128), (62, 64), (31, 32), (60, 16), (30, 8), (15, 4), (52, 2), (26, 1)]
private def sp89_39 : List (ℕ × ℕ) := [(59, 1024), (74, 512), (37, 256), (63, 128), (76, 64), (38, 32), (19, 16), (54, 8), (27, 4), (58, 2), (29, 1)]
private def sp89_40 : List (ℕ × ℕ) := [(16, 1024), (8, 512), (4, 256), (2, 128), (1, 64), (45, 32), (67, 16), (78, 8), (39, 4), (64, 2), (32, 1)]
private def sp89_41 : List (ℕ × ℕ) := [(62, 1024), (31, 512), (60, 256), (30, 128), (15, 64), (52, 32), (26, 16), (13, 8), (51, 4), (70, 2), (35, 1)]
private def sp89_42 : List (ℕ × ℕ) := [(19, 1024), (54, 512), (27, 256), (58, 128), (29, 64), (59, 32), (74, 16), (37, 8), (63, 4), (76, 2), (38, 1)]
private def sp89_43 : List (ℕ × ℕ) := [(65, 1024), (77, 512), (83, 256), (86, 128), (43, 64), (66, 32), (33, 16), (61, 8), (75, 4), (82, 2), (41, 1)]
private def sp89_44 : List (ℕ × ℕ) := [(22, 1024), (11, 512), (50, 256), (25, 128), (57, 64), (73, 32), (81, 16), (85, 8), (87, 4), (88, 2), (44, 1)]
private def sp89_45 : List (ℕ × ℕ) := [(68, 1024), (34, 512), (17, 256), (53, 128), (71, 64), (80, 32), (40, 16), (20, 8), (10, 4), (5, 2), (47, 1)]
private def sp89_46 : List (ℕ × ℕ) := [(25, 1024), (57, 512), (73, 256), (81, 128), (85, 64), (87, 32), (88, 16), (44, 8), (22, 4), (11, 2), (50, 1)]
private def sp89_47 : List (ℕ × ℕ) := [(71, 1024), (80, 512), (40, 256), (20, 128), (10, 64), (5, 32), (47, 16), (68, 8), (34, 4), (17, 2), (53, 1)]
private def sp89_48 : List (ℕ × ℕ) := [(28, 1024), (14, 512), (7, 256), (48, 128), (24, 64), (12, 32), (6, 16), (3, 8), (46, 4), (23, 2), (56, 1)]
private def sp89_49 : List (ℕ × ℕ) := [(74, 1024), (37, 512), (63, 256), (76, 128), (38, 64), (19, 32), (54, 16), (27, 8), (58, 4), (29, 2), (59, 1)]
private def sp89_50 : List (ℕ × ℕ) := [(31, 1024), (60, 512), (30, 256), (15, 128), (52, 64), (26, 32), (13, 16), (51, 8), (70, 4), (35, 2), (62, 1)]
private def sp89_51 : List (ℕ × ℕ) := [(77, 1024), (83, 512), (86, 256), (43, 128), (66, 64), (33, 32), (61, 16), (75, 8), (82, 4), (41, 2), (65, 1)]
private def sp89_52 : List (ℕ × ℕ) := [(34, 1024), (17, 512), (53, 256), (71, 128), (80, 64), (40, 32), (20, 16), (10, 8), (5, 4), (47, 2), (68, 1)]
private def sp89_53 : List (ℕ × ℕ) := [(80, 1024), (40, 512), (20, 256), (10, 128), (5, 64), (47, 32), (68, 16), (34, 8), (17, 4), (53, 2), (71, 1)]
private def sp89_54 : List (ℕ × ℕ) := [(37, 1024), (63, 512), (76, 256), (38, 128), (19, 64), (54, 32), (27, 16), (58, 8), (29, 4), (59, 2), (74, 1)]
private def sp89_55 : List (ℕ × ℕ) := [(83, 1024), (86, 512), (43, 256), (66, 128), (33, 64), (61, 32), (75, 16), (82, 8), (41, 4), (65, 2), (77, 1)]
private def sp89_56 : List (ℕ × ℕ) := [(40, 1024), (20, 512), (10, 256), (5, 128), (47, 64), (68, 32), (34, 16), (17, 8), (53, 4), (71, 2), (80, 1)]
private def sp89_57 : List (ℕ × ℕ) := [(86, 1024), (43, 512), (66, 256), (33, 128), (61, 64), (75, 32), (82, 16), (41, 8), (65, 4), (77, 2), (83, 1)]
private def sp89_58 : List (ℕ × ℕ) := [(43, 1024), (66, 512), (33, 256), (61, 128), (75, 64), (82, 32), (41, 16), (65, 8), (77, 4), (83, 2), (86, 1)]
private def sp89_59 : List (ℕ × ℕ) := [(0, 2047)]
private def sp89_60 : List (ℕ × ℕ) := [(46, 1024), (23, 512), (56, 256), (28, 128), (14, 64), (7, 32), (48, 16), (24, 8), (12, 4), (6, 2), (3, 1)]
private def sp89_61 : List (ℕ × ℕ) := [(3, 1024), (46, 512), (23, 256), (56, 128), (28, 64), (14, 32), (7, 16), (48, 8), (24, 4), (12, 2), (6, 1)]
private def sp89_62 : List (ℕ × ℕ) := [(49, 1024), (69, 512), (79, 256), (84, 128), (42, 64), (21, 32), (55, 16), (72, 8), (36, 4), (18, 2), (9, 1)]
private def sp89_63 : List (ℕ × ℕ) := [(6, 1024), (3, 512), (46, 256), (23, 128), (56, 64), (28, 32), (14, 16), (7, 8), (48, 4), (24, 2), (12, 1)]
private def sp89_64 : List (ℕ × ℕ) := [(52, 1024), (26, 512), (13, 256), (51, 128), (70, 64), (35, 32), (62, 16), (31, 8), (60, 4), (30, 2), (15, 1)]
private def sp89_65 : List (ℕ × ℕ) := [(9, 1024), (49, 512), (69, 256), (79, 128), (84, 64), (42, 32), (21, 16), (55, 8), (72, 4), (36, 2), (18, 1)]
private def sp89_66 : List (ℕ × ℕ) := [(55, 1024), (72, 512), (36, 256), (18, 128), (9, 64), (49, 32), (69, 16), (79, 8), (84, 4), (42, 2), (21, 1)]
private def sp89_67 : List (ℕ × ℕ) := [(12, 1024), (6, 512), (3, 256), (46, 128), (23, 64), (56, 32), (28, 16), (14, 8), (7, 4), (48, 2), (24, 1)]
private def sp89_68 : List (ℕ × ℕ) := [(58, 1024), (29, 512), (59, 256), (74, 128), (37, 64), (63, 32), (76, 16), (38, 8), (19, 4), (54, 2), (27, 1)]
private def sp89_69 : List (ℕ × ℕ) := [(15, 1024), (52, 512), (26, 256), (13, 128), (51, 64), (70, 32), (35, 16), (62, 8), (31, 4), (60, 2), (30, 1)]
private def sp89_70 : List (ℕ × ℕ) := [(61, 1024), (75, 512), (82, 256), (41, 128), (65, 64), (77, 32), (83, 16), (86, 8), (43, 4), (66, 2), (33, 1)]
private def sp89_71 : List (ℕ × ℕ) := [(18, 1024), (9, 512), (49, 256), (69, 128), (79, 64), (84, 32), (42, 16), (21, 8), (55, 4), (72, 2), (36, 1)]
private def sp89_72 : List (ℕ × ℕ) := [(64, 1024), (32, 512), (16, 256), (8, 128), (4, 64), (2, 32), (1, 16), (45, 8), (67, 4), (78, 2), (39, 1)]
private def sp89_73 : List (ℕ × ℕ) := [(21, 1024), (55, 512), (72, 256), (36, 128), (18, 64), (9, 32), (49, 16), (69, 8), (79, 4), (84, 2), (42, 1)]
private def sp89_74 : List (ℕ × ℕ) := [(67, 1024), (78, 512), (39, 256), (64, 128), (32, 64), (16, 32), (8, 16), (4, 8), (2, 4), (1, 2), (45, 1)]
private def sp89_75 : List (ℕ × ℕ) := [(24, 1024), (12, 512), (6, 256), (3, 128), (46, 64), (23, 32), (56, 16), (28, 8), (14, 4), (7, 2), (48, 1)]
private def sp89_76 : List (ℕ × ℕ) := [(70, 1024), (35, 512), (62, 256), (31, 128), (60, 64), (30, 32), (15, 16), (52, 8), (26, 4), (13, 2), (51, 1)]
private def sp89_77 : List (ℕ × ℕ) := [(27, 1024), (58, 512), (29, 256), (59, 128), (74, 64), (37, 32), (63, 16), (76, 8), (38, 4), (19, 2), (54, 1)]
private def sp89_78 : List (ℕ × ℕ) := [(73, 1024), (81, 512), (85, 256), (87, 128), (88, 64), (44, 32), (22, 16), (11, 8), (50, 4), (25, 2), (57, 1)]
private def sp89_79 : List (ℕ × ℕ) := [(30, 1024), (15, 512), (52, 256), (26, 128), (13, 64), (51, 32), (70, 16), (35, 8), (62, 4), (31, 2), (60, 1)]
private def sp89_80 : List (ℕ × ℕ) := [(76, 1024), (38, 512), (19, 256), (54, 128), (27, 64), (58, 32), (29, 16), (59, 8), (74, 4), (37, 2), (63, 1)]
private def sp89_81 : List (ℕ × ℕ) := [(33, 1024), (61, 512), (75, 256), (82, 128), (41, 64), (65, 32), (77, 16), (83, 8), (86, 4), (43, 2), (66, 1)]
private def sp89_82 : List (ℕ × ℕ) := [(79, 1024), (84, 512), (42, 256), (21, 128), (55, 64), (72, 32), (36, 16), (18, 8), (9, 4), (49, 2), (69, 1)]
private def sp89_83 : List (ℕ × ℕ) := [(36, 1024), (18, 512), (9, 256), (49, 128), (69, 64), (79, 32), (84, 16), (42, 8), (21, 4), (55, 2), (72, 1)]
private def sp89_84 : List (ℕ × ℕ) := [(82, 1024), (41, 512), (65, 256), (77, 128), (83, 64), (86, 32), (43, 16), (66, 8), (33, 4), (61, 2), (75, 1)]
private def sp89_85 : List (ℕ × ℕ) := [(39, 1024), (64, 512), (32, 256), (16, 128), (8, 64), (4, 32), (2, 16), (1, 8), (45, 4), (67, 2), (78, 1)]
private def sp89_86 : List (ℕ × ℕ) := [(85, 1024), (87, 512), (88, 256), (44, 128), (22, 64), (11, 32), (50, 16), (25, 8), (57, 4), (73, 2), (81, 1)]
private def sp89_87 : List (ℕ × ℕ) := [(42, 1024), (21, 512), (55, 256), (72, 128), (36, 64), (18, 32), (9, 16), (49, 8), (69, 4), (79, 2), (84, 1)]
private def sp89_88 : List (ℕ × ℕ) := [(88, 1024), (44, 512), (22, 256), (11, 128), (50, 64), (25, 32), (57, 16), (73, 8), (81, 4), (85, 2), (87, 1)]
private def sp89At (i : ℕ) : List (ℕ × ℕ) := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then sp89_88 else sp89_87) else sp89_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then sp89_85 else sp89_84) else sp89_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then sp89_82 else sp89_81) else sp89_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then sp89_79 else sp89_78) else sp89_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then sp89_76 else sp89_75) else sp89_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then sp89_73 else sp89_72) else sp89_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then sp89_70 else sp89_69) else sp89_68) else (if Nat.ble 67 i then sp89_67 else sp89_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then sp89_65 else sp89_64) else sp89_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then sp89_62 else sp89_61) else sp89_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then sp89_59 else sp89_58) else sp89_57) else (if Nat.ble 56 i then sp89_56 else sp89_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then sp89_54 else sp89_53) else sp89_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then sp89_51 else sp89_50) else sp89_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then sp89_48 else sp89_47) else sp89_46) else (if Nat.ble 45 i then sp89_45 else sp89_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then sp89_43 else sp89_42) else sp89_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then sp89_40 else sp89_39) else sp89_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then sp89_37 else sp89_36) else sp89_35) else (if Nat.ble 34 i then sp89_34 else sp89_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then sp89_32 else sp89_31) else sp89_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then sp89_29 else sp89_28) else sp89_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then sp89_26 else sp89_25) else sp89_24) else (if Nat.ble 23 i then sp89_23 else sp89_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then sp89_21 else sp89_20) else sp89_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then sp89_18 else sp89_17) else sp89_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then sp89_15 else sp89_14) else sp89_13) else (if Nat.ble 12 i then sp89_12 else sp89_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then sp89_10 else sp89_9) else sp89_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then sp89_7 else sp89_6) else sp89_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then sp89_4 else sp89_3) else sp89_2) else (if Nat.ble 1 i then sp89_1 else sp89_0))))))
private def p89_1c0_0 : List ℕ := [0, 1, 2, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]
private def p89_2c0_0 : List ℕ := [0, 8704, 17408, 131200, 32769, 2048, 262400, 2050, 34, 32, 4096, 2080, 524800, 16388, 4100]
private def p89_3c0_0 : List ℕ := [268304384, 6715648, 13038272, 26993728, 8259456, 149467712, 53987456, 542043648, 16240520, 42878664, 30369024, 9211144, 74436864, 141431169, 10869760]
private def p89_1c0_1 : List ℕ := [0, 512, 1024, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
private def p89_2c0_1 : List ℕ := [0, 264192, 528384, 98304, 8704, 512, 196608, 1536, 1032, 8, 1024, 520, 393216, 4097, 3072]
private def p89_3c0_1 : List ℕ := [67076096, 136879168, 273660080, 65440016, 6519136, 105753104, 130880032, 404601344, 4588256, 10723760, 10277920, 12328992, 253375552, 37519936, 540898304]
private def p89_1c0_2 : List ℕ := [0, 0, 0, 64, 0, 0, 128, 1, 0, 0, 0, 0, 256, 0, 2]
private def p89_2c0_2 : List ℕ := [0, 0, 0, 8192, 0, 66560, 16384, 262144, 0, 0, 2112, 9536, 32768, 64, 524288]
private def p89_3c0_2 : List ℕ := [18865152, 12299940, 22503752, 136626176, 45007504, 10077696, 272204288, 44581376, 90015008, 3168384, 3386368, 367471232, 5703680, 69916672, 72131712]
private def p89_1c0_3 : List ℕ := [0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private def p89_2c0_3 : List ℕ := [0, 131328, 262656, 4096, 525312, 18432, 8192, 131072, 1050624, 8192, 36864, 0, 16384, 32800, 128]
private def p89_3c0_3 : List ℕ := [134283200, 80418368, 159264640, 30474560, 49700864, 13195329, 60945026, 25967456, 95201284, 271369218, 18006146, 172684548, 105104652, 9997312, 47218624]
private def p89_1c0_4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def p89_2c0_4 : List ℕ := [0, 16384, 16, 48, 32, 4432, 96, 1536, 64, 144, 8864, 0, 192, 0, 3072]
private def p89_3c0_4 : List ℕ := [0, 11325504, 22651008, 589981952, 11763968, 21205760, 73208320, 31006736, 23003904, 244177152, 42313264, 10607376, 146416640, 16922272, 18977344]
private def p89_1c0_5 : List ℕ := [0, 128, 256, 0, 512, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0]
private def p89_2c0_5 : List ℕ := [0, 66048, 132096, 24576, 2176, 128, 49152, 384, 258, 2, 256, 4224, 98304, 1536, 768]
private def p89_3c0_5 : List ℕ := [16769024, 43685120, 70584840, 16384568, 5969424, 28739104, 32769136, 101936384, 9826344, 20571720, 7171136, 15659016, 63442144, 9412736, 136796672]
private def p89_1c0_6 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_6 : List ℕ := [131008, 64, 128, 4160, 256, 0, 8320, 2112, 512, 0, 0, 32768, 264, 2056, 4224]
private def p89_3c0_6 : List ℕ := [5240320, 1104320, 1913872, 318948528, 3696736, 7248656, 566628704, 139436160, 3201216, 296461584, 5981792, 72411456, 59908864, 140300672, 278872320]
private def p89_1c0_7 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0]
private def p89_2c0_7 : List ℕ := [0, 132, 264, 0, 528, 8192, 0, 0, 1056, 2176, 16384, 1536, 0, 8192, 0]
private def p89_3c0_7 : List ℕ := [8384512, 143132864, 17961344, 27491072, 35652484, 40923268, 4675072, 15298956, 62658440, 138708800, 81846536, 7931648, 8302080, 808118288, 28501784]
private def p89_1c0_8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0]
private def p89_2c0_8 : List ℕ := [0, 1056, 2112, 0, 4224, 32, 0, 0, 8448, 17408, 64, 12288, 0, 32, 0]
private def p89_3c0_8 : List ℕ := [32752, 29890064, 58732064, 214393488, 115302496, 35893344, 26330400, 12312176, 161432768, 35400706, 71786688, 46684160, 52656706, 21444738, 24616164]
private def p89_1c0_9 : List ℕ := [0, 0, 0, 16, 0, 0, 32, 512, 0, 0, 0, 0, 64, 0, 1024]
private def p89_2c0_9 : List ℕ := [0, 0, 0, 2048, 0, 16640, 4096, 65536, 0, 0, 528, 526416, 8192, 16, 131072]
private def p89_3c0_9 : List ℕ := [4716288, 3142536, 5761040, 319229952, 11522080, 6711680, 101851136, 15599616, 23044160, 87060864, 9231104, 93243392, 69026048, 21933440, 26941472]
private def p89_1c0_10 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]
private def p89_2c0_10 : List ℕ := [0, 524288, 512, 1536, 1024, 8769, 3072, 49152, 2048, 514, 17538, 0, 6144, 0, 98304]
private def p89_3c0_10 : List ℕ := [0, 272544640, 545089280, 47218976, 16961024, 56034304, 77144896, 142759680, 17153024, 12404480, 108924416, 65874952, 154289792, 41979200, 14578440]
private def p89_1c0_11 : List ℕ := [0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 16, 0, 0, 0, 0]
private def p89_2c0_11 : List ℕ := [0, 5120, 10240, 32, 20480, 32896, 64, 1024, 40960, 131072, 65792, 0, 128, 524800, 1]
private def p89_3c0_11 : List ℕ := [3144192, 36353536, 47553536, 7579648, 84626432, 136188688, 15093792, 72762368, 169089104, 49004592, 272311872, 2024672, 29794560, 75915360, 137107472]
private def p89_1c0_12 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_12 : List ℕ := [8188, 4, 8, 524292, 16, 0, 1048584, 8320, 32, 0, 0, 2048, 1040, 263168, 16640]
private def p89_3c0_12 : List ℕ := [134414208, 18999676, 269048, 24280064, 529908, 617592836, 44105856, 13693064, 797800, 18694656, 161959948, 49101188, 4366592, 11397140, 27386128]
private def p89_1c0_13 : List ℕ := [0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 512, 0, 0, 0, 0]
private def p89_2c0_13 : List ℕ := [0, 32832, 65664, 1024, 131328, 4608, 2048, 32768, 262656, 2048, 9216, 0, 4096, 24576, 32]
private def p89_3c0_13 : List ℕ := [33570800, 288408976, 40078176, 143604944, 12949248, 7786368, 285113760, 33757904, 24848385, 213000192, 13476608, 43697216, 566031170, 4595456, 66336736]
private def p89_1c0_14 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_14 : List ℕ := [0, 0, 0, 278528, 0, 0, 33024, 4352, 0, 83200, 0, 576, 66048, 256, 8704]
private def p89_3c0_14 : List ℕ := [2096128, 13073472, 17762432, 1436160, 35524864, 426615808, 2855944, 43582600, 71049728, 20504712, 283084800, 10260496, 5449872, 16220808, 87165200]
private def p89_1c0_15 : List ℕ := [0, 0, 0, 2, 0, 0, 4, 64, 0, 0, 0, 0, 8, 0, 128]
private def p89_2c0_15 : List ℕ := [0, 0, 0, 256, 0, 67584, 512, 8192, 0, 0, 131074, 82178, 1024, 4096, 16384]
private def p89_3c0_15 : List ℕ := [589536, 109524528, 84896864, 40362272, 169793728, 20293648, 13648448, 16622848, 339587456, 16221184, 40063264, 61962496, 10462368, 9161072, 15952640]
private def p89_1c0_16 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]
private def p89_2c0_16 : List ℕ := [0, 2304, 4608, 32, 9216, 4096, 64, 1024, 18432, 512, 8192, 0, 128, 163840, 2048]
private def p89_3c0_16 : List ℕ := [8386559, 558570752, 41827840, 5165568, 78939392, 46055168, 7186944, 85121280, 6957568, 84069376, 92044832, 4016032, 12801792, 5880608, 169194496]
private def p89_1c0_17 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0]
private def p89_2c0_17 : List ℕ := [0, 4096, 4, 12, 8, 132116, 24, 384, 16, 8224, 264232, 0, 48, 0, 768]
private def p89_3c0_17 : List ℕ := [0, 29065728, 58131456, 148150528, 107878400, 24428608, 19612160, 28712964, 215625792, 64188480, 48832652, 2651844, 39224320, 17134856, 13145224]
private def p89_1c0_18 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0]
private def p89_2c0_18 : List ℕ := [0, 16448, 32896, 2048, 65792, 262144, 4096, 65536, 131584, 32768, 524288, 0, 8192, 5120, 131072]
private def p89_3c0_18 : List ℕ := [393024, 197935232, 362266912, 13655248, 690864768, 75376864, 27212240, 65724016, 304319744, 13631840, 146561472, 68047008, 20853680, 299227952, 64371936]
private def p89_1c0_19 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_19 : List ℕ := [1048064, 512, 1024, 33280, 2048, 0, 66560, 16896, 4096, 0, 0, 262144, 2112, 16448, 33792]
private def p89_3c0_19 : List ℕ := [8400888, 8818184, 15278224, 68724608, 29508384, 57989248, 137170824, 4001032, 25478720, 1741576, 47854336, 561900336, 269101328, 11195520, 8002064]
private def p89_1c0_20 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_20 : List ℕ := [0, 0, 0, 132096, 0, 0, 262145, 2064, 0, 141568, 0, 514, 524290, 2048, 4128]
private def p89_3c0_20 : List ℕ := [16769024, 36168848, 5261600, 2973760, 10523200, 159703056, 5816512, 76164160, 21046400, 12068416, 49005600, 25357504, 9536896, 39632960, 152328320]
private def p89_1c0_21 : List ℕ := [0, 32, 64, 0, 128, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0]
private def p89_2c0_21 : List ℕ := [0, 278528, 557056, 6144, 1048608, 32, 12288, 96, 1088, 1024, 64, 1056, 24576, 384, 192]
private def p89_3c0_21 : List ℕ := [4192256, 147300608, 290404866, 54419590, 10662916, 9542920, 108839180, 26794176, 12417288, 5409040, 6509072, 4180864, 217154328, 89342496, 36819328]
private def p89_1c0_22 : List ℕ := [0, 4, 8, 0, 16, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0]
private def p89_2c0_22 : List ℕ := [0, 34816, 69632, 768, 131076, 4, 1536, 12, 136, 128, 8, 8320, 3072, 65552, 24]
private def p89_3c0_22 : List ℕ := [1073217536, 21622272, 41672448, 40866064, 12076544, 19208512, 81732128, 20691456, 23039520, 37362464, 36844928, 25807152, 29312064, 28067844, 39286784]
private def p89_1c0_23 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0]
private def p89_2c0_23 : List ℕ := [0, 65536, 64, 192, 128, 17728, 384, 6144, 256, 576, 35456, 0, 768, 0, 12288]
private def p89_3c0_23 : List ℕ := [0, 45302016, 90604032, 8072192, 47055872, 84823040, 13982752, 87279200, 92015616, 274178208, 169253056, 8234369, 27965504, 65527456, 2413888]
private def p89_1c0_24 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0]
private def p89_2c0_24 : List ℕ := [0, 4224, 8448, 0, 16896, 128, 0, 0, 33792, 4128, 256, 49152, 0, 128, 0]
private def p89_3c0_24 : List ℕ := [131008, 44099648, 84007040, 571452480, 159367552, 9421184, 69425408, 11256384, 42046208, 39678600, 18842368, 52060416, 138834440, 82896776, 22480016]
private def p89_1c0_25 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_25 : List ℕ := [32752, 16, 32, 1040, 64, 0, 2080, 528, 128, 0, 0, 8192, 66, 1048578, 1056]
private def p89_3c0_25 : List ℕ := [537656832, 8922608, 1010688, 96792736, 1988624, 272253616, 175768384, 44291616, 2929184, 74189088, 542378352, 152255056, 16156288, 43492432, 88583232]
private def p89_1c0_26 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]
private def p89_2c0_26 : List ℕ := [0, 9216, 18432, 128, 36864, 16384, 256, 4096, 73728, 2048, 32768, 0, 512, 320, 8192]
private def p89_3c0_26 : List ℕ := [33546236, 83655680, 165211138, 10171397, 311557124, 4719242, 7766026, 4777120, 19429384, 325755924, 9176468, 16064128, 9243668, 23522432, 5361984]
private def p89_1c0_27 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_27 : List ℕ := [0, 0, 0, 4352, 0, 0, 516, 68, 0, 558084, 0, 2056, 1032, 8192, 136]
private def p89_3c0_27 : List ℕ := [67076096, 135242816, 2181248, 11731280, 4362496, 77049920, 22938528, 299416320, 8724992, 46177536, 145191296, 23349248, 37492544, 23593600, 598832640]
private def p89_1c0_28 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0]
private def p89_2c0_28 : List ℕ := [0, 520, 1040, 0, 2080, 512, 0, 0, 4160, 16512, 1024, 196608, 0, 512, 0]
private def p89_3c0_28 : List ℕ := [524032, 33861888, 50954752, 2078464, 100845064, 37668360, 1012736, 9342232, 167628048, 13295520, 75336720, 202984968, 1959968, 61121088, 18553456]
private def p89_1c0_29 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0]
private def p89_2c0_29 : List ℕ := [0, 2080, 4160, 0, 8320, 2048, 0, 0, 16640, 544, 4096, 524416, 0, 2048, 0]
private def p89_3c0_29 : List ℕ := [2096128, 57858064, 48640032, 7265792, 93022304, 14425120, 1954816, 3830880, 49796288, 35856272, 28850240, 7026720, 3647616, 239768064, 7137728]
private def p89_1c0_30 : List ℕ := [0, 1024, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]
private def p89_2c0_30 : List ℕ := [0, 528384, 1056768, 65600, 17408, 1024, 131200, 1025, 2064, 16, 2048, 1040, 262400, 8194, 2050]
private def p89_3c0_30 : List ℕ := [134152192, 273758336, 547320160, 114111008, 13038272, 75257888, 228222016, 272593920, 9176512, 21447520, 16232576, 5137792, 439675008, 74908864, 8579072]
private def p89_1c0_31 : List ℕ := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0]
private def p89_2c0_31 : List ℕ := [0, 640, 1280, 8192, 2560, 36864, 16384, 262144, 5120, 16384, 73728, 0, 32768, 65600, 256]
private def p89_3c0_31 : List ℕ := [268566400, 25636480, 48128768, 10642048, 94947456, 26128642, 21275908, 51148864, 189874442, 542734342, 35488260, 336722568, 8981016, 16850432, 92865152]
private def p89_1c0_32 : List ℕ := [0, 256, 512, 0, 1024, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private def p89_2c0_32 : List ℕ := [0, 132096, 264192, 49152, 4352, 256, 98304, 768, 516, 4, 512, 260, 196608, 3072, 1536]
private def p89_3c0_32 : List ℕ := [33538048, 85208608, 136846416, 32769136, 3292320, 57412704, 65538272, 203872768, 2359632, 5509264, 14211264, 6164496, 126884288, 18759968, 273593344]
private def p89_1c0_33 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def p89_2c0_33 : List ℕ := [0, 264, 528, 0, 1056, 8, 0, 0, 2112, 4352, 16, 3072, 0, 16384, 0]
private def p89_3c0_33 : List ℕ := [16769024, 275785088, 14961408, 54916640, 29382408, 14508424, 9219136, 28501784, 41471760, 9113216, 29016848, 15863296, 16342144, 541970976, 57001521]
private def p89_1c0_34 : List ℕ := [0, 0, 0, 32, 0, 0, 64, 1024, 0, 0, 0, 0, 128, 0, 1]
private def p89_2c0_34 : List ℕ := [0, 0, 0, 4096, 0, 33280, 8192, 131072, 0, 0, 1056, 1052832, 16384, 32, 262144]
private def p89_3c0_34 : List ℕ := [9432576, 6285072, 11522080, 68313088, 23044160, 13423360, 136102144, 22290688, 46088320, 3811328, 18462208, 185307712, 2851840, 43342848, 36065856]
private def p89_1c0_35 : List ℕ := [0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 32, 0, 0, 0, 0]
private def p89_2c0_35 : List ℕ := [0, 10240, 20480, 64, 40960, 65792, 128, 2048, 81920, 262144, 131584, 0, 256, 1536, 2]
private def p89_3c0_35 : List ℕ := [6288384, 64322560, 95098884, 15134732, 169236488, 1935924, 30138456, 144738688, 338145456, 81174656, 3740840, 4049344, 59490864, 151830720, 272642848]
private def p89_1c0_36 : List ℕ := [0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 1024, 0, 0, 0, 0]
private def p89_2c0_36 : List ℕ := [0, 65664, 131328, 2048, 262656, 9216, 4096, 65536, 525312, 4096, 18432, 0, 8192, 49152, 64]
private def p89_3c0_36 : List ℕ := [67141600, 576817952, 80156352, 16809376, 25898496, 15572736, 33616705, 63290800, 49696770, 136210688, 26953216, 86342274, 58840710, 4998656, 124223456]
private def p89_1c0_37 : List ℕ := [0, 0, 0, 4, 0, 0, 8, 128, 0, 0, 0, 0, 16, 0, 256]
private def p89_2c0_37 : List ℕ := [0, 0, 0, 512, 0, 135168, 1024, 16384, 0, 0, 262148, 164356, 2048, 4, 32768]
private def p89_3c0_37 : List ℕ := [1179072, 84896864, 169662720, 80331520, 339325440, 4298080, 26510848, 20668928, 678650880, 31263296, 7548096, 123924992, 19352640, 18322144, 6751744]
private def p89_1c0_38 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0]
private def p89_2c0_38 : List ℕ := [0, 8192, 8, 24, 16, 264232, 48, 768, 32, 72, 528464, 0, 96, 0, 1536]
private def p89_3c0_38 : List ℕ := [0, 39266304, 78532608, 296039040, 140296192, 15319168, 38700288, 49041416, 280330368, 124184704, 30589208, 5303688, 77400576, 33614672, 9521424]
private def p89_1c0_39 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_39 : List ℕ := [2096128, 1024, 2048, 66560, 4096, 0, 133120, 33792, 8192, 0, 0, 256, 4224, 32896, 67584]
private def p89_3c0_39 : List ℕ := [16801776, 13378608, 22040928, 137449216, 41985728, 111786240, 274341648, 8002064, 16895360, 2369584, 87324160, 50321120, 538202656, 18198784, 16004128]
private def p89_1c0_40 : List ℕ := [0, 64, 128, 0, 256, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0]
private def p89_2c0_40 : List ℕ := [0, 33024, 66048, 12288, 1088, 64, 24576, 192, 129, 2048, 128, 2112, 49152, 768, 384]
private def p89_3c0_40 : List ℕ := [8384512, 24200704, 40008708, 8225036, 12417288, 18561808, 16450072, 52016256, 23778324, 10809892, 11970080, 7829508, 31852080, 172396608, 70494464]
private def p89_1c0_41 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0]
private def p89_2c0_41 : List ℕ := [0, 131072, 128, 384, 256, 2704, 768, 12288, 512, 1152, 5408, 0, 1536, 0, 24576]
private def p89_3c0_41 : List ℕ := [0, 69642752, 139285504, 16013376, 10266624, 34969856, 27703488, 170366144, 16340992, 11747648, 69153664, 16468738, 55406976, 127910720, 4823682]
private def p89_1c0_42 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_42 : List ℕ := [65504, 32, 64, 2080, 128, 0, 4160, 1056, 256, 0, 0, 16384, 132, 1028, 2112]
private def p89_3c0_42 : List ℕ := [1075313664, 1076192, 2005000, 193536344, 3944496, 3624328, 351438512, 87011136, 5792864, 148230792, 2990896, 304510112, 32116064, 86984864, 174022272]
private def p89_1c0_43 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_43 : List ℕ := [0, 0, 0, 8704, 0, 0, 1032, 136, 0, 1116168, 0, 4112, 2064, 8, 272]
private def p89_3c0_43 : List ℕ := [134152192, 2181248, 4100480, 22676512, 8200960, 148564752, 44304960, 573679104, 16401920, 89996928, 279312416, 46698496, 71840896, 47187200, 1147358208]
private def p89_1c0_44 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0]
private def p89_2c0_44 : List ℕ := [0, 4160, 8320, 0, 16640, 4096, 0, 0, 33280, 1088, 8192, 768, 0, 4096, 0]
private def p89_3c0_44 : List ℕ := [4192256, 107200608, 80249024, 14531584, 151982528, 20465728, 3909632, 7661760, 31468416, 69485408, 40931456, 12481344, 7295232, 471151616, 14275456]
private def p89_1c0_45 : List ℕ := [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0, 0]
private def p89_2c0_45 : List ℕ := [0, 1280, 2560, 16384, 5120, 8224, 32768, 524288, 10240, 32768, 16448, 0, 65536, 131200, 512]
private def p89_3c0_45 : List ℕ := [537132800, 9350400, 12412416, 21022080, 22204672, 51078212, 42027784, 93913216, 44368404, 12251148, 68618376, 673445136, 16913968, 27412480, 185722116]
private def p89_1c0_46 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]
private def p89_2c0_46 : List ℕ := [0, 528, 1056, 0, 2112, 16, 0, 0, 4224, 8704, 32, 6144, 0, 16, 0]
private def p89_3c0_46 : List ℕ := [33538048, 14961408, 29398784, 108261184, 57716752, 17946672, 15294080, 6696496, 80847392, 17700353, 35893344, 31726592, 26395904, 1083941952, 13388898]
private def p89_1c0_47 : List ℕ := [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 64, 0, 0, 0, 0]
private def p89_2c0_47 : List ℕ := [0, 20480, 40960, 128, 81920, 576, 256, 4096, 163840, 524288, 1152, 0, 512, 3072, 4]
private def p89_3c0_47 : List ℕ := [12576768, 44800000, 22507528, 29745432, 3092496, 1513704, 59228848, 272708352, 5529952, 161301248, 2765392, 8098688, 116885600, 291084672, 545269320]
private def p89_1c0_48 : List ℕ := [0, 0, 0, 8, 0, 0, 16, 256, 0, 0, 0, 0, 32, 0, 512]
private def p89_2c0_48 : List ℕ := [0, 0, 0, 1024, 0, 8320, 2048, 32768, 0, 0, 264, 328712, 4096, 8, 65536]
private def p89_3c0_48 : List ℕ := [2358144, 2103488, 3944960, 159614976, 7889920, 3879872, 50925568, 7799808, 15779840, 60430464, 5663616, 247849984, 34513024, 11490752, 13470736]
private def p89_1c0_49 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_49 : List ℕ := [2047, 2048, 4096, 133120, 8192, 0, 266240, 67584, 16384, 0, 0, 512, 8448, 65792, 135168]
private def p89_3c0_49 : List ℕ := [33603552, 22567007, 35701438, 274898432, 67210620, 223572480, 548683296, 16004128, 269048, 4739168, 174648320, 100642240, 1076405312, 36397568, 32008256]
private def p89_1c0_50 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]
private def p89_2c0_50 : List ℕ := [0, 262144, 256, 768, 512, 5408, 1536, 24576, 1024, 257, 10816, 0, 3072, 0, 49152]
private def p89_3c0_50 : List ℕ := [0, 136927360, 273854720, 31994000, 11100672, 65747456, 55341472, 339684224, 13816832, 22971264, 129922816, 32937476, 110682944, 88131200, 7551236]
private def p89_1c0_51 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_51 : List ℕ := [0, 0, 0, 17408, 0, 0, 2064, 272, 0, 136208, 0, 8224, 4128, 16, 544]
private def p89_3c0_51 : List ℕ := [268304384, 3183424, 5842816, 11814976, 11685632, 295033376, 21533824, 74140672, 23371264, 179731840, 554432576, 93396992, 9529600, 10529280, 148281344]
private def p89_1c0_52 : List ℕ := [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 8, 0, 0, 0, 0]
private def p89_2c0_52 : List ℕ := [0, 2560, 5120, 32768, 10240, 16448, 65536, 1048576, 20480, 65536, 32896, 0, 131072, 262400, 1024]
private def p89_3c0_52 : List ℕ := [1572096, 18176768, 23776768, 7982080, 42313216, 102156424, 15931408, 170533376, 84544552, 24502296, 137236752, 1078585888, 31666304, 37990432, 336858120]
private def p89_1c0_53 : List ℕ := [0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 128, 0, 0, 0, 0]
private def p89_2c0_53 : List ℕ := [0, 40960, 81920, 256, 163840, 1152, 512, 8192, 327680, 512, 2304, 0, 1024, 6144, 8]
private def p89_3c0_53 : List ℕ := [25153536, 89010464, 43835984, 42721840, 3826848, 1979344, 84919648, 8807936, 6343616, 54298112, 3434656, 16197376, 166695104, 540246784, 17321104]
private def p89_1c0_54 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_54 : List ℕ := [4094, 2, 4, 266240, 8, 0, 532480, 135168, 16, 0, 0, 1024, 16896, 131584, 270336]
private def p89_3c0_54 : List ℕ := [67207104, 9499838, 134524, 12664064, 264954, 447140866, 23100992, 23615556, 398900, 9347328, 349288452, 192768960, 4279424, 5702664, 47231112]
private def p89_1c0_55 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_55 : List ℕ := [0, 0, 0, 34816, 0, 0, 4128, 544, 0, 272416, 0, 16448, 8256, 32, 1088]
private def p89_3c0_55 : List ℕ := [262016, 6104832, 11161600, 6598912, 22323200, 590066752, 9005568, 139634816, 44646400, 359463680, 1108865152, 52641792, 17978384, 12641296, 279269632]
private def p89_1c0_56 : List ℕ := [0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 256, 0, 0, 0, 0]
private def p89_2c0_56 : List ℕ := [0, 81920, 163840, 512, 327680, 2304, 1024, 16384, 655360, 1024, 4608, 0, 2048, 12288, 16]
private def p89_3c0_56 : List ℕ := [16785400, 178004552, 87639216, 84379240, 7588192, 3958688, 167710416, 17075464, 12556224, 108596224, 6869312, 24010240, 333322657, 3083776, 33561392]
private def p89_1c0_57 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_57 : List ℕ := [0, 0, 0, 69632, 0, 0, 8256, 1088, 0, 20800, 0, 32896, 16512, 64, 2176]
private def p89_3c0_57 : List ℕ := [524032, 11914896, 21733664, 4813312, 43467328, 106915968, 1242112, 10965248, 86934656, 584775168, 71295232, 105283584, 2418720, 4321312, 21930496]
private def p89_1c0_58 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_58 : List ℕ := [0, 0, 0, 139264, 0, 0, 16512, 2176, 0, 41600, 0, 288, 33024, 128, 4352]
private def p89_3c0_58 : List ℕ := [1048064, 6536736, 8881216, 9626624, 17762432, 213307904, 2484224, 21930496, 35524864, 1152650304, 141542400, 9338880, 4837440, 8118592, 43860992]
private def p89_1c0_59 : List ℕ := [2047, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_59 : List ℕ := [0, 2047, 4094, 0, 8188, 0, 0, 0, 16376, 0, 0, 0, 0, 0, 0]
private def p89_3c0_59 : List ℕ := [0, 17817088, 35634176, 268566400, 67078143, 4192256, 537132800, 4196350, 69598, 65504, 8384512, 4257760, 1074265600, 33546236, 8392700]
private def p89_1c0_60 : List ℕ := [0, 0, 0, 1, 0, 0, 2, 32, 0, 0, 0, 0, 4, 0, 64]
private def p89_2c0_60 : List ℕ := [0, 0, 0, 128, 0, 33792, 256, 4096, 0, 0, 65537, 43136, 512, 2048, 8192]
private def p89_3c0_60 : List ℕ := [294768, 55302672, 43529248, 20181136, 87058496, 10163200, 6824224, 8311424, 174116992, 17019136, 20064384, 37269632, 5231184, 4596912, 7976320]
private def p89_1c0_61 : List ℕ := [0, 0, 0, 1024, 0, 0, 1, 16, 0, 0, 0, 0, 2, 0, 32]
private def p89_2c0_61 : List ℕ := [0, 0, 0, 64, 0, 1064960, 128, 2048, 0, 0, 33792, 21568, 256, 1024, 4096]
private def p89_3c0_61 : List ℕ := [147384, 162065544, 290593040, 14282824, 581186080, 23946752, 11796624, 138307904, 1162372160, 16894080, 47762496, 18634816, 19384616, 35869256, 4119168]
private def p89_1c0_62 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
private def p89_2c0_62 : List ℕ := [0, 1152, 2304, 16, 4608, 2048, 32, 512, 9216, 256, 4096, 0, 64, 81920, 1024]
private def p89_3c0_62 : List ℕ := [6288384, 281381504, 25106176, 138831104, 47854208, 23027584, 276090112, 111732864, 20247808, 42034688, 46022416, 2532048, 15047424, 70278416, 222941696]
private def p89_1c0_63 : List ℕ := [0, 0, 0, 512, 0, 0, 1024, 8, 0, 0, 0, 0, 1, 0, 16]
private def p89_2c0_63 : List ℕ := [0, 0, 0, 32, 0, 532480, 64, 1024, 0, 0, 16896, 10784, 128, 512, 2048]
private def p89_3c0_63 : List ℕ := [134160380, 81098276, 145427528, 11399172, 290855056, 11973376, 14413832, 71315584, 581710112, 8447040, 23881248, 42855456, 9962512, 20038944, 6382848]
private def p89_1c0_64 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0]
private def p89_2c0_64 : List ℕ := [0, 2048, 2, 6, 4, 70152, 12, 192, 8, 4112, 140304, 0, 24, 0, 384]
private def p89_3c0_64 : List ℕ := [0, 17153024, 34306048, 107613312, 64419840, 29048832, 76882176, 1087574018, 128774176, 99170336, 58085382, 1325922, 153764352, 277133828, 7620676]
private def p89_1c0_65 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0]
private def p89_2c0_65 : List ℕ := [0, 576, 1152, 16384, 2304, 1024, 32768, 524288, 4608, 128, 2048, 0, 65536, 40960, 1048576]
private def p89_3c0_65 : List ℕ := [3144192, 140690752, 12553088, 71511680, 23927104, 28544832, 142237312, 122942528, 10123904, 21017344, 23551616, 540052800, 15908224, 35155584, 245623040]
private def p89_1c0_66 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0]
private def p89_2c0_66 : List ℕ := [0, 8224, 16448, 1024, 32896, 131072, 2048, 32768, 65792, 16384, 262144, 0, 4096, 2560, 65536]
private def p89_3c0_66 : List ℕ := [196512, 98967616, 181133456, 42461800, 345432384, 37688432, 17831128, 33418792, 152159872, 285633696, 73280736, 50858032, 18876856, 149646728, 33299536]
private def p89_1c0_67 : List ℕ := [0, 0, 0, 256, 0, 0, 512, 4, 0, 0, 0, 0, 1024, 0, 8]
private def p89_2c0_67 : List ℕ := [0, 0, 0, 16, 0, 266240, 32, 512, 0, 0, 8448, 5392, 64, 256, 1024]
private def p89_3c0_67 : List ℕ := [75460608, 40553232, 72721952, 542312448, 145443904, 5986688, 1080432640, 44173312, 290887808, 4223520, 11940624, 23523856, 6045696, 279371920, 20222464]
private def p89_1c0_68 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_68 : List ℕ := [524032, 256, 512, 16640, 1024, 0, 33280, 8448, 2048, 0, 0, 131072, 1056, 8224, 16896]
private def p89_3c0_68 : List ℕ := [4200444, 4409092, 7639112, 176899008, 14754192, 28994624, 85485444, 4227652, 12739360, 43448388, 23927168, 281244936, 168350728, 5728768, 8455304]
private def p89_1c0_69 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0]
private def p89_2c0_69 : List ℕ := [0, 1024, 1, 2050, 2, 35076, 4100, 65600, 4, 2056, 70152, 0, 8200, 0, 131200]
private def p89_3c0_69 : List ℕ := [0, 8576512, 17153024, 54068672, 32209920, 83696640, 38965120, 552171521, 64387088, 49585168, 163196930, 84772144, 77930240, 142759170, 20579362]
private def p89_1c0_70 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_70 : List ℕ := [0, 0, 0, 1114112, 0, 0, 132096, 17408, 0, 70784, 0, 257, 264192, 1024, 34816]
private def p89_3c0_70 : List ℕ := [8384512, 18084424, 2630800, 1552384, 5261600, 1169838088, 3039264, 40178208, 10523200, 6034208, 59088912, 34753600, 5030464, 20864544, 80356416]
private def p89_1c0_71 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0]
private def p89_2c0_71 : List ℕ := [0, 288, 576, 8192, 1152, 512, 16384, 262144, 2304, 131072, 1024, 0, 32768, 20480, 524288]
private def p89_3c0_71 : List ℕ := [1572096, 87179904, 39945600, 37851968, 79301664, 282576800, 75310912, 128547360, 139738176, 44046720, 548384576, 270026400, 16338624, 22818112, 256963712]
private def p89_1c0_72 : List ℕ := [0, 16, 32, 0, 64, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0]
private def p89_2c0_72 : List ℕ := [0, 139264, 278528, 3072, 524304, 16, 6144, 48, 544, 512, 32, 528, 12288, 262208, 96]
private def p89_3c0_72 : List ℕ := [2096128, 75746432, 145204480, 27215936, 5335552, 76572032, 54431872, 13593600, 6216832, 6913152, 146855680, 2090432, 108601728, 44671248, 18802688]
private def p89_1c0_73 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0]
private def p89_2c0_73 : List ℕ := [0, 36864, 73728, 512, 147456, 65536, 1024, 16384, 294912, 8192, 131072, 0, 2048, 1280, 32768]
private def p89_3c0_73 : List ℕ := [98256, 334557216, 660713544, 27519284, 1245966480, 18876968, 21492332, 16807652, 77193504, 143864912, 36705872, 26509832, 34591964, 75216388, 16846280]
private def p89_1c0_74 : List ℕ := [0, 2, 4, 0, 8, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0]
private def p89_2c0_74 : List ℕ := [0, 17408, 34816, 262400, 65538, 2, 524800, 4100, 68, 64, 4, 4160, 1049600, 32776, 8200]
private def p89_3c0_74 : List ℕ := [536608768, 10811136, 20836224, 20449408, 6038272, 282100896, 40898816, 10869760, 11519760, 18681232, 27068992, 18422288, 14721536, 14295938, 20691456]
private def p89_1c0_75 : List ℕ := [0, 0, 0, 128, 0, 0, 256, 2, 0, 0, 0, 0, 512, 0, 4]
private def p89_2c0_75 : List ℕ := [0, 0, 0, 8, 0, 133120, 16, 256, 0, 0, 4224, 19072, 32, 128, 512]
private def p89_3c0_75 : List ℕ := [37730304, 24599880, 45007504, 271156224, 90015008, 3124352, 540216320, 22086656, 180030016, 6336768, 6232328, 62069000, 3022848, 139816968, 10111232]
private def p89_1c0_76 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]
private def p89_2c0_76 : List ℕ := [0, 32768, 32, 96, 64, 8864, 192, 3072, 128, 288, 17728, 0, 384, 0, 6144]
private def p89_3c0_76 : List ℕ := [0, 22651008, 45302016, 1144329728, 23527936, 42411520, 142191632, 61456688, 46007808, 209536528, 84626528, 4380224, 284383264, 33811792, 36841120]
private def p89_1c0_77 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_77 : List ℕ := [262016, 128, 256, 8320, 512, 0, 16640, 4224, 1024, 0, 0, 65536, 528, 4112, 8448]
private def p89_3c0_77 : List ℕ := [2100222, 2204546, 3819556, 92903776, 7377096, 14497312, 43270848, 2183424, 6369680, 592923168, 11963584, 142726784, 85231616, 11248896, 4366848]
private def p89_1c0_78 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0]
private def p89_2c0_78 : List ℕ := [0, 2112, 4224, 0, 8448, 64, 0, 0, 16896, 34816, 128, 24576, 0, 64, 0]
private def p89_3c0_78 : List ℕ := [65504, 59780128, 117464128, 286250272, 230604992, 71786688, 35760768, 22397216, 322865536, 28223812, 143573376, 26030208, 71513348, 42758468, 44778056]
private def p89_1c0_79 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]
private def p89_2c0_79 : List ℕ := [0, 1048576, 1024, 1025, 2048, 17538, 2050, 32800, 4096, 1028, 35076, 0, 4100, 0, 65600]
private def p89_3c0_79 : List ℕ := [0, 545089280, 1090178560, 94175936, 33922048, 42896384, 153765760, 277134848, 34306048, 24808960, 83694593, 43450512, 307531520, 79766144, 12387856]
private def p89_1c0_80 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_80 : List ℕ := [16376, 8, 16, 520, 32, 0, 1040, 264, 64, 0, 0, 4096, 33, 526336, 528]
private def p89_3c0_80 : List ℕ := [268828416, 37999352, 538096, 48494624, 1059816, 145199112, 88080704, 25290000, 1595600, 37389312, 289333784, 76127528, 8471168, 21746216, 50580000]
private def p89_1c0_81 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_81 : List ℕ := [0, 0, 0, 557056, 0, 0, 66048, 8704, 0, 35392, 0, 1152, 132096, 512, 17408]
private def p89_3c0_81 : List ℕ := [4192256, 9312416, 1855808, 776192, 3711616, 584927232, 1519632, 20089104, 7423232, 7471376, 29560832, 20520992, 2515232, 27201296, 40178208]
private def p89_1c0_82 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def p89_2c0_82 : List ℕ := [0, 4608, 9216, 64, 18432, 8192, 128, 2048, 36864, 1024, 16384, 0, 256, 65664, 4096]
private def p89_3c0_82 : List ℕ := [16773118, 1115045376, 83653633, 6134786, 157874690, 20309764, 5981188, 35959360, 13906948, 163930120, 40488520, 8032064, 8818184, 11761216, 69822592]
private def p89_1c0_83 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0]
private def p89_2c0_83 : List ℕ := [0, 144, 288, 4096, 576, 524288, 8192, 131072, 1152, 65536, 1048576, 0, 16384, 10240, 262144]
private def p89_3c0_83 : List ℕ := [786048, 110797056, 154387008, 21022112, 308479248, 150720976, 41847712, 131349776, 607525920, 26215616, 293057440, 135013200, 16553824, 61716128, 128547360]
private def p89_1c0_84 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c0_84 : List ℕ := [0, 0, 0, 2176, 0, 0, 258, 34, 0, 283136, 0, 1028, 516, 4096, 68]
private def p89_3c0_84 : List ℕ := [33538048, 72337696, 10523200, 5931144, 21046400, 46909472, 11600272, 151804288, 42092800, 24136832, 89364672, 11674624, 19008288, 79003904, 303608576]
private def p89_1c0_85 : List ℕ := [0, 8, 16, 0, 32, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0]
private def p89_2c0_85 : List ℕ := [0, 69632, 139264, 1536, 262152, 8, 3072, 24, 272, 256, 16, 264, 6144, 131104, 48]
private def p89_3c0_85 : List ℕ := [2146435072, 38921280, 74698368, 81732128, 6860032, 38286016, 163464256, 41382912, 11492928, 3456576, 73427840, 1307232, 58624128, 56004680, 78573568]
private def p89_1c0_86 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0]
private def p89_2c0_86 : List ℕ := [0, 8448, 16896, 0, 33792, 256, 0, 0, 67584, 8256, 512, 98304, 0, 256, 0]
private def p89_3c0_86 : List ℕ := [262016, 88199296, 168014080, 2611328, 318735104, 18842368, 3650560, 4695680, 84092416, 6909776, 37684736, 101762688, 7268368, 164745488, 9325856]
private def p89_1c0_87 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]
private def p89_2c0_87 : List ℕ := [0, 18432, 36864, 256, 73728, 32768, 512, 8192, 147456, 4096, 65536, 0, 1024, 640, 16384]
private def p89_3c0_87 : List ℕ := [67092472, 167311360, 330422276, 15888522, 623114248, 9438484, 15003926, 9484642, 38858768, 71932456, 18352936, 30023940, 17431084, 38660352, 10584772]
private def p89_1c0_88 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0]
private def p89_2c0_88 : List ℕ := [0, 1040, 2080, 0, 4160, 1024, 0, 0, 8320, 272, 2048, 393216, 0, 1024, 0]
private def p89_3c0_88 : List ℕ := [1048064, 29993472, 26448896, 3632896, 50768912, 8260624, 977408, 1915440, 33413664, 18206528, 16521248, 405969936, 1823808, 120932096, 3568864]
private def p89_1c0At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_1c0_88 else p89_1c0_87) else p89_1c0_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_1c0_85 else p89_1c0_84) else p89_1c0_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_1c0_82 else p89_1c0_81) else p89_1c0_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_1c0_79 else p89_1c0_78) else p89_1c0_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_1c0_76 else p89_1c0_75) else p89_1c0_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_1c0_73 else p89_1c0_72) else p89_1c0_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_1c0_70 else p89_1c0_69) else p89_1c0_68) else (if Nat.ble 67 i then p89_1c0_67 else p89_1c0_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_1c0_65 else p89_1c0_64) else p89_1c0_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_1c0_62 else p89_1c0_61) else p89_1c0_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_1c0_59 else p89_1c0_58) else p89_1c0_57) else (if Nat.ble 56 i then p89_1c0_56 else p89_1c0_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_1c0_54 else p89_1c0_53) else p89_1c0_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_1c0_51 else p89_1c0_50) else p89_1c0_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_1c0_48 else p89_1c0_47) else p89_1c0_46) else (if Nat.ble 45 i then p89_1c0_45 else p89_1c0_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_1c0_43 else p89_1c0_42) else p89_1c0_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_1c0_40 else p89_1c0_39) else p89_1c0_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_1c0_37 else p89_1c0_36) else p89_1c0_35) else (if Nat.ble 34 i then p89_1c0_34 else p89_1c0_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_1c0_32 else p89_1c0_31) else p89_1c0_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_1c0_29 else p89_1c0_28) else p89_1c0_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_1c0_26 else p89_1c0_25) else p89_1c0_24) else (if Nat.ble 23 i then p89_1c0_23 else p89_1c0_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_1c0_21 else p89_1c0_20) else p89_1c0_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_1c0_18 else p89_1c0_17) else p89_1c0_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_1c0_15 else p89_1c0_14) else p89_1c0_13) else (if Nat.ble 12 i then p89_1c0_12 else p89_1c0_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_1c0_10 else p89_1c0_9) else p89_1c0_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_1c0_7 else p89_1c0_6) else p89_1c0_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_1c0_4 else p89_1c0_3) else p89_1c0_2) else (if Nat.ble 1 i then p89_1c0_1 else p89_1c0_0))))))
private def p89_2c0At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_2c0_88 else p89_2c0_87) else p89_2c0_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_2c0_85 else p89_2c0_84) else p89_2c0_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_2c0_82 else p89_2c0_81) else p89_2c0_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_2c0_79 else p89_2c0_78) else p89_2c0_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_2c0_76 else p89_2c0_75) else p89_2c0_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_2c0_73 else p89_2c0_72) else p89_2c0_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_2c0_70 else p89_2c0_69) else p89_2c0_68) else (if Nat.ble 67 i then p89_2c0_67 else p89_2c0_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_2c0_65 else p89_2c0_64) else p89_2c0_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_2c0_62 else p89_2c0_61) else p89_2c0_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_2c0_59 else p89_2c0_58) else p89_2c0_57) else (if Nat.ble 56 i then p89_2c0_56 else p89_2c0_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_2c0_54 else p89_2c0_53) else p89_2c0_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_2c0_51 else p89_2c0_50) else p89_2c0_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_2c0_48 else p89_2c0_47) else p89_2c0_46) else (if Nat.ble 45 i then p89_2c0_45 else p89_2c0_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_2c0_43 else p89_2c0_42) else p89_2c0_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_2c0_40 else p89_2c0_39) else p89_2c0_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_2c0_37 else p89_2c0_36) else p89_2c0_35) else (if Nat.ble 34 i then p89_2c0_34 else p89_2c0_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_2c0_32 else p89_2c0_31) else p89_2c0_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_2c0_29 else p89_2c0_28) else p89_2c0_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_2c0_26 else p89_2c0_25) else p89_2c0_24) else (if Nat.ble 23 i then p89_2c0_23 else p89_2c0_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_2c0_21 else p89_2c0_20) else p89_2c0_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_2c0_18 else p89_2c0_17) else p89_2c0_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_2c0_15 else p89_2c0_14) else p89_2c0_13) else (if Nat.ble 12 i then p89_2c0_12 else p89_2c0_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_2c0_10 else p89_2c0_9) else p89_2c0_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_2c0_7 else p89_2c0_6) else p89_2c0_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_2c0_4 else p89_2c0_3) else p89_2c0_2) else (if Nat.ble 1 i then p89_2c0_1 else p89_2c0_0))))))
private def p89_3c0At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_3c0_88 else p89_3c0_87) else p89_3c0_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_3c0_85 else p89_3c0_84) else p89_3c0_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_3c0_82 else p89_3c0_81) else p89_3c0_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_3c0_79 else p89_3c0_78) else p89_3c0_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_3c0_76 else p89_3c0_75) else p89_3c0_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_3c0_73 else p89_3c0_72) else p89_3c0_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_3c0_70 else p89_3c0_69) else p89_3c0_68) else (if Nat.ble 67 i then p89_3c0_67 else p89_3c0_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_3c0_65 else p89_3c0_64) else p89_3c0_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_3c0_62 else p89_3c0_61) else p89_3c0_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_3c0_59 else p89_3c0_58) else p89_3c0_57) else (if Nat.ble 56 i then p89_3c0_56 else p89_3c0_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_3c0_54 else p89_3c0_53) else p89_3c0_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_3c0_51 else p89_3c0_50) else p89_3c0_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_3c0_48 else p89_3c0_47) else p89_3c0_46) else (if Nat.ble 45 i then p89_3c0_45 else p89_3c0_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_3c0_43 else p89_3c0_42) else p89_3c0_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_3c0_40 else p89_3c0_39) else p89_3c0_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_3c0_37 else p89_3c0_36) else p89_3c0_35) else (if Nat.ble 34 i then p89_3c0_34 else p89_3c0_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_3c0_32 else p89_3c0_31) else p89_3c0_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_3c0_29 else p89_3c0_28) else p89_3c0_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_3c0_26 else p89_3c0_25) else p89_3c0_24) else (if Nat.ble 23 i then p89_3c0_23 else p89_3c0_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_3c0_21 else p89_3c0_20) else p89_3c0_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_3c0_18 else p89_3c0_17) else p89_3c0_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_3c0_15 else p89_3c0_14) else p89_3c0_13) else (if Nat.ble 12 i then p89_3c0_12 else p89_3c0_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_3c0_10 else p89_3c0_9) else p89_3c0_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_3c0_7 else p89_3c0_6) else p89_3c0_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_3c0_4 else p89_3c0_3) else p89_3c0_2) else (if Nat.ble 1 i then p89_3c0_1 else p89_3c0_0))))))
private def p89_1c1_0 : List ℕ := [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_0 : List ℕ := [96, 68, 262144, 64, 2048, 8192, 1024, 4160, 32800, 1536, 520, 32776, 512, 8200, 128]
private def p89_3c1_0 : List ℕ := [24136984, 28288784, 46228672, 85757328, 82474240, 60476032, 298637696, 14225938, 7043200, 144419456, 69444386, 274477826, 154901760, 21674016, 577430336]
private def p89_1c1_1 : List ℕ := [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_1 : List ℕ := [24, 2064, 65536, 16, 512, 2048, 256, 1040, 24576, 524416, 130, 8194, 128, 6144, 32]
private def p89_3c1_1 : List ℕ := [6570560, 8128448, 49352976, 21447520, 54549632, 20490336, 74790432, 21513792, 16433696, 371550848, 53389320, 72943744, 114251552, 1081780232, 163239112]
private def p89_1c1_2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 16, 512, 0, 0, 0, 4, 0]
private def p89_2c1_2 : List ℕ := [512, 0, 4160, 0, 32896, 4224, 0, 17025, 2048, 65536, 35136, 128, 73728, 1048576, 18432]
private def p89_3c1_2 : List ℕ := [3597440, 43781696, 11044992, 6271264, 32100384, 6772736, 79051424, 198333696, 35728640, 11407360, 96584096, 5157120, 16425984, 144263424, 46291072]
private def p89_1c1_3 : List ℕ := [0, 0, 64, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_3 : List ℕ := [384, 5120, 1152, 16384, 3072, 73728, 128, 0, 1024, 32768, 0, 65600, 768, 256, 131200]
private def p89_3c1_3 : List ℕ := [16554248, 152672264, 17855876, 542214404, 78268928, 35979540, 21549640, 77064712, 8797712, 143002200, 45269312, 7417856, 23890496, 77668224, 11474960]
private def p89_1c1_4 : List ℕ := [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]
private def p89_2c1_4 : List ℕ := [0, 128, 10512, 288, 0, 17728, 4608, 0, 24576, 384, 0, 0, 0, 6144, 0]
private def p89_3c1_4 : List ℕ := [91293984, 36935504, 3421488, 419182080, 33043568, 83447456, 21116512, 18070560, 147495488, 284448768, 53229120, 33844544, 1098296580, 37659920, 291902000]
private def p89_1c1_5 : List ℕ := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_5 : List ℕ := [4100, 516, 16384, 4, 128, 512, 64, 8448, 6144, 131104, 1056, 3072, 32, 1536, 8]
private def p89_3c1_5 : List ℕ := [1904656, 19390672, 21910016, 41143440, 14161440, 14325896, 591202568, 30531984, 16685192, 93084224, 16491522, 18301440, 28693896, 273589250, 40842530]
private def p89_1c1_6 : List ℕ := [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 512, 0, 128]
private def p89_2c1_6 : List ℕ := [72, 1024, 0, 0, 65544, 0, 0, 65536, 1040, 528, 8192, 18, 16386, 8448, 5120]
private def p89_3c1_6 : List ℕ := [40672320, 6402432, 34091392, 52122144, 7253440, 11963584, 8079872, 140499648, 79958208, 52741632, 55865920, 12264208, 141271376, 557744640, 102402128]
private def p89_1c1_7 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 256, 0, 0, 0, 0]
private def p89_2c1_7 : List ℕ := [65536, 2112, 1048576, 4352, 131072, 32768, 69632, 3072, 0, 0, 384, 16384, 32768, 0, 8192]
private def p89_3c1_7 : List ℕ := [8348032, 108547856, 87991808, 274273408, 47762944, 145875984, 7401504, 15863296, 208101056, 16536609, 27136448, 1079627808, 12726784, 52549296, 138381952]
private def p89_1c1_8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 1, 0, 0, 0, 0]
private def p89_2c1_8 : List ℕ := [256, 16896, 4096, 34816, 512, 128, 557056, 24576, 0, 0, 3072, 64, 128, 0, 32]
private def p89_3c1_8 : List ℕ := [8059920, 322800032, 15282724, 45647876, 71811104, 1036672, 8773952, 93368320, 54384420, 104773004, 212899328, 40793348, 24241160, 13598152, 6588416]
private def p89_1c1_9 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 4, 128, 0, 0, 0, 1, 0]
private def p89_2c1_9 : List ℕ := [128, 0, 1040, 0, 8224, 1056, 0, 4768, 512, 16384, 139792, 32, 18432, 262144, 4608]
private def p89_3c1_9 : List ℕ := [36533536, 12026240, 539370016, 140583680, 75117568, 18462208, 65108000, 52334592, 80200512, 138052096, 292663296, 10197824, 29260032, 53882944, 17861152]
private def p89_1c1_10 : List ℕ := [256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0]
private def p89_2c1_10 : List ℕ := [0, 4096, 66180, 1028, 0, 35076, 16448, 0, 786432, 12288, 0, 0, 0, 196608, 0]
private def p89_3c1_10 : List ℕ := [31354632, 16355905, 70578240, 23728144, 37496896, 213640200, 726040, 31135760, 11804744, 40275200, 1090214400, 83958400, 27977360, 28104722, 8378112]
private def p89_1c1_11 : List ℕ := [0, 0, 1024, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_11 : List ℕ := [6144, 65544, 2056, 262144, 32776, 131584, 2048, 0, 8, 256, 0, 1049600, 8194, 2, 3072]
private def p89_3c1_11 : List ℕ := [61838320, 270840096, 12837104, 89624672, 142403072, 544099712, 276670080, 1953216, 20760064, 56968960, 555296, 17645776, 37729648, 5910560, 47187280]
private def p89_1c1_12 : List ℕ := [0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 32, 0, 8]
private def p89_2c1_12 : List ℕ := [9216, 64, 0, 0, 5120, 0, 0, 4096, 131073, 2080, 512, 2304, 1280, 33280, 131328]
private def p89_3c1_12 : List ℕ := [6807968, 1595600, 52486912, 3589248, 1673352, 323919896, 5810816, 81171336, 34367744, 4540928, 282808864, 1833000, 545481216, 54772256, 141610624]
private def p89_1c1_13 : List ℕ := [0, 0, 16, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_13 : List ℕ := [131104, 1280, 288, 4096, 768, 18432, 32, 0, 256, 8192, 0, 49152, 192, 64, 32800]
private def p89_3c1_13 : List ℕ := [20907586, 40264194, 38331584, 157696000, 19698240, 26945028, 83112000, 20318336, 438456068, 1115260564, 12496400, 6046720, 73048720, 128481216, 19637764]
private def p89_1c1_14 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_14 : List ℕ := [2048, 0, 0, 133648, 16, 0, 9488, 1152, 69632, 132096, 262160, 512, 8192, 17408, 2048]
private def p89_3c1_14 : List ℕ := [129504448, 142099456, 29873184, 38913296, 163477376, 19014688, 73296192, 11612448, 6647424, 10899744, 145110016, 32376112, 58293408, 4020000, 14589728]
private def p89_1c1_15 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1024, 16, 0, 0, 0, 256, 0]
private def p89_2c1_15 : List ℕ := [32768, 0, 4224, 0, 1028, 262148, 0, 33348, 64, 2048, 21568, 8192, 2304, 32768, 576]
private def p89_3c1_15 : List ℕ := [39160992, 540830464, 127300096, 28250112, 11682336, 80126528, 162212096, 107155968, 110704712, 20924736, 49159680, 14113512, 4230664, 31905280, 10756352]
private def p89_1c1_16 : List ℕ := [0, 0, 0, 4, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_16 : List ℕ := [1310720, 36864, 256, 1024, 131104, 8, 8, 0, 8, 256, 0, 327680, 32776, 2, 8194]
private def p89_3c1_16 : List ℕ := [10755648, 5530624, 339208736, 33855552, 5365376, 179897408, 121415168, 5935936, 1344123392, 24424512, 2592480, 11368192, 34944896, 337340928, 143445200]
private def p89_1c1_17 : List ℕ := [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0]
private def p89_2c1_17 : List ℕ := [0, 32, 10816, 16448, 0, 528464, 263168, 0, 6144, 96, 0, 0, 0, 1536, 0]
private def p89_3c1_17 : List ℕ := [92536128, 160810132, 2050820, 111083904, 545393692, 30327192, 5328256, 4517640, 37037632, 76352512, 13307280, 34269712, 408857345, 9455920, 123307136]
private def p89_1c1_18 : List ℕ := [0, 0, 0, 256, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_18 : List ℕ := [40960, 263168, 16384, 65536, 6144, 512, 512, 0, 512, 16384, 0, 10240, 1536, 128, 384]
private def p89_3c1_18 : List ℕ := [146737554, 72030720, 17316480, 23067330, 3676226, 24818560, 20727008, 1941824, 45377312, 33290096, 18108944, 590063204, 4064272, 61667776, 40842500]
private def p89_1c1_19 : List ℕ := [0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1024]
private def p89_2c1_19 : List ℕ := [576, 8192, 0, 0, 320, 0, 0, 524288, 8320, 4224, 65536, 144, 80, 67584, 8208]
private def p89_3c1_19 : List ℕ := [17247744, 50957440, 272731136, 1370648, 34953736, 95708672, 18704296, 1089214560, 18949760, 1593888, 157645320, 21080960, 43328640, 16004128, 11159680]
private def p89_1c1_20 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_20 : List ℕ := [16384, 0, 0, 21120, 128, 0, 67716, 1028, 33024, 1048580, 1152, 4096, 65536, 8256, 16384]
private def p89_3c1_20 : List ℕ := [314967552, 42092800, 31468800, 7367808, 208921857, 11545920, 14126592, 46490000, 51050512, 19073792, 74005008, 78741888, 190575424, 14866944, 47774864]
private def p89_1c1_21 : List ℕ := [0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_21 : List ℕ := [1025, 2176, 4096, 2048, 32, 128, 32768, 2112, 1536, 32776, 264, 768, 8, 384, 2]
private def p89_3c1_21 : List ℕ := [679629824, 24769072, 39146560, 10818080, 70894848, 4633632, 147935744, 8165216, 16752160, 291771952, 4189408, 178553984, 24012096, 71542528, 14420288]
private def p89_1c1_22 : List ℕ := [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_22 : List ℕ := [384, 272, 512, 256, 8192, 16, 4096, 16640, 192, 4097, 2080, 131104, 2048, 48, 512]
private def p89_3c1_22 : List ℕ := [86067296, 46070852, 148748292, 74724928, 10237440, 72641792, 1192454656, 51589740, 11395588, 40807040, 6844812, 22597640, 3345408, 78311552, 10268928]
private def p89_1c1_23 : List ℕ := [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0]
private def p89_2c1_23 : List ℕ := [0, 512, 42048, 1152, 0, 70912, 18432, 0, 98304, 1536, 0, 0, 0, 24576, 0]
private def p89_3c1_23 : List ℕ := [347882880, 147742016, 13685952, 548221314, 123658752, 333789824, 4350562, 3891970, 2018048, 22392960, 136276800, 131054912, 33240080, 3648704, 77621440]
private def p89_1c1_24 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 4, 0, 0, 0, 0]
private def p89_2c1_24 : List ℕ := [1024, 67584, 16384, 8256, 2048, 512, 132096, 98304, 0, 0, 12288, 256, 512, 0, 128]
private def p89_3c1_24 : List ℕ := [9182272, 83830400, 52746384, 12264728, 284083848, 3884672, 25122824, 104120832, 146007312, 275507248, 549754880, 157409040, 87794080, 36510016, 24061024]
private def p89_1c1_25 : List ℕ := [0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 128, 0, 32]
private def p89_2c1_25 : List ℕ := [4112, 256, 0, 0, 20480, 0, 0, 16384, 260, 132, 2048, 1028, 5120, 2112, 525312]
private def p89_3c1_25 : List ℕ := [10462848, 5858368, 30663200, 13177920, 1977120, 1084756704, 4378112, 303429296, 36824080, 15543552, 47504528, 3139744, 35358784, 177166464, 29800976]
private def p89_1c1_26 : List ℕ := [0, 0, 0, 16, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_26 : List ℕ := [2560, 147456, 1024, 4096, 524416, 32, 32, 0, 32, 1024, 0, 640, 131104, 8, 32776]
private def p89_3c1_26 : List ℕ := [43022592, 5320720, 2130344, 114379048, 21461504, 1583912, 148970112, 23743744, 5165568, 13771048, 10369920, 45472768, 139779584, 6531712, 573780800]
private def p89_1c1_27 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_27 : List ℕ := [65536, 0, 0, 68104, 512, 0, 8848, 4112, 1088, 2064, 4608, 16384, 262144, 272, 65536]
private def p89_3c1_27 : List ℕ := [180364288, 17449984, 90765056, 25278976, 29595204, 11564816, 56473616, 46559300, 204161108, 74985088, 8326464, 45091072, 24431888, 55267332, 6632004]
private def p89_1c1_28 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 16, 0, 0, 0, 0]
private def p89_2c1_28 : List ℕ := [4096, 8320, 65536, 33024, 8192, 2048, 528384, 393216, 0, 0, 49152, 1024, 2048, 0, 512]
private def p89_3c1_28 : List ℕ := [18387968, 334208032, 208889408, 26394528, 1102666336, 15473184, 14414946, 405969936, 13096384, 3653826, 52318338, 88704128, 275715712, 3306848, 77378944]
private def p89_1c1_29 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 64, 0, 0, 0, 0]
private def p89_2c1_29 : List ℕ := [16384, 33280, 262144, 1088, 32768, 8192, 17408, 1048832, 0, 0, 131104, 4096, 8192, 0, 2048]
private def p89_3c1_29 : List ℕ := [35821568, 95400320, 558868736, 70926496, 83209088, 53246208, 39580680, 14053440, 52123520, 6230792, 8045064, 345383936, 20998784, 13161888, 39049760]
private def p89_1c1_30 : List ℕ := [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_30 : List ℕ := [48, 4128, 131072, 32, 1024, 4096, 512, 2080, 16400, 768, 260, 16388, 256, 4100, 64]
private def p89_3c1_30 : List ℕ := [12093056, 16256896, 90190432, 42895040, 41761152, 32334144, 149580864, 8177409, 28675136, 608949504, 34855248, 145625472, 77581888, 17125392, 288747920]
private def p89_1c1_31 : List ℕ := [0, 0, 128, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_31 : List ℕ := [768, 8193, 2304, 32768, 6144, 147456, 256, 0, 2048, 65536, 0, 131200, 1536, 512, 262400]
private def p89_3c1_31 : List ℕ := [24715796, 304288276, 2173704, 1084420620, 156275840, 70911016, 42968272, 136836368, 5018656, 17634512, 88376992, 8547328, 47715488, 152192256, 22933544]
private def p89_1c1_32 : List ℕ := [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_32 : List ℕ := [8200, 1032, 32768, 8, 256, 1024, 128, 520, 12288, 262208, 65, 6144, 64, 3072, 16]
private def p89_3c1_32 : List ℕ := [3285280, 4195232, 35435520, 11018528, 27274816, 28389776, 42111504, 10756896, 33370384, 186168448, 26694660, 36471872, 57125776, 547178500, 81619556]
private def p89_1c1_33 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 512, 0, 0, 0, 0]
private def p89_2c1_33 : List ℕ := [131072, 4224, 1024, 8704, 262144, 32, 139264, 6144, 0, 0, 768, 32768, 65536, 0, 16384]
private def p89_3c1_33 : List ℕ := [4119296, 82927144, 171774984, 11938048, 28433416, 22399520, 10610752, 31726592, 416185736, 32549186, 54272896, 10724416, 8680450, 105094498, 270475520]
private def p89_1c1_34 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 8, 256, 0, 0, 0, 2, 0]
private def p89_2c1_34 : List ℕ := [256, 0, 2080, 0, 16448, 2112, 0, 9536, 1024, 32768, 279584, 64, 36864, 524288, 9216]
private def p89_3c1_34 : List ℕ := [68874816, 24052480, 1078740032, 7589904, 150202384, 36924416, 110794064, 102311040, 17864320, 5703680, 48685072, 19347584, 41751040, 72131712, 31530048]
private def p89_1c1_35 : List ℕ := [0, 0, 1, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_35 : List ℕ := [8194, 131088, 4112, 524288, 65552, 263168, 4096, 0, 16, 512, 0, 3072, 16388, 4, 6144]
private def p89_3c1_35 : List ℕ := [123676640, 541614688, 3533856, 145580288, 284806144, 6433616, 14635264, 3906432, 28943360, 113741408, 1110592, 35291552, 75459296, 8676928, 94374560]
private def p89_1c1_36 : List ℕ := [0, 0, 32, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_36 : List ℕ := [262208, 2560, 576, 8192, 1536, 36864, 64, 0, 512, 16384, 0, 98304, 384, 128, 65600]
private def p89_3c1_36 : List ℕ := [8277124, 80528388, 76663168, 272159360, 39134464, 53890056, 27609348, 38532356, 809312008, 84077868, 22634656, 3708928, 11945248, 240062400, 5737480]
private def p89_1c1_37 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 32, 0, 0, 0, 512, 0]
private def p89_2c1_37 : List ℕ := [32, 0, 8448, 0, 2056, 524296, 0, 66696, 128, 4096, 43136, 8, 4608, 65536, 1152]
private def p89_3c1_37 : List ℕ := [78321984, 1080612864, 168527936, 54142080, 23364672, 15096192, 286693888, 214311936, 20181136, 38705280, 98319360, 28227024, 8461328, 13503488, 21512704]
private def p89_1c1_38 : List ℕ := [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def p89_2c1_38 : List ℕ := [0, 64, 21632, 144, 0, 1056928, 2304, 0, 12288, 192, 0, 0, 0, 3072, 0]
private def p89_3c1_38 : List ℕ := [179831936, 19777832, 2005512, 213783296, 17307832, 60588880, 10591008, 9035280, 74009760, 150608896, 26614560, 67229344, 549344802, 18895464, 179521800]
private def p89_1c1_39 : List ℕ := [0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1]
private def p89_2c1_39 : List ℕ := [1152, 16384, 0, 0, 640, 0, 0, 512, 16640, 8448, 64, 288, 160, 135168, 16416]
private def p89_3c1_39 : List ℕ := [957440, 33790720, 8853504, 514160, 2831376, 174648320, 1774416, 31470016, 37899520, 3187776, 46920752, 33777408, 69888256, 32008256, 18127104]
private def p89_1c1_40 : List ℕ := [0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_40 : List ℕ := [2050, 258, 8192, 4096, 64, 256, 65536, 4224, 3072, 65552, 528, 1536, 16, 768, 4]
private def p89_3c1_40 : List ℕ := [1342474248, 47425640, 11217024, 21619784, 141265664, 7171136, 295609472, 15265992, 8350784, 46804128, 8245761, 344531200, 47893184, 136796672, 28807824]
private def p89_1c1_41 : List ℕ := [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0]
private def p89_2c1_41 : List ℕ := [0, 1024, 82049, 2304, 0, 10816, 36864, 0, 196608, 3072, 0, 0, 0, 49152, 0]
private def p89_3c1_41 : List ℕ := [678992642, 27146896, 18954640, 23225092, 113132560, 128874752, 316612, 7783940, 4003344, 43737856, 272553600, 255821440, 32933924, 7289220, 142666112]
private def p89_1c1_42 : List ℕ := [0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 256, 0, 64]
private def p89_2c1_42 : List ℕ := [36, 512, 0, 0, 40960, 0, 0, 32768, 520, 264, 4096, 9, 10240, 4224, 1050624]
private def p89_3c1_42 : List ℕ := [20925696, 11585728, 17045696, 26061072, 3954240, 5981792, 4039936, 606858592, 48494624, 30694080, 95009056, 6279488, 70717568, 348044544, 59601952]
private def p89_1c1_43 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_43 : List ℕ := [64, 0, 0, 136208, 1024, 0, 17696, 8224, 2176, 4128, 9216, 16, 524288, 544, 131072]
private def p89_3c1_43 : List ℕ := [360728576, 32803840, 13575809, 45841664, 59190408, 989280, 37486624, 93118600, 5865640, 143681792, 16652928, 90182144, 48863776, 9920520, 13264008]
private def p89_1c1_44 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 128, 0, 0, 0, 0]
private def p89_2c1_44 : List ℕ := [32768, 66560, 524288, 2176, 65536, 16384, 34816, 1536, 0, 0, 192, 8192, 16384, 0, 4096]
private def p89_3c1_44 : List ℕ := [4567040, 54552320, 44519936, 137398720, 32265984, 72954368, 7893008, 24962688, 104247040, 12461584, 15697104, 673998848, 8459520, 26323776, 69715008]
private def p89_1c1_45 : List ℕ := [0, 0, 256, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_45 : List ℕ := [1536, 16386, 514, 65536, 12288, 32896, 512, 0, 4096, 131072, 0, 262400, 3072, 1024, 524800]
private def p89_3c1_45 : List ℕ := [15885356, 71902280, 4273716, 22406168, 44181792, 137105744, 69167520, 273672736, 9971808, 33172896, 176753984, 4517888, 28338504, 304368136, 20713552]
private def p89_1c1_46 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1024, 0, 0, 0, 0]
private def p89_2c1_46 : List ℕ := [128, 8448, 2048, 17408, 524288, 64, 278528, 12288, 0, 0, 1536, 32, 131072, 0, 32768]
private def p89_3c1_46 : List ℕ := [8238592, 161662032, 7641362, 22823938, 56866832, 518336, 4386976, 63453184, 27458320, 52521604, 108545792, 21448832, 17360900, 8960708, 540951040]
private def p89_1c1_47 : List ℕ := [0, 0, 2, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_47 : List ℕ := [16388, 262176, 36, 1048576, 131104, 2304, 8192, 0, 32, 1024, 0, 6144, 32776, 8, 12288]
private def p89_3c1_47 : List ℕ := [180260808, 9880832, 6920328, 289064448, 32872512, 3434656, 29254152, 7812864, 57755712, 223290560, 2221184, 45429568, 16733648, 17321104, 138442048]
private def p89_1c1_48 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 2, 64, 0, 0, 0, 1024, 0]
private def p89_2c1_48 : List ℕ := [64, 0, 520, 0, 4112, 528, 0, 133392, 256, 8192, 86272, 16, 9216, 131072, 2304]
private def p89_3c1_48 : List ℕ := [22459024, 14528640, 336761104, 104091904, 45943296, 11327232, 573355024, 428623872, 40100256, 69026048, 196638720, 6146976, 16726144, 26941472, 9454608]
private def p89_1c1_49 : List ℕ := [0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 8, 0, 2]
private def p89_2c1_49 : List ℕ := [2304, 32768, 0, 0, 1280, 0, 0, 1024, 33280, 16896, 128, 576, 320, 270336, 32832]
private def p89_3c1_49 : List ℕ := [1914880, 538096, 17707008, 1028320, 5662752, 349296640, 3548832, 62940032, 75799040, 6375552, 93841504, 67554816, 139776512, 64016512, 36254208]
private def p89_1c1_50 : List ℕ := [128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0]
private def p89_2c1_50 : List ℕ := [0, 2048, 164098, 514, 0, 21632, 8224, 0, 393216, 6144, 0, 0, 0, 98304, 0]
private def p89_3c1_50 : List ℕ := [16463364, 16563488, 37647264, 45402120, 25036832, 257741316, 625036, 15567880, 7998500, 87213696, 545107200, 176262400, 15560776, 14576393, 272755456]
private def p89_1c1_51 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_51 : List ℕ := [128, 0, 0, 270369, 2048, 0, 2640, 16448, 4352, 8256, 18432, 32, 1048576, 1088, 262144]
private def p89_3c1_51 : List ℕ := [50696192, 46742528, 27020610, 91159296, 17766672, 1974466, 74969154, 186237200, 3346768, 19059200, 33305856, 12674048, 72574016, 17744912, 20239632]
private def p89_1c1_52 : List ℕ := [0, 0, 512, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_52 : List ℕ := [3072, 32772, 1028, 131072, 16388, 65792, 1024, 0, 8192, 262144, 0, 524800, 4097, 2048, 1536]
private def p89_3c1_52 : List ℕ := [31181176, 135420048, 8547432, 44812336, 88036064, 274211488, 138335040, 10736704, 11428096, 62022528, 286431872, 8888392, 56595128, 539564048, 33026216]
private def p89_1c1_53 : List ℕ := [0, 0, 4, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_53 : List ℕ := [32776, 524352, 72, 1024, 262208, 4608, 8, 0, 64, 2048, 0, 12288, 65552, 16, 24576]
private def p89_3c1_53 : List ℕ := [25141136, 10329088, 13775152, 41520128, 15437952, 6867265, 54316048, 15625728, 111319168, 312428928, 4442368, 7014016, 20890528, 33594144, 273739904]
private def p89_1c1_54 : List ℕ := [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 16, 0, 4]
private def p89_2c1_54 : List ℕ := [4608, 32, 0, 0, 2560, 0, 0, 2048, 66560, 33792, 256, 1152, 640, 540672, 65664]
private def p89_3c1_54 : List ℕ := [3436736, 797800, 34889984, 1794624, 2940992, 698576904, 2905408, 108849024, 17314880, 6462720, 185554128, 924688, 277456896, 94462224, 71984384]
private def p89_1c1_55 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_55 : List ℕ := [256, 0, 0, 540738, 2, 0, 5280, 32896, 8704, 16512, 36864, 64, 1024, 2176, 256]
private def p89_3c1_55 : List ℕ := [101097616, 89292800, 54041220, 182318592, 35369584, 3948932, 149938308, 104170016, 2435776, 35956768, 33073664, 25274404, 145107092, 903712, 36278820]
private def p89_1c1_56 : List ℕ := [0, 0, 8, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_56 : List ℕ := [65552, 1048704, 144, 2048, 384, 9216, 16, 0, 128, 4096, 0, 24576, 96, 32, 16400]
private def p89_3c1_56 : List ℕ := [12551968, 20396160, 27550304, 83040256, 9914624, 13734530, 108632096, 14482432, 222372226, 624722754, 6788608, 4595456, 36540736, 65026656, 9822976]
private def p89_1c1_57 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_57 : List ℕ := [512, 0, 0, 33412, 4, 0, 2372, 65792, 17408, 33024, 73728, 128, 2048, 4352, 512]
private def p89_3c1_57 : List ℕ := [34504992, 173869312, 41006344, 96332800, 45585632, 5801736, 297780488, 208340032, 2775424, 4837440, 66147328, 8626248, 283925800, 1283392, 70985544]
private def p89_1c1_58 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_58 : List ℕ := [1024, 0, 0, 66824, 8, 0, 4744, 576, 34816, 66048, 131080, 256, 4096, 8704, 1024]
private def p89_3c1_58 : List ℕ := [64817728, 71049728, 14936592, 158865536, 82786752, 9507344, 54759952, 14223488, 5550848, 9674880, 81987584, 16204432, 565755472, 2566784, 141447056]
private def p89_1c1_59 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_59 : List ℕ := [0, 32752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_3c1_59 : List ℕ := [196512, 139196, 536608768, 131008, 4192256, 16769024, 2096128, 8515520, 67141600, 3144192, 1064440, 67092472, 1048064, 16785400, 262016]
private def p89_1c1_60 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 512, 8, 0, 0, 0, 128, 0]
private def p89_2c1_60 : List ℕ := [16384, 0, 2112, 0, 514, 131074, 0, 20768, 32, 1024, 1058848, 4096, 1152, 16384, 288]
private def p89_3c1_60 : List ℕ := [19711504, 279061760, 65746176, 31942144, 542449936, 40128768, 366179456, 66154752, 55352356, 10462368, 26151936, 7089508, 136267524, 15952640, 38916224]
private def p89_1c1_61 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 256, 4, 0, 0, 0, 64, 0]
private def p89_2c1_61 : List ℕ := [8192, 0, 66560, 0, 257, 67584, 0, 10384, 16, 512, 529424, 2048, 576, 8192, 144]
private def p89_3c1_61 : List ℕ := [10248776, 144771200, 34052160, 32740096, 274369160, 95524992, 183220736, 33077376, 28724242, 38769232, 13075968, 70686354, 68919810, 8238336, 153741312]
private def p89_1c1_62 : List ℕ := [0, 0, 0, 2, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_62 : List ℕ := [655360, 18432, 128, 512, 98304, 4, 4, 0, 4, 128, 0, 163840, 24576, 1, 6144]
private def p89_3c1_62 : List ℕ := [7735968, 36303360, 169604368, 16927776, 3992768, 89948704, 60707584, 4016032, 706123776, 29505312, 1427248, 6273632, 17799968, 445359360, 105326152]
private def p89_1c1_63 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 128, 2, 0, 0, 0, 32, 0]
private def p89_2c1_63 : List ℕ := [4096, 0, 33280, 0, 1152, 33792, 0, 5192, 8, 256, 264712, 1024, 524320, 4096, 131080]
private def p89_3c1_63 : List ℕ := [5198080, 73433664, 17026080, 16370048, 204268864, 47762496, 91610368, 83614784, 15426561, 19925024, 14922496, 35361600, 51230976, 12765696, 82110976]
private def p89_1c1_64 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0]
private def p89_2c1_64 : List ℕ := [0, 16, 529440, 8224, 0, 280608, 131584, 0, 3072, 48, 0, 0, 0, 768, 0]
private def p89_3c1_64 : List ℕ := [49412256, 113947208, 2077568, 189694144, 289469964, 82501708, 3712192, 2258820, 26903328, 306480640, 6653640, 554267656, 208621952, 6824088, 63225664]
private def p89_1c1_65 : List ℕ := [0, 0, 0, 1, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_65 : List ℕ := [327680, 9216, 64, 256, 49152, 2, 2, 0, 4096, 131072, 0, 81920, 12288, 1024, 3072]
private def p89_3c1_65 : List ℕ := [3998992, 18151680, 85866624, 8463888, 10413648, 46055168, 30353792, 6888064, 353585920, 31521680, 143790736, 3169568, 27765136, 490984064, 57379364]
private def p89_1c1_66 : List ℕ := [0, 0, 0, 128, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_66 : List ℕ := [20480, 131584, 8192, 32768, 3072, 256, 256, 0, 256, 8192, 0, 5120, 768, 64, 192]
private def p89_3c1_66 : List ℕ := [73630793, 36015360, 8658240, 564979008, 1840160, 12409280, 15767584, 34639968, 31597200, 33545080, 46784776, 295097106, 3080200, 33061024, 20683266]
private def p89_1c1_67 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 64, 1, 0, 0, 0, 16, 0]
private def p89_2c1_67 : List ℕ := [2048, 0, 16640, 0, 131584, 16896, 0, 2596, 4, 128, 132356, 512, 294912, 2048, 73728]
private def p89_3c1_67 : List ℕ := [12031616, 36782336, 8513040, 8185024, 107374752, 23881248, 45805184, 45999648, 141866496, 12091392, 7985280, 20038944, 26925568, 40444928, 175469696]
private def p89_1c1_68 : List ℕ := [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 512]
private def p89_2c1_68 : List ℕ := [288, 4096, 0, 0, 160, 0, 0, 262144, 4160, 2112, 32768, 72, 40, 33792, 4104]
private def p89_3c1_68 : List ℕ := [9671936, 25478720, 136365568, 69079688, 17485056, 47854336, 14207632, 545196816, 45109056, 68397072, 212983040, 10802496, 25856576, 16910608, 6627904]
private def p89_1c1_69 : List ℕ := [1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0]
private def p89_2c1_69 : List ℕ := [0, 8, 264720, 4112, 0, 140304, 65792, 0, 1049600, 16400, 0, 0, 0, 262400, 0]
private def p89_3c1_69 : List ℕ := [58244176, 56973604, 5362048, 94847072, 145787140, 309559332, 1856096, 35261088, 13517168, 155336448, 25401668, 285518340, 106669120, 36950092, 32202368]
private def p89_1c1_70 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_70 : List ℕ := [8192, 0, 0, 10560, 64, 0, 33858, 514, 278528, 528384, 576, 2048, 32768, 69632, 8192]
private def p89_3c1_70 : List ℕ := [165868288, 21046400, 83858560, 3683904, 104723968, 74945184, 7063296, 33873024, 25541632, 10060928, 578867968, 41467072, 95877248, 15817984, 24034816]
private def p89_1c1_71 : List ℕ := [0, 0, 0, 1024, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_71 : List ℕ := [163840, 4608, 32, 262144, 24576, 1, 2048, 0, 2048, 65536, 0, 40960, 6144, 512, 1536]
private def p89_3c1_71 : List ℕ := [43922056, 278428288, 59702336, 71308040, 11495208, 23551616, 15700928, 3444032, 177316992, 32529864, 71895368, 12065424, 15454664, 245623040, 29082706]
private def p89_1c1_72 : List ℕ := [0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_72 : List ℕ := [1536, 1088, 2048, 1024, 16, 64, 16384, 1056, 768, 16388, 132, 524416, 4, 192, 1]
private def p89_3c1_72 : List ℕ := [339814912, 12400912, 561455120, 13826304, 35447424, 289519104, 208644096, 4082608, 11520272, 145935104, 2094704, 89276992, 12006048, 36557312, 7210144]
private def p89_1c1_73 : List ℕ := [0, 0, 0, 64, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_73 : List ℕ := [10240, 589824, 4096, 16384, 1536, 128, 128, 0, 128, 4096, 0, 2560, 384, 32, 96]
private def p89_3c1_73 : List ℕ := [37864484, 20234816, 8521376, 284585632, 952832, 6335648, 41421840, 19481616, 17370696, 50318776, 23662592, 148334601, 1548288, 16923536, 10343680]
private def p89_1c1_74 : List ℕ := [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_74 : List ℕ := [192, 136, 256, 128, 4096, 8, 2048, 8320, 65600, 3072, 1040, 65552, 1024, 16400, 256]
private def p89_3c1_74 : List ℕ := [45129776, 23035426, 91405186, 37362464, 139794944, 53613952, 596227328, 28451876, 5701888, 20534528, 138888772, 11822852, 303515136, 41251904, 80595072]
private def p89_1c1_75 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 32, 1024, 0, 0, 0, 8, 0]
private def p89_2c1_75 : List ℕ := [1024, 0, 8320, 0, 65792, 8448, 0, 34050, 2, 64, 70272, 256, 147456, 1024, 36864]
private def p89_3c1_75 : List ℕ := [7063872, 87563392, 21025544, 12542528, 55783504, 12464656, 158102848, 123613968, 70933248, 6045696, 16569408, 10281488, 13986816, 20222464, 87865856]
private def p89_1c1_76 : List ℕ := [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0]
private def p89_2c1_76 : List ℕ := [0, 256, 21024, 576, 0, 35456, 9216, 0, 49152, 768, 0, 0, 0, 12288, 0]
private def p89_3c1_76 : List ℕ := [182325952, 73871008, 6842976, 284918817, 61894880, 166894912, 36828944, 2472064, 286082432, 551997504, 68727936, 67623584, 50158088, 73092704, 47195232]
private def p89_1c1_77 : List ℕ := [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 256]
private def p89_2c1_77 : List ℕ := [144, 2048, 0, 0, 80, 0, 0, 131072, 2080, 1056, 16384, 36, 20, 16896, 2052]
private def p89_3c1_77 : List ℕ := [71912064, 12739360, 68182784, 104244288, 9266560, 23927168, 16159744, 276807040, 23668096, 36311040, 111207808, 22170272, 281232672, 8733696, 70390048]
private def p89_1c1_78 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 2, 0, 0, 0, 0]
private def p89_2c1_78 : List ℕ := [512, 33792, 8192, 69632, 1024, 256, 1114112, 49152, 0, 0, 6144, 128, 256, 0, 64]
private def p89_3c1_78 : List ℕ := [15071776, 645600064, 30565448, 22901388, 143614020, 2073344, 12692420, 52060416, 73134664, 141945880, 274877440, 81324680, 44290064, 18287760, 12128768]
private def p89_1c1_79 : List ℕ := [512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0]
private def p89_2c1_79 : List ℕ := [0, 8192, 132360, 2056, 0, 70152, 32896, 0, 524800, 8200, 0, 0, 0, 131200, 0]
private def p89_3c1_79 : List ℕ := [29171216, 32711810, 136833216, 47456288, 73941634, 158971922, 1452080, 19759424, 23543984, 78454272, 12966944, 159532288, 53596576, 22671396, 16166688]
private def p89_1c1_80 : List ℕ := [0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 64, 0, 16]
private def p89_2c1_80 : List ℕ := [18432, 128, 0, 0, 10240, 0, 0, 8192, 130, 66, 1024, 4608, 2560, 1056, 262656]
private def p89_3c1_80 : List ℕ := [5231424, 3191200, 36849664, 7178496, 988560, 578667568, 11621632, 151714648, 68719112, 8557824, 23752264, 1569872, 17679392, 101160000, 14900488]
private def p89_1c1_81 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_81 : List ℕ := [4096, 0, 0, 5280, 32, 0, 16929, 2304, 139264, 264192, 524320, 1024, 16384, 34816, 4096]
private def p89_3c1_81 : List ℕ := [217086336, 14846464, 42977344, 10750496, 320666368, 37505344, 146068352, 23224896, 12770816, 5030464, 290220032, 54271584, 115014720, 7908992, 28786432]
private def p89_1c1_82 : List ℕ := [0, 0, 0, 8, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_82 : List ℕ := [525312, 73728, 512, 2048, 262208, 16, 16, 0, 16, 512, 0, 131328, 65552, 4, 16388]
private def p89_3c1_82 : List ℕ := [21511296, 11044872, 136535632, 59293840, 10730752, 72592528, 108154112, 11871872, 539715584, 15278224, 5184960, 22736384, 69889792, 137549056, 286890400]
private def p89_1c1_83 : List ℕ := [0, 0, 0, 512, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_83 : List ℕ := [81920, 2304, 32768, 131072, 12288, 1024, 1024, 0, 1024, 32768, 0, 20480, 3072, 256, 768]
private def p89_3c1_83 : List ℕ := [290330916, 141834304, 30440704, 44038532, 7319700, 49506112, 7915968, 1722016, 89182528, 33033956, 35947684, 106646856, 8120356, 122942528, 81682953]
private def p89_1c1_84 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_84 : List ℕ := [32768, 0, 0, 42240, 256, 0, 135432, 2056, 544, 1032, 2304, 8192, 131072, 136, 32768]
private def p89_3c1_84 : List ℕ := [627838976, 84185600, 45906560, 14735616, 283167490, 5798784, 28253184, 23279650, 102096930, 38016576, 4163232, 156959744, 79308416, 27637760, 20089120]
private def p89_1c1_85 : List ℕ := [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_85 : List ℕ := [768, 544, 1024, 512, 16384, 32, 8192, 528, 384, 8194, 66, 262208, 4096, 96, 1024]
private def p89_3c1_85 : List ℕ := [171086528, 22969480, 280727560, 6913152, 18378752, 144759552, 104322048, 2565336, 22791176, 81614080, 1112856, 44933264, 6166784, 156623104, 20406848]
private def p89_1c1_86 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 8, 0, 0, 0, 0]
private def p89_2c1_86 : List ℕ := [2048, 135168, 32768, 16512, 4096, 1024, 264192, 196608, 0, 0, 24576, 512, 1024, 0, 256]
private def p89_3c1_86 : List ℕ := [9980032, 167660800, 105492768, 13721296, 568102192, 7769344, 15591985, 203525376, 6941216, 10213472, 26226720, 312721952, 142050112, 1751680, 39737536]
private def p89_1c1_87 : List ℕ := [0, 0, 0, 32, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c1_87 : List ℕ := [5120, 294912, 2048, 8192, 1048832, 64, 64, 0, 64, 2048, 0, 1280, 262208, 16, 65552]
private def p89_3c1_87 : List ℕ := [18969088, 10641440, 4260688, 142292816, 42398976, 3167824, 20710920, 43278856, 9217568, 25429592, 16023552, 74176512, 11254784, 12785032, 1080485504]
private def p89_1c1_88 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 32, 0, 0, 0, 0]
private def p89_2c1_88 : List ℕ := [8192, 16640, 131072, 544, 16384, 4096, 8704, 786432, 0, 0, 98304, 2048, 4096, 0, 1024]
private def p89_3c1_88 : List ℕ := [26295296, 64731200, 413586560, 36020032, 58373568, 30815360, 28698884, 811939872, 26061760, 3115396, 104636676, 174788096, 14691648, 6580944, 20572944]
private def p89_1c1At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_1c1_88 else p89_1c1_87) else p89_1c1_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_1c1_85 else p89_1c1_84) else p89_1c1_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_1c1_82 else p89_1c1_81) else p89_1c1_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_1c1_79 else p89_1c1_78) else p89_1c1_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_1c1_76 else p89_1c1_75) else p89_1c1_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_1c1_73 else p89_1c1_72) else p89_1c1_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_1c1_70 else p89_1c1_69) else p89_1c1_68) else (if Nat.ble 67 i then p89_1c1_67 else p89_1c1_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_1c1_65 else p89_1c1_64) else p89_1c1_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_1c1_62 else p89_1c1_61) else p89_1c1_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_1c1_59 else p89_1c1_58) else p89_1c1_57) else (if Nat.ble 56 i then p89_1c1_56 else p89_1c1_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_1c1_54 else p89_1c1_53) else p89_1c1_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_1c1_51 else p89_1c1_50) else p89_1c1_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_1c1_48 else p89_1c1_47) else p89_1c1_46) else (if Nat.ble 45 i then p89_1c1_45 else p89_1c1_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_1c1_43 else p89_1c1_42) else p89_1c1_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_1c1_40 else p89_1c1_39) else p89_1c1_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_1c1_37 else p89_1c1_36) else p89_1c1_35) else (if Nat.ble 34 i then p89_1c1_34 else p89_1c1_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_1c1_32 else p89_1c1_31) else p89_1c1_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_1c1_29 else p89_1c1_28) else p89_1c1_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_1c1_26 else p89_1c1_25) else p89_1c1_24) else (if Nat.ble 23 i then p89_1c1_23 else p89_1c1_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_1c1_21 else p89_1c1_20) else p89_1c1_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_1c1_18 else p89_1c1_17) else p89_1c1_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_1c1_15 else p89_1c1_14) else p89_1c1_13) else (if Nat.ble 12 i then p89_1c1_12 else p89_1c1_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_1c1_10 else p89_1c1_9) else p89_1c1_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_1c1_7 else p89_1c1_6) else p89_1c1_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_1c1_4 else p89_1c1_3) else p89_1c1_2) else (if Nat.ble 1 i then p89_1c1_1 else p89_1c1_0))))))
private def p89_2c1At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_2c1_88 else p89_2c1_87) else p89_2c1_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_2c1_85 else p89_2c1_84) else p89_2c1_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_2c1_82 else p89_2c1_81) else p89_2c1_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_2c1_79 else p89_2c1_78) else p89_2c1_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_2c1_76 else p89_2c1_75) else p89_2c1_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_2c1_73 else p89_2c1_72) else p89_2c1_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_2c1_70 else p89_2c1_69) else p89_2c1_68) else (if Nat.ble 67 i then p89_2c1_67 else p89_2c1_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_2c1_65 else p89_2c1_64) else p89_2c1_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_2c1_62 else p89_2c1_61) else p89_2c1_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_2c1_59 else p89_2c1_58) else p89_2c1_57) else (if Nat.ble 56 i then p89_2c1_56 else p89_2c1_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_2c1_54 else p89_2c1_53) else p89_2c1_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_2c1_51 else p89_2c1_50) else p89_2c1_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_2c1_48 else p89_2c1_47) else p89_2c1_46) else (if Nat.ble 45 i then p89_2c1_45 else p89_2c1_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_2c1_43 else p89_2c1_42) else p89_2c1_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_2c1_40 else p89_2c1_39) else p89_2c1_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_2c1_37 else p89_2c1_36) else p89_2c1_35) else (if Nat.ble 34 i then p89_2c1_34 else p89_2c1_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_2c1_32 else p89_2c1_31) else p89_2c1_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_2c1_29 else p89_2c1_28) else p89_2c1_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_2c1_26 else p89_2c1_25) else p89_2c1_24) else (if Nat.ble 23 i then p89_2c1_23 else p89_2c1_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_2c1_21 else p89_2c1_20) else p89_2c1_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_2c1_18 else p89_2c1_17) else p89_2c1_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_2c1_15 else p89_2c1_14) else p89_2c1_13) else (if Nat.ble 12 i then p89_2c1_12 else p89_2c1_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_2c1_10 else p89_2c1_9) else p89_2c1_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_2c1_7 else p89_2c1_6) else p89_2c1_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_2c1_4 else p89_2c1_3) else p89_2c1_2) else (if Nat.ble 1 i then p89_2c1_1 else p89_2c1_0))))))
private def p89_3c1At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_3c1_88 else p89_3c1_87) else p89_3c1_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_3c1_85 else p89_3c1_84) else p89_3c1_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_3c1_82 else p89_3c1_81) else p89_3c1_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_3c1_79 else p89_3c1_78) else p89_3c1_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_3c1_76 else p89_3c1_75) else p89_3c1_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_3c1_73 else p89_3c1_72) else p89_3c1_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_3c1_70 else p89_3c1_69) else p89_3c1_68) else (if Nat.ble 67 i then p89_3c1_67 else p89_3c1_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_3c1_65 else p89_3c1_64) else p89_3c1_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_3c1_62 else p89_3c1_61) else p89_3c1_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_3c1_59 else p89_3c1_58) else p89_3c1_57) else (if Nat.ble 56 i then p89_3c1_56 else p89_3c1_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_3c1_54 else p89_3c1_53) else p89_3c1_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_3c1_51 else p89_3c1_50) else p89_3c1_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_3c1_48 else p89_3c1_47) else p89_3c1_46) else (if Nat.ble 45 i then p89_3c1_45 else p89_3c1_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_3c1_43 else p89_3c1_42) else p89_3c1_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_3c1_40 else p89_3c1_39) else p89_3c1_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_3c1_37 else p89_3c1_36) else p89_3c1_35) else (if Nat.ble 34 i then p89_3c1_34 else p89_3c1_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_3c1_32 else p89_3c1_31) else p89_3c1_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_3c1_29 else p89_3c1_28) else p89_3c1_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_3c1_26 else p89_3c1_25) else p89_3c1_24) else (if Nat.ble 23 i then p89_3c1_23 else p89_3c1_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_3c1_21 else p89_3c1_20) else p89_3c1_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_3c1_18 else p89_3c1_17) else p89_3c1_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_3c1_15 else p89_3c1_14) else p89_3c1_13) else (if Nat.ble 12 i then p89_3c1_12 else p89_3c1_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_3c1_10 else p89_3c1_9) else p89_3c1_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_3c1_7 else p89_3c1_6) else p89_3c1_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_3c1_4 else p89_3c1_3) else p89_3c1_2) else (if Nat.ble 1 i then p89_3c1_1 else p89_3c1_0))))))
private def p89_1c2_0 : List ℕ := [0, 0, 32, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0]
private def p89_2c2_0 : List ℕ := [192, 768, 136, 0, 524288, 3072, 128, 32768, 4096, 544, 16384, 0, 2048, 0, 8320]
private def p89_3c2_0 : List ℕ := [14735920, 17021120, 23039520, 140029952, 88199584, 63826720, 37362464, 73374240, 160756224, 87441792, 87405828, 14254208, 52282112, 6733828, 11420836]
private def p89_1c2_1 : List ℕ := [0, 0, 8, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0]
private def p89_2c2_1 : List ℕ := [48, 192, 4128, 0, 131072, 768, 32, 8192, 1024, 16512, 4096, 0, 512, 0, 2080]
private def p89_3c2_1 : List ℕ := [4756608, 8545792, 7872384, 36055552, 97641512, 33118728, 9356992, 24893960, 108051200, 30310464, 32594113, 3629056, 13332544, 1685504, 38769824]
private def p89_1c2_2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_2 : List ℕ := [1024, 4096, 0, 1024, 8320, 16384, 0, 2304, 65792, 0, 8448, 64, 0, 2, 34050]
private def p89_3c2_2 : List ℕ := [7194880, 24456256, 70270336, 821826864, 2569792, 78173824, 10413648, 156707600, 64200768, 281081344, 13414464, 127907650, 140122000, 50722064, 326967042]
private def p89_1c2_3 : List ℕ := [0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]
private def p89_2c2_3 : List ℕ := [768, 1025, 2052, 4, 2304, 4100, 16, 16400, 6144, 8208, 147456, 512, 256, 16, 0]
private def p89_3c2_3 : List ℕ := [28916240, 36012096, 3502096, 67932936, 35711752, 143000320, 11145768, 7202816, 156013824, 13418848, 4817480, 25208112, 43099280, 271469728, 154129424]
private def p89_1c2_4 : List ℕ := [16, 64, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_4 : List ℕ := [0, 0, 256, 33280, 21024, 0, 576, 0, 0, 1024, 33409, 67584, 9216, 133120, 0]
private def p89_3c2_4 : List ℕ := [48427588, 41405364, 5482785, 3959424, 6842976, 27277008, 564811268, 103829956, 47221984, 707844, 166894912, 14216192, 42233024, 9549312, 36141120]
private def p89_1c2_5 : List ℕ := [0, 0, 2, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0]
private def p89_2c2_5 : List ℕ := [8200, 32800, 1032, 0, 32768, 131200, 8, 2048, 256, 4128, 1024, 0, 128, 0, 16896]
private def p89_3c2_5 : List ℕ := [1713184, 4232576, 36685216, 428501504, 35173504, 8283776, 73902368, 6227584, 28060864, 146446096, 25507600, 60646912, 75649552, 605678336, 26477856]
private def p89_1c2_6 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 16, 2, 0, 0, 0, 0, 0, 0]
private def p89_2c2_6 : List ℕ := [144, 576, 2048, 69632, 0, 2304, 0, 1048704, 131088, 8192, 0, 528384, 0, 278528, 131072]
private def p89_3c2_6 : List ℕ := [81344640, 325378560, 12804864, 10458000, 1106688, 152836096, 104244288, 48438536, 14506880, 51219456, 19718536, 18014232, 11967488, 28993216, 12694912]
private def p89_1c2_7 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
private def p89_2c2_7 : List ℕ := [131072, 524288, 4224, 49152, 1024, 1024, 8704, 1024, 262144, 16896, 65536, 3072, 8256, 65600, 2050]
private def p89_3c2_7 : List ℕ := [15582496, 27678368, 82943520, 8007200, 172839424, 101280896, 11938048, 89253888, 78625856, 11066496, 274982944, 42754624, 14606496, 31832288, 27530242]
private def p89_1c2_8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16]
private def p89_2c2_8 : List ℕ := [512, 2048, 33792, 393216, 4, 4, 69632, 4, 1024, 135168, 256, 24576, 66048, 524800, 16400]
private def p89_3c2_8 : List ℕ := [7211296, 19805632, 645076032, 26834952, 5411912, 3761920, 89199624, 40125952, 8421952, 14643456, 2007840, 2398752, 15975808, 105767712, 153165840]
private def p89_1c2_9 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_9 : List ℕ := [256, 1024, 0, 524288, 2080, 4096, 0, 576, 16448, 0, 2112, 32768, 0, 1024, 9536]
private def p89_3c2_9 : List ℕ := [73067072, 291187472, 19729216, 230626628, 1166480, 20100240, 280635140, 39962948, 150235136, 78916864, 36891664, 33550032, 58677444, 46316820, 85148992]
private def p89_1c2_10 : List ℕ := [512, 1, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_10 : List ℕ := [0, 0, 8192, 520, 132360, 0, 2056, 0, 0, 32768, 4648, 1056, 32896, 2080, 0]
private def p89_3c2_10 : List ℕ := [60351120, 203146050, 23197354, 51224584, 141156480, 810422568, 9398464, 10610848, 7655680, 17034040, 427280400, 45845664, 1452080, 3670048, 62271520]
private def p89_1c2_11 : List ℕ := [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0]
private def p89_2c2_11 : List ℕ := [12288, 16400, 80, 64, 4112, 65600, 256, 384, 65552, 320, 263168, 8192, 4096, 256, 0]
private def p89_3c2_11 : List ℕ := [56600544, 24649856, 2975296, 10532496, 25674208, 81830400, 169816768, 56291456, 276421632, 2468608, 13933824, 63691552, 553340160, 42127937, 3906432]
private def p89_1c2_12 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 256, 0, 0, 0, 0, 0, 0]
private def p89_2c2_12 : List ℕ := [18432, 73728, 128, 4352, 0, 294912, 0, 81920, 10240, 512, 0, 33024, 0, 17408, 8192]
private def p89_3c2_12 : List ℕ := [13615936, 54463744, 3191200, 13871104, 100781568, 146062592, 7178496, 20452496, 3346704, 12764800, 109134896, 77637632, 11359616, 21160320, 145573648]
private def p89_1c2_13 : List ℕ := [0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private def p89_2c2_13 : List ℕ := [262208, 768, 513, 2048, 576, 3072, 4, 4100, 1536, 2052, 36864, 262144, 64, 8192, 0]
private def p89_3c2_13 : List ℕ := [40767108, 143155216, 5067780, 17380352, 76663168, 36012096, 47071240, 3896832, 39265472, 20123736, 3582984, 6850624, 166224000, 69455904, 40636672]
private def p89_1c2_14 : List ℕ := [0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 32, 0, 1, 0]
private def p89_2c2_14 : List ℕ := [4096, 16384, 0, 16, 0, 32, 267296, 256, 32, 0, 0, 1, 18976, 64, 2304]
private def p89_3c2_14 : List ℕ := [216431296, 554974208, 284198912, 123441984, 58567296, 73328705, 77826592, 23120704, 288110880, 20402788, 37505344, 35529760, 12432004, 341790468, 18508608]
private def p89_1c2_15 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_15 : List ℕ := [65536, 262144, 0, 65536, 8448, 1048576, 0, 72, 2056, 0, 524296, 4096, 0, 128, 66696]
private def p89_3c2_15 : List ℕ := [78321984, 44979458, 8427016, 30204936, 86381826, 3314954, 54338592, 6060832, 23364672, 33708064, 151868544, 71454080, 313386768, 9200928, 77785224]
private def p89_1c2_16 : List ℕ := [0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 128, 0, 0]
private def p89_2c2_16 : List ℕ := [525312, 5120, 73728, 3072, 512, 20480, 2048, 1536, 192, 144, 16, 131200, 16, 12288, 0]
private def p89_3c2_16 : List ℕ := [21249280, 67966080, 11028496, 8365520, 678417472, 3297920, 67580096, 85190976, 10698000, 35696720, 24414336, 39327824, 242830336, 29269824, 11871872]
private def p89_1c2_17 : List ℕ := [4, 16, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_17 : List ℕ := [0, 0, 64, 8320, 21632, 0, 32896, 0, 0, 256, 8864, 16896, 526336, 33280, 0]
private def p89_3c2_17 : List ℕ := [147341952, 10754600, 303475656, 14614688, 4101640, 8432288, 149589376, 34344048, 13377592, 1816608, 60654384, 674839040, 10656512, 56886656, 9035280]
private def p89_1c2_18 : List ℕ := [0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 4, 0, 0]
private def p89_2c2_18 : List ℕ := [16416, 160, 526336, 96, 32768, 640, 131072, 32800, 4100, 1028, 1024, 4100, 1024, 384, 0]
private def p89_3c2_18 : List ℕ := [276706084, 16837776, 141965312, 67432704, 34632960, 58958404, 37750148, 16897056, 5256324, 29156352, 39156480, 7129472, 41454016, 1426432, 3883648]
private def p89_1c2_19 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 128, 16, 0, 0, 0, 0, 0, 0]
private def p89_2c2_19 : List ℕ := [1152, 4608, 16384, 272, 0, 18432, 0, 5120, 640, 65536, 0, 2064, 0, 1088, 1048576]
private def p89_3c2_19 : List ℕ := [34495488, 137981952, 101914880, 30212736, 8853504, 11094032, 2741296, 18327744, 69907472, 407659520, 157748288, 6686464, 3870544, 18140672, 31994048]
private def p89_1c2_20 : List ℕ := [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 256, 0, 8, 0]
private def p89_2c2_20 : List ℕ := [32768, 131072, 0, 128, 0, 256, 42240, 2048, 256, 0, 0, 8, 135432, 512, 2056]
private def p89_3c2_20 : List ℕ := [557487680, 12116288, 84185600, 14801472, 61885442, 39016200, 14735616, 42261074, 140614410, 20669224, 18899584, 206681344, 27663648, 50166336, 88771368]
private def p89_1c2_21 : List ℕ := [0, 0, 1024, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0]
private def p89_2c2_21 : List ℕ := [2050, 8200, 4352, 0, 8192, 32800, 4096, 512, 64, 17408, 256, 0, 65536, 0, 4224]
private def p89_3c2_21 : List ℕ := [286042112, 70819904, 49014112, 108697472, 76131488, 281117984, 19540032, 6535200, 7637504, 45135232, 8481216, 82303328, 19182592, 157707968, 7683904]
private def p89_1c2_22 : List ℕ := [0, 0, 128, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0]
private def p89_2c2_22 : List ℕ := [768, 3072, 544, 0, 1024, 12288, 512, 131072, 16384, 2176, 32, 0, 8192, 0, 33280]
private def p89_3c2_22 : List ℕ := [37982400, 17761032, 92076200, 551669792, 280465544, 54013088, 149187840, 6065408, 3705856, 349439648, 11098640, 48108288, 204936192, 26656920, 35055320]
private def p89_1c2_23 : List ℕ := [64, 256, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_23 : List ℕ := [0, 0, 1024, 65, 84096, 0, 2304, 0, 0, 4096, 133636, 132, 36864, 260, 0]
private def p89_3c2_23 : List ℕ := [159124240, 27277008, 21931140, 7322176, 27371904, 108837828, 2231060, 279071504, 171856896, 2831376, 667579648, 56332548, 8701124, 4135168, 7783940]
private def p89_1c2_24 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64]
private def p89_2c2_24 : List ℕ := [2048, 8192, 135168, 1048832, 16, 16, 16512, 16, 4096, 540672, 1024, 65552, 262145, 3072, 65600]
private def p89_3c2_24 : List ℕ := [16252040, 62371624, 165564672, 6709288, 4878624, 14687408, 16144944, 143456392, 31556881, 53857536, 7507328, 1210496, 43957264, 20548768, 73958464]
private def p89_1c2_25 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 4, 1024, 0, 0, 0, 0, 0, 0]
private def p89_2c2_25 : List ℕ := [8224, 32896, 512, 17408, 0, 131584, 0, 327680, 40960, 2048, 0, 132096, 0, 69632, 32768]
private def p89_3c2_25 : List ℕ := [20925696, 83702784, 11716736, 19784736, 44557376, 47641600, 26355840, 14729794, 3954240, 46866944, 23074242, 40145922, 7708160, 75929248, 539782496]
private def p89_1c2_26 : List ℕ := [0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 512, 0, 0]
private def p89_2c2_26 : List ℕ := [1026, 10, 294912, 12288, 2048, 40, 8192, 6144, 768, 576, 64, 524800, 64, 49152, 0]
private def p89_3c2_26 : List ℕ := [84997120, 271864320, 10510432, 22817680, 4260688, 13191680, 228234064, 340763904, 42792000, 8372672, 2512784, 135694976, 297940224, 74501696, 47487488]
private def p89_1c2_27 : List ℕ := [0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 32, 0]
private def p89_2c2_27 : List ℕ := [131072, 524288, 0, 512, 0, 1024, 136208, 8192, 1024, 0, 0, 32, 17696, 2048, 8224]
private def p89_3c2_27 : List ℕ := [75129089, 10726660, 34899968, 38244608, 177321480, 5110832, 50557952, 143890760, 22966696, 82087360, 6360608, 289068544, 110589088, 150341896, 76284072]
private def p89_1c2_28 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256]
private def p89_2c2_28 : List ℕ := [8192, 32768, 16640, 3072, 64, 64, 66048, 64, 16384, 66560, 4096, 192, 1048580, 4100, 262400]
private def p89_3c2_28 : List ℕ := [28325920, 102757536, 660031552, 26706144, 15322240, 8180544, 19251008, 35120672, 58889412, 206521600, 29898304, 4833796, 3676356, 81671040, 274807072]
private def p89_1c2_29 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024]
private def p89_2c2_29 : List ℕ := [32768, 131072, 66560, 12288, 256, 256, 2176, 256, 65536, 266240, 16384, 768, 2064, 16400, 1536]
private def p89_3c2_29 : List ℕ := [71364744, 276796072, 157262592, 27155336, 44257920, 32132640, 7700800, 89913600, 162193168, 548873472, 102300160, 12260752, 12068888, 41528872, 24962688]
private def p89_1c2_30 : List ℕ := [0, 0, 16, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0]
private def p89_2c2_30 : List ℕ := [96, 384, 8256, 0, 262144, 1536, 64, 16384, 2048, 33024, 8192, 0, 1024, 0, 4160]
private def p89_3c2_30 : List ℕ := [7417088, 8707072, 15744768, 70014976, 178251984, 32699408, 18713984, 45071632, 81426176, 60620928, 47895170, 7127104, 26665088, 3366914, 7839298]
private def p89_1c2_31 : List ℕ := [0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]
private def p89_2c2_31 : List ℕ := [1536, 2050, 10, 8, 4608, 8200, 32, 32800, 12288, 40, 294912, 1024, 512, 32, 0]
private def p89_3c2_31 : List ℕ := [41047080, 4882592, 4891688, 135865872, 4347408, 17434240, 22275160, 10213376, 311503616, 18387680, 7538832, 50416224, 85936544, 542939456, 273672736]
private def p89_1c2_32 : List ℕ := [0, 0, 4, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0]
private def p89_2c2_32 : List ℕ := [16400, 65600, 2064, 0, 65536, 262400, 16, 4096, 512, 8256, 2048, 0, 256, 0, 1040]
private def p89_3c2_32 : List ℕ := [2378304, 4272896, 4198208, 52089856, 70338820, 16559364, 5268032, 12446980, 54025600, 16203296, 50491168, 70986752, 16098848, 137091072, 19384912]
private def p89_1c2_33 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
private def p89_2c2_33 : List ℕ := [262144, 1048576, 8448, 98304, 1, 2048, 17408, 2048, 524288, 33792, 64, 6144, 16512, 131200, 4100]
private def p89_3c2_33 : List ℕ := [6011456, 21785936, 165723280, 15883392, 337261584, 68278592, 23352064, 177721728, 23066768, 21477952, 11260992, 68740224, 20828480, 63140544, 55060484]
private def p89_1c2_34 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_34 : List ℕ := [512, 2048, 0, 512, 4160, 8192, 0, 1152, 32896, 0, 4224, 32, 0, 1, 19072]
private def p89_3c2_34 : List ℕ := [137749632, 548836896, 39458432, 461220504, 2332960, 40134976, 14115368, 79401864, 300404768, 157833728, 73783328, 67098017, 78511016, 92502632, 165581696]
private def p89_1c2_35 : List ℕ := [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0]
private def p89_2c2_35 : List ℕ := [16388, 48, 160, 128, 8224, 192, 512, 768, 131104, 640, 526336, 16384, 8192, 512, 0]
private def p89_3c2_35 : List ℕ := [113201088, 49299712, 5819584, 4033952, 7067712, 163660800, 272295424, 112582912, 552843264, 4413184, 9723040, 92796992, 29270528, 16131714, 7812864]
private def p89_1c2_36 : List ℕ := [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]
private def p89_2c2_36 : List ℕ := [524416, 1536, 1026, 2, 1152, 6144, 8, 8200, 3072, 4104, 73728, 256, 128, 8, 0]
private def p89_3c2_36 : List ℕ := [14458120, 18006048, 10135560, 34498688, 153326336, 71500160, 7677200, 3601408, 78006912, 40247472, 7165968, 13684872, 55218696, 137863744, 77064712]
private def p89_1c2_37 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_37 : List ℕ := [64, 256, 0, 131072, 16896, 1024, 0, 144, 4112, 0, 1048592, 8192, 0, 256, 133392]
private def p89_3c2_37 : List ℕ := [156643968, 89958916, 14757904, 60276817, 619140, 6629908, 103960896, 12121664, 46729344, 59031616, 30184196, 142637956, 551312928, 17869636, 155570448]
private def p89_1c2_38 : List ℕ := [8, 32, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_38 : List ℕ := [0, 0, 128, 16640, 43264, 0, 288, 0, 0, 512, 17728, 33792, 4608, 66560, 0]
private def p89_3c2_38 : List ℕ := [292583682, 21488730, 3266448, 4075840, 4011024, 16782696, 282409728, 56111328, 25183088, 2454144, 121177760, 275412480, 21182016, 13159168, 18070560]
private def p89_1c2_39 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 256, 32, 0, 0, 0, 0, 0, 0]
private def p89_2c2_39 : List ℕ := [2304, 9216, 32768, 544, 0, 36864, 0, 10240, 1280, 131072, 0, 4128, 0, 2176, 1024]
private def p89_3c2_39 : List ℕ := [1914880, 7659520, 67581440, 35271936, 17182976, 21664032, 1028320, 36131456, 5662752, 270325760, 281958528, 11800832, 3516080, 2710544, 60843904]
private def p89_1c2_40 : List ℕ := [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0]
private def p89_2c2_40 : List ℕ := [4100, 16400, 516, 0, 16384, 65600, 8192, 1024, 128, 2064, 512, 0, 131072, 0, 8448]
private def p89_3c2_40 : List ℕ := [538513424, 7356608, 93803216, 217394944, 18110784, 25103168, 39047312, 4685888, 14226944, 73370432, 12770176, 164606656, 37841152, 315415936, 13238928]
private def p89_1c2_41 : List ℕ := [128, 512, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_41 : List ℕ := [0, 0, 2048, 130, 164098, 0, 4608, 0, 0, 8192, 5256, 264, 73728, 520, 0]
private def p89_3c2_41 : List ℕ := [284702244, 54455760, 43534760, 14382336, 37909280, 217282632, 3414056, 556570912, 75343904, 4352672, 257749504, 79127048, 633224, 7222272, 15567880]
private def p89_1c2_42 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 8, 1, 0, 0, 0, 0, 0, 0]
private def p89_2c2_42 : List ℕ := [72, 288, 1024, 34816, 0, 1152, 0, 655360, 81920, 4096, 0, 264192, 0, 139264, 65536]
private def p89_3c2_42 : List ℕ := [41851392, 167405568, 23171456, 5507392, 553344, 95283200, 52122144, 29459588, 7908480, 92685824, 9859268, 11119620, 5983744, 15610176, 1079564992]
private def p89_1c2_43 : List ℕ := [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 64, 0]
private def p89_2c2_43 : List ℕ := [128, 512, 0, 1024, 0, 1, 272416, 16384, 2048, 0, 0, 64, 35392, 4096, 16448]
private def p89_3c2_43 : List ℕ := [150258178, 21453320, 65607680, 76223106, 18734354, 10221664, 91683328, 287781520, 45933392, 147405696, 1962184, 577596680, 70256960, 299619352, 152568144]
private def p89_1c2_44 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def p89_2c2_44 : List ℕ := [65536, 262144, 133120, 24576, 512, 512, 4352, 512, 131072, 532480, 32768, 1536, 4128, 32800, 1025]
private def p89_3c2_44 : List ℕ := [8577296, 16983376, 42028544, 4003600, 87467776, 63217216, 6493056, 178779136, 56081952, 7760384, 137524224, 21377312, 15687760, 15916144, 47827201]
private def p89_1c2_45 : List ℕ := [0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0]
private def p89_2c2_45 : List ℕ := [3072, 4100, 20, 16, 1028, 16400, 64, 65600, 24576, 80, 65792, 2048, 1024, 64, 0]
private def p89_3c2_45 : List ℕ := [15001688, 9568672, 9128336, 271207712, 8547432, 34082432, 42454192, 17282560, 86267456, 34155200, 5645088, 33756352, 138335040, 1083782784, 547345472]
private def p89_1c2_46 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]
private def p89_2c2_46 : List ℕ := [256, 1024, 16896, 196608, 2, 2, 34816, 4096, 1048576, 67584, 128, 12288, 33024, 262400, 8200]
private def p89_3c2_46 : List ℕ := [12022912, 43571872, 323062048, 31234564, 2705956, 136557184, 44599812, 355443456, 46133536, 9417856, 1003920, 136399632, 7987904, 124152208, 110120968]
private def p89_1c2_47 : List ℕ := [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0]
private def p89_2c2_47 : List ℕ := [32776, 96, 320, 256, 72, 384, 1024, 1536, 262208, 1280, 4608, 32768, 16384, 1024, 0]
private def p89_3c2_47 : List ℕ := [92217232, 98206400, 10329088, 7019840, 13840656, 325749504, 544588801, 218877440, 32206976, 3586048, 580928, 51441792, 58508304, 28071172, 15625728]
private def p89_1c2_48 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_48 : List ℕ := [128, 512, 0, 262144, 1040, 2048, 0, 288, 8224, 0, 1056, 16384, 0, 512, 266784]
private def p89_3c2_48 : List ℕ := [44918048, 179131784, 26895648, 118457506, 648744, 10115624, 207917698, 20046978, 91886592, 107582592, 22638088, 16971528, 1102560352, 27354760, 311140896]
private def p89_1c2_49 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 512, 64, 0, 0, 0, 0, 0, 0]
private def p89_2c2_49 : List ℕ := [4608, 18432, 65536, 1088, 0, 73728, 0, 20480, 2560, 262144, 0, 8256, 0, 4352, 2048]
private def p89_3c2_49 : List ℕ := [3829760, 15319040, 1076192, 70543872, 34365952, 43328064, 2056640, 72262912, 11325504, 4304768, 563917056, 23601664, 7032160, 5421088, 121687808]
private def p89_1c2_50 : List ℕ := [256, 1024, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_50 : List ℕ := [0, 0, 4096, 260, 328196, 0, 1028, 0, 0, 16384, 10512, 528, 16448, 1040, 0]
private def p89_3c2_50 : List ℕ := [31747656, 103671200, 11608912, 25620480, 75294528, 413603984, 4731984, 38876224, 16404608, 8557960, 515482632, 23970896, 1250072, 1867776, 31135760]
private def p89_1c2_51 : List ℕ := [0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 2, 0, 128, 0]
private def p89_2c2_51 : List ℕ := [256, 1024, 0, 2048, 0, 2, 540738, 32768, 4096, 0, 0, 128, 5280, 8192, 32896]
private def p89_3c2_51 : List ℕ := [31687940, 40286480, 93485056, 150874116, 37206692, 9962688, 182318592, 38430240, 24725184, 294737700, 3916180, 1088051760, 140505732, 592950320, 305136288]
private def p89_1c2_52 : List ℕ := [0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0]
private def p89_2c2_52 : List ℕ := [6144, 8200, 40, 32, 2056, 32800, 128, 192, 32776, 160, 131584, 4096, 2048, 128, 0]
private def p89_3c2_52 : List ℕ := [28824304, 14421056, 1487648, 5790280, 17094864, 49299712, 84908384, 29324800, 171879872, 1234304, 11290176, 31878528, 276670080, 21064992, 21473408]
private def p89_1c2_53 : List ℕ := [0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0]
private def p89_2c2_53 : List ℕ := [65552, 192, 640, 512, 144, 768, 1, 3072, 524416, 2560, 9216, 65536, 16, 2048, 0]
private def p89_3c2_53 : List ℕ := [50020256, 195102720, 1793024, 13253632, 27550304, 646258688, 15960066, 169188480, 30843152, 7135250, 1157762, 69312784, 108632096, 52998152, 31251456]
private def p89_1c2_54 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1024, 128, 0, 0, 0, 0, 0, 0]
private def p89_2c2_54 : List ℕ := [9216, 36864, 64, 2176, 0, 147456, 0, 40960, 5120, 256, 0, 16512, 0, 8704, 4096]
private def p89_3c2_54 : List ℕ := [6873472, 27493888, 1595600, 141087744, 67683840, 74079360, 3589248, 10373632, 5881984, 6382400, 1127801360, 47203328, 5679808, 10842176, 209313536]
private def p89_1c2_55 : List ℕ := [0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 4, 0, 256, 0]
private def p89_2c2_55 : List ℕ := [512, 2048, 0, 4096, 0, 4, 1081476, 32, 4, 0, 0, 256, 10560, 16384, 65792]
private def p89_3c2_55 : List ℕ := [62786344, 78214816, 178585600, 16674824, 74413384, 10492800, 364637184, 74240320, 49122848, 555937352, 7832360, 12899424, 281011464, 45607008, 73663808]
private def p89_1c2_56 : List ℕ := [0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0]
private def p89_2c2_56 : List ℕ := [131104, 384, 1280, 1024, 288, 1536, 2, 2050, 768, 5120, 18432, 131072, 32, 4096, 0]
private def p89_3c2_56 : List ℕ := [24579904, 88363008, 3062016, 8690176, 55100608, 85147648, 31920132, 2996480, 19763744, 12174372, 2315524, 3425312, 217264192, 34727952, 28964864]
private def p89_1c2_57 : List ℕ := [0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 8, 0, 512, 0]
private def p89_2c2_57 : List ℕ := [1024, 4096, 0, 8192, 0, 8, 66824, 64, 8, 0, 0, 512, 4744, 32768, 131584]
private def p89_3c2_57 : List ℕ := [58365584, 155774592, 347738624, 32956624, 14674576, 18365440, 192665600, 14197440, 81460296, 1111856281, 11472464, 9013448, 557830672, 89641920, 147327616]
private def p89_1c2_58 : List ℕ := [0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 16, 0, 1024, 0]
private def p89_2c2_58 : List ℕ := [2048, 8192, 0, 16384, 0, 16, 133648, 128, 16, 0, 0, 1024, 9488, 65536, 1152]
private def p89_3c2_58 : List ℕ := [108346656, 278011136, 142099456, 62769056, 29283648, 36665376, 317731072, 28329376, 146151568, 10201394, 18752672, 17830384, 42439714, 175087490, 26088832]
private def p89_1c2_59 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_59 : List ℕ := [0, 0, 65504, 0, 0, 0, 0, 0, 0, 262016, 0, 0, 0, 0, 0]
private def p89_3c2_59 : List ℕ := [393024, 1572096, 278392, 0, 1073217536, 6288384, 262016, 67076096, 8384512, 1113568, 33538048, 0, 4192256, 0, 17031040]
private def p89_1c2_60 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_60 : List ℕ := [32768, 131072, 0, 32768, 4224, 524288, 0, 36, 1028, 0, 262148, 2048, 0, 64, 41536]
private def p89_3c2_60 : List ℕ := [39423008, 23537793, 21506564, 216330756, 43192960, 1659524, 62803472, 7222672, 1084899872, 86026256, 76065280, 48303808, 190493448, 273166864, 47285312]
private def p89_1c2_61 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_61 : List ℕ := [16384, 65536, 0, 16384, 133120, 262144, 0, 18, 514, 0, 135168, 1024, 0, 32, 20768]
private def p89_3c2_61 : List ℕ := [20497552, 12817984, 12853504, 108169472, 23954624, 5026112, 31418112, 20396736, 548738320, 51414016, 188953856, 24675936, 95508740, 136599808, 23642656]
private def p89_1c2_62 : List ℕ := [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 64, 0, 0]
private def p89_2c2_62 : List ℕ := [262656, 2560, 36864, 1536, 256, 10240, 1024, 524800, 65600, 72, 8, 65600, 8, 6144, 0]
private def p89_3c2_62 : List ℕ := [15340928, 52848192, 72590344, 5296328, 339208736, 77109568, 33790048, 63556768, 7969160, 286152744, 12207168, 28113928, 121415168, 19089184, 8032064]
private def p89_1c2_63 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_63 : List ℕ := [8192, 32768, 0, 8192, 66560, 131072, 0, 16385, 2304, 0, 67584, 512, 0, 16, 10384]
private def p89_3c2_63 : List ℕ := [10396160, 6998528, 8522880, 125353088, 11977312, 4871200, 15709056, 1083546912, 408537728, 34091520, 94476928, 553138992, 47754370, 353373312, 145973520]
private def p89_1c2_64 : List ℕ := [2, 8, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_64 : List ℕ := [0, 0, 32, 4160, 1058880, 0, 16448, 0, 0, 128, 37184, 8448, 263168, 16640, 0]
private def p89_3c2_64 : List ℕ := [79959360, 13770000, 151778768, 7340096, 4155136, 37786944, 74925696, 17368536, 40235032, 1072064, 165003416, 341611776, 7424384, 28574336, 4517640]
private def p89_1c2_65 : List ℕ := [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 32, 0, 0]
private def p89_2c2_65 : List ℕ := [131328, 1280, 18432, 768, 128, 5120, 512, 262400, 32800, 36, 4, 32800, 4, 3072, 0]
private def p89_3c2_65 : List ℕ := [7932480, 27472160, 36295172, 539256932, 171733248, 42747040, 16895024, 32367920, 20819108, 143076372, 8265216, 47595012, 60707584, 10592656, 13776128]
private def p89_1c2_66 : List ℕ := [0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 2, 0, 0]
private def p89_2c2_66 : List ℕ := [8208, 80, 263168, 65552, 16384, 320, 65536, 16400, 2050, 514, 512, 6144, 512, 262208, 0]
private def p89_3c2_66 : List ℕ := [138877074, 10515016, 70982656, 37908608, 17316480, 29483296, 1125765760, 8481280, 2632256, 14578176, 19578240, 3826752, 31535168, 17482240, 69279936]
private def p89_1c2_67 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_67 : List ℕ := [4096, 16384, 0, 4096, 33280, 65536, 0, 9216, 263168, 0, 33792, 256, 0, 8, 5192]
private def p89_3c2_67 : List ℕ := [24063232, 78959872, 4392448, 67130816, 5988656, 304278032, 7854528, 625618576, 214749504, 17569792, 47238464, 310369560, 23877185, 194503744, 81371272]
private def p89_1c2_68 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 64, 8, 0, 0, 0, 0, 0, 0]
private def p89_2c2_68 : List ℕ := [576, 2304, 8192, 262152, 0, 9216, 0, 2560, 320, 32768, 0, 17408, 0, 1048608, 524288]
private def p89_3c2_68 : List ℕ := [19343872, 77375488, 50957440, 31875392, 4426752, 5563392, 138159376, 9294880, 34970112, 203829760, 78874144, 4391296, 11646240, 76146432, 17176096]
private def p89_1c2_69 : List ℕ := [1, 4, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_69 : List ℕ := [0, 0, 16, 2080, 529440, 0, 8224, 0, 0, 64, 18592, 4224, 131584, 8320, 0]
private def p89_3c2_69 : List ℕ := [107055776, 275189384, 75889384, 70746144, 10724096, 1092111008, 37462848, 8757960, 22221832, 536032, 619118664, 174998144, 3712192, 14418176, 70522176]
private def p89_1c2_70 : List ℕ := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 128, 0, 4, 0]
private def p89_2c2_70 : List ℕ := [16384, 65536, 0, 64, 0, 128, 21120, 1024, 128, 0, 0, 4, 67716, 256, 1028]
private def p89_3c2_70 : List ℕ := [295512864, 73134240, 42092800, 24169760, 167191041, 287812484, 7367808, 21148960, 70833284, 10334612, 147794240, 104388736, 13831824, 25115920, 65641732]
private def p89_1c2_71 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 16, 0, 0]
private def p89_2c2_71 : List ℕ := [65664, 640, 9216, 384, 64, 2560, 524288, 131200, 16400, 18, 2, 16400, 4096, 1536, 0]
private def p89_3c2_71 : List ℕ := [20768016, 13899840, 556852482, 269726722, 119404672, 22028560, 142599704, 49754760, 14605904, 72590344, 5180672, 27993856, 31401856, 5689352, 6888064]
private def p89_1c2_72 : List ℕ := [0, 0, 512, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
private def p89_2c2_72 : List ℕ := [3072, 12288, 2176, 0, 4096, 49152, 2048, 256, 32, 8704, 128, 0, 32768, 0, 2112]
private def p89_3c2_72 : List ℕ := [143021056, 35409952, 24539808, 58606496, 1121829424, 140558992, 26604544, 3267600, 3818752, 22698624, 42298432, 49798192, 278943744, 95885024, 3841952]
private def p89_1c2_73 : List ℕ := [0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 1, 0, 0]
private def p89_2c2_73 : List ℕ := [4104, 40, 1179648, 32776, 8192, 160, 32768, 8200, 1025, 2304, 256, 3072, 256, 131104, 0]
private def p89_3c2_73 : List ℕ := [71536712, 13650208, 39945600, 18954304, 17042752, 48312448, 567075136, 4764672, 1381632, 25106176, 10051136, 1913376, 82843680, 8741120, 38963232]
private def p89_1c2_74 : List ℕ := [0, 0, 64, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0]
private def p89_2c2_74 : List ℕ := [384, 1536, 272, 0, 512, 6144, 256, 65536, 8192, 1088, 16, 0, 4096, 0, 16640]
private def p89_3c2_74 : List ℕ := [23183456, 25649540, 46038100, 280027152, 174294852, 94082640, 74593920, 12465280, 271205376, 174719824, 40135432, 24316160, 102468096, 13336648, 22841672]
private def p89_1c2_75 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_75 : List ℕ := [2048, 8192, 0, 2048, 16640, 32768, 0, 4608, 131584, 0, 16896, 128, 0, 4, 68100]
private def p89_3c2_75 : List ℕ := [14127744, 47864448, 140540672, 1107044960, 3010704, 152155392, 20827296, 312825664, 111567008, 562162688, 24667296, 222277252, 280244000, 100396064, 107827236]
private def p89_1c2_76 : List ℕ := [32, 128, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_76 : List ℕ := [0, 0, 512, 1056, 42048, 0, 1152, 0, 0, 2048, 66818, 131074, 18432, 4224, 0]
private def p89_3c2_76 : List ℕ := [96331144, 80714600, 10965570, 3726592, 13685952, 54549922, 22731850, 140583816, 86059456, 1415688, 333789824, 28170368, 73657888, 2329600, 4944128]
private def p89_1c2_77 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 32, 4, 0, 0, 0, 0, 0, 0]
private def p89_2c2_77 : List ℕ := [288, 1152, 4096, 139264, 0, 4608, 0, 1280, 160, 16384, 0, 1056768, 0, 557056, 262144]
private def p89_3c2_77 : List ℕ := [143824128, 575296512, 25478720, 16461728, 2213376, 3829760, 208488576, 13031952, 18533120, 101914880, 39437072, 2228400, 23934976, 40169344, 17005312]
private def p89_1c2_78 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32]
private def p89_2c2_78 : List ℕ := [1024, 4096, 67584, 524416, 8, 8, 139264, 8, 2048, 270336, 512, 32776, 132096, 1536, 32800]
private def p89_3c2_78 : List ℕ := [12326464, 31226752, 1290152064, 36900880, 10823824, 7507464, 41610520, 80120896, 16827528, 29286912, 4015680, 3749440, 22240648, 144459328, 36979232]
private def p89_1c2_79 : List ℕ := [1024, 2, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c2_79 : List ℕ := [0, 0, 16384, 1040, 264720, 0, 4112, 0, 0, 65536, 9296, 2112, 65792, 4160, 0]
private def p89_3c2_79 : List ℕ := [53626144, 137987716, 46394708, 35373072, 273666432, 547627600, 18796928, 21148004, 13207044, 34068080, 317943844, 87499072, 2904160, 7209088, 39518848]
private def p89_1c2_80 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 2, 512, 0, 0, 0, 0, 0, 0]
private def p89_2c2_80 : List ℕ := [36864, 147456, 256, 8704, 0, 589824, 0, 163840, 20480, 1024, 0, 66048, 0, 34816, 16384]
private def p89_3c2_80 : List ℕ := [10462848, 41851392, 6382400, 10973184, 65314816, 23820800, 14356992, 7364897, 1977120, 25529600, 79925344, 154227200, 22719232, 42287888, 269891248]
private def p89_1c2_81 : List ℕ := [0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 64, 0, 2, 0]
private def p89_2c2_81 : List ℕ := [8192, 32768, 0, 32, 0, 64, 10560, 512, 64, 0, 0, 2, 33858, 128, 4608]
private def p89_3c2_81 : List ℕ := [416060816, 1109784656, 29692928, 112699024, 83596544, 146002370, 21500992, 12670608, 572025410, 39753418, 73962624, 58482752, 23815944, 146841160, 37017216]
private def p89_1c2_82 : List ℕ := [0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 256, 0, 0]
private def p89_2c2_82 : List ℕ := [1048577, 2052, 147456, 6144, 1024, 8208, 4096, 3072, 384, 288, 32, 262400, 32, 24576, 0]
private def p89_3c2_82 : List ℕ := [42498560, 135932160, 22024240, 12473280, 273071264, 6595840, 118325664, 170381952, 21396000, 71262432, 10770848, 70009120, 216308224, 41508608, 23743744]
private def p89_1c2_83 : List ℕ := [0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 8, 0, 0]
private def p89_2c2_83 : List ℕ := [32832, 320, 4608, 192, 65536, 1280, 262144, 65600, 8200, 9, 2048, 8200, 2048, 768, 0]
private def p89_3c2_83 : List ℕ := [547123784, 8522016, 279476352, 134865408, 60881408, 17302664, 71308040, 33270080, 10447144, 40495616, 78050944, 14258944, 15831936, 2852864, 3444032]
private def p89_1c2_84 : List ℕ := [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 512, 0, 16, 0]
private def p89_2c2_84 : List ℕ := [65536, 262144, 0, 256, 0, 512, 84480, 4096, 512, 0, 0, 16, 270864, 1024, 4112]
private def p89_3c2_84 : List ℕ := [1110783104, 7463552, 168371200, 25410688, 89708804, 10956304, 29471232, 75089572, 11876372, 41338448, 3213056, 413100672, 55327296, 100324484, 38142036]
private def p89_1c2_85 : List ℕ := [0, 0, 256, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0]
private def p89_2c2_85 : List ℕ := [1536, 6144, 1088, 0, 2048, 24576, 1024, 262144, 32768, 4352, 64, 0, 16384, 0, 1056]
private def p89_3c2_85 : List ℕ := [73868672, 27137552, 45807952, 29860032, 560914712, 108009800, 13302272, 12114440, 3219456, 145501504, 21149216, 29124104, 139471872, 50169648, 2969040]
private def p89_1c2_86 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]
private def p89_2c2_86 : List ℕ := [4096, 16384, 270336, 1536, 32, 32, 33024, 32, 8192, 1081344, 2048, 96, 524290, 2050, 131200]
private def p89_3c2_86 : List ℕ := [15735056, 57667152, 331129344, 13353072, 9757248, 29243808, 10673568, 285864720, 62982754, 107715072, 15014656, 2416898, 18607202, 40835520, 138484352]
private def p89_1c2_87 : List ℕ := [0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 1024, 0, 0]
private def p89_2c2_87 : List ℕ := [2052, 20, 589824, 16388, 4096, 80, 16384, 12288, 1536, 1152, 128, 1536, 128, 65552, 0]
private def p89_3c2_87 : List ℕ := [35842048, 7119872, 21020864, 45111328, 8521376, 25335296, 283537568, 673143296, 84535936, 16745344, 5025568, 271357200, 41421840, 146907264, 86557712]
private def p89_1c2_88 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512]
private def p89_2c2_88 : List ℕ := [16384, 65536, 33280, 6144, 128, 128, 1088, 128, 32768, 133120, 8192, 384, 1032, 8200, 524800]
private def p89_3c2_88 : List ℕ := [52451396, 205474132, 112693376, 19866052, 22259968, 16197328, 4963968, 45087808, 114634632, 410685056, 59534592, 6523400, 7090696, 29157136, 549614144]
private def p89_1c2At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_1c2_88 else p89_1c2_87) else p89_1c2_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_1c2_85 else p89_1c2_84) else p89_1c2_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_1c2_82 else p89_1c2_81) else p89_1c2_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_1c2_79 else p89_1c2_78) else p89_1c2_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_1c2_76 else p89_1c2_75) else p89_1c2_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_1c2_73 else p89_1c2_72) else p89_1c2_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_1c2_70 else p89_1c2_69) else p89_1c2_68) else (if Nat.ble 67 i then p89_1c2_67 else p89_1c2_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_1c2_65 else p89_1c2_64) else p89_1c2_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_1c2_62 else p89_1c2_61) else p89_1c2_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_1c2_59 else p89_1c2_58) else p89_1c2_57) else (if Nat.ble 56 i then p89_1c2_56 else p89_1c2_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_1c2_54 else p89_1c2_53) else p89_1c2_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_1c2_51 else p89_1c2_50) else p89_1c2_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_1c2_48 else p89_1c2_47) else p89_1c2_46) else (if Nat.ble 45 i then p89_1c2_45 else p89_1c2_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_1c2_43 else p89_1c2_42) else p89_1c2_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_1c2_40 else p89_1c2_39) else p89_1c2_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_1c2_37 else p89_1c2_36) else p89_1c2_35) else (if Nat.ble 34 i then p89_1c2_34 else p89_1c2_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_1c2_32 else p89_1c2_31) else p89_1c2_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_1c2_29 else p89_1c2_28) else p89_1c2_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_1c2_26 else p89_1c2_25) else p89_1c2_24) else (if Nat.ble 23 i then p89_1c2_23 else p89_1c2_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_1c2_21 else p89_1c2_20) else p89_1c2_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_1c2_18 else p89_1c2_17) else p89_1c2_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_1c2_15 else p89_1c2_14) else p89_1c2_13) else (if Nat.ble 12 i then p89_1c2_12 else p89_1c2_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_1c2_10 else p89_1c2_9) else p89_1c2_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_1c2_7 else p89_1c2_6) else p89_1c2_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_1c2_4 else p89_1c2_3) else p89_1c2_2) else (if Nat.ble 1 i then p89_1c2_1 else p89_1c2_0))))))
private def p89_2c2At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_2c2_88 else p89_2c2_87) else p89_2c2_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_2c2_85 else p89_2c2_84) else p89_2c2_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_2c2_82 else p89_2c2_81) else p89_2c2_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_2c2_79 else p89_2c2_78) else p89_2c2_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_2c2_76 else p89_2c2_75) else p89_2c2_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_2c2_73 else p89_2c2_72) else p89_2c2_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_2c2_70 else p89_2c2_69) else p89_2c2_68) else (if Nat.ble 67 i then p89_2c2_67 else p89_2c2_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_2c2_65 else p89_2c2_64) else p89_2c2_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_2c2_62 else p89_2c2_61) else p89_2c2_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_2c2_59 else p89_2c2_58) else p89_2c2_57) else (if Nat.ble 56 i then p89_2c2_56 else p89_2c2_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_2c2_54 else p89_2c2_53) else p89_2c2_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_2c2_51 else p89_2c2_50) else p89_2c2_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_2c2_48 else p89_2c2_47) else p89_2c2_46) else (if Nat.ble 45 i then p89_2c2_45 else p89_2c2_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_2c2_43 else p89_2c2_42) else p89_2c2_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_2c2_40 else p89_2c2_39) else p89_2c2_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_2c2_37 else p89_2c2_36) else p89_2c2_35) else (if Nat.ble 34 i then p89_2c2_34 else p89_2c2_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_2c2_32 else p89_2c2_31) else p89_2c2_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_2c2_29 else p89_2c2_28) else p89_2c2_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_2c2_26 else p89_2c2_25) else p89_2c2_24) else (if Nat.ble 23 i then p89_2c2_23 else p89_2c2_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_2c2_21 else p89_2c2_20) else p89_2c2_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_2c2_18 else p89_2c2_17) else p89_2c2_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_2c2_15 else p89_2c2_14) else p89_2c2_13) else (if Nat.ble 12 i then p89_2c2_12 else p89_2c2_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_2c2_10 else p89_2c2_9) else p89_2c2_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_2c2_7 else p89_2c2_6) else p89_2c2_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_2c2_4 else p89_2c2_3) else p89_2c2_2) else (if Nat.ble 1 i then p89_2c2_1 else p89_2c2_0))))))
private def p89_3c2At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_3c2_88 else p89_3c2_87) else p89_3c2_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_3c2_85 else p89_3c2_84) else p89_3c2_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_3c2_82 else p89_3c2_81) else p89_3c2_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_3c2_79 else p89_3c2_78) else p89_3c2_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_3c2_76 else p89_3c2_75) else p89_3c2_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_3c2_73 else p89_3c2_72) else p89_3c2_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_3c2_70 else p89_3c2_69) else p89_3c2_68) else (if Nat.ble 67 i then p89_3c2_67 else p89_3c2_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_3c2_65 else p89_3c2_64) else p89_3c2_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_3c2_62 else p89_3c2_61) else p89_3c2_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_3c2_59 else p89_3c2_58) else p89_3c2_57) else (if Nat.ble 56 i then p89_3c2_56 else p89_3c2_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_3c2_54 else p89_3c2_53) else p89_3c2_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_3c2_51 else p89_3c2_50) else p89_3c2_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_3c2_48 else p89_3c2_47) else p89_3c2_46) else (if Nat.ble 45 i then p89_3c2_45 else p89_3c2_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_3c2_43 else p89_3c2_42) else p89_3c2_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_3c2_40 else p89_3c2_39) else p89_3c2_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_3c2_37 else p89_3c2_36) else p89_3c2_35) else (if Nat.ble 34 i then p89_3c2_34 else p89_3c2_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_3c2_32 else p89_3c2_31) else p89_3c2_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_3c2_29 else p89_3c2_28) else p89_3c2_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_3c2_26 else p89_3c2_25) else p89_3c2_24) else (if Nat.ble 23 i then p89_3c2_23 else p89_3c2_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_3c2_21 else p89_3c2_20) else p89_3c2_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_3c2_18 else p89_3c2_17) else p89_3c2_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_3c2_15 else p89_3c2_14) else p89_3c2_13) else (if Nat.ble 12 i then p89_3c2_12 else p89_3c2_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_3c2_10 else p89_3c2_9) else p89_3c2_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_3c2_7 else p89_3c2_6) else p89_3c2_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_3c2_4 else p89_3c2_3) else p89_3c2_2) else (if Nat.ble 1 i then p89_3c2_1 else p89_3c2_0))))))
private def p89_1c3_0 : List ℕ := [1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_0 : List ℕ := [4352, 65600, 1024, 3072, 16, 1040, 12288, 65552, 131072, 1024, 512, 16400, 8448, 256, 131072]
private def p89_3c3_0 : List ℕ := [3357824, 13889888, 75519904, 288838912, 23011428, 4605572, 104254656, 12346884, 26258528, 309803520, 149318848, 37059648, 34756992, 1150668416, 289271952]
private def p89_1c3_1 : List ℕ := [256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_1 : List ℕ := [132096, 49152, 256, 1048832, 4, 260, 3072, 16388, 32768, 256, 128, 12288, 2112, 64, 32768]
private def p89_3c3_1 : List ℕ := [68439584, 32818264, 53073064, 743101696, 5754904, 6164496, 27668512, 11735296, 25462536, 228503104, 37395216, 16601360, 27750912, 325430160, 98519588]
private def p89_1c3_2 : List ℕ := [0, 32, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0]
private def p89_2c3_2 : List ℕ := [0, 4096, 33280, 131072, 0, 4768, 32, 256, 2080, 147456, 0, 1024, 17568, 36864, 9216]
private def p89_3c3_2 : List ℕ := [6149970, 70409216, 9231104, 22290688, 9968704, 184783680, 34958336, 1798720, 22291520, 32819216, 41621840, 20222464, 48292048, 25244032, 23145536]
private def p89_1c3_3 : List ℕ := [0, 0, 512, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0]
private def p89_2c3_3 : List ℕ := [65664, 2048, 9216, 65536, 4096, 0, 16400, 192, 576, 1536, 64, 512, 0, 262400, 65600]
private def p89_3c3_3 : List ℕ := [40209184, 16809376, 7646752, 281812144, 137782784, 86346368, 542655488, 12477568, 13124288, 47518976, 10783008, 21184256, 1097948320, 16661536, 14138368]
private def p89_1c3_4 : List ℕ := [0, 0, 0, 0, 0, 0, 1024, 4, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_4 : List ℕ := [8192, 32776, 67720, 768, 131080, 0, 0, 0, 267272, 0, 2304, 12288, 0, 0, 0]
private def p89_3c3_4 : List ℕ := [5662752, 294990976, 10602880, 15519744, 122088576, 39365768, 8493888, 46171024, 1710744, 16620040, 78682416, 73747744, 26680064, 583804000, 146999064]
private def p89_1c3_5 : List ℕ := [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_5 : List ℕ := [33024, 12288, 64, 262208, 1, 2112, 524800, 6144, 8192, 64, 32, 3072, 1048592, 16, 8192]
private def p89_3c3_5 : List ℕ := [21842560, 24977684, 47940352, 186168448, 77427460, 7829508, 6933504, 3064832, 145238208, 57387792, 295601284, 10438724, 8509824, 81423044, 24646273]
private def p89_1c3_6 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 256, 64]
private def p89_2c3_6 : List ℕ := [32, 2080, 0, 1056, 0, 16384, 1028, 36, 0, 32772, 0, 16896, 4096, 8193, 2560]
private def p89_3c3_6 : List ℕ := [134638848, 159769032, 4213864, 69849088, 149409864, 107474080, 70412352, 24528416, 19403840, 12142240, 146576640, 1113327648, 28456992, 70635688, 59585576]
private def p89_1c3_7 : List ℕ := [0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 128, 0, 0]
private def p89_2c3_7 : List ℕ := [66, 0, 4096, 0, 1088, 768, 4096, 32768, 524288, 65536, 34816, 0, 192, 16384, 4096]
private def p89_3c3_7 : List ℕ := [71566432, 282049920, 557070402, 7919682, 69878432, 54272896, 404599552, 12820544, 45043968, 23881472, 37271552, 105098592, 14649040, 8459520, 86484032]
private def p89_1c3_8 : List ℕ := [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1024, 0, 0]
private def p89_2c3_8 : List ℕ := [528, 0, 16, 0, 8704, 6144, 16, 128, 2048, 256, 278528, 0, 1536, 64, 16]
private def p89_3c3_8 : List ℕ := [14945032, 108244808, 20042800, 8317720, 17702400, 425798656, 15045633, 73202184, 7645456, 35905552, 272953376, 27196304, 115096192, 12128768, 141638656]
private def p89_1c3_9 : List ℕ := [0, 8, 0, 256, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0]
private def p89_2c3_9 : List ℕ := [0, 1024, 8320, 32768, 0, 263208, 8, 64, 520, 36864, 0, 256, 69896, 9216, 2304]
private def p89_3c3_9 : List ℕ := [1571268, 160139008, 4403904, 7799808, 45626560, 583230464, 10966720, 18266768, 273877264, 41751040, 1105771536, 40689792, 146331648, 18887776, 8930576]
private def p89_1c3_10 : List ℕ := [0, 0, 0, 0, 0, 0, 16, 128, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_10 : List ℕ := [262144, 1048832, 5408, 24576, 2304, 0, 0, 0, 37184, 0, 8224, 393216, 0, 0, 0]
private def p89_3c3_10 : List ℕ := [136272320, 23609488, 28017152, 71903872, 6202240, 33469696, 22037664, 32446340, 35289120, 21892640, 1427460, 5902372, 547203328, 16756224, 37727104]
private def p89_1c3_11 : List ℕ := [0, 0, 4, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0]
private def p89_2c3_11 : List ℕ := [2560, 16, 16448, 512, 65536, 0, 262400, 3072, 1028, 16388, 1024, 4, 0, 6144, 1536]
private def p89_3c3_11 : List ℕ := [18176768, 28943360, 84879744, 46861824, 58073096, 1077840, 58918960, 31082920, 73560152, 71267040, 138466048, 10773056, 42200208, 27282088, 23921160]
private def p89_1c3_12 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 16, 4]
private def p89_2c3_12 : List ℕ := [2, 262146, 0, 4160, 0, 1024, 131584, 4608, 0, 2560, 0, 66560, 256, 640, 65664]
private def p89_3c3_12 : List ℕ := [17880256, 49870336, 384257026, 6854720, 160268544, 29004866, 5714946, 3666000, 328085888, 1074062400, 11813952, 101028992, 141437184, 272740608, 71329344]
private def p89_1c3_13 : List ℕ := [0, 0, 128, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0]
private def p89_2c3_13 : List ℕ := [16416, 512, 2304, 16384, 1024, 0, 12288, 65552, 144, 384, 16, 128, 0, 65600, 16400]
private def p89_3c3_13 : List ℕ := [144204488, 608542248, 4679232, 84086056, 108072192, 23944736, 136711936, 11503904, 22309984, 11945248, 45748256, 223424384, 275076616, 37703432, 11919104]
private def p89_1c3_14 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_14 : List ℕ := [0, 139264, 0, 2176, 41600, 524320, 128, 1024, 0, 8, 1052808, 34816, 131080, 4096, 1024]
private def p89_3c3_14 : List ℕ := [6536736, 9102592, 230076928, 21791300, 43790404, 5146624, 8110404, 64752224, 14969344, 115538752, 36680848, 3585728, 72555008, 29146704, 7294864]
private def p89_1c3_15 : List ℕ := [0, 1, 0, 32, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0]
private def p89_2c3_15 : List ℕ := [0, 128, 33792, 4096, 0, 41089, 2048, 16384, 2112, 4608, 0, 32, 10784, 1152, 288]
private def p89_3c3_15 : List ℕ := [54762264, 154333328, 278451208, 8311424, 544719360, 98057344, 4580536, 19580496, 1136867584, 6365200, 215258240, 55426048, 24579840, 19408388, 5378176]
private def p89_1c3_16 : List ℕ := [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0]
private def p89_2c3_16 : List ℕ := [1152, 16, 2048, 512, 256, 0, 81920, 655360, 128, 65552, 4, 4, 0, 16388, 4097]
private def p89_3c3_16 : List ℕ := [279285376, 5202944, 28267904, 47276928, 52515328, 5152208, 12372880, 22212352, 190565648, 2748192, 66995968, 673633792, 20161392, 18520512, 71869984]
private def p89_1c3_17 : List ℕ := [0, 0, 0, 0, 0, 0, 256, 1, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_17 : List ℕ := [2048, 8194, 82434, 192, 36864, 0, 0, 0, 70912, 0, 131584, 3072, 0, 0, 0]
private def p89_3c3_17 : List ℕ := [14532864, 74075264, 12214304, 14360576, 32094240, 9841442, 8575616, 46399072, 1025410, 272721410, 19695168, 18518816, 6670016, 246614272, 61915584]
private def p89_1c3_18 : List ℕ := [0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private def p89_2c3_18 : List ℕ := [8224, 1024, 131072, 32768, 16384, 0, 2560, 20480, 8192, 3072, 256, 256, 0, 768, 192]
private def p89_3c3_18 : List ℕ := [98967616, 6909504, 37852192, 66531064, 7143440, 34121760, 216952088, 1146588360, 9313280, 6030369, 10560016, 56259456, 143730696, 69108232, 21473408]
private def p89_1c3_19 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 512]
private def p89_2c3_19 : List ℕ := [256, 16640, 0, 8448, 0, 131072, 8224, 288, 0, 160, 0, 135168, 32768, 40, 4104]
private def p89_3c3_19 : List ℕ := [1077102596, 36720448, 33710912, 3048580, 10303364, 281228560, 7693888, 42161920, 155230720, 85601028, 9908932, 14715200, 83014916, 21664320, 72655936]
private def p89_1c3_20 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_20 : List ℕ := [0, 66048, 0, 1032, 70784, 2304, 1024, 8192, 0, 64, 37952, 16512, 576, 32768, 8192]
private def p89_3c3_20 : List ℕ := [18084424, 68562976, 214003720, 38082080, 274338592, 12809760, 19816480, 157483776, 15996416, 372766336, 7325312, 27621384, 37002504, 95287712, 23887432]
private def p89_1c3_21 : List ℕ := [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_21 : List ℕ := [139264, 3072, 16, 65552, 512, 528, 131200, 1536, 2048, 16, 16384, 768, 262148, 4, 2048]
private def p89_3c3_21 : List ℕ := [73650304, 31406145, 13164160, 583543904, 19489920, 2090432, 1117921536, 348723456, 53144080, 48024192, 73967872, 8900112, 3208272, 28775072, 25027232]
private def p89_1c3_22 : List ℕ := [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_22 : List ℕ := [17408, 384, 2, 8194, 64, 4160, 49152, 262208, 256, 4096, 2048, 96, 33792, 1024, 524288]
private def p89_3c3_22 : List ℕ := [10811136, 22005128, 12748448, 81614080, 24969616, 12903576, 148190208, 44147216, 86950914, 6690816, 596227328, 139849986, 3561602, 3768832, 7361600]
private def p89_1c3_23 : List ℕ := [0, 0, 0, 0, 0, 0, 2, 16, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_23 : List ℕ := [32768, 131104, 270880, 3072, 524320, 0, 0, 0, 1069088, 0, 9216, 49152, 0, 0, 0]
private def p89_3c3_23 : List ℕ := [22651008, 4036096, 42411520, 43705104, 137089104, 4183712, 32894736, 176037568, 6842976, 62222400, 2308336, 1009024, 68400416, 155242880, 43002976]
private def p89_1c3_24 : List ℕ := [0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 2, 0, 0]
private def p89_2c3_24 : List ℕ := [2112, 0, 64, 0, 2064, 24576, 64, 512, 8192, 1024, 66048, 0, 6144, 256, 64]
private def p89_3c3_24 : List ℕ := [22049824, 289918496, 13095104, 14274720, 19847488, 1099509760, 58741444, 281280032, 26389568, 142041924, 14133508, 73020032, 309463552, 43929792, 565408304]
private def p89_1c3_25 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 64, 16]
private def p89_2c3_25 : List ℕ := [8, 520, 0, 264, 0, 4096, 524289, 2056, 0, 10240, 0, 4224, 1024, 2560, 262656]
private def p89_3c3_25 : List ℕ := [37982976, 65230896, 169795864, 22178560, 104432656, 93944616, 21811720, 6279488, 150007824, 3117440, 37823232, 353792520, 23883272, 17679392, 16996616]
private def p89_1c3_26 : List ℕ := [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0]
private def p89_2c3_26 : List ℕ := [4608, 64, 8192, 2048, 1024, 0, 160, 1280, 512, 262208, 16, 16, 0, 65552, 16388]
private def p89_3c3_26 : List ℕ := [41827840, 5090816, 2369856, 21253712, 162898432, 20608832, 49491520, 88849408, 1106112, 10992768, 99638592, 8871168, 80645568, 74082048, 287479936]
private def p89_1c3_27 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_27 : List ℕ := [0, 2176, 0, 34, 279042, 9216, 4096, 32768, 0, 256, 20800, 544, 2304, 131072, 32768]
private def p89_3c3_27 : List ℕ := [67621408, 274170024, 575133728, 149708160, 1096306304, 12198656, 11796800, 90182144, 46430592, 15325728, 29284872, 110465066, 4163232, 12215944, 3316002]
private def p89_1c3_28 : List ℕ := [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 8, 0, 0]
private def p89_2c3_28 : List ℕ := [260, 0, 256, 0, 8256, 98304, 256, 2048, 32768, 4096, 264192, 0, 24576, 1024, 256]
private def p89_3c3_28 : List ℕ := [16930944, 17808256, 52372228, 5735556, 6680512, 104636676, 32689424, 43256064, 104510208, 551333168, 9305648, 6613696, 30416929, 137988864, 106813632]
private def p89_1c3_29 : List ℕ := [0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 32, 0, 0]
private def p89_2c3_29 : List ℕ := [1040, 0, 1024, 0, 272, 262208, 1024, 8192, 131072, 16384, 8704, 0, 65552, 4096, 1024]
private def p89_3c3_29 : List ℕ := [28929032, 70708992, 141364752, 6173200, 18059144, 16090128, 128399552, 154159104, 279696384, 41604544, 28183040, 26323776, 21053572, 11023424, 292021520]
private def p89_1c3_30 : List ℕ := [512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_30 : List ℕ := [264192, 32800, 512, 1536, 8, 520, 6144, 32776, 65536, 512, 256, 8200, 4224, 128, 65536]
private def p89_3c3_30 : List ℕ := [136879168, 57252016, 38021968, 1217899008, 11509808, 2568896, 55271520, 22946560, 46667312, 155163776, 74790432, 31106592, 19540128, 575399712, 178174024]
private def p89_1c3_31 : List ℕ := [0, 0, 1024, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0]
private def p89_2c3_31 : List ℕ := [320, 4096, 18432, 131072, 8192, 0, 32800, 384, 1152, 3072, 128, 1024, 0, 524800, 131200]
private def p89_3c3_31 : List ℕ := [12818240, 8465216, 15162496, 26884512, 275563521, 168369472, 11045376, 12378368, 9479552, 94906944, 21500512, 36080128, 49428816, 33290320, 11507712]
private def p89_1c3_32 : List ℕ := [128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_32 : List ℕ := [66048, 24576, 128, 524416, 2, 130, 1049600, 12288, 16384, 128, 64, 6144, 1056, 32, 16384]
private def p89_3c3_32 : List ℕ := [42604304, 49955368, 95847952, 372336896, 137037832, 3082248, 13834256, 5867648, 286284160, 114251552, 21055752, 20877448, 13875456, 162715080, 49259794]
private def p89_1c3_33 : List ℕ := [0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 256, 0, 0]
private def p89_2c3_33 : List ℕ := [132, 0, 4, 0, 2176, 1536, 8192, 65536, 512, 131072, 69632, 0, 384, 32768, 8192]
private def p89_3c3_33 : List ℕ := [137892544, 564067088, 1080471748, 14791300, 5604672, 108545792, 272066304, 19352704, 87983620, 14216708, 72446976, 210188996, 29298080, 4342272, 169823872]
private def p89_1c3_34 : List ℕ := [0, 16, 0, 512, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0]
private def p89_2c3_34 : List ℕ := [0, 2048, 16640, 65536, 0, 526416, 16, 128, 1040, 73728, 0, 512, 139792, 18432, 4608]
private def p89_3c3_34 : List ℕ := [3142536, 35204608, 8807808, 11145344, 6097920, 93177888, 21671424, 34437408, 547754528, 83485704, 56445096, 10111232, 24342536, 29391040, 15765024]
private def p89_1c3_35 : List ℕ := [0, 0, 8, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0]
private def p89_2c3_35 : List ℕ := [5120, 32, 32896, 1024, 131072, 0, 768, 4097, 2056, 32776, 2048, 8, 0, 12288, 3072]
private def p89_3c3_35 : List ℕ := [32161280, 41113602, 1017090, 93330624, 40685584, 2155680, 117837920, 62165840, 1963440, 142534080, 7579648, 15257728, 84400416, 54564176, 47842320]
private def p89_1c3_36 : List ℕ := [0, 0, 256, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0]
private def p89_2c3_36 : List ℕ := [32832, 1024, 4608, 32768, 2048, 0, 24576, 131104, 288, 768, 32, 256, 0, 131200, 32800]
private def p89_3c3_36 : List ℕ := [288408976, 1081884240, 9358464, 166059608, 71249536, 43173184, 271327744, 6238784, 44619968, 23759488, 13808768, 413048704, 548974160, 8330768, 7069184]
private def p89_1c3_37 : List ℕ := [0, 2, 0, 64, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0]
private def p89_2c3_37 : List ℕ := [0, 256, 67584, 8192, 0, 82178, 2, 16, 4224, 9216, 0, 64, 21568, 2304, 576]
private def p89_3c3_37 : List ℕ := [42448432, 40296768, 2411056, 10334464, 16155680, 196114688, 9161072, 39160992, 85312032, 12730400, 411651328, 10237952, 49159680, 38816776, 10756352]
private def p89_1c3_38 : List ℕ := [0, 0, 0, 0, 0, 0, 512, 2, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_38 : List ℕ := [4096, 16388, 164868, 384, 65540, 0, 0, 0, 141824, 0, 1152, 6144, 0, 0, 0]
private def p89_3c3_38 : List ℕ := [19633152, 148019520, 7659584, 24528896, 62092352, 19682884, 16823712, 90177984, 1002756, 8703044, 39357584, 37004880, 13340032, 359043600, 90284932]
private def p89_1c3_39 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 2, 1024]
private def p89_2c3_39 : List ℕ := [512, 33280, 0, 16896, 0, 128, 16448, 576, 0, 320, 0, 270336, 32, 80, 8208]
private def p89_3c3_39 : List ℕ := [2152076312, 73440896, 65325696, 6097160, 20049944, 25717344, 13291648, 67554816, 42157056, 137664008, 2000776, 29430400, 31844888, 34944128, 143215744]
private def p89_1c3_40 : List ℕ := [32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_40 : List ℕ := [16512, 6144, 32, 131104, 1024, 1056, 262400, 3072, 4096, 32, 32768, 1536, 524296, 8, 4096]
private def p89_3c3_40 : List ℕ := [12100352, 12505218, 26066304, 93608256, 38975746, 3914754, 87311872, 672293376, 72750112, 95786368, 147804736, 5223456, 4254912, 57484640, 16516416]
private def p89_1c3_41 : List ℕ := [0, 0, 0, 0, 0, 0, 4, 32, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_41 : List ℕ := [65536, 262208, 525384, 6144, 1048640, 0, 0, 0, 42048, 0, 18432, 98304, 0, 0, 0]
private def p89_3c3_41 : List ℕ := [34821376, 8006688, 17484928, 85314080, 5873824, 8367424, 64217376, 343688577, 9477320, 57352328, 424416, 2001672, 136800832, 285332224, 79717568]
private def p89_1c3_42 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 128, 32]
private def p89_2c3_42 : List ℕ := [16, 1040, 0, 528, 0, 8192, 514, 18, 0, 20480, 0, 8448, 2048, 5120, 525312]
private def p89_3c3_42 : List ℕ := [67581440, 96915556, 2106932, 43571072, 74704932, 187889232, 43623440, 12558976, 9701920, 6234880, 73288320, 695008272, 47766544, 35358784, 33993232]
private def p89_1c3_43 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_43 : List ℕ := [0, 4352, 0, 68, 558084, 18432, 4, 32, 0, 512, 41600, 1088, 4608, 262144, 65536]
private def p89_3c3_43 : List ℕ := [1090624, 11600272, 74806408, 286839552, 46046528, 24397312, 23593600, 180364288, 6788928, 30651456, 20839440, 19701844, 8326464, 24431888, 6632004]
private def p89_1c3_44 : List ℕ := [0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 64, 0, 0]
private def p89_2c3_44 : List ℕ := [2080, 0, 2048, 0, 544, 384, 2048, 16384, 262144, 32768, 17408, 0, 96, 8192, 2048]
private def p89_3c3_44 : List ℕ := [53600304, 141417984, 278537248, 12346400, 35004720, 31394208, 252606848, 274780160, 22784000, 16132992, 20731904, 52647552, 41910632, 5277824, 579850784]
private def p89_1c3_45 : List ℕ := [0, 0, 1, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0]
private def p89_2c3_45 : List ℕ := [640, 8192, 4112, 262144, 16384, 0, 65600, 768, 257, 6144, 256, 2048, 0, 1049600, 262400]
private def p89_3c3_45 : List ℕ := [4675200, 16799424, 29735456, 49576768, 14518274, 336738944, 18946560, 7983618, 18922258, 55628944, 34616512, 72127504, 98857632, 16273568, 10438656]
private def p89_1c3_46 : List ℕ := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 512, 0, 0]
private def p89_2c3_46 : List ℕ := [264, 0, 8, 0, 4352, 3072, 8, 64, 1024, 262144, 139264, 0, 768, 65536, 16384]
private def p89_3c3_46 : List ℕ := [7480704, 54654624, 10021400, 4429064, 8851200, 217091584, 544132608, 38705408, 3822728, 28433416, 136476688, 17921416, 58596160, 8684544, 339647744]
private def p89_1c3_47 : List ℕ := [0, 0, 16, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]
private def p89_2c3_47 : List ℕ := [10240, 64, 288, 2048, 262144, 0, 1536, 8194, 18, 65552, 4096, 16, 0, 24576, 6144]
private def p89_3c3_47 : List ℕ := [22400000, 81965188, 855108, 178276736, 80847136, 4311360, 229387456, 90785444, 3853188, 16698272, 15151108, 30449952, 168800832, 8514208, 70531104]
private def p89_1c3_48 : List ℕ := [0, 4, 0, 128, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
private def p89_2c3_48 : List ℕ := [0, 512, 4160, 16384, 0, 164356, 4, 32, 260, 18432, 0, 128, 43136, 4608, 1152]
private def p89_3c3_48 : List ℕ := [1051744, 80069504, 2463968, 3899904, 31263296, 392229376, 5745376, 11229512, 170476680, 25067776, 823286280, 20344896, 98319360, 10491952, 4727304]
private def p89_1c3_49 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 4, 1]
private def p89_2c3_49 : List ℕ := [1024, 66560, 0, 33792, 0, 256, 32896, 1152, 0, 640, 0, 540672, 64, 160, 16416]
private def p89_3c3_49 : List ℕ := [13378608, 146881792, 130651392, 12194320, 40099888, 51434688, 26583296, 135109632, 84314112, 275328016, 4001552, 58860800, 63689776, 69888256, 286431488]
private def p89_1c3_50 : List ℕ := [0, 0, 0, 0, 0, 0, 8, 64, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_50 : List ℕ := [131072, 524416, 1050768, 12288, 1152, 0, 0, 0, 84096, 0, 4112, 196608, 0, 0, 0]
private def p89_3c3_50 : List ℕ := [68463680, 15997000, 32873728, 170104128, 11485632, 16734848, 44589632, 16616194, 18823632, 14090512, 844738, 3999250, 273601664, 545510912, 153146752]
private def p89_1c3_51 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_51 : List ℕ := [0, 8704, 0, 136, 68104, 36864, 8, 64, 0, 1024, 66824, 2176, 9216, 524288, 131072]
private def p89_3c3_51 : List ℕ := [1591712, 6431520, 148564752, 37070336, 91962048, 48794624, 5264640, 25348096, 13512352, 10995840, 41676833, 35211432, 16652928, 36287008, 10119816]
private def p89_1c3_52 : List ℕ := [0, 0, 2, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0]
private def p89_2c3_52 : List ℕ := [1280, 16384, 8224, 524288, 32768, 0, 131200, 1536, 514, 8194, 512, 4096, 0, 3072, 768]
private def p89_3c3_52 : List ℕ := [9088384, 16567808, 59470912, 90507008, 29036548, 539325696, 29475856, 15672468, 37844516, 111094128, 69233024, 5910560, 164177216, 32506196, 16676868]
private def p89_1c3_53 : List ℕ := [0, 0, 32, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0]
private def p89_2c3_53 : List ℕ := [20480, 128, 576, 4096, 256, 0, 3072, 16388, 36, 131104, 4, 32, 0, 49152, 12288]
private def p89_3c3_53 : List ℕ := [44505232, 155545864, 1186184, 88249088, 27542080, 8622720, 437813632, 13880648, 7673624, 8243008, 28206088, 58803776, 337601664, 10740032, 139490112]
private def p89_1c3_54 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 8, 2]
private def p89_2c3_54 : List ℕ := [1, 133120, 0, 67584, 0, 512, 65792, 2304, 0, 1280, 0, 1081344, 128, 320, 32832]
private def p89_3c3_54 : List ℕ := [8940128, 25197184, 261300737, 11811872, 80134272, 98611616, 2859520, 1849376, 168366208, 546463776, 5906976, 50580000, 92793440, 138728448, 36254208]
private def p89_1c3_55 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_55 : List ℕ := [0, 17408, 0, 272, 136208, 73728, 16, 128, 0, 1, 133648, 4352, 18432, 512, 128]
private def p89_3c3_55 : List ℕ := [3052416, 4347520, 297129504, 69817408, 183924096, 30513152, 6320648, 50548808, 27024704, 21909800, 83353666, 1250640, 16536832, 72553546, 18139410]
private def p89_1c3_56 : List ℕ := [0, 0, 64, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0]
private def p89_2c3_56 : List ℕ := [40960, 256, 1152, 8192, 512, 0, 6144, 32776, 72, 192, 8, 64, 0, 32800, 8200]
private def p89_3c3_56 : List ℕ := [89002276, 310559508, 2372368, 176227972, 55084160, 13053184, 336922368, 8896144, 15347248, 6005376, 56412176, 113284288, 674155264, 18859904, 10151808]
private def p89_1c3_57 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_57 : List ℕ := [0, 34816, 0, 544, 10400, 147456, 32, 256, 0, 2, 263202, 8704, 36864, 1024, 256]
private def p89_3c3_57 : List ℕ := [5957448, 4502784, 57650240, 5482624, 300772096, 61026304, 2160656, 17252496, 20511360, 31242832, 165659268, 1453216, 33073664, 141962900, 35492772]
private def p89_1c3_58 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_58 : List ℕ := [0, 69632, 0, 1088, 20800, 262160, 64, 512, 0, 4, 526404, 17408, 65540, 2048, 512]
private def p89_3c3_58 : List ℕ := [3268368, 9005568, 115038464, 10965248, 593094176, 21438464, 4059296, 32408864, 7484672, 58293408, 60918024, 2906432, 40993792, 282877736, 70723528]
private def p89_1c3_59 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_59 : List ℕ := [2096128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_3c3_59 : List ℕ := [8908544, 134283200, 2096128, 6288384, 32752, 2128880, 25153536, 134184944, 268304384, 2096128, 1048064, 33570800, 17293056, 524032, 268304384]
private def p89_1c3_60 : List ℕ := [0, 1024, 0, 16, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0]
private def p89_2c3_60 : List ℕ := [0, 64, 16896, 2048, 0, 21568, 1024, 8192, 1056, 2304, 0, 16, 529424, 576, 144]
private def p89_3c3_60 : List ℕ := [27651336, 77166664, 139233792, 4155712, 276813952, 52172864, 2298456, 9855752, 569481856, 271486984, 250165824, 27713024, 13075968, 76780290, 19458112]
private def p89_1c3_61 : List ℕ := [0, 512, 0, 8, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0]
private def p89_2c3_61 : List ℕ := [0, 32, 532480, 1024, 0, 10784, 512, 4096, 33280, 1152, 0, 8, 264712, 288, 72]
private def p89_3c3_61 : List ℕ := [81032772, 40679460, 79049472, 69153952, 142599232, 26086432, 17934628, 5124388, 285330464, 137315588, 125148416, 14380544, 6537984, 306956545, 76870656]
private def p89_1c3_62 : List ℕ := [0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0]
private def p89_2c3_62 : List ℕ := [576, 8, 1024, 256, 128, 0, 40960, 327680, 64, 49152, 2, 2, 0, 12288, 3072]
private def p89_3c3_62 : List ℕ := [140690752, 70725632, 14133952, 58224576, 26257664, 2838120, 39855496, 12285248, 95282824, 2029136, 33497984, 890194688, 10146200, 9424016, 52736768]
private def p89_1c3_63 : List ℕ := [0, 256, 0, 4, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0]
private def p89_2c3_63 : List ℕ := [0, 16, 266240, 512, 0, 5392, 256, 2048, 16640, 1048640, 0, 4, 132356, 262160, 65540]
private def p89_3c3_63 : List ℕ := [40549138, 22468610, 39524736, 35657792, 71299616, 29812240, 10019472, 2599040, 142665232, 102199936, 62574208, 24483328, 7461248, 161863808, 41055488]
private def p89_1c3_64 : List ℕ := [0, 0, 0, 0, 0, 0, 128, 1024, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_64 : List ℕ := [1024, 4097, 43264, 96, 18432, 0, 0, 0, 297472, 0, 65792, 1536, 0, 0, 0]
private def p89_3c3_64 : List ℕ := [8576512, 53806656, 14524416, 543789056, 49585168, 4920721, 138571008, 24771632, 1038784, 144747264, 10371616, 13451664, 3335008, 126451328, 31743840]
private def p89_1c3_65 : List ℕ := [0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]
private def p89_2c3_65 : List ℕ := [288, 8192, 512, 262144, 64, 0, 20480, 163840, 32, 24576, 1, 2048, 0, 6144, 1536]
private def p89_3c3_65 : List ℕ := [70345376, 36410880, 15582496, 62650336, 13128832, 270812448, 19935936, 6208128, 48173632, 38744872, 16748992, 445359360, 76611656, 14144584, 28726528]
private def p89_1c3_66 : List ℕ := [0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0]
private def p89_2c3_66 : List ℕ := [4112, 512, 65536, 16384, 8192, 0, 1280, 10240, 4096, 1536, 128, 128, 0, 384, 96]
private def p89_3c3_66 : List ℕ := [49483808, 21271840, 18926096, 33543924, 142980608, 92521488, 108492420, 573425188, 4656640, 3016208, 142068736, 32584000, 90730500, 35078148, 10867712]
private def p89_1c3_67 : List ℕ := [0, 128, 0, 2, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0]
private def p89_2c3_67 : List ℕ := [0, 8, 133120, 256, 0, 2696, 128, 1024, 8320, 589824, 0, 2, 66178, 147456, 36864]
private def p89_3c3_67 : List ℕ := [20276616, 279540736, 19762368, 22086656, 35649808, 15954184, 139685960, 6015808, 71332616, 53720128, 31287104, 80365824, 3992640, 81586944, 87734848]
private def p89_1c3_68 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1024, 256]
private def p89_2c3_68 : List ℕ := [128, 8320, 0, 4224, 0, 65536, 4112, 144, 0, 80, 0, 67584, 16384, 20, 2052]
private def p89_3c3_68 : List ℕ := [538551298, 89628576, 16855456, 2637858, 26440482, 408935040, 3912448, 21604992, 77615360, 42804608, 543728960, 25174688, 108587648, 12928288, 36852000]
private def p89_1c3_69 : List ℕ := [0, 0, 0, 0, 0, 0, 64, 512, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_69 : List ℕ := [512, 3072, 21632, 32800, 9216, 0, 0, 0, 148736, 0, 32896, 524800, 0, 0, 0]
private def p89_3c3_69 : List ℕ := [4288256, 27034336, 41848320, 276086784, 24792584, 44514952, 71381632, 29154840, 2681024, 77089920, 5185808, 6758584, 12704928, 64404736, 16166688]
private def p89_1c3_70 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_70 : List ℕ := [0, 557056, 0, 8704, 35392, 1152, 512, 4096, 0, 32, 18976, 139264, 288, 16384, 4096]
private def p89_3c3_70 : List ℕ := [9042212, 34314240, 651995140, 20089104, 137169296, 17442304, 10432272, 82934144, 42060288, 187562240, 3662656, 13818880, 289433984, 47938624, 12017408]
private def p89_1c3_71 : List ℕ := [0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]
private def p89_2c3_71 : List ℕ := [144, 4096, 256, 131072, 65536, 0, 10240, 81920, 16, 12288, 1024, 1024, 0, 3072, 768]
private def p89_3c3_71 : List ℕ := [43589952, 19253504, 141943440, 64863216, 23333440, 135406224, 12588128, 24065344, 32471328, 22516628, 8636512, 222941696, 38305828, 7858340, 14559776]
private def p89_1c3_72 : List ℕ := [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_72 : List ℕ := [69632, 1536, 8, 32776, 256, 264, 196608, 1048832, 1024, 8, 8192, 384, 131074, 2, 1024]
private def p89_3c3_72 : List ℕ := [37873216, 19896352, 50862784, 291870208, 28610112, 1045216, 558960768, 174361728, 331034632, 24012096, 104322048, 6022152, 1604136, 14387536, 12513616]
private def p89_1c3_73 : List ℕ := [0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0]
private def p89_2c3_73 : List ℕ := [18432, 256, 32768, 8192, 4096, 0, 640, 5120, 2048, 768, 64, 64, 0, 192, 48]
private def p89_3c3_73 : List ℕ := [167278608, 13780112, 9479424, 83864434, 72014336, 46801152, 188529410, 288284690, 4424448, 1524480, 87803392, 17078048, 313673728, 17543168, 7529984]
private def p89_1c3_74 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_74 : List ℕ := [8704, 131200, 1, 6144, 32, 2080, 24576, 131104, 128, 2048, 1024, 32800, 16896, 512, 262144]
private def p89_3c3_74 : List ℕ := [5405568, 11010752, 142622544, 41069056, 12484808, 9211144, 74226112, 23121672, 51990977, 607030272, 298113664, 69927040, 69513984, 152805632, 41411104]
private def p89_1c3_75 : List ℕ := [0, 64, 0, 1, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0]
private def p89_2c3_75 : List ℕ := [0, 4, 66560, 128, 0, 9536, 64, 512, 4160, 294912, 0, 1, 35136, 73728, 18432]
private def p89_3c3_75 : List ℕ := [12299940, 139770368, 9946688, 11043328, 19937408, 33130628, 69908484, 3531936, 44050820, 27908128, 83243680, 40182912, 8284704, 41055488, 43932928]
private def p89_1c3_76 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 8, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_76 : List ℕ := [16384, 65552, 135440, 1536, 262160, 0, 0, 0, 534544, 0, 4608, 24576, 0, 0, 0]
private def p89_3c3_76 : List ℕ := [11325504, 572164864, 21205760, 30761096, 104768264, 3270928, 16971400, 92211040, 3421488, 31143952, 20576104, 143041216, 34494976, 94390464, 25693744]
private def p89_1c3_77 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 512, 128]
private def p89_2c3_77 : List ℕ := [64, 4160, 0, 2112, 0, 32768, 2056, 72, 0, 40, 0, 33792, 8192, 10, 1026]
private def p89_3c3_77 : List ℕ := [269275649, 47041424, 8427728, 1353728, 298819728, 213900096, 6148480, 44340544, 38807680, 21664320, 293153280, 13144128, 56651968, 140616336, 51964048]
private def p89_1c3_78 : List ℕ := [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0]
private def p89_2c3_78 : List ℕ := [1056, 0, 32, 0, 17408, 12288, 32, 256, 4096, 512, 557056, 0, 3072, 128, 32]
private def p89_3c3_78 : List ℕ := [29890064, 145221264, 40085600, 15521872, 14116000, 549754880, 30025762, 145880336, 15290912, 71807010, 7132258, 36575520, 154731776, 22161408, 282753280]
private def p89_1c3_79 : List ℕ := [0, 0, 0, 0, 0, 0, 32, 256, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_79 : List ℕ := [524288, 1536, 10816, 16400, 4608, 0, 0, 0, 74368, 0, 16448, 262400, 0, 0, 0]
private def p89_3c3_79 : List ℕ := [272544640, 47087968, 21448192, 139615488, 12404480, 22789696, 41979200, 48123656, 68416608, 39068992, 2854920, 11771992, 10675728, 32333376, 75159440]
private def p89_1c3_80 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 32, 8]
private def p89_2c3_80 : List ℕ := [4, 260, 0, 132, 0, 2048, 263168, 9216, 0, 5120, 0, 2112, 512, 1280, 131328]
private def p89_3c3_80 : List ℕ := [35760512, 99707920, 223520772, 12661376, 320537088, 46972308, 10905860, 3139744, 622109696, 1558720, 23627904, 202049796, 11941636, 8839696, 8498308]
private def p89_1c3_81 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_81 : List ℕ := [0, 278528, 0, 4352, 17696, 1048640, 256, 2048, 0, 16, 9488, 69632, 262160, 8192, 2048]
private def p89_3c3_81 : List ℕ := [4656208, 17157120, 326001664, 10044552, 70811784, 10293248, 13600648, 108543168, 21554176, 227933312, 73099680, 6909440, 145110016, 57507360, 14393216]
private def p89_1c3_82 : List ℕ := [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0]
private def p89_2c3_82 : List ℕ := [2304, 32, 4096, 1024, 512, 0, 32832, 262656, 256, 131104, 8, 8, 0, 32776, 8194]
private def p89_3c3_82 : List ℕ := [557522688, 4117504, 12255104, 27412256, 86165504, 10304416, 24745760, 44424704, 76668704, 5496384, 66653824, 273001984, 40322784, 37041024, 143739968]
private def p89_1c3_83 : List ℕ := [0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]
private def p89_2c3_83 : List ℕ := [72, 2048, 262144, 65536, 32768, 0, 5120, 40960, 16384, 6144, 512, 512, 0, 1536, 384]
private def p89_3c3_83 : List ℕ := [55398528, 10674816, 75688008, 65969656, 13762848, 67703112, 31447600, 146217616, 16530432, 12044362, 4351008, 111732864, 19152914, 138212370, 40850688]
private def p89_1c3_84 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_84 : List ℕ := [0, 1088, 0, 17, 141568, 4608, 2048, 16384, 0, 128, 75904, 272, 1152, 65536, 16384]
private def p89_3c3_84 : List ℕ := [36168848, 137117764, 291759120, 75902144, 548677184, 6099328, 39501952, 313919488, 23477312, 141847808, 14650624, 55240721, 2081616, 39654208, 10044560]
private def p89_1c3_85 : List ℕ := [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c3_85 : List ℕ := [34816, 768, 4, 16388, 128, 132, 98304, 524416, 512, 8192, 4096, 192, 65537, 2048, 1048576]
private def p89_3c3_85 : List ℕ := [19460640, 44010256, 25431392, 163228160, 14305056, 653616, 296314912, 87770400, 165517316, 12333568, 52161024, 279699972, 834820, 7275648, 14657696]
private def p89_1c3_86 : List ℕ := [0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 4, 0, 0]
private def p89_2c3_86 : List ℕ := [4224, 0, 128, 0, 4128, 49152, 128, 1024, 16384, 2048, 132096, 0, 12288, 512, 128]
private def p89_3c3_86 : List ℕ := [44099648, 9690176, 26190208, 19640896, 3471264, 52453440, 116958856, 558367808, 52779136, 284051096, 8845080, 3503360, 82285584, 71090560, 1126624352]
private def p89_1c3_87 : List ℕ := [0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0]
private def p89_2c3_87 : List ℕ := [9216, 128, 16384, 4096, 2048, 0, 320, 2560, 1024, 524416, 32, 32, 0, 131104, 32776]
private def p89_3c3_87 : List ℕ := [83655680, 7954496, 4739712, 42472625, 36007168, 31785088, 94790784, 144160768, 2212224, 21723520, 43901696, 17185552, 158932992, 14011904, 541421824]
private def p89_1c3_88 : List ℕ := [0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 16, 0, 0]
private def p89_2c3_88 : List ℕ := [520, 0, 512, 0, 136, 196608, 512, 4096, 65536, 8192, 4352, 0, 49152, 2048, 512]
private def p89_3c3_88 : List ℕ := [14996736, 35354496, 71206408, 3086600, 9168768, 209273352, 64723808, 81271808, 206924288, 29186784, 18545792, 13161888, 60833858, 7607840, 146534792]
private def p89_1c3At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_1c3_88 else p89_1c3_87) else p89_1c3_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_1c3_85 else p89_1c3_84) else p89_1c3_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_1c3_82 else p89_1c3_81) else p89_1c3_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_1c3_79 else p89_1c3_78) else p89_1c3_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_1c3_76 else p89_1c3_75) else p89_1c3_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_1c3_73 else p89_1c3_72) else p89_1c3_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_1c3_70 else p89_1c3_69) else p89_1c3_68) else (if Nat.ble 67 i then p89_1c3_67 else p89_1c3_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_1c3_65 else p89_1c3_64) else p89_1c3_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_1c3_62 else p89_1c3_61) else p89_1c3_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_1c3_59 else p89_1c3_58) else p89_1c3_57) else (if Nat.ble 56 i then p89_1c3_56 else p89_1c3_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_1c3_54 else p89_1c3_53) else p89_1c3_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_1c3_51 else p89_1c3_50) else p89_1c3_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_1c3_48 else p89_1c3_47) else p89_1c3_46) else (if Nat.ble 45 i then p89_1c3_45 else p89_1c3_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_1c3_43 else p89_1c3_42) else p89_1c3_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_1c3_40 else p89_1c3_39) else p89_1c3_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_1c3_37 else p89_1c3_36) else p89_1c3_35) else (if Nat.ble 34 i then p89_1c3_34 else p89_1c3_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_1c3_32 else p89_1c3_31) else p89_1c3_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_1c3_29 else p89_1c3_28) else p89_1c3_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_1c3_26 else p89_1c3_25) else p89_1c3_24) else (if Nat.ble 23 i then p89_1c3_23 else p89_1c3_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_1c3_21 else p89_1c3_20) else p89_1c3_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_1c3_18 else p89_1c3_17) else p89_1c3_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_1c3_15 else p89_1c3_14) else p89_1c3_13) else (if Nat.ble 12 i then p89_1c3_12 else p89_1c3_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_1c3_10 else p89_1c3_9) else p89_1c3_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_1c3_7 else p89_1c3_6) else p89_1c3_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_1c3_4 else p89_1c3_3) else p89_1c3_2) else (if Nat.ble 1 i then p89_1c3_1 else p89_1c3_0))))))
private def p89_2c3At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_2c3_88 else p89_2c3_87) else p89_2c3_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_2c3_85 else p89_2c3_84) else p89_2c3_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_2c3_82 else p89_2c3_81) else p89_2c3_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_2c3_79 else p89_2c3_78) else p89_2c3_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_2c3_76 else p89_2c3_75) else p89_2c3_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_2c3_73 else p89_2c3_72) else p89_2c3_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_2c3_70 else p89_2c3_69) else p89_2c3_68) else (if Nat.ble 67 i then p89_2c3_67 else p89_2c3_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_2c3_65 else p89_2c3_64) else p89_2c3_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_2c3_62 else p89_2c3_61) else p89_2c3_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_2c3_59 else p89_2c3_58) else p89_2c3_57) else (if Nat.ble 56 i then p89_2c3_56 else p89_2c3_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_2c3_54 else p89_2c3_53) else p89_2c3_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_2c3_51 else p89_2c3_50) else p89_2c3_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_2c3_48 else p89_2c3_47) else p89_2c3_46) else (if Nat.ble 45 i then p89_2c3_45 else p89_2c3_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_2c3_43 else p89_2c3_42) else p89_2c3_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_2c3_40 else p89_2c3_39) else p89_2c3_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_2c3_37 else p89_2c3_36) else p89_2c3_35) else (if Nat.ble 34 i then p89_2c3_34 else p89_2c3_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_2c3_32 else p89_2c3_31) else p89_2c3_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_2c3_29 else p89_2c3_28) else p89_2c3_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_2c3_26 else p89_2c3_25) else p89_2c3_24) else (if Nat.ble 23 i then p89_2c3_23 else p89_2c3_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_2c3_21 else p89_2c3_20) else p89_2c3_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_2c3_18 else p89_2c3_17) else p89_2c3_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_2c3_15 else p89_2c3_14) else p89_2c3_13) else (if Nat.ble 12 i then p89_2c3_12 else p89_2c3_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_2c3_10 else p89_2c3_9) else p89_2c3_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_2c3_7 else p89_2c3_6) else p89_2c3_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_2c3_4 else p89_2c3_3) else p89_2c3_2) else (if Nat.ble 1 i then p89_2c3_1 else p89_2c3_0))))))
private def p89_3c3At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_3c3_88 else p89_3c3_87) else p89_3c3_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_3c3_85 else p89_3c3_84) else p89_3c3_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_3c3_82 else p89_3c3_81) else p89_3c3_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_3c3_79 else p89_3c3_78) else p89_3c3_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_3c3_76 else p89_3c3_75) else p89_3c3_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_3c3_73 else p89_3c3_72) else p89_3c3_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_3c3_70 else p89_3c3_69) else p89_3c3_68) else (if Nat.ble 67 i then p89_3c3_67 else p89_3c3_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_3c3_65 else p89_3c3_64) else p89_3c3_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_3c3_62 else p89_3c3_61) else p89_3c3_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_3c3_59 else p89_3c3_58) else p89_3c3_57) else (if Nat.ble 56 i then p89_3c3_56 else p89_3c3_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_3c3_54 else p89_3c3_53) else p89_3c3_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_3c3_51 else p89_3c3_50) else p89_3c3_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_3c3_48 else p89_3c3_47) else p89_3c3_46) else (if Nat.ble 45 i then p89_3c3_45 else p89_3c3_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_3c3_43 else p89_3c3_42) else p89_3c3_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_3c3_40 else p89_3c3_39) else p89_3c3_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_3c3_37 else p89_3c3_36) else p89_3c3_35) else (if Nat.ble 34 i then p89_3c3_34 else p89_3c3_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_3c3_32 else p89_3c3_31) else p89_3c3_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_3c3_29 else p89_3c3_28) else p89_3c3_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_3c3_26 else p89_3c3_25) else p89_3c3_24) else (if Nat.ble 23 i then p89_3c3_23 else p89_3c3_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_3c3_21 else p89_3c3_20) else p89_3c3_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_3c3_18 else p89_3c3_17) else p89_3c3_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_3c3_15 else p89_3c3_14) else p89_3c3_13) else (if Nat.ble 12 i then p89_3c3_12 else p89_3c3_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_3c3_10 else p89_3c3_9) else p89_3c3_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_3c3_7 else p89_3c3_6) else p89_3c3_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_3c3_4 else p89_3c3_3) else p89_3c3_2) else (if Nat.ble 1 i then p89_3c3_1 else p89_3c3_0))))))
private def p89_1c4_0 : List ℕ := [0, 0, 0, 0, 64, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_0 : List ℕ := [384, 0, 1536, 16384, 272, 0, 0, 2176, 1048576, 16384, 6144, 65536, 256, 266240, 65536]
private def p89_3c4_0 : List ℕ := [12702816, 76303360, 31913360, 573819920, 43982912, 7127104, 7563264, 68755008, 42214224, 11575312, 60511840, 14177328, 74724928, 18492064, 144652352]
private def p89_1c4_1 : List ℕ := [0, 0, 0, 0, 16, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_1 : List ℕ := [96, 0, 384, 4096, 8256, 0, 0, 66048, 262144, 4096, 1536, 16384, 64, 66560, 16384]
private def p89_3c4_1 : List ℕ := [5320960, 19599872, 16559364, 414903556, 15220736, 1814528, 3986944, 50988816, 161736788, 4989956, 15930384, 12993284, 18713984, 47675520, 49263888]
private def p89_1c4_2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_2 : List ℕ := [2048, 512, 8192, 263168, 0, 32, 2048, 0, 16640, 0, 16, 1040, 0, 8784, 4608]
private def p89_3c4_2 : List ℕ := [14389760, 410929808, 39152416, 111891848, 140540672, 63955872, 561969800, 7791273, 4615552, 4984352, 152155392, 45207840, 20810920, 24146024, 11572768]
private def p89_1c4_3 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 16, 0, 0, 0]
private def p89_2c4_3 : List ℕ := [1536, 2, 2050, 8200, 4104, 256, 8, 32832, 4608, 2048, 8200, 524320, 32, 0, 32800]
private def p89_3c4_3 : List ℕ := [55736352, 42359168, 72024192, 20370432, 6742176, 12620432, 135865872, 53675392, 71030480, 74131712, 283904512, 15994720, 22160528, 565775936, 11261440]
private def p89_1c4_4 : List ℕ := [32, 0, 128, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 0]
private def p89_2c4_4 : List ℕ := [0, 540672, 0, 0, 512, 33792, 66560, 4096, 33860, 65540, 0, 133636, 1152, 0, 0]
private def p89_3c4_4 : List ℕ := [29774986, 1979712, 82810728, 52111490, 1532994, 143356416, 7918848, 2831376, 13685952, 61175296, 4246944, 70166792, 39635976, 15436160, 207659912]
private def p89_1c4_5 : List ℕ := [0, 0, 0, 0, 4, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_5 : List ℕ := [16400, 0, 65600, 1024, 2064, 0, 0, 16512, 65536, 1024, 262400, 4096, 16, 540672, 4096]
private def p89_3c4_5 : List ℕ := [2378304, 482817152, 4141888, 103727936, 73239424, 30323456, 303625216, 15113536, 57770240, 39241856, 3990784, 72684608, 147804736, 12704928, 12324160]
private def p89_1c4_6 : List ℕ := [0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32]
private def p89_2c4_6 : List ℕ := [288, 34816, 1152, 524352, 4096, 264192, 139264, 32768, 0, 0, 4608, 0, 0, 2048, 1280]
private def p89_3c4_6 : List ℕ := [162689280, 9945288, 617219072, 24489472, 25609728, 294080524, 18819872, 68629504, 2139684, 75752996, 303543312, 9701920, 73288320, 30997520, 29792788]
private def p89_1c4_7 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0]
private def p89_2c4_7 : List ℕ := [262144, 24576, 512, 512, 8448, 1536, 32800, 33, 2048, 544, 2048, 262144, 17408, 96, 2048]
private def p89_3c4_7 : List ℕ := [30608208, 6099728, 53784640, 44626944, 23350336, 88518912, 15916144, 37879344, 278602752, 37100848, 202561792, 26714240, 23090048, 8388960, 44355584]
private def p89_1c4_8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0]
private def p89_2c4_8 : List ℕ := [1024, 196608, 2, 2, 67584, 12288, 262400, 264, 8, 4352, 8, 1024, 139264, 768, 8]
private def p89_3c4_8 : List ℕ := [9968320, 13425664, 27034496, 20062976, 149858432, 538332176, 52883856, 7480704, 10561808, 26144256, 7523840, 3839104, 172110864, 66063616, 79727872]
private def p89_1c4_9 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_9 : List ℕ := [512, 262144, 2048, 65792, 0, 16384, 1048576, 0, 4160, 0, 4, 260, 0, 34948, 1152]
private def p89_3c4_9 : List ℕ := [146134144, 115317408, 43588168, 28365986, 39458432, 17823080, 157310602, 1964706, 2201952, 22813280, 39152416, 145454152, 552885768, 73165824, 4465288]
private def p89_1c4_10 : List ℕ := [1024, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0]
private def p89_2c4_10 : List ℕ := [0, 8448, 0, 0, 16384, 528, 1040, 131072, 2704, 1152, 0, 18592, 4112, 0, 0]
private def p89_3c4_10 : List ℕ := [119523168, 25612292, 406292100, 11593808, 12725652, 25051712, 102449168, 68136160, 282312960, 7293376, 11018832, 23179648, 1765888, 340677760, 21221696]
private def p89_1c4_11 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 256, 0, 0, 0]
private def p89_2c4_11 : List ℕ := [24576, 32, 32800, 192, 160, 4096, 128, 1280, 8224, 32768, 131200, 4608, 512, 0, 768]
private def p89_3c4_11 : List ℕ := [79663040, 139549448, 49299712, 28276736, 1758336, 32107792, 21064992, 9874432, 45060032, 96120832, 163644424, 53614604, 337537408, 21755144, 79036676]
private def p89_1c4_12 : List ℕ := [0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
private def p89_2c4_12 : List ℕ := [36864, 2176, 147456, 40960, 256, 16512, 8704, 2048, 0, 0, 589824, 0, 0, 128, 32832]
private def p89_3c4_12 : List ℕ := [27231872, 610620416, 106831360, 11290688, 6382400, 56635904, 27611200, 42543680, 192130560, 80199776, 23818753, 164042944, 5906976, 71766656, 35664672]
private def p89_1c4_13 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 4, 0, 0, 0]
private def p89_2c4_13 : List ℕ := [524416, 1024, 1536, 2050, 1026, 131072, 4096, 8208, 1152, 512, 6144, 131080, 8, 0, 8200]
private def p89_3c4_13 : List ℕ := [81010184, 14978560, 286310432, 6140672, 10070056, 11809824, 34760704, 80494944, 19141392, 55346176, 71500160, 13513136, 27066384, 141738752, 7007616]
private def p89_1c4_14 : List ℕ := [0, 256, 0, 0, 0, 16, 1024, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_14 : List ℕ := [8192, 8, 32768, 128, 0, 1024, 32, 0, 0, 20800, 64, 0, 526404, 65540, 512]
private def p89_3c4_14 : List ℕ := [277487104, 61786496, 36665376, 79160480, 548975888, 17830384, 179803778, 3792400, 115038464, 21895202, 4120706, 7484672, 155129152, 36277504, 46225032]
private def p89_1c4_15 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_15 : List ℕ := [131072, 32768, 524288, 8224, 0, 2048, 131072, 0, 16896, 0, 1024, 1056, 0, 5392, 144]
private def p89_3c4_15 : List ℕ := [156643968, 16150532, 5849733, 4078480, 16854032, 35858048, 21369488, 27528516, 139225604, 272359680, 6498900, 603019904, 107629120, 12289920, 2689088]
private def p89_1c4_16 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 16, 0, 0]
private def p89_2c4_16 : List ℕ := [2560, 1536, 10240, 768, 16448, 65600, 6144, 576, 1024, 128, 40960, 64, 4096, 0, 3072]
private def p89_3c4_16 : List ℕ := [42367552, 46105320, 135932160, 42726496, 22040616, 32240680, 16731040, 142786880, 15313024, 63987968, 6579464, 97378952, 34546048, 10375464, 36197008]
private def p89_1c4_17 : List ℕ := [8, 0, 32, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 0]
private def p89_2c4_17 : List ℕ := [0, 135168, 0, 0, 128, 8448, 16640, 1024, 41217, 18432, 0, 35456, 65792, 0, 0]
private def p89_3c4_17 : List ℕ := [275818752, 7307344, 21509200, 17221152, 68246416, 371481600, 29229376, 7266432, 8203280, 16079872, 4287808, 84883904, 26682112, 3859040, 68688096]
private def p89_1c4_18 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 1024, 0, 0]
private def p89_2c4_18 : List ℕ := [80, 48, 320, 16400, 1048578, 2050, 192, 4112, 65536, 8192, 1280, 4096, 262144, 0, 65600]
private def p89_3c4_18 : List ℕ := [545027656, 35026432, 33675552, 16833040, 282882560, 3957760, 134865408, 116625408, 27343360, 272924168, 116868744, 138808832, 72356104, 73969664, 27505728]
private def p89_1c4_19 : List ℕ := [0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256]
private def p89_2c4_19 : List ℕ := [2304, 136, 9216, 2560, 32768, 1032, 544, 262144, 0, 0, 36864, 0, 0, 16384, 2052]
private def p89_3c4_19 : List ℕ := [68990976, 52836672, 7659520, 11325504, 203829760, 4456800, 43656448, 540651520, 17117472, 13536194, 5157024, 77615360, 4954466, 175659650, 36327968]
private def p89_1c4_20 : List ℕ := [0, 1, 0, 0, 0, 128, 4, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_20 : List ℕ := [65536, 64, 262144, 1024, 0, 8192, 256, 0, 0, 35392, 512, 0, 18976, 288, 4096]
private def p89_3c4_20 : List ℕ := [6058144, 7924768, 19516288, 557741352, 29756548, 103864704, 29308176, 13234468, 107001860, 137169296, 10432272, 7998208, 25278976, 18501252, 84391140]
private def p89_1c4_21 : List ℕ := [0, 0, 0, 0, 1, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_21 : List ℕ := [4100, 0, 16400, 256, 8704, 0, 0, 69632, 16384, 524288, 65600, 1024, 8192, 135168, 1024]
private def p89_3c4_21 : List ℕ := [35475456, 121490336, 140558992, 28421136, 30952128, 41151664, 79050496, 37873216, 149118784, 11972096, 559091776, 26588416, 39080064, 37238312, 13037648]
private def p89_1c4_22 : List ℕ := [0, 0, 0, 0, 256, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_22 : List ℕ := [1536, 0, 6144, 65536, 1088, 0, 0, 8704, 2048, 65536, 24576, 128, 1024, 1064960, 262144]
private def p89_3c4_22 : List ℕ := [8888704, 300988432, 27006544, 6176896, 175767888, 24054144, 13353024, 273709952, 24191312, 12763200, 107633152, 43477504, 298375680, 6235073, 3746304]
private def p89_1c4_23 : List ℕ := [128, 0, 512, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private def p89_2c4_23 : List ℕ := [0, 1056, 0, 0, 2048, 66, 130, 16384, 135440, 262160, 0, 534544, 4608, 0, 0]
private def p89_3c4_23 : List ℕ := [49927720, 3661088, 54554016, 140321800, 6131976, 28432384, 14644352, 11325504, 54743808, 69068584, 16447368, 280667168, 2333240, 42584720, 558143008]
private def p89_1c4_24 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]
private def p89_2c4_24 : List ℕ := [4096, 524416, 8, 8, 270336, 32776, 1536, 1056, 32, 1032, 32, 4096, 33024, 3072, 32]
private def p89_3c4_24 : List ℕ := [31447828, 3387396, 74436176, 71728196, 60728832, 3749440, 10274384, 11057664, 8709184, 79095968, 29374816, 13260288, 15516770, 188793856, 284816656]
private def p89_1c4_25 : List ℕ := [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]
private def p89_2c4_25 : List ℕ := [16448, 8704, 65792, 163840, 1024, 66048, 34816, 8192, 0, 0, 263168, 0, 0, 512, 131328]
private def p89_3c4_25 : List ℕ := [41851392, 279244816, 159021056, 7432448, 23433472, 91341313, 39045440, 153405696, 84906120, 52478344, 94750980, 75003912, 18911616, 16133892, 8498308]
private def p89_1c4_26 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 64, 0, 0]
private def p89_2c4_26 : List ℕ := [5, 6144, 20, 3072, 65792, 262400, 24576, 2304, 4096, 512, 80, 256, 16384, 0, 12288]
private def p89_3c4_26 : List ℕ := [169470208, 11490720, 543728640, 170905984, 20955360, 118154560, 45635360, 33490688, 5901216, 232370432, 26317856, 8937568, 54011552, 41501856, 144788032]
private def p89_1c4_27 : List ℕ := [0, 4, 0, 0, 0, 512, 16, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_27 : List ℕ := [262144, 256, 1048576, 4096, 0, 32768, 1024, 0, 0, 139521, 2048, 0, 10400, 1152, 16384]
private def p89_3c4_27 : List ℕ := [5363330, 21218432, 2588168, 73001632, 51688080, 146630400, 75310144, 50579728, 287566864, 548153152, 7994528, 23215296, 84346880, 2081616, 287257488]
private def p89_1c4_28 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0]
private def p89_2c4_28 : List ℕ := [16384, 1536, 32, 32, 33280, 96, 2050, 130, 128, 4128, 128, 16384, 132096, 12288, 128]
private def p89_3c4_28 : List ℕ := [52426832, 13484080, 4286784, 17560336, 238461056, 6613248, 40835520, 8596480, 26452224, 11855776, 16361088, 52517120, 38452888, 149361680, 61856832]
private def p89_1c4_29 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0]
private def p89_2c4_29 : List ℕ := [65536, 6144, 128, 128, 133120, 384, 8200, 520, 512, 136, 512, 65536, 4352, 32776, 512]
private def p89_3c4_29 : List ℕ := [142590292, 14101700, 16852368, 44956800, 278891008, 22915776, 20764436, 14988548, 71746816, 43091652, 64265280, 140896256, 15205088, 547139648, 146289152]
private def p89_1c4_30 : List ℕ := [0, 0, 0, 0, 32, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_30 : List ℕ := [192, 0, 768, 8192, 16512, 0, 0, 132096, 524288, 8192, 3072, 32768, 128, 133120, 32768]
private def p89_3c4_30 : List ℕ := [6449664, 38151680, 16349704, 291102216, 30441472, 3563552, 3781632, 101977632, 289411496, 9979912, 31828016, 23857688, 37427968, 77370192, 89095200]
private def p89_1c4_31 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 32, 0, 0, 0]
private def p89_2c4_31 : List ℕ := [3072, 4, 4100, 16400, 20, 512, 16, 160, 9216, 4096, 16400, 1048640, 64, 0, 65600]
private def p89_3c4_31 : List ℕ := [77901904, 84718336, 9765184, 38644736, 9259344, 25240864, 271731744, 73550720, 7908768, 146167296, 30676224, 23604928, 44288304, 24796288, 14138368]
private def p89_1c4_32 : List ℕ := [0, 0, 0, 0, 8, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_32 : List ℕ := [32800, 0, 131200, 2048, 4128, 0, 0, 33024, 131072, 2048, 524800, 8192, 32, 33280, 8192]
private def p89_3c4_32 : List ℕ := [2660480, 563177728, 8279682, 207451778, 8134400, 35493376, 70117632, 29686664, 115524104, 69575168, 7965192, 143273088, 10536064, 23837760, 24631944]
private def p89_1c4_33 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0]
private def p89_2c4_33 : List ℕ := [524288, 49152, 1024, 1024, 16896, 3072, 65600, 66, 2, 1088, 4096, 256, 34816, 192, 4096]
private def p89_3c4_33 : List ℕ := [10909344, 12133952, 40427680, 88860864, 46373152, 168653312, 31570272, 73138528, 540370976, 7125600, 136557184, 43995904, 45132032, 16777920, 87139072]
private def p89_1c4_34 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_34 : List ℕ := [1024, 256, 4096, 131584, 0, 16, 1024, 0, 8320, 0, 8, 520, 0, 69896, 2304]
private def p89_3c4_34 : List ℕ := [275499264, 230618440, 20100240, 56469956, 78916864, 33550032, 314555700, 3929412, 4403904, 3048960, 78173824, 290908304, 28222548, 12171268, 7882512]
private def p89_1c4_35 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 512, 0, 0, 0]
private def p89_2c4_35 : List ℕ := [32776, 64, 96, 384, 320, 8192, 256, 2560, 16448, 65536, 384, 9216, 1024, 0, 1536]
private def p89_3c4_35 : List ℕ := [159326080, 2410000, 98599424, 56553472, 3254656, 46922528, 8067904, 17652736, 5748865, 154511360, 327288848, 34650776, 540398592, 43510288, 158073352]
private def p89_1c4_36 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 8, 0, 0, 0]
private def p89_2c4_36 : List ℕ := [1048832, 1, 3072, 4100, 2052, 128, 4, 16416, 2304, 1024, 12288, 262160, 16, 0, 16400]
private def p89_3c4_36 : List ℕ := [27868176, 29826112, 36012096, 10185216, 20140112, 6850624, 68997376, 160989888, 38282784, 38244928, 141952256, 27026272, 15288896, 282887968, 5630720]
private def p89_1c4_37 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_37 : List ℕ := [128, 65536, 512, 16448, 0, 4096, 262144, 0, 33792, 0, 1, 2112, 0, 10784, 288]
private def p89_3c4_37 : List ℕ := [313287936, 30139432, 11699466, 8156960, 29515808, 71580994, 42472866, 21518984, 1205528, 8077840, 12997800, 111828240, 205825664, 24579840, 5378176]
private def p89_1c4_38 : List ℕ := [16, 0, 64, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 0]
private def p89_2c4_38 : List ℕ := [0, 270336, 0, 0, 256, 16896, 33280, 2048, 82434, 32770, 0, 70912, 576, 0, 0]
private def p89_3c4_38 : List ℕ := [551627269, 2037920, 42977460, 28153920, 1816608, 205830400, 8151680, 9816576, 8022048, 31111680, 8411856, 169243776, 19826176, 7718080, 112222656]
private def p89_1c4_39 : List ℕ := [0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512]
private def p89_2c4_39 : List ℕ := [4608, 272, 18432, 5120, 65536, 2064, 1088, 524288, 0, 0, 73728, 0, 0, 16, 4104]
private def p89_3c4_39 : List ℕ := [3829760, 93096576, 15057024, 22388992, 135162880, 8127552, 70527496, 1080238600, 33186880, 26793996, 9265984, 21078528, 1000388, 284226828, 71607872]
private def p89_1c4_40 : List ℕ := [0, 0, 0, 0, 2, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_40 : List ℕ := [8200, 0, 32800, 512, 1032, 0, 0, 8256, 32768, 1048576, 131200, 2048, 16384, 270336, 2048]
private def p89_3c4_40 : List ℕ := [3809312, 242980672, 12551584, 52650016, 53454240, 82303328, 158100992, 8146304, 29933184, 19751936, 43917952, 36407808, 78094624, 6352464, 9306272]
private def p89_1c4_41 : List ℕ := [256, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0]
private def p89_2c4_41 : List ℕ := [0, 2112, 0, 0, 4096, 132, 260, 32768, 262692, 524320, 0, 21024, 9216, 0, 0]
private def p89_3c4_41 : List ℕ := [32762968, 7191168, 108911520, 279857552, 11608912, 40095744, 28764672, 17410688, 75818560, 3984976, 32108688, 542469184, 2570352, 85169440, 1113141824]
private def p89_1c4_42 : List ℕ := [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16]
private def p89_2c4_42 : List ℕ := [144, 17408, 576, 327680, 2048, 132096, 69632, 16384, 0, 0, 2304, 0, 0, 1024, 262656]
private def p89_3c4_42 : List ℕ := [83702784, 5111840, 318042112, 14864896, 46342912, 148096514, 9966720, 302619136, 1069842, 37876498, 189501960, 4850960, 36644160, 32267784, 16996616]
private def p89_1c4_43 : List ℕ := [0, 8, 0, 0, 0, 1024, 32, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_43 : List ℕ := [256, 512, 1024, 8192, 0, 65536, 2048, 0, 0, 279042, 2, 0, 20800, 2304, 32768]
private def p89_3c4_43 : List ℕ := [10726660, 38113600, 5176336, 146003264, 94991648, 292990596, 150088068, 34083360, 37403204, 23023264, 15989056, 3394464, 149828608, 4163232, 574514976]
private def p89_1c4_44 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0]
private def p89_2c4_44 : List ℕ := [131072, 12288, 256, 256, 266240, 768, 16400, 1040, 1024, 272, 1024, 131072, 8704, 48, 1024]
private def p89_3c4_44 : List ℕ := [16876200, 3049864, 33180704, 89389568, 12788736, 44259456, 7958072, 27848216, 141397504, 85626520, 126434432, 13488128, 12593088, 1094181040, 290482176]
private def p89_1c4_45 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 64, 0, 0, 0]
private def p89_2c4_45 : List ℕ := [6144, 8, 8200, 32800, 40, 1024, 32, 320, 2056, 8192, 32800, 1152, 128, 0, 131200]
private def p89_3c4_45 : List ℕ := [21618864, 169174656, 19137344, 75717376, 17208608, 16943680, 542415424, 136620800, 15522768, 24030208, 59780352, 13669761, 84384352, 49592576, 21988352]
private def p89_1c4_46 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0]
private def p89_2c4_46 : List ℕ := [512, 98304, 1, 2048, 33792, 6144, 131200, 132, 4, 2176, 4, 512, 69632, 384, 8192]
private def p89_3c4_46 : List ℕ := [21818688, 15621376, 80855360, 177721728, 75977280, 336766216, 62076104, 12124864, 5280904, 13072128, 273114368, 1919552, 86055432, 33555840, 174278144]
private def p89_1c4_47 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 1024, 0, 0, 0]
private def p89_2c4_47 : List ℕ := [65552, 128, 192, 768, 640, 16384, 512, 5120, 144, 131072, 768, 16385, 2048, 0, 3072]
private def p89_3c4_47 : List ℕ := [50282272, 4295968, 196412800, 109962752, 3889152, 26768960, 14039680, 14344192, 10908194, 308760704, 651433504, 2221362, 1080793090, 87020576, 303569936]
private def p89_1c4_48 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_48 : List ℕ := [256, 131072, 1024, 32896, 0, 8192, 524288, 0, 2080, 0, 2, 130, 0, 21568, 576]
private def p89_3c4_48 : List ℕ := [89836096, 59230800, 21826836, 14215745, 53791296, 9009796, 80753476, 1115408, 1231984, 15631648, 19707216, 89496100, 411643140, 49159680, 2363652]
private def p89_1c4_49 : List ℕ := [0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024]
private def p89_2c4_49 : List ℕ := [9216, 544, 36864, 10240, 131072, 4128, 2176, 1048576, 0, 0, 147456, 0, 0, 32, 8208]
private def p89_3c4_49 : List ℕ := [7659520, 186193152, 30114048, 44777984, 2152384, 16255104, 141054992, 15090192, 66373760, 53587992, 18531968, 42157056, 2000776, 568453656, 143215744]
private def p89_1c4_50 : List ℕ := [512, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0]
private def p89_2c4_50 : List ℕ := [0, 4224, 0, 0, 8192, 264, 520, 65536, 525384, 576, 0, 42048, 2056, 0, 0]
private def p89_3c4_50 : List ℕ := [62905776, 12810240, 207342400, 22582304, 6383296, 13049888, 51240960, 34231840, 150589056, 7838944, 22294816, 1084872864, 948448, 170338880, 77752448]
private def p89_1c4_51 : List ℕ := [0, 16, 0, 0, 0, 1, 64, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_51 : List ℕ := [512, 1024, 2048, 16384, 0, 131072, 4096, 0, 0, 34052, 4, 0, 33412, 4608, 65536]
private def p89_3c4_51 : List ℕ := [20143240, 75441152, 5112352, 23440128, 181566032, 552410392, 297031944, 67871952, 74282376, 45981024, 11016832, 6756176, 297561088, 8326464, 74764352]
private def p89_1c4_52 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 128, 0, 0, 0]
private def p89_2c4_52 : List ℕ := [12288, 16, 16400, 96, 80, 2048, 64, 640, 4112, 16384, 65600, 2304, 256, 0, 384]
private def p89_3c4_52 : List ℕ := [40879584, 70036740, 28842112, 148814592, 879168, 16070272, 11580560, 4937216, 31045536, 48060416, 81830400, 27339522, 168768704, 82416128, 41876482]
private def p89_1c4_53 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 1, 0, 0, 0]
private def p89_2c4_53 : List ℕ := [131104, 256, 384, 1536, 1280, 32768, 1024, 10240, 288, 128, 1536, 32770, 2, 0, 6144]
private def p89_3c4_53 : List ℕ := [99909504, 8198912, 390205440, 85642304, 3569672, 36752520, 26507264, 28541000, 21554372, 550445312, 1292386368, 4426348, 15151108, 174041152, 70007072]
private def p89_1c4_54 : List ℕ := [0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
private def p89_2c4_54 : List ℕ := [18432, 1088, 73728, 20480, 128, 8256, 4352, 1024, 0, 0, 294912, 0, 0, 64, 16416]
private def p89_3c4_54 : List ℕ := [13746944, 372386304, 53939712, 22479872, 3191200, 32510208, 282109984, 21271840, 130651392, 40099888, 11910400, 84183104, 2953488, 46920752, 18127104]
private def p89_1c4_55 : List ℕ := [0, 32, 0, 0, 0, 2, 128, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_55 : List ℕ := [1024, 2048, 4096, 16, 0, 262144, 8192, 0, 0, 68104, 8, 0, 66824, 9216, 64]
private def p89_3c4_55 : List ℕ := [39107408, 8345600, 5508416, 45570176, 346363040, 23218736, 23917072, 1591712, 148564752, 91962048, 3168512, 13512352, 595122176, 8268416, 148478593]
private def p89_1c4_56 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 2, 0, 0, 0]
private def p89_2c4_56 : List ℕ := [262208, 512, 768, 1025, 2560, 65536, 2048, 20480, 576, 256, 3072, 65540, 4, 0, 4100]
private def p89_3c4_56 : List ℕ := [48897792, 7489280, 176726016, 3594368, 6091280, 5904912, 17380352, 48697488, 43108744, 1100890624, 170033280, 8852696, 30302216, 347558272, 5599936]
private def p89_1c4_57 : List ℕ := [0, 64, 0, 0, 0, 4, 256, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_57 : List ℕ := [2048, 4096, 8192, 32, 0, 524288, 16384, 0, 0, 5200, 16, 0, 131601, 18432, 128]
private def p89_3c4_57 : List ℕ := [77887296, 16494688, 9706752, 23998752, 690621764, 38044772, 47048096, 3109732, 28825120, 150386048, 1096704, 10255680, 117026816, 16536832, 28390786]
private def p89_1c4_58 : List ℕ := [0, 128, 0, 0, 0, 8, 512, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_58 : List ℕ := [4096, 8192, 16384, 64, 0, 1048576, 32768, 0, 0, 10400, 32, 0, 263202, 32770, 256]
private def p89_3c4_58 : List ℕ := [139005568, 31417280, 19380752, 47964752, 274487944, 75991288, 91998017, 1896200, 57519232, 296547088, 2062400, 3742336, 98853376, 20496896, 56650564]
private def p89_1c4_59 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_59 : List ℕ := [0, 0, 0, 0, 131008, 0, 0, 1048064, 0, 0, 0, 0, 0, 0, 0]
private def p89_3c4_59 : List ℕ := [786048, 0, 3144192, 33538048, 556784, 0, 0, 4454272, 2146435072, 33538048, 12576768, 134152192, 524032, 544993280, 134152192]
private def p89_1c4_60 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_60 : List ℕ := [65536, 16384, 262144, 4112, 0, 1024, 65536, 0, 8448, 0, 512, 528, 0, 264712, 72]
private def p89_3c4_60 : List ℕ := [78846016, 108689410, 2925890, 4135368, 43013128, 24217408, 144967944, 13899360, 69616896, 138406976, 3253544, 302033984, 125082912, 6537984, 9729056]
private def p89_1c4_61 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_61 : List ℕ := [32768, 8192, 131072, 2056, 0, 512, 32768, 0, 266240, 0, 256, 16640, 0, 132356, 36]
private def p89_3c4_61 : List ℕ := [40995104, 54346752, 3561120, 10460384, 25707008, 12370720, 72492160, 40553232, 39524736, 71299616, 10019472, 687658512, 62574208, 3268992, 38435328]
private def p89_1c4_62 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 0, 8, 0, 0]
private def p89_2c4_62 : List ℕ := [1280, 768, 5120, 262400, 8224, 32800, 3072, 288, 512, 64, 20480, 32, 2048, 0, 1049600]
private def p89_3c4_62 : List ℕ := [30616352, 23609444, 105696384, 31843888, 145172500, 20345348, 10592656, 1144610976, 7656512, 31993984, 154210948, 48689476, 17273024, 5220484, 26499392]
private def p89_1c4_63 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_63 : List ℕ := [16384, 4096, 65536, 9216, 0, 256, 16384, 0, 133120, 0, 128, 8320, 0, 66178, 32770]
private def p89_3c4_63 : List ℕ := [20792320, 62807552, 2959632, 541904464, 17045760, 276585872, 178782784, 53814664, 19762368, 35649808, 9726024, 343829256, 31287104, 3730624, 20527744]
private def p89_1c4_64 : List ℕ := [4, 0, 16, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0]
private def p89_2c4_64 : List ℕ := [0, 67584, 0, 0, 64, 4224, 8320, 512, 21632, 9216, 0, 148736, 32896, 0, 0]
private def p89_3c4_64 : List ℕ := [150486144, 3670048, 27540000, 8708832, 34205088, 187836928, 14680192, 4288256, 8310272, 24808960, 69285504, 44800096, 13603072, 1929520, 34737072]
private def p89_1c4_65 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 0, 4, 0, 0]
private def p89_2c4_65 : List ℕ := [640, 384, 2560, 131200, 4112, 16400, 1536, 144, 256, 32, 10240, 16, 1024, 0, 524800]
private def p89_3c4_65 : List ℕ := [15832208, 280109106, 54944320, 83260056, 72586250, 26941698, 1078513864, 572305488, 8086016, 15996992, 77109568, 24610848, 8636512, 38379520, 14428768]
private def p89_1c4_66 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 512, 0, 0]
private def p89_2c4_66 : List ℕ := [40, 32776, 160, 8200, 524289, 3072, 131104, 2056, 32768, 4096, 640, 2048, 131072, 0, 32800]
private def p89_3c4_66 : List ℕ := [273561892, 19609344, 21030032, 8432896, 141441280, 270283264, 75817216, 58312704, 13671680, 206166528, 58442560, 69404416, 104572416, 46417408, 13818368]
private def p89_1c4_67 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_67 : List ℕ := [8192, 2048, 32768, 1052672, 0, 128, 8192, 0, 66560, 0, 64, 4160, 0, 33089, 18432]
private def p89_3c4_67 : List ℕ := [48126464, 33630912, 152401032, 312874792, 8784896, 155192968, 98299936, 29003460, 9881184, 17824904, 608547876, 171914628, 15643552, 1996320, 43867424]
private def p89_1c4_68 : List ℕ := [0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128]
private def p89_2c4_68 : List ℕ := [1152, 131076, 4608, 1280, 16384, 8704, 524304, 131072, 0, 0, 18432, 0, 0, 8192, 1026]
private def p89_3c4_68 : List ℕ := [38687744, 34802848, 20598784, 5728256, 101914880, 1075445936, 55366272, 270325760, 8558736, 17412497, 2611264, 38807680, 271864480, 121369920, 18426000]
private def p89_1c4_69 : List ℕ := [2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0]
private def p89_2c4_69 : List ℕ := [0, 33792, 0, 0, 32, 2112, 4160, 256, 10816, 4608, 0, 74368, 16448, 0, 0]
private def p89_3c4_69 : List ℕ := [209395264, 35373072, 550378768, 12771680, 17102544, 96014592, 141492288, 2144128, 21448192, 12404480, 35690816, 23480864, 6801536, 6483472, 17515920]
private def p89_1c4_70 : List ℕ := [0, 1024, 0, 0, 0, 64, 2, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_70 : List ℕ := [32768, 32, 131072, 512, 0, 4096, 128, 0, 0, 17696, 256, 0, 9488, 144, 2048]
private def p89_3c4_70 : List ℕ := [36567120, 12346896, 143910336, 280974992, 14878274, 52456384, 48192136, 6617234, 325997570, 68584648, 5478152, 21030144, 12639488, 144716992, 42232416]
private def p89_1c4_71 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 2, 0, 0]
private def p89_2c4_71 : List ℕ := [320, 192, 1280, 65600, 2056, 8200, 768, 72, 128, 32768, 5120, 8, 1048576, 0, 262400]
private def p89_3c4_71 : List ℕ := [7997984, 140103681, 27799680, 58415428, 1109512708, 15569024, 539453444, 290361376, 71119104, 16383008, 39864864, 16497680, 272622640, 19189760, 74355984]
private def p89_1c4_72 : List ℕ := [0, 0, 0, 0, 1024, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_72 : List ℕ := [6144, 0, 24576, 128, 4352, 0, 0, 34816, 8192, 262144, 98304, 512, 4096, 67584, 512]
private def p89_3c4_72 : List ℕ := [17737728, 129917392, 70279496, 14210568, 15541568, 24899096, 48040768, 19460640, 96699744, 15418624, 279545888, 165525504, 53209088, 18619156, 6518824]
private def p89_1c4_73 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 256, 0, 0]
private def p89_2c4_73 : List ℕ := [20, 16388, 80, 4100, 263168, 1536, 65552, 9216, 16384, 2048, 320, 1024, 65536, 0, 16400]
private def p89_3c4_73 : List ℕ := [140977296, 9804672, 27300416, 4478464, 79629184, 135141632, 37908608, 100424704, 23604864, 639692032, 96362880, 35750272, 60670720, 161553152, 7957248]
private def p89_1c4_74 : List ℕ := [0, 0, 0, 0, 128, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_74 : List ℕ := [768, 0, 3072, 32768, 544, 0, 0, 4352, 1024, 32768, 12288, 64, 512, 532480, 131072]
private def p89_3c4_74 : List ℕ := [12828864, 152590344, 47041320, 1080498240, 87883944, 12158080, 15061024, 136854976, 80219816, 6381600, 53882080, 25996512, 149187840, 36984128, 20738304]
private def p89_1c4_75 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_75 : List ℕ := [4096, 1024, 16384, 526336, 0, 64, 4096, 0, 33280, 0, 32, 2080, 0, 17568, 9216]
private def p89_3c4_75 : List ℕ := [28255488, 553555232, 76208704, 156445584, 281081344, 111142720, 50722064, 15582546, 4973344, 9968704, 304306690, 90149570, 41621840, 4142352, 21966464]
private def p89_1c4_76 : List ℕ := [64, 0, 256, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0]
private def p89_2c4_76 : List ℕ := [0, 1048592, 0, 0, 1024, 65537, 2112, 8192, 67720, 131080, 0, 267272, 2304, 0, 0]
private def p89_3c4_76 : List ℕ := [58501908, 1863296, 161429200, 70684932, 3065988, 18408448, 7453184, 5662752, 27371904, 52646148, 8485700, 140333584, 10877588, 21439744, 281167632]
private def p89_1c4_77 : List ℕ := [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64]
private def p89_2c4_77 : List ℕ := [576, 69632, 2304, 640, 8192, 528384, 278528, 65536, 0, 0, 9216, 0, 0, 4096, 513]
private def p89_3c4_77 : List ℕ := [287648256, 17663440, 1083516928, 7056384, 50957440, 571261016, 28731200, 135162880, 4279368, 151505992, 3401760, 19403840, 146576640, 61864032, 25982024]
private def p89_1c4_78 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0]
private def p89_2c4_78 : List ℕ := [2048, 262208, 4, 4, 135168, 16388, 768, 528, 16, 8704, 16, 2048, 278528, 1536, 16]
private def p89_3c4_78 : List ℕ := [15744384, 18466816, 37299968, 40060448, 299716864, 3446816, 72229664, 14961408, 21123616, 41644112, 15014928, 7678208, 74834481, 94396928, 159193728]
private def p89_1c4_79 : List ℕ := [1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0]
private def p89_2c4_79 : List ℕ := [0, 16896, 0, 0, 32768, 1056, 2080, 262144, 5408, 2304, 0, 37184, 8224, 0, 0]
private def p89_3c4_79 : List ℕ := [104894144, 17686536, 275975432, 14770352, 25451304, 48007296, 70746144, 136272320, 547332864, 14586752, 20989600, 45278480, 3531776, 139490056, 42296008]
private def p89_1c4_80 : List ℕ := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4]
private def p89_2c4_80 : List ℕ := [73728, 4352, 294912, 81920, 512, 33024, 17408, 4096, 0, 0, 1179648, 0, 0, 256, 65664]
private def p89_3c4_80 : List ℕ := [20925696, 1212856320, 79510528, 3716224, 12764800, 112747776, 21684352, 85087360, 111764480, 160399552, 47375490, 311054848, 11813952, 8066946, 4249154]
private def p89_1c4_81 : List ℕ := [0, 512, 0, 0, 0, 32, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_81 : List ℕ := [16384, 16, 65536, 256, 0, 2048, 64, 0, 0, 8848, 128, 0, 4744, 131080, 1024]
private def p89_3c4_81 : List ℕ := [554892328, 56480520, 73003232, 141535560, 24732193, 29372384, 91237668, 3376168, 163000832, 35405892, 6931332, 10777088, 41953920, 72555008, 25308464]
private def p89_1c4_82 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 32, 0, 0]
private def p89_2c4_82 : List ℕ := [1026, 3072, 4104, 1536, 32896, 131200, 12288, 1152, 2048, 256, 16416, 128, 8192, 0, 6144]
private def p89_3c4_82 : List ℕ := [84735104, 23038416, 271864320, 85452992, 44015728, 60158096, 24946560, 285049728, 8485696, 118543360, 13158928, 42526608, 35423040, 20750928, 72394016]
private def p89_1c4_83 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 1, 0, 0]
private def p89_2c4_83 : List ℕ := [160, 96, 640, 32800, 1028, 4100, 384, 36, 131072, 16384, 2560, 8192, 524288, 0, 131200]
private def p89_3c4_83 : List ℕ := [1077478544, 70052864, 17044032, 33404064, 556856576, 7915520, 269730816, 161982464, 37917696, 9239568, 32509200, 276569600, 136327696, 9594880, 53963392]
private def p89_1c4_84 : List ℕ := [0, 2, 0, 0, 0, 256, 8, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_84 : List ℕ := [131072, 128, 524288, 2048, 0, 16384, 512, 0, 0, 70784, 1024, 0, 37952, 576, 8192]
private def p89_3c4_84 : List ℕ := [3731776, 13753408, 5494528, 38072912, 59513096, 207598400, 50231840, 26468936, 145879560, 274338592, 20799040, 11738656, 50557952, 1040808, 149917128]
private def p89_1c4_85 : List ℕ := [0, 0, 0, 0, 512, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c4_85 : List ℕ := [3072, 0, 12288, 131072, 2176, 0, 0, 17408, 4096, 131072, 49152, 256, 2048, 33792, 524288]
private def p89_3c4_85 : List ℕ := [13585152, 65237088, 54004900, 12345604, 74846880, 14562052, 25133952, 546339088, 48349872, 7709312, 215233552, 82762752, 26604544, 9325954, 7459856]
private def p89_1c4_86 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]
private def p89_2c4_86 : List ℕ := [8192, 768, 16, 16, 540672, 48, 1025, 2112, 64, 2064, 64, 8192, 66048, 6144, 64]
private def p89_3c4_86 : List ℕ := [29357608, 6742040, 14720160, 142932360, 121457664, 3306624, 20417760, 22115328, 17418368, 140080080, 58487616, 26520576, 21322572, 109266952, 567537184]
private def p89_1c4_87 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 128, 0, 0]
private def p89_2c4_87 : List ℕ := [10, 8194, 40, 6144, 131584, 768, 32776, 4608, 8192, 1024, 160, 512, 32768, 0, 24576]
private def p89_3c4_87 : List ℕ := [70636032, 22719424, 14239744, 337619712, 41910720, 202771072, 90222656, 66981376, 11802432, 319846016, 50539584, 17875136, 30335360, 81824640, 272807040]
private def p89_1c4_88 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0]
private def p89_2c4_88 : List ℕ := [32768, 3072, 64, 64, 66560, 192, 4100, 260, 256, 68, 256, 32768, 2176, 24576, 256]
private def p89_3c4_88 : List ℕ := [104833194, 10195042, 8491688, 22543904, 207569664, 11654400, 14578568, 7760384, 36135424, 21615424, 32394656, 103986176, 9829680, 298723360, 73406592]
private def p89_1c4At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_1c4_88 else p89_1c4_87) else p89_1c4_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_1c4_85 else p89_1c4_84) else p89_1c4_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_1c4_82 else p89_1c4_81) else p89_1c4_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_1c4_79 else p89_1c4_78) else p89_1c4_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_1c4_76 else p89_1c4_75) else p89_1c4_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_1c4_73 else p89_1c4_72) else p89_1c4_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_1c4_70 else p89_1c4_69) else p89_1c4_68) else (if Nat.ble 67 i then p89_1c4_67 else p89_1c4_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_1c4_65 else p89_1c4_64) else p89_1c4_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_1c4_62 else p89_1c4_61) else p89_1c4_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_1c4_59 else p89_1c4_58) else p89_1c4_57) else (if Nat.ble 56 i then p89_1c4_56 else p89_1c4_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_1c4_54 else p89_1c4_53) else p89_1c4_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_1c4_51 else p89_1c4_50) else p89_1c4_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_1c4_48 else p89_1c4_47) else p89_1c4_46) else (if Nat.ble 45 i then p89_1c4_45 else p89_1c4_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_1c4_43 else p89_1c4_42) else p89_1c4_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_1c4_40 else p89_1c4_39) else p89_1c4_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_1c4_37 else p89_1c4_36) else p89_1c4_35) else (if Nat.ble 34 i then p89_1c4_34 else p89_1c4_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_1c4_32 else p89_1c4_31) else p89_1c4_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_1c4_29 else p89_1c4_28) else p89_1c4_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_1c4_26 else p89_1c4_25) else p89_1c4_24) else (if Nat.ble 23 i then p89_1c4_23 else p89_1c4_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_1c4_21 else p89_1c4_20) else p89_1c4_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_1c4_18 else p89_1c4_17) else p89_1c4_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_1c4_15 else p89_1c4_14) else p89_1c4_13) else (if Nat.ble 12 i then p89_1c4_12 else p89_1c4_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_1c4_10 else p89_1c4_9) else p89_1c4_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_1c4_7 else p89_1c4_6) else p89_1c4_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_1c4_4 else p89_1c4_3) else p89_1c4_2) else (if Nat.ble 1 i then p89_1c4_1 else p89_1c4_0))))))
private def p89_2c4At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_2c4_88 else p89_2c4_87) else p89_2c4_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_2c4_85 else p89_2c4_84) else p89_2c4_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_2c4_82 else p89_2c4_81) else p89_2c4_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_2c4_79 else p89_2c4_78) else p89_2c4_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_2c4_76 else p89_2c4_75) else p89_2c4_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_2c4_73 else p89_2c4_72) else p89_2c4_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_2c4_70 else p89_2c4_69) else p89_2c4_68) else (if Nat.ble 67 i then p89_2c4_67 else p89_2c4_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_2c4_65 else p89_2c4_64) else p89_2c4_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_2c4_62 else p89_2c4_61) else p89_2c4_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_2c4_59 else p89_2c4_58) else p89_2c4_57) else (if Nat.ble 56 i then p89_2c4_56 else p89_2c4_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_2c4_54 else p89_2c4_53) else p89_2c4_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_2c4_51 else p89_2c4_50) else p89_2c4_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_2c4_48 else p89_2c4_47) else p89_2c4_46) else (if Nat.ble 45 i then p89_2c4_45 else p89_2c4_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_2c4_43 else p89_2c4_42) else p89_2c4_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_2c4_40 else p89_2c4_39) else p89_2c4_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_2c4_37 else p89_2c4_36) else p89_2c4_35) else (if Nat.ble 34 i then p89_2c4_34 else p89_2c4_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_2c4_32 else p89_2c4_31) else p89_2c4_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_2c4_29 else p89_2c4_28) else p89_2c4_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_2c4_26 else p89_2c4_25) else p89_2c4_24) else (if Nat.ble 23 i then p89_2c4_23 else p89_2c4_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_2c4_21 else p89_2c4_20) else p89_2c4_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_2c4_18 else p89_2c4_17) else p89_2c4_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_2c4_15 else p89_2c4_14) else p89_2c4_13) else (if Nat.ble 12 i then p89_2c4_12 else p89_2c4_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_2c4_10 else p89_2c4_9) else p89_2c4_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_2c4_7 else p89_2c4_6) else p89_2c4_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_2c4_4 else p89_2c4_3) else p89_2c4_2) else (if Nat.ble 1 i then p89_2c4_1 else p89_2c4_0))))))
private def p89_3c4At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_3c4_88 else p89_3c4_87) else p89_3c4_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_3c4_85 else p89_3c4_84) else p89_3c4_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_3c4_82 else p89_3c4_81) else p89_3c4_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_3c4_79 else p89_3c4_78) else p89_3c4_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_3c4_76 else p89_3c4_75) else p89_3c4_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_3c4_73 else p89_3c4_72) else p89_3c4_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_3c4_70 else p89_3c4_69) else p89_3c4_68) else (if Nat.ble 67 i then p89_3c4_67 else p89_3c4_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_3c4_65 else p89_3c4_64) else p89_3c4_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_3c4_62 else p89_3c4_61) else p89_3c4_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_3c4_59 else p89_3c4_58) else p89_3c4_57) else (if Nat.ble 56 i then p89_3c4_56 else p89_3c4_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_3c4_54 else p89_3c4_53) else p89_3c4_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_3c4_51 else p89_3c4_50) else p89_3c4_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_3c4_48 else p89_3c4_47) else p89_3c4_46) else (if Nat.ble 45 i then p89_3c4_45 else p89_3c4_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_3c4_43 else p89_3c4_42) else p89_3c4_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_3c4_40 else p89_3c4_39) else p89_3c4_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_3c4_37 else p89_3c4_36) else p89_3c4_35) else (if Nat.ble 34 i then p89_3c4_34 else p89_3c4_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_3c4_32 else p89_3c4_31) else p89_3c4_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_3c4_29 else p89_3c4_28) else p89_3c4_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_3c4_26 else p89_3c4_25) else p89_3c4_24) else (if Nat.ble 23 i then p89_3c4_23 else p89_3c4_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_3c4_21 else p89_3c4_20) else p89_3c4_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_3c4_18 else p89_3c4_17) else p89_3c4_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_3c4_15 else p89_3c4_14) else p89_3c4_13) else (if Nat.ble 12 i then p89_3c4_12 else p89_3c4_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_3c4_10 else p89_3c4_9) else p89_3c4_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_3c4_7 else p89_3c4_6) else p89_3c4_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_3c4_4 else p89_3c4_3) else p89_3c4_2) else (if Nat.ble 1 i then p89_3c4_1 else p89_3c4_0))))))
private def p89_1c5_0 : List ℕ := [0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_0 : List ℕ := [0, 8192, 0, 1088, 8192, 32768, 133120, 0, 0, 4096, 66560, 0, 33280, 16640]
private def p89_3c5_0 : List ℕ := [46536192, 320448008, 16140320, 38635264, 5787656, 141240856, 10818128, 27460352, 8594192, 36440064, 5409064, 12943624, 11097232, 22579656]
private def p89_1c5_1 : List ℕ := [0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_1 : List ℕ := [0, 2048, 0, 33024, 2048, 8192, 33280, 0, 0, 1024, 16640, 0, 8320, 4160]
private def p89_3c5_1 : List ℕ := [11896064, 215836290, 4051456, 26558848, 2494978, 40034690, 560577536, 6996096, 2156736, 9634048, 280288768, 3240000, 146432768, 77474144]
private def p89_1c5_2 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_2 : List ℕ := [256, 131584, 16, 0, 0, 520, 528424, 128, 8, 0, 264212, 4, 136200, 68100]
private def p89_3c5_2 : List ℕ := [209788168, 56478144, 32010688, 21320724, 2623184, 24732800, 79149108, 104894084, 16005344, 1442600, 39578648, 25983520, 1093006860, 616203780]
private def p89_1c5_3 : List ℕ := [0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_3 : List ℕ := [2048, 12288, 128, 16416, 1024, 294912, 0, 1024, 64, 512, 0, 32, 0, 0]
private def p89_3c5_3 : List ℕ := [96640192, 312027648, 23095616, 26837696, 38113920, 8586896, 316426016, 48844128, 11613312, 86198560, 158245760, 5806656, 79384896, 39692448]
private def p89_1c5_4 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_4 : List ℕ := [270336, 0, 1064960, 2048, 32770, 66818, 0, 135168, 532480, 18432, 0, 266240, 0, 0]
private def p89_3c5_4 : List ℕ := [19134464, 94443968, 71678208, 1415688, 168932096, 308636288, 8111104, 28432384, 38197248, 84466048, 276552192, 19098624, 144564480, 72282240]
private def p89_1c5_5 : List ℕ := [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_5 : List ℕ := [0, 512, 0, 8256, 512, 2048, 270336, 0, 0, 256, 135168, 0, 67584, 33792]
private def p89_3c5_5 : List ℕ := [241932608, 53960096, 552294528, 16203296, 19620928, 44726816, 140537408, 121228320, 276180016, 12954656, 70268704, 1211323920, 36706448, 52939336]
private def p89_1c5_6 : List ℕ := [0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_6 : List ℕ := [17408, 262176, 132096, 16384, 0, 0, 1024, 8704, 66048, 0, 512, 33024, 256, 128]
private def p89_3c5_6 : List ℕ := [4972644, 12244736, 148092420, 101390848, 46785042, 4850960, 16039168, 2486322, 74046210, 23410944, 41819648, 41215361, 29556352, 14909184]
private def p89_1c5_7 : List ℕ := [0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 16, 0, 8, 4]
private def p89_2c5_7 : List ℕ := [12288, 256, 768, 1040, 272, 131072, 48, 6144, 384, 136, 24, 131200, 12, 4100]
private def p89_3c5_7 : List ℕ := [36587912, 156465664, 48451712, 22083864, 24838808, 549965888, 4194480, 18433152, 59860032, 29188428, 136380440, 30126528, 68190220, 38291460]
private def p89_1c5_8 : List ℕ := [0, 0, 0, 0, 0, 0, 256, 0, 0, 0, 128, 0, 64, 32]
private def p89_2c5_8 : List ℕ := [98304, 1, 6144, 8320, 2176, 512, 384, 49152, 3072, 1088, 192, 1049600, 96, 32800]
private def p89_3c5_8 : List ℕ := [6843840, 10555520, 269182464, 28893888, 63379200, 4015680, 33031808, 4535488, 419664640, 31755104, 1090781504, 211404416, 545390752, 306266176]
private def p89_1c5_9 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_9 : List ℕ := [131072, 32896, 8192, 0, 0, 130, 148482, 65536, 4096, 0, 74241, 2048, 38144, 19072]
private def p89_3c5_9 : List ℕ := [58739520, 14316048, 8919728, 5862401, 78482736, 73259296, 53351936, 29369760, 4459864, 39274120, 28772096, 73768488, 282690432, 160865408]
private def p89_1c5_10 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_10 : List ℕ := [4224, 0, 16640, 65536, 576, 9296, 0, 2112, 8320, 65792, 0, 4160, 0, 0]
private def p89_3c5_10 : List ℕ := [48706432, 15311360, 12525856, 34068080, 5808320, 49647648, 182915648, 91691328, 14680192, 2904160, 95715584, 7340096, 249086080, 124543040]
private def p89_1c5_11 : List ℕ := [0, 0, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_11 : List ℕ := [32768, 131104, 2048, 640, 16384, 526336, 0, 16384, 1024, 8192, 0, 512, 0, 0]
private def p89_3c5_11 : List ℕ := [204450948, 552843264, 284620296, 4937216, 64829440, 27859460, 11139588, 110609986, 143358212, 1106680320, 6093826, 71679106, 3048960, 1524480]
private def p89_1c5_12 : List ℕ := [0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_12 : List ℕ := [1088, 20480, 8256, 1024, 0, 0, 64, 544, 4128, 0, 32, 2064, 16, 8]
private def p89_3c5_12 : List ℕ := [305310208, 5645344, 162994176, 25464096, 40656672, 82021472, 38012208, 152655104, 81497088, 22686480, 21118608, 41010560, 44621384, 22318880]
private def p89_1c5_13 : List ℕ := [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_13 : List ℕ := [1048576, 3072, 65536, 4104, 256, 73728, 0, 524288, 32768, 128, 0, 16384, 0, 0]
private def p89_3c5_13 : List ℕ := [26354432, 78530944, 18481680, 40247472, 564281856, 6903952, 79253888, 13308224, 9257216, 332448000, 56395968, 4628608, 28263488, 14131744]
private def p89_1c5_14 : List ℕ := [128, 0, 8, 0, 0, 0, 0, 64, 4, 0, 0, 2, 0, 0]
private def p89_2c5_14 : List ℕ := [4, 64, 512, 0, 75904, 0, 32770, 2, 256, 37952, 18432, 128, 9216, 4608]
private def p89_3c5_14 : List ℕ := [30893248, 39580240, 9046200, 3075272, 10949648, 3742336, 153339008, 54290496, 1082072088, 5998856, 76800512, 675196424, 56217344, 32824960]
private def p89_1c5_15 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_15 : List ℕ := [16384, 4112, 1024, 0, 0, 528, 19072, 8192, 512, 0, 9536, 256, 266784, 133392]
private def p89_3c5_15 : List ℕ := [276383744, 2579648, 20025152, 47895936, 144564352, 303671584, 8241088, 138191872, 10012576, 80666688, 4382560, 16043712, 35729328, 154391376]
private def p89_1c5_16 : List ℕ := [0, 0, 0, 0, 512, 0, 0, 0, 0, 256, 0, 0, 0, 0]
private def p89_2c5_16 : List ℕ := [768, 384, 32800, 288, 64, 32, 0, 262400, 49152, 32, 0, 24576, 0, 0]
private def p89_3c5_16 : List ℕ := [23060848, 21396000, 99965460, 71393440, 300560384, 48820484, 5449748, 11563176, 49986824, 485660672, 27878410, 24993412, 13941252, 6970626]
private def p89_1c5_17 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_17 : List ℕ := [67584, 0, 266240, 512, 9216, 17728, 0, 33792, 133120, 1052672, 0, 66560, 0, 0]
private def p89_3c5_17 : List ℕ := [544536576, 26755184, 185740800, 3633216, 42626048, 115020384, 2027776, 1349678080, 227546624, 21313024, 69138048, 113773312, 36141120, 18070560]
private def p89_1c5_18 : List ℕ := [0, 0, 0, 0, 16, 0, 0, 0, 0, 8, 0, 0, 0, 0]
private def p89_2c5_18 : List ℕ := [24, 8200, 1025, 2056, 4096, 2048, 0, 8200, 1536, 2048, 0, 768, 0, 0]
private def p89_3c5_18 : List ℕ := [18037248, 10512648, 4599040, 58312704, 144854784, 77788928, 53753856, 11114752, 2561536, 82908032, 27662976, 1280768, 13962496, 6981248]
private def p89_1c5_19 : List ℕ := [0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_19 : List ℕ := [68, 1280, 516, 131072, 0, 0, 8192, 34, 258, 0, 4096, 129, 2048, 1024]
private def p89_3c5_19 : List ℕ := [26418336, 5662752, 10645664, 806934528, 6802896, 38807680, 92153089, 13209168, 5322832, 3548832, 46208576, 36199464, 92276512, 47186320]
private def p89_1c5_20 : List ℕ := [1024, 0, 64, 0, 0, 0, 0, 512, 32, 0, 0, 16, 0, 0]
private def p89_2c5_20 : List ℕ := [32, 512, 4096, 0, 541728, 0, 144, 16, 2048, 270864, 16448, 1024, 8224, 4112]
private def p89_3c5_20 : List ℕ := [3962384, 278870676, 52980416, 7669392, 68601024, 3999104, 1082472256, 279210496, 65334080, 38492768, 542284192, 33256576, 279592112, 144004688]
private def p89_1c5_21 : List ℕ := [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_21 : List ℕ := [0, 128, 0, 34816, 262144, 512, 67584, 0, 0, 131072, 33792, 0, 16896, 8448]
private def p89_3c5_21 : List ℕ := [60876176, 14734600, 154859032, 21098240, 5986048, 15390336, 52165392, 164590280, 94198540, 3779072, 26082696, 315407748, 13434372, 15363714]
private def p89_1c5_22 : List ℕ := [0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_22 : List ℕ := [0, 32768, 0, 4352, 32768, 64, 532480, 0, 0, 16384, 266240, 0, 133120, 66560]
private def p89_3c5_22 : List ℕ := [150510592, 3153952, 62334144, 153886016, 6381600, 22000768, 7310816, 92024320, 33263200, 137375744, 3655408, 51217712, 1876832, 69062576]
private def p89_1c5_23 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_23 : List ℕ := [528, 0, 2080, 8192, 131080, 267272, 0, 264, 1040, 73728, 0, 520, 0, 0]
private def p89_3c5_23 : List ℕ := [74408976, 343713792, 14216192, 5662752, 34804496, 1234545152, 22864456, 112665096, 16540672, 17402248, 11964448, 8270336, 31135760, 15567880]
private def p89_1c5_24 : List ℕ := [0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 512, 0, 256, 128]
private def p89_2c5_24 : List ℕ := [262208, 4, 16388, 33280, 516, 2048, 1536, 131104, 8194, 258, 768, 6144, 384, 131200]
private def p89_3c5_24 : List ℕ := [2217730, 37960226, 1940224, 106142976, 173732928, 15014656, 94396928, 1372928, 68570240, 87128480, 53486848, 40573504, 26743424, 147654912]
private def p89_1c5_25 : List ℕ := [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_25 : List ℕ := [4352, 81920, 33024, 4096, 0, 0, 256, 2176, 16512, 0, 128, 8256, 64, 32]
private def p89_3c5_25 : List ℕ := [139622408, 3716224, 582280448, 93471872, 28466308, 37501956, 8202048, 69811204, 291140224, 15285312, 12551040, 146618176, 8437152, 4251328]
private def p89_1c5_26 : List ℕ := [0, 0, 0, 0, 1, 0, 0, 0, 0, 1024, 0, 0, 0, 0]
private def p89_2c5_26 : List ℕ := [3072, 1536, 131200, 1152, 256, 128, 0, 1049600, 196608, 128, 0, 98304, 0, 0]
private def p89_3c5_26 : List ℕ := [5778112, 85584000, 59241040, 16745344, 1190450816, 4992816, 21798992, 3020064, 29636896, 595880448, 111513640, 14818448, 55765008, 27882504]
private def p89_1c5_27 : List ℕ := [2, 0, 256, 0, 0, 0, 0, 1, 128, 0, 0, 64, 0, 0]
private def p89_2c5_27 : List ℕ := [128, 2048, 16384, 0, 70784, 0, 576, 64, 8192, 35392, 65792, 4096, 32896, 16448]
private def p89_3c5_27 : List ℕ := [10609216, 36500816, 77507456, 29498496, 274142080, 11607648, 3153312, 41528320, 60042528, 153840064, 5768912, 32379408, 3162848, 18415952]
private def p89_1c5_28 : List ℕ := [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1024, 512]
private def p89_2c5_28 : List ℕ := [768, 16, 48, 131073, 2064, 8192, 6144, 384, 24, 1032, 3072, 8200, 1536, 524800]
private def p89_3c5_28 : List ℕ := [8838168, 17164680, 3568640, 406754816, 6320912, 59796608, 74680840, 5475336, 272184832, 4208520, 45733120, 161245952, 22866560, 548566080]
private def p89_1c5_29 : List ℕ := [0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 4, 0, 2, 1]
private def p89_2c5_29 : List ℕ := [3072, 64, 192, 524292, 68, 32768, 16388, 1536, 96, 34, 8194, 32800, 4097, 3072]
private def p89_3c5_29 : List ℕ := [15435362, 56016448, 12505952, 1080973826, 23117922, 204600320, 273569824, 7752480, 15161520, 15751217, 170355712, 74673232, 85177856, 45733120]
private def p89_1c5_30 : List ℕ := [0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_30 : List ℕ := [0, 4096, 0, 66048, 4096, 16384, 66560, 0, 0, 2048, 33280, 0, 16640, 8320]
private def p89_3c5_30 : List ℕ := [23268096, 162320132, 8070160, 53117696, 4989956, 79004940, 39471144, 13730176, 4297096, 19268096, 19735572, 6471812, 14064136, 15547588]
private def p89_1c5_31 : List ℕ := [0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_31 : List ℕ := [4096, 24576, 256, 80, 2048, 589824, 0, 2048, 128, 1024, 0, 64, 0, 0]
private def p89_3c5_31 : List ℕ := [193280384, 623007232, 46191232, 36775360, 75179776, 12981536, 79474240, 97688256, 23226624, 171873088, 39802624, 11613312, 20425344, 10212672]
private def p89_1c5_32 : List ℕ := [0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_32 : List ℕ := [0, 1024, 0, 16512, 1024, 4096, 16640, 0, 0, 512, 8320, 0, 4160, 2080]
private def p89_3c5_32 : List ℕ := [282636928, 107918145, 1092012288, 15375552, 34787584, 88405568, 280288768, 141842496, 546071648, 23682176, 140144384, 274116640, 73216384, 38737072]
private def p89_1c5_33 : List ℕ := [0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 32, 0, 16, 8]
private def p89_2c5_33 : List ℕ := [24576, 512, 1536, 2080, 544, 128, 96, 12288, 768, 272, 48, 262400, 24, 8200]
private def p89_3c5_33 : List ℕ := [6099728, 44561440, 92711168, 42857648, 16139568, 22521984, 8388960, 3328256, 117623936, 41607832, 272760880, 59204992, 136380440, 76582920]
private def p89_1c5_34 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_34 : List ℕ := [128, 65792, 8, 0, 0, 260, 296964, 64, 4, 0, 148482, 2, 76288, 38144]
private def p89_3c5_34 : List ℕ := [117470852, 28501088, 16791392, 11724802, 1589984, 146518592, 39623682, 58735426, 8395696, 860496, 19813888, 147274960, 546515712, 312298240]
private def p89_1c5_35 : List ℕ := [0, 0, 0, 0, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_35 : List ℕ := [65536, 262208, 4096, 1280, 32768, 1052672, 0, 32768, 2048, 16384, 0, 1024, 0, 0]
private def p89_3c5_35 : List ℕ := [270557448, 1105686528, 24247312, 8826368, 110793728, 19429704, 22279176, 152047748, 14219784, 58541056, 12187652, 7109892, 6097920, 3048960]
private def p89_1c5_36 : List ℕ := [0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_36 : List ℕ := [1024, 6144, 64, 8208, 512, 147456, 0, 512, 32, 256, 0, 16, 0, 0]
private def p89_3c5_36 : List ℕ := [52643360, 156013824, 28578848, 80494944, 19646496, 13807904, 158213008, 26583696, 14322176, 110437392, 79122880, 7161088, 39692448, 19846224]
private def p89_1c5_37 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_37 : List ℕ := [32768, 8224, 2048, 0, 0, 1056, 38144, 16384, 1024, 0, 19072, 512, 533568, 266784]
private def p89_3c5_37 : List ℕ := [551686672, 5159296, 35792544, 79022848, 20807944, 60237384, 16482176, 275843336, 17896272, 10412160, 8765120, 31022984, 71458656, 308782752]
private def p89_1c5_38 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_38 : List ℕ := [135168, 0, 532480, 1024, 16385, 35456, 0, 67584, 266240, 9216, 0, 133120, 0, 0]
private def p89_3c5_38 : List ℕ := [1082784768, 50366176, 102915200, 4908288, 84728064, 229778752, 4055552, 550824960, 52636672, 42364032, 138276096, 26318336, 72282240, 36141120]
private def p89_1c5_39 : List ℕ := [0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_39 : List ℕ := [136, 2560, 1032, 262144, 0, 0, 8, 68, 516, 0, 4, 258, 2, 1]
private def p89_3c5_39 : List ℕ := [46548288, 11194496, 20898304, 540643332, 13466596, 10539264, 150759942, 23274144, 10449152, 7028066, 75644034, 5257328, 176166465, 88084256]
private def p89_1c5_40 : List ℕ := [0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_40 : List ℕ := [0, 256, 0, 4128, 524288, 1024, 135168, 0, 0, 262144, 67584, 0, 33792, 16896]
private def p89_3c5_40 : List ℕ := [121752352, 27373072, 309718064, 8396416, 9875968, 22396160, 70268704, 329180560, 188397080, 6510080, 35134352, 630815496, 18353224, 26469668]
private def p89_1c5_41 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_41 : List ℕ := [1056, 0, 4160, 16384, 262160, 10512, 0, 528, 2080, 147456, 0, 1040, 0, 0]
private def p89_3c5_41 : List ℕ := [14665760, 150687808, 20047872, 8705344, 2532896, 314270720, 45728912, 158254096, 28889088, 1266448, 23928896, 14444544, 62271520, 31135760]
private def p89_1c5_42 : List ℕ := [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_42 : List ℕ := [8704, 163840, 66048, 8192, 0, 0, 512, 4352, 33024, 0, 256, 16512, 128, 64]
private def p89_3c5_42 : List ℕ := [2555920, 7432448, 74574336, 184847616, 23392521, 2425480, 16404096, 1277960, 37287168, 11705472, 25102080, 20739712, 16874304, 8502656]
private def p89_1c5_43 : List ℕ := [4, 0, 512, 0, 0, 0, 0, 2, 256, 0, 0, 128, 0, 0]
private def p89_2c5_43 : List ℕ := [256, 4096, 32768, 0, 141568, 0, 1152, 128, 16384, 70784, 131584, 8192, 65792, 32896]
private def p89_3c5_43 : List ℕ := [19056800, 73001632, 146499392, 25458944, 11642640, 1697232, 6306624, 81975824, 115827296, 5837696, 11537824, 62629936, 6325696, 36831904]
private def p89_1c5_44 : List ℕ := [0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 8, 0, 4, 2]
private def p89_2c5_44 : List ℕ := [6144, 128, 384, 1048584, 136, 65536, 24, 3072, 192, 68, 12, 65600, 6, 2050]
private def p89_3c5_44 : List ℕ := [18293956, 111770880, 24225856, 15496204, 45957452, 275048448, 547090520, 9216576, 29930016, 31363238, 340686860, 15063264, 170343430, 87269890]
private def p89_1c5_45 : List ℕ := [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_45 : List ℕ := [8192, 49152, 512, 160, 4096, 131584, 0, 4096, 256, 2048, 0, 128, 0, 0]
private def p89_3c5_45 : List ℕ := [118256384, 172534912, 75613440, 68310400, 16207360, 7097920, 158948480, 61224320, 38068736, 276670080, 79605248, 19034368, 40850688, 20425344]
private def p89_1c5_46 : List ℕ := [0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 64, 0, 32, 16]
private def p89_2c5_46 : List ℕ := [49152, 1024, 3072, 4160, 1088, 256, 192, 24576, 1536, 544, 96, 524800, 48, 16400]
private def p89_3c5_46 : List ℕ := [7876192, 89122880, 168391296, 18639200, 31689600, 2007840, 16777920, 4494880, 226732352, 15877552, 545521760, 114152224, 272760880, 153165840]
private def p89_1c5_47 : List ℕ := [0, 0, 0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_47 : List ℕ := [131072, 524416, 8192, 2560, 65536, 9216, 0, 65536, 4096, 32768, 0, 2048, 0, 0]
private def p89_3c5_47 : List ℕ := [4506128, 64413952, 14956576, 7172096, 221456448, 1129104, 44558352, 35791112, 11670544, 117016608, 24375304, 5835272, 12195840, 6097920]
private def p89_1c5_48 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_48 : List ℕ := [65536, 16448, 4096, 0, 0, 65, 76288, 32768, 2048, 0, 38144, 1024, 1067136, 533568]
private def p89_3c5_48 : List ℕ := [30155808, 7174400, 4508992, 137084416, 41353872, 45014160, 32964352, 15077904, 2254496, 20693312, 17530240, 45276944, 142917312, 617565504]
private def p89_1c5_49 : List ℕ := [0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_49 : List ℕ := [272, 5120, 2064, 524288, 0, 0, 16, 136, 1032, 0, 8, 516, 4, 2]
private def p89_3c5_49 : List ℕ := [93096576, 22388992, 41796608, 8593160, 26933192, 21078528, 301519884, 46548288, 20898304, 14056132, 151288068, 10514656, 352332930, 176168512]
private def p89_1c5_50 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_50 : List ℕ := [2112, 0, 8320, 32768, 288, 21024, 0, 1056, 4160, 32896, 0, 2080, 0, 0]
private def p89_3c5_50 : List ℕ := [28545472, 32809216, 6524944, 17115920, 5000288, 628508688, 91457824, 47941792, 7471104, 2500144, 47857792, 3735552, 124543040, 62271520]
private def p89_1c5_51 : List ℕ := [8, 0, 1024, 0, 0, 0, 0, 4, 512, 0, 0, 256, 0, 0]
private def p89_2c5_51 : List ℕ := [512, 8192, 65536, 0, 21120, 0, 2304, 256, 32768, 10560, 263168, 16384, 131584, 65792]
private def p89_3c5_51 : List ℕ := [37720576, 11720064, 276213384, 50770504, 23252528, 3378088, 12613248, 29668448, 206501056, 11659016, 23075648, 112683104, 12651392, 73663808]
private def p89_1c5_52 : List ℕ := [0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_52 : List ℕ := [16384, 65552, 1024, 320, 8192, 263168, 0, 8192, 512, 4096, 0, 256, 0, 0]
private def p89_3c5_52 : List ℕ := [102356482, 343759744, 142318336, 2468608, 32414720, 14195840, 309512448, 55370497, 71683200, 553340160, 155018240, 35841600, 79605248, 39802624]
private def p89_1c5_53 : List ℕ := [0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_53 : List ℕ := [262144, 1048832, 16384, 5120, 64, 18432, 0, 131072, 8192, 32, 0, 4096, 0, 0]
private def p89_3c5_53 : List ℕ := [8815744, 61686304, 21520452, 14270500, 409374848, 2250020, 89116704, 4440624, 10764320, 217264192, 48750608, 5382160, 24391680, 12195840]
private def p89_1c5_54 : List ℕ := [0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_54 : List ℕ := [544, 10240, 4128, 512, 0, 0, 32, 272, 2064, 0, 16, 1032, 8, 4]
private def p89_3c5_54 : List ℕ := [186193152, 11239936, 83593216, 12732048, 20328336, 42091552, 58046488, 93096576, 41796608, 11343240, 30079496, 21029312, 568417540, 284212864]
private def p89_1c5_55 : List ℕ := [16, 0, 1, 0, 0, 0, 0, 8, 1024, 0, 0, 512, 0, 0]
private def p89_2c5_55 : List ℕ := [1024, 8, 131072, 0, 42240, 0, 4608, 512, 65536, 21120, 526336, 32768, 263168, 131584]
private def p89_3c5_55 : List ℕ := [4172800, 22785088, 11625744, 34464912, 46505056, 6756176, 21034240, 23702720, 142601600, 23318032, 44055168, 90165952, 24254720, 146803584]
private def p89_1c5_56 : List ℕ := [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_56 : List ℕ := [524288, 1536, 32768, 10240, 128, 36864, 0, 262144, 16384, 64, 0, 8192, 0, 0]
private def p89_3c5_56 : List ℕ := [13177216, 39527488, 9240840, 24348744, 818749696, 4500040, 177971392, 6654112, 4628608, 434528384, 97370208, 2314304, 48717856, 24358928]
private def p89_1c5_57 : List ℕ := [32, 0, 2, 0, 0, 0, 0, 16, 1, 0, 0, 1024, 0, 0]
private def p89_2c5_57 : List ℕ := [2048, 16, 262144, 0, 18976, 0, 9216, 1024, 131072, 9488, 1052672, 65536, 526336, 263168]
private def p89_3c5_57 : List ℕ := [8247344, 11999376, 19055138, 68892978, 76241088, 5127840, 42068480, 13834640, 278914816, 38251552, 88110336, 177187712, 48509440, 293607168]
private def p89_1c5_58 : List ℕ := [64, 0, 4, 0, 0, 0, 0, 32, 2, 0, 0, 1, 0, 0]
private def p89_2c5_58 : List ℕ := [4096, 32, 524288, 0, 37952, 0, 16385, 2048, 262144, 18976, 9216, 131072, 4608, 2304]
private def p89_3c5_58 : List ℕ := [15708640, 23982376, 38061148, 1537636, 150369672, 1871168, 77848576, 27276256, 557805068, 75446852, 173076480, 345982724, 95446784, 50081536]
private def p89_1c5_59 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_59 : List ℕ := [0, 0, 0, 524032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_3c5_59 : List ℕ := [0, 16769024, 0, 2227136, 16769024, 67076096, 272496640, 0, 0, 8384512, 136248320, 0, 68124160, 34062080]
private def p89_1c5_60 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_60 : List ℕ := [8192, 2056, 512, 0, 0, 264, 140544, 4096, 256, 0, 70272, 128, 166144, 83072]
private def p89_3c5_60 : List ℕ := [188498944, 2337888, 13156768, 28205728, 73395744, 152097808, 4317056, 94249472, 6578384, 40890128, 2289536, 545154656, 17913792, 93981088]
private def p89_1c5_61 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_61 : List ℕ := [4096, 1028, 256, 0, 0, 8320, 70272, 2048, 128, 0, 35136, 64, 83072, 41536]
private def p89_3c5_61 : List ℕ := [96345600, 13745712, 6709392, 30904640, 37745936, 377891336, 2158528, 48172800, 3354696, 20969096, 1144768, 272610080, 8956896, 46990544]
private def p89_1c5_62 : List ℕ := [0, 0, 0, 0, 256, 0, 0, 0, 0, 128, 0, 0, 0, 0]
private def p89_2c5_62 : List ℕ := [384, 131200, 16400, 144, 32, 16, 0, 131200, 24576, 16, 0, 12288, 0, 0]
private def p89_3c5_62 : List ℕ := [11808816, 15938320, 52095234, 572305488, 150280192, 24410242, 2741250, 5920784, 26049664, 242830336, 13947393, 13024832, 6974720, 3487360]
private def p89_1c5_63 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_63 : List ℕ := [2048, 4608, 128, 0, 0, 4160, 35136, 1024, 64, 0, 17568, 32, 41536, 20768]
private def p89_3c5_63 : List ℕ := [65989888, 275209992, 138554952, 32221344, 18872968, 188945668, 2127328, 32994944, 69277476, 10484548, 1096416, 170105104, 4740464, 23626280]
private def p89_1c5_64 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_64 : List ℕ := [33792, 0, 133120, 256, 4608, 74368, 0, 16896, 66560, 526336, 0, 33280, 0, 0]
private def p89_3c5_64 : List ℕ := [289037312, 80470064, 93918464, 2144128, 29697536, 326862640, 1013888, 683223552, 114297344, 14848768, 34569024, 57148672, 18070560, 9035280]
private def p89_1c5_65 : List ℕ := [0, 0, 0, 0, 128, 0, 0, 0, 0, 64, 0, 0, 0, 0]
private def p89_2c5_65 : List ℕ := [192, 65600, 8200, 72, 16, 8, 0, 65600, 12288, 8, 0, 6144, 0, 0]
private def p89_3c5_65 : List ℕ := [140056600, 41638216, 34432129, 286152744, 75140096, 12338176, 153341952, 70036488, 17217088, 121415168, 82959360, 8608544, 42527744, 21263872]
private def p89_1c5_66 : List ℕ := [0, 0, 0, 0, 8, 0, 0, 0, 0, 4, 0, 0, 0, 0]
private def p89_2c5_66 : List ℕ := [16388, 4100, 1536, 1028, 2048, 1024, 0, 12288, 1048832, 1024, 0, 524416, 0, 0]
private def p89_3c5_66 : List ℕ := [10066688, 5264512, 136451712, 29156352, 115660032, 38894464, 31593216, 6081408, 68356864, 63070336, 552536384, 34178432, 276333696, 138166848]
private def p89_1c5_67 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_67 : List ℕ := [1024, 526336, 64, 0, 0, 2080, 17568, 512, 32, 0, 8784, 16, 20768, 10384]
private def p89_3c5_67 : List ℕ := [34108512, 158566276, 77727492, 17158736, 9436484, 94472834, 1129168, 17054256, 38863746, 5242274, 580960, 87165056, 2386608, 11821328]
private def p89_1c5_68 : List ℕ := [0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_68 : List ℕ := [65538, 640, 4352, 65536, 0, 0, 4096, 32769, 2176, 0, 2048, 1088, 1024, 512]
private def p89_3c5_68 : List ℕ := [17401424, 2864128, 541931600, 403467264, 42245320, 19403840, 62846592, 8700712, 270965800, 21196352, 32536864, 152251924, 50854544, 25951304]
private def p89_1c5_69 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_69 : List ℕ := [16896, 0, 66560, 128, 2304, 37184, 0, 8448, 33280, 263168, 0, 16640, 0, 0]
private def p89_3c5_69 : List ℕ := [161287680, 44443664, 48007296, 1072064, 14848768, 163971728, 20027136, 349996288, 57672704, 7424384, 27044608, 28836352, 282088704, 141044352]
private def p89_1c5_70 : List ℕ := [512, 0, 32, 0, 0, 0, 0, 256, 16, 0, 0, 8, 0, 0]
private def p89_2c5_70 : List ℕ := [16, 256, 2048, 0, 270864, 0, 72, 8, 1024, 135432, 8224, 512, 4112, 2056]
private def p89_3c5_70 : List ℕ := [6173448, 140487496, 26752224, 3834696, 34300512, 10515072, 613159520, 141701376, 32798048, 19246384, 307103792, 16693792, 224820248, 114514440]
private def p89_1c5_71 : List ℕ := [0, 0, 0, 0, 64, 0, 0, 0, 0, 32, 0, 0, 0, 0]
private def p89_2c5_71 : List ℕ := [96, 32800, 4100, 36, 16384, 4, 0, 32800, 6144, 8192, 0, 3072, 0, 0]
private def p89_3c5_71 : List ℕ := [70052864, 29211808, 18265152, 145180688, 41762304, 8265216, 76670976, 43410944, 10180640, 62803712, 41479680, 5090320, 21263872, 10631936]
private def p89_1c5_72 : List ℕ := [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_72 : List ℕ := [0, 64, 0, 17408, 131072, 256, 33792, 0, 0, 65536, 16896, 0, 8448, 4224]
private def p89_3c5_72 : List ℕ := [65024200, 7367300, 213677836, 10811136, 7709312, 83810816, 26082696, 99588196, 115223430, 540594432, 13041348, 191765954, 6717186, 7681857]
private def p89_1c5_73 : List ℕ := [0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 0, 0, 0, 0]
private def p89_2c5_73 : List ℕ := [8194, 2050, 768, 4608, 1024, 512, 0, 6144, 524416, 512, 0, 262208, 0, 0]
private def p89_3c5_73 : List ℕ := [5033344, 2763264, 68225856, 50212352, 326134400, 19971264, 84968832, 3040704, 34178432, 165687360, 310854304, 17089216, 155459904, 77729952]
private def p89_1c5_74 : List ℕ := [0, 0, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_74 : List ℕ := [0, 16384, 0, 2176, 16384, 32, 266240, 0, 0, 8192, 133120, 0, 66560, 33280]
private def p89_3c5_74 : List ℕ := [76303360, 540281872, 31232576, 76943008, 3190800, 13129264, 21636256, 46536192, 16664352, 68687872, 10818128, 25625232, 22194464, 45159312]
private def p89_1c5_75 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_75 : List ℕ := [512, 263168, 32, 0, 0, 1040, 1056848, 256, 16, 0, 528424, 8, 272400, 136200]
private def p89_3c5_75 : List ℕ := [285424144, 79287232, 55636864, 42641448, 5246368, 49332545, 2136680, 142712072, 27818432, 2885200, 1076528, 49870912, 1586328, 140193864]
private def p89_1c5_76 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_76 : List ℕ := [524296, 0, 33792, 4096, 65540, 133636, 0, 262148, 16896, 36864, 0, 8448, 0, 0]
private def p89_3c5_76 : List ℕ := [37220864, 172118912, 9204224, 2831376, 294631552, 617272576, 11505920, 56340736, 9318400, 147315776, 14399488, 4659200, 19776512, 9888256]
private def p89_1c5_77 : List ℕ := [0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_77 : List ℕ := [34816, 320, 264192, 32768, 0, 0, 2048, 17408, 132096, 0, 1024, 66048, 512, 256]
private def p89_3c5_77 : List ℕ := [8831720, 3528192, 287734824, 201733632, 93570084, 9701920, 32012832, 4415860, 143867412, 46821888, 83606544, 80318218, 59096328, 29810180]
private def p89_1c5_78 : List ℕ := [0, 0, 0, 0, 0, 0, 512, 0, 0, 0, 256, 0, 128, 64]
private def p89_2c5_78 : List ℕ := [131104, 2, 8194, 16640, 4352, 1024, 768, 65552, 4097, 2176, 384, 3072, 192, 65600]
private def p89_3c5_78 : List ℕ := [9495424, 21078288, 1756160, 57787776, 87914528, 8031360, 47198464, 6974848, 571024896, 44088272, 26743424, 288656640, 13371712, 73827456]
private def p89_1c5_79 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_79 : List ℕ := [8448, 0, 33280, 131072, 1152, 18592, 0, 4224, 16640, 131584, 0, 8320, 0, 0]
private def p89_3c5_79 : List ℕ := [80643840, 26414088, 24003648, 68136160, 11616640, 98754888, 78137728, 174998144, 28836352, 5808320, 47584384, 14418176, 158075392, 79037696]
private def p89_1c5_80 : List ℕ := [0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_80 : List ℕ := [2176, 40960, 16512, 2048, 0, 0, 128, 1088, 8256, 0, 64, 4128, 32, 16]
private def p89_3c5_80 : List ℕ := [606428160, 1858112, 325726336, 50928192, 81313344, 155527424, 4101024, 303214080, 162863168, 45372960, 6275520, 81955616, 4218576, 2125664]
private def p89_1c5_81 : List ℕ := [256, 0, 16, 0, 0, 0, 0, 128, 8, 0, 0, 4, 0, 0]
private def p89_2c5_81 : List ℕ := [8, 128, 1024, 0, 135432, 0, 65540, 4, 512, 67716, 36864, 256, 18432, 9216]
private def p89_3c5_81 : List ℕ := [28240260, 70767780, 14948208, 4046228, 17707040, 5388544, 306678016, 83427456, 17185072, 9901584, 153601024, 276913296, 112434688, 65649920]
private def p89_1c5_82 : List ℕ := [0, 0, 0, 0, 1024, 0, 0, 0, 0, 512, 0, 0, 0, 0]
private def p89_2c5_82 : List ℕ := [1536, 768, 65600, 576, 128, 64, 0, 524800, 98304, 64, 0, 49152, 0, 0]
private def p89_3c5_82 : List ℕ := [11535584, 42792000, 63682600, 142524864, 596404480, 21525320, 10899496, 5833296, 31849488, 432616448, 55756820, 15924744, 27882504, 13941252]
private def p89_1c5_83 : List ℕ := [0, 0, 0, 0, 32, 0, 0, 0, 0, 16, 0, 0, 0, 0]
private def p89_2c5_83 : List ℕ := [48, 16400, 2050, 18, 8192, 4096, 0, 16400, 3072, 4096, 0, 1536, 0, 0]
private def p89_3c5_83 : List ℕ := [36074496, 20894288, 9198080, 80991232, 21405184, 155053824, 38335488, 22229504, 5123072, 31663872, 20739840, 2561536, 10631936, 5315968]
private def p89_1c5_84 : List ℕ := [1, 0, 128, 0, 0, 0, 0, 1024, 64, 0, 0, 32, 0, 0]
private def p89_2c5_84 : List ℕ := [64, 1024, 8192, 0, 1083456, 0, 288, 32, 4096, 541728, 32896, 2048, 16448, 8224]
private def p89_3c5_84 : List ℕ := [6876704, 19036456, 105895328, 15338784, 137202048, 5869328, 1576656, 557896960, 130635408, 76985536, 2884456, 66496776, 1581424, 9207976]
private def p89_1c5_85 : List ℕ := [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def p89_2c5_85 : List ℕ := [0, 65536, 0, 8704, 65536, 128, 16896, 0, 0, 32768, 8448, 0, 4224, 2112]
private def p89_3c5_85 : List ℕ := [32651296, 6303810, 107895170, 273709952, 3854656, 41905408, 13049536, 49863696, 58139841, 270297216, 6524768, 96147040, 3360640, 3841952]
private def p89_1c5_86 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1024, 0, 512, 256]
private def p89_2c5_86 : List ℕ := [384, 8, 24, 66560, 1032, 4096, 3072, 192, 12, 516, 1536, 4100, 768, 262400]
private def p89_3c5_86 : List ℕ := [4419084, 75658436, 1784320, 212285952, 70236552, 30029312, 54633476, 2737668, 136092416, 35642308, 31513088, 80622976, 15756544, 276444672]
private def p89_1c5_87 : List ℕ := [0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private def p89_2c5_87 : List ℕ := [4097, 3072, 384, 2304, 512, 256, 0, 3072, 262208, 256, 0, 131104, 0, 0]
private def p89_3c5_87 : List ℕ := [11425216, 169071872, 101713056, 33490688, 163067200, 9985632, 43008448, 5974624, 50889280, 82843680, 155689168, 25444640, 77860960, 38930480]
private def p89_1c5_88 : List ℕ := [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 1, 1024]
private def p89_2c5_88 : List ℕ := [1536, 32, 96, 262146, 34, 16384, 12288, 768, 48, 17, 6144, 16400, 3072, 1049600]
private def p89_3c5_88 : List ℕ := [9289777, 28040976, 6351232, 808793344, 11593760, 119069184, 149361680, 4662288, 7629888, 7893008, 91466240, 54122016, 45733120, 1097132160]
private def p89_1c5At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_1c5_88 else p89_1c5_87) else p89_1c5_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_1c5_85 else p89_1c5_84) else p89_1c5_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_1c5_82 else p89_1c5_81) else p89_1c5_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_1c5_79 else p89_1c5_78) else p89_1c5_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_1c5_76 else p89_1c5_75) else p89_1c5_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_1c5_73 else p89_1c5_72) else p89_1c5_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_1c5_70 else p89_1c5_69) else p89_1c5_68) else (if Nat.ble 67 i then p89_1c5_67 else p89_1c5_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_1c5_65 else p89_1c5_64) else p89_1c5_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_1c5_62 else p89_1c5_61) else p89_1c5_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_1c5_59 else p89_1c5_58) else p89_1c5_57) else (if Nat.ble 56 i then p89_1c5_56 else p89_1c5_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_1c5_54 else p89_1c5_53) else p89_1c5_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_1c5_51 else p89_1c5_50) else p89_1c5_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_1c5_48 else p89_1c5_47) else p89_1c5_46) else (if Nat.ble 45 i then p89_1c5_45 else p89_1c5_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_1c5_43 else p89_1c5_42) else p89_1c5_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_1c5_40 else p89_1c5_39) else p89_1c5_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_1c5_37 else p89_1c5_36) else p89_1c5_35) else (if Nat.ble 34 i then p89_1c5_34 else p89_1c5_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_1c5_32 else p89_1c5_31) else p89_1c5_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_1c5_29 else p89_1c5_28) else p89_1c5_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_1c5_26 else p89_1c5_25) else p89_1c5_24) else (if Nat.ble 23 i then p89_1c5_23 else p89_1c5_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_1c5_21 else p89_1c5_20) else p89_1c5_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_1c5_18 else p89_1c5_17) else p89_1c5_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_1c5_15 else p89_1c5_14) else p89_1c5_13) else (if Nat.ble 12 i then p89_1c5_12 else p89_1c5_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_1c5_10 else p89_1c5_9) else p89_1c5_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_1c5_7 else p89_1c5_6) else p89_1c5_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_1c5_4 else p89_1c5_3) else p89_1c5_2) else (if Nat.ble 1 i then p89_1c5_1 else p89_1c5_0))))))
private def p89_2c5At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_2c5_88 else p89_2c5_87) else p89_2c5_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_2c5_85 else p89_2c5_84) else p89_2c5_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_2c5_82 else p89_2c5_81) else p89_2c5_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_2c5_79 else p89_2c5_78) else p89_2c5_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_2c5_76 else p89_2c5_75) else p89_2c5_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_2c5_73 else p89_2c5_72) else p89_2c5_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_2c5_70 else p89_2c5_69) else p89_2c5_68) else (if Nat.ble 67 i then p89_2c5_67 else p89_2c5_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_2c5_65 else p89_2c5_64) else p89_2c5_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_2c5_62 else p89_2c5_61) else p89_2c5_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_2c5_59 else p89_2c5_58) else p89_2c5_57) else (if Nat.ble 56 i then p89_2c5_56 else p89_2c5_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_2c5_54 else p89_2c5_53) else p89_2c5_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_2c5_51 else p89_2c5_50) else p89_2c5_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_2c5_48 else p89_2c5_47) else p89_2c5_46) else (if Nat.ble 45 i then p89_2c5_45 else p89_2c5_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_2c5_43 else p89_2c5_42) else p89_2c5_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_2c5_40 else p89_2c5_39) else p89_2c5_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_2c5_37 else p89_2c5_36) else p89_2c5_35) else (if Nat.ble 34 i then p89_2c5_34 else p89_2c5_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_2c5_32 else p89_2c5_31) else p89_2c5_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_2c5_29 else p89_2c5_28) else p89_2c5_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_2c5_26 else p89_2c5_25) else p89_2c5_24) else (if Nat.ble 23 i then p89_2c5_23 else p89_2c5_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_2c5_21 else p89_2c5_20) else p89_2c5_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_2c5_18 else p89_2c5_17) else p89_2c5_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_2c5_15 else p89_2c5_14) else p89_2c5_13) else (if Nat.ble 12 i then p89_2c5_12 else p89_2c5_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_2c5_10 else p89_2c5_9) else p89_2c5_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_2c5_7 else p89_2c5_6) else p89_2c5_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_2c5_4 else p89_2c5_3) else p89_2c5_2) else (if Nat.ble 1 i then p89_2c5_1 else p89_2c5_0))))))
private def p89_3c5At (i : ℕ) : List ℕ := (if Nat.ble 44 i then (if Nat.ble 66 i then (if Nat.ble 77 i then (if Nat.ble 83 i then (if Nat.ble 86 i then (if Nat.ble 87 i then (if Nat.ble 88 i then p89_3c5_88 else p89_3c5_87) else p89_3c5_86) else (if Nat.ble 84 i then (if Nat.ble 85 i then p89_3c5_85 else p89_3c5_84) else p89_3c5_83)) else (if Nat.ble 80 i then (if Nat.ble 81 i then (if Nat.ble 82 i then p89_3c5_82 else p89_3c5_81) else p89_3c5_80) else (if Nat.ble 78 i then (if Nat.ble 79 i then p89_3c5_79 else p89_3c5_78) else p89_3c5_77))) else (if Nat.ble 71 i then (if Nat.ble 74 i then (if Nat.ble 75 i then (if Nat.ble 76 i then p89_3c5_76 else p89_3c5_75) else p89_3c5_74) else (if Nat.ble 72 i then (if Nat.ble 73 i then p89_3c5_73 else p89_3c5_72) else p89_3c5_71)) else (if Nat.ble 68 i then (if Nat.ble 69 i then (if Nat.ble 70 i then p89_3c5_70 else p89_3c5_69) else p89_3c5_68) else (if Nat.ble 67 i then p89_3c5_67 else p89_3c5_66)))) else (if Nat.ble 55 i then (if Nat.ble 60 i then (if Nat.ble 63 i then (if Nat.ble 64 i then (if Nat.ble 65 i then p89_3c5_65 else p89_3c5_64) else p89_3c5_63) else (if Nat.ble 61 i then (if Nat.ble 62 i then p89_3c5_62 else p89_3c5_61) else p89_3c5_60)) else (if Nat.ble 57 i then (if Nat.ble 58 i then (if Nat.ble 59 i then p89_3c5_59 else p89_3c5_58) else p89_3c5_57) else (if Nat.ble 56 i then p89_3c5_56 else p89_3c5_55))) else (if Nat.ble 49 i then (if Nat.ble 52 i then (if Nat.ble 53 i then (if Nat.ble 54 i then p89_3c5_54 else p89_3c5_53) else p89_3c5_52) else (if Nat.ble 50 i then (if Nat.ble 51 i then p89_3c5_51 else p89_3c5_50) else p89_3c5_49)) else (if Nat.ble 46 i then (if Nat.ble 47 i then (if Nat.ble 48 i then p89_3c5_48 else p89_3c5_47) else p89_3c5_46) else (if Nat.ble 45 i then p89_3c5_45 else p89_3c5_44))))) else (if Nat.ble 22 i then (if Nat.ble 33 i then (if Nat.ble 38 i then (if Nat.ble 41 i then (if Nat.ble 42 i then (if Nat.ble 43 i then p89_3c5_43 else p89_3c5_42) else p89_3c5_41) else (if Nat.ble 39 i then (if Nat.ble 40 i then p89_3c5_40 else p89_3c5_39) else p89_3c5_38)) else (if Nat.ble 35 i then (if Nat.ble 36 i then (if Nat.ble 37 i then p89_3c5_37 else p89_3c5_36) else p89_3c5_35) else (if Nat.ble 34 i then p89_3c5_34 else p89_3c5_33))) else (if Nat.ble 27 i then (if Nat.ble 30 i then (if Nat.ble 31 i then (if Nat.ble 32 i then p89_3c5_32 else p89_3c5_31) else p89_3c5_30) else (if Nat.ble 28 i then (if Nat.ble 29 i then p89_3c5_29 else p89_3c5_28) else p89_3c5_27)) else (if Nat.ble 24 i then (if Nat.ble 25 i then (if Nat.ble 26 i then p89_3c5_26 else p89_3c5_25) else p89_3c5_24) else (if Nat.ble 23 i then p89_3c5_23 else p89_3c5_22)))) else (if Nat.ble 11 i then (if Nat.ble 16 i then (if Nat.ble 19 i then (if Nat.ble 20 i then (if Nat.ble 21 i then p89_3c5_21 else p89_3c5_20) else p89_3c5_19) else (if Nat.ble 17 i then (if Nat.ble 18 i then p89_3c5_18 else p89_3c5_17) else p89_3c5_16)) else (if Nat.ble 13 i then (if Nat.ble 14 i then (if Nat.ble 15 i then p89_3c5_15 else p89_3c5_14) else p89_3c5_13) else (if Nat.ble 12 i then p89_3c5_12 else p89_3c5_11))) else (if Nat.ble 5 i then (if Nat.ble 8 i then (if Nat.ble 9 i then (if Nat.ble 10 i then p89_3c5_10 else p89_3c5_9) else p89_3c5_8) else (if Nat.ble 6 i then (if Nat.ble 7 i then p89_3c5_7 else p89_3c5_6) else p89_3c5_5)) else (if Nat.ble 2 i then (if Nat.ble 3 i then (if Nat.ble 4 i then p89_3c5_4 else p89_3c5_3) else p89_3c5_2) else (if Nat.ble 1 i then p89_3c5_1 else p89_3c5_0))))))
private def p89_1Chunk (c i : ℕ) : List ℕ := (if Nat.ble 3 c then (if Nat.ble 4 c then (if Nat.ble 5 c then (p89_1c5At i) else (p89_1c4At i)) else (p89_1c3At i)) else (if Nat.ble 1 c then (if Nat.ble 2 c then (p89_1c2At i) else (p89_1c1At i)) else (p89_1c0At i)))
private def p89_2Chunk (c i : ℕ) : List ℕ := (if Nat.ble 3 c then (if Nat.ble 4 c then (if Nat.ble 5 c then (p89_2c5At i) else (p89_2c4At i)) else (p89_2c3At i)) else (if Nat.ble 1 c then (if Nat.ble 2 c then (p89_2c2At i) else (p89_2c1At i)) else (p89_2c0At i)))
private def p89_3Chunk (c i : ℕ) : List ℕ := (if Nat.ble 3 c then (if Nat.ble 4 c then (if Nat.ble 5 c then (p89_3c5At i) else (p89_3c4At i)) else (p89_3c3At i)) else (if Nat.ble 1 c then (if Nat.ble 2 c then (p89_3c2At i) else (p89_3c1At i)) else (p89_3c0At i)))
private theorem sp89_chk_0_64 : allTree10 6 0 (fun i => syrSparseList 89 11 45 i == sp89At i) = true := rfl
private theorem sp89_chk_64_89 : allTree10 5 64 (fun i => if Nat.ble i 88 then syrSparseList 89 11 45 i == sp89At i else true) = true := rfl
private theorem p89_1_chk_c0_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 0 i) (syrChunkFromSparse 0 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c0_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 0 i) else true) = true := rfl
private theorem p89_3_chk_c0_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 0 i) else true) = true := rfl
private theorem p89_1_chk_c0_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 0 i) (syrChunkFromSparse 0 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c0_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 0 i) else true) = true := rfl
private theorem p89_3_chk_c0_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 0 i) else true) = true := rfl
private theorem p89_1_chk_c0_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 0 i) (syrChunkFromSparse 0 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c0_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 0 i) else true) = true := rfl
private theorem p89_3_chk_c0_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 0 i) else true) = true := rfl
private theorem p89_1_chk_c0_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 0 i) (syrChunkFromSparse 0 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c0_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 0 i) else true) = true := rfl
private theorem p89_3_chk_c0_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 0 i) else true) = true := rfl
private theorem p89_1_chk_c0_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 0 i) (syrChunkFromSparse 0 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c0_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 0 i) else true) = true := rfl
private theorem p89_3_chk_c0_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 0 i) else true) = true := rfl
private theorem p89_1_chk_c0_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 0 i) (syrChunkFromSparse 0 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c0_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 0 i) else true) = true := rfl
private theorem p89_3_chk_c0_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 0) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 0 i) else true) = true := rfl
private theorem p89_3_sq_c0 : (treeSum 6 0 (fun i => sqRowNat (p89_3Chunk 0 i)) + treeSum 5 64 (fun i => if Nat.ble i 88 then sqRowNat (p89_3Chunk 0 i) else 0)) = 54851467786839712415 := rfl
private theorem p89_1_chk_c1_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 1 i) (syrChunkFromSparse 15 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c1_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 1 i) else true) = true := rfl
private theorem p89_3_chk_c1_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 1 i) else true) = true := rfl
private theorem p89_1_chk_c1_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 1 i) (syrChunkFromSparse 15 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c1_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 1 i) else true) = true := rfl
private theorem p89_3_chk_c1_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 1 i) else true) = true := rfl
private theorem p89_1_chk_c1_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 1 i) (syrChunkFromSparse 15 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c1_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 1 i) else true) = true := rfl
private theorem p89_3_chk_c1_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 1 i) else true) = true := rfl
private theorem p89_1_chk_c1_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 1 i) (syrChunkFromSparse 15 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c1_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 1 i) else true) = true := rfl
private theorem p89_3_chk_c1_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 1 i) else true) = true := rfl
private theorem p89_1_chk_c1_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 1 i) (syrChunkFromSparse 15 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c1_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 1 i) else true) = true := rfl
private theorem p89_3_chk_c1_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 1 i) else true) = true := rfl
private theorem p89_1_chk_c1_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 1 i) (syrChunkFromSparse 15 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c1_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 1 i) else true) = true := rfl
private theorem p89_3_chk_c1_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 1) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 1 i) else true) = true := rfl
private theorem p89_3_sq_c1 : (treeSum 6 0 (fun i => sqRowNat (p89_3Chunk 1 i)) + treeSum 5 64 (fun i => if Nat.ble i 88 then sqRowNat (p89_3Chunk 1 i) else 0)) = 49925510687740896771 := rfl
private theorem p89_1_chk_c2_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 2 i) (syrChunkFromSparse 30 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c2_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 2 i) else true) = true := rfl
private theorem p89_3_chk_c2_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 2 i) else true) = true := rfl
private theorem p89_1_chk_c2_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 2 i) (syrChunkFromSparse 30 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c2_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 2 i) else true) = true := rfl
private theorem p89_3_chk_c2_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 2 i) else true) = true := rfl
private theorem p89_1_chk_c2_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 2 i) (syrChunkFromSparse 30 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c2_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 2 i) else true) = true := rfl
private theorem p89_3_chk_c2_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 2 i) else true) = true := rfl
private theorem p89_1_chk_c2_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 2 i) (syrChunkFromSparse 30 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c2_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 2 i) else true) = true := rfl
private theorem p89_3_chk_c2_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 2 i) else true) = true := rfl
private theorem p89_1_chk_c2_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 2 i) (syrChunkFromSparse 30 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c2_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 2 i) else true) = true := rfl
private theorem p89_3_chk_c2_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 2 i) else true) = true := rfl
private theorem p89_1_chk_c2_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 2 i) (syrChunkFromSparse 30 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c2_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 2 i) else true) = true := rfl
private theorem p89_3_chk_c2_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 2) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 2 i) else true) = true := rfl
private theorem p89_3_sq_c2 : (treeSum 6 0 (fun i => sqRowNat (p89_3Chunk 2 i)) + treeSum 5 64 (fun i => if Nat.ble i 88 then sqRowNat (p89_3Chunk 2 i) else 0)) = 49951949645520303443 := rfl
private theorem p89_1_chk_c3_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 3 i) (syrChunkFromSparse 45 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c3_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 3 i) else true) = true := rfl
private theorem p89_3_chk_c3_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 3 i) else true) = true := rfl
private theorem p89_1_chk_c3_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 3 i) (syrChunkFromSparse 45 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c3_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 3 i) else true) = true := rfl
private theorem p89_3_chk_c3_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 3 i) else true) = true := rfl
private theorem p89_1_chk_c3_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 3 i) (syrChunkFromSparse 45 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c3_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 3 i) else true) = true := rfl
private theorem p89_3_chk_c3_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 3 i) else true) = true := rfl
private theorem p89_1_chk_c3_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 3 i) (syrChunkFromSparse 45 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c3_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 3 i) else true) = true := rfl
private theorem p89_3_chk_c3_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 3 i) else true) = true := rfl
private theorem p89_1_chk_c3_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 3 i) (syrChunkFromSparse 45 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c3_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 3 i) else true) = true := rfl
private theorem p89_3_chk_c3_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 3 i) else true) = true := rfl
private theorem p89_1_chk_c3_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 3 i) (syrChunkFromSparse 45 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c3_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 3 i) else true) = true := rfl
private theorem p89_3_chk_c3_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 3) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 3 i) else true) = true := rfl
private theorem p89_3_sq_c3 : (treeSum 6 0 (fun i => sqRowNat (p89_3Chunk 3 i)) + treeSum 5 64 (fun i => if Nat.ble i 88 then sqRowNat (p89_3Chunk 3 i) else 0)) = 53270365738660030115 := rfl
private theorem p89_1_chk_c4_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 4 i) (syrChunkFromSparse 60 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c4_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 4 i) else true) = true := rfl
private theorem p89_3_chk_c4_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 4 i) else true) = true := rfl
private theorem p89_1_chk_c4_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 4 i) (syrChunkFromSparse 60 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c4_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 4 i) else true) = true := rfl
private theorem p89_3_chk_c4_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 4 i) else true) = true := rfl
private theorem p89_1_chk_c4_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 4 i) (syrChunkFromSparse 60 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c4_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 4 i) else true) = true := rfl
private theorem p89_3_chk_c4_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 4 i) else true) = true := rfl
private theorem p89_1_chk_c4_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 4 i) (syrChunkFromSparse 60 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c4_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 4 i) else true) = true := rfl
private theorem p89_3_chk_c4_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 4 i) else true) = true := rfl
private theorem p89_1_chk_c4_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 4 i) (syrChunkFromSparse 60 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c4_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 4 i) else true) = true := rfl
private theorem p89_3_chk_c4_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 4 i) else true) = true := rfl
private theorem p89_1_chk_c4_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 4 i) (syrChunkFromSparse 60 15 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c4_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_2Chunk 4 i) else true) = true := rfl
private theorem p89_3_chk_c4_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 4) (sp89At i) (List.replicate 15 0)) (p89_3Chunk 4 i) else true) = true := rfl
private theorem p89_3_sq_c4 : (treeSum 6 0 (fun i => sqRowNat (p89_3Chunk 4 i)) + treeSum 5 64 (fun i => if Nat.ble i 88 then sqRowNat (p89_3Chunk 4 i) else 0)) = 51864397379387765539 := rfl
private theorem p89_1_chk_c5_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 5 i) (syrChunkFromSparse 75 14 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c5_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_2Chunk 5 i) else true) = true := rfl
private theorem p89_3_chk_c5_b0 : allTree10 4 0 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_3Chunk 5 i) else true) = true := rfl
private theorem p89_1_chk_c5_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 5 i) (syrChunkFromSparse 75 14 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c5_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_2Chunk 5 i) else true) = true := rfl
private theorem p89_3_chk_c5_b16 : allTree10 4 16 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_3Chunk 5 i) else true) = true := rfl
private theorem p89_1_chk_c5_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 5 i) (syrChunkFromSparse 75 14 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c5_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_2Chunk 5 i) else true) = true := rfl
private theorem p89_3_chk_c5_b32 : allTree10 4 32 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_3Chunk 5 i) else true) = true := rfl
private theorem p89_1_chk_c5_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 5 i) (syrChunkFromSparse 75 14 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c5_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_2Chunk 5 i) else true) = true := rfl
private theorem p89_3_chk_c5_b48 : allTree10 4 48 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_3Chunk 5 i) else true) = true := rfl
private theorem p89_1_chk_c5_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 5 i) (syrChunkFromSparse 75 14 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c5_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_2Chunk 5 i) else true) = true := rfl
private theorem p89_3_chk_c5_b64 : allTree10 4 64 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_3Chunk 5 i) else true) = true := rfl
private theorem p89_1_chk_c5_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (p89_1Chunk 5 i) (syrChunkFromSparse 75 14 (sp89At i)) else true) = true := rfl
private theorem p89_2_chk_c5_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_1Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_2Chunk 5 i) else true) = true := rfl
private theorem p89_3_chk_c5_b80 : allTree10 4 80 (fun i => if Nat.ble i 88 then eqVecNat (mulChunk15 (p89_2Chunk 5) (sp89At i) (List.replicate 14 0)) (p89_3Chunk 5 i) else true) = true := rfl
private theorem p89_3_sq_c5 : (treeSum 6 0 (fun i => sqRowNat (p89_3Chunk 5 i)) + treeSum 5 64 (fun i => if Nat.ble i 88 then sqRowNat (p89_3Chunk 5 i) else 0)) = 46763273651295321926 := rfl

private def chunkLen89 (c : ℕ) : ℕ := if Nat.ble c 4 then 15 else 14

private def entryChunks89 (f : ℕ → ℕ → List ℕ) (i j : ℕ) : ℕ :=
  (f (j / 15) i).getD (j % 15) 0

private def MatMatchesChunks89 (A : Matrix (ZMod 89) (ZMod 89) ℝ)
    (f : ℕ → ℕ → List ℕ) (D : ℝ) : Prop :=
  ∀ x y : Fin 89, A (x.val : ZMod 89) (y.val : ZMod 89) = ((entryChunks89 f x.val y.val : ℕ) : ℝ) / D

private theorem blocks89_all (p : ℕ → Bool)
    (h0 : allTree10 4 0 p = true) (h16 : allTree10 4 16 p = true)
    (h32 : allTree10 4 32 p = true) (h48 : allTree10 4 48 p = true)
    (h64 : allTree10 4 64 p = true) (h80 : allTree10 4 80 p = true) :
    ∀ i : ℕ, i < 89 → p i = true := by
  intro i hi
  by_cases b1 : i < 16
  · simpa using (allTree10_eq 4 0 _).mp h0 i b1
  · by_cases b2 : i < 32
    · have := (allTree10_eq 4 16 _).mp h16 (i - 16) (by omega)
      rwa [Nat.add_sub_cancel' (by omega)] at this
    · by_cases b3 : i < 48
      · have := (allTree10_eq 4 32 _).mp h32 (i - 32) (by omega)
        rwa [Nat.add_sub_cancel' (by omega)] at this
      · by_cases b4 : i < 64
        · have := (allTree10_eq 4 48 _).mp h48 (i - 48) (by omega)
          rwa [Nat.add_sub_cancel' (by omega)] at this
        · by_cases b5 : i < 80
          · have := (allTree10_eq 4 64 _).mp h64 (i - 64) (by omega)
            rwa [Nat.add_sub_cancel' (by omega)] at this
          · have := (allTree10_eq 4 80 _).mp h80 (i - 80) (by omega)
            rwa [Nat.add_sub_cancel' (by omega)] at this

private theorem sp89At_eq (i : ℕ) (hi : i < 89) : sp89At i = syrSparseList 89 11 45 i := by
  by_cases h64 : i < 64
  · have h := (allTree10_eq 6 0 _).mp sp89_chk_0_64 i h64
    simpa using (beq_iff_eq.mp h).symm
  · have h := (allTree10_eq 5 64 _).mp sp89_chk_64_89 (i - 64) (by omega)
    have hble : Nat.ble i 88 = true := Nat.ble_eq.mpr (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at h
    simp only [hble, ↓reduceIte, beq_iff_eq] at h
    exact h.symm

private theorem p89_1Chunk_spec (c i : ℕ) (hc : c < 6) (hi : i < 89) :
    p89_1Chunk c i = syrChunkFromSparse (c * 15) (chunkLen89 c) (sp89At i) := by
  have heqv : eqVecNat (p89_1Chunk c i) (syrChunkFromSparse (c * 15) (chunkLen89 c) (sp89At i)) = true := by
    have hble : Nat.ble i 88 = true := Nat.ble_eq.mpr (by omega)
    interval_cases c
    · have h := blocks89_all _ p89_1_chk_c0_b0 p89_1_chk_c0_b16 p89_1_chk_c0_b32 p89_1_chk_c0_b48 p89_1_chk_c0_b64 p89_1_chk_c0_b80 i hi
      simpa [hble, chunkLen89] using h
    · have h := blocks89_all _ p89_1_chk_c1_b0 p89_1_chk_c1_b16 p89_1_chk_c1_b32 p89_1_chk_c1_b48 p89_1_chk_c1_b64 p89_1_chk_c1_b80 i hi
      simpa [hble, chunkLen89] using h
    · have h := blocks89_all _ p89_1_chk_c2_b0 p89_1_chk_c2_b16 p89_1_chk_c2_b32 p89_1_chk_c2_b48 p89_1_chk_c2_b64 p89_1_chk_c2_b80 i hi
      simpa [hble, chunkLen89] using h
    · have h := blocks89_all _ p89_1_chk_c3_b0 p89_1_chk_c3_b16 p89_1_chk_c3_b32 p89_1_chk_c3_b48 p89_1_chk_c3_b64 p89_1_chk_c3_b80 i hi
      simpa [hble, chunkLen89] using h
    · have h := blocks89_all _ p89_1_chk_c4_b0 p89_1_chk_c4_b16 p89_1_chk_c4_b32 p89_1_chk_c4_b48 p89_1_chk_c4_b64 p89_1_chk_c4_b80 i hi
      simpa [hble, chunkLen89] using h
    · have h := blocks89_all _ p89_1_chk_c5_b0 p89_1_chk_c5_b16 p89_1_chk_c5_b32 p89_1_chk_c5_b48 p89_1_chk_c5_b64 p89_1_chk_c5_b80 i hi
      simpa [hble, chunkLen89] using h
  have hspec := eqVecNat_spec heqv
  exact List.ext_getElem hspec.1 fun n hn1 hn2 => by
    have := hspec.2 n
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn1, List.getElem?_eq_getElem hn2] using this

private theorem p89_1_len (c : ℕ) (hc : c < 6) (i : ℕ) (hi : i < 89) :
    (p89_1Chunk c i).length = chunkLen89 c := by
  rw [p89_1Chunk_spec c i hc hi, (syrChunkFromSparse_spec _ _ _).1]

private theorem p89_matches1 :
    MatMatchesChunks89 (syrModMatR 89 3 11) p89_1Chunk ((2 ^ 11 - 1 : ℕ) : ℝ) := by
  have hmul89 : (2 : ZMod 89) * 45 = 1 := by decide
  have hu2 : IsUnit (2 : ZMod 89) := ⟨⟨2, 45, hmul89, by rw [mul_comm, hmul89]⟩, rfl⟩
  have h2i : (2 : ZMod 89)⁻¹ * 2 = 1 := ZMod.inv_mul_of_unit _ hu2
  have hinv2 : (2 : ZMod 89)⁻¹ = (45 : ZMod 89) := by
    calc (2 : ZMod 89)⁻¹ = (2 : ZMod 89)⁻¹ * (2 * 45) := by rw [hmul89, mul_one]
      _ = ((2 : ZMod 89)⁻¹ * 2) * 45 := by ring
      _ = 45 := by rw [h2i, one_mul]
  have hp89 : Fact (Nat.Prime 89) := ⟨by decide⟩
  intro x y
  set c := y.val / 15
  set u := y.val % 15
  have hc : c < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hu : u < chunkLen89 c := by
    dsimp only [chunkLen89, c, u]
    by_cases hc4 : y.val / 15 ≤ 4
    · simp only [Nat.ble_eq.mpr hc4, ↓reduceIte]; exact Nat.mod_lt _ (by decide)
    · have : Nat.ble (y.val / 15) 4 = false := Bool.eq_false_iff.mpr fun ht => hc4 (Nat.ble_eq.mp ht)
      simp only [this, Bool.false_eq_true, ↓reduceIte]; omega
  dsimp only [entryChunks89]
  rw [p89_1Chunk_spec c x.val hc x.isLt, (syrChunkFromSparse_spec (c * 15) (chunkLen89 c) (sp89At x.val)).2 u hu,
    sp89At_eq x.val x.isLt, show c * 15 + u = y.val by dsimp only [c, u]; omega]
  have hsum := syrSparseList_sum (p := 89) (L := 11) (inv2 := 45) (by decide) (by decide)
    (by decide) hinv2 x.val y.val y.isLt
  have hden0 : ((2 ^ 11 - 1 : ℕ) : ℝ) ≠ 0 := by norm_num
  rw [hsum, mul_div_cancel_right₀ _ hden0]

private theorem p89_mul_chunks {B : Matrix (ZMod 89) (ZMod 89) ℝ} {fB fT : ℕ → ℕ → List ℕ} {DB : ℝ}
    (hB : MatMatchesChunks89 B fB DB) (_hDB : DB ≠ 0)
    (hLenB : ∀ c < 6, ∀ i < 89, (fB c i).length = chunkLen89 c)
    (hEq : ∀ c < 6, ∀ i < 89,
      eqVecNat (mulChunk15 (fB c) (sp89At i) (List.replicate (chunkLen89 c) 0)) (fT c i) = true) :
    MatMatchesChunks89 (syrModMatR 89 3 11 * B) fT (((2 ^ 11 - 1 : ℕ) : ℝ) * DB) ∧
      (∀ c < 6, ∀ i < 89, (fT c i).length = chunkLen89 c) := by
  have hmul89 : (2 : ZMod 89) * 45 = 1 := by decide
  have hu2 : IsUnit (2 : ZMod 89) := ⟨⟨2, 45, hmul89, by rw [mul_comm, hmul89]⟩, rfl⟩
  have h2i : (2 : ZMod 89)⁻¹ * 2 = 1 := ZMod.inv_mul_of_unit _ hu2
  have hinv2 : (2 : ZMod 89)⁻¹ = (45 : ZMod 89) := by
    calc (2 : ZMod 89)⁻¹ = (2 : ZMod 89)⁻¹ * (2 * 45) := by rw [hmul89, mul_one]
      _ = ((2 : ZMod 89)⁻¹ * 2) * 45 := by ring
      _ = 45 := by rw [h2i, one_mul]
  have hp89 : Fact (Nat.Prime 89) := ⟨by decide⟩
  have hLenT : ∀ c < 6, ∀ i < 89, (fT c i).length = chunkLen89 c := by
    intro c hc i hi
    have hsp_lt : ∀ kw ∈ sp89At i, kw.1 < 89 := fun kw hkw => by
      rw [sp89At_eq i hi] at hkw; exact syrSparseList_lt (by decide) kw hkw
    have heqv := eqVecNat_spec (hEq c hc i hi)
    have hpos : 0 < (List.replicate (chunkLen89 c) 0).length := by
      dsimp only [chunkLen89]; split_ifs <;> simp
    have hmul_len := (mulChunk15_getD (fB c) (sp89At i) (List.replicate (chunkLen89 c) 0)
      (fun kw hkw => by rw [List.length_replicate]; exact (hLenB c hc kw.1 (hsp_lt kw hkw)).symm.le)
      0 hpos).2
    rw [List.length_replicate] at hmul_len
    exact heqv.1.symm.trans hmul_len
  refine ⟨?_, hLenT⟩
  intro x y
  set c := y.val / 15
  set u := y.val % 15
  have hc : c < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hu : u < chunkLen89 c := by
    dsimp only [chunkLen89, c, u]
    by_cases hc4 : y.val / 15 ≤ 4
    · simp only [Nat.ble_eq.mpr hc4, ↓reduceIte]; exact Nat.mod_lt _ (by decide)
    · have : Nat.ble (y.val / 15) 4 = false := Bool.eq_false_iff.mpr fun ht => hc4 (Nat.ble_eq.mp ht)
      simp only [this, Bool.false_eq_true, ↓reduceIte]; omega
  have hsp_lt : ∀ kw ∈ sp89At x.val, kw.1 < 89 := fun kw hkw => by
    rw [sp89At_eq x.val x.isLt] at hkw; exact syrSparseList_lt (by decide) kw hkw
  have hmul_get := mulChunk15_getD (fB c) (sp89At x.val) (List.replicate (chunkLen89 c) 0)
    (fun kw hkw => by rw [List.length_replicate]; exact (hLenB c hc kw.1 (hsp_lt kw hkw)).symm.le)
    u (by rw [List.length_replicate]; exact hu)
  have heqv := (eqVecNat_spec (hEq c hc x.val x.isLt)).2 u
  have hz : (List.replicate (chunkLen89 c) 0).getD u 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hu]
  have hft_eq : entryChunks89 fT x.val y.val =
      ((sp89At x.val).map fun kw => kw.2 * (fB c kw.1).getD u 0).sum := by
    dsimp only [entryChunks89]
    change (fT c x.val).getD u 0 = _
    rw [← heqv, hmul_get.1, hz, zero_add]
  have hsum_range :
      ((sp89At x.val).map fun kw => kw.2 * (fB c kw.1).getD u 0).sum =
        ∑ m ∈ Finset.range 89, sumSparseCol m (sp89At x.val) * (fB c m).getD u 0 :=
    (sumSparseCol_eq_sum (sp89At x.val) hsp_lt fun m => (fB c m).getD u 0).symm
  rw [Matrix.mul_apply]
  have hsum_zmod :
      ∑ k : ZMod 89, syrModMatR 89 3 11 (x.val : ZMod 89) k * B k (y.val : ZMod 89) =
        ∑ m : Fin 89, syrModMatR 89 3 11 (x.val : ZMod 89) (m.val : ZMod 89) *
          B (m.val : ZMod 89) (y.val : ZMod 89) :=
    (Fintype.sum_equiv (finEquivZMod 89) _ _ fun _ => rfl).symm
  rw [hsum_zmod]
  have hden0 : ((2 ^ 11 - 1 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hterm : ∀ m : Fin 89,
      syrModMatR 89 3 11 (x.val : ZMod 89) (m.val : ZMod 89) *
        B (m.val : ZMod 89) (y.val : ZMod 89) =
      ((sumSparseCol m.val (sp89At x.val) * (fB c m.val).getD u 0 : ℕ) : ℝ) /
        (((2 ^ 11 - 1 : ℕ) : ℝ) * DB) := by
    intro m
    have hsp := syrSparseList_sum (p := 89) (L := 11) (inv2 := 45) (by decide) (by decide)
      (by decide) hinv2 x.val m.val m.isLt
    rw [← sp89At_eq x.val x.isLt] at hsp
    have hA : syrModMatR 89 3 11 (x.val : ZMod 89) (m.val : ZMod 89) =
        ((sumSparseCol m.val (sp89At x.val) : ℕ) : ℝ) / ((2 ^ 11 - 1 : ℕ) : ℝ) := by
      rw [hsp, mul_div_cancel_right₀ _ hden0]
    have hBm := hB m y
    dsimp only [entryChunks89] at hBm
    change B (m.val : ZMod 89) (y.val : ZMod 89) = (((fB c m.val).getD u 0 : ℕ) : ℝ) / DB at hBm
    rw [hA, hBm, div_mul_div_comm]
    push_cast; rfl
  simp_rw [hterm, ← Finset.sum_div]
  rw [Fin.sum_univ_eq_sum_range (fun m => ((sumSparseCol m (sp89At x.val) * (fB c m).getD u 0 : ℕ) : ℝ))]
  have hcast_sum :
      (∑ m ∈ Finset.range 89, ((sumSparseCol m (sp89At x.val) * (fB c m).getD u 0 : ℕ) : ℝ)) =
        ((entryChunks89 fT x.val y.val : ℕ) : ℝ) := by
    exact_mod_cast (hsum_range.symm.trans hft_eq.symm)
  rw [hcast_sum]

private theorem p89_2_spec :
    MatMatchesChunks89 (syrModMatR 89 3 11 ^ 2) p89_2Chunk (((2 ^ 11 - 1 : ℕ) : ℝ) ^ 2) ∧
      (∀ c < 6, ∀ i < 89, (p89_2Chunk c i).length = chunkLen89 c) := by
  rw [pow_two, sq]
  exact p89_mul_chunks p89_matches1 (by norm_num) p89_1_len fun c hc i hi => by
    have hble : Nat.ble i 88 = true := Nat.ble_eq.mpr (by omega)
    interval_cases c
    · simpa [hble, chunkLen89] using blocks89_all _ p89_2_chk_c0_b0 p89_2_chk_c0_b16 p89_2_chk_c0_b32 p89_2_chk_c0_b48 p89_2_chk_c0_b64 p89_2_chk_c0_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_2_chk_c1_b0 p89_2_chk_c1_b16 p89_2_chk_c1_b32 p89_2_chk_c1_b48 p89_2_chk_c1_b64 p89_2_chk_c1_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_2_chk_c2_b0 p89_2_chk_c2_b16 p89_2_chk_c2_b32 p89_2_chk_c2_b48 p89_2_chk_c2_b64 p89_2_chk_c2_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_2_chk_c3_b0 p89_2_chk_c3_b16 p89_2_chk_c3_b32 p89_2_chk_c3_b48 p89_2_chk_c3_b64 p89_2_chk_c3_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_2_chk_c4_b0 p89_2_chk_c4_b16 p89_2_chk_c4_b32 p89_2_chk_c4_b48 p89_2_chk_c4_b64 p89_2_chk_c4_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_2_chk_c5_b0 p89_2_chk_c5_b16 p89_2_chk_c5_b32 p89_2_chk_c5_b48 p89_2_chk_c5_b64 p89_2_chk_c5_b80 i hi

private theorem p89_3_spec :
    MatMatchesChunks89 (syrModMatR 89 3 11 ^ 3) p89_3Chunk (((2 ^ 11 - 1 : ℕ) : ℝ) ^ 3) ∧
      (∀ c < 6, ∀ i < 89, (p89_3Chunk c i).length = chunkLen89 c) := by
  have hp89 := p89_2_spec
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one,
    show (((2 ^ 11 - 1 : ℕ) : ℝ) ^ (1 + 2)) =
      ((2 ^ 11 - 1 : ℕ) : ℝ) * (((2 ^ 11 - 1 : ℕ) : ℝ) ^ 2) by ring]
  exact p89_mul_chunks hp89.1 (by norm_num) hp89.2 fun c hc i hi => by
    have hble : Nat.ble i 88 = true := Nat.ble_eq.mpr (by omega)
    interval_cases c
    · simpa [hble, chunkLen89] using blocks89_all _ p89_3_chk_c0_b0 p89_3_chk_c0_b16 p89_3_chk_c0_b32 p89_3_chk_c0_b48 p89_3_chk_c0_b64 p89_3_chk_c0_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_3_chk_c1_b0 p89_3_chk_c1_b16 p89_3_chk_c1_b32 p89_3_chk_c1_b48 p89_3_chk_c1_b64 p89_3_chk_c1_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_3_chk_c2_b0 p89_3_chk_c2_b16 p89_3_chk_c2_b32 p89_3_chk_c2_b48 p89_3_chk_c2_b64 p89_3_chk_c2_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_3_chk_c3_b0 p89_3_chk_c3_b16 p89_3_chk_c3_b32 p89_3_chk_c3_b48 p89_3_chk_c3_b64 p89_3_chk_c3_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_3_chk_c4_b0 p89_3_chk_c4_b16 p89_3_chk_c4_b32 p89_3_chk_c4_b48 p89_3_chk_c4_b64 p89_3_chk_c4_b80 i hi
    · simpa [hble, chunkLen89] using blocks89_all _ p89_3_chk_c5_b0 p89_3_chk_c5_b16 p89_3_chk_c5_b32 p89_3_chk_c5_b48 p89_3_chk_c5_b64 p89_3_chk_c5_b80 i hi

private theorem trace_gramMat_p89_3 :
    (gramMat (syrModMatR 89 3 11 ^ 3)).trace =
      (306626964889444030209 : ℝ) / (((2 ^ 11 - 1 : ℕ) : ℝ) ^ 3) ^ 2 := by
  have hp89_3 := p89_3_spec
  have htrace : (gramMat (syrModMatR 89 3 11 ^ 3)).trace =
      ∑ x : Fin 89, ∑ y : Fin 89, ((syrModMatR 89 3 11 ^ 3) (x.val : ZMod 89) (y.val : ZMod 89)) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hx :
        (∑ y : ZMod 89, ∑ x : ZMod 89, (syrModMatR 89 3 11 ^ 3) x y * (syrModMatR 89 3 11 ^ 3) x y) =
          ∑ y : Fin 89, ∑ x : Fin 89, ((syrModMatR 89 3 11 ^ 3) (x.val : ZMod 89) (y.val : ZMod 89)) ^ 2 := by
      refine (Fintype.sum_equiv (finEquivZMod 89) _ _ fun y => ?_).symm
      exact Fintype.sum_equiv (finEquivZMod 89) _ _ fun x => by simp [finEquivZMod, sq]
    rw [hx, Finset.sum_comm]
  rw [htrace]
  have hnat_sq :
      (∑ x : Fin 89, ∑ y : Fin 89, ((entryChunks89 p89_3Chunk x.val y.val : ℕ) : ℝ) ^ 2) =
        (306626964889444030209 : ℝ) := by
    have hchunk_sum : ∀ c : Fin 6,
        (∑ x : Fin 89, ∑ u ∈ Finset.range (chunkLen89 c.val),
          ((p89_3Chunk c.val x.val).getD u 0) ^ 2) =
          treeSum 6 0 (fun i => sqRowNat (p89_3Chunk c.val i)) +
          treeSum 5 64 (fun i => if Nat.ble i 88 then sqRowNat (p89_3Chunk c.val i) else 0) := by
      intro c
      rw [treeSum_eq 6 0, treeSum_eq 5 64,
        show (2 ^ 6 : ℕ) = 64 by decide, show (2 ^ 5 : ℕ) = 32 by decide]
      have hsplit : Finset.range 89 = Finset.range 64 ∪ Finset.Ico 64 89 := by
        ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 64) (Finset.Ico 64 89) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      have hico_eq :
          ∑ i ∈ Finset.range 32, (if Nat.ble (64 + i) 88 then sqRowNat (p89_3Chunk c.val (64 + i)) else 0) =
            ∑ i ∈ Finset.Ico 64 89, sqRowNat (p89_3Chunk c.val i) := by
        have hpart : Finset.range 32 = Finset.range 25 ∪ Finset.Ico 25 32 := by
          ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj2 : Disjoint (Finset.range 25) (Finset.Ico 25 32) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [hpart, Finset.sum_union hdisj2]
        have hz : ∑ i ∈ Finset.Ico 25 32,
            (if Nat.ble (64 + i) 88 then sqRowNat (p89_3Chunk c.val (64 + i)) else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp only [Finset.mem_Ico] at hi
            have hb : Nat.ble (64 + i) 88 = false := Bool.eq_false_iff.mpr fun ht => by
              have := Nat.ble_eq.mp ht; omega
            simp [hb]
        rw [hz, add_zero]
        refine Finset.sum_bij (fun i _ => 64 + i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_range] at hi; exact Finset.mem_Ico.mpr (by omega)
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; simp only [Finset.mem_Ico] at hj; exact ⟨j - 64, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i hi
          simp only [Finset.mem_range] at hi
          simp only [Nat.ble_eq.mpr (by omega : 64 + i ≤ 88), ↓reduceIte]
      rw [hico_eq, show (∑ i ∈ Finset.range 64, sqRowNat (p89_3Chunk c.val (0 + i))) =
        ∑ i ∈ Finset.range 64, sqRowNat (p89_3Chunk c.val i) by simp, ← Finset.sum_union hdisj, ← hsplit]
      rw [Fin.sum_univ_eq_sum_range (fun i => ∑ u ∈ Finset.range (chunkLen89 c.val),
        ((p89_3Chunk c.val i).getD u 0) ^ 2)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi89 : i < 89 := Finset.mem_range.mp hi
      exact (sqRowNat_eq_sum (hp89_3.2 c.val c.isLt i hi89)).symm
    have hsplit_y : ∀ x : Fin 89,
        ∑ y : Fin 89, ((entryChunks89 p89_3Chunk x.val y.val : ℕ) ^ 2) =
          ∑ c : Fin 6, ∑ u ∈ Finset.range (chunkLen89 c.val),
            ((p89_3Chunk c.val x.val).getD u 0) ^ 2 := by
      intro x
      rw [Fin.sum_univ_eq_sum_range (fun y => (entryChunks89 p89_3Chunk x.val y) ^ 2), Fin.sum_univ_six]
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      have hc0 : chunkLen89 0 = 15 := rfl
      have hc1 : chunkLen89 1 = 15 := rfl
      have hc2 : chunkLen89 2 = 15 := rfl
      have hc3 : chunkLen89 3 = 15 := rfl
      have hc4 : chunkLen89 4 = 15 := rfl
      have hc5 : chunkLen89 5 = 14 := rfl
      change _ = (∑ u ∈ Finset.range (chunkLen89 0), (p89_3Chunk 0 x.val).getD u 0 ^ 2) +
          (∑ u ∈ Finset.range (chunkLen89 1), (p89_3Chunk 1 x.val).getD u 0 ^ 2) +
          (∑ u ∈ Finset.range (chunkLen89 2), (p89_3Chunk 2 x.val).getD u 0 ^ 2) +
          (∑ u ∈ Finset.range (chunkLen89 3), (p89_3Chunk 3 x.val).getD u 0 ^ 2) +
          (∑ u ∈ Finset.range (chunkLen89 4), (p89_3Chunk 4 x.val).getD u 0 ^ 2) +
          (∑ u ∈ Finset.range (chunkLen89 5), (p89_3Chunk 5 x.val).getD u 0 ^ 2)
      rw [hc0, hc1, hc2, hc3, hc4, hc5]
      have hrange89 : Finset.range 89 = Finset.range (((((15 + 15) + 15) + 15) + 15) + 14) := rfl
      rw [hrange89, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
        Finset.sum_range_add, Finset.sum_range_add]
      have hs : ∀ (c k len : ℕ) (hk : k = c * 15) (hlen : len ≤ 15),
          (∑ u ∈ Finset.range len, (entryChunks89 p89_3Chunk x.val (k + u)) ^ 2) =
            ∑ u ∈ Finset.range len, (p89_3Chunk c x.val).getD u 0 ^ 2 := by
        intro c k len hk hlen
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' : u < 15 := lt_of_lt_of_le (Finset.mem_range.mp hu) hlen
        dsimp only [entryChunks89]
        have hdiv : (k + u) / 15 = c := by omega
        have hmod : (k + u) % 15 = u := by omega
        rw [hdiv, hmod]
      have hs0 := hs 0 0 15 rfl le_rfl
      simp only [Nat.zero_add] at hs0
      rw [hs0, hs 1 15 15 rfl le_rfl, hs 2 (15 + 15) 15 rfl le_rfl,
        hs 3 (15 + 15 + 15) 15 rfl le_rfl, hs 4 (15 + 15 + 15 + 15) 15 rfl le_rfl,
        hs 5 (15 + 15 + 15 + 15 + 15) 14 rfl (by decide)]
    have hnat_tot : (∑ x : Fin 89, ∑ y : Fin 89, (entryChunks89 p89_3Chunk x.val y.val) ^ 2) = 306626964889444030209 := by
      simp_rw [hsplit_y]
      rw [Finset.sum_comm]
      simp_rw [hchunk_sum]
      rw [Fin.sum_univ_six]
      simp only [show ((0 : Fin 6) : ℕ) = 0 from rfl, show ((1 : Fin 6) : ℕ) = 1 from rfl,
        show ((2 : Fin 6) : ℕ) = 2 from rfl, show ((3 : Fin 6) : ℕ) = 3 from rfl,
        show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl]
      rw [p89_3_sq_c0, p89_3_sq_c1, p89_3_sq_c2, p89_3_sq_c3, p89_3_sq_c4, p89_3_sq_c5]
    exact_mod_cast hnat_tot
  have hcast : ∀ x y : Fin 89,
      ((syrModMatR 89 3 11 ^ 3) (x.val : ZMod 89) (y.val : ZMod 89)) ^ 2 =
        ((entryChunks89 p89_3Chunk x.val y.val : ℕ) : ℝ) ^ 2 / (((2 ^ 11 - 1 : ℕ) : ℝ) ^ 3) ^ 2 := by
    intro x y; rw [hp89_3.1 x y, div_pow]
  simp_rw [hcast, ← Finset.sum_div, hnat_sq]

/-- **Exact `k = 3` Coset-Breaking Contrast (`L = 11`: `p = 23` vs `p = 89`, `[GY1]`)**:
Both share `ord_p(2) = 11` and identical quadratic defect `F_2 = 2837160 / 4190209`, but
`(2 : ZMod 23)^8 = 3` (`3 ∈ ⟨2⟩` mod `23`) whereas `∀ r < 11, (2 : ZMod 89)^r ≠ 3`
(`3 ∉ ⟨2⟩` mod `89`), splitting the exact `ℚ` cubic Frobenius norms and defects:
1. `Tr(C_23^{3T} C_23^3) = 571506132234 / 763384846247`, `F_3(23) = 1413075734424 / 763384846247`.
2. `Tr(C_89^{3T} C_89^3) = 624934362880 / 197279229929`, `F_3(89) = 538280067816 / 197279229929`.
3. `F_3(23) - F_3(89) = -15406184143872 / 17557851463681 ≠ 0` (`k = 3` exact breaking step). -/
theorem syrCent_exact_k3_coset_breaking_23_89 :
    ((2 : ZMod 23) ^ 8 = 3 ∧ ∀ r : ℕ, r < 11 → (2 : ZMod 89) ^ r ≠ 3) ∧
    (gramMat (syrCenteredR 23 3 11 ^ 3)).trace = (571506132234 : ℝ) / 763384846247 ∧
    (gramMat (syrCenteredR 89 3 11 ^ 3)).trace = (624934362880 : ℝ) / 197279229929 ∧
    (let R : ℝ := ((2 : ℝ) ^ 11 + 1) / ((2 : ℝ) ^ 11 - 1)
     let F3_23 : ℝ := (23 - 1 : ℝ) * R ^ 3 - 27 * (gramMat (syrCenteredR 23 3 11 ^ 3)).trace
     let F3_89 : ℝ := (89 - 1 : ℝ) * R ^ 3 - 27 * (gramMat (syrCenteredR 89 3 11 ^ 3)).trace
     F3_23 = 1413075734424 / 763384846247 ∧
     F3_89 = 538280067816 / 197279229929 ∧
     F3_23 - F3_89 = -15406184143872 / 17557851463681 ∧
     F3_23 ≠ F3_89) := by
  have hcoset23 : (2 : ZMod 23) ^ 8 = 3 := by decide
  have hcoset89 : ∀ r : ℕ, r < 11 → (2 : ZMod 89) ^ r ≠ 3 := by
    intro r hr; interval_cases r <;> decide
  have hp89 : Fact (Nat.Prime 89) := ⟨by decide⟩
  have htr23 : (gramMat (syrCenteredR 23 3 11 ^ 3)).trace = (571506132234 : ℝ) / 763384846247 :=
    syrCent_exact_gram_traces_19_23_29.2.1.2.2.2.2.1
  have htr89 : (gramMat (syrCenteredR 89 3 11 ^ 3)).trace = (624934362880 : ℝ) / 197279229929 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 89) (L := 11) (k := 3) (by decide) (by decide) (by decide),
      trace_gramMat_p89_3]
    norm_num
  have hF23 : (23 - 1 : ℝ) * (((2 : ℝ) ^ 11 + 1) / ((2 : ℝ) ^ 11 - 1)) ^ 3 -
      27 * (gramMat (syrCenteredR 23 3 11 ^ 3)).trace = 1413075734424 / 763384846247 := by
    rw [htr23]; norm_num
  have hF89 : (89 - 1 : ℝ) * (((2 : ℝ) ^ 11 + 1) / ((2 : ℝ) ^ 11 - 1)) ^ 3 -
      27 * (gramMat (syrCenteredR 89 3 11 ^ 3)).trace = 538280067816 / 197279229929 := by
    rw [htr89]; norm_num
  have hdiff : ((1413075734424 : ℝ) / 763384846247) - ((538280067816 : ℝ) / 197279229929) =
      -15406184143872 / 17557851463681 := by norm_num
  refine ⟨⟨hcoset23, hcoset89⟩, htr23, htr89, hF23, hF89, ?_, ?_⟩
  · rw [hF23, hF89]; exact hdiff
  · intro heq
    have h0 : ((1413075734424 : ℝ) / 763384846247) - ((538280067816 : ℝ) / 197279229929) = 0 := by
      linarith
    rw [hdiff] at h0
    norm_num at h0

end CosetBreakingK3


/-!
## §3. First `k_min = 4` Prime Contraction (`ZMod 31` & `ZMod 37`, `[GT2]`)
-/

section FirstKMin4PrimeTier

private def modMatList (p L inv2 : ℕ) : List (List ℕ) :=
  (List.range p).map fun x => (List.range p).map fun y => syrEntryNat p L inv2 x y

private def dotListNat : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + dotListNat as bs
  | _, _ => 0

private def rowTotalSqNat : List ℕ → ℕ
  | [] => 0
  | a :: as => a * a + rowTotalSqNat as

private def colListNat (j : ℕ) (M : List (List ℕ)) : List ℕ :=
  M.map fun row => row.getD j 0

private def checkLenNat (p : ℕ) (M : List (List ℕ)) : Bool :=
  (M.length == p) && M.all (fun row => row.length == p)

private def checkTransNat (p : ℕ) (M MT : List (List ℕ)) : Bool :=
  (List.range p).all fun j => MT.getD j [] == colListNat j M

private def checkRowMulNat (p : ℕ) (rowA : List ℕ) (BT : List (List ℕ)) (rowC : List ℕ) : Bool :=
  rowC == (List.range p).map fun j => dotListNat rowA (BT.getD j [])

private def checkMatMulNat (p : ℕ) (A BT C : List (List ℕ)) : Bool :=
  (List.range p).all fun i => checkRowMulNat p (A.getD i []) BT (C.getD i [])

private def checkRowTotalsSqNat (p : ℕ) (A : List (List ℕ)) (rs : List ℕ) : Bool :=
  (List.range p).all fun i => rowTotalSqNat (A.getD i []) == rs.getD i 0

private def MatMatchesListNat {p : ℕ} [NeZero p] (A : Matrix (ZMod p) (ZMod p) ℝ)
    (M : List (List ℕ)) (D : ℝ) : Prop :=
  ∀ x y : Fin p, A (x.val : ZMod p) (y.val : ZMod p) = ((M.getD x.val []).getD y.val 0 : ℝ) / D

private theorem getD_map_nat' {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem getD_eq_of_lengthNat {p : ℕ} {l : List ℕ} (hl : l.length = p) {k : ℕ} (hk : k < p) :
    l.getD k 0 = l[k]'(hl ▸ hk) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hk)]

private theorem checkLenNat_spec {p : ℕ} {M : List (List ℕ)} (hM : checkLenNat p M = true) :
    M.length = p ∧ ∀ i : Fin p, (M.getD i.val []).length = p := by
  dsimp only [checkLenNat] at hM
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hM
  refine ⟨hM.1, fun i => ?_⟩
  have hi : i.val < M.length := hM.1 ▸ i.isLt
  have hmem := hM.2 (M[i.val]) (List.getElem_mem hi)
  simp only [beq_iff_eq] at hmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hmem

private theorem dotListNat_eq_sum {p : ℕ} {a b : List ℕ} (ha : a.length = p) (hb : b.length = p) :
    dotListNat a b = ∑ k : Fin p, a.getD k.val 0 * b.getD k.val 0 := by
  induction p generalizing a b with
  | zero =>
      have ha0 : a = [] := List.length_eq_zero_iff.mp ha
      have hb0 : b = [] := List.length_eq_zero_iff.mp hb
      subst ha0; subst hb0; simp [dotListNat]
  | succ p ih =>
      cases a with
      | nil => simp at ha
      | cons a₀ as =>
          cases b with
          | nil => simp at hb
          | cons b₀ bs =>
              simp only [List.length_cons, Nat.succ.injEq] at ha hb
              rw [Fin.sum_univ_succ]
              dsimp only [dotListNat]
              have htail := ih ha hb
              simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ] at htail ⊢
              rw [htail]

private theorem rowTotalSqNat_eq_sum {p : ℕ} {a : List ℕ} (ha : a.length = p) :
    rowTotalSqNat a = ∑ k : Fin p, (a.getD k.val 0) ^ 2 := by
  induction p generalizing a with
  | zero =>
      have ha0 : a = [] := List.length_eq_zero_iff.mp ha
      subst ha0; simp [rowTotalSqNat]
  | succ p ih =>
      cases a with
      | nil => simp at ha
      | cons a₀ as =>
          simp only [List.length_cons, Nat.succ.injEq] at ha
          rw [Fin.sum_univ_succ]
          dsimp only [rowTotalSqNat]
          have htail := ih ha
          simp only [List.getD_cons_zero, Fin.val_zero, Fin.val_succ, List.getD_cons_succ] at htail ⊢
          rw [sq, htail]

private theorem modMatList_matches {p L inv2 : ℕ} [Fact p.Prime] (_hp_gt : 1 < p) (hL : 1 ≤ L)
    (h2L : 1 < 2 ^ L) (hinv2 : (2 * inv2) % p = 1) :
    MatMatchesListNat (syrModMatR p 3 L) (modMatList p L inv2) ((2 ^ L - 1 : ℕ) : ℝ) := by
  have hinv_z : (2 : ZMod p)⁻¹ = (inv2 : ZMod p) := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : ((2 * inv2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (2 * inv2) p, hinv2]
    simpa using hmul
  intro x y
  unfold modMatList syrEntryNat
  rw [getD_map_nat' _ p x.val _ x.isLt, getD_map_nat' _ p y.val _ y.isLt]
  have hy_mod : y.val % p = y.val := Nat.mod_eq_of_lt y.isLt
  have hsum := syrEntryLoop_eq (p := p) inv2 hinv_z (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1)
    (3 * x.val + 1) y.val L (by push_cast; rfl) hL
  rw [hy_mod] at hsum
  have hden0 : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by
    have hsub : 0 < 2 ^ L - 1 := Nat.sub_pos_of_lt h2L
    exact Nat.cast_ne_zero.mpr hsub.ne'
  dsimp only [syrModMatR, Matrix.of_apply]
  have hterm :
      (∑ v ∈ Finset.Icc 1 L,
        if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
          ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) else 0) =
      (∑ v ∈ Finset.Icc 1 L,
        if (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1) * (2 : ZMod p)⁻¹ ^ v = (y.val : ZMod p) then
          ((2 ^ (L - v) : ℕ) : ℝ) else 0) / ((2 ^ L - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  rw [hterm, ← hsum]

private theorem matMulNat_matches_of_check {p : ℕ} [NeZero p]
    {A B : Matrix (ZMod p) (ZMod p) ℝ} {LA LB LBT LC : List (List ℕ)} {DA DB : ℝ}
    (hA : MatMatchesListNat A LA DA) (hB : MatMatchesListNat B LB DB)
    (hLenA : checkLenNat p LA = true) (hLenB : checkLenNat p LB = true)
    (hT : checkTransNat p LB LBT = true) (hMul : checkMatMulNat p LA LBT LC = true) :
    MatMatchesListNat (A * B) LC (DA * DB) := by
  have ⟨_, hLenA_row⟩ := checkLenNat_spec hLenA
  have ⟨_, hLenB_row⟩ := checkLenNat_spec hLenB
  dsimp only [checkTransNat] at hT
  rw [List.all_eq_true] at hT
  have hBT_eq : ∀ j : Fin p, LBT.getD j.val [] = colListNat j.val LB := fun j => by
    have hj := hT j.val (List.mem_range.mpr j.isLt)
    simpa [beq_iff_eq] using hj
  dsimp only [checkMatMulNat] at hMul
  rw [List.all_eq_true] at hMul
  intro x y
  have hrow := hMul x.val (List.mem_range.mpr x.isLt)
  dsimp only [checkRowMulNat] at hrow
  simp only [beq_iff_eq] at hrow
  have hy : (LC.getD x.val []).getD y.val 0 = dotListNat (LA.getD x.val []) (LBT.getD y.val []) := by
    rw [hrow, getD_map_nat' _ p y.val _ y.isLt]
  have hBT_len : (LBT.getD y.val []).length = p := by
    rw [hBT_eq y]; unfold colListNat; rw [List.length_map]; exact (checkLenNat_spec hLenB).1
  have hBT_entry : ∀ k : Fin p, (LBT.getD y.val []).getD k.val 0 = (LB.getD k.val []).getD y.val 0 := by
    intro k; rw [hBT_eq y]; unfold colListNat
    have hk_len : k.val < LB.length := (checkLenNat_spec hLenB).1 ▸ k.isLt
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk_len]
  have hdot : (LC.getD x.val []).getD y.val 0 =
      ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 := by
    rw [hy, dotListNat_eq_sum (hLenA_row x) hBT_len]
    refine Finset.sum_congr rfl fun k _ => by rw [hBT_entry k]
  rw [Matrix.mul_apply]
  have hsum_zmod :
      ∑ k : ZMod p, A (x.val : ZMod p) k * B k (y.val : ZMod p) =
        ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * B (k.val : ZMod p) (y.val : ZMod p) :=
    (Fintype.sum_equiv (finEquivZMod p) _ _ fun _ => rfl).symm
  rw [hsum_zmod]
  simp_rw [hA x _, hB _ y, div_mul_div_comm, ← Finset.sum_div]
  rw [hdot]; push_cast; rfl

private theorem trace_gramMat_of_matMatchesListNat {p : ℕ} [NeZero p]
    {A : Matrix (ZMod p) (ZMod p) ℝ} {LA : List (List ℕ)} {rs : List ℕ} {tot : ℕ} {D : ℝ}
    (hA : MatMatchesListNat A LA D) (hLen : checkLenNat p LA = true)
    (hRS : checkRowTotalsSqNat p LA rs = true) (hrs_len : rs.length = p)
    (hTot : rs.foldl (· + ·) 0 = tot) :
    (gramMat A).trace = (tot : ℝ) / D ^ 2 := by
  have ⟨_, hLen_row⟩ := checkLenNat_spec hLen
  dsimp only [checkRowTotalsSqNat] at hRS
  rw [List.all_eq_true] at hRS
  have htrace : (gramMat A).trace = ∑ x : Fin p, ∑ y : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hx :
        (∑ y : ZMod p, ∑ x : ZMod p, A x y * A x y) =
          ∑ y : Fin p, ∑ x : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
      refine (Fintype.sum_equiv (finEquivZMod p) _ _ fun y => ?_).symm
      exact Fintype.sum_equiv (finEquivZMod p) _ _ fun x => by simp [finEquivZMod, sq]
    rw [hx, Finset.sum_comm]
  rw [htrace]
  have hsq : ∀ x : Fin p,
      ∑ y : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 = (rs.getD x.val 0 : ℝ) / D ^ 2 := by
    intro x
    simp_rw [hA x _, div_pow, ← Finset.sum_div]
    have hx := hRS x.val (List.mem_range.mpr x.isLt)
    simp only [beq_iff_eq] at hx
    rw [← hx, rowTotalSqNat_eq_sum (hLen_row x)]
    push_cast; rfl
  simp_rw [hsq, ← Finset.sum_div]
  have hsum_rs : (∑ x : Fin p, rs.getD x.val 0) = tot := by
    rw [← hTot, ← List.sum_eq_foldl]
    have hcongr : (∑ x : Fin p, rs.getD x.val 0) = ∑ x : Fin rs.length, rs[x.val] :=
      Fintype.sum_equiv (finCongr hrs_len.symm) _ _ fun x => getD_eq_of_lengthNat hrs_len x.isLt
    rw [hcongr, Fin.sum_univ_getElem]
  congr 1; exact_mod_cast hsum_rs

private theorem syrOrder_31_chk : checkSyrOrder 31 5 = true := rfl
private theorem syrOrder_37_chk : checkSyrOrder 37 36 = true := rfl

/-- Exact multiplicative orders `ord_p(2)` on the first `k_min = 4` primes:
`syrOrder 31 = 5` and `syrOrder 37 = 36`. -/
theorem syrOrder_31_37 : syrOrder 31 = 5 ∧ syrOrder 37 = 36 :=
  ⟨syrOrder_eq_of_check (by decide) (by decide) syrOrder_31_chk,
   syrOrder_eq_of_check (by decide) (by decide) syrOrder_37_chk⟩

private def p31_1Lit : List (List ℕ) := [[0, 1, 2, 0, 4, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8, 16, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 8, 0, 0, 4, 0, 0], [0, 0, 0, 0, 0, 16, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 16, 0, 0, 0, 2, 0, 0, 0, 0], [0, 2, 4, 0, 8, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 16, 0, 0, 8, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 2, 0, 0, 0, 0, 0, 0, 0, 8, 1, 0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 16, 0, 0], [0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0], [31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 8, 0, 0, 0, 0, 0, 0, 0, 2, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 8, 0, 0, 16, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 8, 0, 4, 2], [0, 0, 0, 0, 0, 2, 0, 0, 0, 16, 4, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 16, 0, 0, 0, 0], [0, 0, 0, 4, 0, 0, 8, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 16, 8], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 4, 0, 2, 1], [0, 16, 1, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 8, 2, 0, 0, 0, 0, 0, 0, 0, 16, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 8, 0, 16, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 16, 2, 0, 0, 0, 8, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0], [0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 8, 0, 0, 0, 2, 16, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 16, 0, 8, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 16, 0, 0, 0, 0, 0, 0, 0, 2, 8, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 0, 1, 16]]
private def p31_1TLit : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 8, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 4, 0, 0, 0, 0, 0, 0, 0], [2, 16, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 16, 0, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], [4, 1, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 16, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 8, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 16, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 2, 0, 4, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0], [8, 2, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 16, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 4, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 16, 0, 0, 0], [0, 0, 0, 0, 8, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 1, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 16, 0], [0, 0, 2, 0, 0, 0, 4, 0, 8, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 16, 0, 0, 0, 0, 0, 0, 0, 2, 0, 8], [16, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 8, 0, 4, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 4, 0, 0, 0], [0, 0, 16, 0, 0, 0, 1, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 8, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 4, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 2, 0], [0, 0, 0, 0, 16, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 2, 8, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 4, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0], [0, 0, 8, 0, 0, 0, 16, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 16, 0, 2], [0, 0, 4, 0, 0, 0, 8, 0, 16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 16, 2, 0, 0, 0, 0, 0, 0, 0, 8, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 8, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 16]]
private def p31_2Lit : List (List ℕ) := [[0, 8, 16, 0, 1, 32, 0, 34, 2, 256, 64, 32, 0, 4, 68, 0, 4, 0, 16, 48, 128, 16, 64, 0, 0, 24, 8, 0, 136, 0, 0], [0, 64, 128, 0, 8, 8, 0, 24, 16, 64, 16, 8, 0, 1, 48, 0, 32, 0, 4, 260, 32, 4, 16, 0, 0, 130, 2, 0, 96, 0, 0], [0, 0, 0, 16, 0, 0, 32, 128, 0, 0, 0, 16, 2, 2, 8, 72, 0, 8, 0, 64, 0, 8, 1, 36, 4, 32, 4, 80, 16, 288, 144], [31, 32, 64, 32, 128, 0, 64, 32, 256, 0, 0, 0, 128, 0, 64, 32, 16, 16, 0, 16, 0, 0, 0, 16, 8, 8, 0, 8, 4, 4, 2], [0, 64, 4, 12, 8, 20, 24, 0, 16, 129, 40, 0, 48, 0, 0, 0, 32, 130, 258, 0, 80, 0, 0, 0, 96, 0, 0, 0, 0, 0, 0], [0, 16, 32, 0, 2, 2, 0, 68, 4, 16, 4, 64, 0, 8, 136, 0, 8, 0, 1, 96, 8, 32, 128, 0, 0, 48, 16, 0, 272, 0, 0], [0, 0, 0, 32, 0, 0, 64, 256, 0, 0, 0, 32, 4, 4, 16, 20, 0, 16, 0, 128, 0, 16, 2, 10, 8, 64, 8, 129, 32, 80, 40], [0, 128, 8, 24, 16, 9, 48, 0, 32, 10, 18, 0, 96, 0, 0, 0, 64, 260, 20, 0, 36, 0, 0, 0, 192, 0, 0, 0, 0, 0, 0], [0, 0, 0, 64, 0, 0, 128, 16, 0, 0, 0, 64, 8, 8, 1, 40, 0, 32, 0, 8, 0, 32, 4, 20, 16, 4, 16, 258, 2, 160, 80], [0, 0, 0, 128, 0, 0, 256, 32, 0, 0, 0, 128, 16, 16, 2, 18, 0, 64, 0, 16, 0, 64, 8, 9, 32, 8, 32, 20, 4, 72, 36], [0, 31, 62, 0, 124, 0, 0, 0, 248, 0, 0, 0, 0, 0, 0, 0, 496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 64, 0, 16, 4, 4, 0, 4, 1, 40, 8, 160, 8, 0, 0, 32, 8, 2, 2, 144, 80, 0, 16, 32, 320, 0, 16, 0, 0], [0, 0, 0, 32, 0, 256, 2, 2, 0, 64, 16, 20, 4, 80, 4, 0, 0, 16, 128, 1, 32, 72, 40, 0, 8, 16, 160, 0, 8, 0, 0], [248, 8, 16, 8, 32, 0, 16, 8, 64, 0, 0, 0, 32, 0, 16, 256, 4, 4, 0, 4, 0, 0, 0, 128, 2, 2, 0, 64, 1, 32, 16], [0, 0, 0, 16, 0, 128, 1, 32, 0, 32, 8, 10, 2, 40, 64, 0, 0, 8, 64, 16, 16, 36, 20, 0, 4, 256, 80, 0, 128, 0, 0], [0, 64, 128, 0, 256, 64, 0, 0, 16, 16, 128, 16, 0, 64, 0, 17, 32, 0, 32, 0, 8, 8, 32, 24, 0, 0, 4, 12, 0, 6, 34], [124, 4, 8, 4, 16, 0, 8, 128, 32, 0, 0, 0, 16, 0, 256, 128, 2, 2, 0, 64, 0, 0, 0, 64, 1, 32, 0, 32, 16, 16, 8], [0, 16, 1, 34, 2, 36, 68, 0, 4, 40, 72, 0, 136, 0, 0, 0, 8, 48, 80, 0, 144, 0, 0, 0, 272, 0, 0, 0, 0, 0, 0], [0, 0, 0, 256, 0, 64, 16, 16, 0, 16, 4, 5, 32, 20, 32, 0, 0, 128, 32, 8, 8, 18, 10, 0, 64, 128, 40, 0, 64, 0, 0], [0, 8, 16, 0, 32, 8, 0, 0, 2, 2, 16, 64, 0, 256, 0, 68, 4, 0, 4, 0, 1, 32, 128, 96, 0, 0, 16, 48, 0, 24, 136], [0, 32, 64, 0, 128, 32, 0, 0, 8, 8, 64, 8, 0, 32, 0, 24, 16, 0, 16, 0, 4, 4, 16, 260, 0, 0, 2, 130, 0, 65, 48], [0, 128, 256, 0, 16, 16, 0, 17, 32, 128, 32, 16, 0, 2, 34, 0, 64, 0, 8, 24, 64, 8, 32, 0, 0, 12, 4, 0, 68, 0, 0], [62, 2, 4, 64, 8, 0, 128, 64, 16, 0, 0, 0, 256, 0, 128, 64, 1, 32, 0, 32, 0, 0, 0, 32, 16, 16, 0, 16, 8, 8, 4], [0, 32, 64, 0, 4, 4, 0, 12, 8, 32, 8, 128, 0, 16, 24, 0, 16, 0, 2, 130, 16, 64, 256, 0, 0, 65, 32, 0, 48, 0, 0], [0, 256, 16, 17, 32, 18, 34, 0, 64, 20, 36, 0, 68, 0, 0, 0, 128, 24, 40, 0, 72, 0, 0, 0, 136, 0, 0, 0, 0, 0, 0], [0, 0, 0, 8, 0, 0, 16, 64, 0, 0, 0, 256, 1, 32, 4, 36, 0, 4, 0, 32, 0, 128, 16, 18, 2, 16, 64, 40, 8, 144, 72], [0, 0, 0, 128, 0, 32, 8, 8, 0, 8, 2, 18, 16, 72, 16, 0, 0, 64, 16, 4, 4, 257, 36, 0, 32, 64, 144, 0, 32, 0, 0], [496, 16, 32, 16, 64, 0, 32, 16, 128, 0, 0, 0, 64, 0, 32, 16, 8, 8, 0, 8, 0, 0, 0, 8, 4, 4, 0, 4, 2, 2, 1], [0, 4, 8, 0, 16, 128, 0, 0, 1, 32, 256, 32, 0, 128, 0, 34, 2, 0, 64, 0, 16, 16, 64, 48, 0, 0, 8, 24, 0, 12, 68], [0, 32, 2, 6, 4, 72, 12, 0, 8, 80, 144, 0, 24, 0, 0, 0, 16, 65, 160, 0, 288, 0, 0, 0, 48, 0, 0, 0, 0, 0, 0], [0, 16, 32, 0, 64, 16, 0, 0, 4, 4, 32, 4, 0, 16, 0, 136, 8, 0, 8, 0, 2, 2, 8, 192, 0, 0, 1, 96, 0, 48, 272]]
private def p31_2TLit : List (List ℕ) := [[0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 248, 0, 0, 124, 0, 0, 0, 0, 0, 62, 0, 0, 0, 0, 496, 0, 0, 0], [8, 64, 0, 32, 64, 16, 0, 128, 0, 0, 31, 0, 0, 8, 0, 64, 4, 16, 0, 8, 32, 128, 2, 32, 256, 0, 0, 16, 4, 32, 16], [16, 128, 0, 64, 4, 32, 0, 8, 0, 0, 62, 0, 0, 16, 0, 128, 8, 1, 0, 16, 64, 256, 4, 64, 16, 0, 0, 32, 8, 2, 32], [0, 0, 16, 32, 12, 0, 32, 24, 64, 128, 0, 64, 32, 8, 16, 0, 4, 34, 256, 0, 0, 0, 64, 0, 17, 8, 128, 16, 0, 6, 0], [1, 8, 0, 128, 8, 2, 0, 16, 0, 0, 124, 0, 0, 32, 0, 256, 16, 2, 0, 32, 128, 16, 8, 4, 32, 0, 0, 64, 16, 4, 64], [32, 8, 0, 0, 20, 2, 0, 9, 0, 0, 0, 16, 256, 0, 128, 64, 0, 36, 64, 8, 32, 16, 0, 4, 18, 0, 32, 0, 128, 72, 16], [0, 0, 32, 64, 24, 0, 64, 48, 128, 256, 0, 4, 2, 16, 1, 0, 8, 68, 16, 0, 0, 0, 128, 0, 34, 16, 8, 32, 0, 12, 0], [34, 24, 128, 32, 0, 68, 256, 0, 16, 32, 0, 4, 2, 8, 32, 0, 128, 0, 16, 0, 0, 17, 64, 12, 0, 64, 8, 16, 0, 0, 0], [2, 16, 0, 256, 16, 4, 0, 32, 0, 0, 248, 0, 0, 64, 0, 16, 32, 4, 0, 2, 8, 32, 16, 8, 64, 0, 0, 128, 1, 8, 4], [256, 64, 0, 0, 129, 16, 0, 10, 0, 0, 0, 4, 64, 0, 32, 16, 0, 40, 16, 2, 8, 128, 0, 32, 20, 0, 8, 0, 32, 80, 4], [64, 16, 0, 0, 40, 4, 0, 18, 0, 0, 0, 1, 16, 0, 8, 128, 0, 72, 4, 16, 64, 32, 0, 8, 36, 0, 2, 0, 256, 144, 32], [32, 8, 16, 0, 0, 64, 32, 0, 64, 128, 0, 40, 20, 0, 10, 16, 0, 0, 5, 64, 8, 16, 0, 128, 0, 256, 18, 0, 32, 0, 4], [0, 0, 2, 128, 48, 0, 4, 96, 8, 16, 0, 8, 4, 32, 2, 0, 16, 136, 32, 0, 0, 0, 256, 0, 68, 1, 16, 64, 0, 24, 0], [4, 1, 2, 0, 0, 8, 4, 0, 8, 16, 0, 160, 80, 0, 40, 64, 0, 0, 20, 256, 32, 2, 0, 16, 0, 32, 72, 0, 128, 0, 16], [68, 48, 8, 64, 0, 136, 16, 0, 1, 2, 0, 8, 4, 16, 64, 0, 256, 0, 32, 0, 0, 34, 128, 24, 0, 4, 16, 32, 0, 0, 0], [0, 0, 72, 32, 0, 0, 20, 0, 40, 18, 0, 0, 0, 256, 0, 17, 128, 0, 0, 68, 24, 0, 64, 0, 0, 36, 0, 16, 34, 0, 136], [4, 32, 0, 16, 32, 8, 0, 64, 0, 0, 496, 0, 0, 4, 0, 32, 2, 8, 0, 4, 16, 64, 1, 16, 128, 0, 0, 8, 2, 16, 8], [0, 0, 8, 16, 130, 0, 16, 260, 32, 64, 0, 32, 16, 4, 8, 0, 2, 48, 128, 0, 0, 0, 32, 0, 24, 4, 64, 8, 0, 65, 0], [16, 4, 0, 0, 258, 1, 0, 20, 0, 0, 0, 8, 128, 0, 64, 32, 0, 80, 32, 4, 16, 8, 0, 2, 40, 0, 16, 0, 64, 160, 8], [48, 260, 64, 16, 0, 96, 128, 0, 8, 16, 0, 2, 1, 4, 16, 0, 64, 0, 8, 0, 0, 24, 32, 130, 0, 32, 4, 8, 0, 0, 0], [128, 32, 0, 0, 80, 8, 0, 36, 0, 0, 0, 2, 32, 0, 16, 8, 0, 144, 8, 1, 4, 64, 0, 16, 72, 0, 4, 0, 16, 288, 2], [16, 4, 8, 0, 0, 32, 16, 0, 32, 64, 0, 144, 72, 0, 36, 8, 0, 0, 18, 32, 4, 8, 0, 64, 0, 128, 257, 0, 16, 0, 2], [64, 16, 1, 0, 0, 128, 2, 0, 4, 8, 0, 80, 40, 0, 20, 32, 0, 0, 10, 128, 16, 32, 0, 256, 0, 16, 36, 0, 64, 0, 8], [0, 0, 36, 16, 0, 0, 10, 0, 20, 9, 0, 0, 0, 128, 0, 24, 64, 0, 0, 96, 260, 0, 32, 0, 0, 18, 0, 8, 48, 0, 192], [0, 0, 4, 8, 96, 0, 8, 192, 16, 32, 0, 16, 8, 2, 4, 0, 1, 272, 64, 0, 0, 0, 16, 0, 136, 2, 32, 4, 0, 48, 0], [24, 130, 32, 8, 0, 48, 64, 0, 4, 8, 0, 32, 16, 2, 256, 0, 32, 0, 128, 0, 0, 12, 16, 65, 0, 16, 64, 4, 0, 0, 0], [8, 2, 4, 0, 0, 16, 8, 0, 16, 32, 0, 320, 160, 0, 80, 4, 0, 0, 40, 16, 2, 4, 0, 32, 0, 64, 144, 0, 8, 0, 1], [0, 0, 80, 8, 0, 0, 129, 0, 258, 20, 0, 0, 0, 64, 0, 12, 32, 0, 0, 48, 130, 0, 16, 0, 0, 40, 0, 4, 24, 0, 96], [136, 96, 16, 4, 0, 272, 32, 0, 2, 4, 0, 16, 8, 1, 128, 0, 16, 0, 64, 0, 0, 68, 8, 48, 0, 8, 32, 2, 0, 0, 0], [0, 0, 288, 4, 0, 0, 80, 0, 160, 72, 0, 0, 0, 32, 0, 6, 16, 0, 0, 24, 65, 0, 8, 0, 0, 144, 0, 2, 12, 0, 48], [0, 0, 144, 2, 0, 0, 40, 0, 80, 36, 0, 0, 0, 16, 0, 34, 8, 0, 0, 136, 48, 0, 4, 0, 0, 72, 0, 1, 68, 0, 272]]
private def p31_3Lit : List (List ℕ) := [[1984, 384, 272, 656, 296, 88, 1312, 2456, 592, 580, 176, 552, 516, 69, 4168, 2512, 192, 824, 1036, 1476, 352, 276, 50, 1256, 536, 738, 138, 2736, 400, 2112, 1056], [496, 592, 1060, 412, 136, 84, 824, 2784, 272, 641, 168, 448, 160, 56, 1538, 1744, 296, 330, 290, 3376, 336, 224, 152, 872, 196, 1688, 112, 1924, 1092, 4992, 2496], [0, 272, 296, 120, 592, 905, 178, 576, 68, 234, 1314, 3220, 108, 4944, 160, 1512, 136, 308, 468, 288, 148, 1672, 2472, 1872, 216, 640, 960, 1184, 320, 1584, 3024], [0, 351, 702, 2560, 412, 608, 1152, 1344, 328, 400, 224, 1592, 320, 416, 2440, 120, 656, 1280, 304, 1664, 200, 920, 2192, 556, 640, 1824, 708, 340, 4880, 418, 240], [1240, 552, 1104, 1800, 224, 256, 2112, 1148, 448, 560, 140, 420, 4224, 1432, 2296, 1280, 276, 900, 128, 636, 280, 1698, 840, 640, 450, 690, 2864, 320, 593, 160, 80], [124, 644, 296, 1188, 96, 176, 2376, 944, 192, 1160, 352, 1104, 536, 138, 400, 1056, 322, 1586, 2072, 968, 704, 552, 100, 528, 1041, 484, 276, 4480, 304, 3728, 1864], [0, 296, 96, 240, 192, 1562, 356, 1152, 74, 406, 2132, 4456, 216, 1952, 320, 916, 148, 616, 812, 576, 265, 2352, 976, 768, 432, 1280, 1424, 880, 640, 2424, 1832], [558, 1042, 2084, 1616, 200, 512, 256, 312, 400, 1120, 280, 840, 512, 2864, 624, 576, 521, 808, 256, 280, 560, 3396, 1680, 288, 404, 884, 5728, 144, 938, 72, 36], [0, 592, 192, 232, 384, 3124, 216, 320, 148, 812, 4264, 976, 401, 2912, 516, 716, 296, 1108, 1624, 160, 530, 736, 1456, 978, 802, 2064, 864, 520, 1032, 384, 1432], [0, 1060, 136, 464, 272, 2280, 432, 640, 265, 632, 592, 960, 802, 1856, 1032, 378, 530, 2216, 1264, 320, 564, 976, 928, 468, 1604, 4128, 1480, 296, 2064, 396, 756], [0, 248, 496, 0, 31, 992, 0, 1054, 62, 7936, 1984, 992, 0, 124, 2108, 0, 124, 0, 496, 1488, 3968, 496, 1984, 0, 0, 744, 248, 0, 4216, 0, 0], [31, 2336, 208, 904, 416, 1744, 1560, 552, 832, 1056, 1504, 144, 2872, 328, 112, 72, 1168, 1072, 2112, 276, 3008, 320, 164, 36, 5496, 200, 656, 266, 100, 164, 82], [496, 1664, 1096, 948, 2192, 872, 1772, 772, 4384, 528, 752, 72, 3420, 164, 1048, 532, 832, 784, 1056, 386, 1504, 160, 82, 266, 2872, 224, 328, 257, 112, 144, 72], [0, 824, 1648, 640, 3048, 648, 288, 336, 2128, 224, 1048, 522, 80, 600, 610, 402, 4256, 320, 324, 416, 112, 292, 796, 4169, 160, 456, 208, 2100, 1220, 1112, 804], [248, 832, 548, 970, 1096, 436, 1878, 4354, 2192, 264, 376, 532, 1772, 144, 772, 576, 416, 640, 528, 2177, 752, 328, 72, 288, 1560, 1104, 288, 2128, 552, 1312, 656], [3968, 864, 1480, 152, 976, 448, 304, 320, 1208, 856, 896, 2072, 608, 352, 640, 417, 432, 324, 720, 2144, 1420, 1036, 4144, 472, 224, 1072, 518, 236, 784, 118, 586], [0, 412, 824, 2304, 1524, 324, 4112, 664, 1064, 112, 524, 2245, 288, 548, 336, 480, 2128, 1152, 162, 456, 56, 1138, 522, 2224, 576, 352, 600, 1360, 672, 1672, 960], [2232, 200, 400, 2496, 304, 560, 776, 473, 608, 264, 66, 384, 1552, 1474, 946, 2304, 100, 1248, 280, 252, 132, 4408, 768, 1152, 624, 1180, 2948, 576, 652, 288, 144], [124, 416, 274, 981, 548, 4186, 970, 2208, 1096, 1124, 436, 576, 948, 1312, 448, 288, 208, 568, 2248, 1104, 872, 1280, 656, 144, 904, 800, 2624, 1064, 400, 656, 328], [496, 976, 960, 112, 1672, 1544, 224, 40, 368, 1440, 3088, 352, 448, 416, 80, 1172, 488, 1048, 2756, 268, 4688, 176, 704, 1640, 772, 134, 88, 820, 98, 410, 2313], [1984, 1424, 2724, 76, 4456, 1216, 152, 160, 852, 676, 2432, 1284, 304, 1168, 320, 472, 712, 162, 856, 1072, 834, 642, 2568, 608, 112, 536, 321, 304, 392, 152, 820], [992, 1184, 2120, 328, 272, 168, 656, 1600, 544, 1282, 336, 400, 258, 50, 2828, 1256, 592, 412, 580, 4768, 672, 200, 273, 628, 268, 2384, 100, 1368, 1688, 1056, 528], [0, 206, 412, 5120, 762, 1154, 2304, 580, 532, 304, 324, 1200, 640, 584, 664, 240, 1064, 2560, 577, 352, 152, 848, 416, 1112, 1280, 2160, 920, 680, 1328, 836, 480], [248, 1288, 592, 392, 192, 352, 784, 1392, 384, 2320, 704, 224, 824, 28, 769, 872, 644, 2180, 4144, 1688, 1408, 112, 76, 436, 1586, 844, 56, 962, 546, 2496, 1248], [1116, 2084, 4168, 1248, 400, 528, 388, 500, 800, 2116, 529, 440, 776, 768, 1000, 1152, 1042, 624, 264, 498, 1058, 2328, 880, 576, 312, 776, 1536, 288, 1380, 144, 72], [0, 2120, 272, 432, 544, 592, 833, 288, 530, 272, 936, 1610, 1542, 2472, 80, 756, 1060, 4184, 544, 144, 632, 836, 1236, 936, 3084, 320, 480, 592, 160, 792, 1512], [62, 4176, 385, 754, 770, 2372, 1012, 1104, 1540, 872, 776, 288, 1528, 656, 224, 144, 2088, 656, 1744, 552, 1552, 640, 328, 72, 2560, 400, 1312, 532, 200, 328, 164], [0, 656, 1312, 1280, 2128, 304, 576, 672, 4008, 200, 112, 796, 160, 208, 1220, 60, 8016, 640, 152, 832, 100, 460, 1096, 278, 320, 912, 354, 170, 2440, 209, 120], [7936, 736, 976, 304, 1828, 772, 608, 268, 2168, 720, 1544, 176, 1216, 208, 536, 834, 368, 648, 1378, 258, 2344, 88, 352, 944, 448, 129, 44, 472, 80, 236, 1172], [4464, 400, 800, 1024, 608, 128, 1304, 698, 1216, 280, 70, 210, 2608, 716, 1396, 4608, 200, 512, 64, 380, 140, 849, 420, 2304, 256, 376, 1432, 1152, 312, 576, 288], [992, 960, 1858, 38, 3220, 856, 76, 80, 488, 400, 1712, 704, 152, 832, 160, 2344, 480, 81, 552, 536, 448, 352, 1408, 3280, 56, 268, 176, 1640, 196, 820, 4626]]
private def p31_4Lit : List (List ℕ) := [[5456, 14672, 20788, 46572, 29672, 33094, 77148, 21712, 20408, 11637, 45852, 52296, 25088, 47736, 20546, 23296, 38088, 31842, 17322, 15072, 6888, 34456, 28456, 50584, 18060, 27872, 30000, 31492, 23112, 38624, 35680], [5208, 12472, 18000, 16696, 17648, 22952, 28432, 35932, 8264, 11504, 33132, 66456, 9186, 89000, 19536, 42776, 13924, 15292, 13832, 34396, 6620, 36266, 46608, 48420, 9382, 29970, 23248, 41136, 19201, 72896, 75136], [40734, 38226, 24620, 10020, 40808, 33912, 16692, 13036, 23584, 29744, 64104, 21120, 28424, 30416, 6232, 29864, 19113, 54920, 55272, 11106, 91504, 13908, 24384, 38368, 42340, 8312, 11728, 24144, 5210, 16536, 55140], [6944, 20968, 13416, 28864, 15951, 48848, 47808, 36702, 14666, 39368, 18336, 29672, 19976, 22588, 16860, 21656, 10484, 39108, 58400, 29232, 26132, 24756, 17680, 12688, 30528, 32472, 32218, 81984, 21320, 66784, 37112], [4340, 35896, 19154, 92612, 21196, 38480, 54280, 22640, 22552, 20408, 21160, 23050, 37384, 14080, 23890, 10130, 37168, 52816, 32260, 28432, 32400, 18500, 10512, 24905, 70800, 46952, 23200, 21644, 30420, 20680, 11580], [10912, 16572, 16032, 21720, 12100, 56144, 26824, 22840, 7832, 19802, 75460, 34997, 41248, 78484, 30676, 31712, 10208, 27972, 29622, 16008, 12040, 33634, 40730, 32224, 18264, 44832, 41400, 20824, 25392, 25416, 41600], [66092, 46196, 19480, 16568, 29784, 19960, 26440, 24832, 35760, 14848, 32480, 31328, 42960, 47936, 9984, 23396, 23098, 77352, 25108, 13904, 37680, 22360, 26944, 25896, 60748, 12470, 20728, 22868, 7382, 20362, 38577], [8680, 65406, 25536, 26504, 18770, 41186, 37136, 27300, 28612, 31392, 32276, 8900, 54928, 10056, 27196, 12820, 41352, 26272, 46633, 45952, 60088, 10712, 8128, 15338, 101920, 26944, 17880, 22208, 19672, 15444, 8280], [132184, 26672, 30528, 19744, 42704, 21568, 27057, 40736, 55090, 21264, 35944, 12746, 38118, 19240, 17488, 23356, 13336, 25000, 33352, 23344, 55768, 18804, 15572, 22776, 25892, 15020, 26576, 27384, 9804, 16172, 30282], [18352, 30528, 30800, 30064, 28740, 19204, 35266, 73164, 42972, 20208, 24024, 20036, 38540, 32032, 18360, 20858, 15264, 29912, 23986, 38690, 38872, 34880, 20232, 16288, 37896, 26041, 51788, 40136, 17128, 25028, 24232], [61504, 11904, 8432, 20336, 9176, 2728, 40672, 76136, 18352, 17980, 5456, 17112, 15996, 2139, 129208, 77872, 5952, 25544, 32116, 45756, 10912, 8556, 1550, 38936, 16616, 22878, 4278, 84816, 12400, 65472, 32736], [46624, 27471, 45022, 56752, 17628, 20404, 24472, 18304, 34140, 24476, 12784, 20456, 45472, 34704, 30408, 50160, 14216, 30608, 12744, 12376, 17322, 95416, 23800, 26196, 25472, 30368, 64324, 14648, 28080, 11602, 7072], [23312, 19176, 33392, 68056, 15200, 19626, 30092, 29984, 22154, 18438, 9864, 34904, 27696, 23800, 53024, 26940, 17276, 35144, 11084, 31980, 11761, 61968, 45876, 21716, 22656, 43456, 43136, 12594, 89680, 12280, 7256], [32488, 29236, 49420, 8394, 73296, 38748, 14308, 19824, 17353, 81824, 57656, 35008, 9706, 24712, 25512, 12730, 14618, 12288, 31712, 35456, 50212, 19984, 59600, 12596, 9368, 22192, 14952, 25208, 44080, 19052, 21988], [11656, 14176, 18184, 37748, 10576, 34024, 20564, 32848, 12224, 15512, 37978, 86520, 17196, 42156, 31472, 27668, 10932, 27120, 18128, 24918, 9988, 67440, 38066, 22762, 18024, 41568, 43640, 19937, 54760, 43712, 32024], [27776, 30240, 28364, 20836, 29944, 10736, 22824, 30920, 45256, 41496, 16760, 14272, 25808, 6992, 28608, 37969, 76624, 42534, 69600, 38400, 26204, 10608, 18624, 25448, 29296, 23912, 10326, 24876, 30680, 45670, 31918], [16244, 31048, 26818, 11389, 40864, 54714, 13850, 19832, 12784, 50708, 38004, 32384, 17284, 41124, 28752, 12224, 15524, 40492, 35448, 22688, 33848, 25120, 44184, 13552, 29546, 75080, 30416, 17192, 54032, 15664, 22712], [2046, 80088, 23528, 39800, 40856, 51408, 31488, 25376, 46000, 20354, 25440, 14272, 33650, 18338, 14172, 7880, 74640, 25852, 37608, 18888, 33024, 16808, 13881, 39652, 58620, 21472, 27748, 29932, 20160, 18872, 11668], [13516, 32880, 26080, 33568, 39264, 30528, 37748, 28390, 74064, 15940, 30645, 44376, 61608, 23620, 31980, 22080, 18362, 25712, 25432, 18442, 28306, 36200, 20304, 15504, 53528, 24256, 26904, 13952, 29116, 24088, 17128], [95728, 20768, 36080, 19360, 41904, 11696, 24832, 16544, 32968, 15944, 19920, 18524, 47184, 19784, 28934, 95952, 18072, 15136, 16760, 23152, 14420, 21228, 35808, 66142, 8932, 15048, 26858, 34590, 13228, 21449, 46576], [75392, 28512, 37122, 12774, 30100, 12312, 16124, 20420, 41352, 34016, 22268, 39252, 22328, 8952, 24224, 25448, 45008, 26289, 45960, 52432, 35112, 21362, 73544, 20040, 18120, 28572, 13192, 16096, 27492, 24664, 25042], [10416, 16512, 26824, 29672, 16944, 17849, 51346, 54008, 14420, 15754, 25530, 33092, 15024, 24736, 34112, 38680, 23632, 21036, 13156, 59864, 8652, 20700, 16584, 38808, 12068, 40100, 16736, 45568, 28482, 96688, 56528], [10044, 21972, 17656, 20900, 28926, 92240, 21960, 44140, 23380, 42776, 25760, 25120, 23336, 40898, 21320, 10576, 10986, 29050, 52568, 28456, 30440, 32400, 32260, 9008, 28785, 49940, 55880, 25088, 33216, 18000, 16440], [21824, 14792, 26112, 36248, 12296, 15444, 46952, 35760, 11076, 14432, 18736, 39738, 70065, 66696, 45356, 41228, 11240, 21596, 8900, 27056, 7650, 44452, 36324, 34130, 11666, 25680, 56016, 25528, 18792, 38928, 38808], [16399, 58396, 44624, 24984, 24644, 28308, 25912, 37488, 31432, 30048, 17928, 13336, 20824, 9944, 50920, 23408, 46496, 19312, 27794, 83348, 26928, 11504, 11172, 29560, 33464, 47688, 15424, 36170, 36244, 25804, 14018], [29016, 35264, 44612, 30058, 23504, 24892, 12314, 11354, 17992, 32232, 36392, 23580, 22148, 59600, 12788, 23860, 17632, 39984, 31604, 9893, 54432, 59592, 38232, 23648, 27432, 17858, 94648, 14304, 17144, 9384, 28128], [24056, 48742, 77644, 36128, 25832, 23448, 24888, 21945, 49432, 40768, 23522, 29008, 42832, 23714, 31490, 28896, 25332, 22528, 16808, 16940, 30552, 54184, 23792, 16680, 31600, 24156, 37260, 11440, 35948, 14276, 9680], [3472, 14328, 14396, 14432, 8456, 39800, 23904, 34688, 8294, 142692, 39920, 30212, 9988, 13216, 41104, 10828, 7164, 19554, 36888, 37680, 74570, 20066, 39592, 6344, 15264, 27768, 19953, 40992, 76008, 33392, 18556], [47864, 20552, 38376, 29520, 53936, 10560, 21344, 18688, 78608, 11072, 11696, 21600, 26072, 13116, 33377, 48906, 133284, 17488, 10736, 24472, 8760, 17744, 34892, 37380, 9426, 21660, 18916, 19930, 44434, 13964, 25148], [2170, 30720, 35121, 56226, 57842, 29284, 31604, 16528, 44260, 13676, 26824, 19616, 19932, 16340, 21400, 11296, 84552, 31368, 21152, 20664, 17936, 13776, 17594, 77072, 37880, 30544, 14824, 43372, 34120, 27576, 18252], [53072, 29136, 47360, 6976, 64960, 19424, 9240, 11450, 28240, 23208, 37670, 30538, 13520, 17372, 14592, 49056, 29944, 14400, 31536, 34524, 24500, 16137, 58596, 60860, 9928, 18440, 9324, 33468, 16784, 25042, 84224]]
private def p31_rs3 : List ℕ := [57232789, 68063693, 68013597, 59268745, 54459405, 60680237, 56260877, 70682573, 56792589, 50385757, 115559289, 71754553, 61036365, 65224093, 52339997, 56805485, 52560469, 58426909, 50415765, 62005549, 57132845, 58367885, 57753341, 52666861, 48977613, 54649373, 53234781, 101486653, 89999789, 67224957, 65333213]
private def p31_rs4 : List ℕ := [34395921257, 41879520897, 38867142769, 36129705997, 37667187329, 36348751625, 35496113489, 40161726577, 42113948353, 31946094177, 55000710229, 37904182701, 37996440065, 38445934113, 36719873953, 34637102993, 34494972457, 37226602929, 33129765193, 41514110257, 35136206465, 38347994945, 35970396129, 35821675985, 35069815997, 37399010297, 33453551761, 50184827617, 46051390289, 37813624881, 38499094897]
private theorem p31_mod : modMatList 31 5 16 = p31_1Lit := rfl
private theorem p31_len1 : checkLenNat 31 p31_1Lit = true := rfl
private theorem p31_len2 : checkLenNat 31 p31_2Lit = true := rfl
private theorem p31_len3 : checkLenNat 31 p31_3Lit = true := rfl
private theorem p31_len4 : checkLenNat 31 p31_4Lit = true := rfl
private theorem p31_trans1 : checkTransNat 31 p31_1Lit p31_1TLit = true := rfl
private theorem p31_trans2 : checkTransNat 31 p31_2Lit p31_2TLit = true := rfl
private theorem p31_mul12 : checkMatMulNat 31 p31_1Lit p31_1TLit p31_2Lit = true := rfl
private theorem p31_mul13 : checkMatMulNat 31 p31_1Lit p31_2TLit p31_3Lit = true := rfl
private theorem p31_mul24 : checkMatMulNat 31 p31_2Lit p31_2TLit p31_4Lit = true := rfl
private theorem p31_rs3_chk : checkRowTotalsSqNat 31 p31_3Lit p31_rs3 = true := rfl
private theorem p31_rs4_chk : checkRowTotalsSqNat 31 p31_4Lit p31_rs4 = true := rfl
private theorem p31_rs3_len : p31_rs3.length = 31 := rfl
private theorem p31_rs4_len : p31_rs4.length = 31 := rfl
private theorem p31_tot3 : p31_rs3.foldl (· + ·) 0 = 1954796047 := rfl
private theorem p31_tot4 : p31_rs4.foldl (· + ·) 0 = 1185823396623 := rfl
private def p37_1Lit : List (List ℕ) := [[0, 1, 2, 67108864, 4, 8388608, 134217728, 4294967296, 8, 65536, 16777216, 1073741824, 268435456, 2048, 8589934592, 8192, 16, 128, 131072, 34359738368, 33554432, 4194304, 2147483648, 32768, 536870912, 1024, 4096, 64, 17179869184, 2097152, 16384, 512, 32, 1048576, 256, 524288, 262144], [0, 17179869184, 34359738368, 16777216, 1, 2097152, 33554432, 1073741824, 2, 16384, 4194304, 268435456, 67108864, 512, 2147483648, 2048, 4, 32, 32768, 8589934592, 8388608, 1048576, 536870912, 8192, 134217728, 256, 1024, 16, 4294967296, 524288, 4096, 128, 8, 262144, 64, 131072, 65536], [0, 16, 32, 1073741824, 64, 134217728, 2147483648, 1, 128, 1048576, 268435456, 17179869184, 4294967296, 32768, 2, 131072, 256, 2048, 2097152, 8, 536870912, 67108864, 34359738368, 524288, 8589934592, 16384, 65536, 1024, 4, 33554432, 262144, 8192, 512, 16777216, 4096, 8388608, 4194304], [0, 4096, 8192, 4, 16384, 34359738368, 8, 256, 32768, 268435456, 1, 64, 16, 8388608, 512, 33554432, 65536, 524288, 536870912, 2048, 2, 17179869184, 128, 134217728, 32, 4194304, 16777216, 262144, 1024, 8589934592, 67108864, 2097152, 131072, 4294967296, 1048576, 2147483648, 1073741824], [0, 33554432, 67108864, 32768, 134217728, 4096, 65536, 2097152, 268435456, 32, 8192, 524288, 131072, 1, 4194304, 4, 536870912, 4294967296, 64, 16777216, 16384, 2048, 1048576, 16, 262144, 34359738368, 2, 2147483648, 8388608, 1024, 8, 17179869184, 1073741824, 512, 8589934592, 256, 128], [0, 4294967296, 8589934592, 4194304, 17179869184, 524288, 8388608, 268435456, 34359738368, 4096, 1048576, 67108864, 16777216, 128, 536870912, 512, 1, 8, 8192, 2147483648, 2097152, 262144, 134217728, 2048, 33554432, 64, 256, 4, 1073741824, 131072, 1024, 32, 2, 65536, 16, 32768, 16384], [0, 2, 4, 134217728, 8, 16777216, 268435456, 8589934592, 16, 131072, 33554432, 2147483648, 536870912, 4096, 17179869184, 16384, 32, 256, 262144, 1, 67108864, 8388608, 4294967296, 65536, 1073741824, 2048, 8192, 128, 34359738368, 4194304, 32768, 1024, 64, 2097152, 512, 1048576, 524288], [0, 32, 64, 2147483648, 128, 268435456, 4294967296, 2, 256, 2097152, 536870912, 34359738368, 8589934592, 65536, 4, 262144, 512, 4096, 4194304, 16, 1073741824, 134217728, 1, 1048576, 17179869184, 32768, 131072, 2048, 8, 67108864, 524288, 16384, 1024, 33554432, 8192, 16777216, 8388608], [0, 67108864, 134217728, 65536, 268435456, 8192, 131072, 4194304, 536870912, 64, 16384, 1048576, 262144, 2, 8388608, 8, 1073741824, 8589934592, 128, 33554432, 32768, 4096, 2097152, 32, 524288, 1, 4, 4294967296, 16777216, 2048, 16, 34359738368, 2147483648, 1024, 17179869184, 512, 256], [0, 4, 8, 268435456, 16, 33554432, 536870912, 17179869184, 32, 262144, 67108864, 4294967296, 1073741824, 8192, 34359738368, 32768, 64, 512, 524288, 2, 134217728, 16777216, 8589934592, 131072, 2147483648, 4096, 16384, 256, 1, 8388608, 65536, 2048, 128, 4194304, 1024, 2097152, 1048576], [0, 134217728, 268435456, 131072, 536870912, 16384, 262144, 8388608, 1073741824, 128, 32768, 2097152, 524288, 4, 16777216, 16, 2147483648, 17179869184, 256, 67108864, 65536, 8192, 4194304, 64, 1048576, 2, 8, 8589934592, 33554432, 4096, 32, 1, 4294967296, 2048, 34359738368, 1024, 512], [0, 268435456, 536870912, 262144, 1073741824, 32768, 524288, 16777216, 2147483648, 256, 65536, 4194304, 1048576, 8, 33554432, 32, 4294967296, 34359738368, 512, 134217728, 131072, 16384, 8388608, 128, 2097152, 4, 16, 17179869184, 67108864, 8192, 64, 2, 8589934592, 4096, 1, 2048, 1024], [68719476735, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1024, 2048, 1, 4096, 8589934592, 2, 64, 8192, 67108864, 17179869184, 16, 4, 2097152, 128, 8388608, 16384, 131072, 134217728, 512, 34359738368, 4294967296, 32, 33554432, 8, 1048576, 4194304, 65536, 256, 2147483648, 16777216, 524288, 32768, 1073741824, 262144, 536870912, 268435456], [0, 512, 1024, 34359738368, 2048, 4294967296, 1, 32, 4096, 33554432, 8589934592, 8, 2, 1048576, 64, 4194304, 8192, 65536, 67108864, 256, 17179869184, 2147483648, 16, 16777216, 4, 524288, 2097152, 32768, 128, 1073741824, 8388608, 262144, 16384, 536870912, 131072, 268435456, 134217728], [0, 1048576, 2097152, 1024, 4194304, 128, 2048, 65536, 8388608, 1, 256, 16384, 4096, 2147483648, 131072, 8589934592, 16777216, 134217728, 2, 524288, 512, 64, 32768, 34359738368, 8192, 1073741824, 4294967296, 67108864, 262144, 32, 17179869184, 536870912, 33554432, 16, 268435456, 8, 4], [0, 256, 512, 17179869184, 1024, 2147483648, 34359738368, 16, 2048, 16777216, 4294967296, 4, 1, 524288, 32, 2097152, 4096, 32768, 33554432, 128, 8589934592, 1073741824, 8, 8388608, 2, 262144, 1048576, 16384, 64, 536870912, 4194304, 131072, 8192, 268435456, 65536, 134217728, 67108864], [0, 8388608, 16777216, 8192, 33554432, 1024, 16384, 524288, 67108864, 8, 2048, 131072, 32768, 17179869184, 1048576, 1, 134217728, 1073741824, 16, 4194304, 4096, 512, 262144, 4, 65536, 8589934592, 34359738368, 536870912, 2097152, 256, 2, 4294967296, 268435456, 128, 2147483648, 64, 32], [0, 524288, 1048576, 512, 2097152, 64, 1024, 32768, 4194304, 34359738368, 128, 8192, 2048, 1073741824, 65536, 4294967296, 8388608, 67108864, 1, 262144, 256, 32, 16384, 17179869184, 4096, 536870912, 2147483648, 33554432, 131072, 16, 8589934592, 268435456, 16777216, 8, 134217728, 4, 2], [0, 16384, 32768, 16, 65536, 2, 32, 1024, 131072, 1073741824, 4, 256, 64, 33554432, 2048, 134217728, 262144, 2097152, 2147483648, 8192, 8, 1, 512, 536870912, 128, 16777216, 67108864, 1048576, 4096, 34359738368, 268435456, 8388608, 524288, 17179869184, 4194304, 8589934592, 4294967296], [0, 128, 256, 8589934592, 512, 1073741824, 17179869184, 8, 1024, 8388608, 2147483648, 2, 34359738368, 262144, 16, 1048576, 2048, 16384, 16777216, 64, 4294967296, 536870912, 4, 4194304, 1, 131072, 524288, 8192, 32, 268435456, 2097152, 65536, 4096, 134217728, 32768, 67108864, 33554432], [0, 1073741824, 2147483648, 1048576, 4294967296, 131072, 2097152, 67108864, 8589934592, 1024, 262144, 16777216, 4194304, 32, 134217728, 128, 17179869184, 2, 2048, 536870912, 524288, 65536, 33554432, 512, 8388608, 16, 64, 1, 268435456, 32768, 256, 8, 34359738368, 16384, 4, 8192, 4096], [0, 4194304, 8388608, 4096, 16777216, 512, 8192, 262144, 33554432, 4, 1024, 65536, 16384, 8589934592, 524288, 34359738368, 67108864, 536870912, 8, 2097152, 2048, 256, 131072, 2, 32768, 4294967296, 17179869184, 268435456, 1048576, 128, 1, 2147483648, 134217728, 64, 1073741824, 32, 16], [0, 65536, 131072, 64, 262144, 8, 128, 4096, 524288, 4294967296, 16, 1024, 256, 134217728, 8192, 536870912, 1048576, 8388608, 8589934592, 32768, 32, 4, 2048, 2147483648, 512, 67108864, 268435456, 4194304, 16384, 2, 1073741824, 33554432, 2097152, 1, 16777216, 34359738368, 17179869184], [0, 262144, 524288, 256, 1048576, 32, 512, 16384, 2097152, 17179869184, 64, 4096, 1024, 536870912, 32768, 2147483648, 4194304, 33554432, 34359738368, 131072, 128, 16, 8192, 8589934592, 2048, 268435456, 1073741824, 16777216, 65536, 8, 4294967296, 134217728, 8388608, 4, 67108864, 2, 1], [0, 34359738368, 1, 33554432, 2, 4194304, 67108864, 2147483648, 4, 32768, 8388608, 536870912, 134217728, 1024, 4294967296, 4096, 8, 64, 65536, 17179869184, 16777216, 2097152, 1073741824, 16384, 268435456, 512, 2048, 32, 8589934592, 1048576, 8192, 256, 16, 524288, 128, 262144, 131072], [0, 8192, 16384, 8, 32768, 1, 16, 512, 65536, 536870912, 2, 128, 32, 16777216, 1024, 67108864, 131072, 1048576, 1073741824, 4096, 4, 34359738368, 256, 268435456, 64, 8388608, 33554432, 524288, 2048, 17179869184, 134217728, 4194304, 262144, 8589934592, 2097152, 4294967296, 2147483648], [0, 8589934592, 17179869184, 8388608, 34359738368, 1048576, 16777216, 536870912, 1, 8192, 2097152, 134217728, 33554432, 256, 1073741824, 1024, 2, 16, 16384, 4294967296, 4194304, 524288, 268435456, 4096, 67108864, 128, 512, 8, 2147483648, 262144, 2048, 64, 4, 131072, 32, 65536, 32768], [0, 64, 128, 4294967296, 256, 536870912, 8589934592, 4, 512, 4194304, 1073741824, 1, 17179869184, 131072, 8, 524288, 1024, 8192, 8388608, 32, 2147483648, 268435456, 2, 2097152, 34359738368, 65536, 262144, 4096, 16, 134217728, 1048576, 32768, 2048, 67108864, 16384, 33554432, 16777216], [0, 8, 16, 536870912, 32, 67108864, 1073741824, 34359738368, 64, 524288, 134217728, 8589934592, 2147483648, 16384, 1, 65536, 128, 1024, 1048576, 4, 268435456, 33554432, 17179869184, 262144, 4294967296, 8192, 32768, 512, 2, 16777216, 131072, 4096, 256, 8388608, 2048, 4194304, 2097152], [0, 536870912, 1073741824, 524288, 2147483648, 65536, 1048576, 33554432, 4294967296, 512, 131072, 8388608, 2097152, 16, 67108864, 64, 8589934592, 1, 1024, 268435456, 262144, 32768, 16777216, 256, 4194304, 8, 32, 34359738368, 134217728, 16384, 128, 4, 17179869184, 8192, 2, 4096, 2048], [0, 2048, 4096, 2, 8192, 17179869184, 4, 128, 16384, 134217728, 34359738368, 32, 8, 4194304, 256, 16777216, 32768, 262144, 268435456, 1024, 1, 8589934592, 64, 67108864, 16, 2097152, 8388608, 131072, 512, 4294967296, 33554432, 1048576, 65536, 2147483648, 524288, 1073741824, 536870912], [0, 2097152, 4194304, 2048, 8388608, 256, 4096, 131072, 16777216, 2, 512, 32768, 8192, 4294967296, 262144, 17179869184, 33554432, 268435456, 4, 1048576, 1024, 128, 65536, 1, 16384, 2147483648, 8589934592, 134217728, 524288, 64, 34359738368, 1073741824, 67108864, 32, 536870912, 16, 8], [0, 16777216, 33554432, 16384, 67108864, 2048, 32768, 1048576, 134217728, 16, 4096, 262144, 65536, 34359738368, 2097152, 2, 268435456, 2147483648, 32, 8388608, 8192, 1024, 524288, 8, 131072, 17179869184, 1, 1073741824, 4194304, 512, 4, 8589934592, 536870912, 256, 4294967296, 128, 64], [0, 32768, 65536, 32, 131072, 4, 64, 2048, 262144, 2147483648, 8, 512, 128, 67108864, 4096, 268435456, 524288, 4194304, 4294967296, 16384, 16, 2, 1024, 1073741824, 256, 33554432, 134217728, 2097152, 8192, 1, 536870912, 16777216, 1048576, 34359738368, 8388608, 17179869184, 8589934592], [0, 2147483648, 4294967296, 2097152, 8589934592, 262144, 4194304, 134217728, 17179869184, 2048, 524288, 33554432, 8388608, 64, 268435456, 256, 34359738368, 4, 4096, 1073741824, 1048576, 131072, 67108864, 1024, 16777216, 32, 128, 2, 536870912, 65536, 512, 16, 1, 32768, 8, 16384, 8192], [0, 131072, 262144, 128, 524288, 16, 256, 8192, 1048576, 8589934592, 32, 2048, 512, 268435456, 16384, 1073741824, 2097152, 16777216, 17179869184, 65536, 64, 8, 4096, 4294967296, 1024, 134217728, 536870912, 8388608, 32768, 4, 2147483648, 67108864, 4194304, 2, 33554432, 1, 34359738368]]
private def p37_1TLit : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 68719476735, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 17179869184, 16, 4096, 33554432, 4294967296, 2, 32, 67108864, 4, 134217728, 268435456, 0, 1024, 512, 1048576, 256, 8388608, 524288, 16384, 128, 1073741824, 4194304, 65536, 262144, 34359738368, 8192, 8589934592, 64, 8, 536870912, 2048, 2097152, 16777216, 32768, 2147483648, 131072], [2, 34359738368, 32, 8192, 67108864, 8589934592, 4, 64, 134217728, 8, 268435456, 536870912, 0, 2048, 1024, 2097152, 512, 16777216, 1048576, 32768, 256, 2147483648, 8388608, 131072, 524288, 1, 16384, 17179869184, 128, 16, 1073741824, 4096, 4194304, 33554432, 65536, 4294967296, 262144], [67108864, 16777216, 1073741824, 4, 32768, 4194304, 134217728, 2147483648, 65536, 268435456, 131072, 262144, 0, 1, 34359738368, 1024, 17179869184, 8192, 512, 16, 8589934592, 1048576, 4096, 64, 256, 33554432, 8, 8388608, 4294967296, 536870912, 524288, 2, 2048, 16384, 32, 2097152, 128], [4, 1, 64, 16384, 134217728, 17179869184, 8, 128, 268435456, 16, 536870912, 1073741824, 0, 4096, 2048, 4194304, 1024, 33554432, 2097152, 65536, 512, 4294967296, 16777216, 262144, 1048576, 2, 32768, 34359738368, 256, 32, 2147483648, 8192, 8388608, 67108864, 131072, 8589934592, 524288], [8388608, 2097152, 134217728, 34359738368, 4096, 524288, 16777216, 268435456, 8192, 33554432, 16384, 32768, 0, 8589934592, 4294967296, 128, 2147483648, 1024, 64, 2, 1073741824, 131072, 512, 8, 32, 4194304, 1, 1048576, 536870912, 67108864, 65536, 17179869184, 256, 2048, 4, 262144, 16], [134217728, 33554432, 2147483648, 8, 65536, 8388608, 268435456, 4294967296, 131072, 536870912, 262144, 524288, 0, 2, 1, 2048, 34359738368, 16384, 1024, 32, 17179869184, 2097152, 8192, 128, 512, 67108864, 16, 16777216, 8589934592, 1073741824, 1048576, 4, 4096, 32768, 64, 4194304, 256], [4294967296, 1073741824, 1, 256, 2097152, 268435456, 8589934592, 2, 4194304, 17179869184, 8388608, 16777216, 0, 64, 32, 65536, 16, 524288, 32768, 1024, 8, 67108864, 262144, 4096, 16384, 2147483648, 512, 536870912, 4, 34359738368, 33554432, 128, 131072, 1048576, 2048, 134217728, 8192], [8, 2, 128, 32768, 268435456, 34359738368, 16, 256, 536870912, 32, 1073741824, 2147483648, 0, 8192, 4096, 8388608, 2048, 67108864, 4194304, 131072, 1024, 8589934592, 33554432, 524288, 2097152, 4, 65536, 1, 512, 64, 4294967296, 16384, 16777216, 134217728, 262144, 17179869184, 1048576], [65536, 16384, 1048576, 268435456, 32, 4096, 131072, 2097152, 64, 262144, 128, 256, 0, 67108864, 33554432, 1, 16777216, 8, 34359738368, 1073741824, 8388608, 1024, 4, 4294967296, 17179869184, 32768, 536870912, 8192, 4194304, 524288, 512, 134217728, 2, 16, 2147483648, 2048, 8589934592], [16777216, 4194304, 268435456, 1, 8192, 1048576, 33554432, 536870912, 16384, 67108864, 32768, 65536, 0, 17179869184, 8589934592, 256, 4294967296, 2048, 128, 4, 2147483648, 262144, 1024, 16, 64, 8388608, 2, 2097152, 1073741824, 134217728, 131072, 34359738368, 512, 4096, 8, 524288, 32], [1073741824, 268435456, 17179869184, 64, 524288, 67108864, 2147483648, 34359738368, 1048576, 4294967296, 2097152, 4194304, 0, 16, 8, 16384, 4, 131072, 8192, 256, 2, 16777216, 65536, 1024, 4096, 536870912, 128, 134217728, 1, 8589934592, 8388608, 32, 32768, 262144, 512, 33554432, 2048], [268435456, 67108864, 4294967296, 16, 131072, 16777216, 536870912, 8589934592, 262144, 1073741824, 524288, 1048576, 0, 4, 2, 4096, 1, 32768, 2048, 64, 34359738368, 4194304, 16384, 256, 1024, 134217728, 32, 33554432, 17179869184, 2147483648, 2097152, 8, 8192, 65536, 128, 8388608, 512], [2048, 512, 32768, 8388608, 1, 128, 4096, 65536, 2, 8192, 4, 8, 0, 2097152, 1048576, 2147483648, 524288, 17179869184, 1073741824, 33554432, 262144, 32, 8589934592, 134217728, 536870912, 1024, 16777216, 256, 131072, 16384, 16, 4194304, 4294967296, 34359738368, 67108864, 64, 268435456], [8589934592, 2147483648, 2, 512, 4194304, 536870912, 17179869184, 4, 8388608, 34359738368, 16777216, 33554432, 0, 128, 64, 131072, 32, 1048576, 65536, 2048, 16, 134217728, 524288, 8192, 32768, 4294967296, 1024, 1073741824, 8, 1, 67108864, 256, 262144, 2097152, 4096, 268435456, 16384], [8192, 2048, 131072, 33554432, 4, 512, 16384, 262144, 8, 32768, 16, 32, 0, 8388608, 4194304, 8589934592, 2097152, 1, 4294967296, 134217728, 1048576, 128, 34359738368, 536870912, 2147483648, 4096, 67108864, 1024, 524288, 65536, 64, 16777216, 17179869184, 2, 268435456, 256, 1073741824], [16, 4, 256, 65536, 536870912, 1, 32, 512, 1073741824, 64, 2147483648, 4294967296, 0, 16384, 8192, 16777216, 4096, 134217728, 8388608, 262144, 2048, 17179869184, 67108864, 1048576, 4194304, 8, 131072, 2, 1024, 128, 8589934592, 32768, 33554432, 268435456, 524288, 34359738368, 2097152], [128, 32, 2048, 524288, 4294967296, 8, 256, 4096, 8589934592, 512, 17179869184, 34359738368, 0, 131072, 65536, 134217728, 32768, 1073741824, 67108864, 2097152, 16384, 2, 536870912, 8388608, 33554432, 64, 1048576, 16, 8192, 1024, 1, 262144, 268435456, 2147483648, 4194304, 4, 16777216], [131072, 32768, 2097152, 536870912, 64, 8192, 262144, 4194304, 128, 524288, 256, 512, 0, 134217728, 67108864, 2, 33554432, 16, 1, 2147483648, 16777216, 2048, 8, 8589934592, 34359738368, 65536, 1073741824, 16384, 8388608, 1048576, 1024, 268435456, 4, 32, 4294967296, 4096, 17179869184], [34359738368, 8589934592, 8, 2048, 16777216, 2147483648, 1, 16, 33554432, 2, 67108864, 134217728, 0, 512, 256, 524288, 128, 4194304, 262144, 8192, 64, 536870912, 2097152, 32768, 131072, 17179869184, 4096, 4294967296, 32, 4, 268435456, 1024, 1048576, 8388608, 16384, 1073741824, 65536], [33554432, 8388608, 536870912, 2, 16384, 2097152, 67108864, 1073741824, 32768, 134217728, 65536, 131072, 0, 34359738368, 17179869184, 512, 8589934592, 4096, 256, 8, 4294967296, 524288, 2048, 32, 128, 16777216, 4, 4194304, 2147483648, 268435456, 262144, 1, 1024, 8192, 16, 1048576, 64], [4194304, 1048576, 67108864, 17179869184, 2048, 262144, 8388608, 134217728, 4096, 16777216, 8192, 16384, 0, 4294967296, 2147483648, 64, 1073741824, 512, 32, 1, 536870912, 65536, 256, 4, 16, 2097152, 34359738368, 524288, 268435456, 33554432, 32768, 8589934592, 128, 1024, 2, 131072, 8], [2147483648, 536870912, 34359738368, 128, 1048576, 134217728, 4294967296, 1, 2097152, 8589934592, 4194304, 8388608, 0, 32, 16, 32768, 8, 262144, 16384, 512, 4, 33554432, 131072, 2048, 8192, 1073741824, 256, 268435456, 2, 17179869184, 16777216, 64, 65536, 524288, 1024, 67108864, 4096], [32768, 8192, 524288, 134217728, 16, 2048, 65536, 1048576, 32, 131072, 64, 128, 0, 33554432, 16777216, 34359738368, 8388608, 4, 17179869184, 536870912, 4194304, 512, 2, 2147483648, 8589934592, 16384, 268435456, 4096, 2097152, 262144, 256, 67108864, 1, 8, 1073741824, 1024, 4294967296], [536870912, 134217728, 8589934592, 32, 262144, 33554432, 1073741824, 17179869184, 524288, 2147483648, 1048576, 2097152, 0, 8, 4, 8192, 2, 65536, 4096, 128, 1, 8388608, 32768, 512, 2048, 268435456, 64, 67108864, 34359738368, 4294967296, 4194304, 16, 16384, 131072, 256, 16777216, 1024], [1024, 256, 16384, 4194304, 34359738368, 64, 2048, 32768, 1, 4096, 2, 4, 0, 1048576, 524288, 1073741824, 262144, 8589934592, 536870912, 16777216, 131072, 16, 4294967296, 67108864, 268435456, 512, 8388608, 128, 65536, 8192, 8, 2097152, 2147483648, 17179869184, 33554432, 32, 134217728], [4096, 1024, 65536, 16777216, 2, 256, 8192, 131072, 4, 16384, 8, 16, 0, 4194304, 2097152, 4294967296, 1048576, 34359738368, 2147483648, 67108864, 524288, 64, 17179869184, 268435456, 1073741824, 2048, 33554432, 512, 262144, 32768, 32, 8388608, 8589934592, 1, 134217728, 128, 536870912], [64, 16, 1024, 262144, 2147483648, 4, 128, 2048, 4294967296, 256, 8589934592, 17179869184, 0, 65536, 32768, 67108864, 16384, 536870912, 33554432, 1048576, 8192, 1, 268435456, 4194304, 16777216, 32, 524288, 8, 4096, 512, 34359738368, 131072, 134217728, 1073741824, 2097152, 2, 8388608], [17179869184, 4294967296, 4, 1024, 8388608, 1073741824, 34359738368, 8, 16777216, 1, 33554432, 67108864, 0, 256, 128, 262144, 64, 2097152, 131072, 4096, 32, 268435456, 1048576, 16384, 65536, 8589934592, 2048, 2147483648, 16, 2, 134217728, 512, 524288, 4194304, 8192, 536870912, 32768], [2097152, 524288, 33554432, 8589934592, 1024, 131072, 4194304, 67108864, 2048, 8388608, 4096, 8192, 0, 2147483648, 1073741824, 32, 536870912, 256, 16, 34359738368, 268435456, 32768, 128, 2, 8, 1048576, 17179869184, 262144, 134217728, 16777216, 16384, 4294967296, 64, 512, 1, 65536, 4], [16384, 4096, 262144, 67108864, 8, 1024, 32768, 524288, 16, 65536, 32, 64, 0, 16777216, 8388608, 17179869184, 4194304, 2, 8589934592, 268435456, 2097152, 256, 1, 1073741824, 4294967296, 8192, 134217728, 2048, 1048576, 131072, 128, 33554432, 34359738368, 4, 536870912, 512, 2147483648], [512, 128, 8192, 2097152, 17179869184, 32, 1024, 16384, 34359738368, 2048, 1, 2, 0, 524288, 262144, 536870912, 131072, 4294967296, 268435456, 8388608, 65536, 8, 2147483648, 33554432, 134217728, 256, 4194304, 64, 32768, 4096, 4, 1048576, 1073741824, 8589934592, 16777216, 16, 67108864], [32, 8, 512, 131072, 1073741824, 2, 64, 1024, 2147483648, 128, 4294967296, 8589934592, 0, 32768, 16384, 33554432, 8192, 268435456, 16777216, 524288, 4096, 34359738368, 134217728, 2097152, 8388608, 16, 262144, 4, 2048, 256, 17179869184, 65536, 67108864, 536870912, 1048576, 1, 4194304], [1048576, 262144, 16777216, 4294967296, 512, 65536, 2097152, 33554432, 1024, 4194304, 2048, 4096, 0, 1073741824, 536870912, 16, 268435456, 128, 8, 17179869184, 134217728, 16384, 64, 1, 4, 524288, 8589934592, 131072, 67108864, 8388608, 8192, 2147483648, 32, 256, 34359738368, 32768, 2], [256, 64, 4096, 1048576, 8589934592, 16, 512, 8192, 17179869184, 1024, 34359738368, 1, 0, 262144, 131072, 268435456, 65536, 2147483648, 134217728, 4194304, 32768, 4, 1073741824, 16777216, 67108864, 128, 2097152, 32, 16384, 2048, 2, 524288, 536870912, 4294967296, 8388608, 8, 33554432], [524288, 131072, 8388608, 2147483648, 256, 32768, 1048576, 16777216, 512, 2097152, 1024, 2048, 0, 536870912, 268435456, 8, 134217728, 64, 4, 8589934592, 67108864, 8192, 32, 34359738368, 2, 262144, 4294967296, 65536, 33554432, 4194304, 4096, 1073741824, 16, 128, 17179869184, 16384, 1], [262144, 65536, 4194304, 1073741824, 128, 16384, 524288, 8388608, 256, 1048576, 512, 1024, 0, 268435456, 134217728, 4, 67108864, 32, 2, 4294967296, 33554432, 4096, 16, 17179869184, 1, 131072, 2147483648, 32768, 16777216, 2097152, 2048, 536870912, 8, 64, 8589934592, 8192, 34359738368]]
private def p37_2Lit : List (List ℕ) := [[18446744073441116160, 341919528931037216, 683768689117897792, 378465975955107851264, 1367537309516318849, 49614116391847687168, 166636141560099985408, 1247474969091965186, 2735070220986126658, 46511369353622480576, 94616546765335095296, 147885821364161658944, 333272282020688343056, 19936273091408511508, 2350834750110171652, 79600968381467265232, 4893679689677218436, 38427735677142127648, 93013731507990351232, 170959764465518608, 189233058346298102272, 24807198933412196864, 623737553265459328, 23255966151787946848, 664238721032196546592, 9968136683143209224, 39800488588780143656, 19214430788524476944, 4697165900593038344, 1192995220166937532672, 11627984175405601184, 4984068616449511552, 9751330582335997192, 596497618879561788416, 3068495060519790656, 298249935339687720448, 149133974869098470144], [4611686018360279040, 295233385607046431744, 590466753621906819328, 131798212511806712576, 341886543582204416, 17051243913340640512, 116022472436084495872, 18758612850073845824, 683771987652781072, 11664152610400766384, 32949566322091211264, 631878951709516410896, 232044944597291084804, 4985202968851976197, 37481196903129251968, 19904780879366209588, 1223428787231803424, 9607004837785522432, 23326053420987880288, 147616692803523215872, 65899123848089400448, 8525657141042408576, 1189970927125268357152, 5832146673944559832, 463513428442287134728, 2492601518785726466, 9952391539194732554, 4803643156381114496, 74961267906351677696, 299410733745579062848, 2916073611850186856, 1246300828112339968, 2437850375208996928, 149705369071812786944, 767265602129928704, 74852966010883100032, 37428734805255202496], [295147905175057858560, 5461615103688509216, 10922104307470192192, 4923550396946497664, 21844207515428756624, 37509354158965604368, 9847100656454041858, 19959030920520937586, 43688344662113336608, 147977376596819864576, 1231732024166744096, 4989758314245786644, 19694183720722039556, 300348977804375564608, 37612218831861735652, 1199089927470833765632, 78153317287506115136, 613679308855639003648, 295810638005565970432, 2730807551844254608, 2462901098380075072, 18756928879296454664, 9979516559772096553, 73993191898037237248, 2494879294561846792, 150174491101211037824, 599545034104161059456, 306848661627074111744, 75152380069686591944, 9378464714526134272, 36996613541204662784, 75087249948652029952, 155730173822717195392, 4689373094751420416, 46766997011046573056, 2362700945884930048, 1325465661016223744], [1099511627760, 170887380316524601616, 341486530256901685792, 4851783073979342864, 682972779038826665024, 714559412741690368, 9703530963586597408, 310440052531920401936, 1365927543679144110208, 28263421105716085376, 1429118550605473796, 77610162666561475844, 19402558327545889856, 148538813339839087108, 30584294713725086752, 3823414212222191632, 370671845957825351936, 9284029893663950848, 19633354064549938432, 85443690158262300808, 2714121913137188872, 933740458665880064, 155220307740936907528, 15284632057448112448, 38805116517652826242, 74269969619872956674, 1929721504620315656, 6947857956012114944, 42721845354009057344, 466940598077116672, 7646819628351361184, 37136110709843304577, 593769739328121774592, 269499096056998016, 18568055389281390656, 4746435566388778048, 39266705930076621344], [9007199254609920, 1199676107871692678272, 38168974342922488064, 10651786006497514513, 74032105676664836608, 296480504334366808706, 21015341636847511586, 74980355426062107712, 490258765800743936, 20785519380017983492, 592958756868919964932, 19970067955142476048, 5137195126812790852, 79057234592780894336, 149960640483380038784, 21080962827321542144, 980236056624781312, 7841536059521553416, 41571034361989455944, 599838053935846339136, 5325893037608495624, 148240252235902881088, 39796020722211193376, 10392759827447945216, 10273264353718755464, 44140303314750726208, 158114434001189700352, 3920768304638683648, 299921278767736822048, 74696586870246475424, 42089868060606204928, 31293523694095921184, 1960454521063518464, 332496198610181096272, 15647043322024667152, 166248099854846362016, 83124054325469692048], [1152921504590069760, 76690650163236782336, 153381295928427053632, 32952367877718743744, 11614686681796248704, 4263162822056043328, 29011247608555255168, 4869797197610659856, 23229373088714590468, 2916040901379260996, 8238095267964569216, 158014773923652152324, 58022495148391033601, 1246300828112339968, 9730587195966709792, 4976195563438936072, 46422717380410741256, 371336632678268703808, 5831518852805108872, 38345325081618391168, 16476188336905882912, 2131590207121043744, 297582803773863188488, 1458038042875674658, 115900875108708308482, 590918960764171887104, 2488098056597374976, 185668351523506440224, 19460892916956713024, 74852771397324986512, 729019090157314064, 1476051101082317377792, 92843182961007830032, 37426386248418307136, 738061579338177128576, 18713263492953330208, 9357194696430078224], [36893488146882232320, 682713157955248192, 1365285578422143104, 756931950810704074768, 2730571019405332738, 99228232646256420866, 333272280921176715296, 2494879569439753732, 5461133242717643396, 19235762413480496512, 189233093255792283652, 295771625136137273728, 666544559643330175072, 37566703173636883496, 4701528762731990024, 149978564726213972384, 9769344980845217032, 76711356166210496576, 38453510428451773184, 341356578977624096, 378466116142840390664, 49614397798104916993, 1247439922158830336, 9618444156693661376, 1328477433268300071104, 18783351861696348688, 74989291159200008272, 38356803983012074528, 9394050326209370128, 24807198933412196864, 4809224277370086208, 9391676480603988224, 19466632367653554704, 12403617058892142592, 5848759744892063872, 6204060329259723776, 3120044563139081728], [590295810350115717120, 10634999831229500992, 21267747862645349504, 9846819318916288768, 42535493526267443488, 75018673133559120416, 19693638362954670596, 39900047442532655332, 85070846315046533696, 295954752918761822212, 2463393679589311552, 9975013028864268328, 39387241541537252872, 10402145258635412096, 75188408866705031624, 36996613541204662784, 151694948556651951232, 1190465129564395774976, 591621275461376126984, 5317499915614750496, 4925661459271796864, 37513840166406865168, 19950025920289583186, 147986383658635521026, 4987506789310041104, 5201077027364217088, 18498447508090684672, 595250579180707107328, 150232702545336304528, 18756920632959246464, 73993227013689848833, 2600547309775130624, 302236975608713832704, 9378741791456329792, 19747017728328681472, 4725399692746604576, 2650930222520819728], [18014398509219840, 38168974342922488064, 76337948617125499393, 18997729003814889506, 148064211215890719746, 592672778292586099972, 37418997255334744132, 2386758264595286144, 980517256723580932, 41568786960222314504, 1185341052985544894984, 3046647763402719776, 1051018216905023624, 158114398816817612032, 4773375791702219008, 42161644179666377728, 1960471563493748744, 15683067720996595792, 83137565124351606928, 19084487171461244032, 9498864570626921488, 296336389283732003456, 5805065150657922112, 20784393754989064192, 2099784633996394768, 88280571445129364096, 316228727264891047424, 7841534410254111776, 9546747185357926976, 149321116146456071488, 84179173171258996736, 62587029796005798208, 3920907942615409168, 664956368423343752864, 31294077847956312224, 332478185311183504192, 166239101451684774176], [73786976293764464640, 1365421917863985344, 2730562360751264128, 1218715996446350290976, 5461124446624621316, 161562977145630609412, 76248751492237713472, 4989758864001600524, 10922231301063198472, 38183294450813475584, 304679210217820102664, 591543250203555070721, 152497498586428915904, 75124399148019157072, 9403056975708166168, 299921100655409505088, 19538619592946257424, 153422149382467580032, 76330560104608511488, 682710958931992672, 609358279698151852048, 80782051522768717826, 2494879706878707202, 19092773125313564032, 295771625136137273728, 37562200123765392416, 149960567919890796704, 76713326491047442496, 18788099552907112496, 40391025830103835648, 9546390960703293056, 18781101161394323968, 38933123997818756128, 20195548099424006144, 11696393589877301504, 10102277649339308032, 5087167621688093696], [36028797018439680, 76337807948356622848, 152675615759274292226, 37995457870190825542, 296127859481828026372, 4753935884940765704, 74837994235791581324, 4773507733097550208, 1959908613540335624, 73914201883724070928, 9498864570626921488, 6093293327782184032, 2102035884054233368, 315940567257487706624, 9546733991218393856, 83170366854742685696, 3918691327173845008, 31348121043483971744, 147828386175262097696, 38168903974178311424, 18997729072534366241, 2376968217348289792, 11610125903269333184, 36957101491617849344, 4199568168481161776, 176417027702184969472, 631880993777487059968, 15674061621253613632, 19093459186343765632, 3494327117854284416, 166052503333337853952, 125102001997974717056, 7837312285603513376, 1182338784259158576448, 62552126898894184768, 591169394328602543744, 295584714756487316032], [72057594036879360, 152673364096899593216, 305346727918921279492, 75990913541358395564, 592246711764401442824, 9507871495003624468, 149675984073536651608, 9546874728706747136, 3901802828571451408, 254451179919212576, 18997728591498029096, 12186551471192279744, 4204062972015444656, 627269448496615134208, 19093186507460081152, 147893989636044255232, 7801353857329250336, 62408011710820426048, 508867175466336832, 76336682048449796608, 37995457045557104722, 4753936297257626114, 23220181437794489728, 127226689471234048, 8399118744776279392, 350528212395189799424, 1254538615518253561856, 31204008054433468544, 38186355422734118144, 6988654166989092097, 295211518519793475584, 249051082491359364352, 15602566977170147392, 3494327117854284416, 124527793045493334656, 1747167956973653248, 873619162858914944], [0, 68719476735, 137438953470, 4611686018360279040, 274877906940, 576460752295034880, 9223372036720558080, 295147905175057858560, 549755813880, 4503599627304960, 1152921504590069760, 73786976293764464640, 18446744073441116160, 140737488353280, 590295810350115717120, 562949953413120, 1099511627760, 8796093022080, 9007199254609920, 2361183241400462868480, 2305843009180139520, 288230376147517440, 147573952587528929280, 2251799813652480, 36893488146882232320, 70368744176640, 281474976706560, 4398046511040, 1180591620700231434240, 144115188073758720, 1125899906826240, 35184372088320, 2199023255520, 72057594036879360, 17592186044160, 36028797018439680, 18014398509219840], [274877906940, 45027692486357800964, 89983327378678722568, 296363102743366346756, 179966584388613268496, 37072409475044361472, 592726196690639671432, 77754128595931766144, 359928665177599232032, 7354087851599794304, 74144818881369246209, 19438569532378285376, 1185451267481372516624, 37143710602933858432, 7934304604334603008, 991882624951894528, 129561520005082746944, 297469475598427259392, 5484803666479030528, 22513846243178900482, 148253608965720052738, 18680319925595939456, 38877134666710059712, 3965274301947414592, 9719293562282164768, 18571996038955282496, 500444912103252224, 149311198551508664576, 11256923190308926976, 9340177554984013888, 1983763050880533536, 9286279494454347808, 222229551863283261568, 4679095976746616864, 594938950097342891024, 3492469492963378192, 10969606783202247176], [137438953470, 22513986980667253762, 44991945164316067844, 148181551509122126848, 89983855144260047368, 1199127825437753614976, 296363098620197742656, 38877073094058905152, 179965458488706442256, 12900415962520455232, 37072409475044361472, 9719286965212398208, 592725634290442072192, 18860085677614446656, 3967169894353345664, 1648862817066017024, 64783011802355025952, 148752752197722849536, 21189145906680631424, 11256993490333626881, 74126804551579503104, 599635970312913686848, 19438571731401540896, 6594323169333986336, 4859647880652710144, 9430113207551399968, 826683208346660992, 74664606475008942208, 5628496779526551808, 299817993952549865504, 3297724534620406288, 4715197341264053264, 111119279531268935744, 149913500575902237712, 297505503845689885192, 75533211040246153736, 42378291538483355908], [281474976706560, 46724546790174560516, 19662117286584656392, 341886543581156864, 39252176979132433424, 27712887112481407168, 674765887907703808, 2920302883263451136, 73892667939904587808, 150673467070091346176, 55425703856218637696, 768356317647954944, 196610271225337856, 25605530141367889408, 5840603567503646752, 93198746329727744032, 147785327083716153536, 1690984974381516448, 301346934002743738882, 23362273395087280258, 73957919565555043072, 161430396143769632864, 1532209035668604928, 370484638710103531648, 393185358078587392, 12946880258757703424, 51211059183224151056, 591141302837306475344, 11681207066287816769, 80733212470394036272, 186395240859641835584, 6761670505526369152, 295570653617676493192, 49589978271917576216, 3380844048856206656, 1205386609836190222348, 602693305055534064644], [68719476735, 11256993559053103616, 22495972719596987392, 78702461772921342464, 44991927847007930624, 600140373471171842368, 157404921346819429408, 314586441722087311136, 89982729794109035008, 6454711580887532576, 19689126242112250496, 78646619776370663744, 314809561218662152256, 9430183576295576608, 592279395297292389952, 824994358486421632, 32391507000689140736, 74376384894954446848, 10603580152594925632, 5628496779526551808, 39369245284969891072, 300106215532604360864, 157293238453229699728, 3299413384480645648, 39323312087208587392, 4715126972519876624, 413623079150037056, 37332307635550982144, 1183405869089994710144, 150053112164348691472, 1649988167217029384, 2357633855004114952, 55559641964657723392, 75028807881987998216, 148752769515030986756, 37802634317141516548, 21207160167750897794], [2251799813652480, 299919326035085920288, 9542841720056123456, 2662946793682154752, 18509222687817212032, 221694078705480369824, 5253835993327430144, 18745107548213198848, 124957228752191744, 24796045423035681793, 443387594461007326528, 4992521661710036992, 1284299949934302208, 20376798197508698144, 37490197504240353536, 7720198904084283776, 249844088760206848, 1998664611712480514, 49592089746559735826, 149959663017542960144, 591627283746956794496, 1291438660052971619152, 9949014526401634304, 12398022745877579264, 2568318424891897856, 11341320603344418832, 40753587598924374208, 999332374575716992, 74980394458724893192, 645863445214559568296, 15422383409659347712, 7976503310852348936, 499683779473902656, 396718698901044248788, 3988322024170351108, 198359349587961077864, 99179675893492166692], [140737488353280, 23362273532526233728, 9831058918170235136, 9394315308511136512, 19626089039322030592, 15009365060830773344, 18784127017394968064, 591755961791747442688, 36946335069463921664, 75345740734300283008, 30018694937289458368, 147958130746352906752, 36991793282494901248, 12803046545660651264, 1183511922483983257616, 46600499064770698256, 73892665740881332288, 845510079376802384, 150691481399881089281, 11681136766263116864, 41590645801137800576, 81291658824179851312, 295914009692892161024, 185246822954679070784, 73983568972803758336, 6473580866867204992, 25606092541565488648, 295570660214746259752, 5840603567503646752, 40654836611344535576, 93199872229634570272, 3380905621507361216, 147785331206884757636, 24939104324032546828, 1690457208800191648, 602765362512131990534, 301382681324785472002], [4398046511040, 19466734622218224704, 37780547739846379648, 18758613949585457216, 75559969579785933056, 2777172857675272192, 37517087161682561152, 1200255035962439096384, 151047881565534986752, 113053051104166751744, 5554344615838916624, 300064357124935275536, 75016159924855902464, 594155233568147048752, 39326830524415324288, 15293577684051567808, 302095762993631020034, 37136118337705222162, 78532149620804574208, 9733367311109112352, 10532228479382798368, 3694429438017775616, 600128643881126374432, 61138211570443654912, 150032319299955991048, 297079868583887176856, 7718846436062663264, 27791431205573169161, 4866684755066183936, 1847496193985594368, 30587120183731047296, 148544437891570893388, 13895715637146322948, 1067863285066555904, 74272219083224400164, 18980675715974394112, 157064290445516126336], [2361183241400462868480, 5628496779526551808, 11247986359798493696, 39351230886460671232, 22495963923503965312, 300070186735585921184, 78702460673409714704, 157293220861043655568, 44991364897054517504, 3227355790443766288, 9844563121056125248, 39323309888185331872, 157404780609331076128, 4715091788147788304, 296139697648646194976, 412497179243210816, 16195753500344570368, 37188192447477223424, 5301790076297462816, 2814248389763275904, 19684622642484945536, 150053107766302180432, 78646619226614849864, 1649706692240322824, 19661656043604293696, 2357563486259938312, 206811539575018528, 18666153817775491072, 591702934544997355072, 75026556082174345736, 824994083608514692, 1178816927502057476, 27779820982328861696, 37514403940993999108, 74376384757515493378, 18901317158570758274, 10603580083875448897], [288230376147517440, 19244724532892585984, 38489447966273544208, 303386067513231721136, 3191919638782623776, 37959287648489265232, 597548762989742884192, 1221953173907876864, 6383839208845770817, 1017240670211809424, 75846517702941651104, 39504819449539341056, 14505905279254334144, 147894534993811624192, 2441654548002101248, 591575888037993890818, 12758671218436931714, 102058093156241147152, 2034340602935265568, 9622362266446292992, 151693034856127488328, 18979646023267888136, 74397952880718403072, 508624733152415752, 28975781761490228608, 221521220084434741376, 295787944087716422144, 51029055374213595656, 4883238727260025856, 27936567085075060228, 1180845933066807642116, 405908515217275229248, 25516779486920450308, 13968283679976483584, 202963264807892224544, 6984159432174285952, 3492220453575496256], [1125899906826240, 149995691814561399824, 4843478454064941088, 1331508581213165696, 9398726531982364736, 110847043750786695952, 2626988365407891712, 9374805573920251904, 350708990523613312, 12398022745877579264, 221693806026596685344, 2496823780808431616, 642290712455504384, 83975375392518813712, 18749602351747481728, 299008004627100000448, 701382796675138304, 5611018324216519297, 24796044941999344648, 74997845907280699912, 295813659465664441408, 645719332225509065096, 4975633163107643392, 1186790632073170223872, 1284440687422655488, 42564148448554441736, 167950746386991116384, 2805509196467998016, 37499204428617056516, 322931723706791411908, 598007002054945390976, 22434995728867290628, 1402763394327021088, 198359350000277938274, 11217533048805733634, 99179675068858445872, 49589838084185036816], [17592186044160, 76714015884771201296, 148816345751182123552, 1246353604670537984, 297628187902736942144, 1885178656492177408, 2492144259387662848, 78581603454793769216, 594968145429326366848, 452140145723118499856, 3770352914937843776, 19647793401000448064, 4912230924738446336, 15435441072311674048, 157163206772148584962, 61165303399512707842, 1189936290308896919816, 970380025803606088, 313984481096121282592, 38357007942385600648, 5234862820695548032, 10165961364966646784, 39295305327024189568, 244516816935000366088, 9824459650453637152, 7726727735410446944, 30870882075903871361, 37378678159784035364, 19178508369239311364, 5084106582390149632, 122330466061537062404, 3881378266214443312, 18689339217330971152, 3118514043490109696, 1940689682863035536, 75346233315509519488, 627968927007870476864], [70368744176640, 11699151164772336704, 4951558256103557248, 4697175246441612416, 9885102113697894656, 7504684729438642192, 9392098693069572352, 295879106795780547584, 18617282722805719552, 1218264491067381575744, 15009351866691240224, 73979346848153159936, 18495967009991627264, 43295011419712557952, 591758213041805281288, 170874202119914278408, 37234563246588183584, 2728598048868540712, 75345740734300283008, 5849575582386168352, 20795331696661922368, 40645830511601553416, 147957567796399493632, 682919221827455252512, 36991925223890232448, 21683534506874718656, 86590022564547208964, 148938251611963199636, 2924805383379128336, 20327418855428081668, 341747841289875143696, 10913824847474238688, 74469126355737413698, 12469552436894180354, 5456914622760374864, 301382681393504948737, 150691340731112212736], [9223372036720558080, 590466770114581235728, 1180933505044790383136, 189809448729848960512, 683768689117897792, 24879115789960722944, 84470992284640062464, 37517225631428214913, 1367535179212540064, 23256247626764653408, 47452388570741306368, 83166282718801387552, 168941984019524311048, 9968154137890299914, 74962393668819550466, 39800554559477809256, 2446839982277562688, 19213868938082691584, 46507991653902001856, 295233385057290617864, 94904759549296568576, 12439628263724538112, 18758612850073845824, 11628264550870679984, 336731046534458552336, 4984077137664626692, 19900279478762160148, 9607215944018052352, 149922535537825448452, 596515624481977986176, 5814132825191153872, 2492038706271266816, 4875665566045905536, 298257816639035504128, 1534249729283150848, 149129471269471165184, 74569239234362887552], [2199023255520, 46626855457991344672, 92677250163687654464, 9415335771811168288, 185353937377421895808, 1393090028464941056, 18830601174878159936, 602433360990399687712, 370671845957825351936, 56526560736455464192, 2786179507174068232, 150608639314762672648, 37652195150501709952, 297077617883585152136, 24275101280567941184, 7646793240072294944, 741343691846931227137, 18568059237572087816, 39266145179146463744, 23313427728995672336, 5284128638200619024, 1849466518822540288, 301217243445153256976, 30569123377407871616, 75304390026125512964, 148539934841699402308, 3859425417054587152, 13895715637146322948, 11656714414253650048, 924873996899623424, 15293568887958545728, 74272219220663353634, 1187539478518804595714, 534494592486691072, 37136109679051153552, 9490619332963903616, 78532285960246416448], [2305843009180139520, 148769614308113285632, 297539219820133549184, 65900232155810182528, 4782629290151381248, 8525762694158673536, 58013488017855900416, 9451364019073802272, 9565258030546948616, 5832077404712010952, 16475064636022312192, 315957490253267425288, 116026975898272847362, 2492601518785726466, 18884713639638384704, 9952390577122058264, 19058458467057017872, 152377455006421690496, 11663028909517195664, 74384807154056642816, 32950124873998113344, 4262898939265380928, 595021492359652618256, 2916073886728093796, 231765721420398177284, 1181837921459624297473, 4976195838316843012, 76188797871955021888, 37768864329323356288, 149705402057161619744, 1458037080803000368, 590918960764171887104, 38112413334486730784, 74852702128092437632, 295531537976122822912, 37426491801534572096, 18714371800674112288], [1180591620700231434240, 2823255589017885824, 5642007578408466688, 19675624239323357696, 11284010758770422336, 150035094467304588352, 39351247928890901512, 78647173380475240904, 22567740042564138112, 591909488245337600264, 4922283759551318144, 19661795681581019216, 78702425489037626384, 20804289967515010312, 148070974724229923728, 73993224883386070048, 8241991938246043904, 19747017728328681472, 1183242515738380165648, 1411627794508942912, 9842315719288983808, 75026554432906904096, 39323591088284131492, 295972758521178019972, 9830898390546323488, 10402153779850527236, 36996893916669741584, 9909537661182780416, 295853719072312330016, 37513278315965079808, 147986449629333186626, 5201094482111307778, 14178140867311948288, 18757202107935953024, 39494035387937886209, 9450658648004855872, 5301790076297462816], [147573952587528929280, 2730808651355882368, 5461054352758351616, 76248751492237713472, 10922108155760889352, 27978049116203360264, 152497502915755950209, 9979515528979945528, 21844181127149690384, 74060745892446811648, 19062610085524488208, 1183086499857354327562, 304994997035418878338, 150176740702001434784, 18806109553369821296, 599553970934671492736, 39076676235939101728, 306839795165307855104, 148049434190856743936, 1365404325677941184, 38124938696072269856, 13990150458008506372, 4989758314245786644, 37032624746037058304, 591543249997396640516, 75088371450512345152, 299777020651707834688, 153424401182281232512, 37576190309721202912, 6995075366443206656, 18516321169111551232, 37544187924279428096, 77865122095730686016, 3497608051965779968, 23383779980499993088, 1757811225237499904, 950963206655629312], [144115188073758720, 304770267441504151552, 609540534333252489224, 151981264132763378008, 1182187580519622746128, 19015672621263072296, 299350842247166476976, 19057720660395054592, 3191919638782623776, 508901810082611272, 37995316445507704912, 24364095743129949568, 8405874144217236832, 73947276292998834176, 38114315420883282944, 295787979203369033729, 6379335677937942592, 51029047127876387456, 1017733251421045904, 152385133720752075776, 75990632616137502884, 9507837410143163908, 46422348477079759616, 254453104064561156, 16793733889925253824, 110760614440263881728, 147893989636044255232, 25514527961984704768, 76228595657394477568, 13977290741792140034, 590423036902147997698, 202954259807660870144, 12758389880899178624, 6988645439615546752, 101481633503457740032, 3494331515900795456, 1747236126694574368], [549755813880, 90055376176622579848, 179966637165171400976, 2430395136616976392, 359933133592854448672, 357842656324258304, 4860772681047908624, 155508256642107718408, 719857259986454287424, 14131714950904553728, 715685175209563138, 38877138927317617282, 9719293562282164768, 74269406807358497024, 15868608109157578256, 1911707655866909696, 259122899272677140608, 594937825296947692544, 9816685828367991296, 45027688088311289924, 1359312756382246916, 467151704309646592, 77754269058542212484, 7642318227747311744, 19438587055844852801, 37134984878655955072, 964861027188064768, 298621834153063916032, 22513844181594598432, 233611036526911616, 3823410913687308352, 18568055389281390656, 444458822251589816576, 134819916772675648, 1189875648394872129568, 2373252967566477344, 19633370557224354832], [562949953413120, 93444589980721816072, 39315227373914702864, 683768689115802688, 78486339559755647008, 55425773675207000456, 1349522979722385536, 5840324291550195712, 147749307082790735936, 6199028965124833792, 110851406612925647632, 1536642266551733248, 393202950264631552, 41987688246015220736, 11680644185053880384, 149504004512573255744, 295498596573395427712, 2805509196467998016, 12398057655371760644, 46722294990360908036, 147915836932086830624, 322860792012661358788, 3064277333848856576, 593395324832678134016, 786335531785086464, 21282074499155127808, 83975374293007185952, 1181994375298465433248, 23361288232668807298, 161466424803349119074, 299003505425519206528, 11217498001872598784, 590997192047279227664, 99179956475115675697, 5608766593122343552, 49589978271917576216, 24794989410836695048], [4503599627304960, 599838089120218427456, 19084557540205420672, 5325893037608495624, 37016193575820771584, 443388157342241262913, 10507670887143232528, 37490179912054309376, 245410857877078528, 12698602699189131266, 886775188784575699586, 9985034527327051904, 2568597700845348896, 39600674890427326528, 74980324639736530432, 10828711789808288512, 490680978265803776, 3925271629388081668, 25397203199355007012, 299919044560109213728, 1183254567219035682052, 221694078705480369824, 19898011460617224448, 6349301418314042368, 5136632451737284672, 22106180454393802784, 79201332188668608896, 1962635952132994304, 149960648179961433104, 111135269728887702352, 21621394782598137344, 15664776245557180432, 981353160438585472, 203141587451972780456, 7832528860266943496, 101570794000864297168, 50785399199455404104], [8796093022080, 38933468694680635528, 75561094380181131536, 623739752288682112, 151119936960548610592, 942659696990265344, 1247198029600657664, 39326830524415324288, 302095758733023462464, 226070073411315063808, 1885317194957275168, 9832903899754833952, 2458367262182875648, 1188309341236387271264, 78653660980111171841, 30582651768475830656, 604191517191169017988, 74272166306666267684, 156992241647572269056, 19466734347340317764, 2617712885324480576, 5083015866855411712, 19665667062021314624, 122258408742378089984, 4916733424854123536, 594159174217820940592, 15435441072311674048, 55582827226774250002, 9733369372693414402, 2542070883381118976, 61165233168207484672, 297088594308165080216, 27791413682106601736, 1559265817838076928, 148544297428960447048, 37673121055801270784, 313984465702958493952], [576460752295034880, 38345333877711413248, 76690665556399570976, 606771994288975088992, 5807378525270212672, 75918557704792486304, 1195097244504509061824, 2434899148561143808, 11614756913101471874, 2034481202984665378, 151693000221511213888, 79007387099265029632, 29011247608555255168, 641164812565389824, 4865294697494982656, 2560155375756347396, 23211499427693723908, 185669442239041178144, 4068680930992624196, 19172666938855706624, 303385999343510800016, 37959283250442754192, 148791402161809501184, 1017249397585354769, 57950437623073630976, 295468487581340553472, 1280077825317127168, 92834738711706633232, 9730448657501612032, 55873129772103609416, 508624733152415752, 738030054140785993856, 46421872955480621576, 27936565160929711648, 369033041468902216768, 13968317764836944144, 6984440357395178632], [35184372088320, 5854079182013473312, 2484786327306388544, 2348592021267317248, 4960565455358167168, 3752342914475134976, 4696058142627808256, 147939834872866980352, 9344670158421299456, 904280150708748646432, 7504677032857247872, 36989743792820756608, 9248001097181857792, 30870877746576837056, 295879669470856053764, 122330589206839371524, 18689339217330971152, 1940759776729305236, 627968680717265858624, 2927039591006736656, 10397668047354216704, 20322915530678683648, 73978924635688100096, 489033563501256555536, 18495997796317204544, 15453453271797638368, 61741755355714720642, 74757356182129117258, 1463528591596390408, 10163709565152994304, 244660896938702036488, 7762755432917258864, 37378678365942465569, 6234776287166566912, 3881378815970257192, 150691340731112212736, 1255937291065787540608]]
private def p37_2TLit : List (List ℕ) := [[18446744073441116160, 4611686018360279040, 295147905175057858560, 1099511627760, 9007199254609920, 1152921504590069760, 36893488146882232320, 590295810350115717120, 18014398509219840, 73786976293764464640, 36028797018439680, 72057594036879360, 0, 274877906940, 137438953470, 281474976706560, 68719476735, 2251799813652480, 140737488353280, 4398046511040, 2361183241400462868480, 288230376147517440, 1125899906826240, 17592186044160, 70368744176640, 9223372036720558080, 2199023255520, 2305843009180139520, 1180591620700231434240, 147573952587528929280, 144115188073758720, 549755813880, 562949953413120, 4503599627304960, 8796093022080, 576460752295034880, 35184372088320], [341919528931037216, 295233385607046431744, 5461615103688509216, 170887380316524601616, 1199676107871692678272, 76690650163236782336, 682713157955248192, 10634999831229500992, 38168974342922488064, 1365421917863985344, 76337807948356622848, 152673364096899593216, 68719476735, 45027692486357800964, 22513986980667253762, 46724546790174560516, 11256993559053103616, 299919326035085920288, 23362273532526233728, 19466734622218224704, 5628496779526551808, 19244724532892585984, 149995691814561399824, 76714015884771201296, 11699151164772336704, 590466770114581235728, 46626855457991344672, 148769614308113285632, 2823255589017885824, 2730808651355882368, 304770267441504151552, 90055376176622579848, 93444589980721816072, 599838089120218427456, 38933468694680635528, 38345333877711413248, 5854079182013473312], [683768689117897792, 590466753621906819328, 10922104307470192192, 341486530256901685792, 38168974342922488064, 153381295928427053632, 1365285578422143104, 21267747862645349504, 76337948617125499393, 2730562360751264128, 152675615759274292226, 305346727918921279492, 137438953470, 89983327378678722568, 44991945164316067844, 19662117286584656392, 22495972719596987392, 9542841720056123456, 9831058918170235136, 37780547739846379648, 11247986359798493696, 38489447966273544208, 4843478454064941088, 148816345751182123552, 4951558256103557248, 1180933505044790383136, 92677250163687654464, 297539219820133549184, 5642007578408466688, 5461054352758351616, 609540534333252489224, 179966637165171400976, 39315227373914702864, 19084557540205420672, 75561094380181131536, 76690665556399570976, 2484786327306388544], [378465975955107851264, 131798212511806712576, 4923550396946497664, 4851783073979342864, 10651786006497514513, 32952367877718743744, 756931950810704074768, 9846819318916288768, 18997729003814889506, 1218715996446350290976, 37995457870190825542, 75990913541358395564, 4611686018360279040, 296363102743366346756, 148181551509122126848, 341886543581156864, 78702461772921342464, 2662946793682154752, 9394315308511136512, 18758613949585457216, 39351230886460671232, 303386067513231721136, 1331508581213165696, 1246353604670537984, 4697175246441612416, 189809448729848960512, 9415335771811168288, 65900232155810182528, 19675624239323357696, 76248751492237713472, 151981264132763378008, 2430395136616976392, 683768689115802688, 5325893037608495624, 623739752288682112, 606771994288975088992, 2348592021267317248], [1367537309516318849, 341886543582204416, 21844207515428756624, 682972779038826665024, 74032105676664836608, 11614686681796248704, 2730571019405332738, 42535493526267443488, 148064211215890719746, 5461124446624621316, 296127859481828026372, 592246711764401442824, 274877906940, 179966584388613268496, 89983855144260047368, 39252176979132433424, 44991927847007930624, 18509222687817212032, 19626089039322030592, 75559969579785933056, 22495963923503965312, 3191919638782623776, 9398726531982364736, 297628187902736942144, 9885102113697894656, 683768689117897792, 185353937377421895808, 4782629290151381248, 11284010758770422336, 10922108155760889352, 1182187580519622746128, 359933133592854448672, 78486339559755647008, 37016193575820771584, 151119936960548610592, 5807378525270212672, 4960565455358167168], [49614116391847687168, 17051243913340640512, 37509354158965604368, 714559412741690368, 296480504334366808706, 4263162822056043328, 99228232646256420866, 75018673133559120416, 592672778292586099972, 161562977145630609412, 4753935884940765704, 9507871495003624468, 576460752295034880, 37072409475044361472, 1199127825437753614976, 27712887112481407168, 600140373471171842368, 221694078705480369824, 15009365060830773344, 2777172857675272192, 300070186735585921184, 37959287648489265232, 110847043750786695952, 1885178656492177408, 7504684729438642192, 24879115789960722944, 1393090028464941056, 8525762694158673536, 150035094467304588352, 27978049116203360264, 19015672621263072296, 357842656324258304, 55425773675207000456, 443388157342241262913, 942659696990265344, 75918557704792486304, 3752342914475134976], [166636141560099985408, 116022472436084495872, 9847100656454041858, 9703530963586597408, 21015341636847511586, 29011247608555255168, 333272280921176715296, 19693638362954670596, 37418997255334744132, 76248751492237713472, 74837994235791581324, 149675984073536651608, 9223372036720558080, 592726196690639671432, 296363098620197742656, 674765887907703808, 157404921346819429408, 5253835993327430144, 18784127017394968064, 37517087161682561152, 78702460673409714704, 597548762989742884192, 2626988365407891712, 2492144259387662848, 9392098693069572352, 84470992284640062464, 18830601174878159936, 58013488017855900416, 39351247928890901512, 152497502915755950209, 299350842247166476976, 4860772681047908624, 1349522979722385536, 10507670887143232528, 1247198029600657664, 1195097244504509061824, 4696058142627808256], [1247474969091965186, 18758612850073845824, 19959030920520937586, 310440052531920401936, 74980355426062107712, 4869797197610659856, 2494879569439753732, 39900047442532655332, 2386758264595286144, 4989758864001600524, 4773507733097550208, 9546874728706747136, 295147905175057858560, 77754128595931766144, 38877073094058905152, 2920302883263451136, 314586441722087311136, 18745107548213198848, 591755961791747442688, 1200255035962439096384, 157293220861043655568, 1221953173907876864, 9374805573920251904, 78581603454793769216, 295879106795780547584, 37517225631428214913, 602433360990399687712, 9451364019073802272, 78647173380475240904, 9979515528979945528, 19057720660395054592, 155508256642107718408, 5840324291550195712, 37490179912054309376, 39326830524415324288, 2434899148561143808, 147939834872866980352], [2735070220986126658, 683771987652781072, 43688344662113336608, 1365927543679144110208, 490258765800743936, 23229373088714590468, 5461133242717643396, 85070846315046533696, 980517256723580932, 10922231301063198472, 1959908613540335624, 3901802828571451408, 549755813880, 359928665177599232032, 179965458488706442256, 73892667939904587808, 89982729794109035008, 124957228752191744, 36946335069463921664, 151047881565534986752, 44991364897054517504, 6383839208845770817, 350708990523613312, 594968145429326366848, 18617282722805719552, 1367535179212540064, 370671845957825351936, 9565258030546948616, 22567740042564138112, 21844181127149690384, 3191919638782623776, 719857259986454287424, 147749307082790735936, 245410857877078528, 302095758733023462464, 11614756913101471874, 9344670158421299456], [46511369353622480576, 11664152610400766384, 147977376596819864576, 28263421105716085376, 20785519380017983492, 2916040901379260996, 19235762413480496512, 295954752918761822212, 41568786960222314504, 38183294450813475584, 73914201883724070928, 254451179919212576, 4503599627304960, 7354087851599794304, 12900415962520455232, 150673467070091346176, 6454711580887532576, 24796045423035681793, 75345740734300283008, 113053051104166751744, 3227355790443766288, 1017240670211809424, 12398022745877579264, 452140145723118499856, 1218264491067381575744, 23256247626764653408, 56526560736455464192, 5832077404712010952, 591909488245337600264, 74060745892446811648, 508901810082611272, 14131714950904553728, 6199028965124833792, 12698602699189131266, 226070073411315063808, 2034481202984665378, 904280150708748646432], [94616546765335095296, 32949566322091211264, 1231732024166744096, 1429118550605473796, 592958756868919964932, 8238095267964569216, 189233093255792283652, 2463393679589311552, 1185341052985544894984, 304679210217820102664, 9498864570626921488, 18997728591498029096, 1152921504590069760, 74144818881369246209, 37072409475044361472, 55425703856218637696, 19689126242112250496, 443387594461007326528, 30018694937289458368, 5554344615838916624, 9844563121056125248, 75846517702941651104, 221693806026596685344, 3770352914937843776, 15009351866691240224, 47452388570741306368, 2786179507174068232, 16475064636022312192, 4922283759551318144, 19062610085524488208, 37995316445507704912, 715685175209563138, 110851406612925647632, 886775188784575699586, 1885317194957275168, 151693000221511213888, 7504677032857247872], [147885821364161658944, 631878951709516410896, 4989758314245786644, 77610162666561475844, 19970067955142476048, 158014773923652152324, 295771625136137273728, 9975013028864268328, 3046647763402719776, 591543250203555070721, 6093293327782184032, 12186551471192279744, 73786976293764464640, 19438569532378285376, 9719286965212398208, 768356317647954944, 78646619776370663744, 4992521661710036992, 147958130746352906752, 300064357124935275536, 39323309888185331872, 39504819449539341056, 2496823780808431616, 19647793401000448064, 73979346848153159936, 83166282718801387552, 150608639314762672648, 315957490253267425288, 19661795681581019216, 1183086499857354327562, 24364095743129949568, 38877138927317617282, 1536642266551733248, 9985034527327051904, 9832903899754833952, 79007387099265029632, 36989743792820756608], [333272282020688343056, 232044944597291084804, 19694183720722039556, 19402558327545889856, 5137195126812790852, 58022495148391033601, 666544559643330175072, 39387241541537252872, 1051018216905023624, 152497498586428915904, 2102035884054233368, 4204062972015444656, 18446744073441116160, 1185451267481372516624, 592725634290442072192, 196610271225337856, 314809561218662152256, 1284299949934302208, 36991793282494901248, 75016159924855902464, 157404780609331076128, 14505905279254334144, 642290712455504384, 4912230924738446336, 18495967009991627264, 168941984019524311048, 37652195150501709952, 116026975898272847362, 78702425489037626384, 304994997035418878338, 8405874144217236832, 9719293562282164768, 393202950264631552, 2568597700845348896, 2458367262182875648, 29011247608555255168, 9248001097181857792], [19936273091408511508, 4985202968851976197, 300348977804375564608, 148538813339839087108, 79057234592780894336, 1246300828112339968, 37566703173636883496, 10402145258635412096, 158114398816817612032, 75124399148019157072, 315940567257487706624, 627269448496615134208, 140737488353280, 37143710602933858432, 18860085677614446656, 25605530141367889408, 9430183576295576608, 20376798197508698144, 12803046545660651264, 594155233568147048752, 4715091788147788304, 147894534993811624192, 83975375392518813712, 15435441072311674048, 43295011419712557952, 9968154137890299914, 297077617883585152136, 2492601518785726466, 20804289967515010312, 150176740702001434784, 73947276292998834176, 74269406807358497024, 41987688246015220736, 39600674890427326528, 1188309341236387271264, 641164812565389824, 30870877746576837056], [2350834750110171652, 37481196903129251968, 37612218831861735652, 30584294713725086752, 149960640483380038784, 9730587195966709792, 4701528762731990024, 75188408866705031624, 4773375791702219008, 9403056975708166168, 9546733991218393856, 19093186507460081152, 590295810350115717120, 7934304604334603008, 3967169894353345664, 5840603567503646752, 592279395297292389952, 37490197504240353536, 1183511922483983257616, 39326830524415324288, 296139697648646194976, 2441654548002101248, 18749602351747481728, 157163206772148584962, 591758213041805281288, 74962393668819550466, 24275101280567941184, 18884713639638384704, 148070974724229923728, 18806109553369821296, 38114315420883282944, 15868608109157578256, 11680644185053880384, 74980324639736530432, 78653660980111171841, 4865294697494982656, 295879669470856053764], [79600968381467265232, 19904780879366209588, 1199089927470833765632, 3823414212222191632, 21080962827321542144, 4976195563438936072, 149978564726213972384, 36996613541204662784, 42161644179666377728, 299921100655409505088, 83170366854742685696, 147893989636044255232, 562949953413120, 991882624951894528, 1648862817066017024, 93198746329727744032, 824994358486421632, 7720198904084283776, 46600499064770698256, 15293577684051567808, 412497179243210816, 591575888037993890818, 299008004627100000448, 61165303399512707842, 170874202119914278408, 39800554559477809256, 7646793240072294944, 9952390577122058264, 73993224883386070048, 599553970934671492736, 295787979203369033729, 1911707655866909696, 149504004512573255744, 10828711789808288512, 30582651768475830656, 2560155375756347396, 122330589206839371524], [4893679689677218436, 1223428787231803424, 78153317287506115136, 370671845957825351936, 980236056624781312, 46422717380410741256, 9769344980845217032, 151694948556651951232, 1960471563493748744, 19538619592946257424, 3918691327173845008, 7801353857329250336, 1099511627760, 129561520005082746944, 64783011802355025952, 147785327083716153536, 32391507000689140736, 249844088760206848, 73892665740881332288, 302095762993631020034, 16195753500344570368, 12758671218436931714, 701382796675138304, 1189936290308896919816, 37234563246588183584, 2446839982277562688, 741343691846931227137, 19058458467057017872, 8241991938246043904, 39076676235939101728, 6379335677937942592, 259122899272677140608, 295498596573395427712, 490680978265803776, 604191517191169017988, 23211499427693723908, 18689339217330971152], [38427735677142127648, 9607004837785522432, 613679308855639003648, 9284029893663950848, 7841536059521553416, 371336632678268703808, 76711356166210496576, 1190465129564395774976, 15683067720996595792, 153422149382467580032, 31348121043483971744, 62408011710820426048, 8796093022080, 297469475598427259392, 148752752197722849536, 1690984974381516448, 74376384894954446848, 1998664611712480514, 845510079376802384, 37136118337705222162, 37188192447477223424, 102058093156241147152, 5611018324216519297, 970380025803606088, 2728598048868540712, 19213868938082691584, 18568059237572087816, 152377455006421690496, 19747017728328681472, 306839795165307855104, 51029047127876387456, 594937825296947692544, 2805509196467998016, 3925271629388081668, 74272166306666267684, 185669442239041178144, 1940759776729305236], [93013731507990351232, 23326053420987880288, 295810638005565970432, 19633354064549938432, 41571034361989455944, 5831518852805108872, 38453510428451773184, 591621275461376126984, 83137565124351606928, 76330560104608511488, 147828386175262097696, 508867175466336832, 9007199254609920, 5484803666479030528, 21189145906680631424, 301346934002743738882, 10603580152594925632, 49592089746559735826, 150691481399881089281, 78532149620804574208, 5301790076297462816, 2034340602935265568, 24796044941999344648, 313984481096121282592, 75345740734300283008, 46507991653902001856, 39266145179146463744, 11663028909517195664, 1183242515738380165648, 148049434190856743936, 1017733251421045904, 9816685828367991296, 12398057655371760644, 25397203199355007012, 156992241647572269056, 4068680930992624196, 627968680717265858624], [170959764465518608, 147616692803523215872, 2730807551844254608, 85443690158262300808, 599838053935846339136, 38345325081618391168, 341356578977624096, 5317499915614750496, 19084487171461244032, 682710958931992672, 38168903974178311424, 76336682048449796608, 2361183241400462868480, 22513846243178900482, 11256993490333626881, 23362273395087280258, 5628496779526551808, 149959663017542960144, 11681136766263116864, 9733367311109112352, 2814248389763275904, 9622362266446292992, 74997845907280699912, 38357007942385600648, 5849575582386168352, 295233385057290617864, 23313427728995672336, 74384807154056642816, 1411627794508942912, 1365404325677941184, 152385133720752075776, 45027688088311289924, 46722294990360908036, 299919044560109213728, 19466734347340317764, 19172666938855706624, 2927039591006736656], [189233058346298102272, 65899123848089400448, 2462901098380075072, 2714121913137188872, 5325893037608495624, 16476188336905882912, 378466116142840390664, 4925661459271796864, 9498864570626921488, 609358279698151852048, 18997729072534366241, 37995457045557104722, 2305843009180139520, 148253608965720052738, 74126804551579503104, 73957919565555043072, 39369245284969891072, 591627283746956794496, 41590645801137800576, 10532228479382798368, 19684622642484945536, 151693034856127488328, 295813659465664441408, 5234862820695548032, 20795331696661922368, 94904759549296568576, 5284128638200619024, 32950124873998113344, 9842315719288983808, 38124938696072269856, 75990632616137502884, 1359312756382246916, 147915836932086830624, 1183254567219035682052, 2617712885324480576, 303385999343510800016, 10397668047354216704], [24807198933412196864, 8525657141042408576, 18756928879296454664, 933740458665880064, 148240252235902881088, 2131590207121043744, 49614397798104916993, 37513840166406865168, 296336389283732003456, 80782051522768717826, 2376968217348289792, 4753936297257626114, 288230376147517440, 18680319925595939456, 599635970312913686848, 161430396143769632864, 300106215532604360864, 1291438660052971619152, 81291658824179851312, 3694429438017775616, 150053107766302180432, 18979646023267888136, 645719332225509065096, 10165961364966646784, 40645830511601553416, 12439628263724538112, 1849466518822540288, 4262898939265380928, 75026554432906904096, 13990150458008506372, 9507837410143163908, 467151704309646592, 322860792012661358788, 221694078705480369824, 5083015866855411712, 37959283250442754192, 20322915530678683648], [623737553265459328, 1189970927125268357152, 9979516559772096553, 155220307740936907528, 39796020722211193376, 297582803773863188488, 1247439922158830336, 19950025920289583186, 5805065150657922112, 2494879706878707202, 11610125903269333184, 23220181437794489728, 147573952587528929280, 38877134666710059712, 19438571731401540896, 1532209035668604928, 157293238453229699728, 9949014526401634304, 295914009692892161024, 600128643881126374432, 78646619226614849864, 74397952880718403072, 4975633163107643392, 39295305327024189568, 147957567796399493632, 18758612850073845824, 301217243445153256976, 595021492359652618256, 39323591088284131492, 4989758314245786644, 46422348477079759616, 77754269058542212484, 3064277333848856576, 19898011460617224448, 19665667062021314624, 148791402161809501184, 73978924635688100096], [23255966151787946848, 5832146673944559832, 73993191898037237248, 15284632057448112448, 10392759827447945216, 1458038042875674658, 9618444156693661376, 147986383658635521026, 20784393754989064192, 19092773125313564032, 36957101491617849344, 127226689471234048, 2251799813652480, 3965274301947414592, 6594323169333986336, 370484638710103531648, 3299413384480645648, 12398022745877579264, 185246822954679070784, 61138211570443654912, 1649706692240322824, 508624733152415752, 1186790632073170223872, 244516816935000366088, 682919221827455252512, 11628264550870679984, 30569123377407871616, 2916073886728093796, 295972758521178019972, 37032624746037058304, 254453104064561156, 7642318227747311744, 593395324832678134016, 6349301418314042368, 122258408742378089984, 1017249397585354769, 489033563501256555536], [664238721032196546592, 463513428442287134728, 2494879294561846792, 38805116517652826242, 10273264353718755464, 115900875108708308482, 1328477433268300071104, 4987506789310041104, 2099784633996394768, 295771625136137273728, 4199568168481161776, 8399118744776279392, 36893488146882232320, 9719293562282164768, 4859647880652710144, 393185358078587392, 39323312087208587392, 2568318424891897856, 73983568972803758336, 150032319299955991048, 19661656043604293696, 28975781761490228608, 1284440687422655488, 9824459650453637152, 36991925223890232448, 336731046534458552336, 75304390026125512964, 231765721420398177284, 9830898390546323488, 591543249997396640516, 16793733889925253824, 19438587055844852801, 786335531785086464, 5136632451737284672, 4916733424854123536, 57950437623073630976, 18495997796317204544], [9968136683143209224, 2492601518785726466, 150174491101211037824, 74269969619872956674, 44140303314750726208, 590918960764171887104, 18783351861696348688, 5201077027364217088, 88280571445129364096, 37562200123765392416, 176417027702184969472, 350528212395189799424, 70368744176640, 18571996038955282496, 9430113207551399968, 12946880258757703424, 4715126972519876624, 11341320603344418832, 6473580866867204992, 297079868583887176856, 2357563486259938312, 221521220084434741376, 42564148448554441736, 7726727735410446944, 21683534506874718656, 4984077137664626692, 148539934841699402308, 1181837921459624297473, 10402153779850527236, 75088371450512345152, 110760614440263881728, 37134984878655955072, 21282074499155127808, 22106180454393802784, 594159174217820940592, 295468487581340553472, 15453453271797638368], [39800488588780143656, 9952391539194732554, 599545034104161059456, 1929721504620315656, 158114434001189700352, 2488098056597374976, 74989291159200008272, 18498447508090684672, 316228727264891047424, 149960567919890796704, 631880993777487059968, 1254538615518253561856, 281474976706560, 500444912103252224, 826683208346660992, 51211059183224151056, 413623079150037056, 40753587598924374208, 25606092541565488648, 7718846436062663264, 206811539575018528, 295787944087716422144, 167950746386991116384, 30870882075903871361, 86590022564547208964, 19900279478762160148, 3859425417054587152, 4976195838316843012, 36996893916669741584, 299777020651707834688, 147893989636044255232, 964861027188064768, 83975374293007185952, 79201332188668608896, 15435441072311674048, 1280077825317127168, 61741755355714720642], [19214430788524476944, 4803643156381114496, 306848661627074111744, 6947857956012114944, 3920768304638683648, 185668351523506440224, 38356803983012074528, 595250579180707107328, 7841534410254111776, 76713326491047442496, 15674061621253613632, 31204008054433468544, 4398046511040, 149311198551508664576, 74664606475008942208, 591141302837306475344, 37332307635550982144, 999332374575716992, 295570660214746259752, 27791431205573169161, 18666153817775491072, 51029055374213595656, 2805509196467998016, 37378678159784035364, 148938251611963199636, 9607215944018052352, 13895715637146322948, 76188797871955021888, 9909537661182780416, 153424401182281232512, 25514527961984704768, 298621834153063916032, 1181994375298465433248, 1962635952132994304, 55582827226774250002, 92834738711706633232, 74757356182129117258], [4697165900593038344, 74961267906351677696, 75152380069686591944, 42721845354009057344, 299921278767736822048, 19460892916956713024, 9394050326209370128, 150232702545336304528, 9546747185357926976, 18788099552907112496, 19093459186343765632, 38186355422734118144, 1180591620700231434240, 11256923190308926976, 5628496779526551808, 11681207066287816769, 1183405869089994710144, 74980394458724893192, 5840603567503646752, 4866684755066183936, 591702934544997355072, 4883238727260025856, 37499204428617056516, 19178508369239311364, 2924805383379128336, 149922535537825448452, 11656714414253650048, 37768864329323356288, 295853719072312330016, 37576190309721202912, 76228595657394477568, 22513844181594598432, 23361288232668807298, 149960648179961433104, 9733369372693414402, 9730448657501612032, 1463528591596390408], [1192995220166937532672, 299410733745579062848, 9378464714526134272, 466940598077116672, 74696586870246475424, 74852771397324986512, 24807198933412196864, 18756920632959246464, 149321116146456071488, 40391025830103835648, 3494327117854284416, 6988654166989092097, 144115188073758720, 9340177554984013888, 299817993952549865504, 80733212470394036272, 150053112164348691472, 645863445214559568296, 40654836611344535576, 1847496193985594368, 75026556082174345736, 27936567085075060228, 322931723706791411908, 5084106582390149632, 20327418855428081668, 596515624481977986176, 924873996899623424, 149705402057161619744, 37513278315965079808, 6995075366443206656, 13977290741792140034, 233611036526911616, 161466424803349119074, 111135269728887702352, 2542070883381118976, 55873129772103609416, 10163709565152994304], [11627984175405601184, 2916073611850186856, 36996613541204662784, 7646819628351361184, 42089868060606204928, 729019090157314064, 4809224277370086208, 73993227013689848833, 84179173171258996736, 9546390960703293056, 166052503333337853952, 295211518519793475584, 1125899906826240, 1983763050880533536, 3297724534620406288, 186395240859641835584, 1649988167217029384, 15422383409659347712, 93199872229634570272, 30587120183731047296, 824994083608514692, 1180845933066807642116, 598007002054945390976, 122330466061537062404, 341747841289875143696, 5814132825191153872, 15293568887958545728, 1458037080803000368, 147986449629333186626, 18516321169111551232, 590423036902147997698, 3823410913687308352, 299003505425519206528, 21621394782598137344, 61165233168207484672, 508624733152415752, 244660896938702036488], [4984068616449511552, 1246300828112339968, 75087249948652029952, 37136110709843304577, 31293523694095921184, 1476051101082317377792, 9391676480603988224, 2600547309775130624, 62587029796005798208, 18781101161394323968, 125102001997974717056, 249051082491359364352, 35184372088320, 9286279494454347808, 4715197341264053264, 6761670505526369152, 2357633855004114952, 7976503310852348936, 3380905621507361216, 148544437891570893388, 1178816927502057476, 405908515217275229248, 22434995728867290628, 3881378266214443312, 10913824847474238688, 2492038706271266816, 74272219220663353634, 590918960764171887104, 5201094482111307778, 37544187924279428096, 202954259807660870144, 18568055389281390656, 11217498001872598784, 15664776245557180432, 297088594308165080216, 738030054140785993856, 7762755432917258864], [9751330582335997192, 2437850375208996928, 155730173822717195392, 593769739328121774592, 1960454521063518464, 92843182961007830032, 19466632367653554704, 302236975608713832704, 3920907942615409168, 38933123997818756128, 7837312285603513376, 15602566977170147392, 2199023255520, 222229551863283261568, 111119279531268935744, 295570653617676493192, 55559641964657723392, 499683779473902656, 147785331206884757636, 13895715637146322948, 27779820982328861696, 25516779486920450308, 1402763394327021088, 18689339217330971152, 74469126355737413698, 4875665566045905536, 1187539478518804595714, 38112413334486730784, 14178140867311948288, 77865122095730686016, 12758389880899178624, 444458822251589816576, 590997192047279227664, 981353160438585472, 27791413682106601736, 46421872955480621576, 37378678365942465569], [596497618879561788416, 149705369071812786944, 4689373094751420416, 269499096056998016, 332496198610181096272, 37426386248418307136, 12403617058892142592, 9378741791456329792, 664956368423343752864, 20195548099424006144, 1182338784259158576448, 3494327117854284416, 72057594036879360, 4679095976746616864, 149913500575902237712, 49589978271917576216, 75028807881987998216, 396718698901044248788, 24939104324032546828, 1067863285066555904, 37514403940993999108, 13968283679976483584, 198359350000277938274, 3118514043490109696, 12469552436894180354, 298257816639035504128, 534494592486691072, 74852702128092437632, 18757202107935953024, 3497608051965779968, 6988645439615546752, 134819916772675648, 99179956475115675697, 203141587451972780456, 1559265817838076928, 27936565160929711648, 6234776287166566912], [3068495060519790656, 767265602129928704, 46766997011046573056, 18568055389281390656, 15647043322024667152, 738061579338177128576, 5848759744892063872, 19747017728328681472, 31294077847956312224, 11696393589877301504, 62552126898894184768, 124527793045493334656, 17592186044160, 594938950097342891024, 297505503845689885192, 3380844048856206656, 148752769515030986756, 3988322024170351108, 1690457208800191648, 74272219083224400164, 74376384757515493378, 202963264807892224544, 11217533048805733634, 1940689682863035536, 5456914622760374864, 1534249729283150848, 37136109679051153552, 295531537976122822912, 39494035387937886209, 23383779980499993088, 101481633503457740032, 1189875648394872129568, 5608766593122343552, 7832528860266943496, 148544297428960447048, 369033041468902216768, 3881378815970257192], [298249935339687720448, 74852966010883100032, 2362700945884930048, 4746435566388778048, 166248099854846362016, 18713263492953330208, 6204060329259723776, 4725399692746604576, 332478185311183504192, 10102277649339308032, 591169394328602543744, 1747167956973653248, 36028797018439680, 3492469492963378192, 75533211040246153736, 1205386609836190222348, 37802634317141516548, 198359349587961077864, 602765362512131990534, 18980675715974394112, 18901317158570758274, 6984159432174285952, 99179675068858445872, 75346233315509519488, 301382681393504948737, 149129471269471165184, 9490619332963903616, 37426491801534572096, 9450658648004855872, 1757811225237499904, 3494331515900795456, 2373252967566477344, 49589978271917576216, 101570794000864297168, 37673121055801270784, 13968317764836944144, 150691340731112212736], [149133974869098470144, 37428734805255202496, 1325465661016223744, 39266705930076621344, 83124054325469692048, 9357194696430078224, 3120044563139081728, 2650930222520819728, 166239101451684774176, 5087167621688093696, 295584714756487316032, 873619162858914944, 18014398509219840, 10969606783202247176, 42378291538483355908, 602693305055534064644, 21207160167750897794, 99179675893492166692, 301382681324785472002, 157064290445516126336, 10603580083875448897, 3492220453575496256, 49589838084185036816, 627968927007870476864, 150691340731112212736, 74569239234362887552, 78532285960246416448, 18714371800674112288, 5301790076297462816, 950963206655629312, 1747236126694574368, 19633370557224354832, 24794989410836695048, 50785399199455404104, 313984465702958493952, 6984440357395178632, 1255937291065787540608]]
private def p37_3Lit : List (List ℕ) := [[22902296830741051379322490802160, 1463193444464613461498370938176, 2241381752040667090054836472712, 2491935831438163507715481253204, 4459266972967715608725341775664, 13572360822442215311859896984648, 4822323528958301535904491990188, 43392134189101025336672615695396, 7598128316387155719119431653488, 16122571420070617855786605598336, 1136737815248327234367505626256, 10902643517464251113252895364984, 9308355950333287439836768893916, 21877697239066436006645335742213, 4802261100973984080693425004872, 2888046582267759942289597696052, 11786800515657152156233929270496, 8103541706146512817031002682528, 25853287881742356303481308609152, 1365422022327974687423961737888, 1930973043162908621335233509792, 8153714786030262687929173413904, 21719561207812492080831033782258, 10796354157422164097030551987928, 5612715150145244867218183145912, 10985836843695993586946016610114, 2764390235055928927242366982666, 4451305347081623093391789568384, 6408285237738716119471428610384, 4082731525793535986810669499392, 5733230246255148329009610658024, 5586894719057820513289105455872, 3078021538523379684976338763712, 2146798450358194078901365943776, 6044447151622152549480792697216, 1872468137637966685487959262528, 6060438427026526837486329681184], [15946007171727908646211390034940, 5625528970547554705826608648384, 11079767669015288016322856528258, 3056431910942745131980176216661, 1871251564411864914349139580676, 4974839940697915623929565057482, 3537175583300945584647423468842, 11856091142606078859212497180864, 3412399284695555864297035910792, 9315495415179383789442657238324, 892575682976143950175866195604, 13752705399895181224657382831056, 6990277780520785988847185597044, 15874981740930337075284435452192, 3136833333373557899938755520448, 42264389364208058930104657693568, 5653046009985489226799689333264, 23276793006725418861052819890152, 17028036644975823778717133376968, 2971220810297694342081998391392, 1699506225190010719954345746728, 2829381539766609444154357594336, 26216328740458840758180420757472, 5341670770867131435385178586752, 9452002252905908749407936616808, 7949238002654021967604880856976, 21462288854825646793895151156544, 11738592029726252598504557342656, 5472112202803190815326052964656, 6486761713287982501651322166128, 2754599286504858560270780528416, 3998113227925785981870116608448, 6162235363640351504145676911008, 3269743901991557951836529433784, 3131195092112536245437267275744, 1835262984833399380945734471152, 2203673027751809512303660200856], [1353374000010973934670291729660, 8107963556005350526119071825476, 5896014664590564608166570626312, 3107336181177746873909452707904, 11416709997127682094577396162864, 4427556131686983818253661478048, 3629980365387642327944571359588, 4723457838968042505870353664196, 1746940530407757521042194049888, 10995853945906507157018542441636, 8516768456417402775246343109056, 2054291863453563018489376110184, 1889305661673434870630559358216, 14377281725120680134622506549488, 8802432490176187911086517166472, 14692903382253746181971678025152, 916257870343602701052397721296, 1560288073018489363776559222928, 1663755635424016808427562983752, 14195186579533362569855956213538, 11873580386893282433595699051392, 22813988577196330655116602617104, 2737009565911241832457238158658, 46698343159955652752709604506578, 3609362048616134226163261266512, 7939202117635849364497725846064, 28432312184954855083359497077216, 2051337998268544575917583776584, 7435937092000879663456751693584, 11500824121611527107997237580992, 28700019608451686537967298855849, 5470721151117304117732202830472, 1670152168004703457684157009312, 7357313842338978311560253716576, 2777682565647892573198986718516, 6221043635762269364393932570928, 3156064471208757574213647583384], [1333333655589270287604264500160, 5703390497439353130382685398576, 6302987545476689820950764817762, 8673808247242661609265585346054, 862683734986870345095674231764, 3164864242875440619553714485848, 15245879765449108634291249977388, 941420441164303546039751255296, 1247914306807481503918994635688, 1901589737045895392953147698736, 5996316491675291003294192702656, 16768688011907074081857744305584, 5019384236279934205023360745816, 4119947638841784213123924242288, 1850752968762419687202117884672, 15804757205359267647499471132352, 2446724464675285154029639682896, 17615287688488891448416491933728, 2453985656222933603582789017952, 2851695286498608427048992781088, 9440658887397120702213714889217, 1648736847458612798142281374504, 12204098056234666258002687652208, 1082166380525483321729541690128, 9852255434894083668494016598712, 25526739819319364440969165229464, 8221375440821976020853395326816, 9070386566018062079852980993984, 1759258428399074869892930041984, 3760191262720933723272604538192, 20942856084115681071025699903624, 59696282939437002213560048620172, 4567276360871940127024664652512, 2518089156529423808413021463176, 29897245609213445995123961378116, 1784220536802132277626510680228, 2241304010712059597421461556034], [353025361000166955654434828220, 24066113263872308488859139684692, 45098927981030761065743268598504, 6777357862173558644190186475268, 7756741577637386761903993195088, 2429877430631201545804463559616, 3249498979483783558999887260296, 4608338860376587172607161882432, 15244050008980830110278225460896, 3145073388881524682682367358912, 4127769700602698584197498764177, 4384128096325118262547305308528, 6431636650079532316005327744272, 12053018825567872933292403550096, 4083567357139365213599006504224, 1975279477725978409166743959784, 10114114897975073648728288466882, 11948610624546936176755795618576, 3433407049074429379305719254984, 12033366116945966582299039947946, 6105064827752801255732715874114, 6647709299721825060732674435168, 3615645402366930501514762536736, 2296873061722523610205648689376, 12497280717468029136938838180904, 8570233194629251802484217932488, 1257072866267466687184307868272, 7420502166758491923151066984328, 6738764698818692986737904949828, 23934133245966946372761973218064, 1215797235286386817374869812208, 4301961760239912919519931130724, 8803747365737075845898677236004, 12504694937753178800104977963392, 22524888628854089947120760493872, 6609439977463965242899722256576, 6160840747400977931769936379928], [3987275505456508006226522772735, 23328136810921559434063469758096, 6048631845339231050742564990752, 1599861266048358422674982464384, 6827122340993888085450119028544, 26701287864843717308944550953808, 2531041671665593645964124239648, 4334183872740308590879724245216, 895212719042373546304401868448, 4114259001867439663468431856456, 51138106251951380082299867111776, 3885941525082187400803331599264, 1871938496332571213442451800136, 10759707759045999944025560219048, 3524524462891869329913875692112, 12376928587849861269128906007392, 1497463119716949878264155762816, 6492780919076820974334944366288, 7827779079599824758318317619992, 11703682486716758964323908395848, 842753203405317801536184554432, 13436134330679229665934927068584, 7437233134939000864044272748368, 2228110278558995923730694070688, 2611641951565660264229085547952, 5778931475130005802425181060244, 18947493839018694100270683957136, 3271439364741128692823040333664, 6848660120903098104401636456164, 8035602502760758336976216272532, 4304122615025660955883776188104, 3687620919334281596572979911112, 1708960564193968544858882814752, 29377404016543989110731875975946, 2126869257720943200808094550436, 14738799813955064483944868028788, 7690910668600628316006633073714], [45804593359250647863783780949920, 1588643071951282616357211614912, 1886504032637404061414959456144, 3694789527986942725381712636648, 3726092374300024064528624099168, 26953875779302341290136857516176, 7066492459544391127268905181656, 4303370358314628855530520764552, 4816325249660494538306266092256, 24476196324967682553540882520832, 1891783974890339525284438509872, 1185021426478781070928824075008, 13461640643961400342071260612792, 2925357727968099859518696699706, 6902002986664121434500153570064, 4725126508681422990057064445224, 2813738274531403478067076632002, 13655108792156884746412439963986, 46309887534668293597694380167424, 2061972136166977221528158345056, 3138176856369166603061495051104, 16053550314245563719898184534048, 2198596034428820168287344724996, 17391322407209717636707551503536, 915287824659072521089462023544, 1556500569804694928071310775068, 4998345382027812001312146802292, 6992798083999507786284020167433, 12482134445675082438567674491808, 8038504079866477874524415970304, 9364529598653742027864564657488, 965893394312182565798379583564, 5201136769603706928336794912644, 4220213894542096296431226994112, 6984946271897842903107257209892, 2440594171997451526940613540736, 1327501000883125446158586569408], [2706670628769494784873215932920, 5908301658009719002803742556312, 11459188024240539731057179664944, 6123171789386362749696933333248, 22187544425002174842248955908768, 1237761419198254146086340279376, 7079435464915521362600959398856, 8802683944403923938278439874952, 3469780522500472261622267803456, 21139722256167679188646518460232, 1798854567296491840767562746272, 3937003303190466281051201766608, 3734473441675177133022140210192, 22983819594642272157313430108656, 16316402117750963464970900734864, 8838133146956721532638530473024, 1784317081908759000070160085152, 2734989902846322942620248390561, 1623540037336295227931643203224, 23236560432066234114994711879756, 3419000884240624754537571459904, 1254482526182055337837032692648, 5132096224428413504537255832196, 11841055089843139488352563395236, 7130458005295439871406986461344, 12953418226216175425737486680168, 45323136960942988837717028828192, 3909882872580578018002629395408, 12294948477688400543438061231908, 809949168960753823884867201604, 16305310951821456089063886768338, 9399721135194888089251076121364, 3243907169568241558729643630944, 1083476947164134600366598377762, 4784502129924285914401703432042, 5626511898045261234678704353936, 2904341217898944539515064691008], [72225421904665954634093387640, 7555659056065058464840432581304, 9044723436554044264620448856048, 511109728273086346412055262216, 15466494928750814698818534521056, 3150075042546826044694938411392, 694195569880879847655979745552, 6638513606812497445677840215809, 30394123716029470018008147510752, 4691989610032196802173340254944, 4994636088798160063735714179874, 3053112762219132026129228014336, 1253668559764621953180716020264, 23421031314766099419662511599402, 3015758246554374034036567599938, 1215485672361823331417028260408, 20060084232713756516006056870084, 22576854229613959673698722938912, 3670809247696965970098119689808, 3778448498052153908159156501852, 5688324239616947881591667668868, 12440573854382583280229144046016, 5942208745402339311895180168832, 3794657868173064303257179206512, 1854580116659131410802144458848, 16797963216351313898775081854356, 1146608939874139183479785579764, 14180801480963914235278857937936, 3174931204693579356087654135436, 6876024913280610097720162820768, 2032050305157850314315030456496, 8432671924581498020478772735688, 17272441545040619480374194767048, 4513268783948261381446863464704, 44944344419131026361314889466464, 2970780723522655834184214518912, 7197322394089506199862787657136], [10479548306255797273196199493440, 2983273497136091906333168925184, 3385292256751673807936880408608, 6037480453813101899431070070736, 6676753433785234394132371845376, 43597418374925217702859699041632, 11428787752546147013730750039992, 3202148115236178090515093160664, 8081807212504474877879621360192, 8276682343234131913519087183624, 3445311185483123909333685639904, 1018894542048831823826148210256, 21514891790540808520307611049344, 4421055535525358062138624308092, 3628646070637751584583186672048, 4365477321441373851427512557168, 5061091175812450385367436690564, 25953212858946254115976550374052, 11307968537190100055555578135568, 4026937948950717779865689537792, 5599994926648129092587342395328, 26951315066631770325350420861536, 1694895465929645631440514611372, 14443551721029569325155883655652, 1155001456084848021305523995408, 2398170574941059237970835695676, 7454283573281774667164143556344, 13304617925236759181188114713106, 4633356126597171931947194805856, 13499115303245413468110557673728, 8559507814909272763820309168866, 1574370297364380243066063622298, 9427959117730617704308850745608, 7151442675214194910159633091584, 11255883097783021535250061572169, 4231744026902906806618294943552, 2290665761964273521393533553056], [144450806030400047410536693480, 8922759784099028302940549326328, 5722233737359906087583309418736, 855203974498565237048022284312, 6198573257411821149880313396192, 6275559324997586620252018265344, 1054361384592364363204585628464, 2590581189207264314853193193738, 11320033201898948216241723940864, 8412855163270056457229826991808, 9940090666848922154660123765318, 3434608880399098195492423094402, 1839432351695359411081419368048, 41738307856311675976279688462164, 4941034047334661528661001325716, 2299599794942179175723438598256, 22313378417353027846834333985288, 4269892414962827923108104913984, 6667020981996593559312084881056, 4462617832088763502948155085564, 11283237217896097223472247838476, 24849045288089144202243272054912, 6541184807189256699980695777924, 7064139626692980785663758137184, 2373350702372860313776469832961, 31044029703279253094910654458792, 2226913134837919947665321987048, 7840466777283324263828698360352, 4802722817934653590025816791352, 13735996198371569857443212387776, 3801357812984220549270025722272, 15589356798825082147404107083216, 4001905394697612243791040174736, 9017272813762448242417289880128, 8121056900847597321481697332448, 5778472744954357418961516445984, 13045449836942199361672566480752], [288901007597890305098672078160, 15170031972021099854459688211576, 6251948607389815661492492022512, 1667544879601033720696649904304, 2012263522668555441347108215264, 12486339568878828551675551758848, 2023015973205648490727223809888, 2478643163130681902819689947796, 1880203939801717527479454106688, 1290293176271505301350757476736, 19750623322580882379093878314156, 6193505750021503307016594082084, 3509926991511057053754704686816, 1816619583546260729482794881288, 4477029668823996086280816032297, 2497575763185976900272085408352, 3107031925603163814589505461396, 3435840425356652388696289496228, 2545617266517346505999217349952, 7587491866089048630185604950588, 22386586576070229081076104277592, 49348788385572282081734913589504, 11730955264231683867583308283208, 5726745378155989808098291752128, 4408826056544260814451971730962, 21257751857010148240413547790464, 3393110836012654357920204700816, 11861310752090810885547884017234, 8936573585709340544765680645234, 27297302615813910011276925752192, 3399472808274956513969678338624, 10762940852856360644365393391672, 6093999383434939183795117737512, 17927393696432292009383743490176, 6034227410408826886813159236616, 8968068323979740773498509681728, 4514051487858537077540030754784], [1267650600191335913349552537600, 23496531113618571384331169760, 46988226523958824989451869120, 26007983829636103389352288343040, 93976448325551167246697478015, 3409456117117159282004934036480, 11451148453149457551518895482880, 85725827116010145674756947710, 187952594419647439632194301630, 3196236964209252041915421399360, 6501999584186484585672479938560, 10162636260670873084581212667840, 22902296830741051379322490802160, 1370010254887653734954985766380, 161548133918025479526470516220, 5470136894773710338274498377520, 336291107583315631972215086460, 2640733887844097912195136269280, 6391854958398879408091902587520, 11748265556809285692165584880, 13003996750521330012455354641920, 1704737729965136276560887959040, 42862918280371555569584734080, 1598137824917739292074552581280, 45646137336458185769476287537120, 685005136888559832941905403640, 2735068749618310063998449843160, 1320405629548275498331251897840, 322786782826238621183470926840, 81982007277228066592651806385920, 799068988016733369752576454240, 342502587333745847399777742720, 670106335088132560988669328120, 40991004243076943086048304501760, 210865374922852170992062388160, 20495579492790924627491519777280, 10248408716415086989484700099840], [81463590796162440702011368742640, 2930714855433684689559561803404, 4585171861145869689929898876248, 4173307055295101935387328421616, 6076064256044740171628439179956, 11183221165451678454999422922692, 7801372849924228739210939824352, 5721917264460163887573240021784, 1891541076954114968775527720552, 1856124854023625181439330044544, 2000524986818178568517961123724, 5647992624748456834121143199236, 6699345840107936568053779300864, 6619813845253359099304315962452, 10801982414729834649473147147888, 5394218619024921665687696286608, 1235485573477525376283021087184, 6220155103661194924269906847712, 3335336870092601925144409323008, 1465357437161575310244193422152, 3362901705962494021324468000568, 5608805738973053508062213965666, 5952762218398582449062217738632, 962143254496428813975199925312, 3210781248016286559455594551298, 9493511677112041401313748201506, 12918082663391846960033025265864, 3178239131241966184930723066336, 21098595760434511101741780778336, 3577972736048276556088946625968, 8116820886797399404006147772896, 17113810605021838235045319488513, 2230970470885656638693891811248, 22230933038003978670565177476304, 11104501880580440437424590968064, 11251712306572273696406760496712, 6002768972351319355008805973536], [40731795435860152212863334453120, 7337003105700096993182708603582, 14025973766225449329947761462684, 2253359524685346085600282345328, 26504798127920842420221422698298, 5616162657195678154403886255586, 4234097210111885025973903563616, 13527597616019822896643020490372, 47878683568254377477463229865716, 1899186181574694842975317885952, 1049366632904034172602917629892, 5490661196256396867915082844288, 4016339747848603427829021900512, 8413661686402469447233080197416, 6451859571883024616856533931304, 2828480821514996458096815984064, 13353930434047904219921080148072, 3429074389972939659238613184496, 2342265343980729553733957851264, 3668501557572414979323560562016, 1774707371814139381438586446744, 2836485947349435841129281138353, 8309710272500718336517730049856, 1006247585785634780407599911296, 2938724274875047084599855515584, 7298652563257028920564177090448, 6525346057716815968381936764512, 1827846147204112685601538447088, 12017209309157802178436034835088, 1805030324807231980483165625944, 4321153165172316057647808913568, 9832892350487649769709995002304, 21517258129295767729507874964184, 11124726437432785537979815317032, 6190244465459177165489014678112, 5788942437525451938720687604996, 4350578228486653136112609202688], [13510954959331644737906780160, 9322170733545829202156402867776, 17754638630359127623865207894912, 3545445312414690255624401843104, 32298390854617435609762304194564, 791042240093851463926677044948, 6689527403853955656247081371488, 5950955586391149683692059529996, 23973860701808999397057749267288, 17195291262401869783033693141936, 1558590215810068055153320530856, 1925872342479649402165598803009, 3223324461404113702233322758016, 3753073081753259950551190295888, 6353967056681244515507668928072, 8080494008114403846416402676752, 46043306302432151406114060298096, 2016493932166726143759368113328, 13682178904438610775798872373602, 4661095038179471236636622374688, 2652521972625881096436755382992, 2155119715105065807354797363554, 3651062998913722653115036285058, 11799930171269381063962376118728, 1364299389854066314718418586112, 3225231072234426894857847343264, 4098348805360324518489379257016, 7412738674967802332303375625784, 2353732298457558153148874640784, 1880281459077737813169426580592, 16055695413049022211313203003424, 4151548273808890297424733995072, 9253075513545706666550257522412, 1056305646518887554913385364376, 3980186820238653377824199998816, 13257908078516363803719728786828, 27337338316810197421011536422084], [21633548318121412019781219764160, 3691959398337440525742001708351, 7059897738384230405495965074062, 27134663554199844570294779433904, 13346220769781066208422673774364, 6217537440992631876474670904048, 13568196982647536340790547101088, 6849522217274282435106661957696, 24126984893537023840494339128888, 1610528854613927636703975267136, 7026682891193768706509526233056, 12907966254336161728816352781184, 24910466553549625645806401425216, 5497612935576929963987178831488, 3387473084156259470175527011472, 6567464655483374588985518235152, 7012637354587643066193814949296, 4350319322673570335902921171928, 2492385229623900531560671362752, 1845979701529903504237103984288, 13891350417538933772245822824392, 3122980701278670955759425398104, 4197716845604911144383647141408, 833611017619220768928799999328, 47115499171664254416915014640512, 4294717337261095045931820432064, 5839285453452801059020724158216, 2231852823071833138176260276584, 6331381765998583074843067403584, 1754884027386184128522026792492, 2325820270507223441901704642224, 5239141721949581108608688485472, 11427497459696767074264726387812, 5988548255670586627852530957076, 3296084087338445941913526348016, 3107641108492275983259022978178, 2282493029127726250744584400384], [88256420530271945361115130880, 8392184736965648914282059667268, 16004999856585594875446399461016, 7109327275326279670407960689072, 11399700565326223057935518422352, 1292234711665905029098593644464, 11642347795469359302150594393184, 23187343140352543546984832325728, 22730727532787257826543348663584, 2854848452195878588924605005648, 2401473113096826379732453594208, 6604857548507186830955960431112, 23267526435893784294816265105088, 13858888020869564660439146560384, 1991288283296213757181049057896, 773602098253054384980586505386, 30226753981685998461967133282528, 8735632990471645571062031946304, 2301754446813013365466657003186, 4196169739735277541608397360034, 4254805092496884293737353184456, 2046399963268986536754841847672, 11921561114959863852856856060944, 1692688240587335512174287478504, 5878735510547327523214482159616, 7565416059373976865302366317952, 455474642269348999085775173588, 4897725554194990545216045713312, 2278605300024123746313171529937, 6175774768595734941616741048756, 863513124222874618141467093332, 3787001527374041589467216696896, 46822357254192373797573595071016, 3224925085573698746129864260568, 17128182504762424714736330511488, 2038455360609516935760215341804, 4427015395378596111327925626212], [2542056677862337649068058465280, 4708000906631971211948895919808, 8971140723491120398115571978496, 43647485438391000876005057143232, 16336838234487098011782675638912, 5946782744645175417159241537384, 5964650854048790870137890722704, 3146924602279583849951920669568, 12362215360798350322609520408104, 9909613638540100510126435840088, 11247993057005865441293690026448, 21288207481294568049434318989472, 6851436383829955487714761125728, 4457791240618208118147402507904, 3500070105880650650319529514776, 14345457553469705291604541402216, 23692995008491818456633974664368, 6279791878644450813330071334424, 9463787526858387273640734302641, 2354005289019263923753658430304, 22263652048811325057873226743136, 3853210012664771017392192070832, 1911254913443598796074876115264, 6555987774930499883519666457124, 10844785351134996452218020652096, 2903242904877468449793652392512, 7201780281849323733165260969228, 6342219165016898121344248978172, 1822420334289211185966887210672, 2327965809456171204808213114936, 8355859202288143228856441027792, 2721087859063504511752381439776, 5964269711167341434517496102246, 1222066572143914506013245212108, 2391978433710814865016454254128, 6976065656205323435072875711174, 13843462906917918828590154292322], [5155071256705174537602277175040, 10950791890578668684679244606144, 1486410663570045123537766767128, 9317762225299870800614512021576, 1635077510162145940436003272816, 9464989950328637129517893617712, 15933005235315894874342327603472, 3012409951500844555845331361824, 1360342410160553480372447576297, 7135677091851784215725539188184, 17640897765767889968986537365664, 42642616365679904577542366525896, 11106147713848888914283873297954, 6145265217101701214066216507072, 5897860931281095012593739695168, 21882320235922080245872290840338, 2529838954739017627161958699474, 12411653815311735699079468412432, 8874665954887149422182841325488, 5475396096405061789770222630272, 25073899487732321477193243403148, 4997712519206341491345240390376, 2804334711472387337270022425552, 4093321873852940555123835067532, 21488526197741127188958774627428, 5668853394368554183494137979616, 12217147428029110566760928120704, 7256792354584145164617062535496, 4026775347388636867155150714496, 2833292213847656822332502760548, 2524114090647996498369858841156, 8024392388741185541713367597168, 3755335806199553410288612414628, 3968620122597059509093415472544, 4203042022173750242581970169904, 4085003015115835033223483972432, 7439189434142881631018778382696], [10816774159060706009890609882080, 1845979701529903504237103984288, 3529948873914481685480188797256, 13725788102123839274316083784152, 6673110394335266069675749407632, 3128575761124305561883422210424, 7101011141371602148732661684944, 13565965910167828524349751279648, 12063492465657977851175994605344, 805419169811869987286722686368, 3552955526852863600546936633328, 8989284327550752691107281465792, 13089058576870480779577976981408, 2748811303491743299772799886144, 21976146145139504348680604107336, 3283751670554800565609600999176, 3506318715072753394954557556448, 2175159963568240062812661240364, 1246502099821762603649805786976, 82052628263010450206489914398544, 7024903371281425380707258445796, 1571393870953330289702756078252, 7169460823567799225590033721104, 416882880062063468931767526064, 24825400186023463121807059857856, 2147361086482186681855515451232, 2919652398132957165068783019908, 1115926562651644016518730465492, 43730510089122040764607214904992, 882393773850089470172535085846, 1162948820879838263184536084312, 2619572069900610133749146860336, 5713748805406247260847663357506, 2996750007913792016882026323338, 1648042648132132760679164482808, 1555058494285387343107391911489, 1141865484583487801111232411392], [996838220357831893356524139840, 9236159543073151978191558075424, 3249496756245176010769342263488, 1775557427471870792548132741696, 5176506112680756216757209444736, 18890070156628911938007466761152, 3383325632037404247653215018112, 6688771898590949741689936046704, 6846322241764214527911229826312, 1352452864419587453314147533514, 16931608505059157310745573751344, 2375422647015880283478842891416, 5889882054109917663321423362434, 4294622242770243688467327396962, 11457757525323317116313102297828, 8245323922064150224112139242648, 11084102099090898135814791275104, 2997368354603017692763987690772, 2565106907104699051717072506548, 4627983291850570800918822416912, 5969396242106376035091419957408, 19608231449429110704404756790496, 4666873311326138813768793023792, 21002619169716736714726914326372, 1355498128562638320292866675788, 2256984645063777903382208624161, 7629351340166463227936857375684, 42072241489803436327937327931016, 22845610804076117987391382845016, 10134737574666954303397747165808, 11378059452010145918231621955376, 1347839367528017828622091033328, 21688256416568964617685881223488, 12041133464346274136168275574824, 3279986188123041131362953049384, 6038042944931493576823443552272, 3139013253572233019676857578216], [44137881671692608238978506240, 5801535571533234276125085631264, 8678085134010945248992206250568, 3566410769851957271553997124056, 7048544814020908448550011406496, 1598324906425876208550015940472, 5844358677102502185905860650032, 11694012413199059849100496823344, 13904296504085305763267484655232, 6604525133550404733395534110504, 3105149239882621418978059798384, 3328829296300992870325248329476, 11640518695426557969777085942624, 7809243326853318298844127741632, 1196325752135819306091385686308, 3589085589194973364935822800453, 20191242163994898036113986633744, 4425918296538945380812193891792, 11505079033589071077867585456728, 2900806471392843680296226578832, 4668577312725522691742790057188, 6569906157696298768775990633356, 6013426859069824667188229205512, 13576099375550587782350179843892, 2952877501307175826900345242368, 4227559448053253822874982079296, 1987335916192814574934346427874, 22760323280810431183841452417576, 1540665868626303486792204949576, 5861859442348394896746595590338, 6836248270995876569494425115786, 2125829993184148301668551187808, 33566908954510518578118812479568, 3316361221859947064371432797664, 8680256169361231005696837329824, 42435996225964056540719039207792, 22921891975241313574815634841776], [337565938749511198946797992960, 2207288469081793325849755771456, 3883600251312369207255351695072, 26425507710021195539328830630824, 2495453472782783406252229541584, 3545283847596632364183109725713, 42050842088665731948398331402578, 8101760089305380594174874497776, 2422263741379235181683643826628, 17491235625987710182964082637666, 7004918927653524306034797649186, 7282128709940712182019544110004, 2329884959317016051987890324396, 1219589133965155185564306201728, 15854143034603940940020356184032, 4383067221734522391100064599112, 4714978991932337621268739050376, 7205132318363575719983309644868, 13405622008139466588108860778212, 1103644839003806452647279194528, 13743111571842190538369634952052, 2833357355100318478135891006024, 9164170749470728316177217030248, 10847241634969870059924626846768, 4300032884816327914472681613272, 10836221234113747462026977610784, 2224875614670920999671742480896, 7805808967430539479097615407904, 637451844228530377538219517904, 2734615435010647991132563965152, 6065781623253884420399723497744, 25861060431005218657680094446032, 4252204256469636903410832989072, 1433989307261004444920097110056, 13060078555213014623507995498696, 9118528509971008054760448036368, 26136112289895638225754725897704], [1271033174634447142313239703040, 3156722059563556998198682118944, 4823362974049367070156701769728, 22146528935337743134514925095776, 8842766401811913396611288958016, 3489109228875028802872153844612, 3627743116803974659159003356872, 21906042325712560576372841266624, 7450574087023945448160315447572, 7543666758006095312399303829484, 6655431032681995329787108547464, 15727906402436327405539003702096, 4696746530846146568391409795504, 2668804949924928678944399425472, 42415195064306930766095876539268, 8773909732395302274258719238188, 14385430166379722354597497492024, 3168947444436696494028025935332, 9909613638540100510126435840088, 1578363447633417657988946294672, 12560869732668119790542364171248, 4719765134991277882541467648576, 11123155409047433075213758945952, 9643026257598616123826086333682, 7964448748966926085454667482528, 1674051997325145237787936126816, 4480708781266845175395201786754, 13326840136596371911150039923946, 1111891777632318020484304762696, 2560872454067344127196262469648, 7380252826838744329107433824856, 1476710962131955168233267374768, 8060000170406564004355355850353, 1467934385765503504571394629344, 1254072884271236336117365781704, 24198892981010809456911664468832, 17277161532274216525348793582896], [11609604740394442678829939468280, 10875738609041662289897472207008, 21408974045176134873601590403396, 5774520014928925402699372586282, 2241380618672711234325334018712, 7372056690923918906827139736484, 6397663562133494412237299764054, 22340608124216273513903480300018, 3822558384792352857627392006704, 8462062942007271420169031837288, 1700507385773806871685961784648, 27162517219401276294960633934772, 12627181561030598043024079464428, 11110138889251856157286925509504, 3688974669779264380003176984676, 2127946354411319511808648815616, 5935436950869128668340795305568, 4381865025794873737358323651024, 13728121033562650051824744854416, 5754781954568665123286124237904, 3229763175649285924810834043536, 4369796741792356548857984946632, 51746870324861875690384784320489, 5598568112548702453542745748224, 18732557706172541456174394849496, 5578563557887907491138188689312, 1724156686945616095810758556928, 2390704595604898528896516409472, 5779792171827676196814959506472, 12329040238816067902648454170336, 2966810649491117332482952726592, 2836269929910048846843246050176, 1622774670332982685066360616896, 6217236538696610717787542845808, 3048586621158642975751264699328, 3508162396984296817470830509024, 4316260748848373240573957805872], [2587439148666582080624181966720, 6136639645194132244730359844192, 2065692693815686504692708384004, 15083147016749268682941935896268, 927212278759729029366546562088, 6036766167383084024762780997616, 28498121775808780024103135438296, 1548190967103233154517112060432, 899518250076405617117210509396, 3602790669211150230480180469412, 11426515387242977201545176215552, 22678683443381449415853694429028, 6051492967103360403820198718897, 8154250136921291245850461840096, 3032825077093716175018395080224, 31267552855467983111005985979784, 1703304082351954229573482686632, 9712516286790255965420521960576, 4507232388310812638547031942984, 3068319898154929846080480085696, 17749082733694759241771611726114, 3150991931270417199389837453168, 3958461551795270933631339477736, 2064137149684826786301223298626, 11739863379189146136358031031154, 10445837862134841064553955933488, 16271770085129210018781487470272, 5381741169090721535110125799328, 2181174478749016612131020587328, 2376539242853119594699636278064, 41835614357825925730740263506208, 17959106578376562064056547571224, 2754417770251554266012470999504, 2464256633985541829045606445392, 9075285688099672105760387076872, 2282475398364333343583592649576, 3839586498177927046774524993428], [7973313070873766660975165123070, 44033321677485845037704576325152, 6851359806686280923372609859649, 1894208535801224819695802285858, 3479349564051247793012585947778, 12674412530342251097878863756196, 2490669431996182487912096710276, 8504350966444692441396172630592, 1723044805273064950426340119876, 5371932715319710614951382648472, 20820195590222205462448728026312, 7562519010067481815524106787168, 3671651570760476472250810212632, 10653876767131190471279840362576, 6721025039118445814659620605344, 21856531049385790733916793856704, 2860203659436762014397068054792, 11907829630767186913127345833456, 9942388186832221882388074419904, 22095889001254881013436635196176, 1032749403940523107513081527184, 6508187052241134606400322541008, 14475545230312205379569519432416, 3027927894020941560539822568256, 5078987801826894788124719373424, 5491268274683938939789945813928, 16163915011819047684778018233632, 6004012588010098006017159135968, 13041272770707065413328212008968, 5809936038450895816633319713384, 2823496497737453114908559439248, 3074293900689190947266199131344, 3148478386245300764344883923024, 13059354343429918565618514332852, 2103225860825973736442624992232, 6629872707523235416251817084456, 3957957272544900066471905352068], [5408389497381992163834910176240, 1324969623908362123969609282864, 1935108683148393629767432711268, 7024287763595950775136641462956, 3676204719530313933153611117896, 1822146884396237051803277806772, 3873215624501410265856162457832, 16949311652996525130106999868944, 6671431196298371474927296614032, 42261958760396706749497085501104, 2292195166631690552274200410984, 7036553166076454671522983777376, 7180045875752463960945608342224, 2862010916745119873171301566432, 31320730449505507979275725471008, 7513068713872968750431234918528, 3032529208917278072440577237344, 1181333896853314069672172787842, 3212110988646926359160988802928, 41227304018076930289170485844632, 4226973842003396216017705277138, 2182277037585043193631713927506, 8668513730759829722500019186312, 23673367228159089439091850917192, 13683732965414723808355568977568, 1818721115779966804048088959696, 4435036719620242063639782236224, 5675442639625762680790496466976, 21965750592309782764988773083976, 1139641680484139928411170539913, 12323840824817942795728294998436, 1684782201298240501390499892008, 5415614100742559897618222336768, 1926825563248402099687811693764, 1011519482797897821312845635924, 11132959328319134023973515522592, 5748647784060555697448577554176], [20959096603066861580927986466430, 4419397589742127572992237623298, 3678761584521733839481321207876, 1892002226138881662657285260192, 7169863427458880394369469707272, 4791400047389584670714018499904, 2491658444349104649912990971824, 3732684110460280781717750682608, 3796482287290679136903429806224, 15666854851860016771761141339728, 4343025790535543257399336925888, 1369884769610961494664084729632, 2297988145221464827751887645568, 7546055852107783447000358068024, 6984670302016696023939712217056, 8617645652886172985015143177696, 5670327679249734146616088154408, 41684214423973872753286043203144, 21159830055211539978894478350496, 7280301195636407439894328962049, 6106034632474098414116496505216, 12695960021876117877286630241792, 2053982454001614404335206168184, 28433945004441020310850207418344, 1976050452694890071255741490976, 4148308704707373819524015646872, 14851757909060355806473611091568, 21478323162886210999396613895332, 8879924899700646562609761424832, 6394894946334205759791608298016, 16892397725383259815676154628052, 2824714700734831522364878431556, 11219859490902238073729683575376, 4000908035340266894235042552848, 2067343645507703975023658136218, 3272885315005772902902304555144, 1669117504480692709282536305732], [577647272690874441262609103520, 9729764796197233015962095923472, 11848118125212447164256104248864, 3152093448967083762928566113888, 2752582947458721812528630355008, 9737978053869139912231539473056, 3684991086098327030436501919936, 3669132344206853996584315094312, 3751820884229328741326841137536, 876615085974706834652588367617, 9031883163010956918182312302232, 12043928023862140186645454783048, 6931597562491842162148294242752, 2232956257425032541898844082736, 6377752582464792133896305079634, 4464623497393161365120200865344, 6196894696161393319694087241512, 6734333664427661164201615150666, 1683292075455949199615881691794, 4869834158255613913892569651336, 4116855790900217095734160504624, 9950587816954807113538682750288, 22778219456180133583346910648976, 10601505120666644490806017081216, 8641158614841091009298555081764, 41736134096674593527709375707408, 3985656457153240671429319350752, 23653947906316433481768079853348, 12720533698831212874058357402348, 10211207234218946685765235910824, 5739127498631577508569297196928, 20977740572015952823003232779384, 12153660759011464643481588766864, 8592485993394803696974969033172, 11794379418265991222983331000852, 4304985938779858420636347869416, 2212527545569398868184425598948], [667904767833884495280012672480, 5474642357373672077834495419928, 8397387985323969453029481589936, 5642418115194456347554749055712, 10606217642616850279318647343592, 1745776114660154602601414191144, 10194353784614826155697364237264, 634726697386621618521950833088, 691299100589196351908277171664, 3490467506890282430124666779408, 3324536747272701749426740142168, 8593707970492566303296128400552, 2581917521155167126216948719648, 12915609050067706711510198817464, 1253399766583592899046788412416, 10760090647737586380798580207456, 1358007441082327234678695785888, 9884757081611276084011848654784, 6306337500383226479365179060256, 2737321197576301969846072750864, 5373086444207489605300041896176, 906040429785256510947831681812, 6500969916567402030089769563224, 1810919528335874958617642350984, 5070423780972535712722809940036, 18825012825078757479633477231692, 25821953346001338902543960585648, 5073749939471378081685941922752, 1535675476372848650976723306752, 2000159796900400412158994799976, 16176948611859750837787495855172, 34146613527619374649704024156166, 2552926180073700219950478979936, 41883895867157427906653538200228, 17097897519183386311257664375298, 21204535988405287863752069238034, 11276865469821050450902539035777], [27020700992843710031010942720, 13372594437249703396054331886992, 25282695851082179209550856227104, 7005241857289640088917381883968, 44143928374972531481034959369288, 1452535989361570185754805487016, 13207795958254657010065002901696, 6501824502371603319522247870232, 7061821775721308940782287253296, 3319748299824388063564893433712, 2858083752199325520970744510352, 2501558603445161987872573814978, 6109082984058716205519847523072, 6445430729843334363691941318496, 1907760781985829900756007997074, 11957740372276777755947634297634, 10314813386849854967419348115432, 3966303856726132679275315863976, 5787508565041267773778440250084, 6686316561437964969144007825096, 4945306911434058003370411730464, 3611639884701397286985544156868, 4601773177612284944429666869636, 6796792629857750463323953274776, 2053467053324837678973841513504, 5919485457617636345271534838688, 6075266748116644444890086227697, 12256834145749273033785935995028, 3389527537223172659371930165028, 3411185774148655378009460349664, 23704905209600541184414484835908, 8036370264152922521149507643824, 17221829415553514552225694896104, 1898308639778385738369900806192, 7827010460965945856940769742672, 21338062429637689268312812461976, 11520980563800126445274069085128], [176512689944816443291629934560, 13580196365059653848545249128616, 25641267576683881038147232026992, 13571637603129368492835535598464, 10061975543304055232613586817824, 2488737005530953053536248956768, 21990666531595615226119627697408, 4975780945737459195893615271136, 19989079770956232589527558118208, 1825221228953341439943440438176, 4611481428370870612000680605896, 2859968211533533836831264017944, 43947613723120986509008348243456, 7302757591098879520277005564808, 2314404308902670172581361761552, 1021720566347605427838906882932, 9508757378857797279548194407361, 16195278666152854215567074931848, 1905159943514538908519985010532, 6790252925034733093207359617108, 8146487629976193916192339962272, 3965705555125586076594867495664, 3143630876809687214442003668528, 1284682318431546166226996103248, 6582592742650956816109425426692, 4923245522175375745836721331524, 645731589380947624154656438456, 8840544800946928648816208811844, 3756167285051404635763975426594, 12287992680078719749217653056872, 676060197054562131483204548584, 2470055013956888017615692688802, 12037622942417722919967886428242, 6413119982434025019340292311216, 31704390984406885366081084410256, 3424720326766679678385936309848, 3457333192765671472690393915144], [168937711879661768408134049280, 21713924039572750084765316503808, 2597540529597142220122871880496, 13395750146356115517200323969232, 2519593463017327688824333319912, 17007343005325650131845015777384, 21386461866866904063359461319329, 5339032817781380526697699432568, 1219564123558817735539153936354, 9181938479370822946181415367088, 33971822941255203510290636890448, 3984147528919767623536304781722, 1253198824630916247639760129478, 1970463395394087262556725263904, 10503375854633531349785899841776, 2563605314822136641805308183716, 2374349166001290782249823100868, 3737437465388932770226857819424, 7575452261265805279737878322016, 10856962322017829937243858906304, 47527873137716603370138453006136, 9034029219494417834627727525332, 5265775842555688520185913123764, 5641781153034602198678103577624, 2326509789539867129411128859596, 6177673193774587060485121920512, 3833774859695570049662614257728, 3970340141541208677398615462672, 5471334558998455086462903176672, 5185886508791448105169216372936, 3775796279497443751232533094792, 13468767828885382982744557847776, 2159821166073607500075122991496, 7696886450038907930659725900608, 6799162920001172456485463532128, 8049210162634439846944475211424, 14813029174330150746374788709072], [1993637755089437244479364516480, 12050855758954477018316363065928, 3797271659637385452201598657936, 3504126628419926734557399019712, 4959472039969574106663290530592, 33971310148665060961869707131144, 6673912751066428145706577531264, 12976199767903860452064391333088, 3539389412840220358794979203664, 2278911702090687764488209237908, 26245566352339345428759115661168, 4645248041545441065347823797552, 11752743407226991616611835782148, 5703872519962011459111213216964, 22112827294322011064856443729416, 6216810884237187585141265369456, 1861695265731198457019424269888, 5801943585249524251695437223784, 4278225779601889750082798395756, 6045234920105228132804268291364, 1774093569420157338116986382176, 17029638213500465338144059783812, 9123171087699263300056802288224, 1227422119936480631198104534984, 2656959690842867538302921936536, 3051476266710328224206609701442, 9487958900291702067657431924648, 2918448005383118634587024376752, 44085846104947722604707656478002, 9173586926576531868507006588226, 2208754469247878448166687784672, 1924818142091442618673104776416, 2763495043794597329866746049936, 17266672217122523989842754740353, 6174540870837966163995564836048, 8668288531716791771033885769784, 4574127809181902417118389448152], [635517796243043150601422469120, 1779505658858389853959604757632, 2497058095130072266461490146784, 11153961475051614583677362660528, 4591826932106921823202452897248, 1873484135244022467795685313986, 1975226887541246820185618140516, 16036195183219142357710903688672, 4046367465285913350227687801866, 34842662768279120840922934294502, 3585574255722558902751570402692, 9134911120220342024643778608488, 2666132163544594859496416132312, 2395117757509922429452038658816, 31373945563434456556632491859904, 8590201905686771284292129366164, 7834875888958810567736158820372, 1651157720380934889793020809896, 26531646391699447397324101476364, 889754038355014506424604996416, 6637696020073265381818520276344, 3058172627994560931125314288928, 8103474199714959910238591106256, 21624578423628680567624236894321, 4617742019610778745898155883184, 1368002609955926339622827747648, 4361784951005972284925072525312, 9232063267762151103663628958288, 606232348316766743818418960288, 1629658628535586142992788993544, 12096610820991055823320835465768, 1005081726751903795958943951904, 5314321694379997541686394943784, 948192474889688039275199710832, 760399602757513135837488104912, 17277161532274216525348793582896, 51792257493144263388306558668888]]
private def p37_4Lit : List (List ℕ) := [[639665350170027161717930552203032245044260, 518951458764584791837482636674295064561736, 282961958134296920964119285208937540425682, 516411744140253036119372189977766597180069, 465374028402903322630033450491489325516004, 434083839935567533650159444279259430400778, 702814618276728887365272197665764528707218, 589487780710773714983441417667677753304656, 624856682566649946947691085498398671485768, 1102488540167179552709707462792995542735996, 696923153477507308540738881579637938592616, 1676820968413559469557145903927790509221024, 595646472737670103893871807610043663503876, 453425631192421794274899178244182952948368, 898412387319527481307861765822112865964192, 961777646694801742224901069694954024704672, 317027831356456612890165210580782454807256, 506899918757095519089417309295975809195208, 428352665221707820158250539112015013393272, 1046392656501379352454137101707790336154668, 1009917825287826359198701322455518404047312, 312025645189977311494802394925453882838144, 371757180937192937926172451264219749829988, 650476795043462572802221207149675279043108, 1058597488359794557968966111408143588318632, 379932062098215300477398332700924395062704, 759324396220719618128121185155329755845376, 450442250640512252779383687250732059133424, 688890103029136226817920303104754225215424, 202928366043400609283451115326889233436912, 430998412274924434658762173924030362641714, 451035732082863583585124155449607796332192, 505380632091472196284235542497644256328432, 309149805727618069459058692706291022353336, 264575879965807867607454425386544296743176, 525534807035705501349150996312458609604208, 471002482262827453792822977359561232429224], [480368231309685588944498140106292242771340, 504971222972117771921498292733013268127424, 463674969959874612985994051742617441801488, 288379294639232611134049410423646465822196, 540766532706138040153796701528660800256736, 346117729667361821908347029016033291377152, 361197044004128511099082052935013778867112, 513354815575141816299991924303798134365954, 274863163523846436445926178957199185405312, 813475792364989679250910431015452851451264, 482199057738582077802547834030030673872469, 726059852754989772091867961157360026460416, 333919724243174617589509716227564448121184, 880086155912694094333187974369637946506212, 580942760508501378722668715930373367699828, 1471385408155064283702233173534981544380648, 207857929482553680510231602668095134129354, 580228328528889440290610797465030544492272, 456793816662835781702809026786461242063048, 800386245912908469942513628065541717624162, 689649866526822353517383057994081907287658, 910497494653201324621376104473733521190496, 637375326067621540748507381873083317721792, 1858931256998833413298873223251868893295872, 551050269983416622554716169650707897869288, 504338792129313799636383219725584992039536, 1535477221823071201828741313791213581997184, 384761475056053833793802147643902431447016, 521729550558583927275096609155161267007516, 557339117000500789693110562196651744727808, 1141198423353055406697617161894354907347376, 369418542692240346205418098063357685731828, 289597546976241914410599403048372875609988, 386256602642837203106640550327059191271824, 215377938286373102974769767125319861502384, 376666711453735278778389742991591717243272, 264050984407936380956646408209830518164216], [129832096462671388759834458596960943104760, 504351528034245265649091596405488451102036, 463125240851151047692617186571973662883032, 478791896142934629976713300471763327418144, 369075468747164540370074806993355363465204, 384102428567716694688684423684262411271428, 352685237565798598746528435949975928807368, 652588601663330056363426588931466979253456, 597184063646692361473070774374333101157168, 386325095209191984021986580659834063964296, 554670340725165468176029233511133143929416, 426736686595828934009035342299231722766224, 642405713727259345222003466675384371566176, 353910334762971432316701807240627035224768, 514846587668249964921015177471686536285792, 297237644276779912078050142050274334600272, 890108786709014442145337590479380953101056, 303061795787937728472950524670921535044233, 658317773737138103116986294924975380918872, 298677340570876639348679059408760865281068, 733395586582452936777640653653344534789912, 1168978022141989437807451934361653910920594, 528879822117940094627421815045524421052388, 698006863677790553320292192569088836401508, 468865196296253469320743109992574629767232, 569230335900414549419744626255718977096904, 202229912105235986568469177654312354590176, 1137656062782488605445153506293114504608624, 274063845919319762780183635661757875233124, 1072231908021608287041494064839528596979512, 406389423365449791975596338574295999378914, 344639587518599501225262476610176411226292, 1352710710022843800713403094275716472842032, 631556400234431875463610558584081426352386, 464953729658378536343963992893388885519226, 1920321053289025369217588466842459725907608, 1068602076146207831333509128934152743239424], [344929458249064681549433558903614860590760, 1089119793293516203038375994554454615750136, 424055383452917237840585158270386946980232, 208794390949478589390483614357224690720544, 456176756306430771164387945646506259831104, 1385093493289061823328190767981631716187728, 290406006319855897343975311496004464335168, 366625972429432665450548364359044243187306, 289041294011926783642533251656531856699968, 359979979517960929815858734349706886520896, 2174127422527880434298977483338948655321766, 232287954657675098443824784595174388007874, 412674387712503207216119907302804479245776, 558787761402650448623034580462631086700068, 474853568861163853107188053092947923411492, 678554154703598465806353300400830306561472, 360594773316141336126771034619999590653656, 728532601554617807087524050739084332730408, 551323348825086265886860286133847811695072, 590372892209387782641512003879993069763868, 245957518433142380985071703998518704945112, 975031055812163986884976771494260774906744, 399881989210906403043092881416848258477188, 723037312296985370117418410877087128175808, 176591636649448993630477571278138224625057, 309035468129371795416649093590738141355304, 944533753596521384500875435215483382189776, 1083857356495729277748277258926632771459024, 819030886027887530131088589957588505916024, 585499031854007134148722487809710269447212, 518449076960120061995401399118281185742064, 197395743151651086374576628391244729036992, 598578844963399331902794507530842110811732, 1320011052968465718929911237587095634789236, 304729737398514033824903356091010246872576, 697188480189192913566067498862029654980658, 425604859504691241927502546125802508424824], [441978705143113756889408788058549733511920, 807452754474873656724846295327339649771212, 1025963568317897717258421561238400382875744, 468717444671478067893534374099331458099848, 398116426097247415305944466222493636110868, 468899707171820002750681528229441147011076, 656814277348212091838483515112528068971056, 956297519003527801406108922848830546077352, 286299826183917554535223776925032666612656, 461089552832476699963875219557608494035632, 472062928409234805719777394056391315132172, 1172209380343675574719037963833727872080208, 618591871269909211463271848588789720951842, 722454507319764517039231848316429996854356, 267853925238439998970208789446218962413664, 350083573743527380190609151052563170217824, 405619746804672678078441683405878335691552, 430965788435231510962028091414687395881136, 686237169834298146913150574319902467274024, 415856236278494803082528503102388830616456, 648497295720803267548178953406192468558204, 277642548379743473024015547720118147831498, 2027736125584705853891398637393291114940896, 298414862473595011978860795918843428830436, 817646882143393014702140543288037230165894, 627746864851812056445045146494939064566018, 585592921786327190352354447919855768023592, 257257369129985845460415575624184435431008, 319580052899768454837498377776961345915008, 552284585648474556414200943117914452933904, 451701887377090765849012695702847205598688, 837655002395573376134648572716033194410289, 357042236846631472346587279263020538623744, 1050091572868739620122481712056029233500912, 560656588151789218484813013843042898666192, 603965743898514400189748497865593253584136, 513667748153787957444130529149242785279608], [128638633948077010324889285740804721835960, 799305951738093870693607698375958211423231, 1201486756417832076547043160304316231423122, 206090541683956717183363459364227729450424, 799876157986642955655041944053778312949684, 236510163107531436988341170032010273710288, 169977606538277249129050298550682851886528, 435606953348612955824419937152157668248176, 1374940714657994738805990006426366740592328, 418616432909259940962403534576163945954816, 363078697163625061964727586136251293314336, 361737866084740509003518230853259479125604, 237050331059645041313565862974115413687296, 1231831333943093355902100360474059545836928, 319011507457050205840045489915724142953332, 443545164759241477386766220515737515805412, 914982899093323821589048136177502565527776, 1126067454080225535115161426762931732686568, 299311983471240011335474443740947077023512, 536654719035673869090916232598434368121728, 472746014353558648065819623541219134649352, 769286012582266210720987096713477681470624, 425632884361491181099356618254182611201448, 634576244526382443059642482333570113989968, 416187102964531623189184544199274662235072, 850493804411010792483691753529534877380384, 444862836036596497005168230996192525057546, 710922253994034402300507222942645772223504, 355293289153506570172355847464787334355504, 786778474471012737452223307363112744033452, 376007560129271169252697141890005746392344, 456006177015059636439068271478218871968832, 817123187269740261038222132828062854808372, 466467908472676906431205797010739865069956, 1985095039933995274177908187379750674250096, 309791240461563098068488531303393163256818, 419153298611713635318344290459081963150304], [925076901047635869044987035392881687394120, 285370228974722095310876872699303283063632, 463778553254736214018384806170366322084284, 392511743816749772357409597385463444325778, 818386385886297331228600278320315681096248, 217738523182517482474156816329954092871236, 310721453966533936537471065158986648190516, 971964325843102664178618178558125271444672, 1156231346526637911386204480642448514021241, 1714617084432377961938623514198249910572752, 181573043355814622947667537131320441358192, 423263653566248484040849147902428071412488, 428084286038028048737013574935649700907562, 484551852267818507840853736481158638926816, 1391526857585618320152463504655482364011904, 419813697029336379720778169206147258872914, 460206453519428585953819296236030509877122, 160877481910002230033474128107663409620896, 246842929825651616048338620840960848264864, 1716518958340941244109921928378833461587416, 296770398072703034737880721769215596332844, 280611101188136198210640338991481915773928, 550801947912206216633908998042790566127256, 1019662652807821392315272045332108130218196, 640514700604479716523603760932640437749684, 370303485247994961726584329502747173891648, 679092813992927685760972106012933711869312, 402201527899453471319002400409406634581288, 1101062311256327479440008941049281951180288, 211154373713840520730359778765976905023044, 688541025021078192873435367788006922777768, 350639418095116191400158174267126364777904, 752696552616701713222752874532827492977284, 345578113270374660203561899905405605442832, 240320911472619351292096545351906668302912, 770350344411753523802602833725731013838896, 430787759278815338676992159301323766280888], [256631060792672714419718964414197153883120, 610024567333237510180700804823447665561032, 329897012231287586111755673511718069230584, 712501910359574242836657618280703453999128, 253778626131614360806452160654024227059848, 658368805913329337261926018863380073623936, 303749204989456421318412436059925856609216, 501570789359026112502718975734204545605072, 238872147164352721091920219401481282286816, 318790679157644162017564877459989580804152, 895956450501514199619782999231778209262592, 624717965809715366908353910137939848791588, 484881073780820789138781642780523230279712, 171173554408292257038434800748805755518016, 947482295645121118476919532489218458527204, 347835204906952084625448344396736188239589, 392685977278630434039242886673090132256272, 301976802165856568827741775790533618629346, 526012536491215752748189677645706616614664, 398012778318135314363749798525187463088616, 1145968983137515497499348069367768984058644, 1886475530929034831178393035967822264868528, 644520097096407249297472995337019424341456, 463071282165384461715795957732775446950396, 734810195840123537316253557938773547225984, 847944998664504081717382110699714557015248, 267891139953029942180568621805907010668962, 711234619388245913206995815248005572122888, 442253939523165696690700963511775970351888, 1741639902470915977211417726818371412172594, 342995442717514468752888919692136290519118, 543193250278015714663223188188624350805704, 398721001080338846684985174295932106833584, 1035214192638402945208816893630475642357732, 333404797432497738780983520436857881393812, 924462651201365952039010338673504277096096, 562023729977637018451635557444624248397488], [86151447426145895387672473805173736558040, 867530442629767541073356423789883939583544, 580713642818095195093156465091630078759428, 540612895521255993897718707556560237050426, 642206348915335544365296007925003933556416, 431195536082592674528628794670976025322412, 873984462380034287450973409789926295658422, 377360137769223404965130932185043321073474, 309915440375917839064811221546644841193872, 340670568191579057368614246005229966576584, 827267879084090820148348207026565314100064, 477824790564668252457221646246039782630996, 369450433027955258085813939377028235821104, 681426083716967363322218318362821844319272, 282203441480979531793375058867908091314468, 553935787491758024568832302048617323741888, 403359372152034930603116552759379279422624, 560812105174442021247398360334230764835632, 429085045687423609424984050319453660536288, 436246867915010396265390284889814128069472, 1075046956033015712466956837481666807981448, 254994951225208297987959908081178355056476, 499454399771004149188938025476745610558377, 212099053787586604147053457064587522092232, 348002200810417100910881737613430261856228, 872137761072627228314987316684662001975716, 1052702698236600437198399942224195666977104, 350226769422043283212291266625112033228096, 241975812114489792838857864648953005901096, 257323977440749490648171194993710426734848, 699526099349326454579307861726550651360256, 1480403019328513069895939120295116114165218, 602568247489168246363598958182136157332928, 1672937904060525572800610722846739918724944, 911815898916234812253315824033788531198304, 966852403574864581070975717025183531611632, 730724316194896451940042406810993020171296], [1478492105856111584179368652548823945011840, 479689238704691799871668994437793883958224, 794577450378159905443344316678073345818588, 302318108083122425482611545311285682322896, 1384145907075734054000604632243139848042936, 310260065935015018345373293620697906293052, 355277556935504714335749409440606753842512, 779180823873846226643005531561705285871504, 1854005432170096666082754965800480729496962, 525014477054144995034564588353077676330064, 205627634286203338674608857779298456259144, 362979055541715450050692545097683691477616, 362759576561051949690899468797415315656484, 772427811927054728632526064298224396894112, 630709507723236792468731930655783555024928, 323333243367222911650915069211190001299748, 712019086618458326869032700340429438562404, 240574316578926254148463209244318409385922, 272951273296742927029055417519515500649648, 599919157364872857772975832308831374538312, 303065365550400117418145711398059674281258, 411257266262622300092536012583539787974946, 505908168176434260779916421574760017803192, 412503897141052801042087442032152204908272, 340690432044189760672466400903608962618888, 615625407092695253283313705918454723110736, 1053412225313041428994581807223205981489984, 414389607364317354988791047447356341359216, 692649735717610372248467917618080969062216, 343993167479414884113783558100285017622033, 530194157195236555185259310049774282169076, 585501484904575857868577156055388961121928, 1133234938031687135336786337282069074862088, 558745782074697481291702073358135068305124, 411130733380109330545577807869287738377684, 775649549269379090389410735240539716780672, 466531450903172016271995094509606698466416], [126404828697935588857272899453352938363280, 1358846327149549468092446130389561627792008, 584363177343951349921002794794542395379896, 693481770646263994818675763240356471240532, 555558971292515901441975978070367871780712, 742422251069278162412286536355533099609984, 1047418267029870827959432310176368123263804, 711102189024303480315994619008881957939268, 572325168291969974632314717141193833150704, 441478035749137899082697190113304500080288, 1426075332509322637726371745266526159738648, 365094466183688528344640043054773640104272, 561472845029199138516525462651517698252928, 475298271799451505108008172373701828938504, 478273906862563420927993137752327285487176, 368443776049821901457323720809930581947616, 713397183550655991583073585260285601529568, 442348876047971459325882581571691395221024, 424801878234204033216996720638535965928416, 684386455476953770926608701845512156989904, 1780858223168170967489743113184541698497536, 447727278214819260125833024105381053469132, 552165548605519823511730361492008441523114, 299752665178738875809512752830179351827224, 347567532567701298237351694048729876649996, 450630491276178157465594658418913405265812, 330934274260406460404579752668196623054928, 351788097919375542141776517713106835281472, 378420809057865570621244656993029679387472, 377198020252119590060797935709484142911336, 287380754922666216378381143159700119297092, 614268624766750243616293777954704784532426, 1029700743740589429876946593250453830876896, 467636400506763627987503875637478019754308, 648673227045532692691643112438847842704578, 476540189618041753037863262239180423084274, 686508338092700382806026522600479156194497], [241200346234692627700754073122447573225760, 1225523156436122117394892815360777860677136, 990224728696032306123785646555954218499232, 466414600762136064328131371142611662663544, 937972798221554469869916863061157747314104, 316108790159915329490499828371418472058728, 625170065355616774795357152276974625216793, 1055308836539677887211404635483384538573056, 1060842528168199108483141162671525292577218, 251978063782951253277476449818633699462896, 517624768761519046129635735651578239750016, 456400398944967345802070751234133047970874, 1036826522584844682991636930424391387811526, 815187330141949924420189626356765994603568, 234761321043677142313480984096688557892992, 560717936310001633295116537489484396047972, 1263630334827519628275360500982607118753156, 627863005144630785421681506549322391341408, 329022641043249418862006145029032581559072, 622688141253231699225601531557644041142368, 295625873984994358662034211285029732749112, 274640795657281665402596849147790609787244, 742469736706808986818638288200785509415688, 211805081667554931176985719103905969076808, 535258529779367950920144084180365349800932, 476734513236330432593949943207563907243304, 398413546242735305598806690253174656151776, 430736498852073387533278759817913905627024, 380854370179235322027359425696190260049024, 398024633212994889091460073640811750178712, 315290765260308289401967100736723844930064, 302970572067294950368308006441305065573492, 1910979707107423017854959261334534686908232, 406346791678141782589229724046647661153736, 830111535992570148587110613815934664367076, 399942868729800550703868699350125071947908, 355073062465143712187507866917344324949074], [1573833854238173913070791566741285607747600, 100549887865690519298205119926385755335360, 154026581163612160868903484860761746355320, 171244526393627758759580006978880922208940, 306438493004008806679897487157665837177040, 932685533776843281005216960416014888164280, 331387549556893101181703504501718114276180, 2981884755889926001188119356591361268612060, 522139402067511866692849978198291197601680, 1107934671609918735797803228539471506712960, 78116027848752151629784695323480797154160, 749223957548383170571380193205407321647240, 639665350170027161717930552203032245044260, 1503423906435399682278030454933270210914555, 330008870003777184873472182289768665652920, 198465049919745592894734951506355015350220, 809982763815787670836672587721485393910560, 556871145746637494031341300615705486986080, 1776624415112651285261164386473976072078720, 93831086896823907072099835728324584035680, 132695457115545649818777503811943738689120, 560319013542432139789087397744556453523440, 1492556881114679049791039965465877686767630, 741919808343792933239243299918626196855080, 385702848180588186523678100864468794357320, 754940959394872662710845988139652588697790, 189967450444387089339445345571648335275510, 305891374239156698312375815484579979546240, 440374008306029646380786318888496667416240, 280563174102019948659021069513242640645120, 393984582523928986469350065205488309071640, 383928481667188257882776440703757473137920, 211520029506386296515303140698385446240320, 147526866164123970421677171333036150051360, 415371245411835529634666270085692811269760, 128675030621441029496094878663920653286080, 416470157489949406236494958406663855254240], [460375540599016376877227430894548213399040, 488999173748508974242709722104320394452144, 325609192668266187419482526239601129941378, 538505378221397557672292936771113245402326, 449821194011638391479451047733386438076816, 561583706195719762003876121936640616482712, 334704177201889121839719058105705470418972, 602285378423613070769285579276549377962824, 681235457985627876057898564122968262460672, 262200737997210457221747430925464183351184, 836379935297076407999449255190236249861664, 425947577532733365645129443863722355110896, 584506432280761305538584927835155646173704, 951204046482785036172625787178681131543572, 958694342653892304905570868299234033071168, 321974210592088580591157312464725070619088, 593965809269639548760763540271577927350724, 330227270762067766900514765201701819688932, 295198871546704639152917413863163010483488, 3043567253107476972672698522059838038466272, 496707760875158329238768216118961296478273, 724653793621741312681273038262924477078376, 458687994730801656683882464441888229026552, 316444309445398695006085261834384265708032, 937916019016541192396186483019026649561928, 684374001383208320757983110235014975933616, 374710007263112789255911631473343521299704, 444005477427251861951309051439100277631746, 1789836756584452828014861541788440144458496, 412676194966612705824774647652669437356048, 234877716407948785617004230472024106511656, 407179857207126734508634119432417860645668, 414719836458872547645250249492638526706128, 587885876801462015380213524999717306673544, 272327443748282369161489876151901867603404, 327001928897283269701382959567084514144932, 369754535819179809182232903692810345914946], [276000765862137869560937722050039868588320, 440466592173956339379746046499294014290752, 379373599330323164027559962357126701854224, 567282471135820385014848494697714011228008, 254552184433865766844857327226115817043678, 389535760451715996581085795314852369614496, 691196528524138199730192117070444706243576, 333489649264028432306921133525024947750692, 383495738079779126695201363657359789589676, 196438494845825316652517473576885762129072, 624221833471226694637339669490506007284912, 789141521621727472997637094625440386849568, 464717945264912993544009243369385253382232, 617162346199795604376142790409246925356626, 542938559116496793171281392758839475088544, 704034427834049195505067699934596220224904, 381051717098424068116297127980391188387642, 770370311625756035047956167615919138753506, 231917740878770116448887298214364485915104, 1619767130501663627042583363092498901226976, 572732449825357875020265229723216015172384, 418977063526405349369292397198987963621408, 648673613588939263150593833062633828203716, 195405108427659401604154510985673970440056, 807478928581011241121202254580459882263624, 1219279102258661744497074970536768630226828, 469839312799189469848837203240116677462732, 533658848014093310318775845537790470296993, 955366037612837858415995949874771102850368, 335537285482157091809341661638905000159584, 837029913922394767013017348793102658349648, 2254738591914872611060758691055898233172044, 364290339041063650759317318426056885007224, 380463823005120764062703625354748048941952, 1163425258915603336436294931758191433867332, 224806315283083305026065260638120792320256, 261887887319684689735585248541192853891968], [221505170334816396993917540811226546757760, 380958004931329576388111973853753666334336, 540279818229246349308981816069895325705632, 1080972379547542119962977872362491022307344, 439944941614892204704093093436370538219904, 360503829319137921022478657765632226814328, 1725303467768521031131680143108255852209768, 441349340723271916194072297621541309639256, 370490360312699790159385626594711422304568, 797629753964041472281244763614286171242096, 477366511976579728351345030175788005443216, 619832981240154509558482867470868782949424, 286535019284576959794907582805116467622976, 184320195245266116703824180700447023104668, 753486723464199374179618408724800072751392, 453530830521256807302205719324991693409872, 686620711810867870426916278253260209324356, 449123285813574407586114304495431019635508, 655027333020406043119258616111595475334722, 190943235343162500109913922002778772955968, 669440798936920010072643822163662102236512, 321070107350505892531429816481367412168544, 830719408510284125818586641165942409255788, 676458536980983074311725630240868480303408, 390790116582213376724353262669828176554832, 1201924357078542875207122691339390367286604, 296051619189528406339696940913568016416976, 776231136607421452425475106043779356488074, 325322029070224677583553443861200140643824, 320689059693152001466040933703859940526112, 656162522230642720471430227380259327694114, 1424697759912318590843430859782125689915642, 462164917865361925127318547679583898202132, 297102707643747884705580105221241540035936, 765901631993538595869153083430141215775401, 553993867261459341074196078913744966914508, 1216300725860160881079077678118875772565124], [1711834226784649131234952353054201754349760, 274818656398565718093957690259855488681536, 254506584655816466558379889942291281332032, 410593237072520363507747295113150877806144, 255303651331018591228586124875225762950079, 1120895999992781616699837730181859443889928, 588401096347925957250144035395087573508368, 314607504242159591877355215643545262224206, 357235544511008273884466691344432672626918, 939214949380367238758717770919284269486296, 377112119160674602910687292963596489556416, 435287786984556290886244402744430268894224, 694897423156274431294498139381133470388176, 409095699264225950747247318281107336848268, 508620296391731200674314761185389857774792, 514371324508657009098494138200281285044272, 287205169496731946227112841681357391930556, 854371121291137513424561105217819651809608, 1707154489958937212138897852884951729397872, 880732388370604235146331290816485397749568, 394193160648467127985344309330937489618912, 761084320430177652247897872927618157497344, 399879991313266914859357401843460711585888, 695263841990395894502899139265865196337508, 435188514476749567270443668480528906256232, 663120503476684860550221954882504437134904, 406661495996472191897980532446563208069676, 507100136630025030694885960767986659234124, 906565892627774403711177161918811953468624, 443969539791372050007057257049836589518512, 740277743905649739808774010752126258945664, 1160557140276899411109106521774661759777792, 360854868137699322095458004334981300172282, 335237356773915046991719496152065807463136, 821713555871256068056529476401512869864976, 196261334852619381855475489288677159548608, 176556530732780921643483366709054686307424], [1598932241592400378778734710988687146127680, 463065819114440322696220719848854052330848, 406240205346135263532867248770758027814976, 707129215695503308268305568285319209963392, 235773866904537522006550489008810888619972, 516772909565417530762546825380736337377304, 1277418142534354366136421096653660579877224, 390571606407142109555681007731719125842908, 134978596533157409587581959072981313443624, 270951315175917479973075178415088760494778, 544996568832549846180390328229994802014688, 1169317749163822786271313051761001788295457, 477669568049669144890445995363994081768368, 574519063999937523608808824800551017185424, 356747202283169603170703795676930808994156, 1254537799165136019712332448940718263733296, 181155499861830225435303614173999917342208, 548322416596537918540878772154841851565044, 383727269194385293082720368481512373111846, 234565377075892361004343531129509346203824, 829752374309309775710465837612441385314816, 274036444324114253454408644345778744926242, 745213410847727116567527539116262338652834, 162056423284482717462219163099308469844744, 662951156533539126497421042368285907905576, 678950260892419628362014620077766592583072, 927422963609675372105047771258291380485368, 303831293323469457908536664506919149598032, 517310712773713767986918568999169338389032, 281197516564981831766867450604635313367616, 1689832156645907014929500714516151577328752, 1120496981375708771138803467016960311150656, 222229413994918716384044620628309783754476, 729118627856918651826689863424052789799648, 642762478550447077671581043654302048950768, 422719639012784068645595060534155115202044, 363470910240495165317477957780220477689932], [470827123179935156334100105495547705938080, 292983499305957666637097987483380254964288, 386457665354134322112904563828855037720256, 747932438565684408989557800912294189317152, 449383971936613991319097220487527793773632, 1678247803520436463159477944513082123622924, 1255341890919434458927820073017793207897944, 330699641815134277757770483121074337395648, 462933961514578126306613116393517310718844, 683199516846452342485120353653886156114868, 357063246916111265786961744929487260538328, 344925440508948843654915739045108931671792, 882513562570344271987138117676970206317408, 244066409131471963028752029092640344672144, 501422691347469755404546044953382341777336, 376762073874608707175908007518109213448176, 517208124560412674703757814168529200676448, 1116307246536217176962181424865326490657864, 716052506915976553079666187649117663672601, 233836152019684984122472512809904510112544, 527134760007417074390988179427441885465296, 1086575188024781404108105721799074610266752, 473595869024746696967578734769274064843104, 834505926722521886899422513681906422779814, 235080606136263607255234501599626239693856, 683362692054883284753558181768452394692232, 404153042889878994089697836229974843036908, 845258759294396447171964702364789161538492, 321861918808444374438896850285367187201992, 624170599858803831141660033085743478622096, 622183710190175588150274556515326800513312, 766443831467162575387251431971331464076336, 555024667557391117227874862873490128816006, 394273053092407956488025213297242176167088, 769700014331759337169386836023063167381808, 422398551233344429737737571156267384588614, 686857039198562911616828565948774726358642], [763208659437312159050730040284437626100190, 515580412635058719506961222570609219946784, 641600186321681799785710109242116823659808, 493278928366229058742587530262690218227136, 530667684088916111207331817834946801259776, 572461176059937661314631444226794367638432, 581259939679021475021915033536637068537792, 411169289230808437931217950786390877218264, 562652394796261188174898661577836118833992, 781520613398990086971645212589832687184474, 504610607656119022747928105883518985242504, 231834280850388899354400257147090026578656, 988670670164558310217318942147739737338194, 461223878266617353495675653550944998424642, 627636220088656178025893449684980192585748, 446530161092557648408231152705138906401368, 474875632903904791523635250927107469737664, 1815791806680200890604267490041209434112852, 953178826180216149675127967796596195847268, 434917105963738586948917645791896011320592, 457789169241627069725766075134948742598528, 706008577254224605904950854262260083729936, 256657326122333032920535857516949817992672, 1142631104879628595850334591386796738860452, 254276087826166936775115961153658262914608, 286792774593063333763571138106803984180201, 649726258348373228276795821594713557585444, 994623803104485783524178235050631618309256, 764912444275331212570995487982219210272256, 541137465958021033351651564649503647225928, 700347908222935637598026400924628879270016, 190137396599862658136374414230576406565248, 669031996148152104151571342955028734105808, 414984157208508708637231935035342786204684, 701205330099531326135092320129265921196144, 348137547243806230963201152001292607036352, 429677376245322899935927473709545652806956], [899473256356303213040473452292232583542880, 138216662860890616575933586411856572107568, 128867795497624282476170232141342693127616, 1098924138388727386944198260310849928490272, 130880831842682117186123823110630364715552, 677596020156008839624432549428478222591364, 687659013031580671469808418721878162152584, 160249269112123441614537818294241109375528, 185075774225256063469586792306147515102484, 579429340540945981062437908305162466687948, 411963064158578702148621696215612319479008, 566829416532997874657130366945074215798312, 1134365638697224172182644853061209539067888, 251621043550844745812611159463056946008784, 259860899811046808505885635320716793958246, 445138134793162069889588754749031086020736, 155157459220245493436294649240880687719328, 517920486130083049604358422427380653505204, 1073199709033061699236669961744959335372536, 440769861516105996337643016049207112758184, 643910506403966632448763656436266592675056, 439116502601896773483064169419904535215872, 201412754314414557089738619825341216607344, 402543518534576991536705862630335176429154, 1785983593606051365778138741510908597579716, 355096849022226869138864354937257100725152, 297306994652246595235469183759830613476138, 298918860285265388680915478442513567993262, 464373815720283803093576585221171110268012, 3038865090783723433754911893971395230544856, 397594673318662821201092170552790365526032, 592046869429429032274949204304839807698496, 203452112420882180897457417413665860730241, 1576058859600163661104167530223478947008368, 418102057048742030120431374777171264661288, 802353416488904213506758762016631250564704, 440410907545619352310189202429230871764912], [404749612789300497997382115581868735972990, 722732713588262758100848413798386449349864, 1290366623368812997979016064235824700305393, 758390883044743143041528584547312254660706, 1946029195896662298189578125934148457350146, 215852777222045324574063919799602735044772, 729410664392759422155551646763358222289832, 449976622814003829004666777116044985138944, 1000875971545475613918413214574777217787532, 246388466294155904709843671497395951354104, 309690177115280974352690420288535433646984, 398144537324284316985985585433321910988376, 697127632458677205216723874228326131874224, 623869418085138355091537616077381460412432, 203499382650351566383683936419934926801008, 634579305497838640898766163529319774021028, 703636206439972907884558554800283769776344, 492535943194244351413148730951081794244592, 316504128162742636726039417078758481547428, 395617457240350795135701537743293607986132, 526757538171203213070719838705235261669888, 370068904572877832696751896138466263878256, 336640169777626083916355351121530420545312, 406501405864491114606631430106812853574192, 984041478735928875094821371095438516845568, 489798104732044435205595643829219640314696, 420278445204102972698727196745576301105224, 637215117498051211412510944127429017210976, 314058912149037183491048412764196897805226, 344050747363585923973481614920523459210288, 948453519052808273587367257191134902562936, 480136893372636710405970205011852607583008, 992341261200795156747796545207626079160768, 284724840954714291158813072919282276645764, 821834085061088800510227912960781645282424, 864006920181064298183304796924370563800592, 539859134215389010410493704244246709302676], [799930353673697901305225290570245512852640, 551840256979020408305045629276137082761104, 813164840821715799487984116740550768343648, 475385181178599710980958926820397829074416, 1227651192908178577858485845493572300044256, 285566459189974620327200900158449486331042, 868559482665820610596807031186641044104452, 399759080188583501427030050753757141242984, 891224879639625858033660493648921162994152, 726301366517045775374379276001744382676869, 326051036453654223537632817654075771824924, 650831344398716502787194288660861305895536, 349587369192242770942181768087610314263064, 416214141163117711895559298382692099675552, 396694246804866405982489698646828500699538, 904912559581530348027269472904084526549008, 1672613708057147663951878158792697577069384, 343447412227168961959033467328493095494562, 661979722051031097262975639799244620130658, 277436694555845235702497791027930907543752, 506016148148125159287963870276423072002968, 211067571723708325641785316830583592421216, 498056274829799005350254375192993198889232, 486470725081826757452515607852778431818912, 378352548357095165828430298236300543004948, 450293226262916215914628375857689299773056, 604529674495774618072714373227696989004064, 406615408120277038578668612392474401866636, 339528982348993005938571113433978454274636, 205204737273663144987696818561458929947368, 1396585572023587756097168311054139635334696, 702894603195974108884424852602437109900288, 429047960737610541507589722573979979419648, 400853699578961239447320641955689409796004, 458139417072395422808350160196462594248264, 666898072384578942186054534680545817824312, 1121039247349678793200718617552113527952836], [160108475257012106074203379649062524927060, 521700282672788007692302253814093435094316, 298741112352583358324176323761549897078392, 780445073017378259039905652878804591907264, 445798516106666653380542081681097225080624, 1460294991319299828052775046958365818294368, 471401732614928698712768408542608781319008, 789727896208413256453007538245670789602336, 355185924478135976298736562544757987047808, 847418070810640504356377080907266856446376, 1104642920349234982883756739867066394709096, 542526075316414753378040900350584797558744, 618792576087749369566594462730118037635656, 305931813543742469107340545953001472113408, 1391534450651440383802106360787179364465952, 531508341773464798417721857506330197213332, 466741798072383889182643869013429239308561, 421201344555222715361980398156389416185448, 773608811914736953875897475918840183994932, 272448818673606738760474347497026424439958, 432127300067577769557478300377434052352672, 806593639679973504185370148505604836124464, 528303436663256882704361036129706953876128, 574310078391283551078957270591470521052848, 293165716247780045340259671542255820761092, 238709035204956954550917343738881437580824, 513320632248923576689262889617568917679656, 419019341847004280394009078230020524585644, 1581080341636415156290089851414652607231394, 441217767758799201142253865137510635715272, 433259664933108368748397725165487167146384, 202582866013350681715360001906435328540202, 306863088346380874821679523193491268718642, 669349766095516186265813172948317565276416, 341978614646399096702337649530052673613956, 707383267634375767137388311699173775609448, 1251721614041603326885058437921372896762944], [322757963956673728970973571815988235599440, 308257429038806159771904947326781268315584, 501474880794246719145145775123164415005408, 1873682399345223034760775972504485588012336, 786021473457454298898730777465896119242976, 1043453800994590020534473181565793772192082, 832614788258319111841570630389311536094692, 273477326904142634050011613221009067948064, 656229466197009996163778899283863922089642, 682091490366473739427657796637641826233774, 565009722056233682369241992502141065612804, 903919959624811930204945876376349372802856, 676670342875139714160619111586258956127744, 275201745290310851410585293517614963142792, 370972838779702057227920786880088756256848, 681287205236600069244816340614017951446468, 1072689171914468660286129921263572705077464, 773925629220683228982834544903583481641752, 683199516846452342485120353653886156114868, 197801081856255621148843428591158428544992, 1028540639505921005555014956590878029203128, 675682881922583595695945372590632853180136, 302468153291894261584560096645082845613072, 642514988048401394943436221348599507894977, 490164290384826900898869155474543420340208, 441436012656332147957424796453178933450276, 449527807709502669573215667657520969973744, 640546370826523151751773013473163719183456, 223548845286011372647225057219755367458956, 392073596070801315626327477187254905818028, 598196991121375652766011268189789316466216, 476717782645984016285093371201432049843848, 482443080607610203314500731111118653531408, 239126414232736444227915717626274011237234, 467037760328885709501888614765902020546944, 450895066398389330958689168309917828562752, 819086283181172152556374063345028397243656], [867733309511863164840729757800551206082580, 452767432989097988827837019315434573953988, 522178897347199093080571062325653020751656, 363224072868197301066759206989901253030952, 296982728374418413784805957786510681544432, 387976118750353363015890099762781333541024, 472943736740494135986475893955272672549044, 702116080076565859209334979054657244251848, 429677487910908419861072030949764525454944, 871322255312799191439974142749290505564068, 379130243679006584142430158883459987932778, 1310949843592482623581798865866265868351592, 538007352023677846419184973858167953137608, 772173034803416945087807941904350150850744, 556986966296932096238439266867196009370736, 1933082184163739444785868542591619479922576, 352751097560769508749409800111622782210148, 1053234477124086819522333381671710714404464, 799255216644425698478631187178229737116376, 625286697924589803609491060813680152209894, 563353501895379485911502292629969701210196, 253229632043203653261099526689148601305552, 1086664786947133049316510818219913965621954, 508776807654047963626180071402899761128914, 854067068638764870208968878385617777140256, 463099769041288115667200433212166744758032, 1117100827929880222731263182543381753424608, 628556076264470948320525455675427237120792, 532465395120489849917742340624404997246792, 324347618342591431580383124002056067234496, 310146516929071330977877835873402340521737, 362891990516602692836418382757793618394736, 464423110899374798190298321517242588863656, 266922447864967528148346663827176666684288, 239874984125490742063812481922005467279508, 325826559512285473979507399300138001126464, 311218869812482468463863025393815275757192], [415855430164875495610642350986319196361295, 575142231738011208637707612554055081603712, 432451951531465069306877017184566339805744, 307647152847519366769012474786680127334848, 443197237733933313263492744708002310738368, 935288456355457990633449659288032516718576, 406880153368372523434155160660868628081056, 435409097050875493993416885265752139324852, 516564038404745086890621713886160846842656, 437230233275328018123982336332752821490632, 834070942202829956681206863396614834112172, 197536041088894400835234903044235984892708, 696710141476929404107350528864804236655592, 378174035782140318297793373207051633551856, 707503660892691520976699486008123239808664, 506572253263691986455825170710684331097824, 618284664615373215309007335112748891221552, 1010884695795284097551477860001521131151136, 564725815302892661184387946856314808504024, 376474848059016301099564489747238332931456, 434001477711526302532196226248081244750704, 1026737991078881853994016500275041612420248, 288681209032601020565350463692227231735896, 1292960052143521450529065556158127794907936, 173712604968131599908350545533464258353394, 220945789200387925993125950733876091287268, 587005645136041784548117847036021675148592, 1942903111676167382992460636172075657611008, 1167425432211452322887326322369887166487508, 618795664467838562488650591230829345351404, 741121100012396854504949779114202559723688, 141380106329610696885517708051206006094664, 1079718814194638768359837213615242842828744, 621222274087341223060789985222264702962162, 463302132322686992239618425523653507638692, 381534349461478444992260858197117033714136, 322694362247518311286805042636834253805858], [252313974695900769192354425491865127116520, 1079390966755332895566198474493660198884022, 1781424851062879259681341201840184562802964, 377057890286818905457817536413068722356088, 536902877544998818002327573101054466267208, 256548817615262126450176449730110144455456, 292250456762585308845775152693273820040336, 415018725338893555923334607288981381792737, 661213151731590566135089088947163254829936, 514801794971050611176914816065464715181792, 382928615823293569318762644500041638397282, 513667420736831787765555565071845959778248, 387949214693144187239459252143057090816552, 854181651341411280768005753541345712761386, 430781686251622711335626974508254107464234, 803562790134888803848039772907529954002944, 451447306454534326361963392152180775559812, 700665299179008220402355271126089455160816, 346367876246745517358704445790887881430144, 813656434415057054873449983290626237830236, 554593363461623880870893105941812059512724, 683662299608239211927067543687795081503488, 442920293088792767640356494137681226279376, 1008385585963561296777944253463513083481616, 704928430749112479468443394570635023568864, 546640366380581697913827124570931954353108, 810931305705369072563045440501004365324552, 447347250533315554935233651581928518528048, 492406967250847190980169865948753927629548, 1101040114884558196767559809224046937234424, 612373686588897793328210110864018191164128, 332523551894953345048396966384973923718984, 447293229628414217064881999267611928988464, 622786347748019523416374899520031708478472, 881638249187688893402766124059731937785152, 415431984108224581294342915270163925001316, 343710368408498947827579484321361417569648], [493408995515004147783127681073884086158640, 177572475495964877983747179596144641437704, 230163387588635085797639406105249658202848, 1310411009160836872821951315470148203630816, 369275555932517780845194061249686634236656, 458682890317780085832930213366316680846592, 468477810873673897807707552285115234262752, 832810517534926520219934737200928504684084, 348537663430445974041174369127916340669952, 548913086407169361435527212422792305871344, 434660401085183052433652777272992155364524, 823821457322739311560455420993169579267436, 728561801326948950576809212438598887333664, 217509961608731861080932550070163708201352, 1587305455121586883092933474970188216944113, 524038310261745560174401700404294137788458, 571858346430872001479408399216622401890484, 367844448156244159752986708564202321003112, 877091586459778417803432600683178415862608, 274617085867562515947176298916542035607052, 753543450884709579935566362067120542295168, 381728146495297014180146309084489061547616, 482895086833119521406680016431793901517032, 532603618549309604613084240811948411158712, 1166648172058891949096002692736826256282898, 235068413152796234768764237233827611175456, 302609478751411883046443373687651273822164, 607366170501581995157299067045220942194786, 270391218432562837343184509896954289072786, 1607423452906153322313507166766662305092068, 452380892875512947860901826297767161125596, 346762837017987695729209116359121954860488, 378665553307616045743021866222322492883848, 838467271235641347176061224800593951660104, 252140644721706801474967666421232190658864, 1232644339855115665382258936716329003594112, 813844203754787163232124080404684918844736], [157916542882852253653316625411944101860480, 455183463182603038533075391387450181251678, 625297322842469716892422100755903982980436, 449786528734039552440391169483372632701712, 946895955833940223383202113821989360988842, 234580372808895851416640987907067421794394, 419590169146997338882090282224170203211264, 628752218093176770441330706935163626247588, 417812782769109854541067520025933622876664, 919517873488134262142562341063247505333408, 339143342656072615537386543098112277955668, 348642746747522166441767686721720539315552, 449518387259966029820861215544790762724648, 966673195339214092239370163847730774671464, 818050601698971014637958988986583793837416, 452294764724952336746038590027917823848456, 506363061453553247821690409909354718019888, 245504435393522764104319711942999684071284, 384943297780605337201963186099623962956256, 947740807291836881296560738538840712378864, 484173769151985488869475190637808724061676, 627592702457210608985213233852756276232437, 440777394607164897562714792073430253506224, 755858986721059756094747988142810874117984, 479433269650523978182743453919681807299536, 729691229167800991834695281195448119494192, 1658406084024988155831664615363288405351648, 703170583940682302983068804099840838220752, 559483135894925735252168420700682560446752, 563945595547269696785006241909359614831226, 763440929988042524780923096639886762497672, 495291752692056201482740202852981922846416, 787815156646244138251692487963606803464936, 353006184548993223679955769137892963359728, 396871106232134224775090026667984379031048, 1153486003382973695305544532946353941793284, 634093442450057958098884952574948481469152], [476335757432040856089041803834730506374720, 1874339769084511229730601622188850554344292, 880594242103752488668197222611102885535704, 444279951225986913311559419753745452587168, 1092564138658207206624613310767333326647488, 543415887115346065241139352770874234572416, 450284082239698374621220697685119919859346, 517195585599437318447710706561027839208032, 559641354477400303050690011386896555436196, 307772435773277068200463877282575119326512, 870221561797852708054912851011512692749152, 458918443247305932193965001812884441762428, 474720803577288987204539149860095629495372, 677999127360783605687753145773968428540896, 332682353230702034226771928276399275736424, 1068274341226955311638869927195440612901234, 450093952635999669168324804021887159520232, 655417882235046846345599919522780285445376, 499869920929049170860582301709400015240434, 957017693700613988371876806251796200475746, 298863768404189554040597474210357209867064, 408654056648195355945641121545880801663568, 665696031729252949142112393036286068693536, 307289513166460376889471180563554497549176, 666533431410460480992325389177926431068104, 433577593589915483328325695488177737639888, 765527113402659635051342917195528159828372, 524903860428229140641038500691187347457728, 605124176455215177331189818416810492582353, 371653255894875162242261927495116057665764, 571241360470215581527739644614451242229108, 345700380778799984086301194035061912432424, 604351524207514723313136256736074689003704, 591078418966083890065889569750484668421992, 483183332836284825287708951388399062502472, 659804151730859366921174790980560092965876, 405923943462081162385654878808402809720328], [177428021026711377655102416102538773389280, 851143588344451500719202803036585767364608, 408642145819826702274025631122760936043596, 133781780289356138244342470900882365100932, 441069733529667790493784545055315620712112, 908173323161172890504873308501866890479784, 181430584479316633829927961818275833060104, 272324678095644949314049044488291540936368, 533474026134624556704763074573514010249504, 469053492092611100525300176430665889053888, 1428602625926097788032984965130969778099248, 234156239854042662201973417649854667872672, 269539608205219398036696403378078708804528, 1713511218546364194391922521795679006227304, 407199421561910507392553634698646371314376, 418290724655969159171340807973942255067816, 946979231173341926764555096160609069464168, 510978687012804413219679917632773498446324, 504738771044579015417628972860960422963616, 448520827249403851318637425596790151058704, 510667837961919679890385467626412112400486, 1341322222686983652248546720141030800689532, 424694393193941994789679589938504651537664, 604240645513152624102820529858984977295024, 169843527512578338629222244977365500143696, 1221182472542259690840269279787659500779712, 548783029478440871170127473535356194759028, 811325065394395552999957248963087340934872, 574535742489800799130575967500137309555872, 764714751520025336926359294037573449919286, 389838198375449843476535926486401730541992, 634344092501062697168788502869877675008376, 436793844814996444425022020510031498789346, 969836661153481134370673914833151334805658, 431402259079960849869556585828241071734928, 547141051774957733427634038066073513581449, 661040673036025127250846164543790198864772], [419812985995207324159188640442493679729920, 610232301264159089508413381865504763592512, 813680659340392189662249098126047533261344, 345997696805719566704162390675316802735048, 708403626363612969413692045347979673391568, 477377607754387778630128059455177718841601, 560895070937818488443654930884232914396706, 325949967476971208336423830671619978037152, 574524023803655171438968593115433625109556, 393270948261617333248366657068866220783682, 473358660673711945013374763197905992198722, 739241888016262685095342588159011407141908, 412961563312141813515611785961170410318892, 284830863372754953332597413524830533411256, 417485033508570928992193920234599743007264, 605859575070587016802873978374309201160424, 1049230534479627712994890202151420893646352, 403113648902766460211424687262054401125036, 388827336334268031401660546327497421771624, 306044574848700102120690262236141110605856, 394462161946121326352358390409343949962804, 447433379855254315813509664805772811485448, 1031681798406747023550127292484711591231296, 607500304788730800614487810031706974664336, 486084223376556172581970011423348881882744, 1659189261164093093353817198812143761462968, 439210950338409632361428631774292178879392, 1016051165479645574388602611270122249862708, 606838700961304017864628444988473437324208, 453456777620917873828173151703557666313504, 895487705322499595516822696456867022402388, 1072236979193744985476826540207552642765764, 632120584255790663836798915619663983164344, 495662420448934407885742008154049053524712, 634321499554844020348933686101157936713242, 481367226724531778604783942994122723930536, 636541491271490875525426792094179527213808], [3020057018804779363996048055036952707996160, 504424972899883820042180150036577735788576, 670527089677943979928450455422813731483012, 377752460882920591950918681391188220601804, 407830191190439510324642449756921228217264, 618702406936718103052857558101899872290848, 596460268704820387597754038314785159710888, 674752339669096438006242673067193513636296, 208142769607481351397254452777426705985188, 294320740777904240880077707183818207859736, 304768979349336404767061513463888594846656, 780168239059764369679288809042614821927334, 539483705934462794170249639741668967175441, 588682325424341808922237671891619672204288, 505080252239672996237537802441369991399672, 360385727318557156490516121897933759141352, 245260834463844808109647435891066815177896, 429205796184684254441347020948324683930728, 457719887141007211101864011153833911746452, 258277416294989451025402380072401614125088, 439797070632892343114581163028738555671842, 331538371935118353181603497633147461806004, 1218403415180467114728354515925358574833708, 182266421733349768000706595026647575223378, 519145044708811241912871233660776452608962, 640068009840281908755491032231989361764464, 736658401417045026855512201254532052848816, 237832149583817376180709553483994524561984, 884732256700058736992370949975646144963984, 399080499920904196523600616685889587894192, 504742785734763361425558016689672970586624, 1006853556057283931447389433488772198827672, 255176680108565174287255239186342242969512, 1288894829285598451605910827470023987644176, 661876073394050271710232708094904037328616, 688588762989460475033012664458055290789728, 463087445447432153053606688483889481482284], [86119167473553594041413994878644008694330, 727462135419118228612280357451399834921538, 1030397801522210574887321341272536766554756, 856540453770739030189279627809357870821152, 568626105181444330984643237126728138202632, 815659848035208861368818258311076207543424, 991294414860028360836053964210749728560944, 565830479573737440541615320202770929311648, 864412513376210965219012198645156511469344, 486423159294963879919540867907180347140868, 710770755540025797428416361284051135269328, 369530797145866495275251117076165064045792, 1819424797446264366781321258883535372815908, 403886746963303281692792095309645181427644, 775289551856230590053094842627385322979336, 300860222231130046769528670187903569900176, 560089314773780935103951152950665295777448, 767066210035377806291244339383759881370864, 452265203164769112267094439566321343983976, 369535723290148389313036041617829069211169, 495974833613846057992553173099997767047296, 539557425156643238289585536697147398750752, 372166052782803917129917631617950750786104, 331296387542303024769535886018778557494064, 372759022541181157245190502683017081385856, 288515945663390307353413594194611588837482, 278847484591221089999806163390981984500408, 513268477310200974823019762483218137517492, 919601095997136635218271754846795345260992, 642821097428659540458600704415263835794096, 239859083958029433334234905592575766169812, 186161877039565574067450932902736981280836, 567041119041278914836044480773094817334256, 555028007763577388627388157738512428418088, 1260343886648345901695279343892105530504058, 471364128226750104534713972147482581497864, 744653870973503578979629575215548284468892], [807642377145359881261797088556960014326780, 526507734859354106290890676692657505568608, 843319617401103157194201374173846196185346, 1035385211254422673836175813382175063836932, 858510732837893363004119267768839925185612, 331888041316408019265080855519759113516784, 551188501711610910702536665785910680537104, 453151268002229311368775670398778747225368, 1516467245867554350236990547546592911506504, 264645566532473969299927947514065854017888, 422974334314618893484340008582307636633248, 624383276397879733898055482443692956439922, 974442278922147086274259108014158584018528, 804812209083753624182520842011391823634304, 275898442627082487802698022373469162528626, 447428949679833013816923364064091819497066, 698443834316450652397419033793272121078168, 712509560782256454906314176727888431890824, 235293696136518638357006066347281943299116, 331754739094120158428566436885244694830704, 713676173094678971692186116911478584584736, 491947806113819912108508572307726811290532, 357048894736577729743785441951309461172164, 345930778728853079889436982379429312812024, 1826969776074812562911748441630061717361696, 572812266276162881056613622053477286705712, 423067738452085092400563123334784698081153, 432147006072531655436606390674332312748372, 395191265561224706913499390840707438986872, 453686593281800360266309488732406705353536, 267918356049091858608953979104079706525492, 408018627343970857137549274037237180731376, 801207416545321923076435507533225088181096, 438998905502328308013859950563195665348408, 1105800106845226659077144961317022849828928, 261673355658663834213628105165563323472824, 288002512612328048374917767294257088108272], [183215207185138001582164562220293165761320, 215272063381263064000321027049334403003552, 336535703234240568529557434019259619037824, 1320088397716559373033989603300398593414208, 550784708744761168830377761266631700384128, 586099325219941608028988032616817934653896, 484175673201528142027104472289047379494976, 687738134357644774853689553555265127496992, 467146860544493119378988199068518899338576, 1538230521928340740020857507908302826822372, 405704254351987504750772831137324270491712, 765833135913543256020598408562415581164768, 429942775030138857871391836903276060944532, 219896492152549668666484671465220838894276, 1263486980505646330634397760595919281795144, 635800692621697406356497697767867622820504, 805548871643693043234473514469195701561442, 443696161886108259739757913707301255705656, 1253220186901044607508945123156830603253204, 129472256897432669096838289836966249463376, 742339818365673929478186826356612654029984, 442919452341834817654475672619091808635108, 429667330015939596383829323235309975283616, 1064272350967567741744518281415010060508456, 403746552834850862341424977684204843032224, 267722218092308853714254708266294060209778, 374633693586615348426589490139443326295032, 637484463885776185016770168468954110306568, 132604407521084920654738302012874736179318, 252031442140222267349654411850932939508434, 714734878503409881529896845710198140686848, 272893236492142548154226103559733968398644, 423820243323431112314888070558252437198324, 152142852475610216567147785208636181365377, 259646011569941937643264886666120721884632, 819086283181172152556374063345028397243656, 2189111558517214391233909446419794940782168]]
private def p37_rs3 : List ℕ := [5608310044491292386382699068016559409344592700142886904505617365, 5497222071330753895102903115661759079509102328669049306369036565, 6102151387362729104543805989950626275780359649880201119291650365, 7430729844007709285480545543795618701113781455336764831158826365, 5491631295714104092228366741359774837512791356261565545111061485, 6501376321419282695065761536478998621109743137424695688370633465, 7219301738550149042365512416126112149825337885364286592347318685, 5798547209906424035027926759684675255454880952455773078814980685, 6170277578013278130288117577195759885298970935617345493742685965, 5535679348992895457683754359552277518394822226391122499984265565, 5573262535174087668942228212506545280680536053088615883136032285, 6181884151402949629023950837633243540076904578741769151852458365, 12776477088380056188618963524968277578890761768031242568131069625, 9228224509069079547681916483634282882544570329714990772662233965, 6652113497570660194925563899159943675565057521928168307402633885, 6436393991950312108406259500233850834784981219950219713397416365, 6065980601419060453903970720226881019791280806254418659097849865, 6368621863201344438530414577657800946224237609732080780199811885, 5317772148996397713821448083851949933678371063877176201361677485, 5305663176647950678711104839515179006894382933485741052261032765, 10976971209745552003281629690316741883626255072502186531461998685, 5439661346748177549246115914324816245850000438057313195214308365, 5842661279958283109809314615582728923454572079102533496784030165, 5788307771151269160275908800676212385376698908073457808768762765, 5413585613637439244155211659082584246055809226764678025803326765, 6161199398462844646977700629267548374282173739294122304932781485, 6088263310585847957164047919173422934887263571595679329654145485, 5294892616469112196548339573709734863360274464074363865603885085, 6836530648518051156824230899513097687550657320137105674258463165, 5593705741676018106540891457417131101602117815175511560533545085, 5102514066745122369281777264723554617193301815448436010907790285, 6099648640705378513398103387629719359427761622130607080464364285, 5466170537681524342406151448103970094354336911920788857046729485, 6094116334108420470466867235881011856357419230321310604276379565, 6133119883395264741817988657895097634363571139207298755888987485, 6054923577601453728773193498288787452537517451308912802607570285, 7461522432237696860995665240571378342271292311853609623747325885]
private def p37_rs4 : List ℕ := [16650484950361104372526167208508245096663007585280740004472555026591789312379515052665, 18447695498840874762995683042072600863430281785258232099634987920670887139924426391865, 18176146600644426619203073251368040782735464278820078217426040647703862325581413721665, 19419197546024661211672342189855568571625330271262476005758932350111925737432398769665, 17484501741232906099068020239284004884572254160379937191276619146428266523471499937185, 18930284972537551035333436033842892217314200100039709538764508511514519026989700044765, 19386305522486420013397879819273067830468174887073948242601241863670588622148902092385, 18703849455620521991083818109808997754182707156906887948940471448814664020197005861385, 17753313639663705960213746451214427184376438205605929607682599942853077959138873485265, 18271387607126590876743307063960961287010644716356137454498072772680479519318382222865, 17563297478747457601856449310995134081916609778967883743727479530208823355867307155985, 18407288226208927828581354765664394174605963596813930725714914367147635654633243879665, 26484495378876047630174723864304330175884620028584384867851520268676344723331468807125, 22533017012915535782934825842159162014654285804097768452364542170673913915755423487265, 19709525020002615589437869899752878258287463089526204484419706943152842536767193551585, 17893515131600712464081738294770425631789382329895534204411626141405531581230440885665, 18354445881753465738552732867542178949730271687957715255508941049702536896400932099165, 19054909282160293828277856328087175329729165137814233478077738617050929771624781995585, 16913470919493727899224647428923335107391208890197161782078363063307226787031004547185, 16718795289751421149587074638993382414161004184520237769989194729141958225697822398065, 24942812990670864528017920799803582184850813714976330199301141793308116697040290230385, 17735269396273843650352715477401852891169961689953242032625474756871789256292504169665, 17408731853521696137214413002600550132282917976392915622434089657990098146139942981465, 17973255104783720009150577133657156057811925875076500984492145757524547646708757916065, 17096434196388479145384992048637545045544627840779429774726384540506148470601398084065, 17892530635827532276379624979723706668474515724194763093021254802874593354112797775185, 18181989779059011053045873193413076934911555336476551208402820440879629135000656014685, 16694725186193095119224748302725050006945486990667956507967419196089760115873695786785, 18455383245240927257591538585177255002492727359950614370891748427425528927836159728465, 16474039928485447066751163085088935429412352979778234555813844390832318335203165419785, 16568805865916921910340741007691196435513875278014212552063196127372776101893688263985, 18238911225082026418775476357629565531941915162730872420311482435054122722026743149985, 16251198033328063837001048402597432518566783370340219330546890634529143158514996395185, 21865400221395041294966568646191429898471289292201272741581250809742530618592096036865, 17351836760471315632403321502148110782097399877526174230939258089336237741910687987185, 17881316188452644071732699490056195294400698176575214619276507850102007709317652199985, 20538185833673853663092822321825686860409816924662856906350455975803139663224539639585]
private theorem p37_mod : modMatList 37 36 19 = p37_1Lit := rfl
private theorem p37_len1 : checkLenNat 37 p37_1Lit = true := rfl
private theorem p37_len2 : checkLenNat 37 p37_2Lit = true := rfl
private theorem p37_len3 : checkLenNat 37 p37_3Lit = true := rfl
private theorem p37_len4 : checkLenNat 37 p37_4Lit = true := rfl
private theorem p37_trans1 : checkTransNat 37 p37_1Lit p37_1TLit = true := rfl
private theorem p37_trans2 : checkTransNat 37 p37_2Lit p37_2TLit = true := rfl
private theorem p37_mul12 : checkMatMulNat 37 p37_1Lit p37_1TLit p37_2Lit = true := rfl
private theorem p37_mul13 : checkMatMulNat 37 p37_1Lit p37_2TLit p37_3Lit = true := rfl
private theorem p37_mul24 : checkMatMulNat 37 p37_2Lit p37_2TLit p37_4Lit = true := rfl
private theorem p37_rs3_chk : checkRowTotalsSqNat 37 p37_3Lit p37_rs3 = true := rfl
private theorem p37_rs4_chk : checkRowTotalsSqNat 37 p37_4Lit p37_rs4 = true := rfl
private theorem p37_rs3_len : p37_rs3.length = 37 := rfl
private theorem p37_rs4_len : p37_rs4.length = 37 := rfl
private theorem p37_tot3 : p37_rs3.foldl (· + ·) 0 = 237109414813027972904698351679367654435026489629316029677152687325 := rfl
private theorem p37_tot4 : p37_rs4.foldl (· + ·) 0 = 688406753600813451526372990986749530285827141245656492225945422197750291435211508166325 := rfl

private theorem p31_matches1 : MatMatchesListNat (syrModMatR 31 3 5) p31_1Lit ((2 ^ 5 - 1 : ℕ) : ℝ) := by
  rw [← p31_mod]
  exact @modMatList_matches 31 5 16 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem p31_matches2 : MatMatchesListNat (syrModMatR 31 3 5 ^ 2) p31_2Lit (((2 ^ 5 - 1 : ℕ) : ℝ) ^ 2) := by
  rw [pow_two, sq]
  exact matMulNat_matches_of_check p31_matches1 p31_matches1 p31_len1 p31_len1 p31_trans1 p31_mul12

private theorem p31_matches3 : MatMatchesListNat (syrModMatR 31 3 5 ^ 3) p31_3Lit (((2 ^ 5 - 1 : ℕ) : ℝ) ^ 3) := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one,
    show (((2 ^ 5 - 1 : ℕ) : ℝ) ^ (1 + 2)) = ((2 ^ 5 - 1 : ℕ) : ℝ) * (((2 ^ 5 - 1 : ℕ) : ℝ) ^ 2) by ring]
  exact matMulNat_matches_of_check p31_matches1 p31_matches2 p31_len1 p31_len2 p31_trans2 p31_mul13

private theorem p31_matches4 : MatMatchesListNat (syrModMatR 31 3 5 ^ 4) p31_4Lit (((2 ^ 5 - 1 : ℕ) : ℝ) ^ 4) := by
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add,
    show (((2 ^ 5 - 1 : ℕ) : ℝ) ^ (2 + 2)) = (((2 ^ 5 - 1 : ℕ) : ℝ) ^ 2) * (((2 ^ 5 - 1 : ℕ) : ℝ) ^ 2) by ring]
  exact matMulNat_matches_of_check p31_matches2 p31_matches2 p31_len2 p31_len2 p31_trans2 p31_mul24

private theorem p37_matches1 : MatMatchesListNat (syrModMatR 37 3 36) p37_1Lit ((2 ^ 36 - 1 : ℕ) : ℝ) := by
  rw [← p37_mod]
  exact @modMatList_matches 37 36 19 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem p37_matches2 : MatMatchesListNat (syrModMatR 37 3 36 ^ 2) p37_2Lit (((2 ^ 36 - 1 : ℕ) : ℝ) ^ 2) := by
  rw [pow_two, sq]
  exact matMulNat_matches_of_check p37_matches1 p37_matches1 p37_len1 p37_len1 p37_trans1 p37_mul12

private theorem p37_matches3 : MatMatchesListNat (syrModMatR 37 3 36 ^ 3) p37_3Lit (((2 ^ 36 - 1 : ℕ) : ℝ) ^ 3) := by
  rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one,
    show (((2 ^ 36 - 1 : ℕ) : ℝ) ^ (1 + 2)) = ((2 ^ 36 - 1 : ℕ) : ℝ) * (((2 ^ 36 - 1 : ℕ) : ℝ) ^ 2) by ring]
  exact matMulNat_matches_of_check p37_matches1 p37_matches2 p37_len1 p37_len2 p37_trans2 p37_mul13

private theorem p37_matches4 : MatMatchesListNat (syrModMatR 37 3 36 ^ 4) p37_4Lit (((2 ^ 36 - 1 : ℕ) : ℝ) ^ 4) := by
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add,
    show (((2 ^ 36 - 1 : ℕ) : ℝ) ^ (2 + 2)) = (((2 ^ 36 - 1 : ℕ) : ℝ) ^ 2) * (((2 ^ 36 - 1 : ℕ) : ℝ) ^ 2) by ring]
  exact matMulNat_matches_of_check p37_matches2 p37_matches2 p37_len2 p37_len2 p37_trans2 p37_mul24

/-- **Exact `ℚ` Gram Traces for the First `k_min = 4` Primes (`p = 31` (`L = 5`) and `p = 37` (`L = 36`), `[GT2]`)**:
- `p = 31`: `k = 1` (`330/31 > 1`), `k = 2` (`3526/961 > 1`), `k = 3` (`35826/29791 > 1`),
  minimal contraction **`k = 4`** (`11175602 / 28629151 < 40 / 100`).
- `p = 37`: `k = 1` (`274877906948/22906492245 > 1`), `k = 2` (`8781944687449029991444/2236910439188939807475 > 1`),
  `k = 3` (`6788706425740735851967037042203881407345164 / 5424505588516025414658732704857138479823125 > 1`),
  minimal contraction **`k = 4`** (`< 39 / 100`). -/
theorem syrCent_exact_gram_traces_31_37 :
    ((gramMat (syrCenteredR 31 3 5 ^ 1)).trace = (330 : ℝ) / 31 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 31 3 5 ^ 1)).trace ∧
     (gramMat (syrCenteredR 31 3 5 ^ 2)).trace = (3526 : ℝ) / 961 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 31 3 5 ^ 2)).trace ∧
     (gramMat (syrCenteredR 31 3 5 ^ 3)).trace = (35826 : ℝ) / 29791 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 31 3 5 ^ 3)).trace ∧
     (gramMat (syrCenteredR 31 3 5 ^ 4)).trace = (11175602 : ℝ) / 28629151 ∧
     (gramMat (syrCenteredR 31 3 5 ^ 4)).trace < (40 : ℝ) / 100) ∧
    ((gramMat (syrCenteredR 37 3 36 ^ 1)).trace = (274877906948 : ℝ) / 22906492245 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 37 3 36 ^ 1)).trace ∧
     (gramMat (syrCenteredR 37 3 36 ^ 2)).trace = (8781944687449029991444 : ℝ) / 2236910439188939807475 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 37 3 36 ^ 2)).trace ∧
     (gramMat (syrCenteredR 37 3 36 ^ 3)).trace =
       (6788706425740735851967037042203881407345164 : ℝ) / 5424505588516025414658732704857138479823125 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 37 3 36 ^ 3)).trace ∧
     (gramMat (syrCenteredR 37 3 36 ^ 4)).trace =
       (9842475088689545262287316248798262812650897375467653130053019844 : ℝ) /
         25616503376601619488581482470362874924010502847702481975722703125 ∧
     (gramMat (syrCenteredR 37 3 36 ^ 4)).trace < (39 : ℝ) / 100) := by
  have hp31 : Fact (Nat.Prime 31) := ⟨by decide⟩
  have hp37 : Fact (Nat.Prime 37) := ⟨by decide⟩
  have h31_1 : (gramMat (syrCenteredR 31 3 5 ^ 1)).trace = (330 : ℝ) / 31 := by
    have ht := @universal_prime_frobenius_trace 31 hp31 (by decide)
    rw [syrOrder_31_37.1] at ht; rw [pow_one]; exact ht.trans (by norm_num)
  have h31_2 : (gramMat (syrCenteredR 31 3 5 ^ 2)).trace = (3526 : ℝ) / 961 := by
    have ht := (@universal_prime_quadratic_frobenius_trace 31 hp31 (by decide)).1
    rw [syrOrder_31_37.1] at ht; exact ht.trans (by norm_num)
  have h31_3 : (gramMat (syrCenteredR 31 3 5 ^ 3)).trace = (35826 : ℝ) / 29791 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 31) (L := 5) (k := 3) (by decide) (by decide) (by decide),
      trace_gramMat_of_matMatchesListNat p31_matches3 p31_len3 p31_rs3_chk p31_rs3_len p31_tot3]
    norm_num
  have h31_4 : (gramMat (syrCenteredR 31 3 5 ^ 4)).trace = (11175602 : ℝ) / 28629151 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 31) (L := 5) (k := 4) (by decide) (by decide) (by decide),
      trace_gramMat_of_matMatchesListNat p31_matches4 p31_len4 p31_rs4_chk p31_rs4_len p31_tot4]
    norm_num
  have h37_1 : (gramMat (syrCenteredR 37 3 36 ^ 1)).trace = (274877906948 : ℝ) / 22906492245 := by
    have ht := @universal_prime_frobenius_trace 37 hp37 (by decide)
    rw [syrOrder_31_37.2] at ht; rw [pow_one]; exact ht.trans (by norm_num)
  have h37_2 : (gramMat (syrCenteredR 37 3 36 ^ 2)).trace =
      (8781944687449029991444 : ℝ) / 2236910439188939807475 := by
    have ht := (@universal_prime_quadratic_frobenius_trace 37 hp37 (by decide)).1
    rw [syrOrder_31_37.2] at ht; exact ht.trans (by norm_num)
  have h37_3 : (gramMat (syrCenteredR 37 3 36 ^ 3)).trace =
      (6788706425740735851967037042203881407345164 : ℝ) / 5424505588516025414658732704857138479823125 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 37) (L := 36) (k := 3) (by decide) (by decide) (by decide),
      trace_gramMat_of_matMatchesListNat p37_matches3 p37_len3 p37_rs3_chk p37_rs3_len p37_tot3]
    norm_num
  have h37_4 : (gramMat (syrCenteredR 37 3 36 ^ 4)).trace =
      (9842475088689545262287316248798262812650897375467653130053019844 : ℝ) /
        25616503376601619488581482470362874924010502847702481975722703125 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 37) (L := 36) (k := 4) (by decide) (by decide) (by decide),
      trace_gramMat_of_matMatchesListNat p37_matches4 p37_len4 p37_rs4_chk p37_rs4_len p37_tot4]
    norm_num
  refine ⟨⟨h31_1, ?_, h31_2, ?_, h31_3, ?_, h31_4, ?_⟩,
          ⟨h37_1, ?_, h37_2, ?_, h37_3, ?_, h37_4, ?_⟩⟩
  · rw [h31_1]; norm_num
  · rw [h31_2]; norm_num
  · rw [h31_3]; norm_num
  · rw [h31_4]; norm_num
  · rw [h37_1]; norm_num
  · rw [h37_2]; norm_num
  · rw [h37_3]; norm_num
  · rw [h37_4]; norm_num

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
  have hchi_nonneg : 0 ≤ chiSqDist p μ := by unfold chiSqDist; positivity
  have hvec_nonneg : ∀ m : ℕ, ∀ y : ZMod p, 0 ≤ Matrix.vecMul μ (syrModMatR p 3 (syrOrder p) ^ m) y := by
    intro m; induction m with
    | zero => simpa using hnn
    | succ m ih =>
        intro y; rw [pow_succ, ← Matrix.vecMul_vecMul]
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
      rw [hadj.2 (k * t)]; exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t)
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
      rw [hadj.2 (k * t)]; exact (chiSqDist_vecMul_pow_le_trace_gram hDS μ hsum1 k).1 (k * t)
    exact (klUnifDist_nonneg_and_le_chiSqDist _ hstep_nn hstep_sum).1
  exact ⟨fun t => ⟨hchi t, htv t, hkl t⟩, hchi0, htv0, hkl0⟩

/-- **Unconditional Exponential `χ²`, `TV`, & `D_KL` Mixing on `ZMod 31` & `ZMod 37` (`k_min = 4` Tier)**:
For EVERY initial probability distribution `μ` on `ZMod 31` (`40/100`) and `ZMod 37` (`39/100`),
`(K_p^*)^{4 t} μ` contracts exponentially to uniform in `chiSqDist`, `tvDist`, and `klUnifDist`. -/
theorem syr_prime_chiSq_tv_kl_contraction_31_37 :
    (∀ (μ : ZMod 31 → ℝ), (∀ x : ZMod 31, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 31 (syrAdjIter 31 (4 * t) μ) ≤ ((40 : ℝ) / 100) ^ t * chiSqDist 31 μ ∧
        tvDist 31 (syrAdjIter 31 (4 * t) μ) ≤ (1 / 2) * Real.sqrt (((40 : ℝ) / 100) ^ t * chiSqDist 31 μ) ∧
        klUnifDist 31 (syrAdjIter 31 (4 * t) μ) ≤ ((40 : ℝ) / 100) ^ t * chiSqDist 31 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 31 (syrAdjIter 31 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 31 (syrAdjIter 31 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 31 (syrAdjIter 31 (4 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 37 → ℝ), (∀ x : ZMod 37, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 37 (syrAdjIter 37 (4 * t) μ) ≤ ((39 : ℝ) / 100) ^ t * chiSqDist 37 μ ∧
        tvDist 37 (syrAdjIter 37 (4 * t) μ) ≤ (1 / 2) * Real.sqrt (((39 : ℝ) / 100) ^ t * chiSqDist 37 μ) ∧
        klUnifDist 37 (syrAdjIter 37 (4 * t) μ) ≤ ((39 : ℝ) / 100) ^ t * chiSqDist 37 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 37 (syrAdjIter 37 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 37 (syrAdjIter 37 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 37 (syrAdjIter 37 (4 * t) μ)) Filter.atTop (nhds 0)) := by
  have hG := syrCent_exact_gram_traces_31_37
  refine ⟨fun μ hnn hsum1 => ?_, fun μ hnn hsum1 => ?_⟩
  · exact @syr_prime_contraction_of_trace_le 31 5 4 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_31_37.1 (by decide) (40 / 100) (by norm_num) (by norm_num)
      hG.1.2.2.2.2.2.2.2.le μ hnn hsum1
  · exact @syr_prime_contraction_of_trace_le 37 36 4 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_31_37.2 (by decide) (39 / 100) (by norm_num) (by norm_num)
      hG.2.2.2.2.2.2.2.2.le μ hnn hsum1

end FirstKMin4PrimeTier


/-!
## §4. Half-Millennium `K ≤ 500` (`2^{500}`) `4ℤ` Crossing Ladder & `{4..48}` Dodecet (`[GX3] + [GY3] + [GZ3]`)
-/

section HalfMillenniumCrossingLadder

/-- Fast `10`-bit binary exponentiation matching `b ^ e` for all `e < 1024`. -/
def fastPow10Aux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | d + 1, e, cur, acc =>
      let acc' := if e % 2 == 1 then acc * cur else acc
      fastPow10Aux d (e / 2) (cur * cur) acc'

/-- Fast `10`-bit binary power `b ^ e` (`e < 1024`). -/
def fastPow10 (b e : ℕ) : ℕ := fastPow10Aux 10 e b 1

private theorem fastPow10Aux_spec (d e cur acc : ℕ) (he : e < 2 ^ d) :
    fastPow10Aux d e cur acc = acc * cur ^ e := by
  induction d generalizing e cur acc with
  | zero =>
      have he0 : e = 0 := by simpa using he
      subst he0; simp [fastPow10Aux]
  | succ d ih =>
      have hdiv : e / 2 < 2 ^ d := by rw [pow_succ'] at he; omega
      dsimp only [fastPow10Aux]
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

private theorem fastPow10_eq (b e : ℕ) (he : e < 1024) : fastPow10 b e = b ^ e := by
  unfold fastPow10
  rw [fastPow10Aux_spec 10 e b 1 he, one_mul]

/-- Binary-search `10`-bit evaluator returning `⌊log₂(3^m)⌋` for all `m ≤ 500`. -/
def maxPow2_10Aux (p3 : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      if Nat.ble (fastPow10 2 mid) p3 then maxPow2_10Aux p3 d mid else maxPow2_10Aux p3 d lo

/-- Exact integer `⌊log₂(3^m)⌋` (`2^(maxPow2_10 m) ≤ 3^m < 2^(maxPow2_10 m + 1)` for `m ≤ 500`). -/
def maxPow2_10 (m : ℕ) : ℕ := maxPow2_10Aux (fastPow10 3 m) 10 0

private theorem maxPow2_10Aux_spec (p3 d lo : ℕ)
    (hlo : 2 ^ lo ≤ p3) (hhi : p3 < 2 ^ (lo + 2 ^ d)) (hbound : lo + 2 ^ d ≤ 1024) :
    2 ^ maxPow2_10Aux p3 d lo ≤ p3 ∧ p3 < 2 ^ (maxPow2_10Aux p3 d lo + 1) := by
  induction d generalizing lo with
  | zero => simpa [maxPow2_10Aux, pow_zero] using ⟨hlo, hhi⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have hmid_lt : lo + 2 ^ d < 1024 := by
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [hpow] at hbound; omega
      dsimp only [maxPow2_10Aux]
      rw [fastPow10_eq 2 (lo + 2 ^ d) hmid_lt]
      by_cases hc : 2 ^ (lo + 2 ^ d) ≤ p3
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = true := Nat.ble_eq.mpr hc
        simp only [hb, ↓reduceIte]
        rw [hpow, ← Nat.add_assoc] at hhi hbound
        exact ih (lo + 2 ^ d) hc hhi hbound
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = false :=
          Bool.eq_false_iff.mpr fun ht => hc (Nat.ble_eq.mp ht)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih lo hlo (Nat.lt_of_not_ge hc) hmid_lt.le

private theorem p125_lt_256_chk : Nat.ble (fastPow10 3 125 + 1) (fastPow10 2 256) = true := rfl

private theorem p125_lt_256 : 3 ^ 125 < 2 ^ 256 := by
  have h := Nat.ble_eq.mp p125_lt_256_chk
  rw [fastPow10_eq 3 125 (by decide), fastPow10_eq 2 256 (by decide)] at h
  exact Nat.succ_le_iff.mp h

private theorem maxPow2_10_spec {m : ℕ} (hm : m ≤ 500) :
    2 ^ maxPow2_10 m ≤ 3 ^ m ∧ 3 ^ m < 2 ^ (maxPow2_10 m + 1) := by
  unfold maxPow2_10
  rw [fastPow10_eq 3 m (by omega)]
  have h1 : 2 ^ 0 ≤ 3 ^ m := by simp; exact Nat.one_le_pow _ _ (by decide)
  have h250 : 3 ^ 250 < (2 ^ 256) ^ 2 := by
    have hp : 3 ^ 250 = (3 ^ 125) ^ 2 := by rw [← pow_mul]
    rw [hp]
    exact Nat.pow_lt_pow_left p125_lt_256 (by decide)
  have h1m : 3 ^ min m 250 < (2 ^ 256) ^ 2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (min_le_right _ _)) h250
  have h2m : 3 ^ (m - min m 250) < (2 ^ 256) ^ 2 :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) h250
  have hm_eq : m = min m 250 + (m - min m 250) := by omega
  have hhi : 3 ^ m < 2 ^ (0 + 2 ^ 10) := by
    conv_lhs => rw [hm_eq, pow_add]
    have hpos3 : 0 < 3 ^ (m - min m 250) := Nat.pow_pos (by decide)
    calc 3 ^ min m 250 * 3 ^ (m - min m 250)
        < (2 ^ 256) ^ 2 * 3 ^ (m - min m 250) := Nat.mul_lt_mul_of_pos_right h1m hpos3
      _ ≤ (2 ^ 256) ^ 2 * (2 ^ 256) ^ 2 := Nat.mul_le_mul_left _ h2m.le
      _ = 2 ^ (0 + 2 ^ 10) := by rw [← pow_mul, ← pow_add, show 256 * 2 + 256 * 2 = 0 + 2 ^ 10 by decide]
  exact maxPow2_10Aux_spec (3 ^ m) 10 0 h1 hhi (by decide)

private theorem le_maxPow2_10 {m : ℕ} (hm : m ≤ 500) : m ≤ maxPow2_10 m := by
  have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
  have hlt : 2 ^ m < 2 ^ (maxPow2_10 m + 1) := lt_of_le_of_lt h23 (maxPow2_10_spec hm).2
  have hmlt : m < maxPow2_10 m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-- `O(1)` decision-tree lookup table matching `maxPow2_10 m` across all `0 ≤ m ≤ 500`. -/
def maxPow2Fast10 (m : ℕ) : ℕ := (if Nat.ble 512 m then (if Nat.ble 768 m then (if Nat.ble 896 m then (if Nat.ble 960 m then (if Nat.ble 992 m then (if Nat.ble 1008 m then (if Nat.ble 1016 m then (if Nat.ble 1020 m then (if Nat.ble 1022 m then (if Nat.ble 1023 m then 0 else 0) else (if Nat.ble 1021 m then 0 else 0)) else (if Nat.ble 1018 m then (if Nat.ble 1019 m then 0 else 0) else (if Nat.ble 1017 m then 0 else 0))) else (if Nat.ble 1012 m then (if Nat.ble 1014 m then (if Nat.ble 1015 m then 0 else 0) else (if Nat.ble 1013 m then 0 else 0)) else (if Nat.ble 1010 m then (if Nat.ble 1011 m then 0 else 0) else (if Nat.ble 1009 m then 0 else 0)))) else (if Nat.ble 1000 m then (if Nat.ble 1004 m then (if Nat.ble 1006 m then (if Nat.ble 1007 m then 0 else 0) else (if Nat.ble 1005 m then 0 else 0)) else (if Nat.ble 1002 m then (if Nat.ble 1003 m then 0 else 0) else (if Nat.ble 1001 m then 0 else 0))) else (if Nat.ble 996 m then (if Nat.ble 998 m then (if Nat.ble 999 m then 0 else 0) else (if Nat.ble 997 m then 0 else 0)) else (if Nat.ble 994 m then (if Nat.ble 995 m then 0 else 0) else (if Nat.ble 993 m then 0 else 0))))) else (if Nat.ble 976 m then (if Nat.ble 984 m then (if Nat.ble 988 m then (if Nat.ble 990 m then (if Nat.ble 991 m then 0 else 0) else (if Nat.ble 989 m then 0 else 0)) else (if Nat.ble 986 m then (if Nat.ble 987 m then 0 else 0) else (if Nat.ble 985 m then 0 else 0))) else (if Nat.ble 980 m then (if Nat.ble 982 m then (if Nat.ble 983 m then 0 else 0) else (if Nat.ble 981 m then 0 else 0)) else (if Nat.ble 978 m then (if Nat.ble 979 m then 0 else 0) else (if Nat.ble 977 m then 0 else 0)))) else (if Nat.ble 968 m then (if Nat.ble 972 m then (if Nat.ble 974 m then (if Nat.ble 975 m then 0 else 0) else (if Nat.ble 973 m then 0 else 0)) else (if Nat.ble 970 m then (if Nat.ble 971 m then 0 else 0) else (if Nat.ble 969 m then 0 else 0))) else (if Nat.ble 964 m then (if Nat.ble 966 m then (if Nat.ble 967 m then 0 else 0) else (if Nat.ble 965 m then 0 else 0)) else (if Nat.ble 962 m then (if Nat.ble 963 m then 0 else 0) else (if Nat.ble 961 m then 0 else 0)))))) else (if Nat.ble 928 m then (if Nat.ble 944 m then (if Nat.ble 952 m then (if Nat.ble 956 m then (if Nat.ble 958 m then (if Nat.ble 959 m then 0 else 0) else (if Nat.ble 957 m then 0 else 0)) else (if Nat.ble 954 m then (if Nat.ble 955 m then 0 else 0) else (if Nat.ble 953 m then 0 else 0))) else (if Nat.ble 948 m then (if Nat.ble 950 m then (if Nat.ble 951 m then 0 else 0) else (if Nat.ble 949 m then 0 else 0)) else (if Nat.ble 946 m then (if Nat.ble 947 m then 0 else 0) else (if Nat.ble 945 m then 0 else 0)))) else (if Nat.ble 936 m then (if Nat.ble 940 m then (if Nat.ble 942 m then (if Nat.ble 943 m then 0 else 0) else (if Nat.ble 941 m then 0 else 0)) else (if Nat.ble 938 m then (if Nat.ble 939 m then 0 else 0) else (if Nat.ble 937 m then 0 else 0))) else (if Nat.ble 932 m then (if Nat.ble 934 m then (if Nat.ble 935 m then 0 else 0) else (if Nat.ble 933 m then 0 else 0)) else (if Nat.ble 930 m then (if Nat.ble 931 m then 0 else 0) else (if Nat.ble 929 m then 0 else 0))))) else (if Nat.ble 912 m then (if Nat.ble 920 m then (if Nat.ble 924 m then (if Nat.ble 926 m then (if Nat.ble 927 m then 0 else 0) else (if Nat.ble 925 m then 0 else 0)) else (if Nat.ble 922 m then (if Nat.ble 923 m then 0 else 0) else (if Nat.ble 921 m then 0 else 0))) else (if Nat.ble 916 m then (if Nat.ble 918 m then (if Nat.ble 919 m then 0 else 0) else (if Nat.ble 917 m then 0 else 0)) else (if Nat.ble 914 m then (if Nat.ble 915 m then 0 else 0) else (if Nat.ble 913 m then 0 else 0)))) else (if Nat.ble 904 m then (if Nat.ble 908 m then (if Nat.ble 910 m then (if Nat.ble 911 m then 0 else 0) else (if Nat.ble 909 m then 0 else 0)) else (if Nat.ble 906 m then (if Nat.ble 907 m then 0 else 0) else (if Nat.ble 905 m then 0 else 0))) else (if Nat.ble 900 m then (if Nat.ble 902 m then (if Nat.ble 903 m then 0 else 0) else (if Nat.ble 901 m then 0 else 0)) else (if Nat.ble 898 m then (if Nat.ble 899 m then 0 else 0) else (if Nat.ble 897 m then 0 else 0))))))) else (if Nat.ble 832 m then (if Nat.ble 864 m then (if Nat.ble 880 m then (if Nat.ble 888 m then (if Nat.ble 892 m then (if Nat.ble 894 m then (if Nat.ble 895 m then 0 else 0) else (if Nat.ble 893 m then 0 else 0)) else (if Nat.ble 890 m then (if Nat.ble 891 m then 0 else 0) else (if Nat.ble 889 m then 0 else 0))) else (if Nat.ble 884 m then (if Nat.ble 886 m then (if Nat.ble 887 m then 0 else 0) else (if Nat.ble 885 m then 0 else 0)) else (if Nat.ble 882 m then (if Nat.ble 883 m then 0 else 0) else (if Nat.ble 881 m then 0 else 0)))) else (if Nat.ble 872 m then (if Nat.ble 876 m then (if Nat.ble 878 m then (if Nat.ble 879 m then 0 else 0) else (if Nat.ble 877 m then 0 else 0)) else (if Nat.ble 874 m then (if Nat.ble 875 m then 0 else 0) else (if Nat.ble 873 m then 0 else 0))) else (if Nat.ble 868 m then (if Nat.ble 870 m then (if Nat.ble 871 m then 0 else 0) else (if Nat.ble 869 m then 0 else 0)) else (if Nat.ble 866 m then (if Nat.ble 867 m then 0 else 0) else (if Nat.ble 865 m then 0 else 0))))) else (if Nat.ble 848 m then (if Nat.ble 856 m then (if Nat.ble 860 m then (if Nat.ble 862 m then (if Nat.ble 863 m then 0 else 0) else (if Nat.ble 861 m then 0 else 0)) else (if Nat.ble 858 m then (if Nat.ble 859 m then 0 else 0) else (if Nat.ble 857 m then 0 else 0))) else (if Nat.ble 852 m then (if Nat.ble 854 m then (if Nat.ble 855 m then 0 else 0) else (if Nat.ble 853 m then 0 else 0)) else (if Nat.ble 850 m then (if Nat.ble 851 m then 0 else 0) else (if Nat.ble 849 m then 0 else 0)))) else (if Nat.ble 840 m then (if Nat.ble 844 m then (if Nat.ble 846 m then (if Nat.ble 847 m then 0 else 0) else (if Nat.ble 845 m then 0 else 0)) else (if Nat.ble 842 m then (if Nat.ble 843 m then 0 else 0) else (if Nat.ble 841 m then 0 else 0))) else (if Nat.ble 836 m then (if Nat.ble 838 m then (if Nat.ble 839 m then 0 else 0) else (if Nat.ble 837 m then 0 else 0)) else (if Nat.ble 834 m then (if Nat.ble 835 m then 0 else 0) else (if Nat.ble 833 m then 0 else 0)))))) else (if Nat.ble 800 m then (if Nat.ble 816 m then (if Nat.ble 824 m then (if Nat.ble 828 m then (if Nat.ble 830 m then (if Nat.ble 831 m then 0 else 0) else (if Nat.ble 829 m then 0 else 0)) else (if Nat.ble 826 m then (if Nat.ble 827 m then 0 else 0) else (if Nat.ble 825 m then 0 else 0))) else (if Nat.ble 820 m then (if Nat.ble 822 m then (if Nat.ble 823 m then 0 else 0) else (if Nat.ble 821 m then 0 else 0)) else (if Nat.ble 818 m then (if Nat.ble 819 m then 0 else 0) else (if Nat.ble 817 m then 0 else 0)))) else (if Nat.ble 808 m then (if Nat.ble 812 m then (if Nat.ble 814 m then (if Nat.ble 815 m then 0 else 0) else (if Nat.ble 813 m then 0 else 0)) else (if Nat.ble 810 m then (if Nat.ble 811 m then 0 else 0) else (if Nat.ble 809 m then 0 else 0))) else (if Nat.ble 804 m then (if Nat.ble 806 m then (if Nat.ble 807 m then 0 else 0) else (if Nat.ble 805 m then 0 else 0)) else (if Nat.ble 802 m then (if Nat.ble 803 m then 0 else 0) else (if Nat.ble 801 m then 0 else 0))))) else (if Nat.ble 784 m then (if Nat.ble 792 m then (if Nat.ble 796 m then (if Nat.ble 798 m then (if Nat.ble 799 m then 0 else 0) else (if Nat.ble 797 m then 0 else 0)) else (if Nat.ble 794 m then (if Nat.ble 795 m then 0 else 0) else (if Nat.ble 793 m then 0 else 0))) else (if Nat.ble 788 m then (if Nat.ble 790 m then (if Nat.ble 791 m then 0 else 0) else (if Nat.ble 789 m then 0 else 0)) else (if Nat.ble 786 m then (if Nat.ble 787 m then 0 else 0) else (if Nat.ble 785 m then 0 else 0)))) else (if Nat.ble 776 m then (if Nat.ble 780 m then (if Nat.ble 782 m then (if Nat.ble 783 m then 0 else 0) else (if Nat.ble 781 m then 0 else 0)) else (if Nat.ble 778 m then (if Nat.ble 779 m then 0 else 0) else (if Nat.ble 777 m then 0 else 0))) else (if Nat.ble 772 m then (if Nat.ble 774 m then (if Nat.ble 775 m then 0 else 0) else (if Nat.ble 773 m then 0 else 0)) else (if Nat.ble 770 m then (if Nat.ble 771 m then 0 else 0) else (if Nat.ble 769 m then 0 else 0)))))))) else (if Nat.ble 640 m then (if Nat.ble 704 m then (if Nat.ble 736 m then (if Nat.ble 752 m then (if Nat.ble 760 m then (if Nat.ble 764 m then (if Nat.ble 766 m then (if Nat.ble 767 m then 0 else 0) else (if Nat.ble 765 m then 0 else 0)) else (if Nat.ble 762 m then (if Nat.ble 763 m then 0 else 0) else (if Nat.ble 761 m then 0 else 0))) else (if Nat.ble 756 m then (if Nat.ble 758 m then (if Nat.ble 759 m then 0 else 0) else (if Nat.ble 757 m then 0 else 0)) else (if Nat.ble 754 m then (if Nat.ble 755 m then 0 else 0) else (if Nat.ble 753 m then 0 else 0)))) else (if Nat.ble 744 m then (if Nat.ble 748 m then (if Nat.ble 750 m then (if Nat.ble 751 m then 0 else 0) else (if Nat.ble 749 m then 0 else 0)) else (if Nat.ble 746 m then (if Nat.ble 747 m then 0 else 0) else (if Nat.ble 745 m then 0 else 0))) else (if Nat.ble 740 m then (if Nat.ble 742 m then (if Nat.ble 743 m then 0 else 0) else (if Nat.ble 741 m then 0 else 0)) else (if Nat.ble 738 m then (if Nat.ble 739 m then 0 else 0) else (if Nat.ble 737 m then 0 else 0))))) else (if Nat.ble 720 m then (if Nat.ble 728 m then (if Nat.ble 732 m then (if Nat.ble 734 m then (if Nat.ble 735 m then 0 else 0) else (if Nat.ble 733 m then 0 else 0)) else (if Nat.ble 730 m then (if Nat.ble 731 m then 0 else 0) else (if Nat.ble 729 m then 0 else 0))) else (if Nat.ble 724 m then (if Nat.ble 726 m then (if Nat.ble 727 m then 0 else 0) else (if Nat.ble 725 m then 0 else 0)) else (if Nat.ble 722 m then (if Nat.ble 723 m then 0 else 0) else (if Nat.ble 721 m then 0 else 0)))) else (if Nat.ble 712 m then (if Nat.ble 716 m then (if Nat.ble 718 m then (if Nat.ble 719 m then 0 else 0) else (if Nat.ble 717 m then 0 else 0)) else (if Nat.ble 714 m then (if Nat.ble 715 m then 0 else 0) else (if Nat.ble 713 m then 0 else 0))) else (if Nat.ble 708 m then (if Nat.ble 710 m then (if Nat.ble 711 m then 0 else 0) else (if Nat.ble 709 m then 0 else 0)) else (if Nat.ble 706 m then (if Nat.ble 707 m then 0 else 0) else (if Nat.ble 705 m then 0 else 0)))))) else (if Nat.ble 672 m then (if Nat.ble 688 m then (if Nat.ble 696 m then (if Nat.ble 700 m then (if Nat.ble 702 m then (if Nat.ble 703 m then 0 else 0) else (if Nat.ble 701 m then 0 else 0)) else (if Nat.ble 698 m then (if Nat.ble 699 m then 0 else 0) else (if Nat.ble 697 m then 0 else 0))) else (if Nat.ble 692 m then (if Nat.ble 694 m then (if Nat.ble 695 m then 0 else 0) else (if Nat.ble 693 m then 0 else 0)) else (if Nat.ble 690 m then (if Nat.ble 691 m then 0 else 0) else (if Nat.ble 689 m then 0 else 0)))) else (if Nat.ble 680 m then (if Nat.ble 684 m then (if Nat.ble 686 m then (if Nat.ble 687 m then 0 else 0) else (if Nat.ble 685 m then 0 else 0)) else (if Nat.ble 682 m then (if Nat.ble 683 m then 0 else 0) else (if Nat.ble 681 m then 0 else 0))) else (if Nat.ble 676 m then (if Nat.ble 678 m then (if Nat.ble 679 m then 0 else 0) else (if Nat.ble 677 m then 0 else 0)) else (if Nat.ble 674 m then (if Nat.ble 675 m then 0 else 0) else (if Nat.ble 673 m then 0 else 0))))) else (if Nat.ble 656 m then (if Nat.ble 664 m then (if Nat.ble 668 m then (if Nat.ble 670 m then (if Nat.ble 671 m then 0 else 0) else (if Nat.ble 669 m then 0 else 0)) else (if Nat.ble 666 m then (if Nat.ble 667 m then 0 else 0) else (if Nat.ble 665 m then 0 else 0))) else (if Nat.ble 660 m then (if Nat.ble 662 m then (if Nat.ble 663 m then 0 else 0) else (if Nat.ble 661 m then 0 else 0)) else (if Nat.ble 658 m then (if Nat.ble 659 m then 0 else 0) else (if Nat.ble 657 m then 0 else 0)))) else (if Nat.ble 648 m then (if Nat.ble 652 m then (if Nat.ble 654 m then (if Nat.ble 655 m then 0 else 0) else (if Nat.ble 653 m then 0 else 0)) else (if Nat.ble 650 m then (if Nat.ble 651 m then 0 else 0) else (if Nat.ble 649 m then 0 else 0))) else (if Nat.ble 644 m then (if Nat.ble 646 m then (if Nat.ble 647 m then 0 else 0) else (if Nat.ble 645 m then 0 else 0)) else (if Nat.ble 642 m then (if Nat.ble 643 m then 0 else 0) else (if Nat.ble 641 m then 0 else 0))))))) else (if Nat.ble 576 m then (if Nat.ble 608 m then (if Nat.ble 624 m then (if Nat.ble 632 m then (if Nat.ble 636 m then (if Nat.ble 638 m then (if Nat.ble 639 m then 0 else 0) else (if Nat.ble 637 m then 0 else 0)) else (if Nat.ble 634 m then (if Nat.ble 635 m then 0 else 0) else (if Nat.ble 633 m then 0 else 0))) else (if Nat.ble 628 m then (if Nat.ble 630 m then (if Nat.ble 631 m then 0 else 0) else (if Nat.ble 629 m then 0 else 0)) else (if Nat.ble 626 m then (if Nat.ble 627 m then 0 else 0) else (if Nat.ble 625 m then 0 else 0)))) else (if Nat.ble 616 m then (if Nat.ble 620 m then (if Nat.ble 622 m then (if Nat.ble 623 m then 0 else 0) else (if Nat.ble 621 m then 0 else 0)) else (if Nat.ble 618 m then (if Nat.ble 619 m then 0 else 0) else (if Nat.ble 617 m then 0 else 0))) else (if Nat.ble 612 m then (if Nat.ble 614 m then (if Nat.ble 615 m then 0 else 0) else (if Nat.ble 613 m then 0 else 0)) else (if Nat.ble 610 m then (if Nat.ble 611 m then 0 else 0) else (if Nat.ble 609 m then 0 else 0))))) else (if Nat.ble 592 m then (if Nat.ble 600 m then (if Nat.ble 604 m then (if Nat.ble 606 m then (if Nat.ble 607 m then 0 else 0) else (if Nat.ble 605 m then 0 else 0)) else (if Nat.ble 602 m then (if Nat.ble 603 m then 0 else 0) else (if Nat.ble 601 m then 0 else 0))) else (if Nat.ble 596 m then (if Nat.ble 598 m then (if Nat.ble 599 m then 0 else 0) else (if Nat.ble 597 m then 0 else 0)) else (if Nat.ble 594 m then (if Nat.ble 595 m then 0 else 0) else (if Nat.ble 593 m then 0 else 0)))) else (if Nat.ble 584 m then (if Nat.ble 588 m then (if Nat.ble 590 m then (if Nat.ble 591 m then 0 else 0) else (if Nat.ble 589 m then 0 else 0)) else (if Nat.ble 586 m then (if Nat.ble 587 m then 0 else 0) else (if Nat.ble 585 m then 0 else 0))) else (if Nat.ble 580 m then (if Nat.ble 582 m then (if Nat.ble 583 m then 0 else 0) else (if Nat.ble 581 m then 0 else 0)) else (if Nat.ble 578 m then (if Nat.ble 579 m then 0 else 0) else (if Nat.ble 577 m then 0 else 0)))))) else (if Nat.ble 544 m then (if Nat.ble 560 m then (if Nat.ble 568 m then (if Nat.ble 572 m then (if Nat.ble 574 m then (if Nat.ble 575 m then 0 else 0) else (if Nat.ble 573 m then 0 else 0)) else (if Nat.ble 570 m then (if Nat.ble 571 m then 0 else 0) else (if Nat.ble 569 m then 0 else 0))) else (if Nat.ble 564 m then (if Nat.ble 566 m then (if Nat.ble 567 m then 0 else 0) else (if Nat.ble 565 m then 0 else 0)) else (if Nat.ble 562 m then (if Nat.ble 563 m then 0 else 0) else (if Nat.ble 561 m then 0 else 0)))) else (if Nat.ble 552 m then (if Nat.ble 556 m then (if Nat.ble 558 m then (if Nat.ble 559 m then 0 else 0) else (if Nat.ble 557 m then 0 else 0)) else (if Nat.ble 554 m then (if Nat.ble 555 m then 0 else 0) else (if Nat.ble 553 m then 0 else 0))) else (if Nat.ble 548 m then (if Nat.ble 550 m then (if Nat.ble 551 m then 0 else 0) else (if Nat.ble 549 m then 0 else 0)) else (if Nat.ble 546 m then (if Nat.ble 547 m then 0 else 0) else (if Nat.ble 545 m then 0 else 0))))) else (if Nat.ble 528 m then (if Nat.ble 536 m then (if Nat.ble 540 m then (if Nat.ble 542 m then (if Nat.ble 543 m then 0 else 0) else (if Nat.ble 541 m then 0 else 0)) else (if Nat.ble 538 m then (if Nat.ble 539 m then 0 else 0) else (if Nat.ble 537 m then 0 else 0))) else (if Nat.ble 532 m then (if Nat.ble 534 m then (if Nat.ble 535 m then 0 else 0) else (if Nat.ble 533 m then 0 else 0)) else (if Nat.ble 530 m then (if Nat.ble 531 m then 0 else 0) else (if Nat.ble 529 m then 0 else 0)))) else (if Nat.ble 520 m then (if Nat.ble 524 m then (if Nat.ble 526 m then (if Nat.ble 527 m then 0 else 0) else (if Nat.ble 525 m then 0 else 0)) else (if Nat.ble 522 m then (if Nat.ble 523 m then 0 else 0) else (if Nat.ble 521 m then 0 else 0))) else (if Nat.ble 516 m then (if Nat.ble 518 m then (if Nat.ble 519 m then 0 else 0) else (if Nat.ble 517 m then 0 else 0)) else (if Nat.ble 514 m then (if Nat.ble 515 m then 0 else 0) else (if Nat.ble 513 m then 0 else 0))))))))) else (if Nat.ble 256 m then (if Nat.ble 384 m then (if Nat.ble 448 m then (if Nat.ble 480 m then (if Nat.ble 496 m then (if Nat.ble 504 m then (if Nat.ble 508 m then (if Nat.ble 510 m then (if Nat.ble 511 m then 0 else 0) else (if Nat.ble 509 m then 0 else 0)) else (if Nat.ble 506 m then (if Nat.ble 507 m then 0 else 0) else (if Nat.ble 505 m then 0 else 0))) else (if Nat.ble 500 m then (if Nat.ble 502 m then (if Nat.ble 503 m then 0 else 0) else (if Nat.ble 501 m then 0 else 792)) else (if Nat.ble 498 m then (if Nat.ble 499 m then 790 else 789) else (if Nat.ble 497 m then 787 else 786)))) else (if Nat.ble 488 m then (if Nat.ble 492 m then (if Nat.ble 494 m then (if Nat.ble 495 m then 784 else 782) else (if Nat.ble 493 m then 781 else 779)) else (if Nat.ble 490 m then (if Nat.ble 491 m then 778 else 776) else (if Nat.ble 489 m then 775 else 773))) else (if Nat.ble 484 m then (if Nat.ble 486 m then (if Nat.ble 487 m then 771 else 770) else (if Nat.ble 485 m then 768 else 767)) else (if Nat.ble 482 m then (if Nat.ble 483 m then 765 else 763) else (if Nat.ble 481 m then 762 else 760))))) else (if Nat.ble 464 m then (if Nat.ble 472 m then (if Nat.ble 476 m then (if Nat.ble 478 m then (if Nat.ble 479 m then 759 else 757) else (if Nat.ble 477 m then 756 else 754)) else (if Nat.ble 474 m then (if Nat.ble 475 m then 752 else 751) else (if Nat.ble 473 m then 749 else 748))) else (if Nat.ble 468 m then (if Nat.ble 470 m then (if Nat.ble 471 m then 746 else 744) else (if Nat.ble 469 m then 743 else 741)) else (if Nat.ble 466 m then (if Nat.ble 467 m then 740 else 738) else (if Nat.ble 465 m then 737 else 735)))) else (if Nat.ble 456 m then (if Nat.ble 460 m then (if Nat.ble 462 m then (if Nat.ble 463 m then 733 else 732) else (if Nat.ble 461 m then 730 else 729)) else (if Nat.ble 458 m then (if Nat.ble 459 m then 727 else 725) else (if Nat.ble 457 m then 724 else 722))) else (if Nat.ble 452 m then (if Nat.ble 454 m then (if Nat.ble 455 m then 721 else 719) else (if Nat.ble 453 m then 717 else 716)) else (if Nat.ble 450 m then (if Nat.ble 451 m then 714 else 713) else (if Nat.ble 449 m then 711 else 710)))))) else (if Nat.ble 416 m then (if Nat.ble 432 m then (if Nat.ble 440 m then (if Nat.ble 444 m then (if Nat.ble 446 m then (if Nat.ble 447 m then 708 else 706) else (if Nat.ble 445 m then 705 else 703)) else (if Nat.ble 442 m then (if Nat.ble 443 m then 702 else 700) else (if Nat.ble 441 m then 698 else 697))) else (if Nat.ble 436 m then (if Nat.ble 438 m then (if Nat.ble 439 m then 695 else 694) else (if Nat.ble 437 m then 692 else 691)) else (if Nat.ble 434 m then (if Nat.ble 435 m then 689 else 687) else (if Nat.ble 433 m then 686 else 684)))) else (if Nat.ble 424 m then (if Nat.ble 428 m then (if Nat.ble 430 m then (if Nat.ble 431 m then 683 else 681) else (if Nat.ble 429 m then 679 else 678)) else (if Nat.ble 426 m then (if Nat.ble 427 m then 676 else 675) else (if Nat.ble 425 m then 673 else 672))) else (if Nat.ble 420 m then (if Nat.ble 422 m then (if Nat.ble 423 m then 670 else 668) else (if Nat.ble 421 m then 667 else 665)) else (if Nat.ble 418 m then (if Nat.ble 419 m then 664 else 662) else (if Nat.ble 417 m then 660 else 659))))) else (if Nat.ble 400 m then (if Nat.ble 408 m then (if Nat.ble 412 m then (if Nat.ble 414 m then (if Nat.ble 415 m then 657 else 656) else (if Nat.ble 413 m then 654 else 653)) else (if Nat.ble 410 m then (if Nat.ble 411 m then 651 else 649) else (if Nat.ble 409 m then 648 else 646))) else (if Nat.ble 404 m then (if Nat.ble 406 m then (if Nat.ble 407 m then 645 else 643) else (if Nat.ble 405 m then 641 else 640)) else (if Nat.ble 402 m then (if Nat.ble 403 m then 638 else 637) else (if Nat.ble 401 m then 635 else 633)))) else (if Nat.ble 392 m then (if Nat.ble 396 m then (if Nat.ble 398 m then (if Nat.ble 399 m then 632 else 630) else (if Nat.ble 397 m then 629 else 627)) else (if Nat.ble 394 m then (if Nat.ble 395 m then 626 else 624) else (if Nat.ble 393 m then 622 else 621))) else (if Nat.ble 388 m then (if Nat.ble 390 m then (if Nat.ble 391 m then 619 else 618) else (if Nat.ble 389 m then 616 else 614)) else (if Nat.ble 386 m then (if Nat.ble 387 m then 613 else 611) else (if Nat.ble 385 m then 610 else 608))))))) else (if Nat.ble 320 m then (if Nat.ble 352 m then (if Nat.ble 368 m then (if Nat.ble 376 m then (if Nat.ble 380 m then (if Nat.ble 382 m then (if Nat.ble 383 m then 607 else 605) else (if Nat.ble 381 m then 603 else 602)) else (if Nat.ble 378 m then (if Nat.ble 379 m then 600 else 599) else (if Nat.ble 377 m then 597 else 595))) else (if Nat.ble 372 m then (if Nat.ble 374 m then (if Nat.ble 375 m then 594 else 592) else (if Nat.ble 373 m then 591 else 589)) else (if Nat.ble 370 m then (if Nat.ble 371 m then 588 else 586) else (if Nat.ble 369 m then 584 else 583)))) else (if Nat.ble 360 m then (if Nat.ble 364 m then (if Nat.ble 366 m then (if Nat.ble 367 m then 581 else 580) else (if Nat.ble 365 m then 578 else 576)) else (if Nat.ble 362 m then (if Nat.ble 363 m then 575 else 573) else (if Nat.ble 361 m then 572 else 570))) else (if Nat.ble 356 m then (if Nat.ble 358 m then (if Nat.ble 359 m then 569 else 567) else (if Nat.ble 357 m then 565 else 564)) else (if Nat.ble 354 m then (if Nat.ble 355 m then 562 else 561) else (if Nat.ble 353 m then 559 else 557))))) else (if Nat.ble 336 m then (if Nat.ble 344 m then (if Nat.ble 348 m then (if Nat.ble 350 m then (if Nat.ble 351 m then 556 else 554) else (if Nat.ble 349 m then 553 else 551)) else (if Nat.ble 346 m then (if Nat.ble 347 m then 549 else 548) else (if Nat.ble 345 m then 546 else 545))) else (if Nat.ble 340 m then (if Nat.ble 342 m then (if Nat.ble 343 m then 543 else 542) else (if Nat.ble 341 m then 540 else 538)) else (if Nat.ble 338 m then (if Nat.ble 339 m then 537 else 535) else (if Nat.ble 337 m then 534 else 532)))) else (if Nat.ble 328 m then (if Nat.ble 332 m then (if Nat.ble 334 m then (if Nat.ble 335 m then 530 else 529) else (if Nat.ble 333 m then 527 else 526)) else (if Nat.ble 330 m then (if Nat.ble 331 m then 524 else 523) else (if Nat.ble 329 m then 521 else 519))) else (if Nat.ble 324 m then (if Nat.ble 326 m then (if Nat.ble 327 m then 518 else 516) else (if Nat.ble 325 m then 515 else 513)) else (if Nat.ble 322 m then (if Nat.ble 323 m then 511 else 510) else (if Nat.ble 321 m then 508 else 507)))))) else (if Nat.ble 288 m then (if Nat.ble 304 m then (if Nat.ble 312 m then (if Nat.ble 316 m then (if Nat.ble 318 m then (if Nat.ble 319 m then 505 else 504) else (if Nat.ble 317 m then 502 else 500)) else (if Nat.ble 314 m then (if Nat.ble 315 m then 499 else 497) else (if Nat.ble 313 m then 496 else 494))) else (if Nat.ble 308 m then (if Nat.ble 310 m then (if Nat.ble 311 m then 492 else 491) else (if Nat.ble 309 m then 489 else 488)) else (if Nat.ble 306 m then (if Nat.ble 307 m then 486 else 484) else (if Nat.ble 305 m then 483 else 481)))) else (if Nat.ble 296 m then (if Nat.ble 300 m then (if Nat.ble 302 m then (if Nat.ble 303 m then 480 else 478) else (if Nat.ble 301 m then 477 else 475)) else (if Nat.ble 298 m then (if Nat.ble 299 m then 473 else 472) else (if Nat.ble 297 m then 470 else 469))) else (if Nat.ble 292 m then (if Nat.ble 294 m then (if Nat.ble 295 m then 467 else 465) else (if Nat.ble 293 m then 464 else 462)) else (if Nat.ble 290 m then (if Nat.ble 291 m then 461 else 459) else (if Nat.ble 289 m then 458 else 456))))) else (if Nat.ble 272 m then (if Nat.ble 280 m then (if Nat.ble 284 m then (if Nat.ble 286 m then (if Nat.ble 287 m then 454 else 453) else (if Nat.ble 285 m then 451 else 450)) else (if Nat.ble 282 m then (if Nat.ble 283 m then 448 else 446) else (if Nat.ble 281 m then 445 else 443))) else (if Nat.ble 276 m then (if Nat.ble 278 m then (if Nat.ble 279 m then 442 else 440) else (if Nat.ble 277 m then 439 else 437)) else (if Nat.ble 274 m then (if Nat.ble 275 m then 435 else 434) else (if Nat.ble 273 m then 432 else 431)))) else (if Nat.ble 264 m then (if Nat.ble 268 m then (if Nat.ble 270 m then (if Nat.ble 271 m then 429 else 427) else (if Nat.ble 269 m then 426 else 424)) else (if Nat.ble 266 m then (if Nat.ble 267 m then 423 else 421) else (if Nat.ble 265 m then 420 else 418))) else (if Nat.ble 260 m then (if Nat.ble 262 m then (if Nat.ble 263 m then 416 else 415) else (if Nat.ble 261 m then 413 else 412)) else (if Nat.ble 258 m then (if Nat.ble 259 m then 410 else 408) else (if Nat.ble 257 m then 407 else 405)))))))) else (if Nat.ble 128 m then (if Nat.ble 192 m then (if Nat.ble 224 m then (if Nat.ble 240 m then (if Nat.ble 248 m then (if Nat.ble 252 m then (if Nat.ble 254 m then (if Nat.ble 255 m then 404 else 402) else (if Nat.ble 253 m then 400 else 399)) else (if Nat.ble 250 m then (if Nat.ble 251 m then 397 else 396) else (if Nat.ble 249 m then 394 else 393))) else (if Nat.ble 244 m then (if Nat.ble 246 m then (if Nat.ble 247 m then 391 else 389) else (if Nat.ble 245 m then 388 else 386)) else (if Nat.ble 242 m then (if Nat.ble 243 m then 385 else 383) else (if Nat.ble 241 m then 381 else 380)))) else (if Nat.ble 232 m then (if Nat.ble 236 m then (if Nat.ble 238 m then (if Nat.ble 239 m then 378 else 377) else (if Nat.ble 237 m then 375 else 374)) else (if Nat.ble 234 m then (if Nat.ble 235 m then 372 else 370) else (if Nat.ble 233 m then 369 else 367))) else (if Nat.ble 228 m then (if Nat.ble 230 m then (if Nat.ble 231 m then 366 else 364) else (if Nat.ble 229 m then 362 else 361)) else (if Nat.ble 226 m then (if Nat.ble 227 m then 359 else 358) else (if Nat.ble 225 m then 356 else 355))))) else (if Nat.ble 208 m then (if Nat.ble 216 m then (if Nat.ble 220 m then (if Nat.ble 222 m then (if Nat.ble 223 m then 353 else 351) else (if Nat.ble 221 m then 350 else 348)) else (if Nat.ble 218 m then (if Nat.ble 219 m then 347 else 345) else (if Nat.ble 217 m then 343 else 342))) else (if Nat.ble 212 m then (if Nat.ble 214 m then (if Nat.ble 215 m then 340 else 339) else (if Nat.ble 213 m then 337 else 336)) else (if Nat.ble 210 m then (if Nat.ble 211 m then 334 else 332) else (if Nat.ble 209 m then 331 else 329)))) else (if Nat.ble 200 m then (if Nat.ble 204 m then (if Nat.ble 206 m then (if Nat.ble 207 m then 328 else 326) else (if Nat.ble 205 m then 324 else 323)) else (if Nat.ble 202 m then (if Nat.ble 203 m then 321 else 320) else (if Nat.ble 201 m then 318 else 316))) else (if Nat.ble 196 m then (if Nat.ble 198 m then (if Nat.ble 199 m then 315 else 313) else (if Nat.ble 197 m then 312 else 310)) else (if Nat.ble 194 m then (if Nat.ble 195 m then 309 else 307) else (if Nat.ble 193 m then 305 else 304)))))) else (if Nat.ble 160 m then (if Nat.ble 176 m then (if Nat.ble 184 m then (if Nat.ble 188 m then (if Nat.ble 190 m then (if Nat.ble 191 m then 302 else 301) else (if Nat.ble 189 m then 299 else 297)) else (if Nat.ble 186 m then (if Nat.ble 187 m then 296 else 294) else (if Nat.ble 185 m then 293 else 291))) else (if Nat.ble 180 m then (if Nat.ble 182 m then (if Nat.ble 183 m then 290 else 288) else (if Nat.ble 181 m then 286 else 285)) else (if Nat.ble 178 m then (if Nat.ble 179 m then 283 else 282) else (if Nat.ble 177 m then 280 else 278)))) else (if Nat.ble 168 m then (if Nat.ble 172 m then (if Nat.ble 174 m then (if Nat.ble 175 m then 277 else 275) else (if Nat.ble 173 m then 274 else 272)) else (if Nat.ble 170 m then (if Nat.ble 171 m then 271 else 269) else (if Nat.ble 169 m then 267 else 266))) else (if Nat.ble 164 m then (if Nat.ble 166 m then (if Nat.ble 167 m then 264 else 263) else (if Nat.ble 165 m then 261 else 259)) else (if Nat.ble 162 m then (if Nat.ble 163 m then 258 else 256) else (if Nat.ble 161 m then 255 else 253))))) else (if Nat.ble 144 m then (if Nat.ble 152 m then (if Nat.ble 156 m then (if Nat.ble 158 m then (if Nat.ble 159 m then 252 else 250) else (if Nat.ble 157 m then 248 else 247)) else (if Nat.ble 154 m then (if Nat.ble 155 m then 245 else 244) else (if Nat.ble 153 m then 242 else 240))) else (if Nat.ble 148 m then (if Nat.ble 150 m then (if Nat.ble 151 m then 239 else 237) else (if Nat.ble 149 m then 236 else 234)) else (if Nat.ble 146 m then (if Nat.ble 147 m then 232 else 231) else (if Nat.ble 145 m then 229 else 228)))) else (if Nat.ble 136 m then (if Nat.ble 140 m then (if Nat.ble 142 m then (if Nat.ble 143 m then 226 else 225) else (if Nat.ble 141 m then 223 else 221)) else (if Nat.ble 138 m then (if Nat.ble 139 m then 220 else 218) else (if Nat.ble 137 m then 217 else 215))) else (if Nat.ble 132 m then (if Nat.ble 134 m then (if Nat.ble 135 m then 213 else 212) else (if Nat.ble 133 m then 210 else 209)) else (if Nat.ble 130 m then (if Nat.ble 131 m then 207 else 206) else (if Nat.ble 129 m then 204 else 202))))))) else (if Nat.ble 64 m then (if Nat.ble 96 m then (if Nat.ble 112 m then (if Nat.ble 120 m then (if Nat.ble 124 m then (if Nat.ble 126 m then (if Nat.ble 127 m then 201 else 199) else (if Nat.ble 125 m then 198 else 196)) else (if Nat.ble 122 m then (if Nat.ble 123 m then 194 else 193) else (if Nat.ble 121 m then 191 else 190))) else (if Nat.ble 116 m then (if Nat.ble 118 m then (if Nat.ble 119 m then 188 else 187) else (if Nat.ble 117 m then 185 else 183)) else (if Nat.ble 114 m then (if Nat.ble 115 m then 182 else 180) else (if Nat.ble 113 m then 179 else 177)))) else (if Nat.ble 104 m then (if Nat.ble 108 m then (if Nat.ble 110 m then (if Nat.ble 111 m then 175 else 174) else (if Nat.ble 109 m then 172 else 171)) else (if Nat.ble 106 m then (if Nat.ble 107 m then 169 else 168) else (if Nat.ble 105 m then 166 else 164))) else (if Nat.ble 100 m then (if Nat.ble 102 m then (if Nat.ble 103 m then 163 else 161) else (if Nat.ble 101 m then 160 else 158)) else (if Nat.ble 98 m then (if Nat.ble 99 m then 156 else 155) else (if Nat.ble 97 m then 153 else 152))))) else (if Nat.ble 80 m then (if Nat.ble 88 m then (if Nat.ble 92 m then (if Nat.ble 94 m then (if Nat.ble 95 m then 150 else 148) else (if Nat.ble 93 m then 147 else 145)) else (if Nat.ble 90 m then (if Nat.ble 91 m then 144 else 142) else (if Nat.ble 89 m then 141 else 139))) else (if Nat.ble 84 m then (if Nat.ble 86 m then (if Nat.ble 87 m then 137 else 136) else (if Nat.ble 85 m then 134 else 133)) else (if Nat.ble 82 m then (if Nat.ble 83 m then 131 else 129) else (if Nat.ble 81 m then 128 else 126)))) else (if Nat.ble 72 m then (if Nat.ble 76 m then (if Nat.ble 78 m then (if Nat.ble 79 m then 125 else 123) else (if Nat.ble 77 m then 122 else 120)) else (if Nat.ble 74 m then (if Nat.ble 75 m then 118 else 117) else (if Nat.ble 73 m then 115 else 114))) else (if Nat.ble 68 m then (if Nat.ble 70 m then (if Nat.ble 71 m then 112 else 110) else (if Nat.ble 69 m then 109 else 107)) else (if Nat.ble 66 m then (if Nat.ble 67 m then 106 else 104) else (if Nat.ble 65 m then 103 else 101)))))) else (if Nat.ble 32 m then (if Nat.ble 48 m then (if Nat.ble 56 m then (if Nat.ble 60 m then (if Nat.ble 62 m then (if Nat.ble 63 m then 99 else 98) else (if Nat.ble 61 m then 96 else 95)) else (if Nat.ble 58 m then (if Nat.ble 59 m then 93 else 91) else (if Nat.ble 57 m then 90 else 88))) else (if Nat.ble 52 m then (if Nat.ble 54 m then (if Nat.ble 55 m then 87 else 85) else (if Nat.ble 53 m then 84 else 82)) else (if Nat.ble 50 m then (if Nat.ble 51 m then 80 else 79) else (if Nat.ble 49 m then 77 else 76)))) else (if Nat.ble 40 m then (if Nat.ble 44 m then (if Nat.ble 46 m then (if Nat.ble 47 m then 74 else 72) else (if Nat.ble 45 m then 71 else 69)) else (if Nat.ble 42 m then (if Nat.ble 43 m then 68 else 66) else (if Nat.ble 41 m then 64 else 63))) else (if Nat.ble 36 m then (if Nat.ble 38 m then (if Nat.ble 39 m then 61 else 60) else (if Nat.ble 37 m then 58 else 57)) else (if Nat.ble 34 m then (if Nat.ble 35 m then 55 else 53) else (if Nat.ble 33 m then 52 else 50))))) else (if Nat.ble 16 m then (if Nat.ble 24 m then (if Nat.ble 28 m then (if Nat.ble 30 m then (if Nat.ble 31 m then 49 else 47) else (if Nat.ble 29 m then 45 else 44)) else (if Nat.ble 26 m then (if Nat.ble 27 m then 42 else 41) else (if Nat.ble 25 m then 39 else 38))) else (if Nat.ble 20 m then (if Nat.ble 22 m then (if Nat.ble 23 m then 36 else 34) else (if Nat.ble 21 m then 33 else 31)) else (if Nat.ble 18 m then (if Nat.ble 19 m then 30 else 28) else (if Nat.ble 17 m then 26 else 25)))) else (if Nat.ble 8 m then (if Nat.ble 12 m then (if Nat.ble 14 m then (if Nat.ble 15 m then 23 else 22) else (if Nat.ble 13 m then 20 else 19)) else (if Nat.ble 10 m then (if Nat.ble 11 m then 17 else 15) else (if Nat.ble 9 m then 14 else 12))) else (if Nat.ble 4 m then (if Nat.ble 6 m then (if Nat.ble 7 m then 11 else 9) else (if Nat.ble 5 m then 7 else 6)) else (if Nat.ble 2 m then (if Nat.ble 3 m then 4 else 3) else (if Nat.ble 1 m then 1 else 0))))))))))

private theorem maxPow2Fast10_ok :
    allTree10 9 0 (fun m => if Nat.ble m 500 then maxPow2Fast10 m == maxPow2_10 m else true) = true := rfl

private theorem maxPow2Fast10_eq {m : ℕ} (hm : m ≤ 500) : maxPow2Fast10 m = maxPow2_10 m := by
  have h := (allTree10_eq 9 0 _).mp maxPow2Fast10_ok m (by omega)
  simp only [Nat.zero_add, Nat.ble_eq.mpr hm, ↓reduceIte, beq_iff_eq] at h
  exact h

private theorem hornerTree_eq (d b o : ℕ) (f : ℕ → ℕ) :
    (hornerTree d b o f).1 =
      ∑ m ∈ Finset.Ico (min o b) (min o (b + 2 ^ d)),
        3 ^ (min o (b + 2 ^ d) - 1 - m) * f m ∧
    (hornerTree d b o f).2 = 3 ^ (min o (b + 2 ^ d) - min o b) := by
  induction d generalizing b with
  | zero =>
      dsimp only [hornerTree]; rw [pow_zero]
      by_cases hbo : b + 1 ≤ o
      · have hble : Nat.ble (b + 1) o = true := Nat.ble_eq.mpr hbo
        simp only [hble, ↓reduceIte, min_eq_right (by omega : b ≤ o), min_eq_right hbo,
          Nat.add_sub_cancel_left]
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]; simp
      · have hble : Nat.ble (b + 1) o = false := Bool.eq_false_iff.mpr fun ht => hbo (Nat.ble_eq.mp ht)
        simp only [hble, Bool.false_eq_true, ↓reduceIte, min_eq_left (by omega : o ≤ b),
          min_eq_left (by omega : o ≤ b + 1), Nat.sub_self, pow_zero, Finset.Ico_self,
          Finset.sum_empty, and_self]
  | succ d ih =>
      dsimp only [hornerTree]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      by_cases hob : o ≤ b
      · have hble : Nat.ble o b = true := Nat.ble_eq.mpr hob
        simp only [hble, ↓reduceIte, min_eq_left hob,
          min_eq_left (le_trans hob (Nat.le_add_right b _)), Nat.sub_self, pow_zero,
          Finset.Ico_self, Finset.sum_empty, and_self]
      · have hble : Nat.ble o b = false := Bool.eq_false_iff.mpr fun ht => hob (Nat.ble_eq.mp ht)
        simp only [hble, Bool.false_eq_true, ↓reduceIte]
        have ihl := ih b; have ihr := ih (b + 2 ^ d)
        set m₁ := min o b; set m₂ := min o (b + 2 ^ d); set m₃ := min o (b + 2 ^ (d + 1))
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

/-- Exact `10`-bit analytic upper-bound total `∑_{m < o} 3^(o - 1 - m) * 2^min(a_m, K - o + m)`. -/
def upperBound10 (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ min (maxPow2_10 m) (K - o + m)

/-- Exact `10`-bit analytic envelope numerator `∑_{m < o} 3^(o - 1 - m) * (2^min(a_m, K - o + m) - 2^m)`. -/
def envNum10 (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * (2 ^ min (maxPow2_10 m) (K - o + m) - 2 ^ m)

/-- Fast `10`-bit balanced Horner checker testing `envNum10 K o < D * 3 ^ o`. -/
def checkEnvFast10 (K o D : ℕ) : Bool :=
  let res := hornerTree 10 0 o fun m =>
    let cap := K - o + m
    let a := maxPow2Fast10 m
    let idx := if Nat.ble a cap then a else cap
    fastPow10 2 idx
  let p3 := res.2
  let lo := p3 - fastPow10 2 o
  Nat.ble (res.1 - lo + 1) (D * p3)

/-- Tail checker testing `4 * envNum10 K o + 2 ^ K < 4 * D * 3 ^ o` at a single `o = lo + 2`. -/
def checkEnvTail10 (K o D : ℕ) : Bool :=
  let res := hornerTree 10 0 o fun m =>
    let cap := K - o + m
    let a := maxPow2Fast10 m
    let idx := if Nat.ble a cap then a else cap
    fastPow10 2 idx
  let p3 := res.2
  let lo := p3 - fastPow10 2 o
  Nat.ble (4 * (res.1 - lo) + fastPow10 2 K + 1) (4 * D * p3)

private theorem ite_ble_eq_min10 (a b : ℕ) : (if Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, min_eq_left h]
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    simp [hb, min_eq_right (le_of_not_ge h)]

private theorem lowerConst_le_compConst10 (j n : ℕ) :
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
        have h23 : 2 ^ compOddCount j n ≤ 3 ^ compOddCount j n := Nat.pow_le_pow_left (by decide) _
        have hpow3 : 3 ^ (compOddCount j n + 1) = 3 * 3 ^ compOddCount j n := pow_succ' 3 _
        have hpow2 : 2 ^ (compOddCount j n + 1) = 2 * 2 ^ compOddCount j n := pow_succ' 2 _
        omega

private theorem lowerConst_eq_total10 (o : ℕ) :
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
        rw [show o + 1 - 1 - m = (o - 1 - m) + 1 by omega, pow_succ']; ring
      rw [hcongr, ih]
      have h23 : 2 ^ o ≤ 3 ^ o := Nat.pow_le_pow_left (by decide) o
      have hp3 : 3 ^ (o + 1) = 3 * 3 ^ o := pow_succ' 3 o
      have hp2 : 2 ^ (o + 1) = 2 * 2 ^ o := pow_succ' 2 o
      omega

private theorem upperBound10_sub_eq_envNum10 {K o : ℕ} (ho500 : o ≤ 500) :
    3 ^ o - 2 ^ o ≤ upperBound10 K o ∧ upperBound10 K o - (3 ^ o - 2 ^ o) = envNum10 K o := by
  have hadd : envNum10 K o + ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m = upperBound10 K o := by
    unfold envNum10 upperBound10
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmlt : m < o := Finset.mem_range.mp hm
    have hma : m ≤ maxPow2_10 m := le_maxPow2_10 (by omega)
    rw [← mul_add, Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (le_min hma (by omega)))]
  rw [lowerConst_eq_total10 o] at hadd
  omega

private theorem compOddCount_sub_le_sub10 (K j n : ℕ) (hj : j ≤ K) :
    compOddCount K n - compOddCount j n ≤ K - j := by
  conv_lhs => rw [show K = j + (K - j) by omega]
  rw [compOddCount_add_right]
  have hle := compOddCount_le (K - j) (compIter j n)
  omega

private theorem compConst_le_prefixUpper10 {K n : ℕ} (hK : K ≤ 500) (hs : IsCoeffSurv K n)
    {j : ℕ} (hj : j ≤ K) :
    compConst j n ≤
      ∑ m ∈ Finset.range (compOddCount j n),
        3 ^ (compOddCount j n - 1 - m) * 2 ^ min (maxPow2_10 m) (K - compOddCount K n + m) := by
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
                2 ^ min (maxPow2_10 m) (K - compOddCount K n + m) =
            3 * ∑ m ∈ Finset.range (compOddCount j n),
              3 ^ (compOddCount j n - 1 - m) *
                2 ^ min (maxPow2_10 m) (K - compOddCount K n + m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < compOddCount j n := Finset.mem_range.mp hm
          rw [show compOddCount j n + 1 - 1 - m = (compOddCount j n - 1 - m) + 1 by omega, pow_succ']; ring
        rw [hcongr]
        have ho_le : compOddCount j n ≤ 500 := le_trans (compOddCount_le j n) (by omega)
        have hj_le_a : j ≤ maxPow2_10 (compOddCount j n) := by
          have h2j : 2 ^ j ≤ 3 ^ compOddCount j n := by
            cases j with
            | zero => simp [compOddCount]
            | succ j' => exact hs (j' + 1) (by omega) (by omega)
          have hlt := lt_of_le_of_lt h2j (maxPow2_10_spec ho_le).2
          have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
          omega
        have hj_le_cap : j ≤ K - compOddCount K n + compOddCount j n := by
          have hdiff := compOddCount_sub_le_sub10 K j n (by omega)
          have hjk : compOddCount j n ≤ compOddCount K n := by
            conv_rhs => rw [show K = j + (K - j) by omega]
            rw [compOddCount_add_right]; omega
          omega
        have h2le : 2 ^ j ≤
            2 ^ min (maxPow2_10 (compOddCount j n)) (K - compOddCount K n + compOddCount j n) :=
          Nat.pow_le_pow_right (by decide) (le_min hj_le_a hj_le_cap)
        omega

/-- Every `Δo = 0` collision `a < b` of `IsCoeffSurv K` (`K ≤ 500`) satisfies
`(b - a) * 3 ^ o ≤ envNum10 K o`. -/
theorem collision_diff_mul_pow3_le_envNum10 {K a b : ℕ} (hK : K ≤ 500)
    (hsa : IsCoeffSurv K a) (_hsb : IsCoeffSurv K b) (hab : a < b)
    (hiter : compIter K a = compIter K b) (hodd : compOddCount K a = compOddCount K b) :
    (b - a) * 3 ^ compOddCount K a ≤ envNum10 K (compOddCount K a) := by
  set o := compOddCount K a
  have ha := comp_affine K a
  have hb := comp_affine K b
  change 2 ^ K * compIter K a = 3 ^ o * a + compConst K a at ha
  change 2 ^ K * compIter K b = 3 ^ compOddCount K b * b + compConst K b at hb
  rw [hiter] at ha
  rw [← hodd] at hb
  have hdiff : (b - a) * 3 ^ o = compConst K a - compConst K b := by
    have hmul : (b - a) * 3 ^ o + 3 ^ o * a = 3 ^ o * b := by
      conv_rhs => rw [(Nat.sub_add_cancel (le_of_lt hab)).symm]
      ring
    have heq : 3 ^ o * a + compConst K a = 3 ^ o * b + compConst K b := ha.symm.trans hb
    omega
  have hba : compConst K a ≤ upperBound10 K o := compConst_le_prefixUpper10 hK hsa le_rfl
  have hbb : 3 ^ o - 2 ^ o ≤ compConst K b := by
    simpa [← hodd] using lowerConst_le_compConst10 K b
  have hoK : o ≤ K := compOddCount_le K a
  have hsub := (upperBound10_sub_eq_envNum10 (K := K) (le_trans hoK hK)).2
  rw [hdiff, ← hsub]
  omega

private theorem hornerTree_upperBound10 {K o : ℕ} (hK : K ≤ 500) (ho : o ≤ 500) :
    let res := hornerTree 10 0 o fun m =>
      let cap := K - o + m
      let a := maxPow2Fast10 m
      let idx := if Nat.ble a cap then a else cap
      fastPow10 2 idx
    res.1 = upperBound10 K o ∧ res.2 = 3 ^ o := by
  intro res
  have heq := hornerTree_eq 10 0 o fun m =>
    let cap := K - o + m
    let a := maxPow2Fast10 m
    let idx := if Nat.ble a cap then a else cap
    fastPow10 2 idx
  rw [Nat.min_zero, min_eq_left (by omega : o ≤ 0 + 2 ^ 10), Nat.Ico_zero_eq_range] at heq
  dsimp only [res]
  rw [heq.1, heq.2]
  refine ⟨?_, rfl⟩
  unfold upperBound10
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  dsimp only
  rw [maxPow2Fast10_eq (by omega), ite_ble_eq_min10]
  have hmin_lt : min (maxPow2_10 m) (K - o + m) < 1024 :=
    lt_of_le_of_lt (min_le_right _ _) (by omega)
  rw [fastPow10_eq 2 _ hmin_lt]

private theorem checkEnvFast10_sound {K o D : ℕ} (hK : K ≤ 500) (ho : o ≤ 500)
    (hchk : checkEnvFast10 K o D = true) : envNum10 K o < D * 3 ^ o := by
  dsimp only [checkEnvFast10] at hchk
  have hht := hornerTree_upperBound10 hK ho
  dsimp only at hht
  rw [hht.1, hht.2, fastPow10_eq 2 o (by omega)] at hchk
  have hble := Nat.ble_eq.mp hchk
  have hsub := (upperBound10_sub_eq_envNum10 (K := K) ho).2
  omega

private theorem checkEnvFast10_false_ge {K o D : ℕ} (hK : K ≤ 500) (ho : o ≤ 500)
    (hchk : checkEnvFast10 K o D = false) : D * 3 ^ o ≤ envNum10 K o := by
  dsimp only [checkEnvFast10] at hchk
  have hht := hornerTree_upperBound10 hK ho
  dsimp only at hht
  rw [hht.1, hht.2, fastPow10_eq 2 o (by omega)] at hchk
  have hnot : ¬ (upperBound10 K o - (3 ^ o - 2 ^ o) + 1 ≤ D * 3 ^ o) := fun h => by
    have : Nat.ble (upperBound10 K o - (3 ^ o - 2 ^ o) + 1) (D * 3 ^ o) = true := Nat.ble_eq.mpr h
    rw [hchk] at this; contradiction
  have hsub := (upperBound10_sub_eq_envNum10 (K := K) ho).2
  omega

private theorem checkEnvTail10_sound {K o D : ℕ} (hK : K ≤ 500) (ho : o ≤ 500)
    (hchk : checkEnvTail10 K o D = true) : 4 * envNum10 K o + 2 ^ K < 4 * D * 3 ^ o := by
  dsimp only [checkEnvTail10] at hchk
  have hht := hornerTree_upperBound10 hK ho
  dsimp only at hht
  rw [hht.1, hht.2, fastPow10_eq 2 o (by omega), fastPow10_eq 2 K (by omega)] at hchk
  have hble := Nat.ble_eq.mp hchk
  have hsub := (upperBound10_sub_eq_envNum10 (K := K) ho).2
  omega

private theorem envNum10_tail_step {K o : ℕ} (hK1 : 1 ≤ K) (ho : o ≤ 500) :
    envNum10 K (o + 1) ≤ 3 * envNum10 K o + 2 ^ (K - 1) := by
  unfold envNum10
  rw [Finset.sum_range_succ, show o + 1 - 1 - o = 0 by omega, pow_zero, one_mul,
    show K - (o + 1) + o = (if o < K then K - 1 else o) by split_ifs <;> omega]
  have hlast : 2 ^ min (maxPow2_10 o) (if o < K then K - 1 else o) - 2 ^ o ≤ 2 ^ (K - 1) := by
    by_cases hok : o < K
    · simp only [hok, ↓reduceIte]
      have hmin : min (maxPow2_10 o) (K - 1) ≤ K - 1 := min_le_right _ _
      have hpow : 2 ^ min (maxPow2_10 o) (K - 1) ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) hmin
      exact le_trans (Nat.sub_le _ _) hpow
    · simp only [hok, ↓reduceIte]
      have hle := le_maxPow2_10 ho
      rw [min_eq_right hle, Nat.sub_self]
      exact Nat.zero_le _
  have hpref :
      ∑ m ∈ Finset.range o, 3 ^ (o + 1 - 1 - m) * (2 ^ min (maxPow2_10 m) (K - (o + 1) + m) - 2 ^ m) ≤
        3 * ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * (2 ^ min (maxPow2_10 m) (K - o + m) - 2 ^ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmlt : m < o := Finset.mem_range.mp hm
    rw [show o + 1 - 1 - m = (o - 1 - m) + 1 by omega, pow_succ]
    have hmul_rhs : 3 * (3 ^ (o - 1 - m) * (2 ^ min (maxPow2_10 m) (K - o + m) - 2 ^ m)) =
        3 ^ (o - 1 - m) * 3 * (2 ^ min (maxPow2_10 m) (K - o + m) - 2 ^ m) := by ring
    rw [hmul_rhs]
    have hmin_le : min (maxPow2_10 m) (K - (o + 1) + m) ≤ min (maxPow2_10 m) (K - o + m) :=
      min_le_min_left _ (by omega)
    have hpow2 : 2 ^ min (maxPow2_10 m) (K - (o + 1) + m) ≤ 2 ^ min (maxPow2_10 m) (K - o + m) :=
      Nat.pow_le_pow_right (by decide) hmin_le
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hpow2 _)
  omega

private theorem envNum10_tail_bound {K o₀ D : ℕ} (hK1 : 1 ≤ K) (hbound : 4 * envNum10 K o₀ + 2 ^ K < 4 * D * 3 ^ o₀)
    (t : ℕ) (ht_le : o₀ + t ≤ 500) :
    4 * envNum10 K (o₀ + t) + 2 ^ K < 4 * D * 3 ^ (o₀ + t) := by
  induction t with
  | zero => simpa using hbound
  | succ t ih =>
      have iht := ih (by omega)
      have hstep := envNum10_tail_step (K := K) (o := o₀ + t) hK1 (by omega)
      have h2K : 2 * 2 ^ (K - 1) = 2 ^ K := by
        rw [← pow_succ', show K - 1 + 1 = K by omega]
      have hp3 : 3 ^ (o₀ + t + 1) = 3 * 3 ^ (o₀ + t) := by rw [pow_succ']
      have h3m : 4 * D * (3 * 3 ^ (o₀ + t)) = 3 * (4 * D * 3 ^ (o₀ + t)) := by ring
      rw [← Nat.add_assoc, hp3, h3m]
      omega

private theorem envNum10_mono_top {K Kmax o : ℕ} (hKKmax : K ≤ Kmax) (hoK : o ≤ K) :
    let o' := Kmax - K + o
    o' ≤ Kmax ∧ Kmax - o' = K - o ∧ 3 ^ (o' - o) * envNum10 K o ≤ envNum10 Kmax o' := by
  intro o'
  have ho'le : o' ≤ Kmax := by dsimp only [o']; omega
  have hgap : Kmax - o' = K - o := by dsimp only [o']; omega
  refine ⟨ho'le, hgap, ?_⟩
  unfold envNum10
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

private theorem checkEnvTailBlock10_sound {Kmax D lo_prev : ℕ} (hK1 : 1 ≤ Kmax) (hK500 : Kmax ≤ 500)
    (hlo2 : lo_prev + 3 ≤ 500)
    (hlo_lt : 3 ^ lo_prev < 2 ^ Kmax)
    (hc0 : checkEnvFast10 Kmax (lo_prev + 1) D = true)
    (hc1 : checkEnvFast10 Kmax (lo_prev + 2) D = true)
    (hc2 : checkEnvTail10 Kmax (lo_prev + 3) D = true) :
    ∀ K o : ℕ, 2 ≤ K → K ≤ Kmax → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < D * 3 ^ o := by
  set lo := lo_prev + 1
  have he0 := checkEnvFast10_sound hK500 (by omega) hc0
  have he1 := checkEnvFast10_sound hK500 (by omega) hc1
  have he2 := checkEnvTail10_sound hK500 hlo2 hc2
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
    have ho'lt : o' ≤ lo_prev := by dsimp only [lo] at hlt; omega
    have h3le : 3 ^ o' ≤ 3 ^ lo_prev := Nat.pow_le_pow_right (by decide) ho'lt
    omega
  have htop_lt : envNum10 Kmax o' < D * 3 ^ o' := by
    by_cases h0 : o' = lo
    · rw [h0]; exact he0
    · by_cases h1 : o' = lo + 1
      · rw [h1]; exact he1
      · have ho'ge2 : lo_prev + 3 ≤ o' := by dsimp only [lo] at h0 h1; omega
        have ht := envNum10_tail_bound hK1 he2 (o' - (lo_prev + 3)) (by omega)
        rw [show (lo_prev + 3) + (o' - (lo_prev + 3)) = o' by omega] at ht
        rw [mul_assoc 4 D (3 ^ o')] at ht
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ (2 ^ Kmax)) ht)
  have hmono := (envNum10_mono_top hKKmax hoK).2.2
  have hsplit3 : 3 ^ o' = 3 ^ (o' - o) * 3 ^ o := by
    conv_lhs => rw [show o' = (o' - o) + o by dsimp only [o']; omega, pow_add]
  have hmul : 3 ^ (o' - o) * envNum10 K o < 3 ^ (o' - o) * (D * 3 ^ o) := by
    have hlt := lt_of_le_of_lt hmono htop_lt
    dsimp only [o'] at hlt hsplit3 ⊢
    rw [hsplit3] at hlt
    linarith
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem no_diff_ge_of_env10 {K D : ℕ} (hK : K ≤ 500)
    (henv : ∀ o : ℕ, o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < D * 3 ^ o)
    {off r₁ r₂ : ℕ} (hoff : 2 ^ K ≤ off) (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K)
    (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < D := by
  have hK1 : 1 ≤ K := by
    by_contra h0
    have hz : K = 0 := by omega
    subst hz; simp at hr₁ hr₂; omega
  have ho1_surv : 2 ^ K ≤ 3 ^ compOddCount K (off + r₁) := hs₁ K hK1 le_rfl
  have hodd_eq : compOddCount K (off + r₁) = compOddCount K (off + r₂) := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (surv_deltaO_eq_zero_of_ge_pow_two hK1 hoff hr₂ hr₁ hs₁ hlt)
        (by rw [heq]; exact Nat.lt_irrefl _)
    · exact absurd (surv_deltaO_eq_zero_of_ge_pow_two hK1 hoff hr₁ hr₂ hs₂ hgt)
        (by rw [heq]; exact Nat.lt_irrefl _)
  have hdiff := collision_diff_mul_pow3_le_envNum10 hK hs₁ hs₂ (by omega) heq hodd_eq
  rw [show (off + r₂) - (off + r₁) = r₂ - r₁ by omega] at hdiff
  have hlt := henv (compOddCount K (off + r₁)) (compOddCount_le K _) ho1_surv
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hdiff hlt)

-- 8 threshold lo checks + 24 Horner evaluations (lo, lo+1, tail(lo+2)) for K <= 500!
private theorem p321_lo_chk : Nat.ble (fastPow10 3 202 + 1) (fastPow10 2 321) = true := rfl
private theorem p347_lo_chk : Nat.ble (fastPow10 3 218 + 1) (fastPow10 2 347) = true := rfl
private theorem p373_lo_chk : Nat.ble (fastPow10 3 235 + 1) (fastPow10 2 373) = true := rfl
private theorem p399_lo_chk : Nat.ble (fastPow10 3 251 + 1) (fastPow10 2 399) = true := rfl
private theorem p426_lo_chk : Nat.ble (fastPow10 3 268 + 1) (fastPow10 2 426) = true := rfl
private theorem p452_lo_chk : Nat.ble (fastPow10 3 285 + 1) (fastPow10 2 452) = true := rfl
private theorem p479_lo_chk : Nat.ble (fastPow10 3 302 + 1) (fastPow10 2 479) = true := rfl
private theorem p500_lo_chk : Nat.ble (fastPow10 3 315 + 1) (fastPow10 2 500) = true := rfl
private theorem p500_hi_chk : Nat.ble (fastPow10 2 500) (fastPow10 3 316) = true := rfl

private theorem pow3_lt_pow2_of_chk {a b : ℕ} (ha : a < 1024) (hb : b < 1024)
    (hchk : Nat.ble (fastPow10 3 a + 1) (fastPow10 2 b) = true) : 3 ^ a < 2 ^ b := by
  have h := Nat.ble_eq.mp hchk
  rw [fastPow10_eq 3 a ha, fastPow10_eq 2 b hb] at h
  omega

private theorem p321_lo : 3 ^ 202 < 2 ^ 321 := pow3_lt_pow2_of_chk (by decide) (by decide) p321_lo_chk
private theorem p347_lo : 3 ^ 218 < 2 ^ 347 := pow3_lt_pow2_of_chk (by decide) (by decide) p347_lo_chk
private theorem p373_lo : 3 ^ 235 < 2 ^ 373 := pow3_lt_pow2_of_chk (by decide) (by decide) p373_lo_chk
private theorem p399_lo : 3 ^ 251 < 2 ^ 399 := pow3_lt_pow2_of_chk (by decide) (by decide) p399_lo_chk
private theorem p426_lo : 3 ^ 268 < 2 ^ 426 := pow3_lt_pow2_of_chk (by decide) (by decide) p426_lo_chk
private theorem p452_lo : 3 ^ 285 < 2 ^ 452 := pow3_lt_pow2_of_chk (by decide) (by decide) p452_lo_chk
private theorem p479_lo : 3 ^ 302 < 2 ^ 479 := pow3_lt_pow2_of_chk (by decide) (by decide) p479_lo_chk
private theorem p500_lo : 3 ^ 315 < 2 ^ 500 := pow3_lt_pow2_of_chk (by decide) (by decide) p500_lo_chk
private theorem p500_hi : 2 ^ 500 ≤ 3 ^ 316 := by
  have h := Nat.ble_eq.mp p500_hi_chk
  rw [fastPow10_eq 2 500 (by decide), fastPow10_eq 3 316 (by decide)] at h; exact h

private theorem e321_0 : checkEnvFast10 321 203 48 = true := rfl
private theorem e321_1 : checkEnvFast10 321 204 48 = true := rfl
private theorem e321_2 : checkEnvTail10 321 205 48 = true := rfl
private theorem e347_0 : checkEnvFast10 347 219 52 = true := rfl
private theorem e347_1 : checkEnvFast10 347 220 52 = true := rfl
private theorem e347_2 : checkEnvTail10 347 221 52 = true := rfl
private theorem e373_0 : checkEnvFast10 373 236 56 = true := rfl
private theorem e373_1 : checkEnvFast10 373 237 56 = true := rfl
private theorem e373_2 : checkEnvTail10 373 238 56 = true := rfl
private theorem e399_0 : checkEnvFast10 399 252 60 = true := rfl
private theorem e399_1 : checkEnvFast10 399 253 60 = true := rfl
private theorem e399_2 : checkEnvTail10 399 254 60 = true := rfl
private theorem e426_0 : checkEnvFast10 426 269 64 = true := rfl
private theorem e426_1 : checkEnvFast10 426 270 64 = true := rfl
private theorem e426_2 : checkEnvTail10 426 271 64 = true := rfl
private theorem e452_0 : checkEnvFast10 452 286 68 = true := rfl
private theorem e452_1 : checkEnvFast10 452 287 68 = true := rfl
private theorem e452_2 : checkEnvTail10 452 288 68 = true := rfl
private theorem e479_0 : checkEnvFast10 479 303 72 = true := rfl
private theorem e479_1 : checkEnvFast10 479 304 72 = true := rfl
private theorem e479_2 : checkEnvTail10 479 305 72 = true := rfl
private theorem e500_0 : checkEnvFast10 500 316 76 = true := rfl
private theorem e500_1 : checkEnvFast10 500 317 76 = true := rfl
private theorem e500_2 : checkEnvTail10 500 318 76 = true := rfl

private theorem c322 : checkEnvFast10 322 204 48 = false := rfl
private theorem c348 : checkEnvFast10 348 220 52 = false := rfl
private theorem c374 : checkEnvFast10 374 237 56 = false := rfl
private theorem c400 : checkEnvFast10 400 253 60 = false := rfl
private theorem c427 : checkEnvFast10 427 270 64 = false := rfl
private theorem c453 : checkEnvFast10 453 287 68 = false := rfl
private theorem c480 : checkEnvFast10 480 304 72 = false := rfl

private theorem env321_all : ∀ K o, 2 ≤ K → K ≤ 321 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < 48 * 3 ^ o :=
  checkEnvTailBlock10_sound (by decide) (by decide) (by decide) p321_lo e321_0 e321_1 e321_2
private theorem env347_all : ∀ K o, 2 ≤ K → K ≤ 347 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < 52 * 3 ^ o :=
  checkEnvTailBlock10_sound (by decide) (by decide) (by decide) p347_lo e347_0 e347_1 e347_2
private theorem env373_all : ∀ K o, 2 ≤ K → K ≤ 373 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < 56 * 3 ^ o :=
  checkEnvTailBlock10_sound (by decide) (by decide) (by decide) p373_lo e373_0 e373_1 e373_2
private theorem env399_all : ∀ K o, 2 ≤ K → K ≤ 399 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < 60 * 3 ^ o :=
  checkEnvTailBlock10_sound (by decide) (by decide) (by decide) p399_lo e399_0 e399_1 e399_2
private theorem env426_all : ∀ K o, 2 ≤ K → K ≤ 426 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < 64 * 3 ^ o :=
  checkEnvTailBlock10_sound (by decide) (by decide) (by decide) p426_lo e426_0 e426_1 e426_2
private theorem env452_all : ∀ K o, 2 ≤ K → K ≤ 452 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < 68 * 3 ^ o :=
  checkEnvTailBlock10_sound (by decide) (by decide) (by decide) p452_lo e452_0 e452_1 e452_2
private theorem env479_all : ∀ K o, 2 ≤ K → K ≤ 479 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < 72 * 3 ^ o :=
  checkEnvTailBlock10_sound (by decide) (by decide) (by decide) p479_lo e479_0 e479_1 e479_2
private theorem env500_all : ∀ K o, 2 ≤ K → K ≤ 500 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum10 K o < 76 * 3 ^ o :=
  checkEnvTailBlock10_sound (by decide) (by decide) (by decide) p500_lo e500_0 e500_1 e500_2

/-- **Half-Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 321`)**: `d ≥ 48` impossible (`r₂ - r₁ < 48`). -/
theorem surv_no_diff_ge_48_le_321 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK321 : K ≤ 321) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 48 :=
  no_diff_ge_of_env10 (by omega) (env321_all K · hK2 hK321) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Half-Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 347`)**: `d ≥ 52` impossible (`r₂ - r₁ < 52`). -/
theorem surv_no_diff_ge_52_le_347 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK347 : K ≤ 347) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 52 :=
  no_diff_ge_of_env10 (by omega) (env347_all K · hK2 hK347) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Half-Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 373`)**: `d ≥ 56` impossible (`r₂ - r₁ < 56`). -/
theorem surv_no_diff_ge_56_le_373 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK373 : K ≤ 373) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 56 :=
  no_diff_ge_of_env10 (by omega) (env373_all K · hK2 hK373) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Half-Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 399`)**: `d ≥ 60` impossible (`r₂ - r₁ < 60`). -/
theorem surv_no_diff_ge_60_le_399 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK399 : K ≤ 399) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 60 :=
  no_diff_ge_of_env10 (by omega) (env399_all K · hK2 hK399) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Half-Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 426`)**: `d ≥ 64` impossible (`r₂ - r₁ < 64`). -/
theorem surv_no_diff_ge_64_le_426 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK426 : K ≤ 426) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 64 :=
  no_diff_ge_of_env10 (by omega) (env426_all K · hK2 hK426) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Half-Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 452`)**: `d ≥ 68` impossible (`r₂ - r₁ < 68`). -/
theorem surv_no_diff_ge_68_le_452 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK452 : K ≤ 452) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 68 :=
  no_diff_ge_of_env10 (by omega) (env452_all K · hK2 hK452) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Half-Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 479`)**: `d ≥ 72` impossible (`r₂ - r₁ < 72`). -/
theorem surv_no_diff_ge_72_le_479 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK479 : K ≤ 479) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 72 :=
  no_diff_ge_of_env10 (by omega) (env479_all K · hK2 hK479) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Half-Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 500`)**: `d ≥ 76` impossible (`r₂ - r₁ < 76`). -/
theorem surv_no_diff_ge_76_le_500 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK500 : K ≤ 500) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 76 :=
  no_diff_ge_of_env10 (by omega) (env500_all K · hK2 hK500) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Exact Half-Millennium Analytic Crossing Thresholds (`322..480` + `500`)**:
First `K` where `envNum10 K o ≥ D * 3^o` for `d ∈ {48, 52, 56, 60, 64, 68, 72}`:
`(322, 204, 48)`, `(348, 220, 52)`, `(374, 237, 56)`, `(400, 253, 60)`,
`(427, 270, 64)`, `(453, 287, 68)`, `(480, 304, 72)`, while at `K = 500, o = 316`
(`3^315 < 2^500 ≤ 3^316`), `envNum10 500 316 < 76 * 3^316`. -/
theorem half_millennium_crossing_thresholds :
    48 * 3 ^ 204 ≤ envNum10 322 204 ∧
    52 * 3 ^ 220 ≤ envNum10 348 220 ∧
    56 * 3 ^ 237 ≤ envNum10 374 237 ∧
    60 * 3 ^ 253 ≤ envNum10 400 253 ∧
    64 * 3 ^ 270 ≤ envNum10 427 270 ∧
    68 * 3 ^ 287 ≤ envNum10 453 287 ∧
    72 * 3 ^ 304 ≤ envNum10 480 304 ∧
    (3 ^ 315 < 2 ^ 500 ∧ 2 ^ 500 ≤ 3 ^ 316 ∧ envNum10 500 316 < 76 * 3 ^ 316) :=
  ⟨checkEnvFast10_false_ge (by decide) (by decide) c322,
   checkEnvFast10_false_ge (by decide) (by decide) c348,
   checkEnvFast10_false_ge (by decide) (by decide) c374,
   checkEnvFast10_false_ge (by decide) (by decide) c400,
   checkEnvFast10_false_ge (by decide) (by decide) c427,
   checkEnvFast10_false_ge (by decide) (by decide) c453,
   checkEnvFast10_false_ge (by decide) (by decide) c480,
   ⟨p500_lo, p500_hi, checkEnvFast10_sound (by decide) (by decide) e500_0⟩⟩

/-- `O(K)` chunked `10`-bit verifier checking Terras survival, non-dropping, state, and odd count. -/
def trajCheckChunks10 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop k t r0 (fastPow10 2 t) cur o
      res.1 && res.2.1 && (res.2.2.1 == mid) && (res.2.2.2 == oNext) &&
        trajCheckChunks10 r0 (t + k) mid oNext rest

private def chunksLen10 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen10 rest

private def chunksLast10 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast10 mid oNext rest

private theorem trajCheckLoop_sound10 (rem t r₀ cur o : ℕ) :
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

private theorem trajCheckChunks10_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen10 chunks < 1024 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks10 r₀ t cur o chunks = true →
      let K := t + chunksLen10 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast10 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast10 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen10, chunksLast10] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen10] at hlt
      dsimp only [trajCheckChunks10] at hchk
      rw [fastPow10_eq 2 t (by omega)] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid⟩, hoNext⟩, hrest⟩
      have s := trajCheckLoop_sound10 k t r₀ cur o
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
      simpa [chunksLen10, chunksLast10, Nat.add_assoc] using hsub

private theorem witness_chunks10_of_checks {a b K target oEnd : ℕ}
    (ca cb : List (ℕ × ℕ × ℕ))
    (hK : chunksLen10 ca = K) (hKb : chunksLen10 cb = K) (hK1024 : K < 1024)
    (hla : chunksLast10 a 0 ca = (target, oEnd))
    (hlb : chunksLast10 b 0 cb = (target, oEnd))
    (ha : trajCheckChunks10 a 0 a 0 ca = true)
    (hb : trajCheckChunks10 b 0 b 0 cb = true) :
    IsCoeffSurv K a ∧ IsCoeffSurv K b ∧
      (∀ t ≤ K, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount K a = oEnd ∧ compOddCount K b = oEnd ∧
      compIter K a = target ∧ compIter K b = target ∧
      (∀ q : ℕ, compIter K (2 ^ K * q + a) = compIter K (2 ^ K * q + b)) := by
  have hsa0 : IsCoeffSurv 0 a := fun _ h1 h0 => by omega
  have hsb0 : IsCoeffSurv 0 b := fun _ h1 h0 => by omega
  have sa := trajCheckChunks10_aux a ca 0 a 0 (by omega) (compIter_zero a) (by simp [compOddCount]) hsa0
    (fun j hj => by rw [Nat.le_zero.mp hj, compIter_zero]) ha
  have sb := trajCheckChunks10_aux b cb 0 b 0 (by omega) (compIter_zero b) (by simp [compOddCount]) hsb0
    (fun j hj => by rw [Nat.le_zero.mp hj, compIter_zero]) hb
  rw [Nat.zero_add, hK, hla] at sa
  rw [Nat.zero_add, hKb, hlb] at sb
  refine ⟨sa.1, sb.1, fun t ht => ⟨sa.2.1 t ht, sb.2.1 t ht⟩,
    sa.2.2.2, sb.2.2.2, sa.2.2.1, sb.2.2.1, fun q => ?_⟩
  rw [compIter_add_two_pow_mul, compIter_add_two_pow_mul, sa.2.2.2, sb.2.2.2, sa.2.2.1, sb.2.2.1]

/-- Base residue `r₁` of the certified `d = +40` `S_{279}` collision witness (`[GX3]`). -/
def w40R1 : ℕ := 133322053262560054390946598746506579379640898471395500779702991693629952511308513351
/-- Common compressed step-`279` target of the `d = +40` `S_{279}` witness pair (`[GX3]`). -/
def w40End : ℕ := 387253443854324719888603330970550724155662227514520377316269825592770306290643357648
/-- Base residue `r₁` of the certified `d = +44` `S_{308}` collision witness (`[GY3]`). -/
def w44R1 : ℕ := 407440329330710711882324185849081059839910368747603621898863076312912575964917925042945902319
/-- Common compressed step-`308` target of the `d = +44` `S_{308}` witness pair (`[GY3]`). -/
def w44End : ℕ := 2562071672691760231255454191209537886454384424342441019741319182265175792098583759391555141076
/-- Base residue `r₁` of the certified `d = +48` `S_{330}` collision witness (`[GZ3]`). -/
def w48R1 : ℕ := 53155907734753680352880493830455345911605446635791412000110682143656333935274508148115689965095375
/-- Common compressed step-`330` target of the `d = +48` `S_{330}` witness pair (`[GZ3]`). -/
def w48End : ℕ := 127056008058292441489551882446479231207866700997989925638771954637181899953573574187488325683612195

private def w40AChunks : List (ℕ × ℕ × ℕ) := [(55, 185138246969113584197567429278934565616812466744799001826031419722466434183155535865, 35), (55, 257093028887682487136017345613135328759889213077752902411502403166255815662518756001, 70), (55, 357013348590632407577612902430694828819166660108016760983845510023487792197366685682, 105), (55, 165256044505689876945763840726812362308319743368510245954588649929230886491534761067, 139), (55, 229483522284044278452505677612178206907059097786382445817048785536456477801862730457, 174), (4, w40End, 177)]
private def w40BChunks : List (ℕ × ℕ × ℕ) := [(55, 44988594013494600960008885314781099444885429418986157443725634992559343506506795226579, 40), (55, 562262454177361599366469934855926963997877709001045597573955755724601468853928519480485, 77), (55, 21081281220928253035050464275630098946942972112718281719335093521376930641462305425547751, 115), (55, 3252734724005493847923469677025847727314657508722387171124168396557051538812878702304425, 148), (55, 6196055101669195518217653295528811586490595640232326037060317209484324900650293722368, 177), (4, w40End, 177)]
private def w44AChunks : List (ℕ × ℕ × ℕ) := [(55, 565793778830057827656974217184431695029676588719694742642703748955861015422544172549370925049, 35), (55, 785691982648481609497489393023606276042953937372638153779945030214580399299542902229075714721, 70), (55, 1091054576235484044380153781073714297696628995953945972351033702972340471454922190855450894322, 105), (55, 505032555001890758804847647592446296427242769272937170380906176874918195265951889064724634731, 139), (55, 701315645891269144742637155663744936458913597952406890289455061066443113473154899070027905849, 174), (33, w44End, 196)]
private def w44BChunks : List (ℕ × ℕ × ℕ) := [(55, 1237390994301336469085802612982352117029902699529972402159593098966468040729104105365474213197934, 42), (55, 417548932950691715032955260517858342946543483431252193082967766802266821984148379503522226937462555, 82), (55, 15655440646327370652794699250325086602219243676446547040289553957815736997242833208821115326519345179, 120), (55, 7246665163694515322250190044472785809928938762719833074638777307703751816478983922664050764599550229, 154), (55, 41411987574233551727907981404788474752962389045491674464702031900912399407476323635186077812972369, 184), (33, w44End, 196)]
private def w48AChunks : List (ℕ × ℕ × ℕ) := [(55, 221445544827081018408910049644689563677411107753513521410429190620495751485582109634313314660610028, 36), (55, 102503771794517873216212570814703991716710561146661011192016302873268390087472125386169179842765473, 70), (55, 142342306867909582123548284963980336648899876030560500098750871097199918164248453559406495461515250, 105), (55, 65888087074800890178389107731689067240983465335578486100215078797105860829150010217225850807452855, 139), (55, 91495777620179697347977062548905727054736124530354051909756041947608206747276324788459928038751033, 174), (55, w48End, 209)]
private def w48BChunks : List (ℕ × ℕ × ℕ) := [(55, 484301406536826187260286278572936075762498092656934071324608639887024208498968073770243219162754504483, 43), (55, 672527246743831766171570677115272889653337991683242894430818963151513907363904614658655988948384683801, 78), (55, 25215512634729578744440208036514224696342666339185700910993420562255673903042120802688182451521053684920, 116), (55, 1296875217893305921381232807482835910504277548200191341910533395963434658700159651105656421443094944911, 148), (55, 600303796965998994300077507383370475206123713043652934579909391218257444468879966937085587862245619227, 182), (55, w48End, 209)]

private theorem w40_a_chk : trajCheckChunks10 w40R1 0 w40R1 0 w40AChunks = true := rfl
private theorem w40_b_chk : trajCheckChunks10 (w40R1 + 40) 0 (w40R1 + 40) 0 w40BChunks = true := rfl
private theorem w44_a_chk : trajCheckChunks10 w44R1 0 w44R1 0 w44AChunks = true := rfl
private theorem w44_b_chk : trajCheckChunks10 (w44R1 + 44) 0 (w44R1 + 44) 0 w44BChunks = true := rfl
private theorem w48_a_chk : trajCheckChunks10 w48R1 0 w48R1 0 w48AChunks = true := rfl
private theorem w48_b_chk : trajCheckChunks10 (w48R1 + 48) 0 (w48R1 + 48) 0 w48BChunks = true := rfl

private theorem w40_lt_chk : Nat.ble (w40R1 + 1) (fastPow10 2 279) = true := rfl
private theorem w44_lt_chk : Nat.ble (w44R1 + 1) (fastPow10 2 308) = true := rfl
private theorem w48_lt_chk : Nat.ble (w48R1 + 1) (fastPow10 2 330) = true := rfl
private theorem p330_mino_lo_chk : Nat.ble (fastPow10 3 208 + 1) (fastPow10 2 330) = true := rfl
private theorem p330_mino_hi_chk : Nat.ble (fastPow10 2 330) (fastPow10 3 209) = true := rfl

/-- **Certified Explicit `d = +40` `S_{279}` Witness (`K = 279, o = 177`, `[GX3]`)**:
`r₁ < 2^{279}` (`r₁ % 128 = 71`, `279 < 7 * 40`) and `r₂ = r₁ + 40` both survive Terras coefficients
and stay non-dropping through `t ≤ 279` with `compOddCount 279 = 177` and exact arithmetic-progression
collision `2^{279} * q`. -/
theorem witness_d40_s279 :
    let r₁ := w40R1
    let r₂ := r₁ + 40
    r₁ < 2 ^ 279 ∧ r₁ % 128 = 71 ∧ (279 : ℕ) < 7 * 40 ∧
      IsCoeffSurv 279 r₁ ∧ IsCoeffSurv 279 r₂ ∧
      (∀ t ≤ 279, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 279 r₁ = 177 ∧ compOddCount 279 r₂ = 177 ∧
      compIter 279 r₁ = w40End ∧ compIter 279 r₂ = w40End ∧
      (∀ q : ℕ, compIter 279 (2 ^ 279 * q + r₁) = compIter 279 (2 ^ 279 * q + r₂)) := by
  have hlt : w40R1 < 2 ^ 279 := by
    have h := Nat.ble_eq.mp w40_lt_chk
    rw [fastPow10_eq 2 279 (by decide)] at h
    exact Nat.succ_le_iff.mp h
  exact ⟨hlt, by norm_num [w40R1], by decide,
    witness_chunks10_of_checks w40AChunks w40BChunks rfl rfl (by decide) rfl rfl w40_a_chk w40_b_chk⟩

/-- **Certified Explicit `d = +44` `S_{308}` Witness (`K = 308, o = 196`, `[GY3]`)**:
`r₁ < 2^{308}` (`r₁ % 128 = 111`, exact `308 = 7 * 44`) and `r₂ = r₁ + 44` both survive Terras
coefficients and stay non-dropping through `t ≤ 308` with `compOddCount 308 = 196` and exact
arithmetic-progression collision `2^{308} * q`. -/
theorem witness_d44_s308 :
    let r₁ := w44R1
    let r₂ := r₁ + 44
    r₁ < 2 ^ 308 ∧ r₁ % 128 = 111 ∧ (308 : ℕ) = 7 * 44 ∧
      IsCoeffSurv 308 r₁ ∧ IsCoeffSurv 308 r₂ ∧
      (∀ t ≤ 308, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 308 r₁ = 196 ∧ compOddCount 308 r₂ = 196 ∧
      compIter 308 r₁ = w44End ∧ compIter 308 r₂ = w44End ∧
      (∀ q : ℕ, compIter 308 (2 ^ 308 * q + r₁) = compIter 308 (2 ^ 308 * q + r₂)) := by
  have hlt : w44R1 < 2 ^ 308 := by
    have h := Nat.ble_eq.mp w44_lt_chk
    rw [fastPow10_eq 2 308 (by decide)] at h
    exact Nat.succ_le_iff.mp h
  exact ⟨hlt, by norm_num [w44R1], by decide,
    witness_chunks10_of_checks w44AChunks w44BChunks rfl rfl (by decide) rfl rfl w44_a_chk w44_b_chk⟩

/-- **Certified Explicit `d = +48` `S_{330}` Witness (`K = 330, o = 209 == MIN_O[330]`, `[GZ3]`)**:
`r₁ < 2^{330}` (`r₁ % 128 = 79`, `330 < 7 * 48`), `compOddCount 330 = 209` achieves the exact
minimal floor `3^{208} < 2^{330} ≤ 3^{209}`, and both `r₁, r₂ = r₁ + 48` stay non-dropping through
`t ≤ 330` with exact arithmetic-progression collision `2^{330} * q`. -/
theorem witness_d48_s330 :
    let r₁ := w48R1
    let r₂ := r₁ + 48
    r₁ < 2 ^ 330 ∧ r₁ % 128 = 79 ∧ (330 : ℕ) < 7 * 48 ∧
      (3 ^ 208 < 2 ^ 330 ∧ 2 ^ 330 ≤ 3 ^ 209) ∧
      IsCoeffSurv 330 r₁ ∧ IsCoeffSurv 330 r₂ ∧
      (∀ t ≤ 330, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 330 r₁ = 209 ∧ compOddCount 330 r₂ = 209 ∧
      compIter 330 r₁ = w48End ∧ compIter 330 r₂ = w48End ∧
      (∀ q : ℕ, compIter 330 (2 ^ 330 * q + r₁) = compIter 330 (2 ^ 330 * q + r₂)) := by
  have hlt : w48R1 < 2 ^ 330 := by
    have h := Nat.ble_eq.mp w48_lt_chk
    rw [fastPow10_eq 2 330 (by decide)] at h
    exact Nat.succ_le_iff.mp h
  have hlo : 3 ^ 208 < 2 ^ 330 := pow3_lt_pow2_of_chk (by decide) (by decide) p330_mino_lo_chk
  have hhi : 2 ^ 330 ≤ 3 ^ 209 := by
    have h := Nat.ble_eq.mp p330_mino_hi_chk
    rw [fastPow10_eq 2 330 (by decide), fastPow10_eq 3 209 (by decide)] at h
    exact h
  exact ⟨hlt, by norm_num [w48R1], by decide, ⟨hlo, hhi⟩,
    witness_chunks10_of_checks w48AChunks w48BChunks rfl rfl (by decide) rfl rfl w48_a_chk w48_b_chk⟩

/-- **Complete `{4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48}` `4ℤ` Collision Dodecet**:
Every nonzero spacing `d ∈ {4, 8, ..., 48}` is realized by a certified non-dropping `S_K`
equal-output collision pair (`K = 43` through `K = 330`). -/
theorem four_z_witness_dodecet :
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
      compIter 249 w36R1 = compIter 249 (w36R1 + 36)) ∧
    (IsCoeffSurv 279 w40R1 ∧ IsCoeffSurv 279 (w40R1 + 40) ∧
      compIter 279 w40R1 = compIter 279 (w40R1 + 40)) ∧
    (IsCoeffSurv 308 w44R1 ∧ IsCoeffSurv 308 (w44R1 + 44) ∧
      compIter 308 w44R1 = compIter 308 (w44R1 + 44)) ∧
    (IsCoeffSurv 330 w48R1 ∧ IsCoeffSurv 330 (w48R1 + 48) ∧
      compIter 330 w48R1 = compIter 330 (w48R1 + 48)) := by
  have w9 := four_z_witness_nonet
  have w40 := witness_d40_s279
  have w44 := witness_d44_s308
  have w48 := witness_d48_s330
  exact ⟨w9.1, w9.2.1, w9.2.2.1, w9.2.2.2.1, w9.2.2.2.2.1, w9.2.2.2.2.2.1,
    w9.2.2.2.2.2.2.1, w9.2.2.2.2.2.2.2.1, w9.2.2.2.2.2.2.2.2,
    ⟨w40.2.2.2.1, w40.2.2.2.2.1, w40.2.2.2.2.2.2.2.2.1.trans w40.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨w44.2.2.2.1, w44.2.2.2.2.1, w44.2.2.2.2.2.2.2.2.1.trans w44.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨w48.2.2.2.2.1, w48.2.2.2.2.2.1, w48.2.2.2.2.2.2.2.2.2.1.trans w48.2.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end HalfMillenniumCrossingLadder


/-!
## §5. Master Capstone Theorem
-/

/-- **Master Capstone (`universal_quadratic_frobenius_trace_and_half_millennium_ladder_master`)**:
Combines all four Phase 21 Wave 3 pillars on standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`):
1. **Universal `k = 2` Symbolic Frobenius Identity & `k_min(p) = 2` Classification (`∀ p ≥ 5` prime!)**:
   `Tr(C_p^{2T} C_p^2) = ((p - 1)/9) · R(L)^2 - (2·4^L + 6(L-1)2^L - 8)/(27(2^L - 1)^2)`,
   `0 < f2Defect L ≤ 16/9` (`L ≥ 2`), `f2Defect L < 1` (`L ≥ 5`, `f2Defect 10 < 1`),
   `Tr(C_5^{2T} C_5^2) = 892/2025 < 1`, `Tr(C_7^{2T} C_7^2) = 46/49 < 1`, and `1 < Tr(C_p^{2T} C_p^2)`
   for EVERY prime `p ≥ 11` (`< 1 ↔ p = 5 ∨ p = 7`).
2. **Exact `k = 3` Coset-Breaking Contrast (`L = 11`: `p = 23` vs `p = 89`)**:
   identical `ord_p(2) = 11` and `F_2(23) = F_2(89) = 2837160 / 4190209`, while `(2 : ZMod 23)^8 = 3`
   vs `3 ∉ ⟨2⟩` mod `89` splits `F_3(23) - F_3(89) = -15406184143872 / 17557851463681 ≠ 0`.
3. **First `k_min = 4` Prime Contraction (`ZMod 31` & `ZMod 37`)**:
   `syrOrder 31 = 5`, `syrOrder 37 = 36`, exact `k = 1, 2, 3 > 1` and `k = 4 < 40/100, 39/100`,
   yielding unconditional exponential `chiSqDist`, `tvDist`, & `klUnifDist` convergence to `0`.
4. **Half-Millennium `K ≤ 500` `4ℤ` Crossing Ladder & `{4..48}` Dodecet**:
   `d < 48 (≤ 321)` through `d < 76 (≤ 500)`, `7` crossing thresholds (`322..480`),
   and complete certified `{4, 8, ..., 48}` collision dodecet. -/
theorem universal_quadratic_frobenius_trace_and_half_millennium_ladder_master :
    ((∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      (gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace =
        ((p - 1 : ℝ) / 9) * (((2 : ℝ) ^ syrOrder p + 1) / ((2 : ℝ) ^ syrOrder p - 1)) ^ 2 -
          (2 * (4 : ℝ) ^ syrOrder p + 6 * ((syrOrder p : ℝ) - 1) * (2 : ℝ) ^ syrOrder p - 8) /
            (27 * ((2 : ℝ) ^ syrOrder p - 1) ^ 2)) ∧
      (∀ L : ℕ, 2 ≤ L → 0 < (f2DefectQ L : ℝ) ∧ (f2DefectQ L : ℝ) ≤ 16 / 9) ∧
      (∀ L : ℕ, 5 ≤ L → (f2DefectQ L : ℝ) < 1) ∧
      (gramMat (syrCenteredR 5 3 (syrOrder 5) ^ 2)).trace = 892 / 2025 ∧
      (gramMat (syrCenteredR 7 3 (syrOrder 7) ^ 2)).trace = 46 / 49 ∧
      (∀ (p : ℕ) [Fact p.Prime], 11 ≤ p → 1 < (gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace) ∧
      (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ((gramMat (syrCenteredR p 3 (syrOrder p) ^ 2)).trace < 1 ↔ p = 5 ∨ p = 7))) ∧
    ((syrOrder 23 = 11 ∧ syrOrder 89 = 11) ∧
      ((23 - 1 : ℝ) * (((2 : ℝ) ^ syrOrder 23 + 1) / ((2 : ℝ) ^ syrOrder 23 - 1)) ^ 2 -
        9 * (gramMat (syrCenteredR 23 3 (syrOrder 23) ^ 2)).trace =
        (89 - 1 : ℝ) * (((2 : ℝ) ^ syrOrder 89 + 1) / ((2 : ℝ) ^ syrOrder 89 - 1)) ^ 2 -
          9 * (gramMat (syrCenteredR 89 3 (syrOrder 89) ^ 2)).trace) ∧
      ((2 : ZMod 23) ^ 8 = 3 ∧ ∀ r : ℕ, r < 11 → (2 : ZMod 89) ^ r ≠ 3) ∧
      (gramMat (syrCenteredR 23 3 11 ^ 3)).trace = (571506132234 : ℝ) / 763384846247 ∧
      (gramMat (syrCenteredR 89 3 11 ^ 3)).trace = (624934362880 : ℝ) / 197279229929 ∧
      ((23 - 1 : ℝ) * (((2 : ℝ) ^ 11 + 1) / ((2 : ℝ) ^ 11 - 1)) ^ 3 -
        27 * (gramMat (syrCenteredR 23 3 11 ^ 3)).trace) ≠
        ((89 - 1 : ℝ) * (((2 : ℝ) ^ 11 + 1) / ((2 : ℝ) ^ 11 - 1)) ^ 3 -
          27 * (gramMat (syrCenteredR 89 3 11 ^ 3)).trace)) ∧
    ((syrOrder 31 = 5 ∧ syrOrder 37 = 36) ∧
      ((gramMat (syrCenteredR 31 3 5 ^ 4)).trace < (40 : ℝ) / 100 ∧
       (gramMat (syrCenteredR 37 3 36 ^ 4)).trace < (39 : ℝ) / 100) ∧
      (∀ (μ : ZMod 31 → ℝ), (∀ x : ZMod 31, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ t : ℕ, chiSqDist 31 (syrAdjIter 31 (4 * t) μ) ≤ ((40 : ℝ) / 100) ^ t * chiSqDist 31 μ ∧
          tvDist 31 (syrAdjIter 31 (4 * t) μ) ≤ (1 / 2) * Real.sqrt (((40 : ℝ) / 100) ^ t * chiSqDist 31 μ) ∧
          klUnifDist 31 (syrAdjIter 31 (4 * t) μ) ≤ ((40 : ℝ) / 100) ^ t * chiSqDist 31 μ)) ∧
      (∀ (μ : ZMod 37 → ℝ), (∀ x : ZMod 37, 0 ≤ μ x) → (∑ x, μ x = 1) →
        (∀ t : ℕ, chiSqDist 37 (syrAdjIter 37 (4 * t) μ) ≤ ((39 : ℝ) / 100) ^ t * chiSqDist 37 μ ∧
          tvDist 37 (syrAdjIter 37 (4 * t) μ) ≤ (1 / 2) * Real.sqrt (((39 : ℝ) / 100) ^ t * chiSqDist 37 μ) ∧
          klUnifDist 37 (syrAdjIter 37 (4 * t) μ) ≤ ((39 : ℝ) / 100) ^ t * chiSqDist 37 μ))) ∧
    ((∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 321 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 48) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 347 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 52) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 373 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 56) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 399 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 60) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 426 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 64) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 452 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 68) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 479 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 72) ∧
      (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 500 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 76) ∧
      (48 * 3 ^ 204 ≤ envNum10 322 204 ∧ 52 * 3 ^ 220 ≤ envNum10 348 220 ∧
        56 * 3 ^ 237 ≤ envNum10 374 237 ∧ 60 * 3 ^ 253 ≤ envNum10 400 253 ∧
        64 * 3 ^ 270 ≤ envNum10 427 270 ∧ 68 * 3 ^ 287 ≤ envNum10 453 287 ∧
        72 * 3 ^ 304 ≤ envNum10 480 304 ∧
        (3 ^ 315 < 2 ^ 500 ∧ 2 ^ 500 ≤ 3 ^ 316 ∧ envNum10 500 316 < 76 * 3 ^ 316)) ∧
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
          compIter 249 w36R1 = compIter 249 (w36R1 + 36)) ∧
        (IsCoeffSurv 279 w40R1 ∧ IsCoeffSurv 279 (w40R1 + 40) ∧
          compIter 279 w40R1 = compIter 279 (w40R1 + 40)) ∧
        (IsCoeffSurv 308 w44R1 ∧ IsCoeffSurv 308 (w44R1 + 44) ∧
          compIter 308 w44R1 = compIter 308 (w44R1 + 44)) ∧
        (IsCoeffSurv 330 w48R1 ∧ IsCoeffSurv 330 (w48R1 + 48) ∧
          compIter 330 w48R1 = compIter 330 (w48R1 + 48)))) := by
  have hk2 := syr_k2_contraction_classification
  have hf2 := f2Defect_bounds
  have hk3 := syrCent_exact_k3_coset_breaking_23_89
  have hf3137 := syrCent_exact_gram_traces_31_37
  have hmix := syr_prime_chiSq_tv_kl_contraction_31_37
  refine ⟨⟨fun p _ hp5 => (universal_prime_quadratic_frobenius_trace hp5).1,
      hf2.1, hf2.2.1, hk2.1.1, hk2.2.1.1, hk2.2.2.1, hk2.2.2.2⟩,
    ⟨syrOrder_23_89, f2_same_for_23_89.2.2, hk3.1, hk3.2.1, hk3.2.2.1, hk3.2.2.2.2.2.2⟩,
    ⟨syrOrder_31_37, ⟨hf3137.1.2.2.2.2.2.2.2, hf3137.2.2.2.2.2.2.2.2⟩,
      fun μ hnn hsum1 => (hmix.1 μ hnn hsum1).1,
      fun μ hnn hsum1 => (hmix.2 μ hnn hsum1).1⟩,
    ⟨fun K off r₁ r₂ h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_48_le_321 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun K off r₁ r₂ h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_52_le_347 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun K off r₁ r₂ h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_56_le_373 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun K off r₁ r₂ h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_60_le_399 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun K off r₁ r₂ h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_64_le_426 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun K off r₁ r₂ h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_68_le_452 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun K off r₁ r₂ h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_72_le_479 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun K off r₁ r₂ h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_76_le_500 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      half_millennium_crossing_thresholds,
      four_z_witness_dodecet⟩⟩

end UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder

end
