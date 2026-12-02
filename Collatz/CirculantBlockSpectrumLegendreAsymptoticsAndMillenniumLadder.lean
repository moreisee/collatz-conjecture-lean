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
public import Collatz.UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal `P_p^T P_p` Block-Circulant Spectrum, Legendre Asymptotics `c_k = P_{k-1}(5/3) - 1`, `ZMod 41, 43`, & Full-Millennium `K ≤ 1,000` `4ℤ` Ladder

This module formalizes four unconditional Phase 21 Wave 4 pillars on standard Lean foundations
(`propext`, `Classical.choice`, `Quot.sound`):

1. **§1 Universal `P_p^T P_p` Block-Circulant Structure, Coset-Invariant `1`-Eigenspace, & Circulant Spectrum (`∀ p ≥ 5` prime, `[HE1] + [HF1]`)**:
   - `ptp_block_circulant`: `(P_p^T P_p)_{0, 0} = 1`, zero between `0` and `y ≠ 0` and between distinct
     `⟨2⟩`-cosets of `(ℤ/pℤ)ˣ`, and identical `L × L` circulant entries `(corrCosetQ L d : ℝ)` across
     every coset (`(2 : ZMod p)^d * y, y`), with diagonal `R(L) / 3`.
   - `coset_invariant_one_eigenspace`: every `⟨2⟩`-coset-invariant vector satisfies
     `(P_p^T P_p) *ᵥ v = v`; explicit `LinearIndependent ℝ` coset-indicator basis of cardinality
     `1 + (p - 1) / L`; every coset-invariant `v ⊥ 1` gives `(C_p^T C_p) *ᵥ v = v` and `‖C_p v‖₂ = ‖v‖₂`;
     and whenever `L < p - 1`, `∃ v ≠ 0` with `v ⊥ 1` and `(C_p^T C_p) *ᵥ v = v`.
   - `circulant_eigenvalue_spectrum_and_fourier_trace`: explicit complex DFT eigenvectors on each
     `⟨2⟩`-coset with exact eigenvalues `μ_j(L) = 1 / (5 - 4 cos(2π j / L))` (`1/9 ≤ μ_j(L) ≤ 1`,
     `μ_0(L) = 1`), exact Fourier trace sum rule `∑_{j=0}^{L-1} μ_j(L) = (L/3) * R(L)`, and spectral
     proof of `Tr(C_p^T C_p) = ((p - 1)/3) * R(L)`, plus verified exact `ℚ` coset invariants at
     `p ∈ {5, 7, 11, 13, 17, 31}`.

2. **§2 Universal Legendre–Pythagorean Asymptotic Law `c_k = P_{k-1}(5/3) - 1` (`[HB1] + [HA1]`)**:
   - `legendre53` via the 3-term Legendre recurrence (`P_0 = 1`, `P_1 = 5/3`), and exact integer
     Zeilberger proof of `legendre53_binomial_identity`:
     `P_n(5/3) = (1/3)^n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ)^2 * 4^j` (`∀ n : ℕ`).
   - Exact rational values `asymptoticCk` (`k = 1..8`: `0, 2/3, 8/3, 218/27, 1840/81, 566/9, 42392/243, 355246/729`).
   - Universal bounds `(4/3)^n ≤ (5/3)^n ≤ P_n(5/3) ≤ 3^n` (strict for `n ≥ 1`), and exact
     `b3ExactQ L - 8/3 > 0` for all `L ≥ 2` (`[HA1]`).

3. **§3 Next `k_min = 4` Prime Contraction (`ZMod 41` & `ZMod 43`)**:
   - `syrOrder_41_43`: `syrOrder 41 = 20` and `syrOrder 43 = 14`.
   - `syrCent_exact_gram_traces_41_43`: exact rational Frobenius Gram traces for `k = 1..4` (`Tr_4 < 1`).
   - `syr_prime_chiSq_tv_kl_contraction_41_43`: unconditional exponential `chiSqDist`, `tvDist`, and
     `klUnifDist` convergence to `0`.

4. **§4 Full-Millennium `K ≤ 1,000` (`2^{1000}`) `4ℤ` Crossing Ladder & `{4..72}` Octodecim (`[HA3]–[HF3]`)**:
   - `surv_no_diff_ge_76_le_505` through `surv_no_diff_ge_151_le_1000` extending unconditional analytic
     `4ℤ` impossibility bounds across all `2 ≤ K ≤ 1,000` (`d ≥ 151` impossible `≤ 1,000`).
   - `millennium_crossing_thresholds`: exact crossing thresholds from `K = 506` (`d = 76`) to `K = 1,000`.
   - `witness_d52_s363`, `witness_d56_s387`, `witness_d60_s421`, `witness_d64_s443`, `witness_d68_s468`,
     `witness_d72_s497`, and `four_z_witness_octodecim` (`{4, 8, ..., 72}`).

5. **§5 Master Capstone**: `circulant_block_spectrum_legendre_asymptotics_and_millennium_ladder_master`.
-/

@[expose] public section

namespace CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder

open scoped BigOperators Matrix
open AnalyticSurvivorInjectivityAndFourZCrossingLadder
open SyracusePrimeModulusSpectralGapAndSingularity
open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open Collatz.AbsoluteBlockAbsorptionAndFourierSieveContraction
open UniversalPrimeFrobeniusTraceIdentityAndTripleCenturyLadder
open UniversalQuadraticFrobeniusTraceAndHalfMillenniumLadder
/-!
## §1. Universal `P_p^T P_p` Block-Circulant Structure, `1`-Eigenspace, & Circulant Spectrum (`∀ p ≥ 5`)
-/

section BlockCirculantSpectrum

/-- Exact rational coset-shift correlation weight `((2^(L-s) + 2^s)) / (3 * (2^L - 1))`. -/
def corrCosetQ (L s : ℕ) : ℚ :=
  ((2 : ℚ) ^ (L - s) + (2 : ℚ) ^ s) / (3 * ((2 : ℚ) ^ L - 1))

/-- Explicit `⟨2⟩`-orbit finset `{2^r * y | r < L}` in `ZMod p`. -/
def cosetOf (p L : ℕ) (y : ZMod p) : Finset (ZMod p) :=
  (Finset.range L).image fun r => (2 : ZMod p) ^ r * y

/-- Finset of all distinct `⟨2⟩`-cosets partitioning `(ZMod p) \ {0}`. -/
def cosetOrbits (p L : ℕ) [NeZero p] : Finset (Finset (ZMod p)) :=
  (Finset.univ.erase (0 : ZMod p)).image (cosetOf p L)

private theorem corrCosetQ_cast (L s : ℕ) :
    ((corrCosetQ L s : ℚ) : ℝ) = ((2 : ℝ) ^ (L - s) + (2 : ℝ) ^ s) / (3 * ((2 : ℝ) ^ L - 1)) := by
  unfold corrCosetQ; push_cast; rfl

private theorem prime_ge5_coprime23 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.Coprime 2 p ∧ Nat.Coprime 3 p ∧ p.Coprime 6 := by
  have h2 : Nat.Coprime 2 p := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun h => by
    have := (Nat.Prime.dvd_iff_eq hp (by decide)).mp h; omega
  have h3 : Nat.Coprime 3 p := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr fun h => by
    have := (Nat.Prime.dvd_iff_eq hp (by decide)).mp h; omega
  exact ⟨h2, h3, by
    simpa [show (6 : ℕ) = 2 * 3 by decide] using Nat.Coprime.mul_right h2.symm h3.symm⟩

private theorem syrOrder_pos_of_prime {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : 0 < syrOrder p := by
  have hc2 := (prime_ge5_coprime23 (Fact.out : p.Prime) hp5).1
  exact orderOf_pos_iff.mpr (ZMod.isUnit_iff_coprime 2 p |>.mpr hc2).isOfFinOrder

private theorem pow2_injOn_range {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ a ∈ Finset.range (syrOrder p), ∀ b ∈ Finset.range (syrOrder p),
      (2 : ZMod p) ^ a = (2 : ZMod p) ^ b → a = b := by
  have hstep : ∀ a b : ℕ, b < syrOrder p → a ≤ b →
      (2 : ZMod p) ^ a = (2 : ZMod p) ^ b → a = b := by
    intro a b hb hab heq
    have hu2 : IsUnit (2 : ZMod p) :=
      (ZMod.isUnit_iff_coprime 2 p).mpr (prime_ge5_coprime23 Fact.out hp5).1
    have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
    have hpow : (2 : ZMod p) ^ (b - a) = 1 := by
      have h1 := congrArg (· * (2 : ZMod p)⁻¹ ^ a) heq
      have hL : (2 : ZMod p) ^ a * (2 : ZMod p)⁻¹ ^ a = 1 := by rw [← mul_pow, mul_comm (2 : ZMod p), h2i, one_pow]
      have hR : (2 : ZMod p) ^ b * (2 : ZMod p)⁻¹ ^ a = (2 : ZMod p) ^ (b - a) := by
        conv_lhs => rw [show b = (b - a) + a by omega, pow_add]
        rw [mul_assoc, hL, mul_one]
      rw [hL, hR] at h1
      exact h1.symm
    have hdvd : syrOrder p ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr hpow
    by_contra hne
    have hpos : 0 < b - a := by omega
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  intro a ha b hb heq
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  rcases le_total a b with h | h
  · exact hstep a b hb' h heq
  · exact (hstep b a ha' h heq.symm).symm

private theorem pow2_inv_injOn_Icc {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ a ∈ Finset.Icc 1 (syrOrder p), ∀ b ∈ Finset.Icc 1 (syrOrder p),
      (2 : ZMod p)⁻¹ ^ a = (2 : ZMod p)⁻¹ ^ b → a = b := by
  intro a ha b hb heq
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  have hc2 := (prime_ge5_coprime23 (Fact.out : p.Prime) hp5).1
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
  have h2L : (2 : ZMod p) ^ syrOrder p = 1 := pow_orderOf_eq_one _
  have hconv : ∀ k ∈ Finset.Icc 1 (syrOrder p), (2 : ZMod p)⁻¹ ^ k = (2 : ZMod p) ^ (syrOrder p - k) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    calc (2 : ZMod p)⁻¹ ^ k
        = (2 : ZMod p)⁻¹ ^ k * ((2 : ZMod p) ^ k * (2 : ZMod p) ^ (syrOrder p - k)) := by
            rw [← pow_add, show k + (syrOrder p - k) = syrOrder p by omega, h2L, mul_one]
      _ = ((2 : ZMod p)⁻¹ ^ k * (2 : ZMod p) ^ k) * (2 : ZMod p) ^ (syrOrder p - k) := by ring
      _ = (2 : ZMod p) ^ (syrOrder p - k) := by rw [← mul_pow, h2i, one_pow, one_mul]
  rw [hconv a ha, hconv b hb] at heq
  have hinj := pow2_injOn_range hp5 (syrOrder p - a)
    (Finset.mem_range.mpr (by omega)) (syrOrder p - b) (Finset.mem_range.mpr (by omega)) heq
  omega

private theorem sum_range_two_pow_r (L : ℕ) :
    ∑ k ∈ Finset.range L, (2 : ℝ) ^ k = (2 : ℝ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private theorem sum_range_four_pow_mul_three_r (L : ℕ) :
    (∑ k ∈ Finset.range L, (4 : ℝ) ^ k) * 3 = (4 : ℝ) ^ L - 1 := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring

private theorem sum_corrCoset_eq_one (L : ℕ) (hL : 0 < L) :
    ∑ s ∈ Finset.range L, ((corrCosetQ L s : ℚ) : ℝ) = 1 := by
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
    rw [sum_range_two_pow_r]
  simp_rw [corrCosetQ_cast]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hflip, sum_range_two_pow_r]
  field_simp [hden]
  ring

private theorem sum_Icc_corrCoset (L s : ℕ) (hL : 0 < L) (hs : s < L) :
    (∑ v ∈ Finset.Icc 1 L,
      ((2 ^ (L - v) : ℕ) : ℝ) * ((2 ^ (L - (1 + (v - 1 + s) % L)) : ℕ) : ℝ)) /
        (((2 ^ L - 1 : ℕ) : ℝ) ^ 2) = ((corrCosetQ L s : ℚ) : ℝ) := by
  have h2L_ge1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ L)
  have hcast_den : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
    rw [Nat.cast_sub h2L_ge1]; push_cast; rfl
  have hden : (2 : ℝ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  rw [hcast_den, corrCosetQ_cast]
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
    have hgeom := sum_range_four_pow_mul_three_r L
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
    have hg1 := sum_range_four_pow_mul_three_r (L - s)
    have hg2 := sum_range_four_pow_mul_three_r s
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

private theorem sum_Icc_pow2 (L : ℕ) :
    (∑ v ∈ Finset.Icc 1 L, ((2 ^ (L - v) : ℕ) : ℝ)) = ((2 ^ L - 1 : ℕ) : ℝ) := by
  have hnat : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) = 2 ^ L - 1 := by
    induction L with
    | zero => simp
    | succ L ih =>
        have hsplit : Finset.Icc 1 (L + 1) = insert 1 (Finset.Icc 2 (L + 1)) := by
          ext v; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), Nat.add_sub_cancel,
          show Finset.Icc 2 (L + 1) = (Finset.Icc 1 L).image (· + 1) by
            ext v; simp only [Finset.mem_Icc, Finset.mem_image]
            constructor <;> intro h
            · refine ⟨v - 1, ⟨by omega, by omega⟩, by omega⟩
            · rcases h with ⟨u, ⟨hu1, hu2⟩, rfl⟩; omega]
        rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
        simp_rw [show ∀ u, L + 1 - (u + 1) = L - u by intro u; omega]
        rw [ih]
        have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        rw [pow_succ']; omega
  exact_mod_cast hnat

private theorem ptp_col_dot_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let L := syrOrder p
    let P := syrModMatR p 3 L
    (∑ x : ZMod p, P x 0 * P x 0 = 1) ∧
    (∀ y : ZMod p, y ≠ 0 → (∑ x : ZMod p, P x 0 * P x y = 0) ∧ (∑ x : ZMod p, P x y * P x 0 = 0)) ∧
    (∀ y₁ : ZMod p, y₁ ≠ 0 → ∀ y₂ : ZMod p, y₂ ≠ 0 →
      (∀ s < L, y₁ = (2 : ZMod p) ^ s * y₂ → ∑ x : ZMod p, P x y₁ * P x y₂ = ((corrCosetQ L s : ℚ) : ℝ)) ∧
      ((∀ s < L, y₁ ≠ (2 : ZMod p) ^ s * y₂) → ∑ x : ZMod p, P x y₁ * P x y₂ = 0)) := by
  have ⟨hc2, hc3, _⟩ := prime_ge5_coprime23 (Fact.out : p.Prime) hp5
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  have hu3 : IsUnit ((3 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 3 p).mpr hc3
  have h2m : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
  have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
  have h3m : ((3 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu3
  have h3i : ((3 : ℕ) : ZMod p)⁻¹ * ((3 : ℕ) : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu3
  have hx₀ : ((3 : ℕ) : ZMod p) * (-((3 : ℕ) : ZMod p)⁻¹) + 1 = 0 := by
    calc ((3 : ℕ) : ZMod p) * (-((3 : ℕ) : ZMod p)⁻¹) + 1
        = -(((3 : ℕ) : ZMod p) * ((3 : ℕ) : ZMod p)⁻¹) + 1 := by ring
      _ = 0 := by rw [h3m]; ring
  have huniq : ∀ x : ZMod p, ((3 : ℕ) : ZMod p) * x + 1 = 0 → x = -((3 : ℕ) : ZMod p)⁻¹ := by
    intro x hx
    have h1 : ((3 : ℕ) : ZMod p) * x = -1 := eq_neg_of_add_eq_zero_left hx
    have h2 := congrArg (· * ((3 : ℕ) : ZMod p)⁻¹) h1
    calc x = (((3 : ℕ) : ZMod p)⁻¹ * ((3 : ℕ) : ZMod p)) * x := by rw [h3i, one_mul]
      _ = (((3 : ℕ) : ZMod p) * x) * ((3 : ℕ) : ZMod p)⁻¹ := by ring
      _ = -1 * ((3 : ℕ) : ZMod p)⁻¹ := h2
      _ = -((3 : ℕ) : ZMod p)⁻¹ := by ring
  set L := syrOrder p
  have hL : 0 < L := syrOrder_pos_of_prime hp5
  have h2L : (2 : ZMod p) ^ L = 1 := pow_orderOf_eq_one _
  set P := syrModMatR p 3 L
  have hx0_0 : P (-((3 : ℕ) : ZMod p)⁻¹) 0 = 1 := by
    dsimp only [P, syrModMatR]
    simp only [Matrix.of_apply, hx₀, zero_mul, ↓reduceIte]
    rw [← Finset.sum_div, sum_Icc_pow2 L]
    have h2L_gt1 : 1 < 2 ^ L := Nat.one_lt_pow hL.ne' (by decide)
    have hden0 : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt h2L_gt1).ne'
    exact div_self hden0
  have hx0_off : ∀ y : ZMod p, y ≠ 0 → P (-((3 : ℕ) : ZMod p)⁻¹) y = 0 := by
    intro y hy
    dsimp only [P, syrModMatR]
    simp only [Matrix.of_apply, hx₀, zero_mul]
    exact Finset.sum_eq_zero fun v _ => by simp only [hy.symm, ↓reduceIte]
  have hnot0 : ∀ x : ZMod p, x ≠ -((3 : ℕ) : ZMod p)⁻¹ → P x 0 = 0 := by
    intro x hx
    have hz : ((3 : ℕ) : ZMod p) * x + 1 ≠ 0 := fun h0 => hx (huniq x h0)
    dsimp only [P, syrModMatR]
    simp only [Matrix.of_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    have hmul : (((3 : ℕ) : ZMod p) * x + 1) * (2 : ZMod p)⁻¹ ^ v ≠ 0 :=
      mul_ne_zero hz (pow_ne_zero v (inv_ne_zero hu2.ne_zero))
    simp only [hmul, ↓reduceIte]
  have h00 : ∑ x : ZMod p, P x 0 * P x 0 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (-((3 : ℕ) : ZMod p)⁻¹))]
    have hrest : ∑ x ∈ Finset.univ.erase (-((3 : ℕ) : ZMod p)⁻¹), P x 0 * P x 0 = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hnot0 x (Finset.ne_of_mem_erase hx), zero_mul]
    rw [hx0_0, hrest]; ring
  have h0_cross : ∀ y : ZMod p, y ≠ 0 →
      (∑ x : ZMod p, P x 0 * P x y = 0) ∧ (∑ x : ZMod p, P x y * P x 0 = 0) := by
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
    exact sum_Icc_corrCoset L s hL hs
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
      exact hno ((v₂ + (L - v₁)) % L) (Nat.mod_lt _ hL) hmul
    · simp only [hmatch, ↓reduceIte]

/-- **Universal Exact `P_p^T P_p` Block-Circulant Structure (`∀ p ≥ 5` prime, `[HE1]`)**:
For every prime `p ≥ 5` (`L = syrOrder p`), `G = gramMat (syrModMatR p 3 L) = P_p^T P_p`
satisfies:
1. `G 0 0 = 1`, and `G 0 y = G y 0 = 0` for all `y ≠ 0`;
2. `G y₁ y₂ = ∑ r ∈ range L, if y₁ = 2^r * y₂ then (corrCosetQ L r : ℝ) else 0` for all `y₁, y₂ ≠ 0`;
3. `G y₁ y₂ = 0` whenever `y₁, y₂` lie in distinct `⟨2⟩`-cosets (`∀ r, y₁ ≠ 2^r * y₂`);
4. Every `⟨2⟩`-coset carries the identical `L × L` circulant entries `(corrCosetQ L d : ℝ)`
   with diagonal `((2^L + 1)/(2^L - 1)) / 3`. -/
theorem ptp_block_circulant {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let L := syrOrder p
    let G := gramMat (syrModMatR p 3 L)
    G 0 0 = 1 ∧
    (∀ y : ZMod p, y ≠ 0 → G 0 y = 0 ∧ G y 0 = 0) ∧
    (∀ y₁ : ZMod p, y₁ ≠ 0 → ∀ y₂ : ZMod p, y₂ ≠ 0 →
      G y₁ y₂ = ∑ r ∈ Finset.range L,
        if y₁ = (2 : ZMod p) ^ r * y₂ then ((corrCosetQ L r : ℚ) : ℝ) else 0) ∧
    (∀ y₁ : ZMod p, y₁ ≠ 0 → ∀ y₂ : ZMod p, y₂ ≠ 0 →
      (∀ r : ℕ, y₁ ≠ (2 : ZMod p) ^ r * y₂) → G y₁ y₂ = 0) ∧
    (∀ y : ZMod p, y ≠ 0 → ∀ d : ℕ, d < L →
      G ((2 : ZMod p) ^ d * y) y = ((corrCosetQ L d : ℚ) : ℝ) ∧
      G y y = (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1)) / 3) := by
  have hcol := ptp_col_dot_iff (p := p) hp5
  have hL : 0 < syrOrder p := syrOrder_pos_of_prime hp5
  have h2L : (2 : ZMod p) ^ syrOrder p = 1 := pow_orderOf_eq_one _
  have hG : ∀ y₁ y₂ : ZMod p,
      gramMat (syrModMatR p 3 (syrOrder p)) y₁ y₂ =
        ∑ x : ZMod p, syrModMatR p 3 (syrOrder p) x y₁ * syrModMatR p 3 (syrOrder p) x y₂ :=
    fun y₁ y₂ => by unfold gramMat; simp only [Matrix.mul_apply, Matrix.transpose_apply]
  refine ⟨by rw [hG]; exact hcol.1, fun y hy => by rw [hG, hG]; exact hcol.2.1 y hy,
    fun y₁ hy₁ y₂ hy₂ => ?_, fun y₁ hy₁ y₂ hy₂ hno => ?_, fun y hy d hd => ?_⟩
  · rw [hG]
    by_cases hex : ∃ s < syrOrder p, y₁ = (2 : ZMod p) ^ s * y₂
    · rcases hex with ⟨s, hs, hrel⟩
      rw [(hcol.2.2 y₁ hy₁ y₂ hy₂).1 s hs hrel]
      have hsum : (∑ r ∈ Finset.range (syrOrder p),
          if y₁ = (2 : ZMod p) ^ r * y₂ then ((corrCosetQ (syrOrder p) r : ℚ) : ℝ) else 0) =
          ((corrCosetQ (syrOrder p) s : ℚ) : ℝ) := by
        have huniq : ∀ r ∈ Finset.range (syrOrder p),
            (y₁ = (2 : ZMod p) ^ r * y₂) ↔ r = s := by
          intro r hr
          constructor
          · intro h
            have hpow : (2 : ZMod p) ^ r * y₂ = (2 : ZMod p) ^ s * y₂ := h.symm.trans hrel
            exact pow2_injOn_range hp5 r hr s (Finset.mem_range.mpr hs) (mul_right_cancel₀ hy₂ hpow)
          · rintro rfl; exact hrel
        have hite : ∀ r ∈ Finset.range (syrOrder p),
            (if y₁ = (2 : ZMod p) ^ r * y₂ then ((corrCosetQ (syrOrder p) r : ℚ) : ℝ) else 0) =
              if r = s then ((corrCosetQ (syrOrder p) s : ℚ) : ℝ) else 0 := by
          intro r hr
          by_cases hrs : r = s
          · subst hrs; simp only [hrel, ↓reduceIte]
          · have hne : y₁ ≠ (2 : ZMod p) ^ r * y₂ := fun h => hrs ((huniq r hr).mp h)
            simp only [hne, hrs, ↓reduceIte]
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range (syrOrder p)) s]
        simp only [Finset.mem_range.mpr hs, ↓reduceIte]
      exact hsum.symm
    · have hno : ∀ s < syrOrder p, y₁ ≠ (2 : ZMod p) ^ s * y₂ := fun s hs h => hex ⟨s, hs, h⟩
      rw [(hcol.2.2 y₁ hy₁ y₂ hy₂).2 hno]
      symm
      exact Finset.sum_eq_zero fun r hr => by simp only [hno r (Finset.mem_range.mp hr), ↓reduceIte]
  · rw [hG]
    refine (hcol.2.2 y₁ hy₁ y₂ hy₂).2 fun s _ => hno s
  · have hc2 := (prime_ge5_coprime23 (Fact.out : p.Prime) hp5).1
    have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
    have hy_d : (2 : ZMod p) ^ d * y ≠ 0 := mul_ne_zero (pow_ne_zero d hu2.ne_zero) hy
    rw [hG, hG]
    refine ⟨(hcol.2.2 ((2 : ZMod p) ^ d * y) hy_d y hy).1 d hd rfl, ?_⟩
    rw [(hcol.2.2 y hy y hy).1 0 hL (by rw [pow_zero, one_mul]), corrCosetQ_cast]
    simp only [Nat.sub_zero, pow_zero]
    have hden : (2 : ℝ) ^ syrOrder p - 1 ≠ 0 := by
      have hgt : (1 : ℝ) < (2 : ℝ) ^ syrOrder p := by
        exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ syrOrder p)
      linarith
    field_simp [hden]

/-- **Exact Partition & Cardinality of `⟨2⟩`-Cosets in `(ZMod p)ˣ` (`∀ p ≥ 5` prime)**:
`(cosetOrbits p L).card * L = p - 1`, `L ∣ p - 1`, every orbit has size `L`, and distinct orbits
are disjoint. -/
theorem cosetOrbits_partition_and_card {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let L := syrOrder p
    0 < L ∧
    (cosetOrbits p L).card * L = p - 1 ∧
    (cosetOrbits p L).card = (p - 1) / L ∧
    (∀ S ∈ cosetOrbits p L, S.card = L ∧ S.Nonempty ∧ (0 : ZMod p) ∉ S) ∧
    (∀ S₁ ∈ cosetOrbits p L, ∀ S₂ ∈ cosetOrbits p L, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
    (cosetOrbits p L).biUnion id = Finset.univ.erase (0 : ZMod p) := by
  set L := syrOrder p
  have hL : 0 < L := syrOrder_pos_of_prime hp5
  have h2L : (2 : ZMod p) ^ L = 1 := pow_orderOf_eq_one _
  have hc2 := (prime_ge5_coprime23 (Fact.out : p.Prime) hp5).1
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  have hmem_self : ∀ y : ZMod p, y ∈ cosetOf p L y := fun y =>
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL, by rw [pow_zero, one_mul]⟩
  have hzero_nmem : ∀ y : ZMod p, y ≠ 0 → (0 : ZMod p) ∉ cosetOf p L y := by
    intro y hy hmem
    rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
    exact mul_ne_zero (pow_ne_zero r hu2.ne_zero) hy hr
  have hcard_coset : ∀ y : ZMod p, y ≠ 0 → (cosetOf p L y).card = L := by
    intro y hy
    unfold cosetOf
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range L
    · intro a ha b hb heq
      exact pow2_injOn_range hp5 a ha b hb (mul_right_cancel₀ hy heq)
  have hsame_of_inter : ∀ y₁ y₂ : ZMod p, y₁ ≠ 0 → y₂ ≠ 0 →
      ∀ z : ZMod p, z ∈ cosetOf p L y₁ → z ∈ cosetOf p L y₂ →
        cosetOf p L y₁ = cosetOf p L y₂ := by
    intro y₁ y₂ hy₁ hy₂ z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨a, ha, ha_eq⟩
    rcases Finset.mem_image.mp hz₂ with ⟨b, hb, hb_eq⟩
    have ha_lt : a < L := Finset.mem_range.mp ha
    have hb_lt : b < L := Finset.mem_range.mp hb
    have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
    have hinv_a : (2 : ZMod p)⁻¹ ^ a = (2 : ZMod p) ^ (L - a) := by
      calc (2 : ZMod p)⁻¹ ^ a
          = (2 : ZMod p)⁻¹ ^ a * ((2 : ZMod p) ^ a * (2 : ZMod p) ^ (L - a)) := by
              rw [← pow_add, show a + (L - a) = L by omega, h2L, mul_one]
        _ = ((2 : ZMod p)⁻¹ ^ a * (2 : ZMod p) ^ a) * (2 : ZMod p) ^ (L - a) := by ring
        _ = (2 : ZMod p) ^ (L - a) := by rw [← mul_pow, h2i, one_pow, one_mul]
    have hy1_eq : y₁ = (2 : ZMod p) ^ (b + (L - a)) * y₂ := by
      have hmul := congrArg ((2 : ZMod p)⁻¹ ^ a * ·) (ha_eq.trans hb_eq.symm)
      have hL1 : (2 : ZMod p)⁻¹ ^ a * ((2 : ZMod p) ^ a * y₁) = y₁ := by
        rw [← mul_assoc, ← mul_pow, h2i, one_pow, one_mul]
      rw [hL1, ← mul_assoc, hinv_a, ← pow_add, add_comm (L - a) b] at hmul
      exact hmul
    have hsub : ∀ u₁ u₂ : ZMod p, (∃ k : ℕ, u₁ = (2 : ZMod p) ^ k * u₂) →
        cosetOf p L u₁ ⊆ cosetOf p L u₂ := by
      rintro u₁ u₂ ⟨k, rfl⟩ w hw
      rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
      refine Finset.mem_image.mpr ⟨(c + k) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL), ?_⟩
      have hq := Nat.div_add_mod (c + k) L
      rw [← mul_assoc, ← pow_add]
      conv_rhs => rw [← hq, pow_add, pow_mul, h2L, one_pow, one_mul]
    have hy2_eq : ∃ k : ℕ, y₂ = (2 : ZMod p) ^ k * y₁ := by
      have hinv_b : (2 : ZMod p)⁻¹ ^ b = (2 : ZMod p) ^ (L - b) := by
        calc (2 : ZMod p)⁻¹ ^ b
            = (2 : ZMod p)⁻¹ ^ b * ((2 : ZMod p) ^ b * (2 : ZMod p) ^ (L - b)) := by
                rw [← pow_add, show b + (L - b) = L by omega, h2L, mul_one]
          _ = ((2 : ZMod p)⁻¹ ^ b * (2 : ZMod p) ^ b) * (2 : ZMod p) ^ (L - b) := by ring
          _ = (2 : ZMod p) ^ (L - b) := by rw [← mul_pow, h2i, one_pow, one_mul]
      have hmul := congrArg ((2 : ZMod p)⁻¹ ^ b * ·) (hb_eq.trans ha_eq.symm)
      have hL1 : (2 : ZMod p)⁻¹ ^ b * ((2 : ZMod p) ^ b * y₂) = y₂ := by
        rw [← mul_assoc, ← mul_pow, h2i, one_pow, one_mul]
      rw [hL1, ← mul_assoc, hinv_b, ← pow_add, add_comm (L - b) a] at hmul
      exact ⟨a + (L - b), hmul⟩
    exact Finset.Subset.antisymm (hsub y₁ y₂ ⟨b + (L - a), hy1_eq⟩) (hsub y₂ y₁ hy2_eq)
  have hprops : ∀ S ∈ cosetOrbits p L, S.card = L ∧ S.Nonempty ∧ (0 : ZMod p) ∉ S := by
    intro S hS
    dsimp only [cosetOrbits] at hS
    rcases Finset.mem_image.mp hS with ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    exact ⟨hcard_coset y hy0, ⟨y, hmem_self y⟩, hzero_nmem y hy0⟩
  have hdisj : ∀ S₁ ∈ cosetOrbits p L, ∀ S₂ ∈ cosetOrbits p L, S₁ ≠ S₂ → Disjoint S₁ S₂ := by
    intro S₁ h1 S₂ h2 hne
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    dsimp only [cosetOrbits] at h1 h2
    rcases Finset.mem_image.mp h1 with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y₂, hy₂, rfl⟩
    exact hne (hsame_of_inter y₁ y₂ (Finset.mem_erase.mp hy₁).1 (Finset.mem_erase.mp hy₂).1 z hz1 hz2)
  have hbiu : (cosetOrbits p L).biUnion id = Finset.univ.erase (0 : ZMod p) := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨S, hS, hzS⟩ hz0
      subst hz0
      exact (hprops S hS).2.2 hzS
    · intro hz0
      refine ⟨cosetOf p L z, ?_, hmem_self z⟩
      dsimp only [cosetOrbits]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hz0, Finset.mem_univ z⟩, rfl⟩
  have hcard_mul : (cosetOrbits p L).card * L = p - 1 := by
    have hcard_u : ((cosetOrbits p L).biUnion id).card =
        ∑ S ∈ cosetOrbits p L, S.card :=
      Finset.card_biUnion fun S₁ h1 S₂ h2 hne => hdisj S₁ h1 S₂ h2 hne
    rw [hbiu, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ,
      ZMod.card p] at hcard_u
    have hsum_L : ∑ S ∈ cosetOrbits p L, S.card = (cosetOrbits p L).card * L := by
      calc ∑ S ∈ cosetOrbits p L, S.card
          = ∑ _S ∈ cosetOrbits p L, L := Finset.sum_congr rfl fun S hS => (hprops S hS).1
        _ = (cosetOrbits p L).card * L := by rw [Finset.sum_const, smul_eq_mul]
    rw [hsum_L] at hcard_u
    exact hcard_u.symm
  refine ⟨hL, hcard_mul, ?_, hprops, hdisj, hbiu⟩
  rw [← hcard_mul, Nat.mul_div_left _ hL]

private theorem mem_cosetOf_mul_two {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (y₀ y : ZMod p) :
    (2 * y ∈ cosetOf p (syrOrder p) y₀) ↔ (y ∈ cosetOf p (syrOrder p) y₀) := by
  set L := syrOrder p
  have hL : 0 < L := syrOrder_pos_of_prime hp5
  have h2L : (2 : ZMod p) ^ L = 1 := pow_orderOf_eq_one _
  unfold cosetOf
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, hr_eq⟩
    refine ⟨(r + (L - 1)) % L, Nat.mod_lt _ hL, ?_⟩
    have hq := Nat.div_add_mod (r + (L - 1)) L
    have hyL : y = (2 : ZMod p) ^ (L - 1) * (2 * y) := by
      rw [← mul_assoc, ← pow_succ, show L - 1 + 1 = L by omega, h2L, one_mul]
    rw [hyL, ← hr_eq, ← mul_assoc, ← pow_add]
    conv_rhs => rw [add_comm (L - 1) r, ← hq, pow_add, pow_mul, h2L, one_pow, one_mul]
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(r + 1) % L, Nat.mod_lt _ hL, ?_⟩
    have hq := Nat.div_add_mod (r + 1) L
    rw [← mul_assoc, ← pow_succ']
    conv_rhs => rw [← hq, pow_add, pow_mul, h2L, one_pow, one_mul]

/-- **Universal Coset-Invariant `1`-Eigenspace of `P_p^T P_p` & `C_p^T C_p` (`∀ p ≥ 5` prime, `[HE1]`)**:
1. Every `⟨2⟩`-coset-invariant `v` satisfies `(P_p^T P_p) *ᵥ v = v`.
2. Explicit linearly independent coset-indicator basis of dimension `1 + (p - 1)/L` on `P_p^T P_p`.
3. Every coset-invariant `v ⊥ 1` (`∑ x, v x = 0`) satisfies `(C_p^T C_p) *ᵥ v = v` and `‖C_p v‖₂ = ‖v‖₂`.
4. Whenever `L < p - 1`, `1` is an eigenvalue of `C_p^T C_p` via an explicit nonzero `v ⊥ 1`. -/
theorem coset_invariant_one_eigenspace {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    let L := syrOrder p
    let P := syrModMatR p 3 L
    let C := syrCenteredR p 3 L
    (∀ v : ZMod p → ℝ, (∀ y : ZMod p, y ≠ 0 → v (2 * y) = v y) → gramMat P *ᵥ v = v) ∧
    (let basis : Option {S // S ∈ cosetOrbits p L} → ZMod p → ℝ := fun o z =>
      match o with | none => if z = 0 then 1 else 0 | some S => if z ∈ S.1 then 1 else 0
     Fintype.card (Option {S // S ∈ cosetOrbits p L}) = 1 + (p - 1) / L ∧
     LinearIndependent ℝ basis ∧
     ∀ i, gramMat P *ᵥ basis i = basis i) ∧
    (∀ v : ZMod p → ℝ, (∀ y : ZMod p, y ≠ 0 → v (2 * y) = v y) → ∑ x, v x = 0 →
      gramMat C *ᵥ v = v ∧ ∑ x, (C *ᵥ v) x ^ 2 = ∑ x, v x ^ 2) ∧
    (L < p - 1 → ∃ v : ZMod p → ℝ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
      gramMat C *ᵥ v = v ∧ ∑ x, (C *ᵥ v) x ^ 2 = ∑ x, v x ^ 2) := by
  have hbc := ptp_block_circulant (p := p) hp5
  have hpart := cosetOrbits_partition_and_card (p := p) hp5
  set L := syrOrder p
  have hL : 0 < L := hpart.1
  have hc2 := (prime_ge5_coprime23 (Fact.out : p.Prime) hp5).1
  have hc3 := (prime_ge5_coprime23 (Fact.out : p.Prime) hp5).2.1
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  have hDS := (syrModMatR_doublyStochastic (p := p) (L := L) hp5 hL hc3 hc2).1
  have hv_pow : ∀ v : ZMod p → ℝ, (∀ y : ZMod p, y ≠ 0 → v (2 * y) = v y) →
      ∀ r : ℕ, ∀ y : ZMod p, y ≠ 0 → v ((2 : ZMod p) ^ r * y) = v y := by
    intro v hv r
    induction r with
    | zero => intro y _; rw [pow_zero, one_mul]
    | succ r ih =>
        intro y hy
        have hry : (2 : ZMod p) ^ r * y ≠ 0 := mul_ne_zero (pow_ne_zero r hu2.ne_zero) hy
        rw [pow_succ', mul_assoc, hv _ hry, ih y hy]
  have heig_P : ∀ v : ZMod p → ℝ, (∀ y : ZMod p, y ≠ 0 → v (2 * y) = v y) →
      gramMat (syrModMatR p 3 L) *ᵥ v = v := by
    intro v hv
    ext x
    change ∑ y : ZMod p, gramMat (syrModMatR p 3 L) x y * v y = v x
    by_cases hx : x = 0
    · subst hx
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      have hrest : ∑ y ∈ Finset.univ.erase (0 : ZMod p),
          gramMat (syrModMatR p 3 L) 0 y * v y = 0 :=
        Finset.sum_eq_zero fun y hy => by
          rw [(hbc.2.1 y (Finset.mem_erase.mp hy).1).1, zero_mul]
      rw [hbc.1, one_mul, hrest, add_zero]
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      have h0_term : gramMat (syrModMatR p 3 L) x 0 * v 0 = 0 := by
        rw [(hbc.2.1 x hx).2, zero_mul]
      rw [h0_term, zero_add]
      have hterm : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
          gramMat (syrModMatR p 3 L) x y * v y = gramMat (syrModMatR p 3 L) x y * v x := by
        intro y hy
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        rw [hbc.2.2.1 x hx y hy0]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrel : x = (2 : ZMod p) ^ r * y
        · simp only [hrel, ↓reduceIte]
          rw [hv_pow v hv r y hy0]
        · simp only [hrel, ↓reduceIte, zero_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      have hrow_sum : ∑ y ∈ Finset.univ.erase (0 : ZMod p), gramMat (syrModMatR p 3 L) x y = 1 := by
        have hrew : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
            gramMat (syrModMatR p 3 L) x y = ∑ r ∈ Finset.range L,
              if x = (2 : ZMod p) ^ r * y then ((corrCosetQ L r : ℚ) : ℝ) else 0 :=
          fun y hy => hbc.2.2.1 x hx y (Finset.mem_erase.mp hy).1
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        have h_each : ∀ r ∈ Finset.range L,
            (∑ y ∈ Finset.univ.erase (0 : ZMod p),
              if x = (2 : ZMod p) ^ r * y then ((corrCosetQ L r : ℚ) : ℝ) else 0) =
              ((corrCosetQ L r : ℚ) : ℝ) := by
          intro r _
          let y₀ : ZMod p := (2 : ZMod p)⁻¹ ^ r * x
          have h2m : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu2
          have h2i : (2 : ZMod p)⁻¹ * (2 : ZMod p) = 1 := ZMod.inv_mul_of_unit _ hu2
          have hy₀_mem : y₀ ∈ Finset.univ.erase (0 : ZMod p) :=
            Finset.mem_erase.mpr ⟨mul_ne_zero (pow_ne_zero r (inv_ne_zero hu2.ne_zero)) hx, Finset.mem_univ _⟩
          have hite : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
              (if x = (2 : ZMod p) ^ r * y then ((corrCosetQ L r : ℚ) : ℝ) else 0) =
                if y = y₀ then ((corrCosetQ L r : ℚ) : ℝ) else 0 := by
            intro y _
            have heq : (x = (2 : ZMod p) ^ r * y) ↔ y = y₀ := by
              constructor
              · intro h
                have h1 := congrArg ((2 : ZMod p)⁻¹ ^ r * ·) h
                calc y = ((2 : ZMod p)⁻¹ ^ r * (2 : ZMod p) ^ r) * y := by
                        rw [← mul_pow, h2i, one_pow, one_mul]
                  _ = (2 : ZMod p)⁻¹ ^ r * ((2 : ZMod p) ^ r * y) := by ring
                  _ = y₀ := h1.symm
              · rintro rfl
                dsimp only [y₀]
                rw [← mul_assoc, ← mul_pow, h2m, one_pow, one_mul]
            by_cases hc : y = y₀
            · subst hc; simp only [heq.mpr rfl, ↓reduceIte]
            · have hc' : x ≠ (2 : ZMod p) ^ r * y := fun h => hc (heq.mp h)
              simp only [hc, hc', ↓reduceIte]
          rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.univ.erase (0 : ZMod p)) y₀]
          simp only [hy₀_mem, ↓reduceIte]
        rw [Finset.sum_congr rfl h_each]
        exact sum_corrCoset_eq_one L hL
      rw [hrow_sum, one_mul]
  have hbasis_prop :
      let basis : Option {S // S ∈ cosetOrbits p L} → ZMod p → ℝ := fun o z =>
        match o with | none => if z = 0 then 1 else 0 | some S => if z ∈ S.1 then 1 else 0
      Fintype.card (Option {S // S ∈ cosetOrbits p L}) = 1 + (p - 1) / L ∧
      LinearIndependent ℝ basis ∧
      ∀ i, gramMat (syrModMatR p 3 L) *ᵥ basis i = basis i := by
    intro basis
    have hcard : Fintype.card (Option {S // S ∈ cosetOrbits p L}) = 1 + (p - 1) / L := by
      rw [Fintype.card_option, Fintype.card_coe, hpart.2.2.1, add_comm]
    have hli : LinearIndependent ℝ basis := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h0 : (∑ j : Option {S // S ∈ cosetOrbits p L}, g j • basis j) 0 = 0 := by rw [hg]; rfl
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0
      cases i with
      | none =>
          rw [Fintype.sum_option] at h0
          have htail : ∑ x : {S // S ∈ cosetOrbits p L}, g (some x) * basis (some x) 0 = 0 :=
            Finset.sum_eq_zero fun x _ => by
              dsimp only [basis]
              simp only [(hpart.2.2.2.1 x.1 x.2).2.2, ↓reduceIte, mul_zero]
          rw [htail, add_zero] at h0
          dsimp only [basis] at h0
          simpa using h0
      | some S =>
          rcases (hpart.2.2.2.1 S.1 S.2).2.1 with ⟨y, hyS⟩
          have hy0 : y ≠ 0 := fun h => by subst h; exact (hpart.2.2.2.1 S.1 S.2).2.2 hyS
          have hy_eval : (∑ j : Option {S // S ∈ cosetOrbits p L}, g j • basis j) y = 0 := by
            rw [hg]; rfl
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option] at hy_eval
          have hnone : g none * basis none y = 0 := by simp [basis, hy0]
          have hsome : ∑ x : {S // S ∈ cosetOrbits p L}, g (some x) * basis (some x) y = g (some S) := by
            have hite : ∀ x : {S // S ∈ cosetOrbits p L},
                g (some x) * basis (some x) y = if x = S then g (some S) else 0 := by
              intro x
              by_cases hxs : x = S
              · subst hxs; simp only [basis, hyS, ↓reduceIte, mul_one]
              · have hx_nmem : y ∉ x.1 := fun hyx =>
                  (Finset.disjoint_left.mp (hpart.2.2.2.2.1 x.1 x.2 S.1 S.2 (fun h => hxs (Subtype.ext h))) hyx hyS)
                simp only [basis, hx_nmem, hxs, ↓reduceIte, mul_zero]
            rw [Finset.sum_congr rfl (fun x _ => hite x), Finset.sum_ite_eq' Finset.univ S]
            simp
          rw [hnone, zero_add, hsome] at hy_eval
          exact hy_eval
    have heig_b : ∀ i, gramMat (syrModMatR p 3 L) *ᵥ basis i = basis i := by
      intro i
      refine heig_P (basis i) fun y hy => ?_
      cases i with
      | none =>
          have h2y : (2 : ZMod p) * y ≠ 0 := mul_ne_zero hu2.ne_zero hy
          simp [basis, hy, h2y]
      | some S =>
          dsimp only [basis]
          have hS2 := S.2
          dsimp only [cosetOrbits] at hS2
          rcases Finset.mem_image.mp hS2 with ⟨y₀, _, hS_eq⟩
          have hy_iff : (2 * y ∈ S.1) ↔ (y ∈ S.1) := by
            rw [← hS_eq]; exact mem_cosetOf_mul_two hp5 y₀ y
          by_cases hyS : y ∈ S.1
          · simp [hyS, hy_iff.mpr hyS]
          · simp [hyS, mt hy_iff.mp hyS]
    exact ⟨hcard, hli, heig_b⟩
  have heig_C : ∀ v : ZMod p → ℝ, (∀ y : ZMod p, y ≠ 0 → v (2 * y) = v y) → ∑ x, v x = 0 →
      gramMat (syrCenteredR p 3 L) *ᵥ v = v ∧
        ∑ x, (syrCenteredR p 3 L *ᵥ v) x ^ 2 = ∑ x, v x ^ 2 := by
    intro v hv hsum0
    set P := syrModMatR p 3 L
    set U : Matrix (ZMod p) (ZMod p) ℝ := (1 / (p : ℝ)) • Matrix.of (fun _ _ => 1)
    have hC_eq : syrCenteredR p 3 L = P - U := rfl
    have hUv : U *ᵥ v = 0 := by
      ext x
      change ∑ y : ZMod p, ((1 / (p : ℝ)) * 1) * v y = 0
      simp_rw [mul_one, ← Finset.mul_sum, hsum0, mul_zero]
    have hCv : syrCenteredR p 3 L *ᵥ v = P *ᵥ v := by
      rw [hC_eq, Matrix.sub_mulVec, hUv, sub_zero]
    have hPv_sum : ∑ x : ZMod p, (P *ᵥ v) x = 0 := by
      change ∑ x : ZMod p, ∑ y : ZMod p, P x y * v y = 0
      rw [Finset.sum_comm]
      have hterm : ∀ y : ZMod p, (∑ x : ZMod p, P x y * v y) = v y := by
        intro y
        rw [← Finset.sum_mul, hDS.2 y, one_mul]
      rw [Finset.sum_congr rfl (fun y _ => hterm y), hsum0]
    have hUTw : Uᵀ *ᵥ (P *ᵥ v) = 0 := by
      ext x
      change ∑ y : ZMod p, ((1 / (p : ℝ)) * 1) * (P *ᵥ v) y = 0
      simp_rw [mul_one, ← Finset.mul_sum, hPv_sum, mul_zero]
    have hGC : gramMat (syrCenteredR p 3 L) *ᵥ v = v := by
      unfold gramMat
      rw [← Matrix.mulVec_mulVec, hCv, hC_eq, Matrix.transpose_sub, Matrix.sub_mulVec, hUTw, sub_zero,
        Matrix.mulVec_mulVec]
      exact heig_P v hv
    have hnorm : ∑ x, (syrCenteredR p 3 L *ᵥ v) x ^ 2 = ∑ x, v x ^ 2 := by
      have hdot : dotProduct (syrCenteredR p 3 L *ᵥ v) (syrCenteredR p 3 L *ᵥ v) = dotProduct v v := by
        calc dotProduct (syrCenteredR p 3 L *ᵥ v) (syrCenteredR p 3 L *ᵥ v)
            = dotProduct (v ᵥ* (syrCenteredR p 3 L)ᵀ) (syrCenteredR p 3 L *ᵥ v) := by
                conv_lhs => arg 1; rw [← Matrix.vecMul_transpose (syrCenteredR p 3 L) v]
          _ = dotProduct v ((syrCenteredR p 3 L)ᵀ *ᵥ (syrCenteredR p 3 L *ᵥ v)) := by
                rw [← Matrix.dotProduct_mulVec]
          _ = dotProduct v (gramMat (syrCenteredR p 3 L) *ᵥ v) := by
                unfold gramMat; rw [← Matrix.mulVec_mulVec]
          _ = dotProduct v v := by rw [hGC]
      simpa [dotProduct, sq] using hdot
    exact ⟨hGC, hnorm⟩
  refine ⟨heig_P, hbasis_prop, heig_C, fun hL_lt => ?_⟩
  have h2orb : 2 ≤ (cosetOrbits p L).card := by
    have hmul := hpart.2.1
    nlinarith [hL]
  obtain ⟨S₁, h1, S₂, h2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (cosetOrbits p L).card)
  let v : ZMod p → ℝ := fun z => (if z ∈ S₁ then 1 else 0) - (if z ∈ S₂ then 1 else 0)
  obtain ⟨y₁, hy₁⟩ := (hpart.2.2.2.1 S₁ h1).2.1
  have hy₁_nmem : y₁ ∉ S₂ := Finset.disjoint_left.mp (hpart.2.2.2.2.1 S₁ h1 S₂ h2 hne) hy₁
  have hv_ne0 : v ≠ 0 := fun h => by
    have hv1 := congrFun h y₁
    dsimp only [v] at hv1
    simp only [hy₁, hy₁_nmem, ↓reduceIte, sub_zero] at hv1
    norm_num at hv1
  have hv_inv : ∀ y : ZMod p, y ≠ 0 → v (2 * y) = v y := by
    intro y _
    dsimp only [v]
    have h1' := h1
    have h2' := h2
    dsimp only [cosetOrbits] at h1' h2'
    rcases Finset.mem_image.mp h1' with ⟨a₁, _, hS1⟩
    rcases Finset.mem_image.mp h2' with ⟨a₂, _, hS2⟩
    have i1 : (2 * y ∈ S₁) ↔ (y ∈ S₁) := by rw [← hS1]; exact mem_cosetOf_mul_two hp5 a₁ y
    have i2 : (2 * y ∈ S₂) ↔ (y ∈ S₂) := by rw [← hS2]; exact mem_cosetOf_mul_two hp5 a₂ y
    by_cases hA : y ∈ S₁ <;> by_cases hB : y ∈ S₂ <;> simp [hA, hB, i1, i2]
  have hv_sum0 : ∑ x : ZMod p, v x = 0 := by
    dsimp only [v]
    rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, (hpart.2.2.2.1 S₁ h1).1,
      (hpart.2.2.2.1 S₂ h2).1, sub_self]
  exact ⟨v, hv_ne0, hv_sum0, heig_C v hv_inv hv_sum0⟩

private theorem poisson_circulant_kernel {L : ℕ} (hL : 0 < L) (θ : ℝ) (ζ : ℂ)
    (hζL : ζ ^ L = 1) (hcos : ζ + ζ⁻¹ = 2 * (Real.cos θ : ℂ)) :
    ∑ r ∈ Finset.range L, (corrCosetQ L r : ℂ) * ζ ^ r =
      ((1 / (5 - 4 * Real.cos θ) : ℝ) : ℂ) := by
  have hζ0 : ζ ≠ 0 := fun h => by
    have : (0 : ℂ) ^ L = 1 := by simpa [h] using hζL
    simp [hL.ne'] at this
  have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
    exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ L)
  have h2L_ne1C : (2 : ℂ) ^ L ≠ 1 := by
    intro h
    have hre := congrArg Complex.re h
    rw [show (2 : ℂ) ^ L = (((2 : ℝ) ^ L : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re] at hre
    have : (2 : ℝ) ^ L = 1 := by simpa using hre
    linarith
  have h2L_sub_ne : (2 : ℂ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_ne1C
  have hz2_ne1 : ζ / 2 ≠ 1 := by
    intro h
    have hpow := congrArg (· ^ L) h
    rw [div_pow, hζL, one_pow, div_eq_one_iff_eq (pow_ne_zero L (by norm_num))] at hpow
    exact h2L_ne1C hpow.symm
  have h2z_ne1 : 2 * ζ ≠ 1 := by
    intro h
    have hpow := congrArg (· ^ L) h
    rw [mul_pow, hζL, mul_one, one_pow] at hpow
    exact h2L_ne1C hpow
  have h2sub_ne : 2 - ζ ≠ 0 := fun h => hz2_ne1 (by
    calc ζ / 2 = 2 / 2 := by rw [show ζ = 2 by linear_combination -h]
      _ = 1 := by norm_num)
  have h12z_ne : 1 - 2 * ζ ≠ 0 := sub_ne_zero.mpr h2z_ne1.symm
  have h54R : (1 : ℝ) ≤ 5 - 4 * Real.cos θ := by linarith [Real.cos_le_one θ]
  have h54C : (5 - 4 * (Real.cos θ : ℂ)) ≠ 0 := by
    exact_mod_cast (by linarith : 5 - 4 * Real.cos θ ≠ 0)
  have hsum1 : ∑ r ∈ Finset.range L, (2 : ℂ) ^ (L - r) * ζ ^ r =
      (1 - (2 : ℂ) ^ L) / (ζ / 2 - 1) := by
    have hterm : ∀ r ∈ Finset.range L, (2 : ℂ) ^ (L - r) * ζ ^ r = (2 : ℂ) ^ L * (ζ / 2) ^ r := by
      intro r hr
      have hrL : r ≤ L := (Finset.mem_range.mp hr).le
      rw [pow_sub₀ (2 : ℂ) (by norm_num) hrL, div_pow, div_eq_mul_inv]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geom_sum_eq hz2_ne1 L, div_pow, hζL]
    field_simp [pow_ne_zero L (show (2 : ℂ) ≠ 0 by norm_num)]
  have hsum2 : ∑ r ∈ Finset.range L, (2 : ℂ) ^ r * ζ ^ r =
      ((2 : ℂ) ^ L - 1) / (2 * ζ - 1) := by
    have hterm : ∀ r ∈ Finset.range L, (2 : ℂ) ^ r * ζ ^ r = (2 * ζ) ^ r := fun r _ => by rw [mul_pow]
    rw [Finset.sum_congr rfl hterm, geom_sum_eq h2z_ne1 L, mul_pow, hζL, mul_one]
  have hsplit : ∑ r ∈ Finset.range L, (corrCosetQ L r : ℂ) * ζ ^ r =
      (∑ r ∈ Finset.range L, (2 : ℂ) ^ (L - r) * ζ ^ r +
       ∑ r ∈ Finset.range L, (2 : ℂ) ^ r * ζ ^ r) / (3 * ((2 : ℂ) ^ L - 1)) := by
    have hterm : ∀ r ∈ Finset.range L,
        (corrCosetQ L r : ℂ) * ζ ^ r =
          ((2 : ℂ) ^ (L - r) * ζ ^ r + (2 : ℂ) ^ r * ζ ^ r) / (3 * ((2 : ℂ) ^ L - 1)) := by
      intro r _; unfold corrCosetQ; push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_add_distrib]
  rw [hsplit, hsum1, hsum2]
  have hzz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
  have h_quad : (2 - ζ) * (1 - 2 * ζ) = -ζ * (5 - 4 * (Real.cos θ : ℂ)) := by
    rw [show 5 - 4 * (Real.cos θ : ℂ) = 5 - 2 * (ζ + ζ⁻¹) by rw [hcos]; ring]
    linear_combination -2 * hzz
  have hnum_den : (1 - (2 : ℂ) ^ L) / (ζ / 2 - 1) + ((2 : ℂ) ^ L - 1) / (2 * ζ - 1) =
      3 * ((2 : ℂ) ^ L - 1) / (5 - 4 * (Real.cos θ : ℂ)) := by
    rw [show ζ / 2 - 1 = -(2 - ζ) / 2 by ring, show 2 * ζ - 1 = -(1 - 2 * ζ) by ring]
    field_simp [h2sub_ne, h12z_ne, h54C]
    calc (-((1 - 2 ^ L) * 2 * (1 - 2 * ζ)) + -((2 - ζ) * (2 ^ L - 1))) * (5 - 4 * ↑(Real.cos θ))
        = (2 ^ L - 1) * (-3 * ζ) * (5 - 4 * ↑(Real.cos θ)) := by ring
      _ = 3 * (2 ^ L - 1) * (-ζ * (5 - 4 * ↑(Real.cos θ))) := by ring
      _ = 3 * (2 ^ L - 1) * ((2 - ζ) * (1 - 2 * ζ)) := by rw [← h_quad]
      _ = (2 - ζ) * (2 ^ L - 1) * (1 - 2 * ζ) * 3 := by ring
  rw [hnum_den]
  push_cast
  field_simp [h2L_sub_ne, h54C]

/-- **Universal Exact Circulant Eigenvalues `μ_j(L) = 1 / (5 - 4 cos(2π j/L))`, Fourier Trace
Sum Rule, & Spectral Derivation of `Tr(C_p^T C_p)` (`∀ p ≥ 5` prime, `[HF1]`)**:
1. Universal spectral band: `1/9 ≤ μ_j(L) ≤ 1` for every `θ : ℝ`, with `μ_0 = 1`.
2. Explicit complex DFT eigenvectors `v_{y, j}` on every `⟨2⟩`-coset `[y]` (`y ≠ 0`) with exact
   eigenvalue `μ_j(L) = 1 / (5 - 4 cos(2π j / L))`.
3. Exact Fourier trace sum rule for ALL `L ≥ 1`:
   `∑_{j=0}^{L-1} 1 / (5 - 4 cos(2π j / L)) = (L / 3) * (2^L + 1) / (2^L - 1)`.
4. Spectral derivation of `Tr(C_p^T C_p)`:
   `Tr(C_p^T C_p) = ((p - 1) / L) * ∑_{j=0}^{L-1} μ_j(L) = ((p - 1) / 3) * (2^L + 1) / (2^L - 1)`. -/
theorem circulant_eigenvalue_spectrum_and_fourier_trace :
    (∀ θ : ℝ, (1 : ℝ) / 9 ≤ 1 / (5 - 4 * Real.cos θ) ∧ 1 / (5 - 4 * Real.cos θ) ≤ 1) ∧
    (1 : ℝ) / (5 - 4 * Real.cos 0) = 1 ∧
    (∀ (L : ℕ), 0 < L →
      ∑ j ∈ Finset.range L, 1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) =
        ((L : ℝ) / 3) * (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1))) ∧
    (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
      let L := syrOrder p
      let G := gramMat (syrModMatR p 3 L)
      (∀ y : ZMod p, y ≠ 0 → ∀ j : ℕ,
        let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (L : ℂ))
        let v : ZMod p → ℂ := fun z =>
          ∑ b ∈ Finset.range L, if z = (2 : ZMod p) ^ b * y then ω ^ b else 0
        v ≠ 0 ∧
        (G.map Complex.ofReal) *ᵥ v =
          ((1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ) • v)) ∧
      (gramMat (syrCenteredR p 3 L)).trace =
        (((p - 1 : ℕ) : ℝ) / (L : ℝ)) *
          ∑ j ∈ Finset.range L, 1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) ∧
      (gramMat (syrCenteredR p 3 L)).trace =
        (((p - 1 : ℕ) : ℝ) / 3) * (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1))) := by
  have hband : ∀ θ : ℝ, (1 : ℝ) / 9 ≤ 1 / (5 - 4 * Real.cos θ) ∧ 1 / (5 - 4 * Real.cos θ) ≤ 1 := by
    intro θ
    have hc1 := Real.neg_one_le_cos θ
    have hc2 := Real.cos_le_one θ
    have hpos : (0 : ℝ) < 5 - 4 * Real.cos θ := by linarith
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hpos]; linarith
    · rw [div_le_iff₀ hpos]; linarith
  have h0 : (1 : ℝ) / (5 - 4 * Real.cos 0) = 1 := by rw [Real.cos_zero]; norm_num
  have hfourier : ∀ L : ℕ, 0 < L →
      ∑ j ∈ Finset.range L, 1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) =
        ((L : ℝ) / 3) * (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1)) := by
    intro L hL
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (L : ℂ))
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hωL : ω ^ L = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      rw [show (L : ℂ) * (2 * Real.pi * Complex.I / (L : ℂ)) = 2 * Real.pi * Complex.I by
        field_simp [hL_ne]]
      exact Complex.exp_two_pi_mul_I
    have h_pt : ∀ j ∈ Finset.range L,
        ((1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ) =
          ∑ r ∈ Finset.range L, (corrCosetQ L r : ℂ) * (ω ^ r) ^ j := by
      intro j _
      let ζ : ℂ := ω ^ j
      have hζL : ζ ^ L = 1 := by dsimp only [ζ]; rw [← pow_mul, mul_comm j L, pow_mul, hωL, one_pow]
      have hζ_exp : ζ = Complex.exp (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ζ, ω]
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have hcos : ζ + ζ⁻¹ = 2 * (Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℂ) := by
        rw [hζ_exp, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
          Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      have hp := poisson_circulant_kernel hL (2 * Real.pi * (j : ℝ) / (L : ℝ)) ζ hζL hcos
      refine hp.symm.trans ?_
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [ζ]
      rw [← pow_mul, ← pow_mul, mul_comm j r]
    have hω_r_ne1 : ∀ r : ℕ, 1 ≤ r → r < L → ω ^ r ≠ 1 := by
      intro r hr1 hrL heq
      dsimp only [ω] at heq
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨n, hn⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        have h1 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero h1) Complex.I_ne_zero
      have h_eqC : ((r : ℂ) / (L : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [← hn]; ring
      have h_div := mul_right_cancel₀ hpi h_eqC
      have h_re := congrArg Complex.re h_div
      have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
      have h_eqR : (r : ℝ) / (L : ℝ) = (n : ℝ) := by simpa using h_re
      have h_mulR : (r : ℝ) = (n : ℝ) * (L : ℝ) := (div_eq_iff hL_posR.ne').mp h_eqR
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have hr0 : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
        nlinarith
      have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℤ) < n from Int.cast_pos.mp hn_pos)
      have hr_lt : (r : ℝ) < (L : ℝ) := Nat.cast_lt.mpr hrL
      have : (L : ℝ) ≤ (n : ℝ) * (L : ℝ) := by
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        nlinarith
      linarith
    have hsumC :
        (∑ j ∈ Finset.range L, ((1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ)) =
          (L : ℂ) * (corrCosetQ L 0 : ℂ) := by
      rw [Finset.sum_congr rfl h_pt, Finset.sum_comm]
      have hswap : ∀ r ∈ Finset.range L,
          (∑ j ∈ Finset.range L, (corrCosetQ L r : ℂ) * (ω ^ r) ^ j) =
            (corrCosetQ L r : ℂ) * ∑ j ∈ Finset.range L, (ω ^ r) ^ j :=
        fun r _ => by rw [← Finset.mul_sum]
      rw [Finset.sum_congr rfl hswap]
      have hsplit_r' : ∑ r ∈ Finset.range L, (corrCosetQ L r : ℂ) * ∑ j ∈ Finset.range L, (ω ^ r) ^ j =
          (corrCosetQ L 0 : ℂ) * (L : ℂ) +
          ∑ r ∈ Finset.range (L - 1), (corrCosetQ L (1 + r) : ℂ) * ∑ j ∈ Finset.range L, (ω ^ (1 + r)) ^ j := by
        have hsum_add := Finset.sum_range_add
          (fun r => (corrCosetQ L r : ℂ) * ∑ j ∈ Finset.range L, (ω ^ r) ^ j) 1 (L - 1)
        rw [show 1 + (L - 1) = L by omega] at hsum_add
        rw [hsum_add]
        simp
      have htail : ∑ r ∈ Finset.range (L - 1),
          (corrCosetQ L (1 + r) : ℂ) * ∑ j ∈ Finset.range L, (ω ^ (1 + r)) ^ j = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxlt : x < L - 1 := Finset.mem_range.mp hx
        have hne := hω_r_ne1 (1 + x) (by omega) (by omega)
        rw [geom_sum_eq hne L, ← pow_mul, mul_comm (1 + x) L,
          pow_mul, hωL, one_pow, sub_self, zero_div, mul_zero]
      rw [hsplit_r', htail, add_zero, mul_comm]
    have hre := congrArg Complex.re hsumC
    have hL_re :
        (∑ j ∈ Finset.range L, ((1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) : ℝ) : ℂ)).re =
          ∑ j ∈ Finset.range L, 1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
    rw [hL_re] at hre
    rw [hre]
    have hr_eq : ((L : ℂ) * (corrCosetQ L 0 : ℂ)).re = ((L : ℝ) * (corrCosetQ L 0 : ℝ)) := by
      rw [show (L : ℂ) * (corrCosetQ L 0 : ℂ) = (((L : ℝ) * (corrCosetQ L 0 : ℝ) : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]
    rw [hr_eq]
    have h2L_gt1 : (1 : ℝ) < (2 : ℝ) ^ L := by
      exact_mod_cast (Nat.one_lt_pow hL.ne' (by decide) : 1 < 2 ^ L)
    have hden : (2 : ℝ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
    unfold corrCosetQ
    push_cast
    simp only [Nat.sub_zero, pow_zero]
    field_simp [hden]
  refine ⟨hband, h0, hfourier, fun p _ hp5 => ?_⟩
  set L := syrOrder p
  have hL : 0 < L := syrOrder_pos_of_prime hp5
  have h2L : (2 : ZMod p) ^ L = 1 := pow_orderOf_eq_one _
  have hbc := ptp_block_circulant (p := p) hp5
  have hc2 := (prime_ge5_coprime23 (Fact.out : p.Prime) hp5).1
  have hu2 : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hc2
  have heig : ∀ y : ZMod p, y ≠ 0 → ∀ j : ℕ,
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (L : ℂ))
      let v : ZMod p → ℂ := fun z =>
        ∑ b ∈ Finset.range L, if z = (2 : ZMod p) ^ b * y then ω ^ b else 0
      v ≠ 0 ∧
      ((gramMat (syrModMatR p 3 L)).map Complex.ofReal) *ᵥ v =
        ((1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ) • v) := by
    intro y hy j ω v
    have hωL : ω ^ L = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
      rw [show (L : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (L : ℂ)) =
          ((j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hL_ne]]
      exact Complex.exp_int_mul_two_pi_mul_I (j : ℤ)
    have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
    have hvy : v y = 1 := by
      dsimp only [v]
      have huniq : ∀ b ∈ Finset.range L, (y = (2 : ZMod p) ^ b * y) ↔ b = 0 := by
        intro b hb
        constructor
        · intro h
          have hpow : (2 : ZMod p) ^ 0 * y = (2 : ZMod p) ^ b * y := by simpa using h
          exact (pow2_injOn_range hp5 0 (Finset.mem_range.mpr hL) b hb (mul_right_cancel₀ hy hpow)).symm
        · rintro rfl; simp
      have hite : ∀ b ∈ Finset.range L,
          (if y = (2 : ZMod p) ^ b * y then ω ^ b else 0) = if b = 0 then (1 : ℂ) else 0 := by
        intro b hb
        by_cases hb0 : b = 0
        · subst hb0; simp
        · have hne : y ≠ (2 : ZMod p) ^ b * y := fun h => hb0 ((huniq b hb).mp h)
          simp [hne, hb0]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range L) 0]
      simp [hL]
    have hv_ne0 : v ≠ 0 := fun h => by
      have hy0 := congrFun h y
      rw [hvy] at hy0
      exact one_ne_zero hy0
    refine ⟨hv_ne0, ?_⟩
    ext x
    change ∑ z : ZMod p, ((gramMat (syrModMatR p 3 L) x z : ℝ) : ℂ) * v z =
      ((1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℝ) : ℂ) * v x)
    have hswap_z :
        (∑ z : ZMod p, ((gramMat (syrModMatR p 3 L) x z : ℝ) : ℂ) * v z) =
          ∑ b ∈ Finset.range L, ((gramMat (syrModMatR p 3 L) x ((2 : ZMod p) ^ b * y) : ℝ) : ℂ) * ω ^ b := by
      have h1 : ∀ z : ZMod p,
          ((gramMat (syrModMatR p 3 L) x z : ℝ) : ℂ) * v z =
            ∑ b ∈ Finset.range L,
              if z = (2 : ZMod p) ^ b * y then
                ((gramMat (syrModMatR p 3 L) x z : ℝ) : ℂ) * ω ^ b else 0 := by
        intro z
        dsimp only [v]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hite : ∀ z : ZMod p,
          (if z = (2 : ZMod p) ^ b * y then
            ((gramMat (syrModMatR p 3 L) x z : ℝ) : ℂ) * ω ^ b else 0) =
            if z = (2 : ZMod p) ^ b * y then
              ((gramMat (syrModMatR p 3 L) x ((2 : ZMod p) ^ b * y) : ℝ) : ℂ) * ω ^ b else 0 := by
        intro z
        split_ifs with hz
        · subst hz; rfl
        · rfl
      rw [Finset.sum_congr rfl (fun z _ => hite z), Finset.sum_ite_eq' Finset.univ ((2 : ZMod p) ^ b * y)]
      simp
    rw [hswap_z]
    by_cases hx_mem : ∃ a ∈ Finset.range L, x = (2 : ZMod p) ^ a * y
    · rcases hx_mem with ⟨a, ha_mem, rfl⟩
      have ha_lt : a < L := Finset.mem_range.mp ha_mem
      have hvx : v ((2 : ZMod p) ^ a * y) = ω ^ a := by
        dsimp only [v]
        have huniq : ∀ b ∈ Finset.range L, ((2 : ZMod p) ^ a * y = (2 : ZMod p) ^ b * y) ↔ b = a := by
          intro b hb
          exact ⟨fun h => (pow2_injOn_range hp5 a ha_mem b hb (mul_right_cancel₀ hy h)).symm,
            fun h => h ▸ rfl⟩
        have hite : ∀ b ∈ Finset.range L,
            (if (2 : ZMod p) ^ a * y = (2 : ZMod p) ^ b * y then ω ^ b else 0) =
              if b = a then ω ^ a else 0 := by
          intro b hb
          by_cases hba : b = a
          · subst hba; simp
          · have hne : (2 : ZMod p) ^ a * y ≠ (2 : ZMod p) ^ b * y := fun h => hba ((huniq b hb).mp h)
            simp [hne, hba]
        rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' (Finset.range L) a]
        simp [ha_mem]
      rw [hvx]
      have hG_entry : ∀ b ∈ Finset.range L,
          ((gramMat (syrModMatR p 3 L) ((2 : ZMod p) ^ a * y) ((2 : ZMod p) ^ b * y) : ℝ) : ℂ) =
            (corrCosetQ L ((a + L - b) % L) : ℂ) := by
        intro b hb
        have hb_lt : b < L := Finset.mem_range.mp hb
        have hy_b : (2 : ZMod p) ^ b * y ≠ 0 := mul_ne_zero (pow_ne_zero b hu2.ne_zero) hy
        have hrel : (2 : ZMod p) ^ a * y =
            (2 : ZMod p) ^ ((a + L - b) % L) * ((2 : ZMod p) ^ b * y) := by
          have hq := Nat.div_add_mod (a + L - b) L
          rw [← mul_assoc, ← pow_add]
          by_cases hba : b ≤ a
          · have hr : (a + L - b) % L = a - b := by
              rw [show a + L - b = (a - b) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hr, show (a - b) + b = a by omega]
          · have hr : (a + L - b) % L = a + L - b := Nat.mod_eq_of_lt (by omega)
            rw [hr, show (a + L - b) + b = a + L by omega, pow_add, h2L, mul_one]
        have he := (hbc.2.2.2.2 ((2 : ZMod p) ^ b * y) hy_b ((a + L - b) % L) (Nat.mod_lt _ hL)).1
        rw [← hrel] at he
        rw [he]
        push_cast; rfl
      have hterm_rew : ∀ b ∈ Finset.range L,
          ((gramMat (syrModMatR p 3 L) ((2 : ZMod p) ^ a * y) ((2 : ZMod p) ^ b * y) : ℝ) : ℂ) * ω ^ b =
            (corrCosetQ L ((a + L - b) % L) : ℂ) * ω ^ a * (ω⁻¹) ^ ((a + L - b) % L) := by
        intro b hb
        have hb_lt : b < L := Finset.mem_range.mp hb
        rw [hG_entry b hb]
        have hωb : ω ^ b = ω ^ a * (ω⁻¹) ^ ((a + L - b) % L) := by
          by_cases hba : b ≤ a
          · have hr : (a + L - b) % L = a - b := by
              rw [show a + L - b = (a - b) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hr]
            have h1 : ω ^ a = ω ^ b * ω ^ (a - b) := by rw [← pow_add, show b + (a - b) = a by omega]
            rw [h1, mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne0, one_pow, mul_one]
          · have hr : (a + L - b) % L = a + L - b := Nat.mod_eq_of_lt (by omega)
            rw [hr]
            have hinv_b : ω ^ b * ω ^ (a + L - b) = ω ^ a := by
              rw [← pow_add, show b + (a + L - b) = a + L by omega, pow_add, hωL, mul_one]
            calc ω ^ b = (ω ^ b * ω ^ (a + L - b)) * (ω⁻¹) ^ (a + L - b) := by
                  rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hω_ne0, one_pow, mul_one]
              _ = ω ^ a * (ω⁻¹) ^ (a + L - b) := by rw [hinv_b]
        rw [hωb]; ring
      rw [Finset.sum_congr rfl hterm_rew]
      have hbij :
          (∑ b ∈ Finset.range L, (corrCosetQ L ((a + L - b) % L) : ℂ) * ω ^ a * (ω⁻¹) ^ ((a + L - b) % L)) =
            ω ^ a * ∑ r ∈ Finset.range L, (corrCosetQ L r : ℂ) * (ω⁻¹) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun b _ => (a + L - b) % L) ?_ ?_ ?_ ?_
        · intro b _; exact Finset.mem_range.mpr (Nat.mod_lt _ hL)
        · intro b₁ hb₁ b₂ hb₂ heq
          have hb1' := Finset.mem_range.mp hb₁
          have hb2' := Finset.mem_range.mp hb₂
          by_cases h1 : b₁ ≤ a <;> by_cases h2 : b₂ ≤ a
          · have hr1 : (a + L - b₁) % L = a - b₁ := by
              rw [show a + L - b₁ = (a - b₁) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hr2 : (a + L - b₂) % L = a - b₂ := by
              rw [show a + L - b₂ = (a - b₂) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hr1, hr2] at heq; omega
          · have hr1 : (a + L - b₁) % L = a - b₁ := by
              rw [show a + L - b₁ = (a - b₁) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hr2 : (a + L - b₂) % L = a + L - b₂ := Nat.mod_eq_of_lt (by omega)
            rw [hr1, hr2] at heq; omega
          · have hr1 : (a + L - b₁) % L = a + L - b₁ := Nat.mod_eq_of_lt (by omega)
            have hr2 : (a + L - b₂) % L = a - b₂ := by
              rw [show a + L - b₂ = (a - b₂) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hr1, hr2] at heq; omega
          · have hr1 : (a + L - b₁) % L = a + L - b₁ := Nat.mod_eq_of_lt (by omega)
            have hr2 : (a + L - b₂) % L = a + L - b₂ := Nat.mod_eq_of_lt (by omega)
            rw [hr1, hr2] at heq; omega
        · intro r hr
          have hr' := Finset.mem_range.mp hr
          refine ⟨(a + L - r) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL), ?_⟩
          by_cases hra : r ≤ a
          · have hb : (a + L - r) % L = a - r := by
              rw [show a + L - r = (a - r) + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hb, show a + L - (a - r) = r + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr']
          · have hb : (a + L - r) % L = a + L - r := Nat.mod_eq_of_lt (by omega)
            rw [hb, show a + L - (a + L - r) = r by omega, Nat.mod_eq_of_lt hr']
        · intro b _; ring
      rw [hbij]
      have hωinvL : (ω⁻¹) ^ L = 1 := by rw [inv_pow, hωL, inv_one]
      have hω_exp : ω = Complex.exp (((2 * Real.pi * (j : ℝ) / (L : ℝ) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ω]; congr 1; push_cast; ring
      have hcos : ω⁻¹ + (ω⁻¹)⁻¹ = 2 * (Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ)) : ℂ) := by
        rw [inv_inv, add_comm, hω_exp, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
          Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      rw [poisson_circulant_kernel hL (2 * Real.pi * (j : ℝ) / (L : ℝ)) ω⁻¹ hωinvL hcos, mul_comm]
      push_cast; rfl
    · have hvx0 : v x = 0 := by
        dsimp only [v]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hne : x ≠ (2 : ZMod p) ^ b * y := fun h => hx_mem ⟨b, hb, h⟩
        simp [hne]
      rw [hvx0, mul_zero]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hy_b : (2 : ZMod p) ^ b * y ≠ 0 := mul_ne_zero (pow_ne_zero b hu2.ne_zero) hy
      have hGx : gramMat (syrModMatR p 3 L) x ((2 : ZMod p) ^ b * y) = 0 := by
        by_cases hx0 : x = 0
        · subst hx0; exact (hbc.2.1 _ hy_b).1
        · refine hbc.2.2.2.1 x hx0 _ hy_b fun r hrel => hx_mem ⟨(r + b) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL), ?_⟩
          have hq := Nat.div_add_mod (r + b) L
          rw [← mul_assoc, ← pow_add] at hrel
          conv_rhs at hrel => rw [← hq, pow_add, pow_mul, h2L, one_pow, one_mul]
          exact hrel
      rw [hGx]
      simp
  have htr : (gramMat (syrCenteredR p 3 L)).trace =
      (((p - 1 : ℕ) : ℝ) / 3) * (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1)) := by
    rw [← pow_one (syrCenteredR p 3 L), trace_gramMat_syrCenteredR_pow (p := p) (L := L) (k := 1) hp5 hL le_rfl,
      pow_one]
    have htrG : (gramMat (syrModMatR p 3 L)).trace =
        1 + (((p - 1 : ℕ) : ℝ) / 3) * (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1)) := by
      unfold Matrix.trace Matrix.diag
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), hbc.1]
      have hterm : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
          gramMat (syrModMatR p 3 L) y y = (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1)) / 3 :=
        fun y hy => (hbc.2.2.2.2 y (Finset.mem_erase.mp hy).1 0 hL).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card p,
        nsmul_eq_mul]
      ring
    rw [htrG]; ring
  refine ⟨heig, ?_, htr⟩
  rw [hfourier L hL, htr]
  have hL_neR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  field_simp [hL_neR]

/-- **Verified Exact `ℚ` Block-Circulant Coset Invariants (`p ∈ {5, 7, 11, 13, 17, 31}`, `[HE1]`)**:
Every block has unit row sum `1`, diagonal `(2^L + 1)/(3*(2^L - 1))`, and exact total Frobenius
trace `((p - 1) / 3) * (2^L + 1)/(2^L - 1)`. -/
theorem ptp_exact_q_coset_table :
    corrCosetQ 4 0 = 17 / 45 ∧ (5 - 1 : ℚ) * corrCosetQ 4 0 = 68 / 45 ∧
    corrCosetQ 3 0 = 3 / 7 ∧ (7 - 1 : ℚ) * corrCosetQ 3 0 = 18 / 7 ∧
    corrCosetQ 10 0 = 1025 / 3069 ∧ (11 - 1 : ℚ) * corrCosetQ 10 0 = 10250 / 3069 ∧
    corrCosetQ 12 0 = 4097 / 12285 ∧ (13 - 1 : ℚ) * corrCosetQ 12 0 = 16388 / 4095 ∧
    corrCosetQ 8 0 = 257 / 765 ∧ (17 - 1 : ℚ) * corrCosetQ 8 0 = 4112 / 765 ∧
    corrCosetQ 5 0 = 11 / 31 ∧ (31 - 1 : ℚ) * corrCosetQ 5 0 = 330 / 31 := by
  unfold corrCosetQ; norm_num

end BlockCirculantSpectrum
/-!
## §2. Universal Legendre–Pythagorean Asymptotic Law `c_k = P_{k-1}(5/3) - 1` (`[HB1] + [HA1]`)
-/

section LegendrePythagoreanLaw

/-- Exact Legendre polynomial evaluation `P_n(5/3) : ℚ` via the 3-term Legendre recurrence. -/
def legendre53 : ℕ → ℚ
  | 0 => 1
  | 1 => 5 / 3
  | n + 2 =>
      ((2 * (n : ℚ) + 3) * (5 / 3) * legendre53 (n + 1) - ((n : ℚ) + 1) * legendre53 n) /
        ((n : ℚ) + 2)

/-- Universal asymptotic Frobenius excess `c_k = P_{k-1}(5/3) - 1` (`k ≥ 1`). -/
def asymptoticCk (k : ℕ) : ℚ :=
  if k = 0 then 0 else legendre53 (k - 1) - 1

/-- Universal `k = 3` rational baseline `B_3(L)` from the `[GZ1] + [HA1]` remainder law. -/
def b3ExactQ (L : ℕ) : ℚ :=
  (8 * (8 : ℚ) ^ L + (3 * (L : ℚ) ^ 2 + 15 * L - 20) * (4 : ℚ) ^ L +
    (3 * (L : ℚ) ^ 2 - 15 * L - 20) * (2 : ℚ) ^ L + 8) / (3 * ((2 : ℚ) ^ L - 1) ^ 3)

private theorem legendre53_rec (n : ℕ) :
    ((n : ℚ) + 2) * legendre53 (n + 2) =
      (2 * (n : ℚ) + 3) * (5 / 3) * legendre53 (n + 1) - ((n : ℚ) + 1) * legendre53 n := by
  have hne : ((n : ℚ) + 2) ≠ 0 := by positivity
  conv_lhs => unfold legendre53
  field_simp [hne]

private def zeilF (m j : ℕ) : ℤ := ((Nat.choose m j : ℤ) ^ 2) * 4 ^ j

private def zeilG (n j : ℕ) : ℤ :=
  if j = 0 then 0 else
    4 * (3 * (j : ℤ) ^ 2 - (4 * n + 10) * j + 3 * n + 6) *
      ((Nat.choose (n + 1) (j - 1) : ℤ) ^ 2) * 4 ^ (j - 1)

private theorem zeilberger_step_int (n j : ℕ) :
    (n + 1 : ℤ) * ((n + 2 : ℤ) * zeilF (n + 2) j - 5 * (2 * n + 3) * zeilF (n + 1) j +
      9 * (n + 1) * zeilF n j) = zeilG n (j + 1) - zeilG n j := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp [zeilF, zeilG]; ring
  · by_cases hjn1 : j ≤ n + 1
    · have hj1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hj0)
      have h2 : (n + 1 : ℤ) * (Nat.choose n j : ℤ) =
          (n + 1 - j : ℤ) * (Nat.choose (n + 1) j : ℤ) := by
        by_cases hjn : j ≤ n
        · have hnat : (n + 1) * Nat.choose n j = (n + 1 - j) * Nat.choose (n + 1) j := by
            rw [mul_comm (n + 1 - j)]
            exact (Nat.add_one_mul_choose_eq n j).trans (Nat.choose_succ_right_eq (n + 1) j)
          have hz : ((n + 1 : ℕ) : ℤ) * (Nat.choose n j : ℤ) =
              ((n + 1 - j : ℕ) : ℤ) * (Nat.choose (n + 1) j : ℤ) := by exact_mod_cast hnat
          rw [Nat.cast_sub (by omega : j ≤ n + 1)] at hz
          simpa using hz
        · have hj_eq : j = n + 1 := by omega
          subst hj_eq; simp
      have h3 : (n + 2 - j : ℤ) * (Nat.choose (n + 2) j : ℤ) =
          (n + 2 : ℤ) * (Nat.choose (n + 1) j : ℤ) := by
        have hnat : (n + 2 - j) * Nat.choose (n + 2) j = (n + 2) * Nat.choose (n + 1) j := by
          rw [mul_comm (n + 2 - j)]
          exact ((Nat.add_one_mul_choose_eq (n + 1) j).trans (Nat.choose_succ_right_eq (n + 2) j)).symm
        have hz : ((n + 2 - j : ℕ) : ℤ) * (Nat.choose (n + 2) j : ℤ) =
            ((n + 2 : ℕ) : ℤ) * (Nat.choose (n + 1) j : ℤ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : j ≤ n + 2)] at hz
        simpa using hz
      have h4 : (n + 2 - j : ℤ) * (Nat.choose (n + 1) (j - 1) : ℤ) =
          (j : ℤ) * (Nat.choose (n + 1) j : ℤ) := by
        have hnat : (n + 2 - j) * Nat.choose (n + 1) (j - 1) = j * Nat.choose (n + 1) j := by
          have hb := Nat.choose_succ_right_eq (n + 1) (j - 1)
          rw [show j - 1 + 1 = j by omega, show n + 1 - (j - 1) = n + 2 - j by omega] at hb
          rw [mul_comm (n + 2 - j), mul_comm j]
          exact hb.symm
        have hz : ((n + 2 - j : ℕ) : ℤ) * (Nat.choose (n + 1) (j - 1) : ℤ) =
            (j : ℤ) * (Nat.choose (n + 1) j : ℤ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega : j ≤ n + 2)] at hz
        simpa using hz
      have hm_sq : ((n + 1 : ℤ) ^ 2 * (n + 2 - j : ℤ) ^ 2) ≠ 0 := by
        have : (n + 2 - j : ℤ) ≠ 0 := by omega
        positivity
      apply mul_left_cancel₀ hm_sq
      have hpowj : (4 : ℤ) ^ j = 4 * 4 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
      dsimp only [zeilF, zeilG]
      simp only [hj0, ↓reduceIte, show j + 1 ≠ 0 by omega, Nat.add_sub_cancel]
      calc ((n + 1 : ℤ) ^ 2 * (n + 2 - j : ℤ) ^ 2) *
            ((n + 1 : ℤ) * ((n + 2 : ℤ) * ((Nat.choose (n + 2) j : ℤ) ^ 2 * 4 ^ j) -
              5 * (2 * n + 3) * ((Nat.choose (n + 1) j : ℤ) ^ 2 * 4 ^ j) +
              9 * (n + 1) * ((Nat.choose n j : ℤ) ^ 2 * 4 ^ j)))
          = (n + 1 : ℤ) * ((n + 2 : ℤ) * (n + 1 : ℤ) ^ 2 *
              (((n + 2 - j : ℤ) * (Nat.choose (n + 2) j : ℤ)) ^ 2) * 4 ^ j -
              5 * (2 * n + 3) * (n + 1 : ℤ) ^ 2 * (n + 2 - j : ℤ) ^ 2 * (Nat.choose (n + 1) j : ℤ) ^ 2 * 4 ^ j +
              9 * (n + 1 : ℤ) * (n + 2 - j : ℤ) ^ 2 *
              (((n + 1 : ℤ) * (Nat.choose n j : ℤ)) ^ 2) * 4 ^ j) := by ring
        _ = (n + 1 : ℤ) * ((n + 2 : ℤ) * (n + 1 : ℤ) ^ 2 * ((n + 2 : ℤ) * (Nat.choose (n + 1) j : ℤ)) ^ 2 * (4 * 4 ^ (j - 1)) -
              5 * (2 * n + 3) * (n + 1 : ℤ) ^ 2 * (n + 2 - j : ℤ) ^ 2 * (Nat.choose (n + 1) j : ℤ) ^ 2 * (4 * 4 ^ (j - 1)) +
              9 * (n + 1 : ℤ) * (n + 2 - j : ℤ) ^ 2 * ((n + 1 - j : ℤ) * (Nat.choose (n + 1) j : ℤ)) ^ 2 * (4 * 4 ^ (j - 1))) := by
            rw [h3, h2, hpowj]
        _ = (n + 1 : ℤ) ^ 2 * (n + 2 - j : ℤ) ^ 2 *
              (4 * (3 * ((j + 1 : ℕ) : ℤ) ^ 2 - (4 * n + 10) * ((j + 1 : ℕ) : ℤ) + 3 * n + 6) *
                (Nat.choose (n + 1) j : ℤ) ^ 2 * (4 * 4 ^ (j - 1))) -
              (n + 1 : ℤ) ^ 2 * 4 * (3 * (j : ℤ) ^ 2 - (4 * n + 10) * j + 3 * n + 6) *
                (((n + 2 - j : ℤ) * (Nat.choose (n + 1) (j - 1) : ℤ)) ^ 2) * 4 ^ (j - 1) := by
            rw [h4]; push_cast; ring
        _ = ((n + 1 : ℤ) ^ 2 * (n + 2 - j : ℤ) ^ 2) *
              (4 * (3 * ((j + 1 : ℕ) : ℤ) ^ 2 - (4 * n + 10) * ((j + 1 : ℕ) : ℤ) + 3 * n + 6) *
                (Nat.choose (n + 1) j : ℤ) ^ 2 * 4 ^ j -
              4 * (3 * (j : ℤ) ^ 2 - (4 * n + 10) * j + 3 * n + 6) *
                (Nat.choose (n + 1) (j - 1) : ℤ) ^ 2 * 4 ^ (j - 1)) := by
            conv_rhs => rw [hpowj]
            ring
    · by_cases hj2 : j = n + 2
      · subst hj2
        simp [zeilF, zeilG, Nat.choose_eq_zero_of_lt (by omega : n < n + 2)]
        rw [show (4 : ℤ) ^ (n + 2) = 4 * 4 ^ (n + 1) by rw [pow_succ']]
        ring
      · have hgt : n + 2 < j := by omega
        simp [zeilF, zeilG, hj0,
          Nat.choose_eq_zero_of_lt hgt,
          Nat.choose_eq_zero_of_lt (by omega : n + 1 < j),
          Nat.choose_eq_zero_of_lt (by omega : n < j),
          Nat.choose_eq_zero_of_lt (by omega : n + 1 < j - 1)]

private theorem binom_rec_int (n : ℕ) :
    let Q := fun m : ℕ => ∑ j ∈ Finset.range (m + 1), zeilF m j
    (n + 2 : ℤ) * Q (n + 2) = 5 * (2 * n + 3 : ℤ) * Q (n + 1) - 9 * (n + 1 : ℤ) * Q n := by
  intro Q
  have hsum : ∑ j ∈ Finset.range (n + 3),
      (n + 1 : ℤ) * ((n + 2 : ℤ) * zeilF (n + 2) j - 5 * (2 * n + 3) * zeilF (n + 1) j +
        9 * (n + 1) * zeilF n j) = 0 := by
    have heq : ∑ j ∈ Finset.range (n + 3),
        (n + 1 : ℤ) * ((n + 2 : ℤ) * zeilF (n + 2) j - 5 * (2 * n + 3) * zeilF (n + 1) j +
          9 * (n + 1) * zeilF n j) =
        ∑ j ∈ Finset.range (n + 3), (zeilG n (j + 1) - zeilG n j) :=
      Finset.sum_congr rfl fun j _ => zeilberger_step_int n j
    rw [heq, Finset.sum_range_sub (fun j => zeilG n j) (n + 3)]
    simp [zeilG]
  have hzero1 : zeilF (n + 1) (n + 2) = 0 := by
    simp [zeilF]
  have hzero0a : zeilF n (n + 1) = 0 := by
    simp [zeilF]
  have hzero0b : zeilF n (n + 2) = 0 := by
    simp [zeilF, Nat.choose_eq_zero_of_lt (by omega : n < n + 2)]
  have hQ2 : ∑ j ∈ Finset.range (n + 3), zeilF (n + 2) j = Q (n + 2) := rfl
  have hQ1 : ∑ j ∈ Finset.range (n + 3), zeilF (n + 1) j = Q (n + 1) := by
    dsimp only [Q]
    rw [Finset.sum_range_succ, hzero1, add_zero]
  have hQ0 : ∑ j ∈ Finset.range (n + 3), zeilF n j = Q n := by
    dsimp only [Q]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hzero0a, hzero0b, add_zero, add_zero]
  rw [← Finset.mul_sum, mul_eq_zero] at hsum
  rcases hsum with h0 | hbody
  · omega
  · simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hbody
    rw [hQ2, hQ1, hQ0] at hbody
    linarith

/-- **Universal Exact Binomial Formula for `P_n(5/3)` (`∀ n : ℕ`, `[HB1]`)**:
`legendre53 n = (1/3)^n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ)^2 * 4^j`. -/
theorem legendre53_binomial_identity (n : ℕ) :
    legendre53 n =
      (1 / 3 : ℚ) ^ n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j := by
  let R : ℕ → ℚ := fun m =>
    (1 / 3 : ℚ) ^ m * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) ^ 2 * 4 ^ j
  have hrec_R : ∀ m : ℕ, ((m : ℚ) + 2) * R (m + 2) =
      (2 * (m : ℚ) + 3) * (5 / 3) * R (m + 1) - ((m : ℚ) + 1) * R m := by
    intro m
    have hbin := binom_rec_int m
    have hbinQ :
        ((m : ℚ) + 2) * ∑ j ∈ Finset.range (m + 3), (Nat.choose (m + 2) j : ℚ) ^ 2 * 4 ^ j =
          5 * (2 * (m : ℚ) + 3) * ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℚ) ^ 2 * 4 ^ j -
          9 * ((m : ℚ) + 1) * ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) ^ 2 * 4 ^ j := by
      have hz := congrArg (Int.cast : ℤ → ℚ) hbin
      simpa [zeilF] using hz
    dsimp only [R]
    rw [show (1 / 3 : ℚ) ^ (m + 2) = (1 / 9 : ℚ) * (1 / 3 : ℚ) ^ m by rw [pow_add]; ring,
      show (1 / 3 : ℚ) ^ (m + 1) = (1 / 3 : ℚ) * (1 / 3 : ℚ) ^ m by rw [pow_succ]; ring]
    linear_combination ((1 / 9 : ℚ) * (1 / 3 : ℚ) ^ m) * hbinQ
  have hpair : ∀ m : ℕ, legendre53 m = R m ∧ legendre53 (m + 1) = R (m + 1) := by
    intro m
    induction m with
    | zero =>
        refine ⟨by simp [legendre53, R], ?_⟩
        simp [legendre53, R, Finset.sum_range_succ]; norm_num
    | succ m ih =>
        refine ⟨ih.2, ?_⟩
        have hL := legendre53_rec m
        have hR := hrec_R m
        rw [ih.1, ih.2] at hL
        have hm2 : ((m : ℚ) + 2) ≠ 0 := by positivity
        exact mul_left_cancel₀ hm2 (hL.trans hR.symm)
  exact (hpair n).1

private theorem legendre53_small_vals :
    legendre53 0 = 1 ∧ legendre53 1 = 5 / 3 ∧ legendre53 2 = 11 / 3 ∧
    legendre53 3 = 245 / 27 ∧ legendre53 4 = 1921 / 81 ∧ legendre53 5 = 575 / 9 ∧
    legendre53 6 = 42635 / 243 ∧ legendre53 7 = 355975 / 729 := by
  have h0 : legendre53 0 = 1 := rfl
  have h1 : legendre53 1 = 5 / 3 := rfl
  have h2 : legendre53 2 = 11 / 3 := by
    have hr := legendre53_rec 0; rw [h0, h1] at hr; norm_num at hr; linarith
  have h3 : legendre53 3 = 245 / 27 := by
    have hr := legendre53_rec 1; rw [h1, h2] at hr; norm_num at hr; linarith
  have h4 : legendre53 4 = 1921 / 81 := by
    have hr := legendre53_rec 2; rw [h2, h3] at hr; norm_num at hr; linarith
  have h5 : legendre53 5 = 575 / 9 := by
    have hr := legendre53_rec 3; rw [h3, h4] at hr; norm_num at hr; linarith
  have h6 : legendre53 6 = 42635 / 243 := by
    have hr := legendre53_rec 4; rw [h4, h5] at hr; norm_num at hr; linarith
  have h7 : legendre53 7 = 355975 / 729 := by
    have hr := legendre53_rec 5; rw [h5, h6] at hr; norm_num at hr; linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

/-- **Exact Rational Values `c_k = P_{k-1}(5/3) - 1` Across `k = 1..8` (`[HB1] + [HD1]`)**. -/
theorem asymptoticCk_values_one_to_eight :
    asymptoticCk 1 = 0 ∧ asymptoticCk 2 = 2 / 3 ∧ asymptoticCk 3 = 8 / 3 ∧
    asymptoticCk 4 = 218 / 27 ∧ asymptoticCk 5 = 1840 / 81 ∧ asymptoticCk 6 = 566 / 9 ∧
    asymptoticCk 7 = 42392 / 243 ∧ asymptoticCk 8 = 355246 / 729 := by
  rcases legendre53_small_vals with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  simp only [asymptoticCk]
  norm_num [h0, h1, h2, h3, h4, h5, h6, h7]

/-- **Universal Two-Sided Exponential Envelope for `P_n(5/3)` (`∀ n : ℕ`, `[HB1]`)**:
1. `(4 / 3)^n ≤ (5 / 3)^n ≤ P_n(5/3) ≤ 3^n` for ALL `n : ℕ`.
2. `(4 / 3)^n < P_n(5/3) < 3^n` strictly for EVERY `n ≥ 1`. -/
theorem legendre53_universal_bounds :
    (∀ n : ℕ, (4 / 3 : ℚ) ^ n ≤ (5 / 3 : ℚ) ^ n ∧ (5 / 3 : ℚ) ^ n ≤ legendre53 n ∧
      legendre53 n ≤ (3 : ℚ) ^ n) ∧
    (∀ n : ℕ, 1 ≤ n → (4 / 3 : ℚ) ^ n < legendre53 n ∧ legendre53 n < (3 : ℚ) ^ n) := by
  have hle : ∀ n : ℕ, (4 / 3 : ℚ) ^ n ≤ (5 / 3 : ℚ) ^ n ∧ (5 / 3 : ℚ) ^ n ≤ legendre53 n ∧
      legendre53 n ≤ (3 : ℚ) ^ n := by
    intro n
    rw [legendre53_binomial_identity n]
    have h45 : (4 / 3 : ℚ) ^ n ≤ (5 / 3 : ℚ) ^ n := by
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hlow : (5 / 3 : ℚ) ^ n ≤
        (1 / 3 : ℚ) ^ n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j := by
      have h5 : (5 : ℚ) ^ n = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * 4 ^ j := by
        have hp := add_pow (4 : ℚ) (1 : ℚ) n
        rw [show (4 : ℚ) + 1 = 5 by norm_num] at hp
        rw [hp]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      have hterm : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * 4 ^ j ≤
          ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjn : j ≤ n := by simp only [Finset.mem_range] at hj; omega
        have hc1 : (1 : ℚ) ≤ (Nat.choose n j : ℚ) := by
          exact_mod_cast Nat.choose_pos hjn
        have hc_sq : (Nat.choose n j : ℚ) ≤ (Nat.choose n j : ℚ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hc_sq (by positivity)
      calc (5 / 3 : ℚ) ^ n = (1 / 3 : ℚ) ^ n * (5 : ℚ) ^ n := by rw [← mul_pow]; ring
        _ ≤ (1 / 3 : ℚ) ^ n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j := by
            refine mul_le_mul_of_nonneg_left (h5 ▸ hterm) (by positivity)
    have hup : (1 / 3 : ℚ) ^ n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j ≤
        (3 : ℚ) ^ n := by
      have h3 : (3 : ℚ) ^ n = ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) * 2 ^ j := by
        have hp := add_pow (2 : ℚ) (1 : ℚ) n
        rw [show (2 : ℚ) + 1 = 3 by norm_num] at hp
        rw [hp]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      have hsq : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j =
          ∑ j ∈ Finset.range (n + 1), ((Nat.choose n j : ℚ) * 2 ^ j) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, show ((2 : ℚ) ^ j) ^ 2 = (4 : ℚ) ^ j by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num]
      have hcs := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.range (n + 1))
        (f := fun j => (Nat.choose n j : ℚ) * 2 ^ j) (fun _ _ => by positivity)
      rw [← hsq, ← h3] at hcs
      calc (1 / 3 : ℚ) ^ n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j
          ≤ (1 / 3 : ℚ) ^ n * ((3 : ℚ) ^ n) ^ 2 := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (3 : ℚ) ^ n := by
            rw [sq, ← mul_assoc, ← mul_pow, show (1 / 3 : ℚ) * 3 = 1 by norm_num, one_pow, one_mul]
    exact ⟨h45, hlow, hup⟩
  refine ⟨hle, fun n hn => ?_⟩
  have h45_lt : (4 / 3 : ℚ) ^ n < (5 / 3 : ℚ) ^ n :=
    pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega : n ≠ 0)
  refine ⟨lt_of_lt_of_le h45_lt (hle n).2.1, ?_⟩
  rw [legendre53_binomial_identity n]
  let a : ℕ → ℚ := fun j => (Nat.choose n j : ℚ) * 2 ^ j
  have hsum_eq : ∑ j ∈ Finset.range (n + 1), a j = (3 : ℚ) ^ n := by
    have hp := add_pow (2 : ℚ) (1 : ℚ) n
    rw [show (2 : ℚ) + 1 = 3 by norm_num] at hp
    rw [hp]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [a]; simp [mul_comm]
  have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have h1_mem : 1 ∈ (Finset.range (n + 1)).erase 0 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  let S := ((Finset.range (n + 1)).erase 0).erase 1
  have hpart : ∀ f : ℕ → ℚ, ∑ j ∈ Finset.range (n + 1), f j = f 0 + f 1 + ∑ j ∈ S, f j := by
    intro f
    rw [← Finset.add_sum_erase (Finset.range (n + 1)) f h0_mem,
      ← Finset.add_sum_erase ((Finset.range (n + 1)).erase 0) f h1_mem, add_assoc]
  have hsq_rest : ∑ j ∈ S, a j ^ 2 ≤ (∑ j ∈ S, a j) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => by dsimp only [a]; positivity
  have ha0 : a 0 = 1 := by simp [a]
  have ha1 : a 1 = 2 * n := by simp [a]; ring
  have hrest_nn : 0 ≤ ∑ j ∈ S, a j := Finset.sum_nonneg fun _ _ => by dsimp only [a]; positivity
  have hsum_S : (3 : ℚ) ^ n = 1 + 2 * n + ∑ j ∈ S, a j := by
    rw [← hsum_eq, hpart a, ha0, ha1]
  have hnQ : (1 : ℚ) ≤ n := by exact_mod_cast hn
  have hsq_lt : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j < ((3 : ℚ) ^ n) ^ 2 := by
    have hsq : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j =
        ∑ j ∈ Finset.range (n + 1), a j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        dsimp only [a]; rw [mul_pow, show ((2 : ℚ) ^ j) ^ 2 = (4 : ℚ) ^ j by
          rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num]
    rw [hsq, hpart (fun j => a j ^ 2), ha0, ha1, hsum_S]
    nlinarith [hsq_rest, hrest_nn, hnQ]
  have hpow3pos : (0 : ℚ) < (1 / 3 : ℚ) ^ n := by positivity
  calc (1 / 3 : ℚ) ^ n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j
      < (1 / 3 : ℚ) ^ n * ((3 : ℚ) ^ n) ^ 2 := mul_lt_mul_of_pos_left hsq_lt hpow3pos
    _ = (3 : ℚ) ^ n := by
        rw [sq, ← mul_assoc, ← mul_pow, show (1 / 3 : ℚ) * 3 = 1 by norm_num, one_pow, one_mul]

/-- **Exact `B_3(L) - 8/3` Remainder Law & Strict Positivity (`∀ L ≥ 2`, `[HA1]`)**:
`B_3(L) - c_3 = ((3L^2 + 15L + 4) * 4^L + (3L^2 - 15L - 44) * 2^L + 16) / (3 * (2^L - 1)^3) > 0`. -/
theorem b3ExactQ_sub_c3_pos (L : ℕ) (hL : 2 ≤ L) :
    b3ExactQ L - asymptoticCk 3 =
      ((3 * (L : ℚ) ^ 2 + 15 * L + 4) * (4 : ℚ) ^ L +
        (3 * (L : ℚ) ^ 2 - 15 * L - 44) * (2 : ℚ) ^ L + 16) / (3 * ((2 : ℚ) ^ L - 1) ^ 3) ∧
    0 < b3ExactQ L - asymptoticCk 3 := by
  have hc3 : asymptoticCk 3 = 8 / 3 := asymptoticCk_values_one_to_eight.2.2.1
  have h2L_gt1 : (1 : ℚ) < (2 : ℚ) ^ L := by
    exact_mod_cast (Nat.one_lt_pow (by omega : L ≠ 0) (by decide) : 1 < 2 ^ L)
  have hden : (2 : ℚ) ^ L - 1 ≠ 0 := sub_ne_zero.mpr h2L_gt1.ne'
  have h8 : (8 : ℚ) ^ L = ((2 : ℚ) ^ L) ^ 3 := by
    rw [← pow_mul, mul_comm L 3, pow_mul]; norm_num
  have h4 : (4 : ℚ) ^ L = ((2 : ℚ) ^ L) ^ 2 := by
    rw [← pow_mul, mul_comm L 2, pow_mul]; norm_num
  have hdiff : b3ExactQ L - asymptoticCk 3 =
      ((3 * (L : ℚ) ^ 2 + 15 * L + 4) * (4 : ℚ) ^ L +
        (3 * (L : ℚ) ^ 2 - 15 * L - 44) * (2 : ℚ) ^ L + 16) / (3 * ((2 : ℚ) ^ L - 1) ^ 3) := by
    rw [hc3]
    unfold b3ExactQ
    field_simp [hden]
    rw [h8, h4]
    ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]
  have hden_pos : (0 : ℚ) < 3 * ((2 : ℚ) ^ L - 1) ^ 3 := by
    have : 0 < (2 : ℚ) ^ L - 1 := sub_pos.mpr h2L_gt1
    positivity
  refine div_pos ?_ hden_pos
  rcases eq_or_lt_of_le hL with rfl | hL3
  · norm_num
  · have h2L_ge8 : (8 : ℚ) ≤ (2 : ℚ) ^ L := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hL3 : 2 ^ 3 ≤ 2 ^ L)
    have hLQ : (3 : ℚ) ≤ L := by exact_mod_cast hL3
    have h4eq : (4 : ℚ) ^ L = (2 : ℚ) ^ L * (2 : ℚ) ^ L := by rw [h4, sq]
    rw [h4eq]
    have hlin : 0 < (3 * (L : ℚ) ^ 2 + 15 * L + 4) * (2 : ℚ) ^ L + (3 * (L : ℚ) ^ 2 - 15 * L - 44) := by
      nlinarith
    nlinarith

end LegendrePythagoreanLaw
/-!
## §3. Next `k_min = 4` Prime Contraction (`ZMod 41` & `ZMod 43`)
-/

section NextKMin4Primes

private def syrEntryLoop (p inv2 target cur w : ℕ) : ℕ → ℕ
  | 0 => 0
  | rem + 1 =>
      let cur' := (cur * inv2) % p
      (if cur' == target then w else 0) + syrEntryLoop p inv2 target cur' (w / 2) rem

private def syrEntryNat (p L inv2 x y : ℕ) : ℕ :=
  syrEntryLoop p inv2 y ((3 * x + 1) % p) (2 ^ (L - 1)) L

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

private def finEquivZMod4 (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun i := (i.val : ZMod p)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := by simp only [Fin.ext_iff, ZMod.val_natCast]; exact Nat.mod_eq_of_lt i.isLt
  right_inv z := ZMod.natCast_zmod_val z

private theorem getD_map_nat4 {α : Type*} (f : ℕ → α) (n i : ℕ) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private theorem getD_eq_of_lengthNat4 {p : ℕ} {l : List ℕ} (hl : l.length = p) {k : ℕ} (hk : k < p) :
    l.getD k 0 = l[k]'(hl ▸ hk) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hk)]

private theorem checkLenNat_spec4 {p : ℕ} {M : List (List ℕ)} (hM : checkLenNat p M = true) :
    M.length = p ∧ ∀ i : Fin p, (M.getD i.val []).length = p := by
  dsimp only [checkLenNat] at hM
  rw [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hM
  refine ⟨hM.1, fun i => ?_⟩
  have hi : i.val < M.length := hM.1 ▸ i.isLt
  have hmem := hM.2 (M[i.val]) (List.getElem_mem hi)
  simp only [beq_iff_eq] at hmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact hmem

private theorem dotListNat_eq_sum4 {p : ℕ} {a b : List ℕ} (ha : a.length = p) (hb : b.length = p) :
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

private theorem rowTotalSqNat_eq_sum4 {p : ℕ} {a : List ℕ} (ha : a.length = p) :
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

private theorem syrEntryLoop_eq4 {p : ℕ} [NeZero p] (inv2 : ℕ)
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
      have hcast_cur' : ((((cur₀ % p) * inv2) % p : ℕ) : ZMod p) = z₀ * (2 : ZMod p)⁻¹ := by
        rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hcur, ← hinv2]
      have hcast_t : ((target₀ % p : ℕ) : ZMod p) = (target₀ : ZMod p) := by rw [ZMod.natCast_mod]
      have hcond1 : (((cur₀ % p * inv2) % p == target₀ % p) = true) ↔
          z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p) := by
        rw [beq_iff_eq, pow_one]
        constructor
        · intro h
          have hz := congrArg (fun n : ℕ => (n : ZMod p)) h
          rw [hcast_cur', hcast_t] at hz; exact hz
        · intro hz
          rw [← hcast_cur', ← hcast_t] at hz
          have hv := congrArg ZMod.val hz
          rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos p)),
            ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos p))] at hv
          exact hv
      have hterm1 :
          ((if ((cur₀ % p * inv2) % p == target₀ % p) then 2 ^ (k + 1 - 1) else 0 : ℕ) : ℝ) =
            if z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p) then ((2 ^ (k + 1 - 1) : ℕ) : ℝ) else 0 := by
        by_cases hc : z₀ * (2 : ZMod p)⁻¹ ^ 1 = (target₀ : ZMod p)
        · have hb := hcond1.mpr hc
          simp only [hb, hc, ↓reduceIte]
        · have hb : ((cur₀ % p * inv2) % p == target₀ % p) = false :=
            Bool.eq_false_iff.mpr fun h => hc (hcond1.mp h)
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
          have hrec := ih (z₀ * (2 : ZMod p)⁻¹) ((cur₀ % p * inv2) % p) hcast_cur' (by omega)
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

private theorem modMatList_matches4 {p L inv2 : ℕ} [Fact p.Prime] (_hp_gt : 1 < p) (hL : 1 ≤ L)
    (h2L : 1 < 2 ^ L) (hinv2 : (2 * inv2) % p = 1) :
    MatMatchesListNat (syrModMatR p 3 L) (modMatList p L inv2) ((2 ^ L - 1 : ℕ) : ℝ) := by
  have hinv_z : (2 : ZMod p)⁻¹ = (inv2 : ZMod p) := by
    apply inv_eq_of_mul_eq_one_right
    have hmul : ((2 * inv2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_mod (2 * inv2) p, hinv2]
    simpa using hmul
  intro x y
  unfold modMatList syrEntryNat
  rw [getD_map_nat4 _ p x.val _ x.isLt, getD_map_nat4 _ p y.val _ y.isLt]
  have hy_mod : y.val % p = y.val := Nat.mod_eq_of_lt y.isLt
  have hsum := syrEntryLoop_eq4 (p := p) inv2 hinv_z (((3 : ℕ) : ZMod p) * (x.val : ZMod p) + 1)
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

private theorem matMulNat_matches_of_check4 {p : ℕ} [NeZero p]
    {A B : Matrix (ZMod p) (ZMod p) ℝ} {LA LB LBT LC : List (List ℕ)} {DA DB : ℝ}
    (hA : MatMatchesListNat A LA DA) (hB : MatMatchesListNat B LB DB)
    (hLenA : checkLenNat p LA = true) (hLenB : checkLenNat p LB = true)
    (hT : checkTransNat p LB LBT = true) (hMul : checkMatMulNat p LA LBT LC = true) :
    MatMatchesListNat (A * B) LC (DA * DB) := by
  have ⟨_, hLenA_row⟩ := checkLenNat_spec4 hLenA
  have ⟨_, _⟩ := checkLenNat_spec4 hLenB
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
    rw [hrow, getD_map_nat4 _ p y.val _ y.isLt]
  have hBT_len : (LBT.getD y.val []).length = p := by
    rw [hBT_eq y]; unfold colListNat; rw [List.length_map]; exact (checkLenNat_spec4 hLenB).1
  have hBT_entry : ∀ k : Fin p, (LBT.getD y.val []).getD k.val 0 = (LB.getD k.val []).getD y.val 0 := by
    intro k; rw [hBT_eq y]; unfold colListNat
    have hk_len : k.val < LB.length := (checkLenNat_spec4 hLenB).1 ▸ k.isLt
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk_len]
  have hdot : (LC.getD x.val []).getD y.val 0 =
      ∑ k : Fin p, (LA.getD x.val []).getD k.val 0 * (LB.getD k.val []).getD y.val 0 := by
    rw [hy, dotListNat_eq_sum4 (hLenA_row x) hBT_len]
    refine Finset.sum_congr rfl fun k _ => by rw [hBT_entry k]
  rw [Matrix.mul_apply]
  have hsum_zmod :
      ∑ k : ZMod p, A (x.val : ZMod p) k * B k (y.val : ZMod p) =
        ∑ k : Fin p, A (x.val : ZMod p) (k.val : ZMod p) * B (k.val : ZMod p) (y.val : ZMod p) :=
    (Fintype.sum_equiv (finEquivZMod4 p) _ _ fun _ => rfl).symm
  rw [hsum_zmod]
  simp_rw [hA x _, hB _ y, div_mul_div_comm, ← Finset.sum_div]
  rw [hdot]; push_cast; rfl

private theorem trace_gramMat_of_matMatchesListNat4 {p : ℕ} [NeZero p]
    {A : Matrix (ZMod p) (ZMod p) ℝ} {LA : List (List ℕ)} {rs : List ℕ} {tot : ℕ} {D : ℝ}
    (hA : MatMatchesListNat A LA D) (hLen : checkLenNat p LA = true)
    (hRS : checkRowTotalsSqNat p LA rs = true) (hrs_len : rs.length = p)
    (hTot : rs.foldl (· + ·) 0 = tot) :
    (gramMat A).trace = (tot : ℝ) / D ^ 2 := by
  have ⟨_, hLen_row⟩ := checkLenNat_spec4 hLen
  dsimp only [checkRowTotalsSqNat] at hRS
  rw [List.all_eq_true] at hRS
  have htrace : (gramMat A).trace = ∑ x : Fin p, ∑ y : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
    unfold gramMat Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
    have hx :
        (∑ y : ZMod p, ∑ x : ZMod p, A x y ^ 2) =
          ∑ y : Fin p, ∑ x : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 := by
      refine (Fintype.sum_equiv (finEquivZMod4 p) _ _ fun y => ?_).symm
      exact Fintype.sum_equiv (finEquivZMod4 p) _ _ fun x => rfl
    rw [hx, Finset.sum_comm]
  rw [htrace]
  have hsq : ∀ x : Fin p,
      ∑ y : Fin p, (A (x.val : ZMod p) (y.val : ZMod p)) ^ 2 = (rs.getD x.val 0 : ℝ) / D ^ 2 := by
    intro x
    simp_rw [hA x _, div_pow, ← Finset.sum_div]
    have hx := hRS x.val (List.mem_range.mpr x.isLt)
    simp only [beq_iff_eq] at hx
    rw [← hx, rowTotalSqNat_eq_sum4 (hLen_row x)]
    push_cast; rfl
  simp_rw [hsq, ← Finset.sum_div]
  have hsum_rs : (∑ x : Fin p, rs.getD x.val 0) = tot := by
    rw [← hTot, ← List.sum_eq_foldl]
    have hcongr : (∑ x : Fin p, rs.getD x.val 0) = ∑ x : Fin rs.length, rs[x.val] :=
      Fintype.sum_equiv (finCongr hrs_len.symm) _ _ fun x => getD_eq_of_lengthNat4 hrs_len x.isLt
    rw [hcongr, Fin.sum_univ_getElem]
  congr 1; exact_mod_cast hsum_rs

private def checkSyrOrder4 (p L : ℕ) : Bool :=
  (2 ^ L % p == 1) && ((List.range L).all fun m => m == 0 || ((2 ^ m) % p != 1))

private theorem syrOrder_eq_of_check4 {p L : ℕ} (hL : 0 < L) (hp1 : 1 < p)
    (hchk : checkSyrOrder4 p L = true) : syrOrder p = L := by
  have : NeZero p := ⟨by omega⟩
  dsimp only [checkSyrOrder4] at hchk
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

private theorem syrOrder_41_chk : checkSyrOrder4 41 20 = true := rfl
private theorem syrOrder_43_chk : checkSyrOrder4 43 14 = true := rfl

/-- Exact multiplicative orders `ord_p(2)` on the next `k_min = 4` primes:
`syrOrder 41 = 20` and `syrOrder 43 = 14`. -/
theorem syrOrder_41_43 : syrOrder 41 = 20 ∧ syrOrder 43 = 14 :=
  ⟨syrOrder_eq_of_check4 (by decide) (by decide) syrOrder_41_chk,
   syrOrder_eq_of_check4 (by decide) (by decide) syrOrder_43_chk⟩

private def p41_1Lit : List (List ℕ) := [[0, 1, 2, 0, 4, 128, 0, 0, 8, 32768, 256, 0, 0, 0, 0, 0, 16, 0, 65536, 0, 512, 524288, 0, 64, 0, 16384, 0, 0, 0, 0, 0, 262144, 32, 8192, 0, 0, 131072, 4096, 0, 2048, 1024], [0, 262144, 524288, 0, 1, 32, 0, 0, 2, 8192, 64, 0, 0, 0, 0, 0, 4, 0, 16384, 0, 128, 131072, 0, 16, 0, 4096, 0, 0, 0, 0, 0, 65536, 8, 2048, 0, 0, 32768, 1024, 0, 512, 256], [0, 0, 0, 65536, 0, 0, 131072, 1, 0, 0, 0, 16384, 262144, 4096, 2, 8, 0, 512, 0, 32, 0, 0, 32768, 0, 524288, 0, 8192, 2048, 4, 256, 16, 0, 0, 0, 1024, 128, 0, 0, 64, 0, 0], [0, 4096, 8192, 0, 16384, 524288, 0, 0, 32768, 128, 1, 0, 0, 0, 0, 0, 65536, 0, 256, 0, 2, 2048, 0, 262144, 0, 64, 0, 0, 0, 0, 0, 1024, 131072, 32, 0, 0, 512, 16, 0, 8, 4], [0, 0, 0, 16, 0, 0, 32, 256, 0, 0, 0, 4, 64, 1, 512, 2048, 0, 131072, 0, 8192, 0, 0, 8, 0, 128, 0, 2, 524288, 1024, 65536, 4096, 0, 0, 0, 262144, 32768, 0, 0, 16384, 0, 0], [0, 65536, 131072, 0, 262144, 8, 0, 0, 524288, 2048, 16, 0, 0, 0, 0, 0, 1, 0, 4096, 0, 32, 32768, 0, 4, 0, 1024, 0, 0, 0, 0, 0, 16384, 2, 512, 0, 0, 8192, 256, 0, 128, 64], [0, 0, 0, 2048, 0, 0, 4096, 32768, 0, 0, 0, 512, 8192, 128, 65536, 262144, 0, 16, 0, 1, 0, 0, 1024, 0, 16384, 0, 256, 64, 131072, 8, 524288, 0, 0, 0, 32, 4, 0, 0, 2, 0, 0], [0, 0, 0, 2, 0, 0, 4, 32, 0, 0, 0, 524288, 8, 131072, 64, 256, 0, 16384, 0, 1024, 0, 0, 1, 0, 16, 0, 262144, 65536, 128, 8192, 512, 0, 0, 0, 32768, 4096, 0, 0, 2048, 0, 0], [0, 64, 128, 0, 256, 8192, 0, 0, 512, 2, 16384, 0, 0, 0, 0, 0, 1024, 0, 4, 0, 32768, 32, 0, 4096, 0, 1, 0, 0, 0, 0, 0, 16, 2048, 524288, 0, 0, 8, 262144, 0, 131072, 65536], [0, 0, 0, 16384, 0, 0, 32768, 262144, 0, 0, 0, 4096, 65536, 1024, 524288, 2, 0, 128, 0, 8, 0, 0, 8192, 0, 131072, 0, 2048, 512, 1, 64, 4, 0, 0, 0, 256, 32, 0, 0, 16, 0, 0], [0, 4, 8, 0, 16, 512, 0, 0, 32, 131072, 1024, 0, 0, 0, 0, 0, 64, 0, 262144, 0, 2048, 2, 0, 256, 0, 65536, 0, 0, 0, 0, 0, 1, 128, 32768, 0, 0, 524288, 16384, 0, 8192, 4096], [0, 0, 0, 64, 0, 0, 128, 1024, 0, 0, 0, 16, 256, 4, 2048, 8192, 0, 524288, 0, 32768, 0, 0, 32, 0, 512, 0, 8, 2, 4096, 262144, 16384, 0, 0, 0, 1, 131072, 0, 0, 65536, 0, 0], [0, 256, 512, 0, 1024, 32768, 0, 0, 2048, 8, 65536, 0, 0, 0, 0, 0, 4096, 0, 16, 0, 131072, 128, 0, 16384, 0, 4, 0, 0, 0, 0, 0, 64, 8192, 2, 0, 0, 32, 1, 0, 524288, 262144], [0, 1024, 2048, 0, 4096, 131072, 0, 0, 8192, 32, 262144, 0, 0, 0, 0, 0, 16384, 0, 64, 0, 524288, 512, 0, 65536, 0, 16, 0, 0, 0, 0, 0, 256, 32768, 8, 0, 0, 128, 4, 0, 2, 1], [0, 524288, 1, 0, 2, 64, 0, 0, 4, 16384, 128, 0, 0, 0, 0, 0, 8, 0, 32768, 0, 256, 262144, 0, 32, 0, 8192, 0, 0, 0, 0, 0, 131072, 16, 4096, 0, 0, 65536, 2048, 0, 1024, 512], [0, 8192, 16384, 0, 32768, 1, 0, 0, 65536, 256, 2, 0, 0, 0, 0, 0, 131072, 0, 512, 0, 4, 4096, 0, 524288, 0, 128, 0, 0, 0, 0, 0, 2048, 262144, 64, 0, 0, 1024, 32, 0, 16, 8], [0, 131072, 262144, 0, 524288, 16, 0, 0, 1, 4096, 32, 0, 0, 0, 0, 0, 2, 0, 8192, 0, 64, 65536, 0, 8, 0, 2048, 0, 0, 0, 0, 0, 32768, 4, 1024, 0, 0, 16384, 512, 0, 256, 128], [0, 0, 0, 4, 0, 0, 8, 64, 0, 0, 0, 1, 16, 262144, 128, 512, 0, 32768, 0, 2048, 0, 0, 2, 0, 32, 0, 524288, 131072, 256, 16384, 1024, 0, 0, 0, 65536, 8192, 0, 0, 4096, 0, 0], [0, 0, 0, 32768, 0, 0, 65536, 524288, 0, 0, 0, 8192, 131072, 2048, 1, 4, 0, 256, 0, 16, 0, 0, 16384, 0, 262144, 0, 4096, 1024, 2, 128, 8, 0, 0, 0, 512, 64, 0, 0, 32, 0, 0], [0, 0, 0, 128, 0, 0, 256, 2048, 0, 0, 0, 32, 512, 8, 4096, 16384, 0, 1, 0, 65536, 0, 0, 64, 0, 1024, 0, 16, 4, 8192, 524288, 32768, 0, 0, 0, 2, 262144, 0, 0, 131072, 0, 0], [0, 2048, 4096, 0, 8192, 262144, 0, 0, 16384, 64, 524288, 0, 0, 0, 0, 0, 32768, 0, 128, 0, 1, 1024, 0, 131072, 0, 32, 0, 0, 0, 0, 0, 512, 65536, 16, 0, 0, 256, 8, 0, 4, 2], [0, 16384, 32768, 0, 65536, 2, 0, 0, 131072, 512, 4, 0, 0, 0, 0, 0, 262144, 0, 1024, 0, 8, 8192, 0, 1, 0, 256, 0, 0, 0, 0, 0, 4096, 524288, 128, 0, 0, 2048, 64, 0, 32, 16], [0, 0, 0, 8, 0, 0, 16, 128, 0, 0, 0, 2, 32, 524288, 256, 1024, 0, 65536, 0, 4096, 0, 0, 4, 0, 64, 0, 1, 262144, 512, 32768, 2048, 0, 0, 0, 131072, 16384, 0, 0, 8192, 0, 0], [0, 0, 0, 256, 0, 0, 512, 4096, 0, 0, 0, 64, 1024, 16, 8192, 32768, 0, 2, 0, 131072, 0, 0, 128, 0, 2048, 0, 32, 8, 16384, 1, 65536, 0, 0, 0, 4, 524288, 0, 0, 262144, 0, 0], [0, 32768, 65536, 0, 131072, 4, 0, 0, 262144, 1024, 8, 0, 0, 0, 0, 0, 524288, 0, 2048, 0, 16, 16384, 0, 2, 0, 512, 0, 0, 0, 0, 0, 8192, 1, 256, 0, 0, 4096, 128, 0, 64, 32], [0, 0, 0, 512, 0, 0, 1024, 8192, 0, 0, 0, 128, 2048, 32, 16384, 65536, 0, 4, 0, 262144, 0, 0, 256, 0, 4096, 0, 64, 16, 32768, 2, 131072, 0, 0, 0, 8, 1, 0, 0, 524288, 0, 0], [0, 0, 0, 1024, 0, 0, 2048, 16384, 0, 0, 0, 256, 4096, 64, 32768, 131072, 0, 8, 0, 524288, 0, 0, 512, 0, 8192, 0, 128, 32, 65536, 4, 262144, 0, 0, 0, 16, 2, 0, 0, 1, 0, 0], [1048575, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 2, 16, 0, 0, 0, 262144, 4, 65536, 32, 128, 0, 8192, 0, 512, 0, 0, 524288, 0, 8, 0, 131072, 32768, 64, 4096, 256, 0, 0, 0, 16384, 2048, 0, 0, 1024, 0, 0], [0, 0, 0, 524288, 0, 0, 1, 8, 0, 0, 0, 131072, 2, 32768, 16, 64, 0, 4096, 0, 256, 0, 0, 262144, 0, 4, 0, 65536, 16384, 32, 2048, 128, 0, 0, 0, 8192, 1024, 0, 0, 512, 0, 0], [0, 32, 64, 0, 128, 4096, 0, 0, 256, 1, 8192, 0, 0, 0, 0, 0, 512, 0, 2, 0, 16384, 16, 0, 2048, 0, 524288, 0, 0, 0, 0, 0, 8, 1024, 262144, 0, 0, 4, 131072, 0, 65536, 32768], [0, 0, 0, 262144, 0, 0, 524288, 4, 0, 0, 0, 65536, 1, 16384, 8, 32, 0, 2048, 0, 128, 0, 0, 131072, 0, 2, 0, 32768, 8192, 16, 1024, 64, 0, 0, 0, 4096, 512, 0, 0, 256, 0, 0], [0, 0, 0, 8192, 0, 0, 16384, 131072, 0, 0, 0, 2048, 32768, 512, 262144, 1, 0, 64, 0, 4, 0, 0, 4096, 0, 65536, 0, 1024, 256, 524288, 32, 2, 0, 0, 0, 128, 16, 0, 0, 8, 0, 0], [0, 16, 32, 0, 64, 2048, 0, 0, 128, 524288, 4096, 0, 0, 0, 0, 0, 256, 0, 1, 0, 8192, 8, 0, 1024, 0, 262144, 0, 0, 0, 0, 0, 4, 512, 131072, 0, 0, 2, 65536, 0, 32768, 16384], [0, 2, 4, 0, 8, 256, 0, 0, 16, 65536, 512, 0, 0, 0, 0, 0, 32, 0, 131072, 0, 1024, 1, 0, 128, 0, 32768, 0, 0, 0, 0, 0, 524288, 64, 16384, 0, 0, 262144, 8192, 0, 4096, 2048], [0, 0, 0, 131072, 0, 0, 262144, 2, 0, 0, 0, 32768, 524288, 8192, 4, 16, 0, 1024, 0, 64, 0, 0, 65536, 0, 1, 0, 16384, 4096, 8, 512, 32, 0, 0, 0, 2048, 256, 0, 0, 128, 0, 0], [0, 0, 0, 32, 0, 0, 64, 512, 0, 0, 0, 8, 128, 2, 1024, 4096, 0, 262144, 0, 16384, 0, 0, 16, 0, 256, 0, 4, 1, 2048, 131072, 8192, 0, 0, 0, 524288, 65536, 0, 0, 32768, 0, 0], [0, 0, 0, 4096, 0, 0, 8192, 65536, 0, 0, 0, 1024, 16384, 256, 131072, 524288, 0, 32, 0, 2, 0, 0, 2048, 0, 32768, 0, 512, 128, 262144, 16, 1, 0, 0, 0, 64, 8, 0, 0, 4, 0, 0], [0, 128, 256, 0, 512, 16384, 0, 0, 1024, 4, 32768, 0, 0, 0, 0, 0, 2048, 0, 8, 0, 65536, 64, 0, 8192, 0, 2, 0, 0, 0, 0, 0, 32, 4096, 1, 0, 0, 16, 524288, 0, 262144, 131072], [0, 8, 16, 0, 32, 1024, 0, 0, 64, 262144, 2048, 0, 0, 0, 0, 0, 128, 0, 524288, 0, 4096, 4, 0, 512, 0, 131072, 0, 0, 0, 0, 0, 2, 256, 65536, 0, 0, 1, 32768, 0, 16384, 8192], [0, 512, 1024, 0, 2048, 65536, 0, 0, 4096, 16, 131072, 0, 0, 0, 0, 0, 8192, 0, 32, 0, 262144, 256, 0, 32768, 0, 8, 0, 0, 0, 0, 0, 128, 16384, 4, 0, 0, 64, 2, 0, 1, 524288]]
private def p41_2Lit : List (List ℕ) := [[0, 8602404352, 17204808704, 71433601088, 34408568833, 221447456, 142867202176, 43424941058, 68800360466, 5134213136, 442894912, 17858400272, 10856759552, 4464600068, 18130470916, 3768918064, 137466503332, 34918304896, 1678499872, 6485745856, 348919424, 4301202176, 35716800544, 110723728, 21713519104, 2567106568, 8929200136, 2234397184, 1901236232, 17459152448, 3242872928, 2150601088, 274933006664, 1287747584, 69836609792, 8763130624, 1209518144, 643873792, 12971491712, 321936896, 697838848], [0, 70870012288, 141740024576, 52218105872, 8602404352, 63750464, 104436211744, 10856759552, 17200614404, 3431034884, 127500928, 13054526468, 140153012288, 3263631617, 4533666304, 946423816, 34367674408, 8998011424, 4714588168, 1638213664, 120784256, 35435006144, 26109052936, 31875232, 280306024576, 1715517442, 6527263234, 1632340096, 477406208, 4499005712, 819106832, 17717503072, 68735348816, 858807296, 17996022848, 2257891456, 8892305936, 429403648, 3276427328, 214701824, 241568512], [2147481600, 17520732672, 35039368194, 429135878, 70078736388, 43490017416, 589836556, 4450257248, 140157472776, 614631696, 18260623632, 108856832, 1179673112, 17341284608, 8900514496, 35602057984, 280314945552, 10757586976, 1229263392, 4969409536, 36521247264, 8760366336, 216665089, 21749203008, 2225128624, 315704448, 322863616, 8670642304, 17801028992, 5395570688, 71204115968, 4917053568, 10874601504, 157852224, 4335321152, 2697785344, 2458526784, 112480512, 1348892672, 137495062656, 68747531328], [0, 44059073092, 88118146184, 1957019648, 171941329168, 274674176, 3914039296, 18427424768, 275163247136, 1395851456, 549348352, 489254912, 6754337792, 122313728, 36586414336, 8638399744, 571204672, 2296988416, 2758148512, 34520044576, 1096599554, 22029536546, 978509824, 137337088, 13508675584, 697925728, 244627456, 8651083264, 73038611072, 1148494208, 17260022288, 11014768273, 1142409344, 17528815664, 4593976832, 138013069504, 5507908424, 8764407832, 69040089152, 4382203916, 2193199108], [549755289600, 292242432, 47614464, 38656347968, 95228928, 362973696, 8593284736, 26866688, 190457856, 17188985376, 709170192, 10066739792, 17186569472, 36880584848, 53733376, 214933504, 380915712, 4612170256, 34377970752, 826179616, 1418340384, 146121216, 19865044384, 1255227648, 13433344, 10741974288, 73752781096, 18440292424, 107466752, 6601048328, 429867008, 137511883008, 627613824, 5370987144, 9220146212, 3300524164, 68755941504, 11275419972, 1650262082, 5671264386, 2835632193], [0, 17751057472, 35502114944, 13058720768, 2284818688, 4310900816, 26117441536, 2781298688, 4568588801, 858807296, 8621801632, 3264680192, 35055030272, 816170048, 1267634176, 773476354, 9128789002, 36609208456, 1180744192, 2557035016, 17210048864, 8875528736, 6529360384, 2155450408, 70110060544, 429403648, 1632340096, 137846907424, 387786752, 18304604228, 1278517508, 4437764368, 18257578004, 275092346624, 73218416912, 9154399264, 2227270784, 137546173312, 5114070032, 68773086656, 34420097728], [67108800, 37071487296, 5423563392, 13607104, 10847126784, 3511001088, 18825608, 142216264, 21694253568, 1160581128, 4874520576, 51542960176, 37651216, 13426804744, 284432528, 1137730112, 43388507136, 1946785793, 2321162256, 255957248, 9749041152, 18535743648, 68726214752, 139194322944, 71108132, 275457935364, 25779868688, 6713402372, 568865056, 973917184, 2275460224, 9284649024, 69597161472, 137728967682, 3356701186, 486958592, 4642324512, 68865532416, 243479296, 38727729408, 19363864704], [68719411200, 170747904, 274387008, 5134033096, 548774016, 17225224512, 1678139792, 4835191936, 1097548032, 2152817472, 34448351874, 1333839874, 3356279584, 4628947456, 9670383872, 38681535488, 2195096064, 275456263232, 4305634944, 154721947652, 68896703748, 85373952, 2634125348, 8746829856, 2417595968, 1344843936, 9256846337, 2314473728, 19340767744, 138265002016, 77363070976, 17222539776, 4373414928, 672421968, 1157236864, 69132501008, 8611269888, 1409951784, 34566250504, 709170192, 354585096], [0, 798588928, 1597177856, 1104319232, 3127246912, 14105528384, 2208638464, 17467781312, 5180753024, 311409787904, 28211056768, 276079808, 4400499728, 69019952, 34931368324, 137573797396, 1771579648, 44279044, 73064286208, 539899984, 22062407936, 399294464, 552159616, 7052764192, 8800999456, 155704893952, 138039904, 168727576, 69860639498, 22139522, 269949992, 199647232, 3543159296, 78120882176, 88558088, 2158551361, 8689750016, 39060441088, 1079799968, 19530220544, 44124815872], [536870400, 279257827968, 8760366336, 107808257, 17520732672, 10906058754, 148507714, 1120952912, 35041465344, 8743584324, 4632264708, 137466036608, 297015428, 38695026752, 2241905824, 8967623296, 70082930688, 6984359944, 17487168648, 1510787584, 9264529416, 139628913984, 54428416, 5454077952, 560476456, 4373889312, 68800127104, 19347513376, 4483811648, 3496374272, 17935246592, 69948674592, 2727038976, 2186944656, 9673756688, 1748187136, 34974337296, 1101860928, 874093568, 34910636064, 17455318032], [0, 49911808, 99823616, 10856759552, 195452932, 881595524, 21713519104, 173695569932, 323797064, 19463111744, 1763191048, 2714189888, 43425989633, 678547472, 72513495064, 15042117856, 110723728, 137525737984, 4566517888, 25808765824, 1378900496, 24955904, 5428379776, 440797762, 86851979266, 9731555872, 1357094944, 347662336, 7588167728, 68762868992, 12904382912, 12477952, 221447456, 4882555136, 275051475968, 34515652096, 543109376, 2441277568, 51617531648, 1220638784, 2757800992], [2097150, 1166872578, 186263556, 154625391872, 372527112, 1183459584, 34373138944, 107466752, 745054224, 36530304, 2299810368, 40266959168, 68746277888, 147522339392, 214933504, 859734016, 1490108448, 18448681024, 73060608, 3304718464, 4599620736, 583436289, 79460177536, 4886692992, 53733376, 8608191552, 295011124384, 73761169696, 429867008, 26404193312, 1719468032, 292242432, 2443346496, 4304095776, 36880584848, 13202096656, 146121216, 36511753488, 6601048328, 18390094344, 9195047172], [0, 3160801312, 6321602624, 122313728, 12374770048, 52127150336, 244627456, 1151714048, 20454576896, 146128572416, 104254300672, 30578432, 422146112, 7644608, 2286650896, 539899984, 6549448192, 143561776, 292255047682, 2157502786, 71069778944, 1580400656, 61156864, 26063575168, 844292224, 73064286208, 15289216, 540692704, 4564913192, 71780888, 1078751393, 790200328, 13098896384, 37605883904, 287123552, 8625816844, 34754805764, 18802941952, 4315005572, 9401470976, 142139557888], [0, 12089557648, 24179115296, 489254912, 47284489792, 137641708544, 978509824, 4606856192, 77389126784, 34742222864, 275283417088, 122313728, 1688584448, 30578432, 9146603584, 2159599936, 17339431168, 574247104, 69476057128, 8630011144, 811544576, 6044778824, 244627456, 68820854272, 3377168896, 17371111432, 61156864, 2162770816, 18259652768, 287123552, 4315005572, 3022389412, 34678862336, 12980518916, 1148494208, 34503267376, 138950017106, 6490259458, 17260022288, 3245129729, 1623089152], [0, 141740024576, 283480049152, 35716800544, 17204808704, 127500928, 71433601088, 21712470529, 34401228808, 6862069768, 255001856, 8929200136, 5428379776, 2232300034, 9065235458, 1884459032, 68735348816, 17459152448, 9429176336, 3242872928, 241568512, 70870012288, 17858400272, 63750464, 10856759552, 3431034884, 4464600068, 1117198592, 950618116, 8729576224, 1621436464, 35435006144, 137470697632, 1717614592, 34918304896, 4381565312, 17784611872, 858807296, 6485745856, 429403648, 483137024], [0, 19398734984, 38797469968, 3914039296, 69005013536, 540959752, 7828078592, 36854849536, 571204672, 644221312, 1081919504, 978509824, 13508675584, 244627456, 73172828672, 17276799488, 1141360769, 4593976832, 1221333824, 69040089152, 2159644708, 9699367492, 1957019648, 270479876, 27017351168, 322110656, 489254912, 17302166528, 146077222144, 2296988416, 34520044576, 4849683746, 2282721538, 34520760928, 9187953664, 276026139008, 2425890448, 17260380464, 138080178304, 8630190232, 4319289416], [0, 35435006144, 70870012288, 26117441536, 4301202176, 31875232, 52234883072, 5562597376, 8600307202, 1715517442, 63750464, 6529360384, 70110060544, 1632340096, 2535268352, 1546952708, 17183837204, 73218416912, 2357294084, 5114070032, 60392128, 17717503072, 13058720768, 15937616, 140220121088, 857758721, 3264680192, 275693814848, 775573504, 36609208456, 2557035016, 8858751536, 34367674408, 429403648, 146436833824, 18308798528, 4446152968, 214701824, 10228140064, 107350912, 120784256], [137438822400, 341495808, 548774016, 10200957392, 1097548032, 34450449024, 3222061984, 8596643072, 2195096064, 4305634944, 68896703748, 2650902548, 6444123968, 9253700612, 17193286144, 68773144576, 4390192128, 1157236864, 8611269888, 275084189704, 137793407496, 170747904, 5234696296, 17493659712, 4298321536, 2689687872, 18505304074, 4626850306, 34386572288, 1652359232, 137546289152, 34445079552, 8746829856, 1344843936, 2313425153, 826179616, 17222539776, 2819903568, 413089808, 1418340384, 709170192], [1073740800, 8760366336, 17519684097, 215616514, 35039368194, 21745008708, 297015428, 2241905824, 70078736388, 307315848, 9130311816, 274932073216, 594030856, 77390053504, 4483811648, 17935246592, 140157472776, 13968719888, 614631696, 3021575168, 18260623632, 4380183168, 108856832, 10874601504, 1120952912, 157852224, 137600254208, 38695026752, 8967623296, 6992748544, 35870493184, 2458526784, 5437300752, 78926112, 19347513376, 3496374272, 1229263392, 56240256, 1748187136, 68747531328, 34373765664], [4194300, 2333745156, 372527112, 309246589444, 745054224, 2366919168, 68737889288, 147824704, 1490108448, 73060608, 4599620736, 80532869761, 137475778576, 20167033984, 295649408, 1182597632, 2980216896, 2537656448, 146121216, 4461955328, 9199241472, 1166872578, 158918257922, 9773385984, 73912352, 17216383104, 40266959168, 10083516992, 591298816, 35628533824, 2365195264, 584484864, 4886692992, 8608191552, 5041758496, 17814266912, 292242432, 73023506976, 8907133456, 36780188688, 18390094344], [0, 22031633696, 44063267392, 978509824, 85979053184, 405772288, 1957019648, 9213712384, 137598400768, 69417336928, 811544576, 244627456, 3377168896, 61156864, 18293207168, 4319199872, 319156736, 1148494208, 138817896656, 17260022288, 1622040577, 11015816848, 489254912, 202886144, 6754337792, 34708668464, 122313728, 4325541632, 36519305536, 574247104, 8630011144, 5507908424, 638313472, 25944260632, 2296988416, 69006534752, 277631599012, 12972130316, 34520044576, 6486065158, 3244081154], [0, 38797469968, 77594939936, 7559643392, 138010027072, 1081919504, 15119286784, 69414735872, 1142409344, 1288442624, 2163839008, 1889910848, 25943610368, 472477712, 137755730944, 193893376, 2282721538, 9185856514, 2442667648, 641355904, 4319289416, 19398734984, 3779821696, 540959752, 51887220736, 644221312, 944955424, 34595944456, 274974591488, 4592928257, 320677952, 9699367492, 4565443076, 69041521856, 18371713028, 2296988416, 4851780896, 34520760928, 1282711808, 17260380464, 8638578832], [274877644800, 682991616, 1097548032, 19328173984, 2195096064, 68900898048, 4296642368, 13433344, 4390192128, 8611269888, 137793407496, 5033369896, 8593284736, 18440292424, 26866688, 107466752, 8780384256, 2306085128, 17222539776, 413089808, 275586814992, 341495808, 9932522192, 34987319424, 6716672, 5379375744, 36876390548, 9220146212, 53733376, 3300524164, 214933504, 68890159104, 17493659712, 2689687872, 4610073106, 1650262082, 34445079552, 5639807136, 825131041, 2836680768, 1418340384], [8388600, 4667490312, 745054224, 68737889288, 1490108448, 4733838336, 137474730001, 287260808, 2980216896, 146121216, 9199241472, 23626917122, 274949460002, 5974362368, 574521616, 2298086464, 5960433792, 780349696, 292242432, 8655475456, 18398482944, 2333745156, 42958871044, 19546771968, 143630404, 34432766208, 11814507136, 2987181184, 1149043232, 69109586048, 4596172928, 1168969728, 9773385984, 17216383104, 1493590592, 34554793024, 584484864, 146047013952, 17277396512, 73560377376, 36780188688], [0, 77594939936, 155189879872, 6529360384, 276020054144, 2163839008, 13058720768, 1390649344, 2284818688, 2576885248, 4327678016, 1632340096, 17527515136, 408085024, 633817088, 386738177, 4565443076, 18304604228, 4885335296, 1278517508, 8638578832, 38797469968, 3264680192, 1081919504, 35055030272, 1288442624, 816170048, 68923453712, 193893376, 9152302114, 639258754, 19398734984, 9130886152, 138083043712, 36609208456, 4577199632, 9703561792, 69041521856, 2557035016, 34520760928, 17277157664], [16777200, 9334980624, 1490108448, 36956176, 2980216896, 9467676672, 71815202, 572424466, 5960433792, 292242432, 18398482944, 12894128644, 143630404, 3358798336, 1144848932, 4579395728, 11920867584, 486958592, 584484864, 17243842112, 36796965888, 4667490312, 17198330888, 39093543936, 286212233, 68865532416, 6449161472, 1679399168, 2289697864, 137682301696, 9158791456, 2337939456, 19546771968, 34432766208, 839699584, 68841150848, 1168969728, 292094027904, 34420575424, 147120754752, 73560377376], [33554400, 18535743648, 2711781696, 73912352, 5423563392, 1755500544, 143630404, 1144848932, 10847126784, 580290564, 2437260288, 25788257288, 287260808, 6717596672, 2289697864, 9158791456, 21694253568, 973917184, 1160581128, 34487684224, 4874520576, 9267871824, 34396661776, 69597161472, 572424466, 137728967682, 12898322944, 3358798336, 4579395728, 275364603392, 18317582912, 4642324512, 34798580736, 68864483841, 1679399168, 137682301696, 2321162256, 34432766208, 68841150848, 19363864704, 9681932352], [0, 1048575, 2097150, 0, 4194300, 134217600, 0, 0, 8388600, 34359705600, 268435200, 0, 0, 0, 0, 0, 16777200, 0, 68719411200, 0, 536870400, 549755289600, 0, 67108800, 0, 17179852800, 0, 0, 0, 0, 0, 274877644800, 33554400, 8589926400, 0, 0, 137438822400, 4294963200, 0, 2147481600, 1073740800], [34359705600, 85373952, 137193504, 2571210848, 274387008, 8612612256, 847458496, 2484704768, 548774016, 1076408736, 17224175937, 667968512, 1694916992, 277192118528, 4969409536, 19877638144, 1097548032, 172087837216, 2152817472, 79508455426, 34448351874, 42686976, 1319159824, 4373414928, 1242352384, 672421968, 4628947456, 138596059264, 9938819072, 86312353808, 39755276288, 8611269888, 2186707464, 336210984, 69298029632, 43156176904, 4305634944, 704975892, 21578088452, 354585096, 177292548], [17179852800, 2190168576, 4363559952, 1285605424, 8727119904, 279183950928, 423729248, 1242352384, 17454239808, 605313168, 8612612256, 333984256, 847458496, 138596059264, 2484704768, 9938819072, 34908479616, 86043918608, 1210626336, 39754227713, 17225224512, 1095084288, 659579912, 139625529864, 621176192, 369765384, 2314473728, 69298029632, 4969409536, 43156176904, 19877638144, 4842505344, 69812764932, 184882692, 34649014816, 21578088452, 2421252672, 360876546, 10789044226, 181486848, 90743424], [0, 399294464, 798588928, 820594816, 1563623456, 7052764192, 1641189632, 13028853856, 2590376512, 155704893952, 14105528384, 205148704, 3273990664, 51287176, 26055610562, 103146604298, 885789824, 24236672, 36532143104, 137708772392, 11031203968, 199647232, 410297408, 3526382096, 6547981328, 77852446976, 102574352, 92752388, 52110172549, 12118336, 68854386196, 99823616, 1771579648, 39060441088, 48473344, 1079799968, 4344875008, 19530220544, 275417544784, 9765110272, 22062407936], [8589926400, 1095084288, 2181779976, 1716543512, 4363559952, 139591975464, 2359346224, 17801028992, 8727119904, 302656584, 4306306128, 435427328, 4718692448, 69365138432, 35602057984, 142408231936, 17454239808, 43030347904, 605313168, 19877638144, 8612612256, 547542144, 866660356, 69812764932, 8900514496, 184882692, 1291454464, 34682569216, 71204115968, 21582282752, 284816463872, 2421252672, 34906382466, 92441346, 17341284608, 10791141376, 1210626336, 180438273, 5395570688, 90743424, 45371712], [268435200, 139628913984, 4380183168, 54428416, 8760366336, 5453029377, 75302432, 568865056, 17520732672, 4371792162, 2316132354, 206171840704, 150604864, 53707218976, 1137730112, 4550920448, 35041465344, 7787143172, 8743584324, 1023828992, 4632264708, 69814456992, 274904859008, 2727038976, 284432528, 2186944656, 103119474752, 26853609488, 2275460224, 3895668736, 9101840896, 34974337296, 1363519488, 1093472328, 13426804744, 1947834368, 17487168648, 550930464, 973917184, 17455318032, 8727659016], [0, 199647232, 399294464, 9000223808, 781811728, 3526382096, 18000447616, 143953249328, 1295188256, 77852446976, 7052764192, 2250055952, 35996700932, 562513988, 287905450081, 51574350724, 442894912, 79227136, 18266071552, 68858580496, 5515601984, 99823616, 4500111904, 1763191048, 71993401864, 38926223488, 1125027976, 314811394, 26055610562, 39613568, 34429290248, 49911808, 885789824, 19530220544, 158454272, 556677184, 2172437504, 9765110272, 137717160992, 4882555136, 11031203968], [0, 24955904, 49911808, 142867202176, 97726466, 440797762, 285734404352, 86849882116, 161898532, 9731555872, 881595524, 35716800544, 21713519104, 8929200136, 36260941832, 7537836128, 55361864, 69836609792, 2283258944, 12971491712, 689450248, 12477952, 71433601088, 220398881, 43427038208, 4865777936, 17858400272, 4468794368, 3802472464, 34918304896, 6485745856, 6238976, 110723728, 2441277568, 139673219584, 17526261248, 271554688, 1220638784, 25942983424, 610319392, 1378900496], [4294963200, 681759744, 1359325188, 858271756, 2718650376, 86975840532, 1179673112, 8900514496, 5437300752, 155522592, 36512858664, 217713664, 2359346224, 34682569216, 17801028992, 71204115968, 10874601504, 21515173952, 311045184, 9938819072, 73025717328, 340879872, 433330178, 43496308866, 4450257248, 94538496, 645727232, 17341284608, 35602057984, 10791141376, 142408231936, 1244180736, 21748154433, 47269248, 8670642304, 5395570688, 622090368, 90743424, 2697785344, 274923016512, 137461508256], [1048575, 584484864, 95228928, 77312695936, 190457856, 725947392, 17186569472, 53733376, 380915712, 34377970752, 1418340384, 20133479584, 34373138944, 73761169696, 107466752, 429867008, 761831424, 9224340512, 68755941504, 1652359232, 2836680768, 292242432, 39730088768, 2510455296, 26866688, 21483948576, 147505562192, 36880584848, 214933504, 13202096656, 859734016, 275023766016, 1255227648, 10741974288, 18440292424, 6601048328, 137511883008, 22550839944, 3300524164, 11342528772, 5671264386], [134217600, 74109420192, 10780017984, 27214208, 21560035968, 2727038976, 37651216, 284432528, 43120071936, 2320113681, 1159114752, 103085920352, 75302432, 26853609488, 568865056, 2275460224, 86240143872, 3893571586, 4640227362, 511914496, 2318229504, 37054710096, 137452429504, 276241164288, 142216264, 1160581128, 51559737376, 13426804744, 1137730112, 1947834368, 4550920448, 18560909448, 138120582144, 580290564, 6713402372, 973917184, 9280454724, 292242432, 486958592, 8736047616, 4368023808], [0, 1580400656, 3160801312, 2208638464, 6187385024, 26063575168, 4417276928, 34935562624, 10227288448, 73064286208, 52127150336, 552159616, 8800999456, 138039904, 69862736648, 275147594792, 3274724096, 88558088, 146127523841, 1079799968, 35534889472, 790200328, 1104319232, 13031787584, 17601998912, 36532143104, 276079808, 337455152, 139721278996, 44279044, 539899984, 395100164, 6549448192, 18802941952, 177116176, 4317102722, 17377402882, 9401470976, 2159599936, 4700735488, 71069778944], [0, 99823616, 199647232, 21679964704, 390905864, 1763191048, 43359929408, 346854269464, 647594128, 38926223488, 3526382096, 5419991176, 86717761666, 1354997794, 143953249328, 25789272512, 221447456, 173831168, 9133035776, 34437678848, 2757800992, 49911808, 10839982352, 881595524, 173435523332, 19463111744, 2709995588, 694276097, 13028853856, 86915584, 17218839424, 24955904, 442894912, 9765110272, 347662336, 311892992, 1086218752, 4882555136, 68875357696, 2441277568, 5515601984], [0, 6313214024, 12626428048, 244627456, 24715985696, 103180559872, 489254912, 2303428096, 40842044992, 17379500032, 206361119744, 61156864, 844292224, 15289216, 4573301792, 1079799968, 12964678784, 287123552, 34754805764, 4315005572, 137844594688, 3156607012, 122313728, 51590279936, 1688584448, 8689750016, 30578432, 1081385408, 9129826384, 143561776, 2157502786, 1578303506, 25929357568, 6492356608, 574247104, 17251633688, 69508562953, 3246178304, 8630011144, 1623089152, 275689189376]]
private def p41_2TLit : List (List ℕ) := [[0, 0, 2147481600, 0, 549755289600, 0, 67108800, 68719411200, 0, 536870400, 0, 2097150, 0, 0, 0, 0, 0, 137438822400, 1073740800, 4194300, 0, 0, 274877644800, 8388600, 0, 16777200, 33554400, 0, 34359705600, 17179852800, 0, 8589926400, 268435200, 0, 0, 4294963200, 1048575, 134217600, 0, 0, 0], [8602404352, 70870012288, 17520732672, 44059073092, 292242432, 17751057472, 37071487296, 170747904, 798588928, 279257827968, 49911808, 1166872578, 3160801312, 12089557648, 141740024576, 19398734984, 35435006144, 341495808, 8760366336, 2333745156, 22031633696, 38797469968, 682991616, 4667490312, 77594939936, 9334980624, 18535743648, 1048575, 85373952, 2190168576, 399294464, 1095084288, 139628913984, 199647232, 24955904, 681759744, 584484864, 74109420192, 1580400656, 99823616, 6313214024], [17204808704, 141740024576, 35039368194, 88118146184, 47614464, 35502114944, 5423563392, 274387008, 1597177856, 8760366336, 99823616, 186263556, 6321602624, 24179115296, 283480049152, 38797469968, 70870012288, 548774016, 17519684097, 372527112, 44063267392, 77594939936, 1097548032, 745054224, 155189879872, 1490108448, 2711781696, 2097150, 137193504, 4363559952, 798588928, 2181779976, 4380183168, 399294464, 49911808, 1359325188, 95228928, 10780017984, 3160801312, 199647232, 12626428048], [71433601088, 52218105872, 429135878, 1957019648, 38656347968, 13058720768, 13607104, 5134033096, 1104319232, 107808257, 10856759552, 154625391872, 122313728, 489254912, 35716800544, 3914039296, 26117441536, 10200957392, 215616514, 309246589444, 978509824, 7559643392, 19328173984, 68737889288, 6529360384, 36956176, 73912352, 0, 2571210848, 1285605424, 820594816, 1716543512, 54428416, 9000223808, 142867202176, 858271756, 77312695936, 27214208, 2208638464, 21679964704, 244627456], [34408568833, 8602404352, 70078736388, 171941329168, 95228928, 2284818688, 10847126784, 548774016, 3127246912, 17520732672, 195452932, 372527112, 12374770048, 47284489792, 17204808704, 69005013536, 4301202176, 1097548032, 35039368194, 745054224, 85979053184, 138010027072, 2195096064, 1490108448, 276020054144, 2980216896, 5423563392, 4194300, 274387008, 8727119904, 1563623456, 4363559952, 8760366336, 781811728, 97726466, 2718650376, 190457856, 21560035968, 6187385024, 390905864, 24715985696], [221447456, 63750464, 43490017416, 274674176, 362973696, 4310900816, 3511001088, 17225224512, 14105528384, 10906058754, 881595524, 1183459584, 52127150336, 137641708544, 127500928, 540959752, 31875232, 34450449024, 21745008708, 2366919168, 405772288, 1081919504, 68900898048, 4733838336, 2163839008, 9467676672, 1755500544, 134217600, 8612612256, 279183950928, 7052764192, 139591975464, 5453029377, 3526382096, 440797762, 86975840532, 725947392, 2727038976, 26063575168, 1763191048, 103180559872], [142867202176, 104436211744, 589836556, 3914039296, 8593284736, 26117441536, 18825608, 1678139792, 2208638464, 148507714, 21713519104, 34373138944, 244627456, 978509824, 71433601088, 7828078592, 52234883072, 3222061984, 297015428, 68737889288, 1957019648, 15119286784, 4296642368, 137474730001, 13058720768, 71815202, 143630404, 0, 847458496, 423729248, 1641189632, 2359346224, 75302432, 18000447616, 285734404352, 1179673112, 17186569472, 37651216, 4417276928, 43359929408, 489254912], [43424941058, 10856759552, 4450257248, 18427424768, 26866688, 2781298688, 142216264, 4835191936, 17467781312, 1120952912, 173695569932, 107466752, 1151714048, 4606856192, 21712470529, 36854849536, 5562597376, 8596643072, 2241905824, 147824704, 9213712384, 69414735872, 13433344, 287260808, 1390649344, 572424466, 1144848932, 0, 2484704768, 1242352384, 13028853856, 17801028992, 568865056, 143953249328, 86849882116, 8900514496, 53733376, 284432528, 34935562624, 346854269464, 2303428096], [68800360466, 17200614404, 140157472776, 275163247136, 190457856, 4568588801, 21694253568, 1097548032, 5180753024, 35041465344, 323797064, 745054224, 20454576896, 77389126784, 34401228808, 571204672, 8600307202, 2195096064, 70078736388, 1490108448, 137598400768, 1142409344, 4390192128, 2980216896, 2284818688, 5960433792, 10847126784, 8388600, 548774016, 17454239808, 2590376512, 8727119904, 17520732672, 1295188256, 161898532, 5437300752, 380915712, 43120071936, 10227288448, 647594128, 40842044992], [5134213136, 3431034884, 614631696, 1395851456, 17188985376, 858807296, 1160581128, 2152817472, 311409787904, 8743584324, 19463111744, 36530304, 146128572416, 34742222864, 6862069768, 644221312, 1715517442, 4305634944, 307315848, 73060608, 69417336928, 1288442624, 8611269888, 146121216, 2576885248, 292242432, 580290564, 34359705600, 1076408736, 605313168, 155704893952, 302656584, 4371792162, 77852446976, 9731555872, 155522592, 34377970752, 2320113681, 73064286208, 38926223488, 17379500032], [442894912, 127500928, 18260623632, 549348352, 709170192, 8621801632, 4874520576, 34448351874, 28211056768, 4632264708, 1763191048, 2299810368, 104254300672, 275283417088, 255001856, 1081919504, 63750464, 68896703748, 9130311816, 4599620736, 811544576, 2163839008, 137793407496, 9199241472, 4327678016, 18398482944, 2437260288, 268435200, 17224175937, 8612612256, 14105528384, 4306306128, 2316132354, 7052764192, 881595524, 36512858664, 1418340384, 1159114752, 52127150336, 3526382096, 206361119744], [17858400272, 13054526468, 108856832, 489254912, 10066739792, 3264680192, 51542960176, 1333839874, 276079808, 137466036608, 2714189888, 40266959168, 30578432, 122313728, 8929200136, 978509824, 6529360384, 2650902548, 274932073216, 80532869761, 244627456, 1889910848, 5033369896, 23626917122, 1632340096, 12894128644, 25788257288, 0, 667968512, 333984256, 205148704, 435427328, 206171840704, 2250055952, 35716800544, 217713664, 20133479584, 103085920352, 552159616, 5419991176, 61156864], [10856759552, 140153012288, 1179673112, 6754337792, 17186569472, 35055030272, 37651216, 3356279584, 4400499728, 297015428, 43425989633, 68746277888, 422146112, 1688584448, 5428379776, 13508675584, 70110060544, 6444123968, 594030856, 137475778576, 3377168896, 25943610368, 8593284736, 274949460002, 17527515136, 143630404, 287260808, 0, 1694916992, 847458496, 3273990664, 4718692448, 150604864, 35996700932, 21713519104, 2359346224, 34373138944, 75302432, 8800999456, 86717761666, 844292224], [4464600068, 3263631617, 17341284608, 122313728, 36880584848, 816170048, 13426804744, 4628947456, 69019952, 38695026752, 678547472, 147522339392, 7644608, 30578432, 2232300034, 244627456, 1632340096, 9253700612, 77390053504, 20167033984, 61156864, 472477712, 18440292424, 5974362368, 408085024, 3358798336, 6717596672, 0, 277192118528, 138596059264, 51287176, 69365138432, 53707218976, 562513988, 8929200136, 34682569216, 73761169696, 26853609488, 138039904, 1354997794, 15289216], [18130470916, 4533666304, 8900514496, 36586414336, 53733376, 1267634176, 284432528, 9670383872, 34931368324, 2241905824, 72513495064, 214933504, 2286650896, 9146603584, 9065235458, 73172828672, 2535268352, 17193286144, 4483811648, 295649408, 18293207168, 137755730944, 26866688, 574521616, 633817088, 1144848932, 2289697864, 0, 4969409536, 2484704768, 26055610562, 35602057984, 1137730112, 287905450081, 36260941832, 17801028992, 107466752, 568865056, 69862736648, 143953249328, 4573301792], [3768918064, 946423816, 35602057984, 8638399744, 214933504, 773476354, 1137730112, 38681535488, 137573797396, 8967623296, 15042117856, 859734016, 539899984, 2159599936, 1884459032, 17276799488, 1546952708, 68773144576, 17935246592, 1182597632, 4319199872, 193893376, 107466752, 2298086464, 386738177, 4579395728, 9158791456, 0, 19877638144, 9938819072, 103146604298, 142408231936, 4550920448, 51574350724, 7537836128, 71204115968, 429867008, 2275460224, 275147594792, 25789272512, 1079799968], [137466503332, 34367674408, 280314945552, 571204672, 380915712, 9128789002, 43388507136, 2195096064, 1771579648, 70082930688, 110723728, 1490108448, 6549448192, 17339431168, 68735348816, 1141360769, 17183837204, 4390192128, 140157472776, 2980216896, 319156736, 2282721538, 8780384256, 5960433792, 4565443076, 11920867584, 21694253568, 16777200, 1097548032, 34908479616, 885789824, 17454239808, 35041465344, 442894912, 55361864, 10874601504, 761831424, 86240143872, 3274724096, 221447456, 12964678784], [34918304896, 8998011424, 10757586976, 2296988416, 4612170256, 36609208456, 1946785793, 275456263232, 44279044, 6984359944, 137525737984, 18448681024, 143561776, 574247104, 17459152448, 4593976832, 73218416912, 1157236864, 13968719888, 2537656448, 1148494208, 9185856514, 2306085128, 780349696, 18304604228, 486958592, 973917184, 0, 172087837216, 86043918608, 24236672, 43030347904, 7787143172, 79227136, 69836609792, 21515173952, 9224340512, 3893571586, 88558088, 173831168, 287123552], [1678499872, 4714588168, 1229263392, 2758148512, 34377970752, 1180744192, 2321162256, 4305634944, 73064286208, 17487168648, 4566517888, 73060608, 292255047682, 69476057128, 9429176336, 1221333824, 2357294084, 8611269888, 614631696, 146121216, 138817896656, 2442667648, 17222539776, 292242432, 4885335296, 584484864, 1160581128, 68719411200, 2152817472, 1210626336, 36532143104, 605313168, 8743584324, 18266071552, 2283258944, 311045184, 68755941504, 4640227362, 146127523841, 9133035776, 34754805764], [6485745856, 1638213664, 4969409536, 34520044576, 826179616, 2557035016, 255957248, 154721947652, 539899984, 1510787584, 25808765824, 3304718464, 2157502786, 8630011144, 3242872928, 69040089152, 5114070032, 275084189704, 3021575168, 4461955328, 17260022288, 641355904, 413089808, 8655475456, 1278517508, 17243842112, 34487684224, 0, 79508455426, 39754227713, 137708772392, 19877638144, 1023828992, 68858580496, 12971491712, 9938819072, 1652359232, 511914496, 1079799968, 34437678848, 4315005572], [348919424, 120784256, 36521247264, 1096599554, 1418340384, 17210048864, 9749041152, 68896703748, 22062407936, 9264529416, 1378900496, 4599620736, 71069778944, 811544576, 241568512, 2159644708, 60392128, 137793407496, 18260623632, 9199241472, 1622040577, 4319289416, 275586814992, 18398482944, 8638578832, 36796965888, 4874520576, 536870400, 34448351874, 17225224512, 11031203968, 8612612256, 4632264708, 5515601984, 689450248, 73025717328, 2836680768, 2318229504, 35534889472, 2757800992, 137844594688], [4301202176, 35435006144, 8760366336, 22029536546, 146121216, 8875528736, 18535743648, 85373952, 399294464, 139628913984, 24955904, 583436289, 1580400656, 6044778824, 70870012288, 9699367492, 17717503072, 170747904, 4380183168, 1166872578, 11015816848, 19398734984, 341495808, 2333745156, 38797469968, 4667490312, 9267871824, 549755289600, 42686976, 1095084288, 199647232, 547542144, 69814456992, 99823616, 12477952, 340879872, 292242432, 37054710096, 790200328, 49911808, 3156607012], [35716800544, 26109052936, 216665089, 978509824, 19865044384, 6529360384, 68726214752, 2634125348, 552159616, 54428416, 5428379776, 79460177536, 61156864, 244627456, 17858400272, 1957019648, 13058720768, 5234696296, 108856832, 158918257922, 489254912, 3779821696, 9932522192, 42958871044, 3264680192, 17198330888, 34396661776, 0, 1319159824, 659579912, 410297408, 866660356, 274904859008, 4500111904, 71433601088, 433330178, 39730088768, 137452429504, 1104319232, 10839982352, 122313728], [110723728, 31875232, 21749203008, 137337088, 1255227648, 2155450408, 139194322944, 8746829856, 7052764192, 5454077952, 440797762, 4886692992, 26063575168, 68820854272, 63750464, 270479876, 15937616, 17493659712, 10874601504, 9773385984, 202886144, 540959752, 34987319424, 19546771968, 1081919504, 39093543936, 69597161472, 67108800, 4373414928, 139625529864, 3526382096, 69812764932, 2727038976, 1763191048, 220398881, 43496308866, 2510455296, 276241164288, 13031787584, 881595524, 51590279936], [21713519104, 280306024576, 2225128624, 13508675584, 13433344, 70110060544, 71108132, 2417595968, 8800999456, 560476456, 86851979266, 53733376, 844292224, 3377168896, 10856759552, 27017351168, 140220121088, 4298321536, 1120952912, 73912352, 6754337792, 51887220736, 6716672, 143630404, 35055030272, 286212233, 572424466, 0, 1242352384, 621176192, 6547981328, 8900514496, 284432528, 71993401864, 43427038208, 4450257248, 26866688, 142216264, 17601998912, 173435523332, 1688584448], [2567106568, 1715517442, 315704448, 697925728, 10741974288, 429403648, 275457935364, 1344843936, 155704893952, 4373889312, 9731555872, 8608191552, 73064286208, 17371111432, 3431034884, 322110656, 857758721, 2689687872, 157852224, 17216383104, 34708668464, 644221312, 5379375744, 34432766208, 1288442624, 68865532416, 137728967682, 17179852800, 672421968, 369765384, 77852446976, 184882692, 2186944656, 38926223488, 4865777936, 94538496, 21483948576, 1160581128, 36532143104, 19463111744, 8689750016], [8929200136, 6527263234, 322863616, 244627456, 73752781096, 1632340096, 25779868688, 9256846337, 138039904, 68800127104, 1357094944, 295011124384, 15289216, 61156864, 4464600068, 489254912, 3264680192, 18505304074, 137600254208, 40266959168, 122313728, 944955424, 36876390548, 11814507136, 816170048, 6449161472, 12898322944, 0, 4628947456, 2314473728, 102574352, 1291454464, 103119474752, 1125027976, 17858400272, 645727232, 147505562192, 51559737376, 276079808, 2709995588, 30578432], [2234397184, 1632340096, 8670642304, 8651083264, 18440292424, 137846907424, 6713402372, 2314473728, 168727576, 19347513376, 347662336, 73761169696, 540692704, 2162770816, 1117198592, 17302166528, 275693814848, 4626850306, 38695026752, 10083516992, 4325541632, 34595944456, 9220146212, 2987181184, 68923453712, 1679399168, 3358798336, 0, 138596059264, 69298029632, 92752388, 34682569216, 26853609488, 314811394, 4468794368, 17341284608, 36880584848, 13426804744, 337455152, 694276097, 1081385408], [1901236232, 477406208, 17801028992, 73038611072, 107466752, 387786752, 568865056, 19340767744, 69860639498, 4483811648, 7588167728, 429867008, 4564913192, 18259652768, 950618116, 146077222144, 775573504, 34386572288, 8967623296, 591298816, 36519305536, 274974591488, 53733376, 1149043232, 193893376, 2289697864, 4579395728, 0, 9938819072, 4969409536, 52110172549, 71204115968, 2275460224, 26055610562, 3802472464, 35602057984, 214933504, 1137730112, 139721278996, 13028853856, 9129826384], [17459152448, 4499005712, 5395570688, 1148494208, 6601048328, 18304604228, 973917184, 138265002016, 22139522, 3496374272, 68762868992, 26404193312, 71780888, 287123552, 8729576224, 2296988416, 36609208456, 1652359232, 6992748544, 35628533824, 574247104, 4592928257, 3300524164, 69109586048, 9152302114, 137682301696, 275364603392, 0, 86312353808, 43156176904, 12118336, 21582282752, 3895668736, 39613568, 34918304896, 10791141376, 13202096656, 1947834368, 44279044, 86915584, 143561776], [3242872928, 819106832, 71204115968, 17260022288, 429867008, 1278517508, 2275460224, 77363070976, 269949992, 17935246592, 12904382912, 1719468032, 1078751393, 4315005572, 1621436464, 34520044576, 2557035016, 137546289152, 35870493184, 2365195264, 8630011144, 320677952, 214933504, 4596172928, 639258754, 9158791456, 18317582912, 0, 39755276288, 19877638144, 68854386196, 284816463872, 9101840896, 34429290248, 6485745856, 142408231936, 859734016, 4550920448, 539899984, 17218839424, 2157502786], [2150601088, 17717503072, 4917053568, 11014768273, 137511883008, 4437764368, 9284649024, 17222539776, 199647232, 69948674592, 12477952, 292242432, 790200328, 3022389412, 35435006144, 4849683746, 8858751536, 34445079552, 2458526784, 584484864, 5507908424, 9699367492, 68890159104, 1168969728, 19398734984, 2337939456, 4642324512, 274877644800, 8611269888, 4842505344, 99823616, 2421252672, 34974337296, 49911808, 6238976, 1244180736, 275023766016, 18560909448, 395100164, 24955904, 1578303506], [274933006664, 68735348816, 10874601504, 1142409344, 627613824, 18257578004, 69597161472, 4373414928, 3543159296, 2727038976, 221447456, 2443346496, 13098896384, 34678862336, 137470697632, 2282721538, 34367674408, 8746829856, 5437300752, 4886692992, 638313472, 4565443076, 17493659712, 9773385984, 9130886152, 19546771968, 34798580736, 33554400, 2186707464, 69812764932, 1771579648, 34906382466, 1363519488, 885789824, 110723728, 21748154433, 1255227648, 138120582144, 6549448192, 442894912, 25929357568], [1287747584, 858807296, 157852224, 17528815664, 5370987144, 275092346624, 137728967682, 672421968, 78120882176, 2186944656, 4882555136, 4304095776, 37605883904, 12980518916, 1717614592, 34520760928, 429403648, 1344843936, 78926112, 8608191552, 25944260632, 69041521856, 2689687872, 17216383104, 138083043712, 34432766208, 68864483841, 8589926400, 336210984, 184882692, 39060441088, 92441346, 1093472328, 19530220544, 2441277568, 47269248, 10741974288, 580290564, 18802941952, 9765110272, 6492356608], [69836609792, 17996022848, 4335321152, 4593976832, 9220146212, 73218416912, 3356701186, 1157236864, 88558088, 9673756688, 275051475968, 36880584848, 287123552, 1148494208, 34918304896, 9187953664, 146436833824, 2313425153, 19347513376, 5041758496, 2296988416, 18371713028, 4610073106, 1493590592, 36609208456, 839699584, 1679399168, 0, 69298029632, 34649014816, 48473344, 17341284608, 13426804744, 158454272, 139673219584, 8670642304, 18440292424, 6713402372, 177116176, 347662336, 574247104], [8763130624, 2257891456, 2697785344, 138013069504, 3300524164, 9154399264, 486958592, 69132501008, 2158551361, 1748187136, 34515652096, 13202096656, 8625816844, 34503267376, 4381565312, 276026139008, 18308798528, 826179616, 3496374272, 17814266912, 69006534752, 2296988416, 1650262082, 34554793024, 4577199632, 68841150848, 137682301696, 0, 43156176904, 21578088452, 1079799968, 10791141376, 1947834368, 556677184, 17526261248, 5395570688, 6601048328, 973917184, 4317102722, 311892992, 17251633688], [1209518144, 8892305936, 2458526784, 5507908424, 68755941504, 2227270784, 4642324512, 8611269888, 8689750016, 34974337296, 543109376, 146121216, 34754805764, 138950017106, 17784611872, 2425890448, 4446152968, 17222539776, 1229263392, 292242432, 277631599012, 4851780896, 34445079552, 584484864, 9703561792, 1168969728, 2321162256, 137438822400, 4305634944, 2421252672, 4344875008, 1210626336, 17487168648, 2172437504, 271554688, 622090368, 137511883008, 9280454724, 17377402882, 1086218752, 69508562953], [643873792, 429403648, 112480512, 8764407832, 11275419972, 137546173312, 68865532416, 1409951784, 39060441088, 1101860928, 2441277568, 36511753488, 18802941952, 6490259458, 858807296, 17260380464, 214701824, 2819903568, 56240256, 73023506976, 12972130316, 34520760928, 5639807136, 146047013952, 69041521856, 292094027904, 34432766208, 4294963200, 704975892, 360876546, 19530220544, 180438273, 550930464, 9765110272, 1220638784, 90743424, 22550839944, 292242432, 9401470976, 4882555136, 3246178304], [12971491712, 3276427328, 1348892672, 69040089152, 1650262082, 5114070032, 243479296, 34566250504, 1079799968, 874093568, 51617531648, 6601048328, 4315005572, 17260022288, 6485745856, 138080178304, 10228140064, 413089808, 1748187136, 8907133456, 34520044576, 1282711808, 825131041, 17277396512, 2557035016, 34420575424, 68841150848, 0, 21578088452, 10789044226, 275417544784, 5395570688, 973917184, 137717160992, 25942983424, 2697785344, 3300524164, 486958592, 2159599936, 68875357696, 8630011144], [321936896, 214701824, 137495062656, 4382203916, 5671264386, 68773086656, 38727729408, 709170192, 19530220544, 34910636064, 1220638784, 18390094344, 9401470976, 3245129729, 429403648, 8630190232, 107350912, 1418340384, 68747531328, 36780188688, 6486065158, 17260380464, 2836680768, 73560377376, 34520760928, 147120754752, 19363864704, 2147481600, 354585096, 181486848, 9765110272, 90743424, 17455318032, 4882555136, 610319392, 274923016512, 11342528772, 8736047616, 4700735488, 2441277568, 1623089152], [697838848, 241568512, 68747531328, 2193199108, 2835632193, 34420097728, 19363864704, 354585096, 44124815872, 17455318032, 2757800992, 9195047172, 142139557888, 1623089152, 483137024, 4319289416, 120784256, 709170192, 34373765664, 18390094344, 3244081154, 8638578832, 1418340384, 36780188688, 17277157664, 73560377376, 9681932352, 1073740800, 177292548, 90743424, 22062407936, 45371712, 8727659016, 11031203968, 1378900496, 137461508256, 5671264386, 4368023808, 71069778944, 5515601984, 275689189376]]
private def p41_3Lit : List (List ℕ) := [[2342933027212800, 30913380756138880, 42815602971533060, 14693689968457500, 76610939799667720, 39344147178070640, 11080149158753400, 43202795451710400, 9077940867983540, 6360445616340740, 3784806095291680, 26938973472552900, 19905231781657200, 34614230822431425, 84645557900138400, 39527139059687400, 17923677469791880, 18516778140379200, 11370591309788680, 6951279794157600, 7203744005562560, 15456690378069440, 8343639375213450, 21648070218514720, 30621663869253600, 4880420548409170, 31776717514438050, 35347097943247200, 163907508261195600, 12658784550667200, 78379128157928400, 44342806745357920, 13079101645106960, 38511379262022560, 18307684215546000, 6387443341877400, 22403607638854160, 26056480591966480, 4539623555709000, 18720303619602440, 9726019994822020], [1711631016163200, 35492377103528320, 66230865062339840, 17587063159934400, 58149206989790080, 32654021086205960, 30456581405408400, 15979944771648000, 80261329787211560, 2811779470274360, 10553441807679520, 10213978167241200, 42335032027094400, 18600917090223600, 27016290255035400, 28795597828423800, 160455812431634320, 12628035374004600, 4723035080145520, 4772666723827200, 20980232264123840, 17746188551764160, 9043829687244000, 16823208719534080, 82302495520713600, 1835337208319380, 9824533998081000, 13810591616811000, 50434883106580500, 7172912633366700, 57140933726646000, 18308184104802880, 26989735143489440, 9935735728496840, 11567420656826100, 3603168102380550, 9220939195190240, 6685657756977220, 2701008402062850, 76823301308433410, 38538302005451905], [9091818753916800, 49501504207953600, 89670151428264000, 6916831777571080, 160968500594985600, 18235667228908800, 8176003020972560, 2385360349324930, 28005757157782800, 40421095409653200, 36021353304543750, 8728850685125170, 11196106596879520, 5115841659970180, 3481745837383460, 1235173216210640, 10408969303583400, 10526391290442560, 80676670923525600, 4086316492394060, 33747439759238700, 25876649863336800, 12791272876428740, 27783547589740800, 19563382926674240, 57541975655399400, 10004493724242185, 39299326334008640, 6319004244133720, 7868594947326880, 2352402179550880, 15211279620147600, 18484724360256000, 102253798835746800, 20938638028270720, 15337132745720240, 17179456522536000, 51834106984644600, 7834086268640920, 26535541359030000, 49311242010643800], [9071309633548800, 31739425490608480, 25115251568845760, 27528826341456000, 4031260570247620, 5196300851071940, 53853370368758400, 2795126537421900, 7463570201552840, 11703838053889040, 8340519824742280, 35690090449622400, 96156930095655825, 10037684238832800, 2698127498873400, 6667298236658400, 14639123929006480, 25491756937495200, 5027398222899280, 4184751306951600, 15531172772149010, 15869712745304240, 52057643973139200, 7127155431318370, 47596805836154850, 14901132962264320, 19049327538964800, 95165531735584200, 3932600057271600, 30844306339387200, 4144457530877400, 10343421000959320, 15113388357520160, 151715217413947760, 50470493405640000, 15494157288218400, 5459726974578860, 112054464448253080, 8112992379228000, 59568447099249740, 30934090426960420], [19336029628495800, 388889565259800, 721435655780400, 41506011854889280, 1136433203426400, 26342166798182400, 76090329459245960, 24984923186391880, 1873447714142400, 23026348076971800, 12150253525819200, 10418760569776720, 7989136193378320, 14228736206466880, 13921965691505360, 18981881919242240, 3366290285001600, 25092880039292960, 40420813309423800, 43270577140637960, 22813270783485600, 288424271178789900, 20809349402183840, 13283770348569600, 12517425261490340, 11738547937442700, 7627483497980960, 7164295439822240, 9819991042371520, 12979595665070080, 26140640341344580, 149046142996518900, 6718494701318400, 5969128641898950, 39630028401189520, 7147897998035840, 74894880565297650, 3849776102266050, 9205831843537720, 10935591593184225, 6954482309979600], [144542820952120800, 9368393995504480, 17407578484909760, 15109266576967200, 16201841881117120, 15654008769998690, 11024782775559300, 13160168521869600, 22831463834462090, 168477189128446790, 17614969410691780, 5337172653496200, 17396236778943000, 14354430384888000, 25082238202612800, 79383465234100500, 41142624845786980, 4389275399328600, 48499420895632780, 1692807316530000, 17183911833814760, 4684196997752240, 7757945035222800, 8232528368947120, 25193399349637200, 84908905312198945, 21862336705123200, 8375117070328800, 49263952544822400, 3535259195615400, 14539451787570600, 40729599255626320, 8769592956649160, 44849706657103760, 5355288766330800, 2897705303592000, 24885102450950360, 25106096320454080, 1673983616896800, 30931962343958240, 33512008159547920], [7039505892219900, 16147374814563300, 31996500791079000, 4518398807413940, 25120766790754800, 6111012673616400, 8015572403615080, 18473737632578240, 4745429711378400, 83727509952345600, 12207757278156000, 1353286330389185, 6295493956889360, 36880954627610240, 34513562552571280, 62642493907197520, 5809311456907200, 34272158663960080, 23035867617538050, 106128884260667080, 14192913730353600, 8108871712261650, 2557448241754570, 3652004012903400, 12080375308172320, 43056750328363200, 1697318621642080, 24127490297571520, 67810168748849960, 17270274517640840, 53074312161287840, 5814312329185800, 11544060704302500, 32902401131714400, 14497657861370960, 81612980849322820, 5462806371082500, 16578853717258800, 185225642711814560, 8309166920538000, 14306815676267400], [2426899289337600, 7104018240165000, 4067913711747600, 86339914842745760, 7956785440058400, 22414394229216000, 27698605196564320, 4083403144196960, 13611848024808000, 7603293728368800, 39445369704793800, 29190070787123240, 37338085747509440, 80887694494793960, 3652025126989120, 5507465788424080, 9161756256945600, 13139596804719820, 14501502591642000, 17313327337484320, 6647378277028500, 39580737419602500, 53310080189955280, 31487442651772800, 2185559250555280, 44362137938514000, 159013311002808820, 40731562604310580, 5046659673275840, 87688581531957860, 9536491384940360, 20397093532135650, 15788481821745600, 22756499683084200, 24880562463560090, 48430144324106530, 28259387049207600, 29500902902658000, 24920157027148865, 16510106883725400, 8440957975381800], [176923518004200, 21177498497858320, 5726837455378340, 8223583057412250, 10616294525579080, 9665786338093460, 16423951165543350, 124352662182092850, 19374954921756560, 50442803937272360, 18173611137492520, 29527565174372100, 32638557234792300, 7682989152907200, 172091940453632100, 31579456852851600, 23959205418260320, 3792976608550800, 18970003846845520, 42086300306318400, 13213132873493840, 10588749248929160, 40738851559513800, 76961115471302080, 63013711476224025, 25362933375066880, 14786997536467200, 5481071041828800, 17647362555827400, 2179551117136800, 22201111691853600, 5340804523026880, 38689902831945440, 15397670738603840, 7296462832428000, 4787451664881600, 17461106686766240, 8264960995024720, 84027855420300000, 6439607498656160, 26353893150819280], [20287318838239200, 86732659682737200, 171114512966073600, 21800934698014720, 49406248970601600, 9141248898183600, 39935658743767040, 13247432325877120, 25325288895033600, 14267318901079200, 18169452753283425, 7213338474054280, 6524886027227680, 3662777063737120, 8158256786677640, 11436914387374760, 39214757232091650, 83994351016315040, 26241462309493200, 43281168428136290, 26624351574184650, 43647804281208600, 13251273748408160, 9272237247893400, 11216666728324160, 16536885048142800, 7268481851167040, 11017289662639760, 7148209640816980, 42789262553603920, 21718444952171920, 26895731850164100, 77841812864333100, 26640244785613800, 23845252696396480, 24254136171061160, 15876504408177600, 13778398724339700, 14420243578195780, 7044920838377400, 12674065471890900], [364550033971200, 41141130873874720, 6246423661015640, 41121129121201800, 12440511047957680, 8734985552305160, 10139232889117200, 8572354497590400, 24764919962827760, 22422366888873560, 6085844457371920, 103335889144870800, 20265381709716000, 64731516624670500, 12356372500771200, 8376220942980000, 48605420899077220, 9682446519744900, 39725008526015920, 5616905225712000, 10725808327150640, 20570565436937360, 24538946048294700, 12253887141580180, 4338513522868800, 17976790100411980, 123770969925721800, 32468231841421200, 4304212604577600, 18372436571822850, 14192579260094400, 154491333425041480, 6140027639308490, 9158157803397890, 16518861377680200, 9417323042556000, 78170085739099040, 31641505525599745, 9810794620519200, 38588456302511360, 20740108738848880], [77344118513983200, 1527191104941150, 2829008310925500, 16217070897857920, 4434463208374650, 104624983239600450, 4747364793585440, 8871077605782820, 7306435950887700, 9843669510364800, 47113646197018500, 4223298148682080, 9188291479036480, 47552008793261320, 17665545684532040, 68023541159051360, 13371925768482600, 27142597044525440, 15174171792410400, 159480726640641440, 89404245080785800, 764695062001200, 8333909347885760, 52763239417713825, 4533194457007760, 5823330351009600, 11784061926711440, 23971315704863360, 35292786605547280, 15303921103957120, 97761770404423120, 19718377159496400, 26687508062226000, 3302287791970200, 12062267379465280, 10213992604021760, 11064950408061000, 5111991021251400, 9620163530330080, 38598809678830500, 24120253133605200], [566956852096800, 6582018521018080, 10766312078762960, 13990976732548200, 18218286921795520, 28408288245488240, 27906685820461800, 195220843062108600, 29568986205664640, 36070143370316465, 56688321373638880, 5298236924653200, 54984787331991000, 1394256832815000, 83990349501064050, 15772687086189000, 4478745747758080, 10923053420150850, 32707697025996130, 23401648395444000, 38854649291072960, 3291009260509040, 9388815291424800, 14487206935605520, 100924758766784700, 18600647556115720, 2724386106961200, 7185065667948300, 14753931181020900, 6592678451990400, 11829079315059600, 1796039919523720, 8072187776735360, 20024402762419460, 21814043060967300, 16961145891888000, 55557246623333060, 12274504865039680, 46787264901220800, 6358578362215040, 77701282637312320], [2267827408387200, 19498850592562120, 29406801332031440, 10241258716524000, 46136794753311280, 1742921307857360, 20181446854509600, 51062623926243600, 74091895469636960, 44422734647352260, 2972822146364320, 9762285645195600, 37193691731331300, 2719361817905700, 29274391249494600, 7874524244769600, 3856136402749120, 43026593068093800, 75234421672359820, 16861008418032900, 5094678938949440, 9749425296281060, 14693937058864800, 2003711905374280, 38208119873873400, 24473670807506080, 5182213401136200, 26150347850776050, 22118956159370400, 26037903501706800, 8943524678366850, 5476853805217330, 4171057930375040, 52810987212519440, 85924931018850000, 49100865384984600, 147066081439133465, 35454707541579520, 33657889277397000, 18612657489570560, 10157294098564480], [1171466513606400, 52612951945514240, 95720324620656130, 34724145166594950, 42815602971533060, 19705497160429720, 60294674944109100, 27293461049474400, 13557037558328920, 4979071509915520, 1959250190434640, 20313811781868000, 83433088320773400, 19018196672613600, 44699723522427600, 20259767706274800, 26980380831080240, 13975933984650000, 8157095299024640, 4334534843443200, 3665197678398880, 26306475972757120, 17860469778789825, 10840746894954560, 162271776794516400, 3339634625077160, 19310521280014800, 18529364479705200, 82204052237874600, 8688164732563800, 39619011552146400, 31460468764540160, 42576635014922080, 19705951561212880, 18588931936693800, 4377505937676300, 15863928667847680, 13253371261084040, 3987601670583300, 9472717292351620, 4989661348646210], [18142619267097600, 44865535892514560, 13003872960286720, 41364604553606400, 5666717384725640, 5872298879006680, 80320644478905600, 2673852803074200, 10136632401097105, 22507152247374880, 7640434003210160, 67956918866918400, 155556031823849250, 19219552969584000, 4067045491647600, 12523548505421250, 19706027930240810, 12596013118240200, 8816697604672160, 5688259622001000, 13016318556729220, 22432767946257280, 97268763881625600, 11994159451068140, 21677954937384900, 29352003994327040, 36387024061766400, 45788242519047600, 7458576621064800, 42494862300399300, 6948293565803700, 16033513229743040, 11082336859496020, 14975477466634720, 24165985297779600, 21389240368188000, 8583993486824920, 79881450215875760, 10863498774651600, 47023154858184280, 25776126878783240], [289085641904241600, 17899407605831360, 33140396199464320, 29060571615240000, 29124530831483840, 16517313114744580, 19733642473729800, 8004058254508800, 40230519566783380, 10417859905456780, 5648529970877960, 10384854922318800, 30178219555598400, 28636488173607600, 13536316864887300, 14510485863690300, 80427615562172360, 8732120900094900, 20385457880711960, 2819489007337200, 11233734266138320, 8949703802915680, 14936909301098400, 9069704525267840, 41158290694699200, 6549551448679490, 43579928217909600, 16573310622653400, 25273785028029450, 7047303441949650, 28795840762279800, 81249853414958240, 13823917654495120, 7783809286508320, 10617717735537000, 3532007613823425, 40658350278873520, 9254390627058560, 2215715982348000, 41385023680991680, 20755837516113440], [4851599559613950, 12984483066853650, 7940516115262500, 10543509403309120, 15522948263651400, 43587842325139200, 19354396224923840, 8054119338915520, 26442450816685200, 15168282693220800, 76479215752962000, 16157214864660880, 2590543158609280, 7087151961621520, 7078676355021440, 10113435981020960, 16761022048029600, 6934367904698840, 28926395656250400, 31161409511579840, 8471709240805800, 78549698132466825, 23300204720099360, 57850821199459200, 4314775026371360, 79697941420389600, 8685332254664840, 4119006694637960, 9642571548638080, 147690386061785320, 17269991578226320, 40487748956136900, 29014931591448000, 40999832137849200, 11089065670128580, 83016900147147860, 56365555044348000, 20716493891636400, 42918619803765130, 13736820590691000, 7240219362383700], [40574637676478400, 24840273095695200, 44978933392588800, 6150125265604640, 80771965654406400, 18148803510789600, 4967829226684480, 3727710866808065, 14578309292718600, 21339242995177800, 36071516935411650, 5063740915502360, 7357708730836160, 4984820119322690, 6810934302982930, 20897832145270120, 6355346079446100, 149681471254468480, 42595726042465200, 83161941375794980, 52995400445898900, 12983085427527600, 7776675431603920, 18477627352998000, 11049206809409920, 29476072692795300, 9855495686030980, 20863112811673120, 13299624890649260, 76424909718127040, 41736692164105040, 16635202132883400, 11535288959191800, 51479441850421200, 11076043836469760, 43913872495091920, 13104509422672800, 26656273588276200, 22039696195436360, 13639579746553200, 24841525538841000], [10573323829886400, 2696298243008700, 5082585908023800, 21737672898399440, 7718064989094900, 173126086893860100, 6116155942298080, 8727930202343240, 12311149046466600, 15172557859324800, 21983931261477900, 5666926158095060, 11619435668327360, 85400818467294740, 17302641350619280, 63933282244323520, 22140405826347600, 53071744444382080, 21318781262011200, 30515049062411080, 34321767896453400, 1350348140565600, 11178847027193320, 87183064602917250, 4559276409404320, 8826321241636800, 4163924634028330, 43091031850112770, 34528673174204960, 28875219626219840, 51295940661287840, 3318505027754400, 44203309008196800, 5194405853749200, 21698734979123585, 19561673917196320, 4070776170502800, 7267101658687200, 18807171415236560, 75710383089508200, 47496888133134000], [4535654816774400, 15895880882341040, 12609962058496480, 19456476494347200, 2118103814209760, 3060359938825120, 38310811831617600, 92463979389434400, 3901547853968320, 16056185225426920, 5094678938949440, 19268061055716000, 70846168587539400, 5374596077142600, 39366982792803600, 11220043483756800, 7377613031047040, 84848903822034000, 4907867358654440, 15623588965426200, 8488526679871105, 7947940441170520, 28874853648379200, 3794682472303760, 69333809997500400, 12552699580373360, 10236171684934800, 47765040884777700, 5944681516329600, 51473665846336800, 8837835421413900, 5178252534738860, 7672796311847680, 78417471332839480, 169441297409392800, 25843203592390800, 3014608944259030, 57307163537059340, 31118922813514800, 30424189206091270, 16912925801073410], [36276442457950200, 84836858131123720, 25226500687642640, 10652376847048200, 9770944303589680, 6780813224842160, 16488723947012625, 5046491104399800, 17148283870471010, 44861085440682560, 5634773379917920, 111139243112635650, 22806933626101350, 32174538919142400, 7531661979798000, 22637380996853700, 33162093997035220, 24373771053997200, 17326957101209920, 2300604067726800, 6740447860453640, 42418429065561860, 149491929558288900, 3492062485790680, 43205302623895500, 22598670162100480, 60385651303401600, 88444201528082400, 13712295235135200, 12523140410517000, 9077155103629800, 30841274026948480, 11916545510819240, 11898286019992640, 46765828840552800, 6545188641235200, 16555110757381040, 6621652777033120, 3610351501732800, 16912737009329360, 12985467404046880], [9668014814247900, 6532848738005700, 13037525738641800, 21009516162119840, 25358883543536400, 85334910667353600, 38558185198973380, 14907778708959140, 41510875665837600, 29728087208295300, 150402781299434400, 5273507843557160, 4879871815469960, 7130399992900640, 11756432772299080, 10623192211066720, 10773992160993600, 12847510598184880, 56635834956208200, 26159895537978880, 11832118068632400, 147381337567082850, 10532929818429520, 42723798808416000, 8029320068306770, 14976730553626050, 3845805528324880, 4716061424104720, 14483303221788560, 6640333121804240, 15332623654502240, 76107672487103400, 21540941387644800, 9790088132121825, 20417155357671560, 21663580793412520, 110297197376110800, 5327649956719200, 13652129857088660, 7169176749385200, 4328206508769000], [3132283510012800, 3096040471438200, 5589651939379200, 42127292089328080, 6285090224853000, 53506862443392600, 11787999988374560, 16153160753633680, 6320218586259600, 29710399463514000, 34936892626620600, 10983644774954920, 22350247544211520, 25473274091840680, 31999883399132960, 117444967280224640, 7676652639348000, 15919986934380560, 41368130013751200, 19344808800663185, 50581596000236400, 1552418273841600, 21666075048161240, 27958289228690700, 8467202993282240, 17264915745745800, 5900949978719060, 13517882278851140, 63846547744198720, 12497951055327880, 81748686905730880, 1559280014424000, 15202698027821700, 10194948338734500, 7065379247559970, 16497103735836740, 5602687320463200, 14155797193152450, 26301220781195170, 151230463607374800, 94898624980447200], [72271410476060400, 23262327781474640, 45860050809899680, 21247681417789200, 10355987476408160, 7843716170696545, 32898487646390850, 9496484532704400, 15924765479399620, 85138018915095970, 8840908276740290, 6091848359074500, 45455946756933900, 8033030700525600, 13870328607405600, 40502780584945800, 29580583470985640, 40582138456414500, 25485610269881540, 3527646650167200, 8623618754716180, 11631163890737320, 10725496582264200, 4124620077322160, 86112356409743400, 42904164831535760, 12642799368724800, 148730379487285200, 25038599765889600, 20961379976182800, 8610347389736400, 25009332323743760, 22403338574508880, 22649984293652680, 79452645896665800, 11047926860044800, 14773613649685480, 12665613642777440, 6199477792252800, 15522263913254320, 16819329755391560], [1760975982585600, 5477204719311600, 9753949469751300, 83354621872108460, 9719471631691800, 15813032900943300, 22339024243333720, 22973464519624160, 6939019536490800, 59257721825121600, 31587314479637400, 21739000444681040, 42226543621592240, 14579273168014160, 45334052822979520, 160227078659303680, 3950470006639200, 9279700342042720, 82410105823689600, 28268020392903970, 24590250453265200, 2747398435900800, 42877770904926130, 10307436388215450, 12267977492742880, 34430700788048400, 11124806525143720, 8852127049868680, 90361667537824640, 13680581042316560, 14171662009170560, 1813943213596800, 7600825021060425, 20340331325747400, 5038939741203140, 27336546937503880, 10553066233300800, 28216443100484100, 49773611295305540, 14183525175679200, 45658548941359200], [3521951965171200, 9297240820758000, 16193561703772200, 164393320666828120, 12951006011842800, 4296452470101000, 40046202331889840, 9314371460787520, 3153960088620000, 41902059739689600, 8515402295703600, 42899020120014880, 75224579238609280, 29013801143691520, 17411786565282440, 31941268109585960, 4467146194315200, 18466540886960840, 11594543335802625, 55403789534362340, 11919504178428000, 4666212562869000, 84597580271157860, 6950066110538100, 6078938976335360, 30554709620820000, 21960122665613840, 17350407063728960, 34215094952418580, 27314732186070820, 27777198392618320, 3213594272727300, 8334062404194450, 20964367794176400, 9892159888157080, 50146287888286610, 2884622239608450, 46574738772309000, 97282720087719880, 23437976637028800, 16795104426513600], [0, 9020266143398400, 18040532286796800, 74903488260849600, 36079965064062975, 232204266175200, 149806976521699200, 45534307569892350, 72142337975635950, 5383607539081200, 464408532350400, 18725872065212400, 11384126647238400, 4681468016303100, 19011158540744700, 3951993258958800, 144143938731351900, 36614461556323200, 1760033003282400, 6800790960955200, 365868185020800, 4510133071699200, 37451744130424800, 116102133087600, 22768253294476800, 2691803769540600, 9362936032606200, 2342933027212800, 1993588781969400, 18307230778161600, 3400395480477600, 2255066535849600, 288287877462703800, 1350299922892800, 73228923112646400, 9188799694060800, 1268270487844800, 675149961446400, 13601581921910400, 337574980723200, 731736370041600], [145328362842748800, 3910093086956100, 2609387569701000, 53303477439009280, 5129254147683600, 47331076699948800, 16101978483794960, 2048744506440880, 9107646867712800, 8316428025589200, 91966045984956000, 17233968312910720, 23174394644780320, 50111862061644880, 1840098432179360, 2810076368951240, 9184323839090400, 7778850008906210, 16280313618630600, 8873241491453960, 147810411403632450, 19969410693238050, 31862537323715840, 34087135558396800, 1096301092448840, 25001408429639400, 98840486110838960, 25199788709279240, 2551501574007520, 45574714328612080, 4880932641948580, 46316796057306225, 17065948027128000, 12788419571733300, 14857284935342020, 25080283943369840, 32188818170223000, 17707331835144600, 12892684404232720, 9742289710015500, 4964097121767300], [72664181421374400, 25054667827200000, 47503936352294400, 27677779658205440, 92711316690009600, 23809546587024000, 10103071119299080, 10685640716273240, 148818474366672000, 4890041483032200, 46271039466577200, 8873494391130560, 15128412197513360, 25120058589491240, 20101848922275280, 5934043190258020, 4891637389016400, 5093707318606705, 9586219597300500, 22535048616366580, 74480139140484000, 21534515988480000, 16444289131208320, 17115571897723200, 7630580296470820, 12866617949938500, 49548498172757080, 17135549171414020, 39568981589414960, 23389498321382840, 11489680256294090, 28933303349583600, 9131924952506400, 15584348728306050, 9837207095978210, 84898669149263320, 18982136622959400, 13448735388792000, 42643197943395560, 7168679590617600, 3631915438219200], [97257835247100, 15482962902834560, 3644663960619970, 4131167189830725, 6870637728651140, 9796677702217930, 8249627395490250, 62476446083264400, 12812458392601480, 25374621022703380, 18732900195248660, 21524013058627200, 16394582242833300, 5602470559039200, 86646200211252000, 18190648364169600, 18229564572576560, 2151794607078600, 9791440031557160, 30083881024454400, 25898755689751720, 7741481451417280, 29386295685199200, 58976814151996640, 31656913234221000, 48786804514087040, 10774713513484800, 3621023512207200, 10024141246785600, 73274885309010000, 15902395721414400, 3896154694051040, 29593079624145520, 25751504282578720, 4088475411860400, 38486280707661600, 9343429559651920, 157273728152230760, 60060205147760400, 80353376456367280, 51743732928929240], [36367275015667200, 31963451309301600, 26595474668030400, 13846023863641120, 52042671328771200, 13745547276436800, 5061405590603840, 5417382567648520, 85783263150868800, 3053498919662400, 25691169939778200, 31460076928839880, 7583946160665280, 19599535186965520, 10200048880161440, 3563519271224210, 25193870629573800, 3567529115750840, 6010066154942850, 11401719493844090, 42351369983221200, 20485316692090800, 44254439882393360, 81535629539364000, 3852571252991360, 150852461262122400, 38290311991138340, 12087527531816960, 20082739632755080, 12205361766297820, 6937835480337445, 19334477099962200, 41054884271504400, 80001750507729600, 6678480021044080, 42704640877434860, 11924981024064900, 42829705520949600, 21449252123099380, 23888804227305600, 11968189935108000], [28158023568879600, 43411090337227800, 85629185322265200, 12248521056478160, 24846982163757600, 9086109397259400, 20412141268105120, 7926415813991360, 12950359804430400, 7698007095715200, 18115146518211600, 3956876778262340, 4151066806057040, 147159751374617360, 6684527695444420, 16140054402109780, 20182809329873025, 132220677462541120, 14249426445097800, 63325873538227120, 31373016070232100, 21846282388533900, 7317255880429480, 6929045403010500, 6259683189688480, 8620984956619200, 6061140214921120, 78172826252694280, 8784903424619690, 66647119473913760, 31702416892930760, 17962647086486850, 40067369821698450, 13496393609080800, 48254717058885440, 34753312184086480, 10195642784791200, 7258809410146800, 18523243838375840, 3708364952707800, 6429985002705000], [330103357463550, 154152869932190080, 6415282545695585, 2122106116457250, 12621219995096770, 10616249130096740, 4202674435848900, 31825924641482400, 24778031457843140, 17271462477620840, 11795088580719880, 82833731197430400, 8353012597624200, 23088554117758800, 44498503305326400, 13796936980886400, 45858386809373080, 4737709917679200, 14064023948316880, 15834027557673600, 17806654811066960, 77076434966095040, 14721683980753200, 32347911970257520, 16122307417035600, 26686577749708720, 41458403395780800, 11954171175223200, 7362877022793600, 38470547980636200, 17354423458310400, 38621293077178720, 16226292259202360, 14022339887621960, 7116067415490000, 20159693016896400, 23008322644902560, 79214555987404180, 30488378905413000, 58479898333588040, 35023471517166820], [4685866054425600, 21144704440582160, 4267091799674920, 21460526867148600, 8508015462313040, 77553820612234480, 6306592177974000, 13619034236438400, 16957979858082280, 11369862508220680, 5300664702769760, 51896233677664200, 12606642321688800, 68733033328002450, 24843900225672000, 78850966372635600, 33453750202875410, 27401496786590850, 20179862390575760, 13230049821278400, 9878389111742920, 10572352220291080, 12723852215543700, 42728903565076040, 6835685255256000, 9085326734587940, 62562578395155300, 34417753428544200, 39483534252861600, 20501539354250625, 156422001432338400, 78515099222791940, 21370993816797220, 4627544743889920, 17351249442756900, 10366322055447600, 39719759124685120, 15915354293855360, 7734227577344400, 19341803794166080, 10393842190879640], [18183637507833600, 17638894272516000, 16612074569745600, 6987139490489360, 32509272915926400, 34202386970004000, 2658957912639520, 3312520562765060, 53615710559796000, 78140133370384800, 67504811633460300, 15746070354087140, 4013299010027840, 9803775565899560, 6298886921717320, 2064822448473505, 16030729133750100, 1859032202510020, 156230701389048000, 6832011488837020, 58436681719713000, 11071242654978000, 22159283720531080, 54432621435574800, 2368937485886080, 113732922586338000, 19153171940402770, 6327242191956880, 12434696741528240, 6140314705466210, 4034493611126210, 10081530704447400, 27395029773678600, 59717170111183200, 3489775299791240, 25874728387316080, 24184000739025600, 31273000189134000, 12986929545379640, 16873475827982400, 80506088423758800], [38672059256991600, 776679620988975, 1440672292499550, 83012023709778560, 2268468368730300, 52543596376444800, 152180658918491920, 49969846372783760, 3738099352039800, 10023967854423600, 24019032611798400, 20837521139553440, 15978272386756640, 28457472412933760, 27843931383010720, 37963763838484480, 6714988417513200, 50185760078585920, 8784170019807600, 86541154281275920, 45063592687291200, 388889565259800, 41618698804367680, 26497172087179200, 25034850522980680, 5462731725125400, 15254966995961920, 14328590879644480, 19639982084743040, 25959191330140160, 52281280682689160, 9862459596877800, 13401805097656800, 2931075208917900, 79260056802379040, 14295795996071680, 5674847932515300, 3195961167092100, 18411663687075440, 19619387667648450, 12783066860599200], [14079011784439800, 31876059436537800, 63155621196980400, 8176342405640680, 48601957116134400, 4826673134606400, 14310234388855760, 23285744833101280, 6774655371686400, 4186760728972800, 9624810131059200, 2491458858481570, 9157963153274920, 73708130804646280, 41705863260093410, 17128037212619690, 10689805849113600, 68518903359577760, 7765043279799300, 67859792510392760, 16818782759961600, 16008398328228900, 4684668878915540, 3606331919493600, 17294701095337040, 4479371068867200, 3287080342135760, 48157722759895940, 80978913317132245, 34527842051110480, 33949636317104980, 11523952110224400, 21230487279203400, 24847000249579200, 28944487786057120, 162093710447200040, 6369685430651400, 12678806427592800, 81655333401746320, 6378883337613600, 5479541951043600], [353847036008400, 42145651899422240, 11034984718167880, 7009756435350900, 20412800818470560, 15633896569873720, 13973082972139500, 97759545950078100, 37391807817977920, 19251478286685520, 28951870062358640, 56695777928875800, 27531873789812700, 14776140200847300, 42293423588579625, 9079338895284900, 47454002304170240, 7502877622970400, 18786661716052640, 11969214569043600, 20642743396614880, 21072825949711120, 76758998279290800, 152073392889447560, 50536941592904250, 9908801956204160, 28394318863000200, 10632038726194050, 7973463266605650, 4317564437208000, 8300530361910600, 10629272771980160, 76450988599190080, 10316440470282880, 14426774476593600, 8991185551550400, 32644249717775680, 6290471486587040, 23648938753413600, 7759489745581120, 41140741600892960], [728000558411775, 81669385531480640, 12392992648853680, 1174098101312400, 24681312749560160, 16708760818043920, 2257058694132000, 17088365520441600, 49130421232945120, 8796853096468720, 10684452646591040, 185560314934948800, 4487949251227200, 52118914735357800, 24600058052064000, 16301694088046400, 96412004412733640, 9692480187119400, 7354255689475040, 9501187869729600, 18477144117995680, 40834692765740320, 7417914266683800, 21875373621157160, 8648855308368000, 13426048822744760, 92871294975967200, 26264404425850800, 8383051310198400, 22901484642580500, 27483662924361600, 20599621399855760, 10963854947615380, 7052549917756180, 13701693126864600, 11912951834579400, 12148648753084480, 39636764056919690, 16160742115772100, 65283420497922820, 35533471424147810], [1133913704193600, 13059364493888960, 21323279061231520, 5248884475599600, 36026679727247240, 54967738437819880, 10347233661930000, 26738970521003400, 58458921398561680, 31323221946703330, 109678966640964560, 4913206601932200, 19039497725056050, 1367696853786450, 17034920588020500, 4503387748107600, 8725287229340960, 21663831823316100, 55838721063173060, 10692807692846400, 74817537406959520, 6529682246944480, 7411096088101200, 28049994844632740, 19989363655717500, 16792762715266640, 2607138590235300, 13642130777484825, 15846131929986600, 13094219395488000, 5602914081098400, 3565911702010640, 15679967021120320, 29809355021376520, 43263536087963400, 33595248589689600, 109975511418787720, 19429284478348160, 21353551606358400, 10157294098564480, 149619042924251840]]
private def p41_4Lit : List (List ℕ) := [[37064083225840432740000, 59115566537991122625760, 29473917200844622471520, 22663120181635448001440, 26532836175320918847040, 16000710113423287234280, 32052555353055036762880, 12142610802092102447540, 34271352247754817123080, 28718472837291152922680, 16593984268171251406060, 71283794534543272407860, 17608352123096392561760, 27049472122205069678840, 12362303821522539764080, 22395987754263145583320, 27287415368264212908160, 33419456314799159911480, 17054876164906999993360, 23321235339470232396280, 25634302665709741460120, 30786153768500392192880, 97266217828309312135720, 28723939976467501344640, 28518990843983690418520, 55452433572745462476340, 45350012586545696023930, 53690894161320824588920, 18055203380890588082660, 20354197262478982665740, 17469801371805039400640, 24991566872408269571440, 22465719544825832196320, 32485667709195651465920, 38591378520616162705460, 21526911245929027594870, 14480109961889371463720, 18622901739561608070460, 13322199111238586513810, 19747515077506403280230, 14972988246788451450865], [14481441104597594325000, 50036016352258305752440, 71743426150342866949880, 13902527174224212975860, 106270432979353525755760, 22120957450749447915320, 20283717483915938499220, 8475309961902420249260, 44290912438206094417520, 29108983683422074584920, 25800560148570682350640, 25074906476392115990840, 21369930820138197102440, 14320654024323186008960, 11998163414641251864520, 13795168814394693836080, 54341634715943774328040, 17184080000461912015120, 47799603275335575166840, 9223838245357885391320, 29601773250787709173280, 25915394922515816596220, 33393642363853430381680, 26157650721844467000160, 38961669647322708988630, 44512769132919952017460, 19158174334344494717920, 37647229371821159572480, 21047965171239566692040, 11094289505199509127560, 20579924046266999210660, 19022351518873622201860, 22382930191255285536080, 64336396507272656772230, 23658037844208882740240, 14367342794142478531780, 15044213381180587442930, 33584303196232854855490, 8145915753677986207640, 38987879702021682667745, 39699089863694206976560], [41208291110683109688000, 18572223583478722542360, 33493575525523083515220, 19737384638445352134140, 15081111276191220910440, 17373397896180684184080, 31223957329997421072280, 59800841557615164782240, 19247637564877478165880, 67538436887845409160480, 27493978911194773157160, 7841448242581161133160, 46497747132298572474560, 11426094225689875144040, 35006142901594473544480, 35872851521968250597920, 19373810365201911371760, 31606619426491721699380, 27856096661497617510960, 26214356257309277399680, 19601236176845826461820, 14052838716683515551180, 13181667256868933791570, 9334284825684378011040, 76913360295753544291120, 35002553501633986578240, 9439579494978484242580, 90106819868538450332020, 27627735684011842898960, 17945714371251911581940, 17393754312512789750840, 18004285543588742887590, 18233946478066381535520, 32184345156678043044120, 54060384245828318266010, 23539423892582185470970, 27887688042450352771920, 20199486082909097866560, 41938250507721305662985, 15969721778866020275280, 33838128685088421430140], [99788197439640202515000, 14068494915736097896960, 25307800789341020388920, 23641685301488342879240, 17334433494867253861840, 25601059483819375387880, 14940802083153752518480, 17314209090116683919840, 19318647615876537957680, 100295615684229366559280, 22336079886646525575760, 8406777756124062108560, 19035751490226586067960, 36077371211281741182140, 29356814088656755313680, 77035031182926919246720, 33188584066840316429860, 25181157882664803486580, 41506447268628460676560, 16675806779632890984880, 28386560283736902990770, 11790221707367265428480, 13882655703270955424620, 16296110866161728583940, 21824717001959563355920, 52320695119834568132140, 17568398393429045724280, 20152225131864569661820, 46441276189956810509360, 14784591742175788728290, 36572552307026865132440, 32356159665093114214240, 16468347454034561020970, 30073404121963918667570, 12938579172116798893160, 11128974374285224275520, 20550910120161125232620, 19290242553006459383785, 13376964935095766809760, 60058997764029383041580, 46247855816739702721540], [7512301090811605308000, 15099236363147072756160, 15600247551323912650320, 48815348353588151885840, 30792715226755530515640, 30641337573077648685480, 84020617182675444635680, 31274006211763540029440, 58055622617915508311280, 11291437648287418201380, 17760508765414770594960, 27877369280296149902960, 11755174972776083703860, 24457365766571901372740, 20163758107598018973880, 25320480979335724245520, 88489507685426906542560, 28301775931022900268280, 16323796230895644906510, 13421948751746817717580, 11599592119036128169920, 17687256815423528120580, 29556172730421434234920, 25272632203273540246740, 16015242802261736479720, 19350929797106405587440, 27094567983748882717480, 12824500606427369376370, 16182663280385332762760, 36837110678133674587640, 46604182982237825112290, 29621156923100414527290, 163853556177286579819620, 10657690116981636333720, 45678699997592176362560, 25383070085692521453820, 21180804506968141083645, 10155347621159600541360, 18845908994598250303160, 9266278052565636217680, 8279287170376247643840], [8781938382020021460000, 23714046800733544081360, 21127485678162371402720, 18667695190954209959840, 32431507622488632689440, 17503324705021564408580, 33628405970866001864680, 73865015321812326549440, 21721887397306182825380, 39759990723820877385980, 19163450209099747077160, 24480872911570047419960, 24548772402263635235360, 11338232948509632296240, 96874750377986510810380, 24981488396705464646020, 27029372548610989284010, 12862571895571459441780, 32491700289669179629960, 35714392089499491714580, 20308280067057182187320, 87639017640301805970680, 35162322115320679019920, 50371420881434248098040, 46059083465813289070720, 27502848190986359640490, 14541678681710517082480, 14163539649501008200120, 17088532165611928796510, 7318803663750952095890, 23637351844190792356040, 46627219779228562290340, 27641576374176151578020, 25721675190603722831120, 20128717976003140968560, 7975613549109839224945, 32548918164522347751920, 13738486280845642445560, 48504484468424423989160, 15989872630662899335280, 25564863293280429774640], [25299483138776056584000, 24652452334943703565980, 13114845816324977205960, 25717634913714043638520, 9297958086469242114420, 15448246163117418173940, 33326091725092843474040, 37516369993275732464320, 12504417412012016988840, 22979784489320184476640, 26158612296750764212380, 33890970371425211615380, 60555440899609686713080, 18797812930670687244220, 50877905099491504149890, 15817659448390447622060, 18600979709786717347680, 7783904275619178146840, 11458933711952941973280, 20097365887291815557240, 37434890078696002304760, 16016951112939092604240, 48410841304769695222760, 40566799605928528853970, 35533550405140697444660, 39316090681921290652320, 34913949571243576250690, 22569410484143200827110, 13961236450702220779780, 59533999544624080778920, 14251147360206249034120, 15609416352463073493120, 24534779880806644251360, 22146014820764948216160, 14148786337350516632305, 31681699826227131716960, 14205082720202750596560, 108184496563652950234080, 38414965900895287078480, 57392897069749105448040, 36197333158745597201520], [42710098257814966423500, 7681056232743775360020, 11532690217954934216040, 59041348639448921362480, 15616284509728853557080, 60038474222874082441560, 26134642899025129675460, 17694824000768731549180, 21625780452330974594160, 23379276780193492438860, 29543072239516029591120, 18224164677551697488620, 30881403447591120152170, 35950313016856374549280, 20183734921506452948360, 48234284917340290353440, 19748387475761781988320, 28248710845292791900160, 22896656905196969862720, 102025256203064504869760, 52115869802196899794740, 5112921077530474640010, 32166574903177067645240, 32906732580985431063780, 10980168310532235609590, 16689501617078665212930, 16001008698530391372560, 22146799654832805664640, 32394846121788591436720, 23201516529097706372080, 65534660573525968356880, 15601028431378998005880, 37205052160372561250640, 15481272579845856906465, 25889443214977832417320, 28109230853840185066040, 28481228484791578420440, 20805963117294239011920, 37313129821358751308020, 29978873189994475029960, 19414925349515222982480], [5747314067685633960000, 102151701343932321165640, 23852096226697363073780, 5434531058133083087660, 25497996966002938253560, 13267071991529102432420, 8583639303614446115320, 30223155174204135833060, 25872970110553561463120, 15819177066367695007520, 17911100378632154821090, 71181324936321454855040, 11567044504495981534640, 40148506982916743908760, 40554838564702230532120, 15863963119751002606480, 41610638311640773106740, 26468314314262068370720, 15492741538003868487040, 28901244934878300651670, 21967239954440506364180, 51168609460911787590320, 11969557125054899521330, 23190250480503984451210, 18114086879488739349280, 19549353879326541813760, 37579272691816304982520, 25640244007537913859880, 28216613990879096177240, 35299478328979942325360, 23061494764143959438960, 29409748987712488845160, 17146674112099939199105, 19932723618203713357880, 21974761975806911983940, 57999489992150260430680, 24233071643104354002080, 54021116057772392928940, 42297213927955507063340, 44122545605122364450720, 35878289557871345488360], [11552454508002486342000, 34089642920548731458340, 59624741731006956553680, 45773250470200521704660, 28303784835187753617360, 20550488673769009670520, 46678749958255812995320, 30330269462361682518560, 15487955605735005335970, 21488230106522264097120, 18241062246567234317040, 20262634274133347179040, 65155307891725804833140, 34031729908135015747760, 33144397583546532847120, 21033903576569806775980, 21390626148057142301940, 18673525525477388613970, 15042165536969537859240, 13364712054284701280920, 8564495041233799260330, 27681209135677700299170, 26634342197160093254080, 16271475588755249318760, 104878334947881153819280, 22130824261122967555560, 54168505445532945123520, 42918943711241794233880, 51328441250393943554240, 32028538355005199450360, 27620122710765112624460, 26342372490900819657585, 31019735981461778531880, 24343144532116412337780, 29783324660523310576940, 20875587263607510677680, 22697203205837493513480, 19731925721061526175640, 19107875751481923593840, 13286879043530895365820, 13288293622859447916660], [34045376203118234790000, 25030573165627455885040, 37104563036258750730080, 53794254148937171971760, 31069564766444316936160, 35369220763825695533120, 88323630619575199004770, 32306662462904322361160, 11172700313638737910820, 17591643387552179906720, 27619853559387213631240, 19071264278850959062940, 14651511292987528118540, 20171471585868424421360, 22958674110641501408320, 38373350239676919377530, 13186113151769092674640, 78821549450757974612920, 25580271456406417306690, 76504671518990104293370, 43992892652132444924480, 12706415608749403462520, 29153771940391064445880, 22076158319555474516560, 19428253076626898537080, 16236813592602832693360, 14612017819146233790220, 16608140228990324363680, 22405814860782409639640, 42355647923904467506460, 43568208822848086141685, 15013840338925209588760, 21822969486296033389280, 21102344771312475567680, 49287668941433050115840, 27602383816693452374980, 10697652345406985301380, 15694849370261697853840, 23226198248116472151740, 18472310998263576276920, 20109935259551020311460], [25135722365227097712000, 19308285851176898042640, 20092922136195612242280, 15674571048391525658360, 38584469859527558123310, 40757385667027504195920, 15301833025201214212720, 15323172902381023035260, 63147472656368473951620, 21953364463008034694520, 64509956217333639927840, 17821421291067676436840, 9927468720383490795440, 15939981993987390317210, 14735088617535310890520, 10312849190131075292080, 16587803512272906044490, 7688561178248901654370, 40444032504550916924040, 25552816751873074910320, 35272856149082309620680, 50204697460988415991320, 26340852381651632392180, 56042585168939892003960, 9144800146004864598880, 62231956432413003874260, 23141234993515469842420, 10294924626354419470480, 19148351478239851621040, 87458032057729749801185, 15265392395153463829160, 31426444739205610983660, 28422212646788900146980, 34946651254807536950880, 10948677500243491272740, 71392122915079511925280, 40414318150122142310580, 22517057114311700293440, 38749160768944701622640, 16075834925971188654720, 20683864677770630622360], [7534080232768888672500, 51900675173769234755560, 15731169619460233282370, 8714241152409334482140, 24560599168243933328740, 25743292320814125558680, 10515564497022835284280, 29732032946562553496240, 44424897514032437921480, 22665728099145581664080, 36815996214296522302360, 108398058892062343797410, 19147846435431085869560, 34885363405127135164040, 25167592484091214977730, 16561574469315405224170, 59061574181052044584960, 24090359812918089510880, 24334368071687178058660, 11242566915352924049680, 32889978548206215572720, 26247585977478318407780, 12092422270274162349820, 21141068841107378116840, 20510659317275712139120, 17534702470967100867040, 59925849816048510668080, 26994301807074436274020, 12512934383652842668085, 24314371639585390905440, 20252409999771827992340, 24560623090066052502640, 12295969438222822367420, 24270001090785950377520, 42625120842567949831760, 19752647326043974519720, 42001289837214720549320, 36664978692291775368760, 19628410668599007809360, 47160326034467119096880, 64317974237943442520440], [27420600997627496628750, 22636025703552698614240, 14575656602666597033480, 26890855737468187698560, 8705305945237369087960, 10294595201258714735720, 26479016810634167587120, 55053450020994972389960, 13367163661962079671920, 39369844472558506253570, 9850462543838276171440, 39292555489800442654640, 47215141642462573369490, 28806138854793803577410, 31217966336895246523420, 27337060312543186466680, 24906743613537628081840, 53318701973121228776020, 23363408028749440709140, 13832640693881851678720, 14358772119267643294880, 12507006414151153427120, 25042120096140002439280, 9275812230608999027860, 42944343363864919793980, 24373900431088512996160, 42204582658088449494820, 38592014206623589501705, 15855363690943097017340, 35499366937530038446760, 17497200664674627749360, 51302870478620896088560, 9749407930328455758680, 51032404861581544164080, 96400915275831481282040, 18800204574353937048880, 27210048730372431466280, 43162613055314051719540, 22231341970667312442440, 41081494181247384808520, 25866089420324817212260], [19429428359306880090000, 48165992929661665384880, 49460973266793810099760, 20552237467281830740720, 43753320447320025991520, 25120450136945850870640, 31994282600115574896440, 14449390695511452023770, 59215688064690089325040, 15833417247667044979840, 13830029755829402045030, 40996958345629106848930, 30999904165453451520880, 23276964380043140524420, 20345455187848142159540, 26295165873601315834160, 97768684444382585001080, 23330449253548016678240, 11003666337035294313680, 14162867174703669318140, 23816824856031698494060, 24697181714583248132440, 53374675771305594717860, 23182168029776474640320, 57409665042307976769260, 28688461142979478179920, 27825886661791740299465, 34086167632959209456960, 35469980467186617935080, 13937767063505735059120, 38693177977111434425320, 22094535510050974733720, 25383240536455135872160, 21452015900352112734460, 25360343317923795256480, 12652551619441356405560, 12074478139242988685860, 12816657661041998265980, 8077204498215819726280, 50151254123498483085490, 27691644136077591368120], [48012406399410337170000, 18313526097636085677920, 32362449968867789185840, 31440171402033304018480, 17680020639242123619680, 34787716721637374409010, 18321292567425412039460, 20828994472413952019680, 14696793041531989893610, 23930262778097640294310, 26201543223476917938020, 11217129697108346302120, 19830243999973015910920, 57103045581729547764280, 32413020254008793867360, 70830545308006906705940, 23236040286009550306220, 45759831313478620228160, 32157614271618779064620, 31576578127335337219760, 38754500216331494014540, 18668711547816475798960, 19630524191233163339240, 23959798297854730813880, 17232265280873299721840, 15608034851930127510905, 12212497076283532008560, 31522511881709117863640, 41225603340226472938720, 25862199073309159401580, 57899398955901888369880, 22004279790717859934480, 23741118973550729094940, 13118527085955262193140, 20261736426078279176320, 19219487409856467151040, 15007923937816976728240, 12254860156792781831570, 24998632499103971559520, 87683513113242754575160, 57355857677581445229080], [17378359186148788905000, 25221898114075300268720, 36249952771551399939940, 28712346777482369875930, 53731034212818181567880, 24871347500576778997660, 50035067348322385503110, 17336937896036642910130, 23127681437531480748760, 26626918309116389884960, 19270506119703274995320, 17999879170422870082420, 14873569652054934498220, 14620275546009597352480, 13298194294805742363260, 16849547823932062822040, 28935721275769663524020, 21747923343831763773560, 45091928795632318125920, 27298141835301167149160, 26761599331290561096640, 164174937536907717994360, 27606902956624175204840, 20043340107547917660080, 26043564420444971127065, 28410758518211965584980, 13578081421619939924960, 22579765231316382440240, 15672481139247141638020, 12352184514850184131780, 23995172996096196092080, 87654205455724213884680, 14713887886345113408040, 35297737786475924134240, 32606547437493091837120, 10931224968716454729890, 46788556384968785395840, 18810541086333239117120, 8899460439507775478320, 25227333828422415698560, 23495693075940533023280], [4319087444829998907000, 13760738052623884358790, 20098953046281162269580, 101077882162176474260960, 26582701760736258490410, 10369806645284123024370, 47291317759616406602920, 26087657801053742616860, 35590214827459879160820, 36436727803556214717720, 9683952917993385544740, 32019884498849082941240, 52128194157551563288340, 22038778413318760479560, 21843820276854722053720, 25140785163828300894880, 25475307888836921681640, 28036372994622320552320, 29882056623167204545440, 36823009468918411791520, 10484683318808829354480, 9424002030423040990020, 55594420811894824498480, 10487251389541588078185, 17206942243307559277180, 27272804611347439105860, 19645544662259334547120, 19157876944438513617280, 27782558528665443747440, 30355723986613575640160, 28558772745233963659760, 10525859532739058381760, 46426250554396494551280, 27499848738226561347930, 39130694412532858858640, 45508324412918253140080, 45360026595450593765880, 36251620249479791268840, 64538796668901638980040, 19483999521009258522420, 13537956269460373374960], [21876538516500141804000, 13010659754829868708680, 18879544072909411592610, 55135630422338743713070, 11712198784500228845220, 20438285662540425692040, 30134011136992426458140, 32041298004770746057120, 16760340553745263382940, 37755530304534861810240, 34427703724699465996080, 19224713359094456258080, 42824765197496641761280, 48121454240284225875520, 19417782574563545024240, 20823921230532515141960, 14490299466164321945880, 22692236073000403477940, 21531004870764313830480, 22184339235105949121840, 13285755426840492924660, 27778105228221603494340, 34540642296025645758785, 21175615002133520885520, 39602541543452273508560, 40759791145255652064120, 88088481039874371337040, 66408459063176708377760, 16459768425458528413480, 54946884375562312315720, 13696740383238313868920, 19696083947023941043170, 17394676902151637027760, 28023120905934029029560, 40074760015527919818880, 37161031238616095082860, 28759887408786605970960, 25566697672031855108280, 34034452081231963390180, 16640903552234190790140, 21344553097062196182570], [45184178722231997802750, 25001367370527730036530, 31859617586829848547060, 20293481724208190812720, 60891964243496849491620, 35809649567972171751840, 10309130028852912897440, 22200997618958704686520, 98568052447631264313240, 28001646900972069029040, 48825718776505150705680, 18700791005423570627680, 17138558648228255814880, 24448553619817495300420, 22047654176104015333040, 10021002246463097452160, 15600418330533174268980, 8105917530828217155740, 50556569683849070668080, 18430558525141319092640, 61662489780986677506360, 18044145202725430958265, 28249692598925078372360, 51424245498656853367920, 13765235068732380385760, 40894643939940982928520, 37175247718095755081840, 16270761807878840033960, 28185743494866528506080, 20051617550722957683370, 12421903371168264164320, 20398448116729972049820, 26420093400075213693960, 26901903525669849011760, 10269637965431906771980, 55734799758363456551060, 21725124419617080521160, 23311316646200762456880, 32494929777156382055530, 17747583201058561984440, 33775816337629773017220], [50085227745755776777500, 28604028110904641210480, 15928822239845247550960, 33380136634876260157120, 15189621183489739083920, 17380173479663879267440, 12786274104929910254240, 13151482853713768799920, 22643261782949328199840, 61903574522364979868140, 14358772119267643294880, 58381103858103480609280, 20142762058246020383980, 51976610627997805359820, 21156698691826458176840, 42909063529106086373360, 42077506643045106195680, 17666964621053156002040, 41580549041897801995280, 11282776588341925692440, 19816687375189442664385, 16680001180201928845240, 19806790527930785238560, 14572615287822082913720, 13186986909600857657960, 35585353899687030030320, 73675771591646391079640, 27098800667491402225910, 25477282960900883714680, 17024734710237466833520, 25727268052340175306220, 97175954805627992052620, 11453313467961230461360, 19838209720330930587160, 15129922120608907304080, 10501871941816690987760, 51259053887018450550310, 26234367104756105998580, 11832159452153343474880, 50260944165717616176790, 33997707668789083533770], [92740378617309002580000, 33380621557933860790840, 58863730655401033731680, 18706717501499416550960, 28769652795959012764360, 13469475156694353273020, 24281983047040969826920, 24720188407586468033360, 22766362878976819717220, 16706943438741088038620, 15769134260995140231040, 10917084074318337365240, 16224577181274437237840, 87495452782607254497560, 31271762772771744202720, 18511234050152261523880, 38422534530714771512440, 74826362327239144754320, 20937641614068393589240, 42868673366515275228145, 24470403406715104899080, 35709596104139495877920, 16542543738840654445480, 18603233467735110875260, 25586033183065674635680, 13112510675764852786810, 18237405528631725677620, 48870510352871901601780, 15503312879579773053440, 38619359118777887032160, 30079168539627019243760, 42373537540311074068960, 31541068862578319112380, 15546886217621996048780, 33114892807646362809890, 21140524269907924656580, 24141010018579253516480, 9666305271775733404390, 22418462417566217736290, 16790542849382478240320, 15203389666290467718160], [4945144107780606774000, 17772621811621448867580, 23217742129029389924160, 29777038106133652592920, 39585302392604452970820, 16234460641732089973740, 52591188909071424227840, 42408498547612211449720, 67873265954995041821640, 28936003315567407115440, 10438867873769368719480, 19056928975353563086480, 25377775139978400800680, 13654410292391185375120, 25430076456018409584440, 16788755119647503782760, 46266477956969782523280, 36709192878699678301640, 47606364967995171581505, 15550990326842832917540, 8470872543722518608960, 13955130222735720305040, 22481933890960295947460, 13686837207225687948870, 28039661049504268442360, 22506704582043546711720, 16264253700422636816240, 20122550802027433002560, 19688023867598574971380, 32069902671217941198820, 27991069685928172425520, 17682024450953088166020, 84113611623314793693810, 33016985516674604065860, 67888717270341407556280, 38434505003376374199410, 87695310426003757073010, 23666133790785672862680, 27069365121822404789080, 14391522689846043084840, 9464985914889248629920], [14174513410546334125500, 23731036424149220073060, 13907795113052596614120, 11564735643313612377440, 24569159588766882663240, 46653203823455652703680, 10024432258786792983880, 33197299523851196740040, 41088773136229436226480, 50875718553873648943080, 49132782344344113921360, 28097057629667414303360, 18413842476448940167760, 22556841804159213617840, 23017012118533228940080, 13819715154701391582820, 26071587985878476907960, 10870700910048408616105, 91061269153458769548660, 13231428447376051561780, 45226967662740344712720, 13507735302830445916530, 39256314722093392600720, 84901530194658602295840, 19529234403092870690020, 68297673963025203219540, 22395178964692755002680, 14573615143342224046420, 14880442119612265330160, 15577591899101903913740, 12796015267592952906890, 10458157673670320729640, 43264678593076029007920, 37462448583556181644770, 10224226500198461993210, 22446977513538127333120, 23546054929814508187320, 32520625582098953513760, 20275268270816764784060, 27978268200385274048880, 63743296944628848394440], [155954957670880078590000, 21241459065509081196680, 27938838311507835373360, 24569942036202246479920, 31485381269555900108720, 17411483152157431191040, 27160305063878613449840, 41128935353016945754720, 31953302226023032754440, 25341949087092610237240, 12543178761656551992080, 17685086080870241564980, 28096449486387613757680, 20682869267575110733120, 55534296917292855703940, 20098410555612260484260, 55681879768357935835505, 11009427784194234604640, 26933690893468361543480, 19335418887684048102290, 16043846487586585540660, 48511726652722057563340, 25412395892859966899960, 29940843152008486713020, 44608319065503751355360, 17185272050642727933620, 30119250956402537951240, 15770949417824898552560, 21794995650688954665130, 7354214935196653172320, 26915975285749166820520, 65911892411909199399170, 21068495414369186016010, 16941791506602092237560, 15631095675271925371780, 5839594216387368547160, 37591123904096074492960, 11721204466306785998780, 25413914427307489044580, 29692586918479375095640, 23664457808369540061320], [9282119121316051131000, 28966369286494975446120, 10396584134134200708240, 15802931495387344092880, 15049908329716240446480, 57442639729839361107360, 17260747724327601283760, 62921172798601020690580, 25957452572220781752960, 19815646758896056226160, 27481706830132593770220, 39683179537797905781220, 32619439943457938007520, 34833689644305296108680, 39429168883126719061160, 25474309110494677660265, 35333754170334942708420, 19792067128349873010710, 18302930597896532497320, 19298980447844824877060, 29178691791232630450440, 15406442338717335483060, 55276958516930907990440, 112726374367509358681680, 36574460181922745044040, 17337848625081038089080, 24706820661977675452610, 22512642305253262646840, 16722172103476556402320, 24716603305919576676730, 21361561396899240163030, 10345074288924709004280, 57803613841217020020840, 12306965517778439349540, 16789161865418324503420, 17762361708346296080240, 21733371284705247854640, 32249164990876722977520, 26932766893587073555120, 38263431484443903017760, 43069922220314813078880], [18193203086849594232000, 13739861632553275584240, 9222159167415516645480, 24255607636576618218260, 8695464041204713440960, 98491966363923386265720, 19869669971144026355020, 23334129702598897673660, 12706790261705366041920, 19444674673330843318320, 24605206509627476602440, 19916583733824869577440, 36369645327763024112540, 54173488077507134619860, 34510511126858557837945, 41428250438865991303030, 20908427874574576008840, 31716804353193558841420, 16906637386883168006640, 26047341728954756884120, 36711918925359813104880, 8716446207216333312120, 30066350413154465370880, 65992390785966242136360, 20157146833065916144330, 24285575238935299106160, 19640068422184916190220, 33876794603187599314930, 25083569962172093355890, 44905916482093774753460, 34019394169558072931060, 9544558880970321736560, 35442632312038301905680, 13796369469430007803080, 18450768684042514886840, 26096791026975631480480, 9236798421593862053280, 57902298842705440487040, 29067847833813481490240, 68390456008915083131520, 43000691316473290625760], [2456740999009661760000, 32414998226368326096000, 44895370885875278389500, 15407435958675323062500, 80332316200436579499000, 41255289127245421338000, 11618367404139846405000, 45301371240777232680000, 9518901845645840455500, 6669404262154491445500, 3968653051370473356000, 28247534108982157117500, 20872128415451198490000, 36295617084631031469375, 88757215875137622780000, 41447169839511715455000, 18794320102887020571000, 19416230638548119640000, 11922917782661665131000, 7288938210158805420000, 7553665870632761352000, 16207499113184163048000, 8748931657864443333750, 22699625229379072524000, 32109111191702593620000, 5117486976548145432750, 33320271567701878278750, 37064083225840432740000, 171869315474983176270000, 13273685010215859240000, 82186394308199772030000, 46496758583013680964000, 13714419007518030582000, 40382069509675305852000, 19196979976316146950000, 6697713402209094705000, 23491862879911500822000, 27322174136721251766000, 4760135769927564675000, 19629642367924628523000, 10198461416070499621500], [26423868445832479083000, 7265619049099051118760, 12601756884675629825520, 40535701024571866295240, 21103487910696267093540, 74759264087947191780780, 33282895972019320804480, 16663374030257780887340, 32576523451818318007080, 27275702912315868318180, 93625834320285227785560, 11876916582304823267810, 17999157518248766729585, 21713536094706081568640, 16255618207859980379680, 29686749345029788138720, 15522863152987823054160, 20860144635392251223080, 41141788772201491588860, 64727934333400354482880, 32261366503006559312370, 79826653558467187039380, 21605570893768400789620, 38852919958260119131890, 9699756300578503481170, 16196863428673550295840, 10016812115196826209280, 13545971881306706219320, 23790837898787765369360, 15082201916146793665040, 40806033211022827332440, 47702815554771722830440, 29896172387961103705320, 12873457121492749777920, 23649180947074144222160, 25412560042146359112520, 72068056111723480265220, 13196201835330537075960, 25814205943127746483760, 18748146349990530559980, 11976687244723838578740], [17967908472415456021500, 20273393566456919017380, 19468490899239036308760, 34700870052782045747620, 12665283481571832617520, 40103987626429975633140, 44876096903220080042240, 9797136919617474839920, 20201318287955793605040, 19774027449836284218090, 51185747447757182018280, 24650326587758815673905, 59413455246650536714480, 16119400422720092414320, 9542403624995577892340, 18338955796766934959360, 15436541263422896410080, 23795081833063140281540, 23206696431889052057430, 34557979967543564226440, 24273482996281353736560, 48233618800187290248690, 38095957461451418714810, 23163138482327389477320, 29804288490112287659960, 15910909462289929819920, 14995730369683420684640, 56667084660473454367160, 13957232001920666669680, 23712385217984863452520, 22575903883231298518720, 29274334115426320899720, 22871846792473902738660, 85979120610661511109960, 38285639284946553611080, 20829673010319983946260, 38896494662046254194860, 65346855947078755218480, 17160643463588373291880, 40605065383543163340240, 22206700557086930490120], [3796914729312664740000, 53947480641242241067820, 17039921895970916235640, 46419051843839605766080, 17844795966102083719280, 14924111482817861614960, 16003890824784050782160, 27156277866434519702530, 16574526260514701036560, 38977671364572288363760, 25516384329558970763045, 46988148663801438186520, 27922371241253532296320, 27717984172533595865380, 44045496501778990358060, 91937036062465179431240, 22876501199426236123370, 18099388050209756747360, 50952959126039595403520, 29271192209183790497210, 23875980911736531727090, 27024731387918234475160, 28465057875843908143040, 16999185295638499967480, 15488990689470802372640, 27826262979077196421880, 24622233346959440590760, 17461181564426982495440, 61483799764676784032620, 24822296797713514613680, 18960772627704989695480, 15655902246454876702580, 12558354604279187171740, 20630543269049646656440, 13629234107469497254720, 43331954848571695700840, 17649376534343870181040, 41804086440931254043220, 47244289195965256834420, 29497517758105090795360, 41877351257028534314180], [12674679181674968832000, 18602563556318815657440, 26509610858122349366880, 19719375041133058941560, 19503145759593773513760, 23255921370333646131570, 26640512868170381276620, 14584118178849101423960, 12588628623782199692520, 53784300599058535869045, 31993248267849804859140, 13034674400823327667640, 33007376411247898688240, 27395923710683249911160, 22866231239279003909170, 42012154422753287246680, 10764020012174681825040, 29866005302062540583770, 23680765659474506418090, 72921037390586273818720, 19577908755543439928280, 28368189477936024948720, 20388816875774608476280, 13496269295078786066160, 21235734014439539051980, 30529570718926686129960, 8387748121685882360320, 40983283899624755475580, 42530639848873006738340, 20910781660160053627760, 39114150378876847673360, 17685538333001160567360, 17488330122743948338080, 60239877938674469044980, 26743760438466803996540, 53203502202199329963880, 22312328426302043316180, 41365513741826700714240, 105691810885064662771940, 24658925043623148345120, 18604234902414509722560], [81970071287918904651000, 19094834389601862007920, 31180440150953091314340, 50832972162904838740330, 16841096251547542243680, 35090336212208911315260, 31781441023450556588660, 16239265866601464132280, 12519003210023477297985, 15104314311727229743560, 57337179457621236008520, 19166871298921852701520, 44727699378188164438570, 43288887834712147896880, 17536939398534502629560, 11990239702571426629490, 15510539258815679240970, 13415116586783108882360, 16056647694812559627120, 11334485625593018693960, 81777398589398847759540, 24310316976669894288960, 30022301135687715091040, 26007196878450586939380, 53013944432947848111140, 24173338052616050705280, 78905084084602953802760, 34671406078537136658440, 27001941006679439419120, 39908522216064805618180, 16369073327898172448980, 37454503458345347268480, 24457331217003760565940, 18876380792273328692640, 22681151105799784599220, 23587072999763270327840, 28224796609339537869240, 19149695600049137560320, 16313411150325123983920, 11751200238105199139160, 9246760881158297257080], [12534845040059666940000, 72446589634034200278910, 98233161164685770677820, 34639483472405195395040, 34825476740225328219640, 12254698273115364992480, 28939712096014787375080, 20523602108770560403265, 21564995531812279078280, 26969012640635705251880, 22284209125166569066210, 27275937527116452418760, 17382101803626898426160, 15779340316070873234690, 26300020305934748360530, 51964749283103334199120, 31998057632033369011060, 53086882333571149907680, 39234550233608213796760, 37327371696858400391980, 25896805181818600550420, 36396363881043271110080, 21180006123290497257520, 13360910733924160936240, 13625253502061654222320, 22583213609216766465940, 16121890852023459779380, 14506818036214734418720, 34489616844398224418060, 34845023889929372513840, 20867095521714330354740, 21929047135620348930040, 47090666764248633752120, 24282418972562318495720, 19316384976796718135360, 34382117842071075773920, 17148541072074348550520, 28125885441652877485360, 31182498052985948423960, 18442322813103336500180, 27583529729608267390840], [36089595801335734515000, 29273324561139190552520, 32495956443144363705040, 34156424310877329687880, 42820104427505288988080, 24891228999607706546560, 46815446993371310266385, 18993597194388184610080, 50561442736030494935410, 10396733008618590493360, 27279486039495069848120, 26029757222254618116970, 11301923819203562047270, 20361527097270397277680, 16827095182578391678160, 21054983729750422689140, 19801888023587220004820, 41281185646653205832960, 15941138287412808122720, 44230114768623835482560, 44200740216144307357240, 17093403279579257036260, 37778935620035840953940, 53786190531897040408280, 11733981489116156924540, 87208466580266414136680, 27381140857627059327860, 14641409705332646597840, 21732036785599283825320, 27576942569000102056480, 25421524830821461266280, 17643744832009036726880, 32436047380644379809640, 52495090154977520443840, 28145278064749673150920, 36190701312374855349740, 11600944661357918909440, 30302503918445712336920, 22858673896547702267620, 21760756945455272898460, 16329740010378445705730], [6634587981431185446000, 12752151813497674446720, 18899448273055610074440, 17194981734232393878280, 19303192984307755448880, 26522071108673238694785, 27951382976180556605810, 109643906846349813334480, 21796964167193499790260, 45803275591794061578210, 45717602426106596727570, 9295136592045778428820, 45331524893945180756620, 14428953284576119268080, 55468205983678620068960, 29275499892076958960840, 7730160417315055280520, 20659823021048609061260, 28988619534254199216420, 48729710428419483059360, 30159961317965134480140, 15909529756637145783360, 15116846934990184068140, 14343596153790672100080, 63531456469160402927240, 25016872365040363614480, 5622235641896361325160, 24258682066196822074040, 29000621618505998477920, 13911849733977943653880, 25758913610832733871680, 9784410445807872633180, 12976312210367114225040, 40618483032639227157240, 24808710320560295297020, 35494267877892894781940, 40284134152181753352840, 27118126340342841585120, 77375883589431131565970, 15663185674891391956560, 50039928671917137833280], [15024602181623210616000, 20740047154980168232320, 12283643960019870740640, 19088771504055934451680, 23752881086461227020655, 61039191557750637030960, 10957383959110150631360, 14801875863427209157630, 40464593193028550351310, 16937759021282767112760, 35034050354020220509920, 36119257259812207475920, 11573239346424162127720, 44005861207948779662980, 20392890648334664145260, 46497000627158724781040, 25833284815626494542620, 18210542835624201096560, 30802065855374447233020, 19712758121610036595160, 22815544005964070979840, 30645300845190067601160, 19841382859282683809840, 50423522612344750323480, 8156264406267462399440, 35879301456566776529880, 44371395317107719269960, 23192260213845076992740, 30274899203717101920520, 54477716843056549455280, 89642796273533850804580, 56877707453372334734580, 25415651244118522554240, 19899489492315954907440, 14571381942341153845120, 41130994532185239547640, 41031732287144421007290, 19602749871495542202720, 23429539225429302926320, 18178583419719442995360, 15791293876536124567680], [50496984142957885285500, 33069856844047658379960, 22407988120142869369170, 47103431191351334810165, 11391537216618115103340, 20623941004631670398130, 58001830403959498054330, 9521500534792496698640, 11574011265001937086680, 19352375739759172269780, 32674373771268664765260, 45212398749900406990760, 103919932723940445878660, 31721015294896845348440, 10900770812469442399780, 12561059788321756924120, 18086893747883968293360, 13311490521120913298680, 12650808192815834899560, 8649526229366358634480, 47712992410010594810520, 23916378312958310832480, 66007947611431639305520, 19291986312427180919940, 37872453015708109814320, 27475557820483763336640, 58529803920084828341380, 41341906238973736914220, 17411408993556231039560, 42233786226353000807840, 11827440126830393588240, 27133422296611577718240, 18038996294724899868720, 17289646038424915108320, 24010499569709514334610, 23007647859418001213920, 18612878789893489179120, 51455693630080531301160, 13852302188977712726960, 30529252421762890270080, 18137481561539216570040], [11148490007318925978750, 42662557098718429195280, 40977287558041978106185, 8643874695202005256570, 37761698175647280904370, 15402210551467015719340, 12760459260658631913140, 27074441417465864086120, 25764315885199252400740, 13527930365264117712040, 23454165748735961471180, 55505270182297328030080, 14375328824438167554280, 56086933331804554107520, 34449659026021831184240, 17260803044769048332960, 35135318674643168852480, 47968784451593669601440, 16238299164401364528080, 41199324423469006183340, 25262866840366475146360, 21516796127250468612640, 8502324469991512352660, 12461289166795189868420, 19322725259159374428560, 11115829494752262553520, 31686300042901757605040, 38745642975016160779760, 48712699207582393234480, 30259701809164281235720, 27925574950490091197920, 18322175587022301366320, 17278863818506763761210, 25161972188744230008760, 36487793561416397217880, 94860029879108378231360, 24340191368830006152160, 24979829071052447814380, 52625075945167577651680, 26924531815102649858440, 35031842469629492695220], [27540197870836502610000, 49246739497676397309455, 72698473123409785818910, 20544175536393290391520, 59760470313147259549820, 15642539957220784906240, 17074426813692732995540, 12216193265466913580320, 18425723099212342536640, 24672404682152133443440, 30053949997857919982480, 16292824828794669777880, 12548605618031712449080, 10503149036344831450720, 16720897871342537092640, 36938846812414975139060, 19331057323644281659280, 105019565527112718161840, 41949681834293080443380, 62264452187491310772740, 40733228602188519808960, 25005051341606512140040, 14667216781992288835760, 16368044417797019393120, 12605587766119330543160, 26745543266532299081720, 13228058620501697316440, 18191678276357438111360, 24217635507055386111280, 57491136798807216740920, 32315573753845386336370, 19686152106054280042520, 29593141192316587718560, 39131237355433864142860, 15465223821311498363680, 40214553346806042893960, 15444801019976739905260, 28038493759739796950180, 27146386245557814805480, 16372222572922679095090, 26815866185749234482920], [14304797280001150374375, 18164874413866157423120, 18467356972148719058740, 16197352388235019134280, 23240990820117821885480, 33966195766847847703360, 18664433673846208668560, 41545633017528056272480, 37332863583729446638960, 36107295962661475254160, 62428542494693844836720, 22222210551210749634820, 33589741484756610499120, 15120135791626465193080, 24540179096239421155460, 16029600060257556568340, 17027930835021912606920, 38017427213627454166760, 40957247483783066049320, 12522425760204132779360, 46405285702885110989440, 9676933988120480771560, 16406605088360359114640, 19344167787409887186680, 31952345179579448678240, 20991185797624615017080, 22469181502672214596160, 26448405743312369938040, 16235610739714398056170, 24614819020076934023380, 11686138148631191264680, 27520998170778351463280, 13095514674749847651340, 41144874651560714311540, 70882988814633851718520, 27013671182143854684440, 71263810308163882482640, 31767837513598986795770, 22311071173152285861220, 25866089420324817212260, 91376438677311095170130]]
private def p41_1TLit : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1048575, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 262144, 0, 4096, 0, 65536, 0, 0, 64, 0, 4, 0, 256, 1024, 524288, 8192, 131072, 0, 0, 0, 2048, 16384, 0, 0, 32768, 0, 0, 0, 0, 0, 32, 0, 0, 16, 2, 0, 0, 0, 128, 8, 512], [2, 524288, 0, 8192, 0, 131072, 0, 0, 128, 0, 8, 0, 512, 2048, 1, 16384, 262144, 0, 0, 0, 4096, 32768, 0, 0, 65536, 0, 0, 0, 0, 0, 64, 0, 0, 32, 4, 0, 0, 0, 256, 16, 1024], [0, 0, 65536, 0, 16, 0, 2048, 2, 0, 16384, 0, 64, 0, 0, 0, 0, 0, 4, 32768, 128, 0, 0, 8, 256, 0, 512, 1024, 0, 1, 524288, 0, 262144, 8192, 0, 0, 131072, 32, 4096, 0, 0, 0], [4, 1, 0, 16384, 0, 262144, 0, 0, 256, 0, 16, 0, 1024, 4096, 2, 32768, 524288, 0, 0, 0, 8192, 65536, 0, 0, 131072, 0, 0, 0, 0, 0, 128, 0, 0, 64, 8, 0, 0, 0, 512, 32, 2048], [128, 32, 0, 524288, 0, 8, 0, 0, 8192, 0, 512, 0, 32768, 131072, 64, 1, 16, 0, 0, 0, 262144, 2, 0, 0, 4, 0, 0, 0, 0, 0, 4096, 0, 0, 2048, 256, 0, 0, 0, 16384, 1024, 65536], [0, 0, 131072, 0, 32, 0, 4096, 4, 0, 32768, 0, 128, 0, 0, 0, 0, 0, 8, 65536, 256, 0, 0, 16, 512, 0, 1024, 2048, 0, 2, 1, 0, 524288, 16384, 0, 0, 262144, 64, 8192, 0, 0, 0], [0, 0, 1, 0, 256, 0, 32768, 32, 0, 262144, 0, 1024, 0, 0, 0, 0, 0, 64, 524288, 2048, 0, 0, 128, 4096, 0, 8192, 16384, 0, 16, 8, 0, 4, 131072, 0, 0, 2, 512, 65536, 0, 0, 0], [8, 2, 0, 32768, 0, 524288, 0, 0, 512, 0, 32, 0, 2048, 8192, 4, 65536, 1, 0, 0, 0, 16384, 131072, 0, 0, 262144, 0, 0, 0, 0, 0, 256, 0, 0, 128, 16, 0, 0, 0, 1024, 64, 4096], [32768, 8192, 0, 128, 0, 2048, 0, 0, 2, 0, 131072, 0, 8, 32, 16384, 256, 4096, 0, 0, 0, 64, 512, 0, 0, 1024, 0, 0, 0, 0, 0, 1, 0, 0, 524288, 65536, 0, 0, 0, 4, 262144, 16], [256, 64, 0, 1, 0, 16, 0, 0, 16384, 0, 1024, 0, 65536, 262144, 128, 2, 32, 0, 0, 0, 524288, 4, 0, 0, 8, 0, 0, 0, 0, 0, 8192, 0, 0, 4096, 512, 0, 0, 0, 32768, 2048, 131072], [0, 0, 16384, 0, 4, 0, 512, 524288, 0, 4096, 0, 16, 0, 0, 0, 0, 0, 1, 8192, 32, 0, 0, 2, 64, 0, 128, 256, 0, 262144, 131072, 0, 65536, 2048, 0, 0, 32768, 8, 1024, 0, 0, 0], [0, 0, 262144, 0, 64, 0, 8192, 8, 0, 65536, 0, 256, 0, 0, 0, 0, 0, 16, 131072, 512, 0, 0, 32, 1024, 0, 2048, 4096, 0, 4, 2, 0, 1, 32768, 0, 0, 524288, 128, 16384, 0, 0, 0], [0, 0, 4096, 0, 1, 0, 128, 131072, 0, 1024, 0, 4, 0, 0, 0, 0, 0, 262144, 2048, 8, 0, 0, 524288, 16, 0, 32, 64, 0, 65536, 32768, 0, 16384, 512, 0, 0, 8192, 2, 256, 0, 0, 0], [0, 0, 2, 0, 512, 0, 65536, 64, 0, 524288, 0, 2048, 0, 0, 0, 0, 0, 128, 1, 4096, 0, 0, 256, 8192, 0, 16384, 32768, 0, 32, 16, 0, 8, 262144, 0, 0, 4, 1024, 131072, 0, 0, 0], [0, 0, 8, 0, 2048, 0, 262144, 256, 0, 2, 0, 8192, 0, 0, 0, 0, 0, 512, 4, 16384, 0, 0, 1024, 32768, 0, 65536, 131072, 0, 128, 64, 0, 32, 1, 0, 0, 16, 4096, 524288, 0, 0, 0], [16, 4, 0, 65536, 0, 1, 0, 0, 1024, 0, 64, 0, 4096, 16384, 8, 131072, 2, 0, 0, 0, 32768, 262144, 0, 0, 524288, 0, 0, 0, 0, 0, 512, 0, 0, 256, 32, 0, 0, 0, 2048, 128, 8192], [0, 0, 512, 0, 131072, 0, 16, 16384, 0, 128, 0, 524288, 0, 0, 0, 0, 0, 32768, 256, 1, 0, 0, 65536, 2, 0, 4, 8, 0, 8192, 4096, 0, 2048, 64, 0, 0, 1024, 262144, 32, 0, 0, 0], [65536, 16384, 0, 256, 0, 4096, 0, 0, 4, 0, 262144, 0, 16, 64, 32768, 512, 8192, 0, 0, 0, 128, 1024, 0, 0, 2048, 0, 0, 0, 0, 0, 2, 0, 0, 1, 131072, 0, 0, 0, 8, 524288, 32], [0, 0, 32, 0, 8192, 0, 1, 1024, 0, 8, 0, 32768, 0, 0, 0, 0, 0, 2048, 16, 65536, 0, 0, 4096, 131072, 0, 262144, 524288, 0, 512, 256, 0, 128, 4, 0, 0, 64, 16384, 2, 0, 0, 0], [512, 128, 0, 2, 0, 32, 0, 0, 32768, 0, 2048, 0, 131072, 524288, 256, 4, 64, 0, 0, 0, 1, 8, 0, 0, 16, 0, 0, 0, 0, 0, 16384, 0, 0, 8192, 1024, 0, 0, 0, 65536, 4096, 262144], [524288, 131072, 0, 2048, 0, 32768, 0, 0, 32, 0, 2, 0, 128, 512, 262144, 4096, 65536, 0, 0, 0, 1024, 8192, 0, 0, 16384, 0, 0, 0, 0, 0, 16, 0, 0, 8, 1, 0, 0, 0, 64, 4, 256], [0, 0, 32768, 0, 8, 0, 1024, 1, 0, 8192, 0, 32, 0, 0, 0, 0, 0, 2, 16384, 64, 0, 0, 4, 128, 0, 256, 512, 0, 524288, 262144, 0, 131072, 4096, 0, 0, 65536, 16, 2048, 0, 0, 0], [64, 16, 0, 262144, 0, 4, 0, 0, 4096, 0, 256, 0, 16384, 65536, 32, 524288, 8, 0, 0, 0, 131072, 1, 0, 0, 2, 0, 0, 0, 0, 0, 2048, 0, 0, 1024, 128, 0, 0, 0, 8192, 512, 32768], [0, 0, 524288, 0, 128, 0, 16384, 16, 0, 131072, 0, 512, 0, 0, 0, 0, 0, 32, 262144, 1024, 0, 0, 64, 2048, 0, 4096, 8192, 0, 8, 4, 0, 2, 65536, 0, 0, 1, 256, 32768, 0, 0, 0], [16384, 4096, 0, 64, 0, 1024, 0, 0, 1, 0, 65536, 0, 4, 16, 8192, 128, 2048, 0, 0, 0, 32, 256, 0, 0, 512, 0, 0, 0, 0, 0, 524288, 0, 0, 262144, 32768, 0, 0, 0, 2, 131072, 8], [0, 0, 8192, 0, 2, 0, 256, 262144, 0, 2048, 0, 8, 0, 0, 0, 0, 0, 524288, 4096, 16, 0, 0, 1, 32, 0, 64, 128, 0, 131072, 65536, 0, 32768, 1024, 0, 0, 16384, 4, 512, 0, 0, 0], [0, 0, 2048, 0, 524288, 0, 64, 65536, 0, 512, 0, 2, 0, 0, 0, 0, 0, 131072, 1024, 4, 0, 0, 262144, 8, 0, 16, 32, 0, 32768, 16384, 0, 8192, 256, 0, 0, 4096, 1, 128, 0, 0, 0], [0, 0, 4, 0, 1024, 0, 131072, 128, 0, 1, 0, 4096, 0, 0, 0, 0, 0, 256, 2, 8192, 0, 0, 512, 16384, 0, 32768, 65536, 0, 64, 32, 0, 16, 524288, 0, 0, 8, 2048, 262144, 0, 0, 0], [0, 0, 256, 0, 65536, 0, 8, 8192, 0, 64, 0, 262144, 0, 0, 0, 0, 0, 16384, 128, 524288, 0, 0, 32768, 1, 0, 2, 4, 0, 4096, 2048, 0, 1024, 32, 0, 0, 512, 131072, 16, 0, 0, 0], [0, 0, 16, 0, 4096, 0, 524288, 512, 0, 4, 0, 16384, 0, 0, 0, 0, 0, 1024, 8, 32768, 0, 0, 2048, 65536, 0, 131072, 262144, 0, 256, 128, 0, 64, 2, 0, 0, 32, 8192, 1, 0, 0, 0], [262144, 65536, 0, 1024, 0, 16384, 0, 0, 16, 0, 1, 0, 64, 256, 131072, 2048, 32768, 0, 0, 0, 512, 4096, 0, 0, 8192, 0, 0, 0, 0, 0, 8, 0, 0, 4, 524288, 0, 0, 0, 32, 2, 128], [32, 8, 0, 131072, 0, 2, 0, 0, 2048, 0, 128, 0, 8192, 32768, 16, 262144, 4, 0, 0, 0, 65536, 524288, 0, 0, 1, 0, 0, 0, 0, 0, 1024, 0, 0, 512, 64, 0, 0, 0, 4096, 256, 16384], [8192, 2048, 0, 32, 0, 512, 0, 0, 524288, 0, 32768, 0, 2, 8, 4096, 64, 1024, 0, 0, 0, 16, 128, 0, 0, 256, 0, 0, 0, 0, 0, 262144, 0, 0, 131072, 16384, 0, 0, 0, 1, 65536, 4], [0, 0, 1024, 0, 262144, 0, 32, 32768, 0, 256, 0, 1, 0, 0, 0, 0, 0, 65536, 512, 2, 0, 0, 131072, 4, 0, 8, 16, 0, 16384, 8192, 0, 4096, 128, 0, 0, 2048, 524288, 64, 0, 0, 0], [0, 0, 128, 0, 32768, 0, 4, 4096, 0, 32, 0, 131072, 0, 0, 0, 0, 0, 8192, 64, 262144, 0, 0, 16384, 524288, 0, 1, 2, 0, 2048, 1024, 0, 512, 16, 0, 0, 256, 65536, 8, 0, 0, 0], [131072, 32768, 0, 512, 0, 8192, 0, 0, 8, 0, 524288, 0, 32, 128, 65536, 1024, 16384, 0, 0, 0, 256, 2048, 0, 0, 4096, 0, 0, 0, 0, 0, 4, 0, 0, 2, 262144, 0, 0, 0, 16, 1, 64], [4096, 1024, 0, 16, 0, 256, 0, 0, 262144, 0, 16384, 0, 1, 4, 2048, 32, 512, 0, 0, 0, 8, 64, 0, 0, 128, 0, 0, 0, 0, 0, 131072, 0, 0, 65536, 8192, 0, 0, 0, 524288, 32768, 2], [0, 0, 64, 0, 16384, 0, 2, 2048, 0, 16, 0, 65536, 0, 0, 0, 0, 0, 4096, 32, 131072, 0, 0, 8192, 262144, 0, 524288, 1, 0, 1024, 512, 0, 256, 8, 0, 0, 128, 32768, 4, 0, 0, 0], [2048, 512, 0, 8, 0, 128, 0, 0, 131072, 0, 8192, 0, 524288, 2, 1024, 16, 256, 0, 0, 0, 4, 32, 0, 0, 64, 0, 0, 0, 0, 0, 65536, 0, 0, 32768, 4096, 0, 0, 0, 262144, 16384, 1], [1024, 256, 0, 4, 0, 64, 0, 0, 65536, 0, 4096, 0, 262144, 1, 512, 8, 128, 0, 0, 0, 2, 16, 0, 0, 32, 0, 0, 0, 0, 0, 32768, 0, 0, 16384, 2048, 0, 0, 0, 131072, 8192, 524288]]
private def p41_rs3Lit : List ℕ := [67304825663927601261558970805226125, 70780099608786795593616563134056125, 73710558749692840598856858239586125, 76713263502884099107559937797946125, 130428605734730307697109171162016125, 81670134454085987576069422813236125, 82722249243220361718215039810970125, 69223888034271280164721139005770125, 78616882266995621529597961079586125, 69931802227207564973846217279066125, 76592372165268979575937910789946125, 79902074311012644080456837718336125, 83434036963657158800500471265706125, 65644841309740837782462950212476125, 71822036636951746477654626619440125, 69464207840196108468200569560150125, 115173643972057595389123012586610125, 67996362198673932161517873017946125, 64892450231112640921374644355030125, 74960357579570303943777141954810125, 77941743017277853277117724107370125, 71244532490204713083249206266716125, 84437206551820393306292749050750125, 74529496163669425262325609948306125, 66459972266880439020621919845030125, 70459881259658781311911618528140125, 71746117233887069164584616798326125, 151259094625592324648424467867765625, 81615978801922999500184977773226125, 67332214776884911681964585247990125, 70405557723931467263321959300155125, 65867710516815798458757940569831125, 75540986691119698805685388055850125, 65350640354178143633354876757516125, 67864561691154158954784812480070125, 76012976100083000414593246261110125, 68402957978102964167467970008267625, 72966642289553670597579866058771125, 67215242382966359385711506821260125, 80080644349484476023440111064637625, 74075392579476401832160494562140125]
private def p41_rs4Lit : List ℕ := [47383146403514287320619859694882660891296220625, 50942773574405567391121024843577941989112020625, 49119820565009319783631280673121102161062620625, 54310219456630648242507613234695775682558670625, 67199083973326590579406963742645538840883045625, 51005458221062884506459211949137223961657570625, 49894379059588879934477698326357715606095910625, 48794812404576303482830041916048966814318410625, 49403910570809682195675135606216524695853070625, 48565413393865089439039670261536267212137920625, 48936093004273689236346075363076460898823545625, 50527996221185646821637674346355700552878870625, 50180569158257863487289781346878201962900645625, 47499262926296209231702097246099210564043720625, 47627374390367475133372439234659283783033160625, 47148583272093424128651326692943677685830260625, 62436097610928535249022153509722655257904860625, 48695230066591038587406595408713134167119220625, 45737082199875541424034958963154925921171010625, 48605514808672132092625030612386136757149060625, 50782138095153905238467287038008609346087210625, 50440933836524609447572344855526580790842370625, 50797561805267591826796541985297239971909210625, 51614956003515530908982467968679909428856570625, 58880106670605457152906691092527903952972060625, 49999179362683071833885513902383140472519610625, 49406155181797434224535964083573752350985020625, 74002297274542490857078861845812254995737578125, 52741888354922732000804605096046891787221020625, 46616287719952510498331971865081701619594110625, 46689509439411146660480088857142310142996685625, 49522761897998122942376404576931090534563945625, 49951174696283672979571597632967172877771460625, 46657223923810346328599875418491238349120870625, 44738151788916293268362145916010129628963210625, 52847696422153200785877414133348927738562560625, 46795605913848818161092140529337786059269448125, 50858060513747659714664942359720791448970845625, 47003188419928654957995557825066150398149360625, 50699182034572798154998777266170180758355198125, 48323138570583294938484138780298007058915098125]

private theorem p41_mod : modMatList 41 20 21 = p41_1Lit := rfl
private theorem p41_len1 : checkLenNat 41 p41_1Lit = true := rfl
private theorem p41_len2 : checkLenNat 41 p41_2Lit = true := rfl
private theorem p41_len3 : checkLenNat 41 p41_3Lit = true := rfl
private theorem p41_len4 : checkLenNat 41 p41_4Lit = true := rfl
private theorem p41_t1 : checkTransNat 41 p41_1Lit p41_1TLit = true := rfl
private theorem p41_t2 : checkTransNat 41 p41_2Lit p41_2TLit = true := rfl
private theorem p41_m2 : checkMatMulNat 41 p41_1Lit p41_1TLit p41_2Lit = true := rfl
private theorem p41_m3 : checkMatMulNat 41 p41_2Lit p41_1TLit p41_3Lit = true := rfl
private theorem p41_m4 : checkMatMulNat 41 p41_2Lit p41_2TLit p41_4Lit = true := rfl
private theorem p41_rs3_chk : checkRowTotalsSqNat 41 p41_3Lit p41_rs3Lit = true := rfl
private theorem p41_rs4_chk : checkRowTotalsSqNat 41 p41_4Lit p41_rs4Lit = true := rfl
private theorem p41_rs3_len : p41_rs3Lit.length = 41 := rfl
private theorem p41_rs4_len : p41_rs4Lit.length = 41 := rfl
private theorem p41_tot3 : p41_rs3Lit.foldl (· + ·) 0 = 3171794242538709457615692966581140625 := rfl
private theorem p41_tot4 : p41_rs4Lit.foldl (· + ·) 0 = 2083380019207550151149721966000630875118193265625 := rfl

private def p43_1Lit : List (List ℕ) := [[0, 1, 2, 0, 4, 0, 0, 0, 8, 0, 0, 4096, 0, 0, 0, 0, 16, 0, 0, 0, 0, 64, 8192, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 32, 0, 0, 1024, 0, 0, 0, 512, 0, 256, 128], [0, 4096, 8192, 0, 1, 0, 0, 0, 2, 0, 0, 1024, 0, 0, 0, 0, 4, 0, 0, 0, 0, 16, 2048, 0, 0, 0, 0, 512, 0, 0, 0, 0, 8, 0, 0, 256, 0, 0, 0, 128, 0, 64, 32], [0, 0, 0, 0, 0, 0, 0, 1, 0, 32, 0, 0, 0, 8, 2, 512, 0, 2048, 64, 0, 0, 0, 0, 0, 0, 8192, 16, 0, 4, 256, 1024, 0, 0, 0, 4096, 0, 128, 0, 0, 0, 0, 0, 0], [0, 0, 0, 512, 0, 8192, 1024, 0, 0, 0, 1, 0, 2048, 0, 0, 0, 0, 0, 0, 32, 2, 0, 0, 256, 4096, 0, 0, 0, 0, 0, 0, 16, 0, 128, 0, 0, 0, 8, 64, 0, 4, 0, 0], [0, 0, 0, 0, 0, 0, 0, 2048, 0, 4, 0, 0, 0, 1, 4096, 64, 0, 256, 8, 0, 0, 0, 0, 0, 0, 1024, 2, 0, 8192, 32, 128, 0, 0, 0, 512, 0, 16, 0, 0, 0, 0, 0, 0], [0, 1024, 2048, 0, 4096, 0, 0, 0, 8192, 0, 0, 256, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 512, 0, 0, 0, 0, 128, 0, 0, 0, 0, 2, 0, 0, 64, 0, 0, 0, 32, 0, 16, 8], [0, 0, 0, 16, 0, 256, 32, 0, 0, 0, 512, 0, 64, 0, 0, 0, 0, 0, 0, 1, 1024, 0, 0, 8, 128, 0, 0, 0, 0, 0, 0, 8192, 0, 4, 0, 0, 0, 4096, 2, 0, 2048, 0, 0], [0, 2, 4, 0, 8, 0, 0, 0, 16, 0, 0, 8192, 0, 0, 0, 0, 32, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 4096, 0, 0, 0, 0, 64, 0, 0, 2048, 0, 0, 0, 1024, 0, 512, 256], [0, 0, 0, 0, 0, 0, 0, 2, 0, 64, 0, 0, 0, 16, 4, 1024, 0, 4096, 128, 0, 0, 0, 0, 0, 0, 1, 32, 0, 8, 512, 2048, 0, 0, 0, 8192, 0, 256, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 4096, 0, 8, 0, 0, 0, 2, 8192, 128, 0, 512, 16, 0, 0, 0, 0, 0, 0, 2048, 4, 0, 1, 64, 256, 0, 0, 0, 1024, 0, 32, 0, 0, 0, 0, 0, 0], [0, 0, 0, 32, 0, 512, 64, 0, 0, 0, 1024, 0, 128, 0, 0, 0, 0, 0, 0, 2, 2048, 0, 0, 16, 256, 0, 0, 0, 0, 0, 0, 1, 0, 8, 0, 0, 0, 8192, 4, 0, 4096, 0, 0], [0, 0, 0, 0, 0, 0, 0, 4, 0, 128, 0, 0, 0, 32, 8, 2048, 0, 8192, 256, 0, 0, 0, 0, 0, 0, 2, 64, 0, 16, 1024, 4096, 0, 0, 0, 1, 0, 512, 0, 0, 0, 0, 0, 0], [0, 0, 0, 64, 0, 1024, 128, 0, 0, 0, 2048, 0, 256, 0, 0, 0, 0, 0, 0, 4, 4096, 0, 0, 32, 512, 0, 0, 0, 0, 0, 0, 2, 0, 16, 0, 0, 0, 1, 8, 0, 8192, 0, 0], [0, 0, 0, 128, 0, 2048, 256, 0, 0, 0, 4096, 0, 512, 0, 0, 0, 0, 0, 0, 8, 8192, 0, 0, 64, 1024, 0, 0, 0, 0, 0, 0, 4, 0, 32, 0, 0, 0, 2, 16, 0, 1, 0, 0], [16383, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 16, 2, 0, 0, 0, 32, 0, 4, 0, 0, 0, 0, 0, 0, 1024, 64, 0, 0, 8192, 8, 0, 0, 0, 0, 0, 0, 512, 0, 4096, 0, 0, 0, 256, 2048, 0, 128, 0, 0], [0, 0, 0, 8192, 0, 8, 1, 0, 0, 0, 16, 0, 2, 0, 0, 0, 0, 0, 0, 512, 32, 0, 0, 4096, 4, 0, 0, 0, 0, 0, 0, 256, 0, 2048, 0, 0, 0, 128, 1024, 0, 64, 0, 0], [0, 0, 0, 0, 0, 0, 0, 512, 0, 1, 0, 0, 0, 4096, 1024, 16, 0, 64, 2, 0, 0, 0, 0, 0, 0, 256, 8192, 0, 2048, 8, 32, 0, 0, 0, 128, 0, 4, 0, 0, 0, 0, 0, 0], [0, 0, 0, 4096, 0, 4, 8192, 0, 0, 0, 8, 0, 1, 0, 0, 0, 0, 0, 0, 256, 16, 0, 0, 2048, 2, 0, 0, 0, 0, 0, 0, 128, 0, 1024, 0, 0, 0, 64, 512, 0, 32, 0, 0], [0, 0, 0, 0, 0, 0, 0, 32, 0, 1024, 0, 0, 0, 256, 64, 1, 0, 4, 2048, 0, 0, 0, 0, 0, 0, 16, 512, 0, 128, 8192, 2, 0, 0, 0, 8, 0, 4096, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 256, 0, 8192, 0, 0, 0, 2048, 512, 8, 0, 32, 1, 0, 0, 0, 0, 0, 0, 128, 4096, 0, 1024, 4, 16, 0, 0, 0, 64, 0, 2, 0, 0, 0, 0, 0, 0], [0, 256, 512, 0, 1024, 0, 0, 0, 2048, 0, 0, 64, 0, 0, 0, 0, 4096, 0, 0, 0, 0, 1, 128, 0, 0, 0, 0, 32, 0, 0, 0, 0, 8192, 0, 0, 16, 0, 0, 0, 8, 0, 4, 2], [0, 0, 0, 2048, 0, 2, 4096, 0, 0, 0, 4, 0, 8192, 0, 0, 0, 0, 0, 0, 128, 8, 0, 0, 1024, 1, 0, 0, 0, 0, 0, 0, 64, 0, 512, 0, 0, 0, 32, 256, 0, 16, 0, 0], [0, 8, 16, 0, 32, 0, 0, 0, 64, 0, 0, 2, 0, 0, 0, 0, 128, 0, 0, 0, 0, 512, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 256, 0, 0, 8192, 0, 0, 0, 4096, 0, 2048, 1024], [0, 0, 0, 0, 0, 0, 0, 16, 0, 512, 0, 0, 0, 128, 32, 8192, 0, 2, 1024, 0, 0, 0, 0, 0, 0, 8, 256, 0, 64, 4096, 1, 0, 0, 0, 4, 0, 2048, 0, 0, 0, 0, 0, 0], [0, 0, 0, 4, 0, 64, 8, 0, 0, 0, 128, 0, 16, 0, 0, 0, 0, 0, 0, 4096, 256, 0, 0, 2, 32, 0, 0, 0, 0, 0, 0, 2048, 0, 1, 0, 0, 0, 1024, 8192, 0, 512, 0, 0], [0, 0, 0, 0, 0, 0, 0, 128, 0, 4096, 0, 0, 0, 1024, 256, 4, 0, 16, 8192, 0, 0, 0, 0, 0, 0, 64, 2048, 0, 512, 2, 8, 0, 0, 0, 32, 0, 1, 0, 0, 0, 0, 0, 0], [0, 32, 64, 0, 128, 0, 0, 0, 256, 0, 0, 8, 0, 0, 0, 0, 512, 0, 0, 0, 0, 2048, 16, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1024, 0, 0, 2, 0, 0, 0, 1, 0, 8192, 4096], [0, 128, 256, 0, 512, 0, 0, 0, 1024, 0, 0, 32, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 8192, 64, 0, 0, 0, 0, 16, 0, 0, 0, 0, 4096, 0, 0, 8, 0, 0, 0, 4, 0, 2, 1], [0, 8192, 1, 0, 2, 0, 0, 0, 4, 0, 0, 2048, 0, 0, 0, 0, 8, 0, 0, 0, 0, 32, 4096, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 16, 0, 0, 512, 0, 0, 0, 256, 0, 128, 64], [0, 0, 0, 1024, 0, 1, 2048, 0, 0, 0, 2, 0, 4096, 0, 0, 0, 0, 0, 0, 64, 4, 0, 0, 512, 8192, 0, 0, 0, 0, 0, 0, 32, 0, 256, 0, 0, 0, 16, 128, 0, 8, 0, 0], [0, 2048, 4096, 0, 8192, 0, 0, 0, 1, 0, 0, 512, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8, 1024, 0, 0, 0, 0, 256, 0, 0, 0, 0, 4, 0, 0, 128, 0, 0, 0, 64, 0, 32, 16], [0, 4, 8, 0, 16, 0, 0, 0, 32, 0, 0, 1, 0, 0, 0, 0, 64, 0, 0, 0, 0, 256, 2, 0, 0, 0, 0, 8192, 0, 0, 0, 0, 128, 0, 0, 4096, 0, 0, 0, 2048, 0, 1024, 512], [0, 0, 0, 0, 0, 0, 0, 8192, 0, 16, 0, 0, 0, 4, 1, 256, 0, 1024, 32, 0, 0, 0, 0, 0, 0, 4096, 8, 0, 2, 128, 512, 0, 0, 0, 2048, 0, 64, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 8, 0, 256, 0, 0, 0, 64, 16, 4096, 0, 1, 512, 0, 0, 0, 0, 0, 0, 4, 128, 0, 32, 2048, 8192, 0, 0, 0, 2, 0, 1024, 0, 0, 0, 0, 0, 0], [0, 0, 0, 256, 0, 4096, 512, 0, 0, 0, 8192, 0, 1024, 0, 0, 0, 0, 0, 0, 16, 1, 0, 0, 128, 2048, 0, 0, 0, 0, 0, 0, 8, 0, 64, 0, 0, 0, 4, 32, 0, 2, 0, 0], [0, 0, 0, 2, 0, 32, 4, 0, 0, 0, 64, 0, 8, 0, 0, 0, 0, 0, 0, 2048, 128, 0, 0, 1, 16, 0, 0, 0, 0, 0, 0, 1024, 0, 8192, 0, 0, 0, 512, 4096, 0, 256, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1024, 0, 2, 0, 0, 0, 8192, 2048, 32, 0, 128, 4, 0, 0, 0, 0, 0, 0, 512, 1, 0, 4096, 16, 64, 0, 0, 0, 256, 0, 8, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 64, 0, 2048, 0, 0, 0, 512, 128, 2, 0, 8, 4096, 0, 0, 0, 0, 0, 0, 32, 1024, 0, 256, 1, 4, 0, 0, 0, 16, 0, 8192, 0, 0, 0, 0, 0, 0], [0, 512, 1024, 0, 2048, 0, 0, 0, 4096, 0, 0, 128, 0, 0, 0, 0, 8192, 0, 0, 0, 0, 2, 256, 0, 0, 0, 0, 64, 0, 0, 0, 0, 1, 0, 0, 32, 0, 0, 0, 16, 0, 8, 4], [0, 16, 32, 0, 64, 0, 0, 0, 128, 0, 0, 4, 0, 0, 0, 0, 256, 0, 0, 0, 0, 1024, 8, 0, 0, 0, 0, 2, 0, 0, 0, 0, 512, 0, 0, 1, 0, 0, 0, 8192, 0, 4096, 2048], [0, 0, 0, 8, 0, 128, 16, 0, 0, 0, 256, 0, 32, 0, 0, 0, 0, 0, 0, 8192, 512, 0, 0, 4, 64, 0, 0, 0, 0, 0, 0, 4096, 0, 2, 0, 0, 0, 2048, 1, 0, 1024, 0, 0], [0, 64, 128, 0, 256, 0, 0, 0, 512, 0, 0, 16, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 4096, 32, 0, 0, 0, 0, 8, 0, 0, 0, 0, 2048, 0, 0, 4, 0, 0, 0, 2, 0, 1, 8192]]
private def p43_2Lit : List (List ℕ) := [[0, 356480, 712960, 17172480, 1409537, 4243584, 34082832, 24594, 2819074, 524880, 8487168, 89120, 68165664, 131220, 49188, 8398080, 5638148, 33592320, 1049760, 3170304, 198144, 4727888, 178240, 8586240, 2121792, 28680, 262440, 306688, 98376, 4199040, 16796160, 1585152, 2888200, 4293120, 79872, 153344, 2099520, 792576, 2146560, 76672, 396288, 16814528, 9455776], [0, 16865312, 33730624, 4293120, 356480, 1060896, 8520708, 14340, 712960, 393348, 2121792, 4216328, 17041416, 98337, 28680, 6293568, 1425920, 25174272, 786696, 792576, 49536, 1247504, 8432656, 2146560, 530448, 67111938, 196674, 2173696, 57360, 3146784, 12587136, 396288, 754816, 1073280, 33572352, 1086848, 1573392, 198144, 536640, 543424, 99072, 4465760, 2495008], [32766, 2097666, 1284, 1345280, 2568, 554240, 2690560, 1214464, 5136, 1116416, 1108480, 532608, 4332608, 8667200, 2428928, 16814144, 10272, 151808, 2232832, 34422848, 2216960, 41088, 1048833, 4866688, 8665216, 607232, 17334400, 266304, 4333600, 8407072, 33628288, 17211424, 20544, 3481856, 303616, 133152, 4203536, 8605712, 68845696, 66576, 4302856, 33288, 16644], [0, 8423488, 16846976, 409632, 33693952, 6554112, 819264, 1127936, 67125776, 2279440, 4720128, 2105872, 1638528, 635392, 158848, 33587632, 42016, 140992, 4526114, 25602, 9440256, 168064, 4211744, 204816, 3277056, 563968, 1139720, 1052936, 317696, 17055944, 70496, 8400897, 84032, 102408, 281984, 2623492, 9052228, 4208640, 51204, 1344512, 18880512, 672256, 336128], [67104768, 1314816, 2105376, 168160, 4210752, 69280, 336320, 151808, 8421504, 139552, 138560, 17104896, 541576, 1083400, 303616, 2101768, 16843008, 18976, 279104, 4302856, 277120, 67372032, 657408, 608336, 1083152, 75904, 2166800, 8552448, 541700, 1050884, 4203536, 2151428, 33686016, 435232, 37952, 4276224, 525442, 1075714, 8605712, 2138112, 537857, 1069056, 534528], [0, 4216328, 8432656, 1073280, 89120, 265224, 2130177, 8408064, 178240, 638976, 530448, 1054082, 4260354, 159744, 16816128, 10223616, 356480, 40894464, 1277952, 198144, 12384, 311876, 2108164, 536640, 132612, 20980224, 319488, 543424, 33632256, 5111808, 20447232, 99072, 188704, 268320, 77594880, 271712, 2555904, 49536, 134160, 135856, 24768, 1116440, 623752], [0, 17072192, 34144384, 29184, 68288768, 466944, 58368, 4491424, 2368000, 8467520, 671760, 4268048, 116736, 35669264, 8917316, 1188869, 541952, 561428, 158848, 1824, 1343520, 2167808, 8536096, 14592, 233472, 2245712, 4233760, 2134024, 17834632, 602626, 280714, 263040, 1083904, 7296, 1122856, 1132544, 317696, 4325568, 3648, 17342464, 2687040, 8671232, 4335616], [0, 712960, 1425920, 792576, 2819074, 8454402, 1060896, 49188, 5638148, 1049760, 16908804, 178240, 2121792, 262440, 98376, 16796160, 11276296, 67184640, 2099520, 4243584, 265224, 9455776, 356480, 396288, 4227201, 57360, 524880, 613376, 196752, 8398080, 33592320, 2121792, 5776400, 198144, 159744, 306688, 4199040, 1060896, 99072, 153344, 530448, 33629056, 18911552], [65532, 4195332, 2568, 2625028, 5136, 59968, 5250056, 2428928, 10272, 2232832, 119936, 1065216, 8403088, 17334400, 4857856, 33628288, 20544, 303616, 4465664, 1740928, 239872, 82176, 2097666, 9700610, 16806176, 1214464, 34668800, 532608, 8667200, 16814144, 67256576, 870464, 41088, 6947329, 607232, 266304, 8407072, 435232, 3481856, 133152, 217616, 66576, 33288], [134209536, 532608, 16704, 336320, 33408, 138560, 672640, 303616, 66816, 279104, 277120, 33685536, 1083152, 2166800, 607232, 4203536, 133632, 37952, 558208, 8605712, 554240, 534528, 266304, 1216672, 2166304, 151808, 4333600, 16842768, 1083400, 2101768, 8407072, 4302856, 267264, 870464, 75904, 8421384, 1050884, 2151428, 17211424, 4210692, 1075714, 2105346, 1052673], [0, 592000, 1184000, 58368, 2368000, 933888, 116736, 8982848, 4719617, 16935040, 1343520, 148000, 233472, 71338528, 17834632, 2377738, 1051138, 1122856, 317696, 3648, 2687040, 4204552, 296000, 29184, 466944, 4491424, 8467520, 74000, 35669264, 1205252, 561428, 526080, 2102276, 14592, 2245712, 168064, 635392, 8651136, 7296, 33636416, 5374080, 16818208, 8409104], [131064, 8390664, 5136, 5250056, 10272, 119936, 10500112, 4726792, 20544, 271616, 239872, 2130432, 16806176, 33620288, 9453584, 151808, 41088, 590849, 543232, 3481856, 479744, 164352, 4195332, 19401220, 33612352, 2363396, 67240576, 1065216, 16810144, 75904, 303616, 1740928, 82176, 13894658, 1181698, 532608, 37952, 870464, 6963712, 266304, 435232, 133152, 66576], [0, 1184000, 2368000, 116736, 4736000, 1867776, 233472, 1189504, 9439234, 33837314, 2687040, 296000, 466944, 8467520, 2116880, 4231220, 2102276, 148688, 569860, 7296, 5374080, 8409104, 592000, 58368, 933888, 594752, 16918657, 148000, 4233760, 2148376, 74344, 1052160, 4204552, 29184, 297376, 336128, 1139720, 17302272, 14592, 67272832, 10748160, 33636416, 16818208], [0, 2105872, 4211744, 233472, 8423488, 3735552, 466944, 2379008, 16781444, 67674628, 5374080, 526468, 933888, 16935040, 4233760, 8462440, 10504, 297376, 1139720, 14592, 10748160, 42016, 1052936, 116736, 1867776, 1189504, 33837314, 263234, 8467520, 4296752, 148688, 2104320, 21008, 58368, 594752, 655873, 2279440, 34604544, 29184, 336128, 21496320, 168064, 84032], [0, 16383, 32766, 0, 65532, 0, 0, 0, 131064, 0, 0, 67104768, 0, 0, 0, 0, 262128, 0, 0, 0, 0, 1048512, 134209536, 0, 0, 0, 0, 33552384, 0, 0, 0, 0, 524256, 0, 0, 16776192, 0, 0, 0, 8388096, 0, 4194048, 2097024], [0, 1132544, 2265088, 1824, 4530176, 29184, 3648, 33996928, 672256, 5837312, 41985, 283136, 7296, 3556352, 889088, 1127936, 1082384, 4249616, 10626112, 114, 83970, 4329536, 566272, 912, 14592, 16998464, 2918656, 141568, 1778176, 8952064, 2124808, 16440, 2164768, 456, 8499232, 67175552, 21252224, 270348, 228, 34636288, 167940, 17318144, 8659072], [0, 566272, 1132544, 4194960, 2265088, 67119360, 8389920, 16998464, 336128, 2918656, 29184, 141568, 16779840, 1778176, 444544, 563968, 541192, 2124808, 5313056, 262185, 58368, 2164768, 283136, 2097480, 33559680, 8499232, 1459328, 70784, 889088, 4476032, 1062404, 139284, 1082384, 1048740, 4249616, 33587776, 10626112, 200706, 524370, 17318144, 116736, 8659072, 4329536], [16776192, 328704, 526344, 566296, 1052688, 8405416, 1132592, 1086464, 2105376, 33587272, 16810832, 4276224, 2232418, 8658946, 2172928, 558208, 4210752, 135808, 67174544, 1108480, 33621664, 16843008, 164352, 414212, 4464836, 543232, 17317892, 2138112, 4329473, 279104, 1116416, 554240, 8421504, 239872, 271616, 1069056, 139552, 277120, 2216960, 534528, 138560, 267264, 133632], [0, 283136, 566272, 2228544, 1132544, 35656704, 4457088, 8499232, 168064, 1459328, 4208640, 70784, 8914176, 889088, 222272, 281984, 270596, 1062404, 2656528, 139284, 8417280, 1082384, 141568, 1114272, 17828352, 4249616, 729664, 35392, 444544, 2238016, 531202, 67174410, 541192, 557136, 2124808, 16793888, 5313056, 33652737, 278568, 8659072, 16834560, 4329536, 2164768], [1048512, 67125312, 41088, 8431681, 82176, 664594, 16863362, 4261952, 164352, 2107396, 1329188, 17043456, 174340, 543232, 8523904, 165952, 328704, 532744, 4214792, 8981632, 2658376, 1314816, 33562656, 4224032, 348680, 2130976, 1086464, 8521728, 271616, 82976, 331904, 4490816, 657408, 35664400, 1065488, 4260864, 41488, 2245408, 17963264, 2130432, 1122704, 1065216, 532608], [8388096, 164352, 263172, 283148, 526344, 4202708, 566296, 34095616, 1052688, 16859168, 8405416, 2138112, 1116209, 4345856, 68191232, 1327616, 2105376, 4261952, 33718336, 554240, 16810832, 8421504, 82176, 207106, 2232418, 17047808, 8691712, 1069056, 2172928, 663808, 2655232, 277120, 4210752, 119936, 8523904, 534528, 331904, 138560, 1108480, 267264, 69280, 133632, 66816], [0, 1086848, 2173696, 33820704, 153344, 99072, 536640, 2102016, 306688, 159744, 198144, 271712, 1073280, 39936, 4204032, 2555904, 613376, 10223616, 319488, 2146560, 134160, 2174993, 543424, 16910352, 49536, 5245056, 79872, 67240624, 8408064, 1277952, 5111808, 1073280, 1095688, 8455176, 19398720, 33620312, 638976, 536640, 4227588, 16810156, 268320, 8667206, 4349986], [0, 141568, 283136, 1638528, 566272, 26216448, 3277056, 4249616, 84032, 729664, 18880512, 35392, 6554112, 444544, 111136, 140992, 135298, 531202, 1328264, 102408, 37761024, 541192, 70784, 819264, 13108224, 2124808, 364832, 17696, 222272, 1119008, 265601, 33603588, 270596, 409632, 1062404, 8396944, 2656528, 16834560, 204816, 4329536, 75522048, 2164768, 1082384], [0, 2327584, 4655168, 3170304, 9179272, 33817608, 4243584, 65688, 18358544, 4992, 67635216, 581896, 8487168, 1248, 131376, 79872, 36717088, 319488, 9984, 16974336, 1060896, 4270720, 1163792, 1585152, 16908804, 163908, 2496, 2387972, 262752, 39936, 159744, 8487168, 6329408, 792576, 606210, 1193986, 19968, 4243584, 396288, 596993, 2121792, 306688, 8541440], [524256, 33562656, 20544, 4224032, 41088, 463361, 8448064, 2130976, 82176, 1053698, 926722, 8521728, 119936, 271616, 4261952, 82976, 164352, 266372, 2107396, 12878912, 1853444, 657408, 16781328, 69216784, 239872, 1065488, 543232, 4260864, 135808, 41488, 165952, 6439456, 328704, 51384584, 532744, 2130432, 20744, 3219728, 25757824, 1065216, 1609864, 532608, 266304], [0, 4268048, 8536096, 7296, 17072192, 116736, 14592, 1778176, 592000, 23087120, 167940, 1067012, 29184, 14159876, 3539969, 317696, 135488, 222272, 41980192, 456, 335880, 541952, 2134024, 3648, 58368, 889088, 11543560, 533506, 7079938, 33711232, 111136, 65760, 270976, 1824, 444544, 283136, 83960384, 1081392, 912, 4335616, 671760, 2167808, 1083904], [4194048, 82176, 131586, 33693958, 263172, 2134120, 67387916, 17047808, 526344, 8429584, 4268240, 1069056, 566296, 2172928, 34095616, 663808, 1052688, 2130976, 16859168, 2374144, 8536480, 4210752, 41088, 16879745, 1132592, 8523904, 4345856, 534528, 1086464, 331904, 1327616, 1187072, 2105376, 8448064, 4261952, 267264, 165952, 593536, 4748288, 133632, 296768, 66816, 33408], [0, 922240, 1844480, 4293120, 3164704, 1060896, 198144, 262752, 6329408, 19968, 2121792, 230560, 396288, 4992, 525504, 319488, 12658816, 1277952, 39936, 67373088, 4210818, 17050114, 461120, 2146560, 530448, 655632, 9984, 8503376, 1051008, 159744, 638976, 33686544, 25301249, 1073280, 2424840, 4251688, 79872, 16843272, 536640, 2125844, 8421636, 1095688, 34100228], [0, 2640448, 5280896, 16910352, 8464768, 49536, 268320, 1051008, 16929536, 79872, 99072, 660112, 536640, 19968, 2102016, 1277952, 33859072, 5111808, 159744, 1073280, 67080, 1095688, 1320224, 8455176, 24768, 2622528, 39936, 33882440, 4204032, 638976, 2555904, 536640, 67652612, 4227588, 9699360, 16941220, 319488, 268320, 2113794, 8470610, 134160, 4366369, 2191376], [0, 33730624, 67461248, 8586240, 712960, 2121792, 17041416, 12297, 1425920, 262440, 4243584, 8432656, 34082832, 65610, 24594, 4199040, 2851840, 16796160, 524880, 1585152, 99072, 2495008, 16865312, 4293120, 1060896, 14340, 131220, 4347392, 49188, 2099520, 8398080, 792576, 1509632, 2146560, 39936, 2173696, 1049760, 396288, 1073280, 1086848, 198144, 8931520, 4990016], [0, 70784, 141568, 819264, 283136, 13108224, 1638528, 2255872, 42016, 4558880, 9440256, 17696, 3277056, 1270784, 317696, 67175264, 67649, 281984, 9052228, 51204, 18880512, 270596, 35392, 409632, 6554112, 1127936, 2279440, 8848, 635392, 34111888, 140992, 16801794, 135298, 204816, 563968, 4198472, 18104456, 8417280, 102408, 2164768, 37761024, 1082384, 541192], [0, 8432656, 16865312, 2146560, 178240, 530448, 4260354, 16783362, 356480, 229440, 1060896, 2108164, 8520708, 57360, 33566724, 3671040, 712960, 14684160, 458880, 396288, 24768, 623752, 4216328, 1073280, 265224, 41944065, 114720, 1086848, 67133448, 1835520, 7342080, 198144, 377408, 536640, 20980224, 543424, 917760, 99072, 268320, 271712, 49536, 2232880, 1247504], [0, 1425920, 2851840, 1585152, 5638148, 16908804, 2121792, 32844, 11276296, 2496, 33817608, 356480, 4243584, 624, 65688, 39936, 22552592, 159744, 4992, 8487168, 530448, 18911552, 712960, 792576, 8454402, 81954, 1248, 1226752, 131376, 19968, 79872, 4243584, 11552800, 396288, 303105, 613376, 9984, 2121792, 198144, 306688, 1060896, 67258112, 37823104], [16383, 1065216, 33408, 672640, 66816, 277120, 1345280, 607232, 133632, 558208, 554240, 67371072, 2166304, 4333600, 1214464, 8407072, 267264, 75904, 1116416, 17211424, 1108480, 1069056, 532608, 2433344, 4332608, 303616, 8667200, 33685536, 2166800, 4203536, 16814144, 8605712, 534528, 1740928, 151808, 16842768, 2101768, 4302856, 34422848, 8421384, 2151428, 4210692, 2105346], [262128, 16781328, 10272, 10500112, 20544, 239872, 21000224, 1065488, 41088, 526849, 479744, 4260864, 33612352, 135808, 2130976, 41488, 82176, 133186, 1053698, 6963712, 959488, 328704, 8390664, 38802440, 67224704, 532744, 271616, 2130432, 67904, 20744, 82976, 3481856, 164352, 27789316, 266372, 1065216, 10372, 1740928, 13927424, 532608, 870464, 266304, 133152], [0, 4211744, 8423488, 466944, 16846976, 7471104, 933888, 563968, 33562888, 1139720, 10748160, 1052936, 1867776, 317696, 79424, 16793816, 21008, 70496, 2263057, 29184, 21496320, 84032, 2105872, 233472, 3735552, 281984, 569860, 526468, 158848, 8527972, 35248, 4208640, 42016, 116736, 140992, 1311746, 4526114, 69209088, 58368, 672256, 42992640, 336128, 168064], [0, 2134024, 4268048, 3648, 8536096, 58368, 7296, 67993856, 296000, 11674624, 83970, 533506, 14592, 7112704, 1778176, 2255872, 67744, 8499232, 21252224, 228, 167940, 270976, 1067012, 1824, 29184, 33996928, 5837312, 266753, 3556352, 17904128, 4249616, 32880, 135488, 912, 16998464, 141568, 42504448, 540696, 456, 2167808, 335880, 1083904, 541952], [33552384, 657408, 1052688, 1132592, 2105376, 16810832, 2265184, 75904, 4210752, 69776, 33621664, 8552448, 4464836, 541700, 151808, 1050884, 8421504, 9488, 139552, 2216960, 67243328, 33686016, 328704, 828424, 8929672, 37952, 1083400, 4276224, 270850, 525442, 2101768, 1108480, 16843008, 479744, 18976, 2138112, 262721, 554240, 4433920, 1069056, 277120, 534528, 267264], [2097024, 41088, 65793, 16863362, 131586, 1329188, 33726724, 8523904, 263172, 4214792, 2658376, 534528, 348680, 1086464, 17047808, 331904, 526344, 1065488, 8429584, 17963264, 5316752, 2105376, 20544, 8448064, 697360, 4261952, 2172928, 267264, 543232, 165952, 663808, 8981632, 1052688, 71328800, 2130976, 133632, 82976, 4490816, 35926528, 66816, 2245408, 33408, 16704], [0, 2108164, 4216328, 67641408, 44560, 198144, 1073280, 4204032, 89120, 319488, 396288, 527041, 2146560, 79872, 8408064, 5111808, 178240, 20447232, 638976, 4293120, 268320, 155938, 1054082, 33820704, 99072, 10490112, 159744, 271712, 16816128, 2555904, 10223616, 2146560, 94352, 16910352, 38797440, 135856, 1277952, 1073280, 8455176, 67928, 536640, 558220, 311876], [0, 4655168, 9310336, 2146560, 18358544, 530448, 99072, 131376, 36717088, 9984, 1060896, 1163792, 198144, 2496, 262752, 159744, 73434176, 638976, 19968, 33686544, 2105409, 8541440, 2327584, 1073280, 265224, 327816, 4992, 4775944, 525504, 79872, 319488, 16843272, 12658816, 536640, 1212420, 2387972, 39936, 8421636, 268320, 1193986, 4210818, 613376, 17082880], [0, 8536096, 17072192, 14592, 34144384, 233472, 29184, 2507840, 1184000, 12621856, 335880, 2134024, 58368, 19931656, 4982914, 602626, 270976, 313480, 16855616, 912, 671760, 1083904, 4268048, 7296, 116736, 1253920, 6310928, 1067012, 9965828, 67406081, 156740, 131520, 541952, 3648, 626960, 566272, 33711232, 2162784, 1824, 8671232, 1343520, 4335616, 2167808], [0, 1844480, 3688960, 8455176, 6329408, 24768, 134160, 525504, 12658816, 39936, 49536, 461120, 268320, 9984, 1051008, 638976, 25317632, 2555904, 79872, 536640, 33540, 34100228, 922240, 4227588, 12384, 1311264, 19968, 17006752, 2102016, 319488, 1277952, 268320, 50602498, 2113794, 4849680, 8503376, 159744, 134160, 1056897, 4251688, 67080, 2191376, 68200456]]
private def p43_2TLit : List (List ℕ) := [[0, 0, 32766, 0, 67104768, 0, 0, 0, 65532, 134209536, 0, 131064, 0, 0, 0, 0, 0, 16776192, 0, 1048512, 8388096, 0, 0, 0, 524256, 0, 4194048, 0, 0, 0, 0, 0, 0, 16383, 262128, 0, 0, 33552384, 2097024, 0, 0, 0, 0], [356480, 16865312, 2097666, 8423488, 1314816, 4216328, 17072192, 712960, 4195332, 532608, 592000, 8390664, 1184000, 2105872, 16383, 1132544, 566272, 328704, 283136, 67125312, 164352, 1086848, 141568, 2327584, 33562656, 4268048, 82176, 922240, 2640448, 33730624, 70784, 8432656, 1425920, 1065216, 16781328, 4211744, 2134024, 657408, 41088, 2108164, 4655168, 8536096, 1844480], [712960, 33730624, 1284, 16846976, 2105376, 8432656, 34144384, 1425920, 2568, 16704, 1184000, 5136, 2368000, 4211744, 32766, 2265088, 1132544, 526344, 566272, 41088, 263172, 2173696, 283136, 4655168, 20544, 8536096, 131586, 1844480, 5280896, 67461248, 141568, 16865312, 2851840, 33408, 10272, 8423488, 4268048, 1052688, 65793, 4216328, 9310336, 17072192, 3688960], [17172480, 4293120, 1345280, 409632, 168160, 1073280, 29184, 792576, 2625028, 336320, 58368, 5250056, 116736, 233472, 0, 1824, 4194960, 566296, 2228544, 8431681, 283148, 33820704, 1638528, 3170304, 4224032, 7296, 33693958, 4293120, 16910352, 8586240, 819264, 2146560, 1585152, 672640, 10500112, 466944, 3648, 1132592, 16863362, 67641408, 2146560, 14592, 8455176], [1409537, 356480, 2568, 33693952, 4210752, 89120, 68288768, 2819074, 5136, 33408, 2368000, 10272, 4736000, 8423488, 65532, 4530176, 2265088, 1052688, 1132544, 82176, 526344, 153344, 566272, 9179272, 41088, 17072192, 263172, 3164704, 8464768, 712960, 283136, 178240, 5638148, 66816, 20544, 16846976, 8536096, 2105376, 131586, 44560, 18358544, 34144384, 6329408], [4243584, 1060896, 554240, 6554112, 69280, 265224, 466944, 8454402, 59968, 138560, 933888, 119936, 1867776, 3735552, 0, 29184, 67119360, 8405416, 35656704, 664594, 4202708, 99072, 26216448, 33817608, 463361, 116736, 2134120, 1060896, 49536, 2121792, 13108224, 530448, 16908804, 277120, 239872, 7471104, 58368, 16810832, 1329188, 198144, 530448, 233472, 24768], [34082832, 8520708, 2690560, 819264, 336320, 2130177, 58368, 1060896, 5250056, 672640, 116736, 10500112, 233472, 466944, 0, 3648, 8389920, 1132592, 4457088, 16863362, 566296, 536640, 3277056, 4243584, 8448064, 14592, 67387916, 198144, 268320, 17041416, 1638528, 4260354, 2121792, 1345280, 21000224, 933888, 7296, 2265184, 33726724, 1073280, 99072, 29184, 134160], [24594, 14340, 1214464, 1127936, 151808, 8408064, 4491424, 49188, 2428928, 303616, 8982848, 4726792, 1189504, 2379008, 0, 33996928, 16998464, 1086464, 8499232, 4261952, 34095616, 2102016, 4249616, 65688, 2130976, 1778176, 17047808, 262752, 1051008, 12297, 2255872, 16783362, 32844, 607232, 1065488, 563968, 67993856, 75904, 8523904, 4204032, 131376, 2507840, 525504], [2819074, 712960, 5136, 67125776, 8421504, 178240, 2368000, 5638148, 10272, 66816, 4719617, 20544, 9439234, 16781444, 131064, 672256, 336128, 2105376, 168064, 164352, 1052688, 306688, 84032, 18358544, 82176, 592000, 526344, 6329408, 16929536, 1425920, 42016, 356480, 11276296, 133632, 41088, 33562888, 296000, 4210752, 263172, 89120, 36717088, 1184000, 12658816], [524880, 393348, 1116416, 2279440, 139552, 638976, 8467520, 1049760, 2232832, 279104, 16935040, 271616, 33837314, 67674628, 0, 5837312, 2918656, 33587272, 1459328, 2107396, 16859168, 159744, 729664, 4992, 1053698, 23087120, 8429584, 19968, 79872, 262440, 4558880, 229440, 2496, 558208, 526849, 1139720, 11674624, 69776, 4214792, 319488, 9984, 12621856, 39936], [8487168, 2121792, 1108480, 4720128, 138560, 530448, 671760, 16908804, 119936, 277120, 1343520, 239872, 2687040, 5374080, 0, 41985, 29184, 16810832, 4208640, 1329188, 8405416, 198144, 18880512, 67635216, 926722, 167940, 4268240, 2121792, 99072, 4243584, 9440256, 1060896, 33817608, 554240, 479744, 10748160, 83970, 33621664, 2658376, 396288, 1060896, 335880, 49536], [89120, 4216328, 532608, 2105872, 17104896, 1054082, 4268048, 178240, 1065216, 33685536, 148000, 2130432, 296000, 526468, 67104768, 283136, 141568, 4276224, 70784, 17043456, 2138112, 271712, 35392, 581896, 8521728, 1067012, 1069056, 230560, 660112, 8432656, 17696, 2108164, 356480, 67371072, 4260864, 1052936, 533506, 8552448, 534528, 527041, 1163792, 2134024, 461120], [68165664, 17041416, 4332608, 1638528, 541576, 4260354, 116736, 2121792, 8403088, 1083152, 233472, 16806176, 466944, 933888, 0, 7296, 16779840, 2232418, 8914176, 174340, 1116209, 1073280, 6554112, 8487168, 119936, 29184, 566296, 396288, 536640, 34082832, 3277056, 8520708, 4243584, 2166304, 33612352, 1867776, 14592, 4464836, 348680, 2146560, 198144, 58368, 268320], [131220, 98337, 8667200, 635392, 1083400, 159744, 35669264, 262440, 17334400, 2166800, 71338528, 33620288, 8467520, 16935040, 0, 3556352, 1778176, 8658946, 889088, 543232, 4345856, 39936, 444544, 1248, 271616, 14159876, 2172928, 4992, 19968, 65610, 1270784, 57360, 624, 4333600, 135808, 317696, 7112704, 541700, 1086464, 79872, 2496, 19931656, 9984], [49188, 28680, 2428928, 158848, 303616, 16816128, 8917316, 98376, 4857856, 607232, 17834632, 9453584, 2116880, 4233760, 0, 889088, 444544, 2172928, 222272, 8523904, 68191232, 4204032, 111136, 131376, 4261952, 3539969, 34095616, 525504, 2102016, 24594, 317696, 33566724, 65688, 1214464, 2130976, 79424, 1778176, 151808, 17047808, 8408064, 262752, 4982914, 1051008], [8398080, 6293568, 16814144, 33587632, 2101768, 10223616, 1188869, 16796160, 33628288, 4203536, 2377738, 151808, 4231220, 8462440, 0, 1127936, 563968, 558208, 281984, 165952, 1327616, 2555904, 140992, 79872, 82976, 317696, 663808, 319488, 1277952, 4199040, 67175264, 3671040, 39936, 8407072, 41488, 16793816, 2255872, 1050884, 331904, 5111808, 159744, 602626, 638976], [5638148, 1425920, 10272, 42016, 16843008, 356480, 541952, 11276296, 20544, 133632, 1051138, 41088, 2102276, 10504, 262128, 1082384, 541192, 4210752, 270596, 328704, 2105376, 613376, 135298, 36717088, 164352, 135488, 1052688, 12658816, 33859072, 2851840, 67649, 712960, 22552592, 267264, 82176, 21008, 67744, 8421504, 526344, 178240, 73434176, 270976, 25317632], [33592320, 25174272, 151808, 140992, 18976, 40894464, 561428, 67184640, 303616, 37952, 1122856, 590849, 148688, 297376, 0, 4249616, 2124808, 135808, 1062404, 532744, 4261952, 10223616, 531202, 319488, 266372, 222272, 2130976, 1277952, 5111808, 16796160, 281984, 14684160, 159744, 75904, 133186, 70496, 8499232, 9488, 1065488, 20447232, 638976, 313480, 2555904], [1049760, 786696, 2232832, 4526114, 279104, 1277952, 158848, 2099520, 4465664, 558208, 317696, 543232, 569860, 1139720, 0, 10626112, 5313056, 67174544, 2656528, 4214792, 33718336, 319488, 1328264, 9984, 2107396, 41980192, 16859168, 39936, 159744, 524880, 9052228, 458880, 4992, 1116416, 1053698, 2263057, 21252224, 139552, 8429584, 638976, 19968, 16855616, 79872], [3170304, 792576, 34422848, 25602, 4302856, 198144, 1824, 4243584, 1740928, 8605712, 3648, 3481856, 7296, 14592, 0, 114, 262185, 1108480, 139284, 8981632, 554240, 2146560, 102408, 16974336, 12878912, 456, 2374144, 67373088, 1073280, 1585152, 51204, 396288, 8487168, 17211424, 6963712, 29184, 228, 2216960, 17963264, 4293120, 33686544, 912, 536640], [198144, 49536, 2216960, 9440256, 277120, 12384, 1343520, 265224, 239872, 554240, 2687040, 479744, 5374080, 10748160, 0, 83970, 58368, 33621664, 8417280, 2658376, 16810832, 134160, 37761024, 1060896, 1853444, 335880, 8536480, 4210818, 67080, 99072, 18880512, 24768, 530448, 1108480, 959488, 21496320, 167940, 67243328, 5316752, 268320, 2105409, 671760, 33540], [4727888, 1247504, 41088, 168064, 67372032, 311876, 2167808, 9455776, 82176, 534528, 4204552, 164352, 8409104, 42016, 1048512, 4329536, 2164768, 16843008, 1082384, 1314816, 8421504, 2174993, 541192, 4270720, 657408, 541952, 4210752, 17050114, 1095688, 2495008, 270596, 623752, 18911552, 1069056, 328704, 84032, 270976, 33686016, 2105376, 155938, 8541440, 1083904, 34100228], [178240, 8432656, 1048833, 4211744, 657408, 2108164, 8536096, 356480, 2097666, 266304, 296000, 4195332, 592000, 1052936, 134209536, 566272, 283136, 164352, 141568, 33562656, 82176, 543424, 70784, 1163792, 16781328, 2134024, 41088, 461120, 1320224, 16865312, 35392, 4216328, 712960, 532608, 8390664, 2105872, 1067012, 328704, 20544, 1054082, 2327584, 4268048, 922240], [8586240, 2146560, 4866688, 204816, 608336, 536640, 14592, 396288, 9700610, 1216672, 29184, 19401220, 58368, 116736, 0, 912, 2097480, 414212, 1114272, 4224032, 207106, 16910352, 819264, 1585152, 69216784, 3648, 16879745, 2146560, 8455176, 4293120, 409632, 1073280, 792576, 2433344, 38802440, 233472, 1824, 828424, 8448064, 33820704, 1073280, 7296, 4227588], [2121792, 530448, 8665216, 3277056, 1083152, 132612, 233472, 4227201, 16806176, 2166304, 466944, 33612352, 933888, 1867776, 0, 14592, 33559680, 4464836, 17828352, 348680, 2232418, 49536, 13108224, 16908804, 239872, 58368, 1132592, 530448, 24768, 1060896, 6554112, 265224, 8454402, 4332608, 67224704, 3735552, 29184, 8929672, 697360, 99072, 265224, 116736, 12384], [28680, 67111938, 607232, 563968, 75904, 20980224, 2245712, 57360, 1214464, 151808, 4491424, 2363396, 594752, 1189504, 0, 16998464, 8499232, 543232, 4249616, 2130976, 17047808, 5245056, 2124808, 163908, 1065488, 889088, 8523904, 655632, 2622528, 14340, 1127936, 41944065, 81954, 303616, 532744, 281984, 33996928, 37952, 4261952, 10490112, 327816, 1253920, 1311264], [262440, 196674, 17334400, 1139720, 2166800, 319488, 4233760, 524880, 34668800, 4333600, 8467520, 67240576, 16918657, 33837314, 0, 2918656, 1459328, 17317892, 729664, 1086464, 8691712, 79872, 364832, 2496, 543232, 11543560, 4345856, 9984, 39936, 131220, 2279440, 114720, 1248, 8667200, 271616, 569860, 5837312, 1083400, 2172928, 159744, 4992, 6310928, 19968], [306688, 2173696, 266304, 1052936, 8552448, 543424, 2134024, 613376, 532608, 16842768, 74000, 1065216, 148000, 263234, 33552384, 141568, 70784, 2138112, 35392, 8521728, 1069056, 67240624, 17696, 2387972, 4260864, 533506, 534528, 8503376, 33882440, 4347392, 8848, 1086848, 1226752, 33685536, 2130432, 526468, 266753, 4276224, 267264, 271712, 4775944, 1067012, 17006752], [98376, 57360, 4333600, 317696, 541700, 33632256, 17834632, 196752, 8667200, 1083400, 35669264, 16810144, 4233760, 8467520, 0, 1778176, 889088, 4329473, 444544, 271616, 2172928, 8408064, 222272, 262752, 135808, 7079938, 1086464, 1051008, 4204032, 49188, 635392, 67133448, 131376, 2166800, 67904, 158848, 3556352, 270850, 543232, 16816128, 525504, 9965828, 2102016], [4199040, 3146784, 8407072, 17055944, 1050884, 5111808, 602626, 8398080, 16814144, 2101768, 1205252, 75904, 2148376, 4296752, 0, 8952064, 4476032, 279104, 2238016, 82976, 663808, 1277952, 1119008, 39936, 41488, 33711232, 331904, 159744, 638976, 2099520, 34111888, 1835520, 19968, 4203536, 20744, 8527972, 17904128, 525442, 165952, 2555904, 79872, 67406081, 319488], [16796160, 12587136, 33628288, 70496, 4203536, 20447232, 280714, 33592320, 67256576, 8407072, 561428, 303616, 74344, 148688, 0, 2124808, 1062404, 1116416, 531202, 331904, 2655232, 5111808, 265601, 159744, 165952, 111136, 1327616, 638976, 2555904, 8398080, 140992, 7342080, 79872, 16814144, 82976, 35248, 4249616, 2101768, 663808, 10223616, 319488, 156740, 1277952], [1585152, 396288, 17211424, 8400897, 2151428, 99072, 263040, 2121792, 870464, 4302856, 526080, 1740928, 1052160, 2104320, 0, 16440, 139284, 554240, 67174410, 4490816, 277120, 1073280, 33603588, 8487168, 6439456, 65760, 1187072, 33686544, 536640, 792576, 16801794, 198144, 4243584, 8605712, 3481856, 4208640, 32880, 1108480, 8981632, 2146560, 16843272, 131520, 268320], [2888200, 754816, 20544, 84032, 33686016, 188704, 1083904, 5776400, 41088, 267264, 2102276, 82176, 4204552, 21008, 524256, 2164768, 1082384, 8421504, 541192, 657408, 4210752, 1095688, 270596, 6329408, 328704, 270976, 2105376, 25301249, 67652612, 1509632, 135298, 377408, 11552800, 534528, 164352, 42016, 135488, 16843008, 1052688, 94352, 12658816, 541952, 50602498], [4293120, 1073280, 3481856, 102408, 435232, 268320, 7296, 198144, 6947329, 870464, 14592, 13894658, 29184, 58368, 0, 456, 1048740, 239872, 557136, 35664400, 119936, 8455176, 409632, 792576, 51384584, 1824, 8448064, 1073280, 4227588, 2146560, 204816, 536640, 396288, 1740928, 27789316, 116736, 912, 479744, 71328800, 16910352, 536640, 3648, 2113794], [79872, 33572352, 303616, 281984, 37952, 77594880, 1122856, 159744, 607232, 75904, 2245712, 1181698, 297376, 594752, 0, 8499232, 4249616, 271616, 2124808, 1065488, 8523904, 19398720, 1062404, 606210, 532744, 444544, 4261952, 2424840, 9699360, 39936, 563968, 20980224, 303105, 151808, 266372, 140992, 16998464, 18976, 2130976, 38797440, 1212420, 626960, 4849680], [153344, 1086848, 133152, 2623492, 4276224, 271712, 1132544, 306688, 266304, 8421384, 168064, 532608, 336128, 655873, 16776192, 67175552, 33587776, 1069056, 16793888, 4260864, 534528, 33620312, 8396944, 1193986, 2130432, 283136, 267264, 4251688, 16941220, 2173696, 4198472, 543424, 613376, 16842768, 1065216, 1311746, 141568, 2138112, 133632, 135856, 2387972, 566272, 8503376], [2099520, 1573392, 4203536, 9052228, 525442, 2555904, 317696, 4199040, 8407072, 1050884, 635392, 37952, 1139720, 2279440, 0, 21252224, 10626112, 139552, 5313056, 41488, 331904, 638976, 2656528, 19968, 20744, 83960384, 165952, 79872, 319488, 1049760, 18104456, 917760, 9984, 2101768, 10372, 4526114, 42504448, 262721, 82976, 1277952, 39936, 33711232, 159744], [792576, 198144, 8605712, 4208640, 1075714, 49536, 4325568, 1060896, 435232, 2151428, 8651136, 870464, 17302272, 34604544, 0, 270348, 200706, 277120, 33652737, 2245408, 138560, 536640, 16834560, 4243584, 3219728, 1081392, 593536, 16843272, 268320, 396288, 8417280, 99072, 2121792, 4302856, 1740928, 69209088, 540696, 554240, 4490816, 1073280, 8421636, 2162784, 134160], [2146560, 536640, 68845696, 51204, 8605712, 134160, 3648, 99072, 3481856, 17211424, 7296, 6963712, 14592, 29184, 0, 228, 524370, 2216960, 278568, 17963264, 1108480, 4227588, 204816, 396288, 25757824, 912, 4748288, 536640, 2113794, 1073280, 102408, 268320, 198144, 34422848, 13927424, 58368, 456, 4433920, 35926528, 8455176, 268320, 1824, 1056897], [76672, 543424, 66576, 1344512, 2138112, 135856, 17342464, 153344, 133152, 4210692, 33636416, 266304, 67272832, 336128, 8388096, 34636288, 17318144, 534528, 8659072, 2130432, 267264, 16810156, 4329536, 596993, 1065216, 4335616, 133632, 2125844, 8470610, 1086848, 2164768, 271712, 306688, 8421384, 532608, 672256, 2167808, 1069056, 66816, 67928, 1193986, 8671232, 4251688], [396288, 99072, 4302856, 18880512, 537857, 24768, 2687040, 530448, 217616, 1075714, 5374080, 435232, 10748160, 21496320, 0, 167940, 116736, 138560, 16834560, 1122704, 69280, 268320, 75522048, 2121792, 1609864, 671760, 296768, 8421636, 134160, 198144, 37761024, 49536, 1060896, 2151428, 870464, 42992640, 335880, 277120, 2245408, 536640, 4210818, 1343520, 67080], [16814528, 4465760, 33288, 672256, 1069056, 1116440, 8671232, 33629056, 66576, 2105346, 16818208, 133152, 33636416, 168064, 4194048, 17318144, 8659072, 267264, 4329536, 1065216, 133632, 8667206, 2164768, 306688, 532608, 2167808, 66816, 1095688, 4366369, 8931520, 1082384, 2232880, 67258112, 4210692, 266304, 336128, 1083904, 534528, 33408, 558220, 613376, 4335616, 2191376], [9455776, 2495008, 16644, 336128, 534528, 623752, 4335616, 18911552, 33288, 1052673, 8409104, 66576, 16818208, 84032, 2097024, 8659072, 4329536, 133632, 2164768, 532608, 66816, 4349986, 1082384, 8541440, 266304, 1083904, 33408, 34100228, 2191376, 4990016, 541192, 1247504, 37823104, 2105346, 133152, 168064, 541952, 267264, 16704, 311876, 17082880, 2167808, 68200456]]
private def p43_3Lit : List (List ℕ) := [[805847004, 45414302788, 22035733256, 82226935968, 38231254672, 226868172576, 72084093252, 58581186948, 50492964128, 11775848196, 172399605312, 11555037448, 126969968424, 147022092993, 46828188936, 22972532448, 31463291584, 21058950144, 20305503240, 155891519280, 342286975872, 45883942480, 22707151394, 109906340304, 251019830928, 35130805314, 281059413378, 29436209024, 85057268832, 37455811440, 11183746560, 357135277968, 61670465792, 72151388232, 40657847328, 85052289472, 36311451960, 248090275656, 36310626336, 45772337888, 682424174484, 25398403696, 90156190952], [469864440, 97612708360, 143671654448, 49160141352, 11038902400, 65602264896, 74959435344, 24652311648, 15585418496, 13700138784, 60870344832, 24520643200, 137030430120, 108155655816, 31721077056, 169253074824, 13790177824, 109615797312, 26588729280, 324193832364, 103934858880, 16917022480, 48806354180, 76133832948, 135908656992, 288630562320, 213065118480, 18443396864, 56997933828, 91118923716, 329815820064, 231894295764, 18677440256, 50955357042, 150155493000, 26805244672, 49955348418, 133327807050, 575225118648, 14214170624, 206258662689, 24912916096, 32894316080], [39793127424, 113998528126, 90263995676, 48029200544, 146161929274, 35500668290, 95890114912, 50428653348, 10349099156, 270072894912, 48961614340, 38582115232, 155199743168, 138633681192, 43814059848, 74897178432, 11618084392, 10690105344, 503825334144, 31586523008, 95741799464, 43617763648, 57267666752, 161747660848, 293216455297, 25224844560, 136279982688, 19459343792, 69337876368, 319423348608, 7832123136, 37832983744, 22145454176, 115307095568, 12654493824, 49595146648, 723661193088, 27996605792, 62627688712, 60044418248, 49488861328, 32203638340, 16238158496], [2602406784, 199274952320, 119122374088, 28872017464, 100242744272, 20683251880, 57055686800, 86343458336, 62853592993, 89151905728, 34655502704, 59058225824, 39960047938, 57340518976, 171009166408, 112367460394, 18331169090, 337474080808, 23644097408, 62550625408, 26330335972, 26517003656, 99637476160, 289569096260, 10919093924, 181173733072, 45730888832, 30217461040, 304674267296, 56393448980, 171046912340, 37986313760, 14635198084, 218935873792, 640447660640, 16786480784, 28616162056, 57658085392, 114087680768, 163052954440, 42251044808, 90151602464, 47829193744], [4974140928, 37406199440, 57595766308, 146147895052, 93650902088, 22156916176, 16356790040, 15013644576, 152054959252, 36563160612, 41558867072, 285439438628, 28141019248, 18030222336, 22896883296, 54226927272, 302974904264, 180795383040, 68586264264, 21430418080, 13060356352, 38086239008, 568391806792, 90290580098, 45511723232, 24753009792, 18437022210, 418658719378, 43507486176, 62360308560, 90708575328, 13470174320, 570921119632, 49449448192, 81361254912, 214312544033, 101673844128, 7870101400, 25346491712, 111562127632, 8371370504, 125838441608, 67297806916], [275498625024, 64154396800, 44562043136, 34481693520, 20047984648, 17175547656, 63123175200, 26681409240, 38472872720, 22286848128, 16767549072, 84913255456, 105309662784, 173470987104, 48966931920, 326387706144, 72600580648, 29968740744, 44370809184, 112932692265, 29083640448, 280841400388, 32077198400, 100987597224, 176081274756, 82416806244, 346130425920, 44002396544, 87465520032, 164816949648, 650602829892, 73915691028, 142975432448, 71430486228, 42668456082, 26397084832, 83507446464, 41303010306, 207574748010, 13401429488, 55550194944, 11152172440, 10685550728], [146092388028, 88000596544, 166128371330, 27840305477, 52563021124, 79712204570, 46801811338, 180269785600, 100816657928, 30904631444, 158946287668, 58791648832, 91001215892, 45458516864, 360420040832, 40790824544, 193983372304, 137117604776, 39798374728, 83836220192, 299338106984, 172175115328, 44000298272, 23658773152, 42155571016, 369828614336, 20051253184, 38274624032, 582116701504, 20410353568, 77756677312, 42396231568, 103845156896, 14431793360, 204311779168, 19256842384, 10235059376, 26700837824, 25611646528, 31639309352, 14306661856, 33300512272, 52165454600], [1611694008, 88509297032, 39432849424, 137609867712, 67185275168, 24232277568, 90480178056, 47540914968, 99609232000, 11597611080, 35479782528, 22530247760, 146563919952, 286761221634, 91835636784, 43635192960, 60709996034, 33415217922, 18850057368, 310105288296, 65935095552, 82901536424, 44254648516, 206390678496, 287287628064, 35450881164, 556141784100, 58582504480, 166473055488, 56578914816, 18016151937, 163742973732, 118907757316, 137591775408, 63910329924, 32537445392, 29101005696, 220379954832, 69265752144, 20613887488, 127570636584, 15331413248, 162579684832], [79586254848, 158073625868, 40681130584, 95938870720, 12630137012, 69088850692, 191541169088, 71725449288, 10999462312, 161909502864, 95171867660, 59683372868, 309921364864, 45286113876, 29632807569, 144589543296, 21016468880, 17738728512, 319889182752, 63165575368, 185980876888, 78356727680, 79573618312, 323435556512, 585476667650, 35883760416, 83441821896, 30178258786, 22685128482, 86555583360, 13843505184, 74588621408, 39851508544, 230584308544, 18026023296, 94551676208, 71799415104, 38276766448, 125240436128, 49058439568, 87972278576, 28892078216, 14718717760], [9948281856, 31553939296, 28674613448, 15253493288, 48623510032, 43502284064, 28317693520, 12808625088, 26753330216, 71817778248, 81494637568, 560064262360, 47490265376, 35733308928, 11356438464, 87517166928, 51236631952, 277844015616, 134555442576, 25277289920, 25021741064, 58221821512, 1115154383792, 42060011788, 90617672320, 6541143360, 36219772932, 282221424236, 18140316096, 114252273312, 139543775424, 18148575520, 33489496868, 29638322180, 3817894944, 151077080806, 198113516352, 11344316240, 16062696322, 84350251634, 14544797728, 180142659889, 98694300824], [292184776056, 37848989840, 55952336164, 20513518474, 102205936328, 150734079556, 23806243094, 85577751554, 195793104016, 58050347368, 300511916168, 83045246852, 42407672620, 89977304848, 170916442372, 21439000768, 376286320928, 33664616272, 72078918416, 161180054080, 598270439824, 334131301640, 18924494920, 29734000064, 79965977240, 52487611777, 38223048608, 58743417280, 64386124424, 10749382976, 35228057984, 81546269984, 201507238528, 20071813600, 64904548544, 29610769376, 5434456672, 51778579072, 46827406496, 58827161008, 27801775424, 30019751504, 83893051168], [154878066672, 41218755112, 81193974992, 19854406544, 24923701672, 134247878408, 39035668384, 125995008672, 21325779920, 315187638561, 182484089368, 49561010824, 69171566912, 88347285288, 24353835330, 288499388688, 40686648352, 33295470786, 622515631170, 12244657040, 356242461872, 151328297728, 21682988312, 11170738504, 69611009668, 63039575880, 162433758864, 25453650116, 44257785732, 172771317768, 26327614560, 92133995968, 77010438272, 5896253060, 31688074116, 171651918688, 143428905732, 48031909472, 22307884864, 89391162272, 161683745440, 53421298000, 27256006304], [34680845040, 64927664416, 94658484824, 22471782212, 169919497648, 26056298456, 10501976716, 169911967876, 322601458016, 114957554528, 50200111024, 25975738120, 11667937052, 171079938596, 339345814280, 25661368964, 614603141824, 67173790640, 141871556416, 286039652480, 94893437024, 116384603152, 32463832208, 45895929736, 13637138104, 104353455938, 58696755016, 47429456768, 124334913298, 12890449666, 36022850824, 144932312128, 127075476992, 32283981248, 129498213280, 24192849856, 6564755201, 94477044224, 21013901632, 100139977568, 51063493888, 51282330784, 163407516224], [69361690080, 53589711488, 36785734960, 9776471944, 39070968944, 43422267328, 19380856856, 337671602744, 43666863328, 229751541184, 83019562880, 32885071904, 20089680952, 342118985224, 674386962544, 48705651976, 26134178240, 123879237472, 283415977088, 20192654608, 155293958401, 92834794784, 26794855744, 74208313232, 22929111416, 203336302348, 117311726096, 16614622984, 240060494564, 24472356356, 66811529744, 13921299080, 46761571456, 55776189376, 239133349700, 9263554436, 12475238914, 50982425860, 37631916704, 180718882498, 33141156482, 92515722560, 46946209408], [0, 5840211840, 11680423680, 281336739840, 23092444671, 69522636672, 558379036656, 402923502, 46184889342, 8599109040, 139045273344, 1460052960, 1116758073312, 2149777260, 805847004, 137585744640, 92369778684, 550342978560, 17198218080, 51939090432, 3246193152, 77456989104, 2920105920, 140668369920, 34761318336, 469864440, 4299554520, 5024469504, 1611694008, 68792872320, 275171489280, 25969545216, 47317380600, 70334184960, 1308542976, 2512234752, 34396436160, 12984772608, 35167092480, 1256117376, 6492386304, 275472412224, 154913978208], [14565928704, 97745567296, 48829470080, 73632101408, 79104471808, 286536476552, 129531505744, 36111877696, 157939607096, 15047920808, 573043070512, 302922227536, 84975418592, 23381900576, 72216284744, 38486585546, 315401092720, 14225302856, 28720161106, 260761876034, 45549072608, 55780969984, 48872783648, 46055538448, 160673603008, 36610407200, 42334689868, 169193810840, 48799886992, 19244226604, 76734110356, 130410820609, 63355879136, 197115362120, 23811988624, 84604376068, 9623980964, 65549330432, 237800598916, 43677868544, 32834430400, 22998588544, 82430082560], [7282964352, 117873785600, 162416738944, 40171551232, 315556243712, 196956246724, 71476753928, 27295426592, 628830597652, 26195993164, 325186463768, 168711364256, 55909711408, 16895763856, 37409345764, 294376380301, 158044720424, 8267587396, 51435743384, 130590656800, 100104393328, 29267181248, 58936892800, 24705519488, 107180805728, 22924947472, 30503361314, 93222030664, 27002350280, 149335878578, 38944523162, 134021358080, 32366287696, 99396556192, 14215866248, 63792522752, 78963316144, 67249739776, 119319737024, 32852504320, 171076929248, 17006079296, 43968433792], [35599079424, 18649819808, 32727078784, 313497273664, 60068999936, 38320760128, 558009797312, 153144352392, 111057885952, 355370085120, 67363892888, 82273313192, 15499040272, 91668785376, 302358881808, 53654353680, 84409841576, 63872713416, 159916448928, 24865170280, 117213441328, 44186021792, 146747086672, 161321197664, 28305501728, 80883723072, 178797513792, 110121406612, 54457486440, 35907290760, 34161299172, 21710212508, 160062510928, 81803739040, 57688049040, 58453720904, 36113873220, 148561036582, 45351754448, 30361874692, 92567370338, 32695281794, 17442287425], [3641482176, 198783753568, 360902091008, 20324836352, 717165564928, 102303095138, 36216498436, 50439212992, 333812770826, 82459686662, 168095953924, 119317397320, 28911098648, 300632657984, 91750866896, 156926810564, 83461760020, 8732731160, 27019075084, 65310269696, 61057640744, 32391189856, 99391876784, 12472290112, 55502888752, 29858223584, 49932525697, 64091872928, 159593563168, 79604350168, 21771730312, 69165371200, 25061943464, 49758043280, 16305808048, 41173495552, 42084064856, 69057760160, 59689751104, 158487046016, 107549352784, 79533436576, 57499415360], [139647119232, 287335633472, 573311871136, 94850856064, 46909755776, 93177116896, 184316554496, 305874337152, 20246473024, 75451055208, 48218003969, 111040131200, 299582171656, 39438009672, 27458809104, 51870947136, 29604902546, 178603049760, 107349936408, 23636727034, 26630273026, 27073244744, 152256702784, 48784823840, 49307350064, 153273740928, 42089500080, 60905223232, 20392149540, 99508512096, 98029469832, 149954593340, 24306937636, 24732260872, 77983159872, 65053769744, 196900333104, 85865340172, 29822020340, 41723514688, 44360776196, 90667492256, 49696604560], [1117176953856, 13687768336, 16500370208, 159503602112, 30308161600, 20295394304, 284514829216, 79059246660, 56076266240, 179971322976, 35951974924, 317071724740, 16622159744, 63583734888, 156153581832, 61260441984, 43299567316, 32247240516, 84530785296, 82926274988, 63146777624, 26471597008, 75554972552, 90626967520, 31898030080, 41685396768, 124897441296, 193028237378, 36103414320, 35170277952, 85947179874, 46101951178, 82220548520, 48032275376, 29465792136, 98210627488, 26665252896, 91903940753, 163663256920, 49672820864, 55095396400, 33593582656, 17344114592], [68874656256, 30038331424, 39139975232, 38786703408, 60474119680, 417706473600, 67524467808, 76560852864, 103364693120, 17546243328, 281328353568, 24728246920, 129814763712, 50655822624, 14600557320, 84233934216, 205106289664, 17503410528, 32894543376, 98829653952, 11855135640, 233990676841, 15019165712, 40330039320, 250726612032, 56086257216, 92519872128, 21339451712, 26584028688, 59700513348, 167656320144, 53810713536, 134811793580, 25399191564, 30555363360, 149190874264, 64480543776, 28528453344, 55664472006, 76793380412, 23055999792, 589198261702, 330232041170], [1820741088, 109090612784, 199848517504, 11118661120, 397377726464, 66451434673, 20020735106, 34963428512, 244227870724, 318408200962, 106058865122, 62083382660, 18280521100, 219678019072, 63215855968, 113123443912, 58951673864, 5584343332, 18177545732, 32714900032, 74550596692, 85078770344, 54545306392, 6714266528, 35401387928, 19801022800, 163555441664, 33258278464, 114477626624, 57400597088, 11494854032, 43201454240, 46972559440, 25118082376, 10588859528, 23340140288, 30378048808, 176260441168, 29964405920, 630308926336, 141818229032, 315299419952, 166516058512], [2152333008, 63999633584, 127344995680, 308081950992, 216557182688, 75618628128, 14627849280, 30980927184, 294069092032, 37163538720, 99298165824, 16537991648, 29092130688, 45360745992, 48977081760, 164332459008, 34104312200, 93364425738, 56946418272, 22561358784, 179035259010, 46888970402, 31999816792, 154695246984, 39117857040, 53623272264, 21198855312, 60116341456, 97872379584, 221211502848, 51647982084, 46041997728, 58428088081, 77511191364, 177195649308, 43042943336, 113851944576, 577054870728, 40098248064, 38902130836, 358050072036, 39012138056, 89473274788], [69823559616, 152945050912, 305210403920, 47440369328, 60563814592, 46827619184, 92188159840, 431423004288, 15630021536, 85541868852, 24452922112, 57839374144, 149850851012, 48850862244, 21012368904, 35174961312, 23668799809, 124112254344, 140718764652, 11819297348, 14002976768, 49002016516, 80766968480, 24399882568, 24773205400, 215879788320, 44952920664, 31612265888, 24762003474, 123085088304, 66420099648, 75111964930, 29886165890, 12369865760, 108613038864, 582795419080, 272537759448, 45147225728, 14912877832, 304584910496, 23556068608, 187195322704, 95779090568], [57995312127, 297265218112, 42239322368, 179630363648, 14555214352, 33538105520, 357041027392, 132346895920, 28033082624, 50882993696, 66956680672, 88882233232, 26320569248, 22489341536, 264663909248, 13596195656, 54153679360, 45189332384, 96263265352, 204891651368, 129274744256, 65675123968, 148632609056, 92417588608, 17679423304, 136096878344, 27262237936, 46660816520, 151091531536, 6801833152, 26236148368, 102565356052, 37276961792, 733970279840, 72897807172, 23360290852, 3408387224, 52658358536, 374268104272, 17182867466, 26568240004, 12961648132, 15359623682], [558588476928, 9163192712, 12888802192, 98006919232, 24431314976, 302229587968, 178767650960, 109151082258, 29414829376, 101939746800, 52451062022, 159115689506, 81331552576, 39074831796, 79897532004, 32940092928, 23866370792, 24826302624, 64026341760, 42604082380, 100523537932, 22102147040, 38937140548, 54441042848, 161989960448, 55653427848, 68425763304, 96804032257, 21693189336, 35917847040, 47324931120, 573310155104, 45543448528, 28579917232, 32138260800, 186672447296, 56854524672, 321618365512, 84113518232, 95767198720, 165447996440, 52262185472, 26404754368], [8609332032, 83458479620, 164299873288, 108858729600, 313490688656, 54430125696, 10328076672, 36570076992, 75094726960, 106075917456, 38526066432, 23016952913, 20001881856, 169724813856, 55556607744, 23316910512, 132808794752, 36160829160, 143166003618, 18955007232, 7396728360, 182247756842, 41729239810, 57046450752, 32449234752, 33394096416, 63506302536, 218763657640, 110786079744, 563545105608, 37943491440, 11100600192, 230789887252, 29177496864, 68544393840, 126965375060, 286168439364, 22930959264, 19959357960, 132468518824, 14711672784, 135889663916, 347276849620], [34437328128, 23922081104, 37375818400, 296435648520, 31493177216, 209664785088, 38158120464, 55499090496, 54194581312, 10081664640, 142287273360, 14589852308, 73699154976, 25655047056, 41737606788, 63053654724, 107577614336, 92498455728, 19064357640, 66998373216, 7026539460, 134811793580, 11961040552, 158686168068, 125769080160, 71008004832, 46914207552, 561471297352, 82166670600, 40318600482, 125701535304, 35697129888, 76381225042, 81960169986, 174182296560, 349996222880, 37474443792, 18660113232, 62462523105, 176097083080, 13725943176, 365596548800, 200748930904], [402923502, 160859354642, 287322273124, 76280560464, 22035733256, 122124415872, 105839426208, 29408059584, 31086693904, 9110034240, 103580461824, 40315569536, 203079743376, 74316574032, 23649026688, 63040028496, 27412069472, 216744524160, 16596971904, 84438145944, 171549262080, 33160900256, 80429677321, 72536716392, 129855080256, 567312842784, 142140761760, 32523935296, 42998498856, 44504786856, 108699397824, 181813832136, 37018308160, 44867467236, 295336845072, 51429060128, 31044166548, 125668234404, 22551199728, 27337626640, 342023635530, 49280474888, 65515953508], [5204813568, 329473803016, 100092544928, 40160488688, 199025435584, 37021338968, 79212683809, 34937604160, 122787080066, 167835467648, 60620675824, 100847426242, 10122716294, 112063952000, 66519707792, 57241419860, 30822126340, 4974157904, 26351507200, 121855057664, 52457784872, 47924542804, 164736901508, 570346419400, 19665605452, 18628456352, 86227605760, 51532006688, 58351284544, 29040147496, 7106822824, 74349530944, 26178858536, 433475861024, 9658402240, 29121503872, 15358948880, 114504622496, 225977418256, 323880180032, 84096315472, 162012568408, 85439458472], [549923639292, 59576669444, 89082014728, 25957553316, 40011826208, 33368639568, 40234682952, 13569691056, 76777459264, 7993209600, 31570186656, 152375077184, 72951534864, 62952499008, 18347608992, 101843169984, 144864588944, 54963340560, 15580645056, 197343761106, 54237457920, 560336511368, 29788334722, 43050100818, 76826968104, 144937048776, 124281901440, 79279076224, 32936302464, 54167778144, 199341175176, 133570570344, 285277720192, 29042881449, 75388630308, 48431311232, 29281832352, 75475614756, 358106249172, 24621429760, 107535186960, 21213630272, 20825744152], [1076166504, 39554345752, 78781555760, 189208067976, 134202264160, 46499643648, 8937021216, 17642796600, 198881891648, 18745337232, 67029742080, 10157628064, 17792258496, 22721264964, 28793206896, 84783315456, 120746847364, 57150556677, 28800344880, 563167329744, 124010545152, 163110494032, 19777172876, 94931169732, 23904093312, 32182245660, 10681211592, 99713575232, 57545521824, 111914294400, 31058162946, 298964324040, 236469225224, 47547368802, 108460901514, 56349173920, 57580243776, 426499097952, 24445010592, 36864916544, 248010867312, 28481397280, 324068655056], [19896563712, 62839475903, 56812421518, 30506986576, 96173409308, 87004568128, 56635387040, 25617250176, 51359438920, 143635556496, 162989275136, 20751110576, 94980530752, 71466617856, 22712876928, 175034333856, 98178820880, 555688031232, 269110885152, 50554579840, 50043482128, 99265870928, 31553939296, 84120023576, 181235344640, 13082286720, 72439545864, 14754141400, 36280632192, 228504546624, 279087550848, 36297151040, 58390107688, 59276644360, 7635789888, 27309808076, 396227032704, 22688632480, 32125392644, 31278326500, 29089595456, 291574231394, 163033057456], [34911779808, 77052352592, 153764856232, 30431185720, 32601215840, 130789826488, 59516082032, 234190477632, 8159184832, 80114999946, 89556318080, 29064643856, 101769429730, 34835058258, 13108591236, 567853655712, 12388546688, 64365999108, 144510707988, 6329086240, 161661202432, 26717595392, 40673397808, 15555441812, 66074611148, 117179381904, 41148493092, 15878611336, 17585815305, 340970074704, 34364985792, 175187878016, 16051376512, 7862683144, 58926263304, 325789492928, 284571531048, 91523761984, 8295314048, 170025152320, 321097462400, 102464009888, 52322719552], [1301203392, 104486844160, 69259923044, 14914130204, 69518844136, 17991569492, 29484086344, 116754728560, 70087539152, 183299333024, 28333195432, 30741454912, 21892509857, 613039811600, 231596971232, 75660971024, 17775981472, 177934915328, 14424455488, 31305195296, 35176056146, 47700089536, 52243422080, 145023608866, 9284518738, 127378366232, 92227134496, 15714901520, 444521909704, 38069546248, 90122393632, 23302541200, 24538392896, 109587467264, 338619580168, 9769936648, 19512894596, 99694823240, 57103605568, 357059178884, 65147298724, 182842152064, 92797772288], [29131857408, 157358325920, 21393322816, 95325112384, 7824930440, 19039081240, 189540374816, 71147588888, 15111187840, 30014057680, 38018397296, 596311252904, 30905563840, 46743355168, 142280236480, 75664628116, 29266132736, 23216433808, 57276754340, 243433205380, 73717486048, 41594734208, 78679162960, 66141531680, 44330270084, 70535509636, 84628487768, 299265476404, 93295107968, 37834181720, 150851134760, 121776367874, 23017067008, 381245951632, 37692438818, 149647679498, 18920826184, 61576024192, 469108811528, 77575200769, 30907542464, 40972707584, 24925753600], [2487070464, 35953350208, 63298384130, 74986433414, 115826452996, 41678232296, 12003366796, 26994466320, 213492678152, 572638295568, 64801209856, 147032281936, 21720453176, 147738491328, 46129286688, 96433540896, 151573495648, 92833647024, 43629148512, 10834739408, 94573730816, 19387293568, 292821028640, 46101532993, 38055748720, 22120326912, 286396868736, 211485641000, 91115433168, 66376998288, 46572265416, 23972624440, 285632646848, 25202845568, 45552538464, 112528855696, 69508954824, 287398172876, 12912306592, 58534456328, 180272790532, 64295917060, 34337251586], [279294238464, 22062453952, 41406116288, 49033342208, 82139087872, 151592915456, 89443590664, 611547212553, 17132098688, 146602555896, 26913371266, 83928059152, 40785306656, 77801130714, 54514694706, 34949021952, 12488110372, 82034610240, 206100763776, 21303908852, 51637449476, 13270773424, 28208999072, 27235462720, 81234040960, 306312549636, 82029222900, 50587123328, 39978452076, 164620588032, 58473195024, 286924414072, 23881574216, 14297429264, 155312048256, 94495877920, 376602448128, 165238294040, 42060494440, 65641198592, 85475359240, 35009892352, 17641776992], [137749312512, 36715815488, 31558255744, 51603861600, 28578460676, 558396011268, 100287617280, 152583622476, 21989828872, 35051594688, 8622835272, 43616282000, 190106890752, 101301422256, 28124948136, 167813596944, 40733464592, 32389735104, 65707302816, 58614034560, 15019941696, 158153397266, 18357907744, 67675306032, 362944756098, 110829862050, 185019298272, 22581025408, 51015724368, 119073890952, 334004097312, 38098790400, 80354064760, 44305996824, 56144957505, 288332809520, 128797519680, 22295588352, 108082750860, 148562291320, 28731340416, 76506874508, 40808169508], [4304666016, 58998265216, 116687987456, 608513958432, 157110357568, 28838159424, 13955811456, 52722366624, 38277389960, 55655044680, 22509226368, 15825732808, 27584487168, 85516678416, 96652960128, 53531830488, 67864450336, 185573915508, 76817173713, 44644596096, 5896307460, 92401244548, 29499132608, 305565522192, 17036165664, 102626800656, 33061694244, 111607557668, 193142352384, 302709240420, 102718496184, 23133846336, 116167828034, 153109896840, 352081426680, 64595551954, 153552563490, 20257252752, 79240253184, 66790691624, 11751722952, 72517491088, 176193157064], [81635080062, 593857291520, 83400758017, 82988267650, 26954655266, 45300124036, 161537135492, 125046672608, 51754618372, 32715050056, 90361187336, 169007294240, 46928714056, 27179143360, 250033580032, 21754808080, 99684264968, 72922774864, 54424656032, 115491148624, 171445140496, 96857872928, 296928645760, 46430544704, 23933997728, 202370197072, 18925396448, 88943046928, 293283293216, 10884874688, 41597130272, 57984635048, 57307736080, 299360829280, 110883834536, 44531288648, 5457378640, 31743678544, 159951900320, 33271088404, 16349960744, 25375973000, 30445585732], [17218664064, 27070098472, 48906025040, 217478398464, 67593934240, 105035279616, 20178031872, 32054211264, 130791981920, 5367968064, 71549410824, 11072190634, 39047520768, 12909307464, 29478135426, 36760999266, 261178189696, 67185915480, 10186450308, 37895073168, 3788012640, 346737914452, 13535049236, 113973371136, 62985983616, 46245221472, 23620671648, 420046457684, 58301999364, 22776386193, 73319111460, 20046508224, 452700974888, 58295228544, 126817302000, 244653515944, 20045764872, 10429028256, 39888833328, 122876243792, 7412457408, 200748930904, 659038500776]]
private def p43_4Lit : List (List ℕ) := [[767186219338488, 1521524748724388, 2429410938627256, 496802950411416, 4114799354678708, 1567236277625316, 478142794802160, 1117846582243944, 2378651450407672, 4335496435848816, 1787348663286888, 863549527932272, 623620530023400, 3202357797050616, 1053636971083032, 2344332547516536, 1040521629502736, 486316897104672, 3063305345986656, 480871956267372, 2181285668154000, 1910593465122896, 767363470095460, 436580974753500, 875229798758898, 739429000088496, 2340252608028984, 936948384501304, 1914350221170996, 2449151653940388, 576207204939648, 830912828007444, 1331155047386368, 515735746107090, 783327615698760, 1368771978850868, 1522014322601538, 1827667780916970, 545641864783176, 6274463614711120, 1953908386803681, 3378358513575656, 2427693694971136], [519686405408448, 1713997380590696, 1935193433942164, 718979582801484, 2271197866822448, 951303270151656, 1212034682312376, 793517664893424, 743271486143284, 3352288571058420, 1097215944533496, 632363203292396, 1988466212830512, 2379185776055304, 752233715367762, 1892821655215260, 411781066495400, 658106124042168, 5001812349085800, 1706775881191728, 1755281565605616, 904231172025776, 860847584855608, 1745926353821538, 3177337925130084, 1573645189857504, 2574062089210458, 469177853503222, 1280018057037252, 3602044605417336, 1559051782930584, 1467418155216240, 590691375657808, 1282172413476816, 914490550538736, 858239219345153, 6512978862113760, 1232328507299448, 3005403457982688, 2118687445089520, 1738649021977704, 1210422807956216, 874665194147428], [717805742489784, 3252249792313416, 1271386864381968, 2354095156115232, 675135842475678, 1121382045832896, 4517851235636328, 2436326463023828, 730453912273404, 1669638240552232, 1455901699153440, 1389131463625344, 781532021991504, 690527755445914, 2983576779357112, 2665667963598544, 879300375951738, 847822907814082, 1770738580485752, 2072899403261736, 2099286110772696, 835196273647800, 1952090299450404, 1790567815183344, 624847859584992, 1957560752091868, 922387118201492, 875970219695376, 1542549321370928, 1591574985019304, 527570740066337, 1821933577932516, 774893047746492, 6823154570772024, 1063555021782308, 1762941073684080, 1308802204594000, 1312035852832368, 3618206599599252, 1286858544410352, 1927336622576856, 802830486877344, 534430118758656], [2801643173262264, 1513705157831280, 2103516441023220, 658838965711354, 942311338187880, 522439005704068, 1017358388221238, 2623491333662922, 1262292898045680, 890724370065096, 571867749295424, 1096367536002732, 1647355528607212, 2077196765474208, 1660156246991508, 3040830316165152, 2185732080541320, 1313092208881704, 1350078845900916, 1695356183518072, 868722583906576, 2965907146087992, 778170194086776, 1249877534673128, 1662350285285144, 2287536594173313, 3209781117971280, 668067993106452, 1859736822441192, 2032798606112208, 5902773116573412, 1315049750181236, 1700167608492120, 859348058818288, 1658633504088816, 2706039248567016, 1950948540067176, 941405425490434, 1913758663868432, 1699119057828240, 798035445429344, 1097085861023280, 940335771065616], [375119639038368, 807664975705680, 593681016272880, 4156607269406376, 574536267120240, 2192013857351376, 3349576682255640, 858169732849372, 928390668355920, 350258994608624, 1989686750065836, 345273351176580, 5575504597074168, 892525374356336, 906209155969208, 1502588742513704, 1493784579000432, 3186176407411808, 486550171102432, 1655715996512616, 468291091239033, 1695726788343552, 444578163264552, 2522503509451776, 1839046223475000, 900880586136668, 1656114877476472, 4849337027053818, 1213404051632020, 926841640959172, 2259558923317552, 961844643868968, 1159846821005808, 2094113048900400, 1695998491781092, 3164283800399676, 671046607338434, 821351781554772, 1249820804161368, 1650715981683354, 641193049947378, 4254800890626564, 2678670430665696], [802225245645360, 1876565892801776, 1052935699520368, 1564213396362480, 1054829916266336, 894516327409284, 1939011479968776, 847410568838160, 898699066420948, 2314107400551660, 1224119069880408, 1816075730431952, 3151095993076080, 1039604928961752, 524575481802996, 1879710595087293, 1516011135593648, 1050326015702670, 4151737519643736, 1031888415776064, 2015774698958160, 1023908641214180, 3195029933284984, 3455711593059816, 5776671244764960, 788735260767624, 1402542640080306, 2079221120113768, 684025530724968, 1864943446232394, 874681665847038, 1033017697538832, 2812466651885392, 2411907044239764, 709518167269692, 1866850462717280, 2632820271440112, 653860226992704, 1881070790467608, 1388464653242416, 1189574216191488, 1054677957911384, 614869667744104], [5904761528950656, 836795499734076, 1339208176963608, 1960330222944608, 1236702580746864, 617378349204128, 742630857432784, 536436492310290, 1778827699715184, 2766668736998424, 778648973778565, 2284236721941600, 833244941696744, 1471986527046204, 836436914003700, 1507571409027936, 2251730351960058, 1301776318092144, 629281267277976, 1972754709502946, 1241813098780058, 5149482883193976, 1615113546398400, 1314303150724480, 945632996803312, 1629058799904840, 2506533228021816, 1992765963684384, 1166563251060348, 1440530102216736, 2324508098100744, 1369754392326700, 3985113898806300, 740992064240744, 1640369053369632, 1190183822116800, 930062853642480, 1986885711595772, 3399947126453716, 712284931651824, 1738879315777204, 669669048584040, 762147845647920], [1504543237432272, 1255817988208504, 1584703614986480, 811448875693872, 1719359416697704, 2045798701002873, 628285886362722, 1662887315175792, 756117694744052, 3454511315337186, 1837134939280050, 709986997745764, 947751282865500, 2805730607644656, 1071608573842320, 2835363713422776, 1115237986091560, 881145497401188, 5828807960245956, 425775705310488, 3141208910702964, 2427341435700040, 641111185570784, 763162120978776, 1170478659093372, 1154457843644592, 2000976415276656, 1329026392926896, 1953213485361000, 3957909325788072, 964094216273040, 954056231200968, 1892758653467216, 619961948648172, 1393177945750296, 2355162439363432, 2546345071581612, 767660754178596, 600376867378992, 2222576089259552, 1584408727376106, 1591166630077696, 2127354803340176], [485474286402927, 1634403516297936, 1850766910408992, 1765306064585280, 1111813608222540, 1693309308931632, 3186299319509520, 2704413730190296, 1001641831917816, 2505660395382896, 1814852098857504, 1322105300210832, 1131854157993024, 1012612628507540, 1631164733504240, 5108589453764840, 871401022948596, 955308983181092, 1964396084709688, 789058882161528, 2080664086399344, 594436991327856, 1469132564736360, 2067058276201824, 960053727180552, 1685446346273984, 1398136992297496, 987496282343592, 609766081587568, 3071715537509392, 625314661419730, 1963538927665116, 939077630454648, 1621674046925328, 932825268665740, 3143170502339844, 2561764801297208, 1761369817769448, 1104778846910328, 2292210171125226, 3419405769168180, 1393310292408132, 817223522735106], [186052531355712, 1223414496684528, 575033999698560, 3456709309109592, 633119811910752, 949089540606048, 6074008876949568, 807097866102776, 968911511077344, 535350077420128, 1648281100674792, 451521151991196, 9943595938176528, 1364744112794224, 1128631099930612, 1972169459684116, 1225125102334176, 4856950614631792, 660768970988744, 2213797644627504, 821466386504886, 1182831962465964, 693198599165688, 2445251527445508, 1617617606688720, 638437029110680, 2543634292628528, 500089789589820, 1080671538824240, 1193143650221738, 2459749593749672, 1338863208782832, 1068340032148530, 2845472632920162, 538368419019704, 594579481356312, 728149402032532, 1336994928029688, 1476318092293521, 416433451267068, 1057513972842348, 2520033522262728, 2068471126331160], [2800124075380476, 697546423967100, 1218985706638392, 3495397849913188, 1817891412728064, 688078276365712, 826096904062952, 850560736050132, 2299810284308256, 5402384721120048, 1040083579571882, 2072112554377728, 471324887716576, 1912622262844344, 1372284949891464, 1346646164208000, 2130144143250564, 1703088227789808, 1003304826603504, 712426580806294, 1595053924456756, 1118972700646008, 2742204805046274, 1923316499747666, 632609775158792, 883613929712472, 2976956064752112, 2686702821590976, 1793531058852984, 1993629495100320, 1383209723293080, 551222130707648, 3296522907707064, 1006174601702521, 2045646176403300, 1586917472319744, 1380401447862144, 2737254426643996, 933039572722556, 1021196979545568, 1716009663588728, 991795192421904, 1183107524853624], [398988884211390, 2006458340081136, 1182404181169128, 3032058013519800, 1689521497338360, 1243888890510360, 5397546667088784, 1572084865335536, 1869611738732976, 3698796746650474, 2162503038610368, 2168044540128816, 596419748719458, 1454522497574266, 3047571416789092, 914032465999984, 1539840485507688, 856109802975820, 1561273240451972, 1474428344453136, 1512832693355232, 751159617348576, 2271912853184256, 3879271749197652, 837607099923420, 1451142878814736, 2122138222268756, 1714853275169496, 931423751033321, 557318341143152, 687627760609124, 1056974849794104, 1615185559513200, 3114533755902504, 900261565622048, 948931742040264, 461394209435032, 2023305842955024, 2073655563772272, 1798898271791892, 1578271811837160, 1107952710821160, 777243931049796], [5559502475349240, 806069111476536, 1400953986074994, 5762292961204814, 1738198046022660, 693342073026056, 1455542649907036, 1258871130379704, 1101970022452296, 1423236245949552, 1018528938072916, 1735395233797968, 586803591050744, 1404844822262064, 1988833795973424, 1113421627916832, 1777059707299944, 1885282816385424, 1291833313134912, 1247347625891324, 1640706416954984, 1920323370767472, 687122697883428, 3091351584471013, 641752219037824, 1404830543625648, 1261872229002336, 1908636386678952, 2094317976114624, 2899804627248336, 2003426022275832, 709700755214776, 1913526162103344, 1599450984464498, 3345005115150888, 1330274701771920, 1622037688842696, 766064587060484, 1654536826548376, 1083423961069512, 478610199891700, 930230375649828, 1803667856973810], [11048481607358352, 645569643919344, 890208673658340, 1555301741418172, 902457104008776, 914228580208720, 2682447240730424, 1653991728358416, 1576841565189912, 1934675894906664, 1668289220558888, 3211517487002472, 721690528828144, 1408669902034800, 2394202146169824, 1349831276948760, 2442296124745200, 730308175003284, 1325170869329745, 1763282833941880, 3184813628792788, 2326837152105060, 890961106249992, 1176623218870490, 1004400936002336, 1128326212104048, 1982094721205220, 1988806156083060, 1024384793122176, 840323768695812, 2324014921569192, 1040399705906864, 1923874797525666, 690502528999276, 921860217003336, 1602280475881458, 728423730028722, 1200254602284952, 2010880585183280, 1072616021263032, 764691922660784, 672406694804952, 720763221768108], [13202191466532, 744022522575804, 361011417933048, 1347123891963744, 626342645291376, 3716781271312608, 1180953699747516, 959735585769084, 827226231309024, 192923720995068, 2824422733826496, 189306178510584, 2080148992690392, 2408662949504319, 767186219338488, 376358999095584, 515463106020672, 345008780209152, 332665059580920, 2553970760364240, 5607687525710976, 751716629649840, 372011261287902, 1800595573200432, 4112457890093424, 575547983459262, 4604596369371774, 482253412440192, 1393493235274656, 613638558821520, 183223319892480, 5850947258949744, 1010347241070336, 1182056193404856, 666097512774624, 1393411658419776, 594890517460680, 4064462986072248, 594876991262688, 749888211619104, 11180155250571372, 416102047751568, 1477028876366616], [1183119392960952, 1173322378751616, 2031366593049900, 2968658434858898, 2461367557089432, 1420215984917180, 770100767686036, 1957797850210032, 2786214640141617, 1443118128003336, 1634117252467096, 648799443324096, 1069679135972474, 955990156407024, 686254722808104, 2281933260182010, 878102184931818, 3472989954940920, 2140005799469808, 582997733730416, 1882161011812148, 1167400067766696, 705977994354624, 1799592082929508, 1338675457439764, 1378885529265336, 838085632346592, 843379405604592, 1125979359018744, 3276997537623516, 1931550882283956, 1352556196167184, 1040629849507284, 978630881531360, 1983205056159552, 798953645999088, 3586442374832172, 5370360410182640, 789209591344480, 668440059621144, 3381256346487688, 1720171131306432, 1535311586943456], [612877311651612, 2219021961305088, 1991474223866802, 1720834348485805, 2051822218248804, 879534850233610, 852422042265218, 1686181364064360, 1907972527072968, 1451846899772580, 1100939176633364, 808175178499344, 862172300670364, 947699939395416, 1743948948035184, 2061424681908456, 589210864066644, 4500913910409192, 1263683523652536, 803882314894840, 1156765453020712, 800914069331472, 1169169383141952, 3271801293478544, 758781486598328, 2173527399091956, 793647392040624, 669216034911456, 3058728940064556, 2100445706131428, 2366906223575088, 987442987248632, 640199149858728, 2282728650932848, 6237829540212336, 536983280341680, 2027630478897810, 3157486411579888, 1329154032683312, 1669868306105832, 2036727606788576, 1598562417237072, 1159448634025704], [4953545560660464, 496466597853744, 404664051186408, 1882017481205160, 503788104458352, 3201563885586372, 2381148527870712, 2491671990467488, 651897797398140, 1863609059368724, 1267101936735432, 1524403541633352, 2142385872954000, 1944446661977216, 3643153324242656, 844962130928840, 675986581619256, 1507287146673392, 1806910309460824, 845624405054640, 1576556563900632, 985209545300616, 539843158028568, 1380518378772300, 1880614224960624, 1513919861092880, 1455017861631526, 2073353829083388, 1464278543964352, 626164107813040, 1226195227047856, 4993749457208568, 854554570159476, 986085981867780, 1666690603322248, 2358139505206350, 684580950467312, 3048686057196336, 1155602008478178, 1937335366726902, 1651303416986256, 1870727185625649, 1078242090254712], [1503154452357168, 1830367867242720, 2356577665683096, 1088471036557748, 1456481096661648, 1092729948851960, 809588058707836, 2319770630774580, 1779825916953696, 979078738359816, 1852478103749104, 885679380657000, 1176522610314500, 846223410589164, 3824355238492920, 1364850380206404, 1883620226261538, 3373655814727200, 957850148410680, 1088685555150188, 3030410829869792, 1810829491875048, 945013134866064, 1829701487013880, 724708103276728, 4116214793879322, 561073536477048, 648134600213856, 6297773430402294, 1217414264317986, 1820396933988792, 841010224513588, 1170747177642948, 1259582360774864, 4792534709160840, 426234064559376, 1097655728327409, 1797463118825240, 874374818875768, 1094107555609824, 1135556823987712, 1072062354894624, 1007037638368752], [449857669550832, 2432602470358608, 3234956987048448, 1190147480690880, 1762494290925120, 1532506783397880, 1895277842970642, 804436791531616, 1068282479161020, 556434535568120, 1511071991899248, 3685679938964724, 2031841677769020, 1573988008965488, 1203684953197256, 1290084528509234, 610044252214872, 2267135373656936, 676585308151282, 1901197782352482, 1956368074082544, 629523357951528, 2360220612368232, 1019974603809984, 1569261793827768, 5098502588176352, 1741244149893100, 2041950249127656, 1171255268921848, 838662513753628, 1772366740919956, 2460427947330225, 536532163296240, 2122896380526408, 2715100277864272, 1420596009049188, 663618336491924, 1625191753177176, 2316990039074916, 1073679302734128, 3266623235708712, 1035744787471992, 924962129989236], [2558264131153656, 506707392670056, 437220121652496, 1065957730871232, 650193534656304, 1957130902703442, 1422538650404436, 1350757847642096, 545098803163434, 1520099860202854, 1301114292005988, 5349968175938616, 1460209445304504, 1264932731072320, 1914602927799184, 1139377938355132, 757698161444436, 3029602827255160, 2005666062591716, 629871122907000, 993243873876072, 969528823565856, 9404708713846452, 1034793775947552, 1682601775289592, 810541706379880, 1024203200788241, 3348493711170888, 880735671282560, 1248979550741768, 1756170449909624, 2645538784976364, 701606498673960, 735825307071360, 864619588094900, 2416617660025524, 1965137344431064, 1617269995078128, 709378581160752, 1659622769623362, 944795419082040, 2411002191293568, 1347575410327152], [239200930573560, 1275932453799152, 1573791397418020, 2105483868874488, 2655464811116648, 1411214460314736, 850711394183664, 468168854022624, 4429348702373008, 839371519075296, 2186986358696208, 1228224713045756, 1162511484238320, 515223299006256, 520222752652236, 2370122236947468, 2015412247757216, 764592260022480, 1484520350960472, 5406023968130592, 1929778624325304, 1711967829763169, 1202152973620600, 1742744206567608, 2078963976616944, 554699534124240, 563064946877760, 1718423163633448, 752985400861848, 1994624228821542, 632590388974680, 3256138662114528, 2772718544224636, 1399564477624908, 1124061650754600, 1189575098906504, 1453287636847920, 3932570539309536, 1159212814797318, 783650771749420, 3029662906601616, 566627504573558, 2988409517530834], [1035665368323744, 1447038896685024, 1953683811277344, 728313122268472, 2120136113314416, 759805143228304, 490820971623032, 2551719200243544, 3532502801814912, 1431214177096020, 1337453261327648, 655619949138480, 683839211518708, 1824513022303716, 4691928856921080, 892630293971808, 5976331749382065, 2237082013391160, 1641065928587004, 2887436590865014, 2292525004316992, 1858779222657132, 738434048964864, 1290807251939384, 474062668417280, 2912918731255788, 761351236952088, 712585695222000, 4167376157481714, 714299250598032, 1205279649519192, 1607718147053306, 1626312358601442, 894245412780424, 3457051968663540, 411292761875112, 602603056392696, 1672640267173516, 609322784656412, 1367350404053184, 986065022177408, 956110390064448, 1842071488333272], [802391530474080, 2305397951219764, 986687851280744, 811813450917984, 924869705554816, 2892700070817396, 1064895955063368, 1924069235196480, 1095433362331808, 1752765340577370, 738093538532856, 838945170750193, 1196838739576560, 5547533655429168, 2578272622276548, 1506482939022000, 952006740042592, 1841199729702396, 572396032793910, 991354505187456, 771014536392024, 1765177739102026, 1170329811444914, 1752036063423024, 1869424480649784, 2005181149710960, 1641177363721512, 898086268890608, 4547694989703336, 938052839990136, 2372098026157680, 615501279970848, 1266679870598996, 1808636235705816, 3411457542235608, 1716229250114740, 797491219011324, 1121151565332720, 1343573152603464, 3791081790140264, 798883971197112, 2387983906106956, 1926912283479380], [344245639754232, 2016984049684488, 2017465097684544, 1198231099029072, 1529231426277792, 3113416939374648, 2008696250787297, 698028841912592, 1827903531107394, 401482311082792, 5449618308048672, 4324227396343506, 1711996980280878, 978526843051048, 1193402173079104, 960305129754676, 2888630177123316, 1250094255173392, 573553853775440, 3086629798708752, 1351299265309704, 771691494599700, 1580451713436708, 887251245101784, 2100788715953916, 2849145444666976, 1217406687000272, 2406926226059688, 985371908755892, 576970339103480, 1514750835441152, 2298474210683736, 787245765590664, 2676118679069184, 1552606043745632, 1403334751085616, 410644008312568, 1349543216822316, 3106438625557872, 894626911545240, 1902274854475956, 706265331794172, 1137707086284858], [4335988825209984, 1566778387274271, 3022122342019326, 1280224572157112, 1174148615709756, 1777748130785648, 1673249415359344, 6396382931095776, 667969003219596, 2201590680239856, 612612013926112, 1713348494391408, 1769417754456872, 1166832822119376, 768130767572832, 875628197309064, 786483223705032, 1728944030358516, 2285273225333664, 764509771486400, 842512382823908, 1506963503461428, 1258457792925456, 751485522794680, 1103787474749296, 3544194874725360, 1470963756343464, 1162028479714872, 702645449424096, 2116184060835504, 1461614402628696, 3306956461624768, 1291459529714586, 403662565342736, 2001730433677176, 1338052916939868, 4123909206561840, 2201953880537072, 1316668861626244, 886660196462700, 1316581883263528, 825552176754930, 538594445768568], [1308961266821532, 1881690813687300, 3174939539318280, 699469762413024, 6199758492435864, 1816581255174648, 1007936772140712, 1088551737045016, 3006976713802896, 1435518453393200, 2027515152571440, 3652372548116088, 966929987227344, 3095098783412096, 1708878690078176, 1855154937912572, 1062526087926048, 1586335580924720, 1224159784846444, 849924635668284, 996775601092512, 750096843488352, 5516522915599362, 619563652426224, 1295952800856804, 649854491678276, 921123884641096, 2199255432675156, 1747678508331952, 1276568809772056, 1056428353805560, 1889337530672982, 556098159222336, 775505665063800, 565878820672642, 1545581518826970, 1327300289483456, 1374321639889704, 843637886748792, 2128058022251745, 1353388232871156, 1856999241359088, 1144794166085016], [910183904669952, 5196460663992592, 1160361862809320, 1913151348814872, 953423454004180, 1833086664691068, 1650496213207728, 1370914017764652, 1724985775062824, 430825140671592, 1882740762345336, 1633940623348180, 955503789141762, 443650954011024, 2263813104406392, 797534220782064, 2558242800848080, 1003942452963504, 740469680621304, 1979398263484608, 1685407785082692, 2906742715262650, 2668753675336424, 1147576146866484, 1227357442476294, 2031319420920978, 511624002399936, 2707485673098848, 2789784453131136, 554037052131960, 1063452628622112, 1074301571800992, 2946253857802568, 2917936844483448, 1630798166353329, 1821038837884432, 440515606795320, 852737059078224, 1732516163033388, 1031030086552352, 590213944762536, 2307517544834236, 3998477086079348], [683787212007804, 884025218759272, 1107510805821938, 1370463215403876, 1823106156917044, 4127249808651768, 978482375141064, 861232653246768, 3061386234878984, 563415811758960, 3397994387600376, 816673791168058, 1644633379066008, 672558820527624, 379711841612898, 1875063390604098, 2687834295661264, 525675317351352, 1011715827544740, 3512575094413104, 1062000655757712, 2772718544224636, 724105982740148, 1201735620373584, 3093309030768600, 736780343046984, 1039409005975392, 1034013700515572, 594255771428676, 1486348869500913, 1689651940946916, 2068859790987408, 2490670079222888, 907839716508960, 812325084340740, 1816884595986808, 1254836192765064, 2199976095222144, 1035581929835808, 1020878361519608, 1703694675596976, 5109731313018712, 4199300524009472], [387442004229504, 1560356874893134, 2391591826724420, 651096773090616, 2147824846348954, 1320999091708242, 853101612021456, 760862701986564, 1316993680813820, 2279972904773544, 1392293761334772, 632635612738936, 1434295033339680, 2487135953142072, 786661688245740, 2558602836179064, 633223056396664, 1141076252233584, 1749454248890448, 2896069755943392, 1942025230592520, 1093872522206368, 783478985313200, 841940779970292, 1550910663129417, 2734031751288528, 2915449222043412, 619553277662108, 1424073685537560, 1970976490589808, 2989789892524080, 2315018537754528, 818573775550208, 675268680263088, 1621662528758880, 903961151156122, 1170216397866816, 2005988621908560, 4984777491796680, 3253667186022056, 2666522028818784, 1893253408988212, 1483300637654888], [1089792372756336, 1976368832888160, 3476972929349352, 752764346484548, 1556176543887576, 763491014159888, 1000569797140876, 4809861139746924, 1894284722319600, 1416323307249168, 869032742144272, 801601207869816, 1569422851824152, 1312418349223584, 2518087248337656, 734450842573152, 3182048848326456, 2135206538154456, 1973230724940360, 1540536069658649, 1260967886353568, 1330789629619380, 1030819646786352, 845275264025464, 439961046242740, 3224838651651174, 748907468095200, 615244723632552, 2286526030198128, 1365401126141232, 1146720071026188, 1419138734250748, 1057968707188656, 548450461763252, 2618229692186226, 4979615056331376, 2533794584714640, 1206143633137670, 426820231089034, 3178682496354576, 685992047091136, 2011465680962040, 1705610164554408], [300588878115936, 1163411573008108, 1439392436683064, 1556660273719200, 1902740297865076, 657150013931532, 740003986768848, 519743101991016, 1617193941784400, 1975651415682408, 889037431887036, 2654358763167460, 1224750265585248, 1337287454292996, 563676677203065, 1390610702356218, 2687709461526256, 1810038442193244, 3062730558261456, 1028935210298184, 984624691860216, 764099012846920, 5086405277764472, 1612578463783536, 1961478243419970, 989586874639920, 1438057912038444, 3664031826536498, 996400601529330, 2311846770277908, 1522565186264604, 844050010550400, 4972046039294432, 1046151361603176, 1123715994881016, 2184660814118896, 4089350725231392, 680632189267824, 1710327515850192, 1973204891042288, 937898592472368, 1636016998410040, 988602582426128], [471719108577168, 1836349111417112, 1839206337679024, 1297623008977392, 3030393828903032, 1892214410047482, 617050417590372, 1261598403278208, 1162855137058744, 1745303548129509, 684633042444156, 608015955161936, 762264785011704, 4164067640416008, 1744228263473250, 944241941970048, 1563906612232304, 1216811296915338, 1458942335033802, 650947194334656, 446097568556952, 2375471369722256, 926989973626072, 1343314033046520, 1200520146795900, 1276138315647144, 1340800559084400, 2241045636003364, 3181351667074644, 5085306152583000, 1496863123209600, 398681206458192, 2523855296724256, 1143325583414364, 2267210173258164, 1898151494861360, 2742894380555868, 748414735477416, 835283657031072, 2980656767016928, 519952653208692, 2307132135021392, 3808174455401920], [372105062711424, 2351148802794336, 958707618247680, 2304278809420464, 887916102776511, 759189724614720, 3000093996363888, 1607594636472286, 1181175980064702, 929820951437936, 1018583488154832, 879122256338712, 1591344361282560, 2694268424737868, 2244060008394692, 1690271664931112, 936956120488380, 697632211515104, 1039779535172848, 3576677170707552, 1589750390600556, 1096686072441096, 1338557103044016, 2585933150491656, 2665740535078752, 1269176269100840, 5016828983555896, 917863695295608, 2134938694715416, 1259253673224916, 411364678625104, 2252267358291936, 1361479417927260, 4538660313640644, 1055298978463600, 1148001020770608, 892781990455784, 2461260326422512, 2376493708487202, 812287931563128, 2008663180866264, 527002515059664, 1598986547680656], [214758050219388, 3707376682247808, 1828640630619984, 928090192602288, 2394932568725232, 1859968767843696, 1653218824815072, 635205805432936, 1919762131914336, 1575565388779988, 3221383420036632, 2988205390233096, 938918720662740, 1407235284333524, 1141597272917720, 949045655660528, 1696794536475768, 665792942057312, 502635298116520, 2541490604209032, 1105357577433840, 778419639678816, 2139668185421136, 5115618317065992, 1211485165037016, 1577167722540896, 1315036776083176, 1625587545814596, 970670501720122, 526367537765224, 815590956883372, 1758271288069644, 608067002492976, 4888876855112688, 855419823821776, 940216174510296, 331134833906804, 1612736223587142, 3404313334422960, 3100377950504748, 1640012395426866, 1680258620011218, 1268730867215817], [3794253179693856, 1066892579190000, 1510091782199016, 497455969435448, 1308375596524752, 1495957715535008, 703688034415120, 2012755818686052, 2234985660569904, 920881605497520, 2747577235937884, 1228448907589524, 1171060214570336, 1775647475399496, 2230140161185992, 1696032732873648, 4175215438152372, 932309808632940, 1265473883155122, 2167984504755356, 5335093599771584, 4219990130428056, 544105097180568, 868504828860820, 1486216445204032, 1573720568957952, 1917994661658072, 815230699202346, 1457287349439792, 1104452873704008, 3239957195262642, 1325511145664554, 2500730348648172, 594092290513544, 1360982361442584, 1595576241627012, 1019990621862276, 894846943213505, 1340466032246200, 1331442218311152, 626755966100368, 794449724956656, 1157377814175480], [2330977114251840, 1298138760496560, 1976440121874360, 890010266615860, 1374878790201360, 1601571985213336, 1300553480617832, 3408035170364592, 754695345522978, 2277386001156912, 1641432654239600, 1026656969479008, 1662741894883444, 1168835211227112, 570117915142128, 1871607844435956, 1197473423091036, 5416390523016186, 3347058428389440, 796372726502560, 831187375263466, 1566618133437426, 887702990205912, 1064811934520144, 2036483062993208, 1879260989029560, 1328870418116688, 701872789135536, 648515523312816, 2929887024088248, 3016952874085740, 1950806343556544, 1124032331983545, 687395914946308, 1063413789706140, 892734751324488, 5307648341675736, 1286830873228456, 921489584656448, 699546509756100, 896578362809588, 2801206404841416, 1604782513035108], [755736103809504, 842812609506792, 598170856061280, 2158387604632464, 607317975664896, 1451700431493000, 1833546630063744, 3195121800302162, 821892445129272, 2057139246913048, 1674898124364438, 442014742089906, 2952316920055392, 3248730354640564, 5977345381663780, 1150266719418256, 960970410553176, 2607844977457792, 2564877061867568, 993266128477740, 1506236005861308, 1608319615644912, 441779142459252, 1869129152565816, 1107346927901664, 2116069613751976, 1789016443053620, 2560767197700345, 2573157567037016, 663886127569760, 1677066107556752, 594958643348304, 962970823084728, 1503947179723704, 2806860079958096, 1658024306362332, 437714223233248, 828298432209576, 933172247761500, 2305716716824044, 592072308295992, 2885242986663522, 1723895089698480], [893114243368398, 2229846133617330, 1762713173506404, 1130590539300048, 3163977163917192, 1064249261564784, 2056588366375620, 1127081342898560, 1627271652092808, 963619380182320, 1325185277735904, 6710869902221160, 736627919809032, 1930447585564720, 2019927902165008, 1547384270168500, 770996570269968, 983345208000592, 1081262425599332, 2419045419704412, 1102244587508448, 715771687009008, 3402761821186521, 851580182969832, 1011107807821488, 902718873022432, 1153796199872120, 3551060866300944, 1638066131085848, 948203104445408, 1763911247289320, 1942199882776362, 466593384007200, 3510729045325428, 591697022913968, 1998629726021352, 818640092427964, 1191560822113620, 4264523773006008, 1699486268225136, 929873250529434, 1264127554853880, 776576393656908], [460771025312088, 1903846061143288, 1856904566819960, 1111171960098168, 3112293928500016, 2060625258744288, 1555007569785600, 647295771347448, 5600415373876832, 1371638178278736, 3275824452895776, 2290037005519000, 2033532397536672, 658204114107300, 568726396727304, 3351239416779288, 2052628895150020, 592886950005669, 2497204651751904, 1585677573065232, 1827892487425392, 751696435800082, 2080296524013692, 1930231059415860, 3766307192503392, 582157337600700, 951139604243784, 1803238824241040, 563202517681104, 2155756572487884, 756354894405042, 1614344803481736, 1671361771604480, 2020160412166650, 471208352005338, 1455981681481648, 1963238139913632, 877806356871456, 1917943021065900, 963343615758488, 1996163774030736, 666644277508876, 667602259279220], [1583465445777024, 2898987934566248, 838690383331636, 1379288706703836, 710812187629544, 5490644258647356, 1646754123552984, 1935345752394480, 1042622570736400, 502537708222548, 1012004336303256, 1174253085677090, 2035012490165889, 1051636077415536, 1362292064859240, 1773412189757808, 1612789575629408, 767291741586168, 908476211327916, 1469835995840544, 965739744944130, 2748884911335764, 1484755638953188, 1128150342794370, 3586740690814914, 1923522525443064, 1771397582995056, 1538715306179056, 1812787532726040, 1252412303799288, 3267720877442304, 849237027462096, 2131347250382824, 1821900995225520, 1275310502578872, 3272397628125296, 1275302685856380, 609002841524520, 1751617935186384, 1732463052623956, 530459747398932, 1780464834949400, 2333518663564456], [4096300141664256, 2772107591452926, 5365888280892348, 1757135898920560, 1002612554812536, 1071949527655648, 1881144484870376, 2773787878935753, 1055262833633688, 2001391687235544, 784302266401346, 2051703595695600, 2870649829968496, 1059049719751290, 643147291777266, 1178686567978512, 1368373735185588, 2113915041155112, 1193997637725120, 1179997604250484, 839048430882508, 2796511925917464, 2054767554054336, 1056772459847600, 876717656450912, 2070071248764132, 1598042753916228, 1495288117947120, 750323918487084, 1535389027942752, 1965262451179200, 1913230247507960, 2191667229048444, 573090347053360, 1458983580776304, 1127979865916376, 2077940505442656, 1696808789816824, 1944260642841968, 697920636392664, 1232820956098136, 1077537287107044, 788163659077200], [482940292684158, 663757321013024, 954369107026129, 2466705908719794, 1465248790785482, 2924021397300348, 654529535650020, 693188398192440, 2602075637337172, 325679616275736, 2285094192564984, 499034745162440, 1142174455904076, 442026002355168, 431326067148528, 1238659420789488, 3483358288725416, 813191085330096, 589300221470352, 2066705039062224, 562029833419416, 4226662898345876, 472925347186768, 1534480679847336, 2062604200174764, 747207903211380, 713193234792288, 3957817408376272, 774708713504544, 929747202250416, 1445419471998048, 1198640867610600, 4953635075406496, 931445222872656, 1444986471503370, 2912521573848680, 791622979331520, 1185417432570096, 844540343124216, 1516979931781972, 912566482656120, 4199300524009472, 7498164141111340]]
private def p43_1TLit : List (List ℕ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16383, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 4096, 0, 0, 0, 1024, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 256, 0, 8, 0, 0, 0, 32, 128, 8192, 0, 2048, 4, 0, 0, 0, 0, 0, 0, 512, 16, 0, 64], [2, 8192, 0, 0, 0, 2048, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 512, 0, 16, 0, 0, 0, 64, 256, 1, 0, 4096, 8, 0, 0, 0, 0, 0, 0, 1024, 32, 0, 128], [0, 0, 0, 512, 0, 0, 16, 0, 0, 0, 32, 0, 64, 128, 0, 1, 8192, 0, 4096, 0, 0, 0, 2048, 0, 0, 4, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 256, 2, 0, 0, 0, 0, 8, 0], [4, 1, 0, 0, 0, 4096, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 32, 0, 0, 0, 128, 512, 2, 0, 8192, 16, 0, 0, 0, 0, 0, 0, 2048, 64, 0, 256], [0, 0, 0, 8192, 0, 0, 256, 0, 0, 0, 512, 0, 1024, 2048, 0, 16, 8, 0, 4, 0, 0, 0, 2, 0, 0, 64, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4096, 32, 0, 0, 0, 0, 128, 0], [0, 0, 0, 1024, 0, 0, 32, 0, 0, 0, 64, 0, 128, 256, 0, 2, 1, 0, 8192, 0, 0, 0, 4096, 0, 0, 8, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 512, 4, 0, 0, 0, 0, 16, 0], [0, 0, 1, 0, 2048, 0, 0, 0, 2, 4096, 0, 4, 0, 0, 0, 0, 0, 512, 0, 32, 256, 0, 0, 0, 16, 0, 128, 0, 0, 0, 0, 0, 0, 8192, 8, 0, 0, 1024, 64, 0, 0, 0, 0], [8, 2, 0, 0, 0, 8192, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2048, 0, 64, 0, 0, 0, 256, 1024, 4, 0, 1, 32, 0, 0, 0, 0, 0, 0, 4096, 128, 0, 512], [0, 0, 32, 0, 4, 0, 0, 0, 64, 8, 0, 128, 0, 0, 0, 0, 0, 1, 0, 1024, 8192, 0, 0, 0, 512, 0, 4096, 0, 0, 0, 0, 0, 0, 16, 256, 0, 0, 2, 2048, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 512, 0, 0, 0, 1024, 0, 2048, 4096, 0, 32, 16, 0, 8, 0, 0, 0, 4, 0, 0, 128, 0, 0, 0, 0, 2, 0, 0, 0, 0, 8192, 64, 0, 0, 0, 0, 256, 0], [4096, 1024, 0, 0, 0, 256, 0, 8192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64, 0, 2, 0, 0, 0, 8, 32, 2048, 0, 512, 1, 0, 0, 0, 0, 0, 0, 128, 4, 0, 16], [0, 0, 0, 2048, 0, 0, 64, 0, 0, 0, 128, 0, 256, 512, 0, 4, 2, 0, 1, 0, 0, 0, 8192, 0, 0, 16, 0, 0, 0, 0, 4096, 0, 0, 0, 0, 1024, 8, 0, 0, 0, 0, 32, 0], [0, 0, 8, 0, 1, 0, 0, 0, 16, 2, 0, 32, 0, 0, 0, 0, 0, 4096, 0, 256, 2048, 0, 0, 0, 128, 0, 1024, 0, 0, 0, 0, 0, 0, 4, 64, 0, 0, 8192, 512, 0, 0, 0, 0], [0, 0, 2, 0, 4096, 0, 0, 0, 4, 8192, 0, 8, 0, 0, 0, 0, 0, 1024, 0, 64, 512, 0, 0, 0, 32, 0, 256, 0, 0, 0, 0, 0, 0, 1, 16, 0, 0, 2048, 128, 0, 0, 0, 0], [0, 0, 512, 0, 64, 0, 0, 0, 1024, 128, 0, 2048, 0, 0, 0, 0, 0, 16, 0, 1, 8, 0, 0, 0, 8192, 0, 4, 0, 0, 0, 0, 0, 0, 256, 4096, 0, 0, 32, 2, 0, 0, 0, 0], [16, 4, 0, 0, 0, 1, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4096, 0, 128, 0, 0, 0, 512, 2048, 8, 0, 2, 64, 0, 0, 0, 0, 0, 0, 8192, 256, 0, 1024], [0, 0, 2048, 0, 256, 0, 0, 0, 4096, 512, 0, 8192, 0, 0, 0, 0, 0, 64, 0, 4, 32, 0, 0, 0, 2, 0, 16, 0, 0, 0, 0, 0, 0, 1024, 1, 0, 0, 128, 8, 0, 0, 0, 0], [0, 0, 64, 0, 8, 0, 0, 0, 128, 16, 0, 256, 0, 0, 0, 0, 0, 2, 0, 2048, 1, 0, 0, 0, 1024, 0, 8192, 0, 0, 0, 0, 0, 0, 32, 512, 0, 0, 4, 4096, 0, 0, 0, 0], [0, 0, 0, 32, 0, 0, 1, 0, 0, 0, 2, 0, 4, 8, 0, 1024, 512, 0, 256, 0, 0, 0, 128, 0, 0, 4096, 0, 0, 0, 0, 64, 0, 0, 0, 0, 16, 2048, 0, 0, 0, 0, 8192, 0], [0, 0, 0, 2, 0, 0, 1024, 0, 0, 0, 2048, 0, 4096, 8192, 0, 64, 32, 0, 16, 0, 0, 0, 8, 0, 0, 256, 0, 0, 0, 0, 4, 0, 0, 0, 0, 1, 128, 0, 0, 0, 0, 512, 0], [64, 16, 0, 0, 0, 4, 0, 128, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 512, 0, 0, 0, 2048, 8192, 32, 0, 8, 256, 0, 0, 0, 0, 0, 0, 2, 1024, 0, 4096], [8192, 2048, 0, 0, 0, 512, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 4, 0, 0, 0, 16, 64, 4096, 0, 1024, 2, 0, 0, 0, 0, 0, 0, 256, 8, 0, 32], [0, 0, 0, 256, 0, 0, 8, 0, 0, 0, 16, 0, 32, 64, 0, 8192, 4096, 0, 2048, 0, 0, 0, 1024, 0, 0, 2, 0, 0, 0, 0, 512, 0, 0, 0, 0, 128, 1, 0, 0, 0, 0, 4, 0], [0, 0, 0, 4096, 0, 0, 128, 0, 0, 0, 256, 0, 512, 1024, 0, 8, 4, 0, 2, 0, 0, 0, 1, 0, 0, 32, 0, 0, 0, 0, 8192, 0, 0, 0, 0, 2048, 16, 0, 0, 0, 0, 64, 0], [0, 0, 8192, 0, 1024, 0, 0, 0, 1, 2048, 0, 2, 0, 0, 0, 0, 0, 256, 0, 16, 128, 0, 0, 0, 8, 0, 64, 0, 0, 0, 0, 0, 0, 4096, 4, 0, 0, 512, 32, 0, 0, 0, 0], [0, 0, 16, 0, 2, 0, 0, 0, 32, 4, 0, 64, 0, 0, 0, 0, 0, 8192, 0, 512, 4096, 0, 0, 0, 256, 0, 2048, 0, 0, 0, 0, 0, 0, 8, 128, 0, 0, 1, 1024, 0, 0, 0, 0], [2048, 512, 0, 0, 0, 128, 0, 4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32, 0, 1, 0, 0, 0, 4, 16, 1024, 0, 256, 8192, 0, 0, 0, 0, 0, 0, 64, 2, 0, 8], [0, 0, 4, 0, 8192, 0, 0, 0, 8, 1, 0, 16, 0, 0, 0, 0, 0, 2048, 0, 128, 1024, 0, 0, 0, 64, 0, 512, 0, 0, 0, 0, 0, 0, 2, 32, 0, 0, 4096, 256, 0, 0, 0, 0], [0, 0, 256, 0, 32, 0, 0, 0, 512, 64, 0, 1024, 0, 0, 0, 0, 0, 8, 0, 8192, 4, 0, 0, 0, 4096, 0, 2, 0, 0, 0, 0, 0, 0, 128, 2048, 0, 0, 16, 1, 0, 0, 0, 0], [0, 0, 1024, 0, 128, 0, 0, 0, 2048, 256, 0, 4096, 0, 0, 0, 0, 0, 32, 0, 2, 16, 0, 0, 0, 1, 0, 8, 0, 0, 0, 0, 0, 0, 512, 8192, 0, 0, 64, 4, 0, 0, 0, 0], [0, 0, 0, 16, 0, 0, 8192, 0, 0, 0, 1, 0, 2, 4, 0, 512, 256, 0, 128, 0, 0, 0, 64, 0, 0, 2048, 0, 0, 0, 0, 32, 0, 0, 0, 0, 8, 1024, 0, 0, 0, 0, 4096, 0], [32, 8, 0, 0, 0, 2, 0, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8192, 0, 256, 0, 0, 0, 1024, 4096, 16, 0, 4, 128, 0, 0, 0, 0, 0, 0, 1, 512, 0, 2048], [0, 0, 0, 128, 0, 0, 4, 0, 0, 0, 8, 0, 16, 32, 0, 4096, 2048, 0, 1024, 0, 0, 0, 512, 0, 0, 1, 0, 0, 0, 0, 256, 0, 0, 0, 0, 64, 8192, 0, 0, 0, 0, 2, 0], [0, 0, 4096, 0, 512, 0, 0, 0, 8192, 1024, 0, 1, 0, 0, 0, 0, 0, 128, 0, 8, 64, 0, 0, 0, 4, 0, 32, 0, 0, 0, 0, 0, 0, 2048, 2, 0, 0, 256, 16, 0, 0, 0, 0], [1024, 256, 0, 0, 0, 64, 0, 2048, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 8192, 0, 0, 0, 2, 8, 512, 0, 128, 4096, 0, 0, 0, 0, 0, 0, 32, 1, 0, 4], [0, 0, 128, 0, 16, 0, 0, 0, 256, 32, 0, 512, 0, 0, 0, 0, 0, 4, 0, 4096, 2, 0, 0, 0, 2048, 0, 1, 0, 0, 0, 0, 0, 0, 64, 1024, 0, 0, 8, 8192, 0, 0, 0, 0], [0, 0, 0, 8, 0, 0, 4096, 0, 0, 0, 8192, 0, 1, 2, 0, 256, 128, 0, 64, 0, 0, 0, 32, 0, 0, 1024, 0, 0, 0, 0, 16, 0, 0, 0, 0, 4, 512, 0, 0, 0, 0, 2048, 0], [0, 0, 0, 64, 0, 0, 2, 0, 0, 0, 4, 0, 8, 16, 0, 2048, 1024, 0, 512, 0, 0, 0, 256, 0, 0, 8192, 0, 0, 0, 0, 128, 0, 0, 0, 0, 32, 4096, 0, 0, 0, 0, 1, 0], [512, 128, 0, 0, 0, 32, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 4096, 0, 0, 0, 1, 4, 256, 0, 64, 2048, 0, 0, 0, 0, 0, 0, 16, 8192, 0, 2], [0, 0, 0, 4, 0, 0, 2048, 0, 0, 0, 4096, 0, 8192, 1, 0, 128, 64, 0, 32, 0, 0, 0, 16, 0, 0, 512, 0, 0, 0, 0, 8, 0, 0, 0, 0, 2, 256, 0, 0, 0, 0, 1024, 0], [256, 64, 0, 0, 0, 16, 0, 512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2048, 0, 0, 0, 8192, 2, 128, 0, 32, 1024, 0, 0, 0, 0, 0, 0, 8, 4096, 0, 1], [128, 32, 0, 0, 0, 8, 0, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1024, 0, 0, 0, 4096, 1, 64, 0, 16, 512, 0, 0, 0, 0, 0, 0, 4, 2048, 0, 8192]]
private def p43_rs3Lit : List ℕ := [1140945324337834265930285, 988819387664864327532365, 1248808285631089054240189, 1030343524778283850298829, 1227942330951336763007533, 1066431818058358735789085, 1016958565566814053453621, 917207537951079979300397, 969764447647247610177421, 1929192892771068909413149, 1043987568713009755869213, 1015910690493923956357933, 989644177097351088943917, 1130002417183613082909741, 2216401082254586545815033, 967052052862414972712013, 1004566906202325804087717, 927073832675646568667581, 1119795134463025294904157, 912295827943073370830989, 1698002430388062421371565, 1047701081665794580587869, 1106984540396573864927373, 973404653367066812808173, 1050431754826089083550061, 1213246463494345171603257, 1103363357731078139653309, 978435773147958789045869, 984315549958735585252397, 947445781161329756509133, 1040251449239891464883325, 1100453674091204648896253, 1050183395904072192524693, 989477581340446380717577, 1024885654805632485023005, 1119459712264214496709485, 1100064592359586532793741, 960725338636867381750525, 1032026136460431574379869, 952040491537509545923565, 991882238952306898204109, 962512045755088658273181, 1270685159571752654273453]
private def p43_rs4Lit : List ℕ := [185011769057576400312154016552849, 183903350090365675062669265472609, 180394562126702064732584038964129, 160520299718185023602514816836993, 189091040138035931596519201518497, 168361577373134224071774868086761, 175864483884779112550880508698297, 167772166412611108569859719959681, 157122370413245068549551549747869, 248144952982716367818807921560513, 160501627892682658341380871071441, 163915099079874170368890607005233, 170665375177279459235022072751145, 230485268147860912428400693869809, 306232793054251861412029580536365, 164092912037067198198280776906929, 172452124529187741786895625244713, 166922812640472314597000337342497, 181693058169677727210147612241025, 158467365430345260891334717746257, 217513020526678460485209379317569, 173652557303035823006335012360865, 183323385526389378406730130685889, 168218056750503381825351714418145, 168551918388918571076162172745793, 179323449702690266005371907426157, 179687507156504369025994543806881, 163122049681017218039626525033409, 174899943394482890466893188337201, 157785199436793282701521959650801, 169650068421938397429182921714657, 171745035668169269298487247281793, 167924811724265770409213849846297, 165076297361418471059039404572221, 173702366689171653990964125665585, 169164959018767254183930439703537, 172622142427795847587799790874913, 168627778239084464398998160698545, 179886394244409180714565554074705, 166053836513101274201890377844985, 158244289707535139767573511647409, 157448553791644231886310132518417, 214704102039424835659340622663425]

private theorem p43_mod : modMatList 43 14 22 = p43_1Lit := rfl
private theorem p43_len1 : checkLenNat 43 p43_1Lit = true := rfl
private theorem p43_len2 : checkLenNat 43 p43_2Lit = true := rfl
private theorem p43_len3 : checkLenNat 43 p43_3Lit = true := rfl
private theorem p43_len4 : checkLenNat 43 p43_4Lit = true := rfl
private theorem p43_t1 : checkTransNat 43 p43_1Lit p43_1TLit = true := rfl
private theorem p43_t2 : checkTransNat 43 p43_2Lit p43_2TLit = true := rfl
private theorem p43_m2 : checkMatMulNat 43 p43_1Lit p43_1TLit p43_2Lit = true := rfl
private theorem p43_m3 : checkMatMulNat 43 p43_2Lit p43_1TLit p43_3Lit = true := rfl
private theorem p43_m4 : checkMatMulNat 43 p43_2Lit p43_2TLit p43_4Lit = true := rfl
private theorem p43_rs3_chk : checkRowTotalsSqNat 43 p43_3Lit p43_rs3Lit = true := rfl
private theorem p43_rs4_chk : checkRowTotalsSqNat 43 p43_4Lit p43_rs4Lit = true := rfl
private theorem p43_rs3_len : p43_rs3Lit.length = 43 := rfl
private theorem p43_rs4_len : p43_rs4Lit.length = 43 := rfl
private theorem p43_tot3 : p43_rs3Lit.foldl (· + ·) 0 = 47561122662302987109902955 := rfl
private theorem p43_tot4 : p43_rs4Lit.foldl (· + ·) 0 = 7692542732069789712963191475002811 := rfl

private theorem p41_matches1 : MatMatchesListNat (syrModMatR 41 3 20) p41_1Lit ((2 ^ 20 - 1 : ℕ) : ℝ) := by
  rw [← p41_mod]
  exact @modMatList_matches4 41 20 21 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem p41_matches2 :
    MatMatchesListNat (syrModMatR 41 3 20 ^ 2) p41_2Lit (((2 ^ 20 - 1 : ℕ) : ℝ) ^ 2) := by
  rw [sq, sq]; exact matMulNat_matches_of_check4 p41_matches1 p41_matches1 p41_len1 p41_len1 p41_t1 p41_m2

private theorem p41_matches3 :
    MatMatchesListNat (syrModMatR 41 3 20 ^ 3) p41_3Lit (((2 ^ 20 - 1 : ℕ) : ℝ) ^ 3) := by
  rw [pow_succ, pow_succ]; exact matMulNat_matches_of_check4 p41_matches2 p41_matches1 p41_len2 p41_len1 p41_t1 p41_m3

private theorem p41_matches4 :
    MatMatchesListNat (syrModMatR 41 3 20 ^ 4) p41_4Lit (((2 ^ 20 - 1 : ℕ) : ℝ) ^ 4) := by
  have h4 : syrModMatR 41 3 20 ^ 4 = syrModMatR 41 3 20 ^ 2 * syrModMatR 41 3 20 ^ 2 := by
    rw [← pow_add]
  have hd4 : (((2 ^ 20 - 1 : ℕ) : ℝ) ^ 4) =
      (((2 ^ 20 - 1 : ℕ) : ℝ) ^ 2) * (((2 ^ 20 - 1 : ℕ) : ℝ) ^ 2) := by ring
  rw [h4, hd4]
  exact matMulNat_matches_of_check4 p41_matches2 p41_matches2 p41_len2 p41_len2 p41_t2 p41_m4

private theorem p43_matches1 : MatMatchesListNat (syrModMatR 43 3 14) p43_1Lit ((2 ^ 14 - 1 : ℕ) : ℝ) := by
  rw [← p43_mod]
  exact @modMatList_matches4 43 14 22 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem p43_matches2 :
    MatMatchesListNat (syrModMatR 43 3 14 ^ 2) p43_2Lit (((2 ^ 14 - 1 : ℕ) : ℝ) ^ 2) := by
  rw [sq, sq]; exact matMulNat_matches_of_check4 p43_matches1 p43_matches1 p43_len1 p43_len1 p43_t1 p43_m2

private theorem p43_matches3 :
    MatMatchesListNat (syrModMatR 43 3 14 ^ 3) p43_3Lit (((2 ^ 14 - 1 : ℕ) : ℝ) ^ 3) := by
  rw [pow_succ, pow_succ]; exact matMulNat_matches_of_check4 p43_matches2 p43_matches1 p43_len2 p43_len1 p43_t1 p43_m3

private theorem p43_matches4 :
    MatMatchesListNat (syrModMatR 43 3 14 ^ 4) p43_4Lit (((2 ^ 14 - 1 : ℕ) : ℝ) ^ 4) := by
  have h4 : syrModMatR 43 3 14 ^ 4 = syrModMatR 43 3 14 ^ 2 * syrModMatR 43 3 14 ^ 2 := by
    rw [← pow_add]
  have hd4 : (((2 ^ 14 - 1 : ℕ) : ℝ) ^ 4) =
      (((2 ^ 14 - 1 : ℕ) : ℝ) ^ 2) * (((2 ^ 14 - 1 : ℕ) : ℝ) ^ 2) := by ring
  rw [h4, hd4]
  exact matMulNat_matches_of_check4 p43_matches2 p43_matches2 p43_len2 p43_len2 p43_t2 p43_m4

/-- **Exact Rational Centered Gram Traces for `ZMod 41` & `ZMod 43` (`k = 1..4`)**:
Both satisfy `Tr(C_p^{k T} C_p^k) > 1` for `k = 1..3` and cross strictly below `1` at `k_min = 4`:
`Tr(C_41^{4 T} C_41^4) < 43 / 100` (`≈ 0.425517`), `Tr(C_43^{4 T} C_43^4) < 49 / 100` (`≈ 0.482253`). -/
theorem syrCent_exact_gram_traces_41_43 :
    ((gramMat (syrCenteredR 41 3 20 ^ 1)).trace = (41943080 : ℝ) / 3145725 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 41 3 20 ^ 1)).trace ∧
     (gramMat (syrCenteredR 41 3 20 ^ 2)).trace =
       (465026896768 : ℝ) / 106404148125 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 41 3 20 ^ 2)).trace ∧
     (gramMat (syrCenteredR 41 3 20 ^ 3)).trace =
       (43150931054010096848 : ℝ) / 31128791564027953125 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 41 3 20 ^ 3)).trace ∧
     (gramMat (syrCenteredR 41 3 20 ^ 4)).trace =
       (1655433112515508280946261505491848 : ℝ) / 3890401141169117173941084638671875 ∧
     (gramMat (syrCenteredR 41 3 20 ^ 4)).trace < (43 : ℝ) / 100) ∧
    ((gramMat (syrCenteredR 43 3 14 ^ 1)).trace = (229390 : ℝ) / 16383 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 43 3 14 ^ 1)).trace ∧
     (gramMat (syrCenteredR 43 3 14 ^ 2)).trace =
       (11096282498 : ℝ) / 2415624201 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 43 3 14 ^ 2)).trace ∧
     (gramMat (syrCenteredR 43 3 14 ^ 3)).trace =
       (7336787138388154 : ℝ) / 5026046753192841 ∧
     (1 : ℝ) < (gramMat (syrCenteredR 43 3 14 ^ 3)).trace ∧
     (gramMat (syrCenteredR 43 3 14 ^ 4)).trace =
       (216854015095792115352110 : ℝ) / 449668154532225953316483 ∧
     (gramMat (syrCenteredR 43 3 14 ^ 4)).trace < (49 : ℝ) / 100) := by
  have hp41 : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hp43 : Fact (Nat.Prime 43) := ⟨by decide⟩
  have h41_1 : (gramMat (syrCenteredR 41 3 20 ^ 1)).trace = (41943080 : ℝ) / 3145725 := by
    have ht := @universal_prime_frobenius_trace 41 hp41 (by decide)
    rw [syrOrder_41_43.1] at ht; rw [pow_one]; exact ht.trans (by norm_num)
  have h41_2 : (gramMat (syrCenteredR 41 3 20 ^ 2)).trace =
      (465026896768 : ℝ) / 106404148125 := by
    have ht := (@universal_prime_quadratic_frobenius_trace 41 hp41 (by decide)).1
    rw [syrOrder_41_43.1] at ht; exact ht.trans (by norm_num)
  have h41_3 : (gramMat (syrCenteredR 41 3 20 ^ 3)).trace =
      (43150931054010096848 : ℝ) / 31128791564027953125 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 41) (L := 20) (k := 3) (by decide) (by decide) (by decide),
      trace_gramMat_of_matMatchesListNat4 p41_matches3 p41_len3 p41_rs3_chk p41_rs3_len p41_tot3]
    norm_num
  have h41_4 : (gramMat (syrCenteredR 41 3 20 ^ 4)).trace =
      (1655433112515508280946261505491848 : ℝ) / 3890401141169117173941084638671875 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 41) (L := 20) (k := 4) (by decide) (by decide) (by decide),
      trace_gramMat_of_matMatchesListNat4 p41_matches4 p41_len4 p41_rs4_chk p41_rs4_len p41_tot4]
    norm_num
  have h43_1 : (gramMat (syrCenteredR 43 3 14 ^ 1)).trace = (229390 : ℝ) / 16383 := by
    have ht := @universal_prime_frobenius_trace 43 hp43 (by decide)
    rw [syrOrder_41_43.2] at ht; rw [pow_one]; exact ht.trans (by norm_num)
  have h43_2 : (gramMat (syrCenteredR 43 3 14 ^ 2)).trace =
      (11096282498 : ℝ) / 2415624201 := by
    have ht := (@universal_prime_quadratic_frobenius_trace 43 hp43 (by decide)).1
    rw [syrOrder_41_43.2] at ht; exact ht.trans (by norm_num)
  have h43_3 : (gramMat (syrCenteredR 43 3 14 ^ 3)).trace =
      (7336787138388154 : ℝ) / 5026046753192841 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 43) (L := 14) (k := 3) (by decide) (by decide) (by decide),
      trace_gramMat_of_matMatchesListNat4 p43_matches3 p43_len3 p43_rs3_chk p43_rs3_len p43_tot3]
    norm_num
  have h43_4 : (gramMat (syrCenteredR 43 3 14 ^ 4)).trace =
      (216854015095792115352110 : ℝ) / 449668154532225953316483 := by
    rw [trace_gramMat_syrCenteredR_pow (p := 43) (L := 14) (k := 4) (by decide) (by decide) (by decide),
      trace_gramMat_of_matMatchesListNat4 p43_matches4 p43_len4 p43_rs4_chk p43_rs4_len p43_tot4]
    norm_num
  refine ⟨⟨h41_1, ?_, h41_2, ?_, h41_3, ?_, h41_4, ?_⟩,
          ⟨h43_1, ?_, h43_2, ?_, h43_3, ?_, h43_4, ?_⟩⟩
  · rw [h41_1]; norm_num
  · rw [h41_2]; norm_num
  · rw [h41_3]; norm_num
  · rw [h41_4]; norm_num
  · rw [h43_1]; norm_num
  · rw [h43_2]; norm_num
  · rw [h43_3]; norm_num
  · rw [h43_4]; norm_num

private theorem syr_prime_contraction_of_trace_le4 {p L k : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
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

/-- **Unconditional Exponential `χ²`, `TV`, & `D_KL` Mixing on `ZMod 41` & `ZMod 43` (`k_min = 4`)**:
For EVERY initial probability distribution `μ` on `ZMod 41` (`43/100`) and `ZMod 43` (`49/100`),
`(K_p^*)^{4 t} μ` contracts exponentially to uniform in `chiSqDist`, `tvDist`, and `klUnifDist`. -/
theorem syr_prime_chiSq_tv_kl_contraction_41_43 :
    (∀ (μ : ZMod 41 → ℝ), (∀ x : ZMod 41, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 41 (syrAdjIter 41 (4 * t) μ) ≤ ((43 : ℝ) / 100) ^ t * chiSqDist 41 μ ∧
        tvDist 41 (syrAdjIter 41 (4 * t) μ) ≤ (1 / 2) * Real.sqrt (((43 : ℝ) / 100) ^ t * chiSqDist 41 μ) ∧
        klUnifDist 41 (syrAdjIter 41 (4 * t) μ) ≤ ((43 : ℝ) / 100) ^ t * chiSqDist 41 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 41 (syrAdjIter 41 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 41 (syrAdjIter 41 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 41 (syrAdjIter 41 (4 * t) μ)) Filter.atTop (nhds 0)) ∧
    (∀ (μ : ZMod 43 → ℝ), (∀ x : ZMod 43, 0 ≤ μ x) → (∑ x, μ x = 1) →
      (∀ t : ℕ,
        chiSqDist 43 (syrAdjIter 43 (4 * t) μ) ≤ ((49 : ℝ) / 100) ^ t * chiSqDist 43 μ ∧
        tvDist 43 (syrAdjIter 43 (4 * t) μ) ≤ (1 / 2) * Real.sqrt (((49 : ℝ) / 100) ^ t * chiSqDist 43 μ) ∧
        klUnifDist 43 (syrAdjIter 43 (4 * t) μ) ≤ ((49 : ℝ) / 100) ^ t * chiSqDist 43 μ) ∧
      Filter.Tendsto (fun t => chiSqDist 43 (syrAdjIter 43 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => tvDist 43 (syrAdjIter 43 (4 * t) μ)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun t => klUnifDist 43 (syrAdjIter 43 (4 * t) μ)) Filter.atTop (nhds 0)) := by
  have hG := syrCent_exact_gram_traces_41_43
  refine ⟨fun μ hnn hsum1 => ?_, fun μ hnn hsum1 => ?_⟩
  · exact @syr_prime_contraction_of_trace_le4 41 20 4 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_41_43.1 (by decide) (43 / 100) (by norm_num) (by norm_num)
      hG.1.2.2.2.2.2.2.2.le μ hnn hsum1
  · exact @syr_prime_contraction_of_trace_le4 43 14 4 ⟨by decide⟩ (by decide) (by decide)
      (by decide) (by decide) syrOrder_41_43.2 (by decide) (49 / 100) (by norm_num) (by norm_num)
      hG.2.2.2.2.2.2.2.2.le μ hnn hsum1

end NextKMin4Primes
/-!
## §4. Full-Millennium `K ≤ 1,000` (`2^{1000}`) `4ℤ` Crossing Ladder & `{4..72}` Octodecim (`[HA3]–[HF3]`)
-/

section MillenniumCrossingLadder

private def allTree10_4 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, b, p => p b
  | d + 1, b, p => allTree10_4 d b p && allTree10_4 d (b + 2 ^ d) p

private theorem allTree10_4_eq (d b : ℕ) (p : ℕ → Bool) :
    allTree10_4 d b p = true ↔ ∀ i : ℕ, i < 2 ^ d → p (b + i) = true := by
  induction d generalizing b with
  | zero =>
      simp only [allTree10_4, pow_zero, Nat.lt_one_iff]
      exact ⟨fun h i hi => by subst hi; simpa using h, fun h => by simpa using h 0 rfl⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [allTree10_4]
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

private theorem fastPow10_eq4 (b e : ℕ) (he : e < 1024) : fastPow10 b e = b ^ e := by
  have haux : ∀ d e cur acc : ℕ, e < 2 ^ d → fastPow10Aux d e cur acc = acc * cur ^ e := by
    intro d; induction d with
    | zero =>
        intro e cur acc he0
        have heq : e = 0 := by simpa using he0
        subst heq; simp [fastPow10Aux]
    | succ d ih =>
        intro e cur acc hed
        have hdiv : e / 2 < 2 ^ d := by rw [pow_succ'] at hed; omega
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
  unfold fastPow10
  rw [haux 10 e b 1 he, one_mul]

/-- Fast `11`-bit binary power `b ^ e` (`e < 2048`). -/
def fastPow11 (b e : ℕ) : ℕ := fastPow10Aux 11 e b 1

private theorem fastPow11_eq (b e : ℕ) (he : e < 2048) : fastPow11 b e = b ^ e := by
  have haux : ∀ d e cur acc : ℕ, e < 2 ^ d → fastPow10Aux d e cur acc = acc * cur ^ e := by
    intro d; induction d with
    | zero =>
        intro e cur acc he0
        have heq : e = 0 := by simpa using he0
        subst heq; simp [fastPow10Aux]
    | succ d ih =>
        intro e cur acc hed
        have hdiv : e / 2 < 2 ^ d := by rw [pow_succ'] at hed; omega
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
  unfold fastPow11
  rw [haux 11 e b 1 he, one_mul]

private theorem fastPow11_lt_of_chk {a m b n : ℕ} (hm : m < 2048) (hn : n < 2048)
    (hchk : Nat.ble (fastPow11 a m + 1) (fastPow11 b n) = true) : a ^ m < b ^ n := by
  rw [← fastPow11_eq a m hm, ← fastPow11_eq b n hn]
  exact Nat.succ_le_iff.mp (Nat.ble_eq.mp hchk)

private theorem fastPow11_le_of_chk {a m b n : ℕ} (hm : m < 2048) (hn : n < 2048)
    (hchk : Nat.ble (fastPow11 a m) (fastPow11 b n) = true) : a ^ m ≤ b ^ n := by
  rw [← fastPow11_eq a m hm, ← fastPow11_eq b n hn]
  exact Nat.ble_eq.mp hchk

private theorem lt_pow2_of_fastPow11_chk {a K : ℕ} (hK : K < 2048)
    (hchk : Nat.ble (a + 1) (fastPow11 2 K) = true) : a < 2 ^ K := by
  rw [← fastPow11_eq 2 K hK]
  exact Nat.succ_le_iff.mp (Nat.ble_eq.mp hchk)

private theorem pow_lt_of_le_fastPow11_chk {a m K b n : ℕ} (ha : 0 < a) (hm : m ≤ K)
    (hK : K < 2048) (hn : n < 2048)
    (hchk : Nat.ble (fastPow11 a K + 1) (fastPow11 b n) = true) : a ^ m < b ^ n :=
  lt_of_le_of_lt (Nat.pow_le_pow_right ha hm) (fastPow11_lt_of_chk hK hn hchk)

/-- Binary-search `11`-bit evaluator returning `⌊log₂(3^m)⌋` for all `m ≤ 1,000`. -/
def maxPow2_11Aux (p3 : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      if Nat.ble (fastPow11 2 mid) p3 then maxPow2_11Aux p3 d mid else maxPow2_11Aux p3 d lo

/-- Exact integer `⌊log₂(3^m)⌋` (`2^(maxPow2_11 m) ≤ 3^m < 2^(maxPow2_11 m + 1)` for all `m ≤ 1,000`). -/
def maxPow2_11 (m : ℕ) : ℕ := maxPow2_11Aux (fastPow11 3 m) 11 0

private theorem maxPow2_11Aux_spec (p3 d lo : ℕ)
    (hlo : 2 ^ lo ≤ p3) (hhi : p3 < 2 ^ (lo + 2 ^ d)) (hbound : lo + 2 ^ d ≤ 2048) :
    2 ^ maxPow2_11Aux p3 d lo ≤ p3 ∧ p3 < 2 ^ (maxPow2_11Aux p3 d lo + 1) := by
  induction d generalizing lo with
  | zero => simpa [maxPow2_11Aux, pow_zero] using ⟨hlo, hhi⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have hmid_lt : lo + 2 ^ d < 2048 := by
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [hpow] at hbound; omega
      dsimp only [maxPow2_11Aux]
      rw [fastPow11_eq 2 (lo + 2 ^ d) hmid_lt]
      by_cases hc : 2 ^ (lo + 2 ^ d) ≤ p3
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = true := Nat.ble_eq.mpr hc
        simp only [hb, ↓reduceIte]
        rw [hpow, ← Nat.add_assoc] at hhi hbound
        exact ih (lo + 2 ^ d) hc hhi hbound
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = false :=
          Bool.eq_false_iff.mpr fun ht => hc (Nat.ble_eq.mp ht)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih lo hlo (Nat.lt_of_not_ge hc) hmid_lt.le

private theorem p125_lt_200_chk : Nat.ble (fastPow11 3 125 + 1) (fastPow11 2 200) = true := rfl

private theorem p125_lt_200 : 3 ^ 125 < 2 ^ 200 := by
  have h := Nat.ble_eq.mp p125_lt_200_chk
  rw [fastPow11_eq 3 125 (by decide), fastPow11_eq 2 200 (by decide)] at h
  exact Nat.succ_le_iff.mp h

private theorem maxPow2_11_spec {m : ℕ} (hm : m ≤ 1000) :
    2 ^ maxPow2_11 m ≤ 3 ^ m ∧ 3 ^ m < 2 ^ (maxPow2_11 m + 1) := by
  unfold maxPow2_11
  rw [fastPow11_eq 3 m (by omega)]
  have h1 : 2 ^ 0 ≤ 3 ^ m := by simp; exact Nat.one_le_pow _ _ (by decide)
  have hq_le : m / 125 ≤ 8 := by omega
  have hr_lt : m % 125 < 125 := Nat.mod_lt _ (by decide)
  have hsplit : m = 125 * (m / 125) + m % 125 := by omega
  have hq_pow : 3 ^ (125 * (m / 125)) ≤ (2 ^ 200) ^ (m / 125) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left p125_lt_200.le _
  have hr_pow : 3 ^ (m % 125) < 2 ^ 200 :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 3) hr_lt) p125_lt_200.le
  have hpos3 : 0 < 3 ^ (125 * (m / 125)) := Nat.pow_pos (by decide)
  have hpow_le : (2 ^ 200) ^ (m / 125) * 2 ^ 200 ≤ 2 ^ (0 + 2 ^ 11) := by
    rw [← pow_succ, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hhi : 3 ^ m < 2 ^ (0 + 2 ^ 11) := by
    conv_lhs => rw [hsplit, pow_add]
    calc 3 ^ (125 * (m / 125)) * 3 ^ (m % 125)
        < 3 ^ (125 * (m / 125)) * 2 ^ 200 := Nat.mul_lt_mul_of_pos_left hr_pow hpos3
      _ ≤ (2 ^ 200) ^ (m / 125) * 2 ^ 200 := Nat.mul_le_mul_right _ hq_pow
      _ ≤ 2 ^ (0 + 2 ^ 11) := hpow_le
  exact maxPow2_11Aux_spec (3 ^ m) 11 0 h1 hhi (by decide)

private theorem le_maxPow2_11 {m : ℕ} (hm : m ≤ 1000) : m ≤ maxPow2_11 m := by
  have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
  have hlt : 2 ^ m < 2 ^ (maxPow2_11 m + 1) := lt_of_le_of_lt h23 (maxPow2_11_spec hm).2
  have hmlt : m < maxPow2_11 m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-- `O(1)` decision-tree lookup table matching `maxPow2_11 m` (and `maxPow2_10 m`) across `0 ≤ m ≤ 640`. -/
def maxPow2Fast11 (m : ℕ) : ℕ := (if Nat.ble 512 m then (if Nat.ble 768 m then (if Nat.ble 896 m then (if Nat.ble 960 m then (if Nat.ble 992 m then (if Nat.ble 1008 m then (if Nat.ble 1016 m then (if Nat.ble 1020 m then (if Nat.ble 1022 m then (if Nat.ble 1023 m then 0 else 0) else (if Nat.ble 1021 m then 0 else 0)) else (if Nat.ble 1018 m then (if Nat.ble 1019 m then 0 else 0) else (if Nat.ble 1017 m then 0 else 0))) else (if Nat.ble 1012 m then (if Nat.ble 1014 m then (if Nat.ble 1015 m then 0 else 0) else (if Nat.ble 1013 m then 0 else 0)) else (if Nat.ble 1010 m then (if Nat.ble 1011 m then 0 else 0) else (if Nat.ble 1009 m then 0 else 0)))) else (if Nat.ble 1000 m then (if Nat.ble 1004 m then (if Nat.ble 1006 m then (if Nat.ble 1007 m then 0 else 0) else (if Nat.ble 1005 m then 0 else 0)) else (if Nat.ble 1002 m then (if Nat.ble 1003 m then 0 else 0) else (if Nat.ble 1001 m then 0 else 0))) else (if Nat.ble 996 m then (if Nat.ble 998 m then (if Nat.ble 999 m then 0 else 0) else (if Nat.ble 997 m then 0 else 0)) else (if Nat.ble 994 m then (if Nat.ble 995 m then 0 else 0) else (if Nat.ble 993 m then 0 else 0))))) else (if Nat.ble 976 m then (if Nat.ble 984 m then (if Nat.ble 988 m then (if Nat.ble 990 m then (if Nat.ble 991 m then 0 else 0) else (if Nat.ble 989 m then 0 else 0)) else (if Nat.ble 986 m then (if Nat.ble 987 m then 0 else 0) else (if Nat.ble 985 m then 0 else 0))) else (if Nat.ble 980 m then (if Nat.ble 982 m then (if Nat.ble 983 m then 0 else 0) else (if Nat.ble 981 m then 0 else 0)) else (if Nat.ble 978 m then (if Nat.ble 979 m then 0 else 0) else (if Nat.ble 977 m then 0 else 0)))) else (if Nat.ble 968 m then (if Nat.ble 972 m then (if Nat.ble 974 m then (if Nat.ble 975 m then 0 else 0) else (if Nat.ble 973 m then 0 else 0)) else (if Nat.ble 970 m then (if Nat.ble 971 m then 0 else 0) else (if Nat.ble 969 m then 0 else 0))) else (if Nat.ble 964 m then (if Nat.ble 966 m then (if Nat.ble 967 m then 0 else 0) else (if Nat.ble 965 m then 0 else 0)) else (if Nat.ble 962 m then (if Nat.ble 963 m then 0 else 0) else (if Nat.ble 961 m then 0 else 0)))))) else (if Nat.ble 928 m then (if Nat.ble 944 m then (if Nat.ble 952 m then (if Nat.ble 956 m then (if Nat.ble 958 m then (if Nat.ble 959 m then 0 else 0) else (if Nat.ble 957 m then 0 else 0)) else (if Nat.ble 954 m then (if Nat.ble 955 m then 0 else 0) else (if Nat.ble 953 m then 0 else 0))) else (if Nat.ble 948 m then (if Nat.ble 950 m then (if Nat.ble 951 m then 0 else 0) else (if Nat.ble 949 m then 0 else 0)) else (if Nat.ble 946 m then (if Nat.ble 947 m then 0 else 0) else (if Nat.ble 945 m then 0 else 0)))) else (if Nat.ble 936 m then (if Nat.ble 940 m then (if Nat.ble 942 m then (if Nat.ble 943 m then 0 else 0) else (if Nat.ble 941 m then 0 else 0)) else (if Nat.ble 938 m then (if Nat.ble 939 m then 0 else 0) else (if Nat.ble 937 m then 0 else 0))) else (if Nat.ble 932 m then (if Nat.ble 934 m then (if Nat.ble 935 m then 0 else 0) else (if Nat.ble 933 m then 0 else 0)) else (if Nat.ble 930 m then (if Nat.ble 931 m then 0 else 0) else (if Nat.ble 929 m then 0 else 0))))) else (if Nat.ble 912 m then (if Nat.ble 920 m then (if Nat.ble 924 m then (if Nat.ble 926 m then (if Nat.ble 927 m then 0 else 0) else (if Nat.ble 925 m then 0 else 0)) else (if Nat.ble 922 m then (if Nat.ble 923 m then 0 else 0) else (if Nat.ble 921 m then 0 else 0))) else (if Nat.ble 916 m then (if Nat.ble 918 m then (if Nat.ble 919 m then 0 else 0) else (if Nat.ble 917 m then 0 else 0)) else (if Nat.ble 914 m then (if Nat.ble 915 m then 0 else 0) else (if Nat.ble 913 m then 0 else 0)))) else (if Nat.ble 904 m then (if Nat.ble 908 m then (if Nat.ble 910 m then (if Nat.ble 911 m then 0 else 0) else (if Nat.ble 909 m then 0 else 0)) else (if Nat.ble 906 m then (if Nat.ble 907 m then 0 else 0) else (if Nat.ble 905 m then 0 else 0))) else (if Nat.ble 900 m then (if Nat.ble 902 m then (if Nat.ble 903 m then 0 else 0) else (if Nat.ble 901 m then 0 else 0)) else (if Nat.ble 898 m then (if Nat.ble 899 m then 0 else 0) else (if Nat.ble 897 m then 0 else 0))))))) else (if Nat.ble 832 m then (if Nat.ble 864 m then (if Nat.ble 880 m then (if Nat.ble 888 m then (if Nat.ble 892 m then (if Nat.ble 894 m then (if Nat.ble 895 m then 0 else 0) else (if Nat.ble 893 m then 0 else 0)) else (if Nat.ble 890 m then (if Nat.ble 891 m then 0 else 0) else (if Nat.ble 889 m then 0 else 0))) else (if Nat.ble 884 m then (if Nat.ble 886 m then (if Nat.ble 887 m then 0 else 0) else (if Nat.ble 885 m then 0 else 0)) else (if Nat.ble 882 m then (if Nat.ble 883 m then 0 else 0) else (if Nat.ble 881 m then 0 else 0)))) else (if Nat.ble 872 m then (if Nat.ble 876 m then (if Nat.ble 878 m then (if Nat.ble 879 m then 0 else 0) else (if Nat.ble 877 m then 0 else 0)) else (if Nat.ble 874 m then (if Nat.ble 875 m then 0 else 0) else (if Nat.ble 873 m then 0 else 0))) else (if Nat.ble 868 m then (if Nat.ble 870 m then (if Nat.ble 871 m then 0 else 0) else (if Nat.ble 869 m then 0 else 0)) else (if Nat.ble 866 m then (if Nat.ble 867 m then 0 else 0) else (if Nat.ble 865 m then 0 else 0))))) else (if Nat.ble 848 m then (if Nat.ble 856 m then (if Nat.ble 860 m then (if Nat.ble 862 m then (if Nat.ble 863 m then 0 else 0) else (if Nat.ble 861 m then 0 else 0)) else (if Nat.ble 858 m then (if Nat.ble 859 m then 0 else 0) else (if Nat.ble 857 m then 0 else 0))) else (if Nat.ble 852 m then (if Nat.ble 854 m then (if Nat.ble 855 m then 0 else 0) else (if Nat.ble 853 m then 0 else 0)) else (if Nat.ble 850 m then (if Nat.ble 851 m then 0 else 0) else (if Nat.ble 849 m then 0 else 0)))) else (if Nat.ble 840 m then (if Nat.ble 844 m then (if Nat.ble 846 m then (if Nat.ble 847 m then 0 else 0) else (if Nat.ble 845 m then 0 else 0)) else (if Nat.ble 842 m then (if Nat.ble 843 m then 0 else 0) else (if Nat.ble 841 m then 0 else 0))) else (if Nat.ble 836 m then (if Nat.ble 838 m then (if Nat.ble 839 m then 0 else 0) else (if Nat.ble 837 m then 0 else 0)) else (if Nat.ble 834 m then (if Nat.ble 835 m then 0 else 0) else (if Nat.ble 833 m then 0 else 0)))))) else (if Nat.ble 800 m then (if Nat.ble 816 m then (if Nat.ble 824 m then (if Nat.ble 828 m then (if Nat.ble 830 m then (if Nat.ble 831 m then 0 else 0) else (if Nat.ble 829 m then 0 else 0)) else (if Nat.ble 826 m then (if Nat.ble 827 m then 0 else 0) else (if Nat.ble 825 m then 0 else 0))) else (if Nat.ble 820 m then (if Nat.ble 822 m then (if Nat.ble 823 m then 0 else 0) else (if Nat.ble 821 m then 0 else 0)) else (if Nat.ble 818 m then (if Nat.ble 819 m then 0 else 0) else (if Nat.ble 817 m then 0 else 0)))) else (if Nat.ble 808 m then (if Nat.ble 812 m then (if Nat.ble 814 m then (if Nat.ble 815 m then 0 else 0) else (if Nat.ble 813 m then 0 else 0)) else (if Nat.ble 810 m then (if Nat.ble 811 m then 0 else 0) else (if Nat.ble 809 m then 0 else 0))) else (if Nat.ble 804 m then (if Nat.ble 806 m then (if Nat.ble 807 m then 0 else 0) else (if Nat.ble 805 m then 0 else 0)) else (if Nat.ble 802 m then (if Nat.ble 803 m then 0 else 0) else (if Nat.ble 801 m then 0 else 0))))) else (if Nat.ble 784 m then (if Nat.ble 792 m then (if Nat.ble 796 m then (if Nat.ble 798 m then (if Nat.ble 799 m then 0 else 0) else (if Nat.ble 797 m then 0 else 0)) else (if Nat.ble 794 m then (if Nat.ble 795 m then 0 else 0) else (if Nat.ble 793 m then 0 else 0))) else (if Nat.ble 788 m then (if Nat.ble 790 m then (if Nat.ble 791 m then 0 else 0) else (if Nat.ble 789 m then 0 else 0)) else (if Nat.ble 786 m then (if Nat.ble 787 m then 0 else 0) else (if Nat.ble 785 m then 0 else 0)))) else (if Nat.ble 776 m then (if Nat.ble 780 m then (if Nat.ble 782 m then (if Nat.ble 783 m then 0 else 0) else (if Nat.ble 781 m then 0 else 0)) else (if Nat.ble 778 m then (if Nat.ble 779 m then 0 else 0) else (if Nat.ble 777 m then 0 else 0))) else (if Nat.ble 772 m then (if Nat.ble 774 m then (if Nat.ble 775 m then 0 else 0) else (if Nat.ble 773 m then 0 else 0)) else (if Nat.ble 770 m then (if Nat.ble 771 m then 0 else 0) else (if Nat.ble 769 m then 0 else 0)))))))) else (if Nat.ble 640 m then (if Nat.ble 704 m then (if Nat.ble 736 m then (if Nat.ble 752 m then (if Nat.ble 760 m then (if Nat.ble 764 m then (if Nat.ble 766 m then (if Nat.ble 767 m then 0 else 0) else (if Nat.ble 765 m then 0 else 0)) else (if Nat.ble 762 m then (if Nat.ble 763 m then 0 else 0) else (if Nat.ble 761 m then 0 else 0))) else (if Nat.ble 756 m then (if Nat.ble 758 m then (if Nat.ble 759 m then 0 else 0) else (if Nat.ble 757 m then 0 else 0)) else (if Nat.ble 754 m then (if Nat.ble 755 m then 0 else 0) else (if Nat.ble 753 m then 0 else 0)))) else (if Nat.ble 744 m then (if Nat.ble 748 m then (if Nat.ble 750 m then (if Nat.ble 751 m then 0 else 0) else (if Nat.ble 749 m then 0 else 0)) else (if Nat.ble 746 m then (if Nat.ble 747 m then 0 else 0) else (if Nat.ble 745 m then 0 else 0))) else (if Nat.ble 740 m then (if Nat.ble 742 m then (if Nat.ble 743 m then 0 else 0) else (if Nat.ble 741 m then 0 else 0)) else (if Nat.ble 738 m then (if Nat.ble 739 m then 0 else 0) else (if Nat.ble 737 m then 0 else 0))))) else (if Nat.ble 720 m then (if Nat.ble 728 m then (if Nat.ble 732 m then (if Nat.ble 734 m then (if Nat.ble 735 m then 0 else 0) else (if Nat.ble 733 m then 0 else 0)) else (if Nat.ble 730 m then (if Nat.ble 731 m then 0 else 0) else (if Nat.ble 729 m then 0 else 0))) else (if Nat.ble 724 m then (if Nat.ble 726 m then (if Nat.ble 727 m then 0 else 0) else (if Nat.ble 725 m then 0 else 0)) else (if Nat.ble 722 m then (if Nat.ble 723 m then 0 else 0) else (if Nat.ble 721 m then 0 else 0)))) else (if Nat.ble 712 m then (if Nat.ble 716 m then (if Nat.ble 718 m then (if Nat.ble 719 m then 0 else 0) else (if Nat.ble 717 m then 0 else 0)) else (if Nat.ble 714 m then (if Nat.ble 715 m then 0 else 0) else (if Nat.ble 713 m then 0 else 0))) else (if Nat.ble 708 m then (if Nat.ble 710 m then (if Nat.ble 711 m then 0 else 0) else (if Nat.ble 709 m then 0 else 0)) else (if Nat.ble 706 m then (if Nat.ble 707 m then 0 else 0) else (if Nat.ble 705 m then 0 else 0)))))) else (if Nat.ble 672 m then (if Nat.ble 688 m then (if Nat.ble 696 m then (if Nat.ble 700 m then (if Nat.ble 702 m then (if Nat.ble 703 m then 0 else 0) else (if Nat.ble 701 m then 0 else 0)) else (if Nat.ble 698 m then (if Nat.ble 699 m then 0 else 0) else (if Nat.ble 697 m then 0 else 0))) else (if Nat.ble 692 m then (if Nat.ble 694 m then (if Nat.ble 695 m then 0 else 0) else (if Nat.ble 693 m then 0 else 0)) else (if Nat.ble 690 m then (if Nat.ble 691 m then 0 else 0) else (if Nat.ble 689 m then 0 else 0)))) else (if Nat.ble 680 m then (if Nat.ble 684 m then (if Nat.ble 686 m then (if Nat.ble 687 m then 0 else 0) else (if Nat.ble 685 m then 0 else 0)) else (if Nat.ble 682 m then (if Nat.ble 683 m then 0 else 0) else (if Nat.ble 681 m then 0 else 0))) else (if Nat.ble 676 m then (if Nat.ble 678 m then (if Nat.ble 679 m then 0 else 0) else (if Nat.ble 677 m then 0 else 0)) else (if Nat.ble 674 m then (if Nat.ble 675 m then 0 else 0) else (if Nat.ble 673 m then 0 else 0))))) else (if Nat.ble 656 m then (if Nat.ble 664 m then (if Nat.ble 668 m then (if Nat.ble 670 m then (if Nat.ble 671 m then 0 else 0) else (if Nat.ble 669 m then 0 else 0)) else (if Nat.ble 666 m then (if Nat.ble 667 m then 0 else 0) else (if Nat.ble 665 m then 0 else 0))) else (if Nat.ble 660 m then (if Nat.ble 662 m then (if Nat.ble 663 m then 0 else 0) else (if Nat.ble 661 m then 0 else 0)) else (if Nat.ble 658 m then (if Nat.ble 659 m then 0 else 0) else (if Nat.ble 657 m then 0 else 0)))) else (if Nat.ble 648 m then (if Nat.ble 652 m then (if Nat.ble 654 m then (if Nat.ble 655 m then 0 else 0) else (if Nat.ble 653 m then 0 else 0)) else (if Nat.ble 650 m then (if Nat.ble 651 m then 0 else 0) else (if Nat.ble 649 m then 0 else 0))) else (if Nat.ble 644 m then (if Nat.ble 646 m then (if Nat.ble 647 m then 0 else 0) else (if Nat.ble 645 m then 0 else 0)) else (if Nat.ble 642 m then (if Nat.ble 643 m then 0 else 0) else (if Nat.ble 641 m then 0 else 1014))))))) else (if Nat.ble 576 m then (if Nat.ble 608 m then (if Nat.ble 624 m then (if Nat.ble 632 m then (if Nat.ble 636 m then (if Nat.ble 638 m then (if Nat.ble 639 m then 1012 else 1011) else (if Nat.ble 637 m then 1009 else 1008)) else (if Nat.ble 634 m then (if Nat.ble 635 m then 1006 else 1004) else (if Nat.ble 633 m then 1003 else 1001))) else (if Nat.ble 628 m then (if Nat.ble 630 m then (if Nat.ble 631 m then 1000 else 998) else (if Nat.ble 629 m then 996 else 995)) else (if Nat.ble 626 m then (if Nat.ble 627 m then 993 else 992) else (if Nat.ble 625 m then 990 else 989)))) else (if Nat.ble 616 m then (if Nat.ble 620 m then (if Nat.ble 622 m then (if Nat.ble 623 m then 987 else 985) else (if Nat.ble 621 m then 984 else 982)) else (if Nat.ble 618 m then (if Nat.ble 619 m then 981 else 979) else (if Nat.ble 617 m then 977 else 976))) else (if Nat.ble 612 m then (if Nat.ble 614 m then (if Nat.ble 615 m then 974 else 973) else (if Nat.ble 613 m then 971 else 969)) else (if Nat.ble 610 m then (if Nat.ble 611 m then 968 else 966) else (if Nat.ble 609 m then 965 else 963))))) else (if Nat.ble 592 m then (if Nat.ble 600 m then (if Nat.ble 604 m then (if Nat.ble 606 m then (if Nat.ble 607 m then 962 else 960) else (if Nat.ble 605 m then 958 else 957)) else (if Nat.ble 602 m then (if Nat.ble 603 m then 955 else 954) else (if Nat.ble 601 m then 952 else 950))) else (if Nat.ble 596 m then (if Nat.ble 598 m then (if Nat.ble 599 m then 949 else 947) else (if Nat.ble 597 m then 946 else 944)) else (if Nat.ble 594 m then (if Nat.ble 595 m then 943 else 941) else (if Nat.ble 593 m then 939 else 938)))) else (if Nat.ble 584 m then (if Nat.ble 588 m then (if Nat.ble 590 m then (if Nat.ble 591 m then 936 else 935) else (if Nat.ble 589 m then 933 else 931)) else (if Nat.ble 586 m then (if Nat.ble 587 m then 930 else 928) else (if Nat.ble 585 m then 927 else 925))) else (if Nat.ble 580 m then (if Nat.ble 582 m then (if Nat.ble 583 m then 924 else 922) else (if Nat.ble 581 m then 920 else 919)) else (if Nat.ble 578 m then (if Nat.ble 579 m then 917 else 916) else (if Nat.ble 577 m then 914 else 912)))))) else (if Nat.ble 544 m then (if Nat.ble 560 m then (if Nat.ble 568 m then (if Nat.ble 572 m then (if Nat.ble 574 m then (if Nat.ble 575 m then 911 else 909) else (if Nat.ble 573 m then 908 else 906)) else (if Nat.ble 570 m then (if Nat.ble 571 m then 905 else 903) else (if Nat.ble 569 m then 901 else 900))) else (if Nat.ble 564 m then (if Nat.ble 566 m then (if Nat.ble 567 m then 898 else 897) else (if Nat.ble 565 m then 895 else 893)) else (if Nat.ble 562 m then (if Nat.ble 563 m then 892 else 890) else (if Nat.ble 561 m then 889 else 887)))) else (if Nat.ble 552 m then (if Nat.ble 556 m then (if Nat.ble 558 m then (if Nat.ble 559 m then 885 else 884) else (if Nat.ble 557 m then 882 else 881)) else (if Nat.ble 554 m then (if Nat.ble 555 m then 879 else 878) else (if Nat.ble 553 m then 876 else 874))) else (if Nat.ble 548 m then (if Nat.ble 550 m then (if Nat.ble 551 m then 873 else 871) else (if Nat.ble 549 m then 870 else 868)) else (if Nat.ble 546 m then (if Nat.ble 547 m then 866 else 865) else (if Nat.ble 545 m then 863 else 862))))) else (if Nat.ble 528 m then (if Nat.ble 536 m then (if Nat.ble 540 m then (if Nat.ble 542 m then (if Nat.ble 543 m then 860 else 859) else (if Nat.ble 541 m then 857 else 855)) else (if Nat.ble 538 m then (if Nat.ble 539 m then 854 else 852) else (if Nat.ble 537 m then 851 else 849))) else (if Nat.ble 532 m then (if Nat.ble 534 m then (if Nat.ble 535 m then 847 else 846) else (if Nat.ble 533 m then 844 else 843)) else (if Nat.ble 530 m then (if Nat.ble 531 m then 841 else 840) else (if Nat.ble 529 m then 838 else 836)))) else (if Nat.ble 520 m then (if Nat.ble 524 m then (if Nat.ble 526 m then (if Nat.ble 527 m then 835 else 833) else (if Nat.ble 525 m then 832 else 830)) else (if Nat.ble 522 m then (if Nat.ble 523 m then 828 else 827) else (if Nat.ble 521 m then 825 else 824))) else (if Nat.ble 516 m then (if Nat.ble 518 m then (if Nat.ble 519 m then 822 else 821) else (if Nat.ble 517 m then 819 else 817)) else (if Nat.ble 514 m then (if Nat.ble 515 m then 816 else 814) else (if Nat.ble 513 m then 813 else 811))))))))) else (if Nat.ble 256 m then (if Nat.ble 384 m then (if Nat.ble 448 m then (if Nat.ble 480 m then (if Nat.ble 496 m then (if Nat.ble 504 m then (if Nat.ble 508 m then (if Nat.ble 510 m then (if Nat.ble 511 m then 809 else 808) else (if Nat.ble 509 m then 806 else 805)) else (if Nat.ble 506 m then (if Nat.ble 507 m then 803 else 801) else (if Nat.ble 505 m then 800 else 798))) else (if Nat.ble 500 m then (if Nat.ble 502 m then (if Nat.ble 503 m then 797 else 795) else (if Nat.ble 501 m then 794 else 792)) else (if Nat.ble 498 m then (if Nat.ble 499 m then 790 else 789) else (if Nat.ble 497 m then 787 else 786)))) else (if Nat.ble 488 m then (if Nat.ble 492 m then (if Nat.ble 494 m then (if Nat.ble 495 m then 784 else 782) else (if Nat.ble 493 m then 781 else 779)) else (if Nat.ble 490 m then (if Nat.ble 491 m then 778 else 776) else (if Nat.ble 489 m then 775 else 773))) else (if Nat.ble 484 m then (if Nat.ble 486 m then (if Nat.ble 487 m then 771 else 770) else (if Nat.ble 485 m then 768 else 767)) else (if Nat.ble 482 m then (if Nat.ble 483 m then 765 else 763) else (if Nat.ble 481 m then 762 else 760))))) else (if Nat.ble 464 m then (if Nat.ble 472 m then (if Nat.ble 476 m then (if Nat.ble 478 m then (if Nat.ble 479 m then 759 else 757) else (if Nat.ble 477 m then 756 else 754)) else (if Nat.ble 474 m then (if Nat.ble 475 m then 752 else 751) else (if Nat.ble 473 m then 749 else 748))) else (if Nat.ble 468 m then (if Nat.ble 470 m then (if Nat.ble 471 m then 746 else 744) else (if Nat.ble 469 m then 743 else 741)) else (if Nat.ble 466 m then (if Nat.ble 467 m then 740 else 738) else (if Nat.ble 465 m then 737 else 735)))) else (if Nat.ble 456 m then (if Nat.ble 460 m then (if Nat.ble 462 m then (if Nat.ble 463 m then 733 else 732) else (if Nat.ble 461 m then 730 else 729)) else (if Nat.ble 458 m then (if Nat.ble 459 m then 727 else 725) else (if Nat.ble 457 m then 724 else 722))) else (if Nat.ble 452 m then (if Nat.ble 454 m then (if Nat.ble 455 m then 721 else 719) else (if Nat.ble 453 m then 717 else 716)) else (if Nat.ble 450 m then (if Nat.ble 451 m then 714 else 713) else (if Nat.ble 449 m then 711 else 710)))))) else (if Nat.ble 416 m then (if Nat.ble 432 m then (if Nat.ble 440 m then (if Nat.ble 444 m then (if Nat.ble 446 m then (if Nat.ble 447 m then 708 else 706) else (if Nat.ble 445 m then 705 else 703)) else (if Nat.ble 442 m then (if Nat.ble 443 m then 702 else 700) else (if Nat.ble 441 m then 698 else 697))) else (if Nat.ble 436 m then (if Nat.ble 438 m then (if Nat.ble 439 m then 695 else 694) else (if Nat.ble 437 m then 692 else 691)) else (if Nat.ble 434 m then (if Nat.ble 435 m then 689 else 687) else (if Nat.ble 433 m then 686 else 684)))) else (if Nat.ble 424 m then (if Nat.ble 428 m then (if Nat.ble 430 m then (if Nat.ble 431 m then 683 else 681) else (if Nat.ble 429 m then 679 else 678)) else (if Nat.ble 426 m then (if Nat.ble 427 m then 676 else 675) else (if Nat.ble 425 m then 673 else 672))) else (if Nat.ble 420 m then (if Nat.ble 422 m then (if Nat.ble 423 m then 670 else 668) else (if Nat.ble 421 m then 667 else 665)) else (if Nat.ble 418 m then (if Nat.ble 419 m then 664 else 662) else (if Nat.ble 417 m then 660 else 659))))) else (if Nat.ble 400 m then (if Nat.ble 408 m then (if Nat.ble 412 m then (if Nat.ble 414 m then (if Nat.ble 415 m then 657 else 656) else (if Nat.ble 413 m then 654 else 653)) else (if Nat.ble 410 m then (if Nat.ble 411 m then 651 else 649) else (if Nat.ble 409 m then 648 else 646))) else (if Nat.ble 404 m then (if Nat.ble 406 m then (if Nat.ble 407 m then 645 else 643) else (if Nat.ble 405 m then 641 else 640)) else (if Nat.ble 402 m then (if Nat.ble 403 m then 638 else 637) else (if Nat.ble 401 m then 635 else 633)))) else (if Nat.ble 392 m then (if Nat.ble 396 m then (if Nat.ble 398 m then (if Nat.ble 399 m then 632 else 630) else (if Nat.ble 397 m then 629 else 627)) else (if Nat.ble 394 m then (if Nat.ble 395 m then 626 else 624) else (if Nat.ble 393 m then 622 else 621))) else (if Nat.ble 388 m then (if Nat.ble 390 m then (if Nat.ble 391 m then 619 else 618) else (if Nat.ble 389 m then 616 else 614)) else (if Nat.ble 386 m then (if Nat.ble 387 m then 613 else 611) else (if Nat.ble 385 m then 610 else 608))))))) else (if Nat.ble 320 m then (if Nat.ble 352 m then (if Nat.ble 368 m then (if Nat.ble 376 m then (if Nat.ble 380 m then (if Nat.ble 382 m then (if Nat.ble 383 m then 607 else 605) else (if Nat.ble 381 m then 603 else 602)) else (if Nat.ble 378 m then (if Nat.ble 379 m then 600 else 599) else (if Nat.ble 377 m then 597 else 595))) else (if Nat.ble 372 m then (if Nat.ble 374 m then (if Nat.ble 375 m then 594 else 592) else (if Nat.ble 373 m then 591 else 589)) else (if Nat.ble 370 m then (if Nat.ble 371 m then 588 else 586) else (if Nat.ble 369 m then 584 else 583)))) else (if Nat.ble 360 m then (if Nat.ble 364 m then (if Nat.ble 366 m then (if Nat.ble 367 m then 581 else 580) else (if Nat.ble 365 m then 578 else 576)) else (if Nat.ble 362 m then (if Nat.ble 363 m then 575 else 573) else (if Nat.ble 361 m then 572 else 570))) else (if Nat.ble 356 m then (if Nat.ble 358 m then (if Nat.ble 359 m then 569 else 567) else (if Nat.ble 357 m then 565 else 564)) else (if Nat.ble 354 m then (if Nat.ble 355 m then 562 else 561) else (if Nat.ble 353 m then 559 else 557))))) else (if Nat.ble 336 m then (if Nat.ble 344 m then (if Nat.ble 348 m then (if Nat.ble 350 m then (if Nat.ble 351 m then 556 else 554) else (if Nat.ble 349 m then 553 else 551)) else (if Nat.ble 346 m then (if Nat.ble 347 m then 549 else 548) else (if Nat.ble 345 m then 546 else 545))) else (if Nat.ble 340 m then (if Nat.ble 342 m then (if Nat.ble 343 m then 543 else 542) else (if Nat.ble 341 m then 540 else 538)) else (if Nat.ble 338 m then (if Nat.ble 339 m then 537 else 535) else (if Nat.ble 337 m then 534 else 532)))) else (if Nat.ble 328 m then (if Nat.ble 332 m then (if Nat.ble 334 m then (if Nat.ble 335 m then 530 else 529) else (if Nat.ble 333 m then 527 else 526)) else (if Nat.ble 330 m then (if Nat.ble 331 m then 524 else 523) else (if Nat.ble 329 m then 521 else 519))) else (if Nat.ble 324 m then (if Nat.ble 326 m then (if Nat.ble 327 m then 518 else 516) else (if Nat.ble 325 m then 515 else 513)) else (if Nat.ble 322 m then (if Nat.ble 323 m then 511 else 510) else (if Nat.ble 321 m then 508 else 507)))))) else (if Nat.ble 288 m then (if Nat.ble 304 m then (if Nat.ble 312 m then (if Nat.ble 316 m then (if Nat.ble 318 m then (if Nat.ble 319 m then 505 else 504) else (if Nat.ble 317 m then 502 else 500)) else (if Nat.ble 314 m then (if Nat.ble 315 m then 499 else 497) else (if Nat.ble 313 m then 496 else 494))) else (if Nat.ble 308 m then (if Nat.ble 310 m then (if Nat.ble 311 m then 492 else 491) else (if Nat.ble 309 m then 489 else 488)) else (if Nat.ble 306 m then (if Nat.ble 307 m then 486 else 484) else (if Nat.ble 305 m then 483 else 481)))) else (if Nat.ble 296 m then (if Nat.ble 300 m then (if Nat.ble 302 m then (if Nat.ble 303 m then 480 else 478) else (if Nat.ble 301 m then 477 else 475)) else (if Nat.ble 298 m then (if Nat.ble 299 m then 473 else 472) else (if Nat.ble 297 m then 470 else 469))) else (if Nat.ble 292 m then (if Nat.ble 294 m then (if Nat.ble 295 m then 467 else 465) else (if Nat.ble 293 m then 464 else 462)) else (if Nat.ble 290 m then (if Nat.ble 291 m then 461 else 459) else (if Nat.ble 289 m then 458 else 456))))) else (if Nat.ble 272 m then (if Nat.ble 280 m then (if Nat.ble 284 m then (if Nat.ble 286 m then (if Nat.ble 287 m then 454 else 453) else (if Nat.ble 285 m then 451 else 450)) else (if Nat.ble 282 m then (if Nat.ble 283 m then 448 else 446) else (if Nat.ble 281 m then 445 else 443))) else (if Nat.ble 276 m then (if Nat.ble 278 m then (if Nat.ble 279 m then 442 else 440) else (if Nat.ble 277 m then 439 else 437)) else (if Nat.ble 274 m then (if Nat.ble 275 m then 435 else 434) else (if Nat.ble 273 m then 432 else 431)))) else (if Nat.ble 264 m then (if Nat.ble 268 m then (if Nat.ble 270 m then (if Nat.ble 271 m then 429 else 427) else (if Nat.ble 269 m then 426 else 424)) else (if Nat.ble 266 m then (if Nat.ble 267 m then 423 else 421) else (if Nat.ble 265 m then 420 else 418))) else (if Nat.ble 260 m then (if Nat.ble 262 m then (if Nat.ble 263 m then 416 else 415) else (if Nat.ble 261 m then 413 else 412)) else (if Nat.ble 258 m then (if Nat.ble 259 m then 410 else 408) else (if Nat.ble 257 m then 407 else 405)))))))) else (if Nat.ble 128 m then (if Nat.ble 192 m then (if Nat.ble 224 m then (if Nat.ble 240 m then (if Nat.ble 248 m then (if Nat.ble 252 m then (if Nat.ble 254 m then (if Nat.ble 255 m then 404 else 402) else (if Nat.ble 253 m then 400 else 399)) else (if Nat.ble 250 m then (if Nat.ble 251 m then 397 else 396) else (if Nat.ble 249 m then 394 else 393))) else (if Nat.ble 244 m then (if Nat.ble 246 m then (if Nat.ble 247 m then 391 else 389) else (if Nat.ble 245 m then 388 else 386)) else (if Nat.ble 242 m then (if Nat.ble 243 m then 385 else 383) else (if Nat.ble 241 m then 381 else 380)))) else (if Nat.ble 232 m then (if Nat.ble 236 m then (if Nat.ble 238 m then (if Nat.ble 239 m then 378 else 377) else (if Nat.ble 237 m then 375 else 374)) else (if Nat.ble 234 m then (if Nat.ble 235 m then 372 else 370) else (if Nat.ble 233 m then 369 else 367))) else (if Nat.ble 228 m then (if Nat.ble 230 m then (if Nat.ble 231 m then 366 else 364) else (if Nat.ble 229 m then 362 else 361)) else (if Nat.ble 226 m then (if Nat.ble 227 m then 359 else 358) else (if Nat.ble 225 m then 356 else 355))))) else (if Nat.ble 208 m then (if Nat.ble 216 m then (if Nat.ble 220 m then (if Nat.ble 222 m then (if Nat.ble 223 m then 353 else 351) else (if Nat.ble 221 m then 350 else 348)) else (if Nat.ble 218 m then (if Nat.ble 219 m then 347 else 345) else (if Nat.ble 217 m then 343 else 342))) else (if Nat.ble 212 m then (if Nat.ble 214 m then (if Nat.ble 215 m then 340 else 339) else (if Nat.ble 213 m then 337 else 336)) else (if Nat.ble 210 m then (if Nat.ble 211 m then 334 else 332) else (if Nat.ble 209 m then 331 else 329)))) else (if Nat.ble 200 m then (if Nat.ble 204 m then (if Nat.ble 206 m then (if Nat.ble 207 m then 328 else 326) else (if Nat.ble 205 m then 324 else 323)) else (if Nat.ble 202 m then (if Nat.ble 203 m then 321 else 320) else (if Nat.ble 201 m then 318 else 316))) else (if Nat.ble 196 m then (if Nat.ble 198 m then (if Nat.ble 199 m then 315 else 313) else (if Nat.ble 197 m then 312 else 310)) else (if Nat.ble 194 m then (if Nat.ble 195 m then 309 else 307) else (if Nat.ble 193 m then 305 else 304)))))) else (if Nat.ble 160 m then (if Nat.ble 176 m then (if Nat.ble 184 m then (if Nat.ble 188 m then (if Nat.ble 190 m then (if Nat.ble 191 m then 302 else 301) else (if Nat.ble 189 m then 299 else 297)) else (if Nat.ble 186 m then (if Nat.ble 187 m then 296 else 294) else (if Nat.ble 185 m then 293 else 291))) else (if Nat.ble 180 m then (if Nat.ble 182 m then (if Nat.ble 183 m then 290 else 288) else (if Nat.ble 181 m then 286 else 285)) else (if Nat.ble 178 m then (if Nat.ble 179 m then 283 else 282) else (if Nat.ble 177 m then 280 else 278)))) else (if Nat.ble 168 m then (if Nat.ble 172 m then (if Nat.ble 174 m then (if Nat.ble 175 m then 277 else 275) else (if Nat.ble 173 m then 274 else 272)) else (if Nat.ble 170 m then (if Nat.ble 171 m then 271 else 269) else (if Nat.ble 169 m then 267 else 266))) else (if Nat.ble 164 m then (if Nat.ble 166 m then (if Nat.ble 167 m then 264 else 263) else (if Nat.ble 165 m then 261 else 259)) else (if Nat.ble 162 m then (if Nat.ble 163 m then 258 else 256) else (if Nat.ble 161 m then 255 else 253))))) else (if Nat.ble 144 m then (if Nat.ble 152 m then (if Nat.ble 156 m then (if Nat.ble 158 m then (if Nat.ble 159 m then 252 else 250) else (if Nat.ble 157 m then 248 else 247)) else (if Nat.ble 154 m then (if Nat.ble 155 m then 245 else 244) else (if Nat.ble 153 m then 242 else 240))) else (if Nat.ble 148 m then (if Nat.ble 150 m then (if Nat.ble 151 m then 239 else 237) else (if Nat.ble 149 m then 236 else 234)) else (if Nat.ble 146 m then (if Nat.ble 147 m then 232 else 231) else (if Nat.ble 145 m then 229 else 228)))) else (if Nat.ble 136 m then (if Nat.ble 140 m then (if Nat.ble 142 m then (if Nat.ble 143 m then 226 else 225) else (if Nat.ble 141 m then 223 else 221)) else (if Nat.ble 138 m then (if Nat.ble 139 m then 220 else 218) else (if Nat.ble 137 m then 217 else 215))) else (if Nat.ble 132 m then (if Nat.ble 134 m then (if Nat.ble 135 m then 213 else 212) else (if Nat.ble 133 m then 210 else 209)) else (if Nat.ble 130 m then (if Nat.ble 131 m then 207 else 206) else (if Nat.ble 129 m then 204 else 202))))))) else (if Nat.ble 64 m then (if Nat.ble 96 m then (if Nat.ble 112 m then (if Nat.ble 120 m then (if Nat.ble 124 m then (if Nat.ble 126 m then (if Nat.ble 127 m then 201 else 199) else (if Nat.ble 125 m then 198 else 196)) else (if Nat.ble 122 m then (if Nat.ble 123 m then 194 else 193) else (if Nat.ble 121 m then 191 else 190))) else (if Nat.ble 116 m then (if Nat.ble 118 m then (if Nat.ble 119 m then 188 else 187) else (if Nat.ble 117 m then 185 else 183)) else (if Nat.ble 114 m then (if Nat.ble 115 m then 182 else 180) else (if Nat.ble 113 m then 179 else 177)))) else (if Nat.ble 104 m then (if Nat.ble 108 m then (if Nat.ble 110 m then (if Nat.ble 111 m then 175 else 174) else (if Nat.ble 109 m then 172 else 171)) else (if Nat.ble 106 m then (if Nat.ble 107 m then 169 else 168) else (if Nat.ble 105 m then 166 else 164))) else (if Nat.ble 100 m then (if Nat.ble 102 m then (if Nat.ble 103 m then 163 else 161) else (if Nat.ble 101 m then 160 else 158)) else (if Nat.ble 98 m then (if Nat.ble 99 m then 156 else 155) else (if Nat.ble 97 m then 153 else 152))))) else (if Nat.ble 80 m then (if Nat.ble 88 m then (if Nat.ble 92 m then (if Nat.ble 94 m then (if Nat.ble 95 m then 150 else 148) else (if Nat.ble 93 m then 147 else 145)) else (if Nat.ble 90 m then (if Nat.ble 91 m then 144 else 142) else (if Nat.ble 89 m then 141 else 139))) else (if Nat.ble 84 m then (if Nat.ble 86 m then (if Nat.ble 87 m then 137 else 136) else (if Nat.ble 85 m then 134 else 133)) else (if Nat.ble 82 m then (if Nat.ble 83 m then 131 else 129) else (if Nat.ble 81 m then 128 else 126)))) else (if Nat.ble 72 m then (if Nat.ble 76 m then (if Nat.ble 78 m then (if Nat.ble 79 m then 125 else 123) else (if Nat.ble 77 m then 122 else 120)) else (if Nat.ble 74 m then (if Nat.ble 75 m then 118 else 117) else (if Nat.ble 73 m then 115 else 114))) else (if Nat.ble 68 m then (if Nat.ble 70 m then (if Nat.ble 71 m then 112 else 110) else (if Nat.ble 69 m then 109 else 107)) else (if Nat.ble 66 m then (if Nat.ble 67 m then 106 else 104) else (if Nat.ble 65 m then 103 else 101)))))) else (if Nat.ble 32 m then (if Nat.ble 48 m then (if Nat.ble 56 m then (if Nat.ble 60 m then (if Nat.ble 62 m then (if Nat.ble 63 m then 99 else 98) else (if Nat.ble 61 m then 96 else 95)) else (if Nat.ble 58 m then (if Nat.ble 59 m then 93 else 91) else (if Nat.ble 57 m then 90 else 88))) else (if Nat.ble 52 m then (if Nat.ble 54 m then (if Nat.ble 55 m then 87 else 85) else (if Nat.ble 53 m then 84 else 82)) else (if Nat.ble 50 m then (if Nat.ble 51 m then 80 else 79) else (if Nat.ble 49 m then 77 else 76)))) else (if Nat.ble 40 m then (if Nat.ble 44 m then (if Nat.ble 46 m then (if Nat.ble 47 m then 74 else 72) else (if Nat.ble 45 m then 71 else 69)) else (if Nat.ble 42 m then (if Nat.ble 43 m then 68 else 66) else (if Nat.ble 41 m then 64 else 63))) else (if Nat.ble 36 m then (if Nat.ble 38 m then (if Nat.ble 39 m then 61 else 60) else (if Nat.ble 37 m then 58 else 57)) else (if Nat.ble 34 m then (if Nat.ble 35 m then 55 else 53) else (if Nat.ble 33 m then 52 else 50))))) else (if Nat.ble 16 m then (if Nat.ble 24 m then (if Nat.ble 28 m then (if Nat.ble 30 m then (if Nat.ble 31 m then 49 else 47) else (if Nat.ble 29 m then 45 else 44)) else (if Nat.ble 26 m then (if Nat.ble 27 m then 42 else 41) else (if Nat.ble 25 m then 39 else 38))) else (if Nat.ble 20 m then (if Nat.ble 22 m then (if Nat.ble 23 m then 36 else 34) else (if Nat.ble 21 m then 33 else 31)) else (if Nat.ble 18 m then (if Nat.ble 19 m then 30 else 28) else (if Nat.ble 17 m then 26 else 25)))) else (if Nat.ble 8 m then (if Nat.ble 12 m then (if Nat.ble 14 m then (if Nat.ble 15 m then 23 else 22) else (if Nat.ble 13 m then 20 else 19)) else (if Nat.ble 10 m then (if Nat.ble 11 m then 17 else 15) else (if Nat.ble 9 m then 14 else 12))) else (if Nat.ble 4 m then (if Nat.ble 6 m then (if Nat.ble 7 m then 11 else 9) else (if Nat.ble 5 m then 7 else 6)) else (if Nat.ble 2 m then (if Nat.ble 3 m then 4 else 3) else (if Nat.ble 1 m then 1 else 0))))))))))

private theorem maxPow2Fast11_ok :
    allTree10_4 10 0 (fun m => if Nat.ble m 640 then maxPow2Fast11 m == maxPow2_11 m else true) = true := rfl

private theorem maxPow2Fast11_eq {m : ℕ} (hm : m ≤ 640) : maxPow2Fast11 m = maxPow2_11 m := by
  have h := (allTree10_4_eq 10 0 _).mp maxPow2Fast11_ok m (by omega)
  simp only [Nat.zero_add, Nat.ble_eq.mpr hm, ↓reduceIte, beq_iff_eq] at h
  exact h

private theorem p640_lt_1024_chk :
    Nat.ble (fastPow11 3 640 + 1) (fastPow11 2 (0 + 2 ^ 10)) = true := rfl

private theorem maxPow2_11_eq_10 {m : ℕ} (hm : m ≤ 640) : maxPow2_11 m = maxPow2_10 m := by
  have s11 := maxPow2_11_spec (by omega : m ≤ 1000)
  have hmax640 : 3 ^ m < 2 ^ (0 + 2 ^ 10) :=
    pow_lt_of_le_fastPow11_chk (by decide) hm (by decide) (by decide) p640_lt_1024_chk
  have h10Aux : ∀ p3 d lo : ℕ, 2 ^ lo ≤ p3 → p3 < 2 ^ (lo + 2 ^ d) → lo + 2 ^ d ≤ 1024 →
      2 ^ maxPow2_10Aux p3 d lo ≤ p3 ∧ p3 < 2 ^ (maxPow2_10Aux p3 d lo + 1) := by
    intro p3 d; induction d with
    | zero => intro lo hlo hhi _; simpa [maxPow2_10Aux, pow_zero] using ⟨hlo, hhi⟩
    | succ d ih =>
        intro lo hlo hhi hb
        have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
        have hmid_lt : lo + 2 ^ d < 1024 := by
          have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          rw [hpow] at hb; omega
        dsimp only [maxPow2_10Aux]
        rw [fastPow10_eq4 2 (lo + 2 ^ d) hmid_lt]
        by_cases hc : 2 ^ (lo + 2 ^ d) ≤ p3
        · simp only [Nat.ble_eq.mpr hc, ↓reduceIte]
          rw [hpow, ← Nat.add_assoc] at hhi hb
          exact ih (lo + 2 ^ d) hc hhi hb
        · have hbf : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = false :=
            Bool.eq_false_iff.mpr fun ht => hc (Nat.ble_eq.mp ht)
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          exact ih lo hlo (Nat.lt_of_not_ge hc) hmid_lt.le
  have s10 : 2 ^ maxPow2_10 m ≤ 3 ^ m ∧ 3 ^ m < 2 ^ (maxPow2_10 m + 1) := by
    unfold maxPow2_10
    rw [fastPow10_eq4 3 m (by omega)]
    exact h10Aux (3 ^ m) 10 0 (by simp; exact Nat.one_le_pow _ _ (by decide)) hmax640 (by decide)
  have h1 : 2 ^ maxPow2_11 m < 2 ^ (maxPow2_10 m + 1) := lt_of_le_of_lt s11.1 s10.2
  have h2 : 2 ^ maxPow2_10 m < 2 ^ (maxPow2_11 m + 1) := lt_of_le_of_lt s10.1 s11.2
  have lt1 : maxPow2_11 m < maxPow2_10 m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h1
  have lt2 : maxPow2_10 m < maxPow2_11 m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp h2
  omega

/-- Exact `11`-bit analytic upper-bound total valid across all `K ≤ 1,000`. -/
def upperBound11 (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ min (maxPow2_11 m) (K - o + m)

/-- Exact `11`-bit analytic envelope numerator valid across all `K ≤ 1,000`. -/
def envNum11 (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * (2 ^ min (maxPow2_11 m) (K - o + m) - 2 ^ m)

/-- Fast `11`-bit balanced Horner checker testing `envNum11 K o < D * 3 ^ o` (`o ≤ 640`). -/
def checkEnvFast11 (K o D : ℕ) : Bool :=
  let res := hornerTree 10 0 o fun m =>
    let cap := K - o + m
    let a := maxPow2Fast11 m
    let idx := if Nat.ble a cap then a else cap
    fastPow11 2 idx
  let p3 := res.2
  let lo := p3 - fastPow11 2 o
  Nat.ble (res.1 - lo + 1) (D * p3)

/-- Tail checker testing `4 * envNum11 K o + 2 ^ K < 4 * D * 3 ^ o` at `o = lo + 2` (`o ≤ 640`). -/
def checkEnvTail11 (K o D : ℕ) : Bool :=
  let res := hornerTree 10 0 o fun m =>
    let cap := K - o + m
    let a := maxPow2Fast11 m
    let idx := if Nat.ble a cap then a else cap
    fastPow11 2 idx
  let p3 := res.2
  let lo := p3 - fastPow11 2 o
  Nat.ble (4 * (res.1 - lo) + fastPow11 2 K + 1) (4 * D * p3)

private theorem envNum11_eq_envNum10 {K o : ℕ} (ho : o ≤ 640) : envNum11 K o = envNum10 K o := by
  unfold envNum11 envNum10
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  rw [maxPow2_11_eq_10 (by omega)]

private theorem hornerTree_eq4 (d b o : ℕ) (f : ℕ → ℕ) :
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

private theorem ite_ble_eq_min11 (a b : ℕ) : (if Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, min_eq_left h]
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    simp [hb, min_eq_right (le_of_not_ge h)]

private theorem lowerConst_eq_total11 (o : ℕ) :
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

private theorem upperBound11_sub_eq_envNum11 {K o : ℕ} (ho : o ≤ 1000) :
    3 ^ o - 2 ^ o ≤ upperBound11 K o ∧ upperBound11 K o - (3 ^ o - 2 ^ o) = envNum11 K o := by
  have hadd : envNum11 K o + ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m = upperBound11 K o := by
    unfold envNum11 upperBound11
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmlt : m < o := Finset.mem_range.mp hm
    have hma : m ≤ maxPow2_11 m := le_maxPow2_11 (by omega)
    rw [← mul_add, Nat.sub_add_cancel (Nat.pow_le_pow_right (by decide) (le_min hma (by omega)))]
  rw [lowerConst_eq_total11 o] at hadd
  omega

private theorem lowerConst_le_compConst11 (j n : ℕ) :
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

private theorem compOddCount_sub_le_sub11 (K j n : ℕ) (hj : j ≤ K) :
    compOddCount K n - compOddCount j n ≤ K - j := by
  conv_lhs => rw [show K = j + (K - j) by omega]
  rw [compOddCount_add_right]
  have hle := compOddCount_le (K - j) (compIter j n)
  omega

private theorem compConst_le_prefixUpper11 {K n : ℕ} (hK : K ≤ 1000) (hs : IsCoeffSurv K n)
    {j : ℕ} (hj : j ≤ K) :
    compConst j n ≤
      ∑ m ∈ Finset.range (compOddCount j n),
        3 ^ (compOddCount j n - 1 - m) * 2 ^ min (maxPow2_11 m) (K - compOddCount K n + m) := by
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
                2 ^ min (maxPow2_11 m) (K - compOddCount K n + m) =
            3 * ∑ m ∈ Finset.range (compOddCount j n),
              3 ^ (compOddCount j n - 1 - m) *
                2 ^ min (maxPow2_11 m) (K - compOddCount K n + m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < compOddCount j n := Finset.mem_range.mp hm
          rw [show compOddCount j n + 1 - 1 - m = (compOddCount j n - 1 - m) + 1 by omega, pow_succ']; ring
        rw [hcongr]
        have ho_le : compOddCount j n ≤ 1000 := le_trans (compOddCount_le j n) (by omega)
        have hj_le_a : j ≤ maxPow2_11 (compOddCount j n) := by
          have h2j : 2 ^ j ≤ 3 ^ compOddCount j n := by
            cases j with
            | zero => simp [compOddCount]
            | succ j' => exact hs (j' + 1) (by omega) (by omega)
          have hlt := lt_of_le_of_lt h2j (maxPow2_11_spec ho_le).2
          have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
          omega
        have hj_le_cap : j ≤ K - compOddCount K n + compOddCount j n := by
          have hdiff := compOddCount_sub_le_sub11 K j n (by omega)
          have hjk : compOddCount j n ≤ compOddCount K n := by
            conv_rhs => rw [show K = j + (K - j) by omega]
            rw [compOddCount_add_right]; omega
          omega
        have h2le : 2 ^ j ≤
            2 ^ min (maxPow2_11 (compOddCount j n)) (K - compOddCount K n + compOddCount j n) :=
          Nat.pow_le_pow_right (by decide) (le_min hj_le_a hj_le_cap)
        omega

/-- Every `Δo = 0` collision `a < b` of `IsCoeffSurv K` (`K ≤ 1,000`) satisfies
`(b - a) * 3 ^ o ≤ envNum11 K o`. -/
private theorem collision_diff_mul_pow3_le_envNum11 {K a b : ℕ} (hK : K ≤ 1000)
    (hsa : IsCoeffSurv K a) (_hsb : IsCoeffSurv K b) (hab : a < b)
    (hiter : compIter K a = compIter K b) (hodd : compOddCount K a = compOddCount K b) :
    (b - a) * 3 ^ compOddCount K a ≤ envNum11 K (compOddCount K a) := by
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
  have hba : compConst K a ≤ upperBound11 K o := compConst_le_prefixUpper11 hK hsa le_rfl
  have hbb : 3 ^ o - 2 ^ o ≤ compConst K b := by
    simpa [← hodd] using lowerConst_le_compConst11 K b
  have hoK : o ≤ K := compOddCount_le K a
  have hsub := (upperBound11_sub_eq_envNum11 (K := K) (le_trans hoK hK)).2
  rw [hdiff, ← hsub]
  omega

private theorem hornerTree_upperBound11 {K o : ℕ} (hK : K ≤ 1000) (ho : o ≤ 640) :
    let res := hornerTree 10 0 o fun m =>
      let cap := K - o + m
      let a := maxPow2Fast11 m
      let idx := if Nat.ble a cap then a else cap
      fastPow11 2 idx
    res.1 = upperBound11 K o ∧ res.2 = 3 ^ o := by
  intro res
  have heq := hornerTree_eq4 10 0 o fun m =>
    let cap := K - o + m
    let a := maxPow2Fast11 m
    let idx := if Nat.ble a cap then a else cap
    fastPow11 2 idx
  rw [Nat.min_zero, min_eq_left (by omega : o ≤ 0 + 2 ^ 10), Nat.Ico_zero_eq_range] at heq
  dsimp only [res]
  rw [heq.1, heq.2]
  refine ⟨?_, rfl⟩
  unfold upperBound11
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  dsimp only
  rw [maxPow2Fast11_eq (by omega), ite_ble_eq_min11]
  have hmin_lt : min (maxPow2_11 m) (K - o + m) < 2048 :=
    lt_of_le_of_lt (min_le_right _ _) (by omega)
  rw [fastPow11_eq 2 _ hmin_lt]

private theorem checkEnvFast11_sound {K o D : ℕ} (hK : K ≤ 1000) (ho : o ≤ 640)
    (hchk : checkEnvFast11 K o D = true) : envNum11 K o < D * 3 ^ o := by
  dsimp only [checkEnvFast11] at hchk
  have hht := hornerTree_upperBound11 hK ho
  dsimp only at hht
  rw [hht.1, hht.2, fastPow11_eq 2 o (by omega)] at hchk
  have hble := Nat.ble_eq.mp hchk
  have hsub := (upperBound11_sub_eq_envNum11 (K := K) (o := o) (by omega)).2
  rw [hsub] at hble
  exact hble

private theorem checkEnvFast11_false_ge {K o D : ℕ} (hK : K ≤ 1000) (ho : o ≤ 640)
    (hchk : checkEnvFast11 K o D = false) : D * 3 ^ o ≤ envNum11 K o := by
  dsimp only [checkEnvFast11] at hchk
  have hht := hornerTree_upperBound11 hK ho
  dsimp only at hht
  rw [hht.1, hht.2, fastPow11_eq 2 o (by omega)] at hchk
  have hnot : ¬ (upperBound11 K o - (3 ^ o - 2 ^ o) + 1 ≤ D * 3 ^ o) := fun h => by
    have : Nat.ble (upperBound11 K o - (3 ^ o - 2 ^ o) + 1) (D * 3 ^ o) = true := Nat.ble_eq.mpr h
    rw [hchk] at this; contradiction
  have hsub := (upperBound11_sub_eq_envNum11 (K := K) (o := o) (by omega)).2
  rw [hsub] at hnot
  exact Nat.le_of_not_lt hnot

private theorem checkEnvTail11_sound {K o D : ℕ} (hK : K ≤ 1000) (ho : o ≤ 640)
    (hchk : checkEnvTail11 K o D = true) : 4 * envNum11 K o + 2 ^ K < 4 * D * 3 ^ o := by
  dsimp only [checkEnvTail11] at hchk
  have hht := hornerTree_upperBound11 hK ho
  dsimp only at hht
  rw [hht.1, hht.2, fastPow11_eq 2 o (by omega), fastPow11_eq 2 K (by omega)] at hchk
  have hble := Nat.ble_eq.mp hchk
  have hsub := (upperBound11_sub_eq_envNum11 (K := K) (o := o) (by omega)).2
  rw [hsub] at hble
  exact hble

private theorem envNum11_tail_step {K o : ℕ} (hK1 : 1 ≤ K) (ho : o ≤ 1000) :
    envNum11 K (o + 1) ≤ 3 * envNum11 K o + 2 ^ (K - 1) := by
  unfold envNum11
  rw [Finset.sum_range_succ, show o + 1 - 1 - o = 0 by omega, pow_zero, one_mul,
    show K - (o + 1) + o = (if o < K then K - 1 else o) by split_ifs <;> omega]
  have hlast : 2 ^ min (maxPow2_11 o) (if o < K then K - 1 else o) - 2 ^ o ≤ 2 ^ (K - 1) := by
    by_cases hok : o < K
    · simp only [hok, ↓reduceIte]
      have hmin : min (maxPow2_11 o) (K - 1) ≤ K - 1 := min_le_right _ _
      have hpow : 2 ^ min (maxPow2_11 o) (K - 1) ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by decide) hmin
      exact le_trans (Nat.sub_le _ _) hpow
    · simp only [hok, ↓reduceIte]
      have hle := le_maxPow2_11 ho
      rw [min_eq_right hle, Nat.sub_self]
      exact Nat.zero_le _
  have hpref :
      ∑ m ∈ Finset.range o, 3 ^ (o + 1 - 1 - m) * (2 ^ min (maxPow2_11 m) (K - (o + 1) + m) - 2 ^ m) ≤
        3 * ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * (2 ^ min (maxPow2_11 m) (K - o + m) - 2 ^ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmlt : m < o := Finset.mem_range.mp hm
    rw [show o + 1 - 1 - m = (o - 1 - m) + 1 by omega, pow_succ]
    have hmul_rhs : 3 * (3 ^ (o - 1 - m) * (2 ^ min (maxPow2_11 m) (K - o + m) - 2 ^ m)) =
        3 ^ (o - 1 - m) * 3 * (2 ^ min (maxPow2_11 m) (K - o + m) - 2 ^ m) := by ring
    rw [hmul_rhs]
    have hmin_le : min (maxPow2_11 m) (K - (o + 1) + m) ≤ min (maxPow2_11 m) (K - o + m) :=
      min_le_min_left _ (by omega)
    have hpow2 : 2 ^ min (maxPow2_11 m) (K - (o + 1) + m) ≤ 2 ^ min (maxPow2_11 m) (K - o + m) :=
      Nat.pow_le_pow_right (by decide) hmin_le
    exact Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hpow2 _)
  omega

private theorem envNum11_tail_bound {K o₀ D : ℕ} (hK1 : 1 ≤ K) (hbound : 4 * envNum11 K o₀ + 2 ^ K < 4 * D * 3 ^ o₀)
    (t : ℕ) (ht_le : o₀ + t ≤ 1000) :
    4 * envNum11 K (o₀ + t) + 2 ^ K < 4 * D * 3 ^ (o₀ + t) := by
  induction t with
  | zero => simpa using hbound
  | succ t ih =>
      have iht := ih (by omega)
      have hstep := envNum11_tail_step (K := K) (o := o₀ + t) hK1 (by omega)
      have h2K : 2 * 2 ^ (K - 1) = 2 ^ K := by
        rw [← pow_succ', show K - 1 + 1 = K by omega]
      have hp3 : 3 ^ (o₀ + t + 1) = 3 * 3 ^ (o₀ + t) := by rw [pow_succ']
      have h3m : 4 * D * (3 * 3 ^ (o₀ + t)) = 3 * (4 * D * 3 ^ (o₀ + t)) := by ring
      rw [← Nat.add_assoc, hp3, h3m]
      omega

private theorem envNum11_mono_top {K Kmax o : ℕ} (hKKmax : K ≤ Kmax) (hoK : o ≤ K) :
    let o' := Kmax - K + o
    o' ≤ Kmax ∧ Kmax - o' = K - o ∧ 3 ^ (o' - o) * envNum11 K o ≤ envNum11 Kmax o' := by
  intro o'
  have ho'le : o' ≤ Kmax := by dsimp only [o']; omega
  have hgap : Kmax - o' = K - o := by dsimp only [o']; omega
  refine ⟨ho'le, hgap, ?_⟩
  unfold envNum11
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

private theorem checkEnvTailBlock11_sound {Kmax D lo_prev : ℕ} (hK1 : 1 ≤ Kmax) (hK1000 : Kmax ≤ 1000)
    (hlo2 : lo_prev + 3 ≤ 640)
    (hlo_lt : 3 ^ lo_prev < 2 ^ Kmax)
    (hc0 : checkEnvFast11 Kmax (lo_prev + 1) D = true)
    (hc1 : checkEnvFast11 Kmax (lo_prev + 2) D = true)
    (hc2 : checkEnvTail11 Kmax (lo_prev + 3) D = true) :
    ∀ K o : ℕ, 2 ≤ K → K ≤ Kmax → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < D * 3 ^ o := by
  set lo := lo_prev + 1
  have he0 := checkEnvFast11_sound hK1000 (by omega) hc0
  have he1 := checkEnvFast11_sound hK1000 (by omega) hc1
  have he2 := checkEnvTail11_sound hK1000 hlo2 hc2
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
  have htop_lt : envNum11 Kmax o' < D * 3 ^ o' := by
    by_cases h0 : o' = lo
    · rw [h0]; exact he0
    · by_cases h1 : o' = lo + 1
      · rw [h1]; exact he1
      · have ho'ge2 : lo_prev + 3 ≤ o' := by dsimp only [lo] at h0 h1; omega
        have ht := envNum11_tail_bound hK1 he2 (o' - (lo_prev + 3)) (by omega)
        rw [show (lo_prev + 3) + (o' - (lo_prev + 3)) = o' by omega] at ht
        rw [mul_assoc 4 D (3 ^ o')] at ht
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ (2 ^ Kmax)) ht)
  have hmono := (envNum11_mono_top hKKmax hoK).2.2
  have hsplit3 : 3 ^ o' = 3 ^ (o' - o) * 3 ^ o := by
    conv_lhs => rw [show o' = (o' - o) + o by dsimp only [o']; omega, pow_add]
  have hmul : 3 ^ (o' - o) * envNum11 K o < 3 ^ (o' - o) * (D * 3 ^ o) := by
    have hlt := lt_of_le_of_lt hmono htop_lt
    dsimp only [o'] at hlt hsplit3 ⊢
    rw [hsplit3] at hlt
    linarith
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem no_diff_ge_of_env11 {K D : ℕ} (hK : K ≤ 1000)
    (henv : ∀ o : ℕ, o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < D * 3 ^ o)
    {off r₁ r₂ : ℕ} (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < D := by
  have hK1 : 1 ≤ K := by
    by_contra h0
    have hz : K = 0 := by omega
    subst hz; simp at hr₁ hr₂; omega
  have ho1_surv : 2 ^ K ≤ 3 ^ compOddCount K (off + r₁) := hs₁ K hK1 le_rfl
  have ho_eq : compOddCount K (off + r₁) = compOddCount K (off + r₂) := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd (surv_deltaO_eq_zero_of_ge_pow_two hK1 hoff hr₂ hr₁ hs₁ hlt)
        (by rw [heq]; exact Nat.lt_irrefl _)
    · exact absurd (surv_deltaO_eq_zero_of_ge_pow_two hK1 hoff hr₁ hr₂ hs₂ hgt)
        (by rw [heq]; exact Nat.lt_irrefl _)
  have hcoll := collision_diff_mul_pow3_le_envNum11 hK hs₁ hs₂ (by omega) heq ho_eq
  rw [show (off + r₂) - (off + r₁) = r₂ - r₁ by omega] at hcoll
  have hlt := henv (compOddCount K (off + r₁)) (compOddCount_le K _) ho1_surv
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hcoll hlt)

private theorem m1000_hi_chk : Nat.ble (fastPow11 2 1000) (fastPow11 3 631) = true := rfl
private theorem m1000_hi : 2 ^ 1000 ≤ 3 ^ 631 :=
  fastPow11_le_of_chk (by decide) (by decide) m1000_hi_chk

private theorem m76_lo_chk : Nat.ble (fastPow11 3 318 + 1) (fastPow11 2 505) = true := rfl
private theorem m76_lo : 3 ^ 318 < 2 ^ 505 :=
  fastPow11_lt_of_chk (by decide) (by decide) m76_lo_chk
private theorem m76_e0 : checkEnvFast11 505 319 76 = true := rfl
private theorem m76_e1 : checkEnvFast11 505 320 76 = true := rfl
private theorem m76_e2 : checkEnvTail11 505 321 76 = true := rfl
private theorem m76_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 505 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 76 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m76_lo m76_e0 m76_e1 m76_e2
private theorem c506 : checkEnvFast11 506 320 76 = false := rfl
private theorem m80_lo_chk : Nat.ble (fastPow11 3 335 + 1) (fastPow11 2 532) = true := rfl
private theorem m80_lo : 3 ^ 335 < 2 ^ 532 :=
  fastPow11_lt_of_chk (by decide) (by decide) m80_lo_chk
private theorem m80_e0 : checkEnvFast11 532 336 80 = true := rfl
private theorem m80_e1 : checkEnvFast11 532 337 80 = true := rfl
private theorem m80_e2 : checkEnvTail11 532 338 80 = true := rfl
private theorem m80_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 532 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 80 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m80_lo m80_e0 m80_e1 m80_e2
private theorem c533 : checkEnvFast11 533 337 80 = false := rfl
private theorem m84_lo_chk : Nat.ble (fastPow11 3 352 + 1) (fastPow11 2 559) = true := rfl
private theorem m84_lo : 3 ^ 352 < 2 ^ 559 :=
  fastPow11_lt_of_chk (by decide) (by decide) m84_lo_chk
private theorem m84_e0 : checkEnvFast11 559 353 84 = true := rfl
private theorem m84_e1 : checkEnvFast11 559 354 84 = true := rfl
private theorem m84_e2 : checkEnvTail11 559 355 84 = true := rfl
private theorem m84_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 559 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 84 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m84_lo m84_e0 m84_e1 m84_e2
private theorem c560 : checkEnvFast11 560 354 84 = false := rfl
private theorem m88_lo_chk : Nat.ble (fastPow11 3 368 + 1) (fastPow11 2 584) = true := rfl
private theorem m88_lo : 3 ^ 368 < 2 ^ 584 :=
  fastPow11_lt_of_chk (by decide) (by decide) m88_lo_chk
private theorem m88_e0 : checkEnvFast11 584 369 88 = true := rfl
private theorem m88_e1 : checkEnvFast11 584 370 88 = true := rfl
private theorem m88_e2 : checkEnvTail11 584 371 88 = true := rfl
private theorem m88_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 584 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 88 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m88_lo m88_e0 m88_e1 m88_e2
private theorem c585 : checkEnvFast11 585 370 88 = false := rfl
private theorem m92_lo_chk : Nat.ble (fastPow11 3 384 + 1) (fastPow11 2 610) = true := rfl
private theorem m92_lo : 3 ^ 384 < 2 ^ 610 :=
  fastPow11_lt_of_chk (by decide) (by decide) m92_lo_chk
private theorem m92_e0 : checkEnvFast11 610 385 92 = true := rfl
private theorem m92_e1 : checkEnvFast11 610 386 92 = true := rfl
private theorem m92_e2 : checkEnvTail11 610 387 92 = true := rfl
private theorem m92_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 610 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 92 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m92_lo m92_e0 m92_e1 m92_e2
private theorem c611 : checkEnvFast11 611 386 92 = false := rfl
private theorem m96_lo_chk : Nat.ble (fastPow11 3 401 + 1) (fastPow11 2 637) = true := rfl
private theorem m96_lo : 3 ^ 401 < 2 ^ 637 :=
  fastPow11_lt_of_chk (by decide) (by decide) m96_lo_chk
private theorem m96_e0 : checkEnvFast11 637 402 96 = true := rfl
private theorem m96_e1 : checkEnvFast11 637 403 96 = true := rfl
private theorem m96_e2 : checkEnvTail11 637 404 96 = true := rfl
private theorem m96_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 637 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 96 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m96_lo m96_e0 m96_e1 m96_e2
private theorem c638 : checkEnvFast11 638 403 96 = false := rfl
private theorem m100_lo_chk : Nat.ble (fastPow11 3 418 + 1) (fastPow11 2 663) = true := rfl
private theorem m100_lo : 3 ^ 418 < 2 ^ 663 :=
  fastPow11_lt_of_chk (by decide) (by decide) m100_lo_chk
private theorem m100_e0 : checkEnvFast11 663 419 100 = true := rfl
private theorem m100_e1 : checkEnvFast11 663 420 100 = true := rfl
private theorem m100_e2 : checkEnvTail11 663 421 100 = true := rfl
private theorem m100_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 663 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 100 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m100_lo m100_e0 m100_e1 m100_e2
private theorem c664 : checkEnvFast11 664 420 100 = false := rfl
private theorem m104_lo_chk : Nat.ble (fastPow11 3 434 + 1) (fastPow11 2 689) = true := rfl
private theorem m104_lo : 3 ^ 434 < 2 ^ 689 :=
  fastPow11_lt_of_chk (by decide) (by decide) m104_lo_chk
private theorem m104_e0 : checkEnvFast11 689 435 104 = true := rfl
private theorem m104_e1 : checkEnvFast11 689 436 104 = true := rfl
private theorem m104_e2 : checkEnvTail11 689 437 104 = true := rfl
private theorem m104_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 689 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 104 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m104_lo m104_e0 m104_e1 m104_e2
private theorem c690 : checkEnvFast11 690 436 104 = false := rfl
private theorem m108_lo_chk : Nat.ble (fastPow11 3 451 + 1) (fastPow11 2 716) = true := rfl
private theorem m108_lo : 3 ^ 451 < 2 ^ 716 :=
  fastPow11_lt_of_chk (by decide) (by decide) m108_lo_chk
private theorem m108_e0 : checkEnvFast11 716 452 108 = true := rfl
private theorem m108_e1 : checkEnvFast11 716 453 108 = true := rfl
private theorem m108_e2 : checkEnvTail11 716 454 108 = true := rfl
private theorem m108_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 716 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 108 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m108_lo m108_e0 m108_e1 m108_e2
private theorem c717 : checkEnvFast11 717 453 108 = false := rfl
private theorem m112_lo_chk : Nat.ble (fastPow11 3 468 + 1) (fastPow11 2 742) = true := rfl
private theorem m112_lo : 3 ^ 468 < 2 ^ 742 :=
  fastPow11_lt_of_chk (by decide) (by decide) m112_lo_chk
private theorem m112_e0 : checkEnvFast11 742 469 112 = true := rfl
private theorem m112_e1 : checkEnvFast11 742 470 112 = true := rfl
private theorem m112_e2 : checkEnvTail11 742 471 112 = true := rfl
private theorem m112_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 742 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 112 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m112_lo m112_e0 m112_e1 m112_e2
private theorem c743 : checkEnvFast11 743 470 112 = false := rfl
private theorem m116_lo_chk : Nat.ble (fastPow11 3 484 + 1) (fastPow11 2 768) = true := rfl
private theorem m116_lo : 3 ^ 484 < 2 ^ 768 :=
  fastPow11_lt_of_chk (by decide) (by decide) m116_lo_chk
private theorem m116_e0 : checkEnvFast11 768 485 116 = true := rfl
private theorem m116_e1 : checkEnvFast11 768 486 116 = true := rfl
private theorem m116_e2 : checkEnvTail11 768 487 116 = true := rfl
private theorem m116_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 768 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 116 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m116_lo m116_e0 m116_e1 m116_e2
private theorem c769 : checkEnvFast11 769 486 116 = false := rfl
private theorem m120_lo_chk : Nat.ble (fastPow11 3 501 + 1) (fastPow11 2 795) = true := rfl
private theorem m120_lo : 3 ^ 501 < 2 ^ 795 :=
  fastPow11_lt_of_chk (by decide) (by decide) m120_lo_chk
private theorem m120_e0 : checkEnvFast11 795 502 120 = true := rfl
private theorem m120_e1 : checkEnvFast11 795 503 120 = true := rfl
private theorem m120_e2 : checkEnvTail11 795 504 120 = true := rfl
private theorem m120_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 795 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 120 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m120_lo m120_e0 m120_e1 m120_e2
private theorem c796 : checkEnvFast11 796 503 120 = false := rfl
private theorem m124_lo_chk : Nat.ble (fastPow11 3 517 + 1) (fastPow11 2 821) = true := rfl
private theorem m124_lo : 3 ^ 517 < 2 ^ 821 :=
  fastPow11_lt_of_chk (by decide) (by decide) m124_lo_chk
private theorem m124_e0 : checkEnvFast11 821 518 124 = true := rfl
private theorem m124_e1 : checkEnvFast11 821 519 124 = true := rfl
private theorem m124_e2 : checkEnvTail11 821 520 124 = true := rfl
private theorem m124_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 821 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 124 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m124_lo m124_e0 m124_e1 m124_e2
private theorem c822 : checkEnvFast11 822 519 124 = false := rfl
private theorem m128_lo_chk : Nat.ble (fastPow11 3 534 + 1) (fastPow11 2 847) = true := rfl
private theorem m128_lo : 3 ^ 534 < 2 ^ 847 :=
  fastPow11_lt_of_chk (by decide) (by decide) m128_lo_chk
private theorem m128_e0 : checkEnvFast11 847 535 128 = true := rfl
private theorem m128_e1 : checkEnvFast11 847 536 128 = true := rfl
private theorem m128_e2 : checkEnvTail11 847 537 128 = true := rfl
private theorem m128_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 847 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 128 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m128_lo m128_e0 m128_e1 m128_e2
private theorem c848 : checkEnvFast11 848 536 128 = false := rfl
private theorem m132_lo_chk : Nat.ble (fastPow11 3 551 + 1) (fastPow11 2 874) = true := rfl
private theorem m132_lo : 3 ^ 551 < 2 ^ 874 :=
  fastPow11_lt_of_chk (by decide) (by decide) m132_lo_chk
private theorem m132_e0 : checkEnvFast11 874 552 132 = true := rfl
private theorem m132_e1 : checkEnvFast11 874 553 132 = true := rfl
private theorem m132_e2 : checkEnvTail11 874 554 132 = true := rfl
private theorem m132_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 874 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 132 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m132_lo m132_e0 m132_e1 m132_e2
private theorem c875 : checkEnvFast11 875 553 132 = false := rfl
private theorem m136_lo_chk : Nat.ble (fastPow11 3 568 + 1) (fastPow11 2 901) = true := rfl
private theorem m136_lo : 3 ^ 568 < 2 ^ 901 :=
  fastPow11_lt_of_chk (by decide) (by decide) m136_lo_chk
private theorem m136_e0 : checkEnvFast11 901 569 136 = true := rfl
private theorem m136_e1 : checkEnvFast11 901 570 136 = true := rfl
private theorem m136_e2 : checkEnvTail11 901 571 136 = true := rfl
private theorem m136_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 901 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 136 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m136_lo m136_e0 m136_e1 m136_e2
private theorem c902 : checkEnvFast11 902 570 136 = false := rfl
private theorem m140_lo_chk : Nat.ble (fastPow11 3 584 + 1) (fastPow11 2 926) = true := rfl
private theorem m140_lo : 3 ^ 584 < 2 ^ 926 :=
  fastPow11_lt_of_chk (by decide) (by decide) m140_lo_chk
private theorem m140_e0 : checkEnvFast11 926 585 140 = true := rfl
private theorem m140_e1 : checkEnvFast11 926 586 140 = true := rfl
private theorem m140_e2 : checkEnvTail11 926 587 140 = true := rfl
private theorem m140_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 926 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 140 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m140_lo m140_e0 m140_e1 m140_e2
private theorem c927 : checkEnvFast11 927 586 140 = false := rfl
private theorem m144_lo_chk : Nat.ble (fastPow11 3 601 + 1) (fastPow11 2 953) = true := rfl
private theorem m144_lo : 3 ^ 601 < 2 ^ 953 :=
  fastPow11_lt_of_chk (by decide) (by decide) m144_lo_chk
private theorem m144_e0 : checkEnvFast11 953 602 144 = true := rfl
private theorem m144_e1 : checkEnvFast11 953 603 144 = true := rfl
private theorem m144_e2 : checkEnvTail11 953 604 144 = true := rfl
private theorem m144_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 953 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 144 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m144_lo m144_e0 m144_e1 m144_e2
private theorem c954 : checkEnvFast11 954 603 144 = false := rfl
private theorem m148_lo_chk : Nat.ble (fastPow11 3 618 + 1) (fastPow11 2 980) = true := rfl
private theorem m148_lo : 3 ^ 618 < 2 ^ 980 :=
  fastPow11_lt_of_chk (by decide) (by decide) m148_lo_chk
private theorem m148_e0 : checkEnvFast11 980 619 148 = true := rfl
private theorem m148_e1 : checkEnvFast11 980 620 148 = true := rfl
private theorem m148_e2 : checkEnvTail11 980 621 148 = true := rfl
private theorem m148_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 980 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 148 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m148_lo m148_e0 m148_e1 m148_e2
private theorem c981 : checkEnvFast11 981 620 148 = false := rfl
private theorem m151_lo_chk : Nat.ble (fastPow11 3 630 + 1) (fastPow11 2 1000) = true := rfl
private theorem m151_lo : 3 ^ 630 < 2 ^ 1000 :=
  fastPow11_lt_of_chk (by decide) (by decide) m151_lo_chk
private theorem m151_e0 : checkEnvFast11 1000 631 151 = true := rfl
private theorem m151_e1 : checkEnvFast11 1000 632 151 = true := rfl
private theorem m151_e2 : checkEnvTail11 1000 633 151 = true := rfl
private theorem m151_all : ∀ K o : ℕ, 2 ≤ K → K ≤ 1000 → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum11 K o < 151 * 3 ^ o :=
  checkEnvTailBlock11_sound (by decide) (by decide) (by decide) m151_lo m151_e0 m151_e1 m151_e2

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 505`)**: `d ≥ 76` impossible (`r₂ - r₁ < 76`). -/
theorem surv_no_diff_ge_76_le_505 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 505) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 76 :=
  no_diff_ge_of_env11 (by omega) (m76_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 532`)**: `d ≥ 80` impossible (`r₂ - r₁ < 80`). -/
theorem surv_no_diff_ge_80_le_532 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 532) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 80 :=
  no_diff_ge_of_env11 (by omega) (m80_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 559`)**: `d ≥ 84` impossible (`r₂ - r₁ < 84`). -/
theorem surv_no_diff_ge_84_le_559 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 559) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 84 :=
  no_diff_ge_of_env11 (by omega) (m84_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 584`)**: `d ≥ 88` impossible (`r₂ - r₁ < 88`). -/
theorem surv_no_diff_ge_88_le_584 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 584) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 88 :=
  no_diff_ge_of_env11 (by omega) (m88_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 610`)**: `d ≥ 92` impossible (`r₂ - r₁ < 92`). -/
theorem surv_no_diff_ge_92_le_610 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 610) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 92 :=
  no_diff_ge_of_env11 (by omega) (m92_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 637`)**: `d ≥ 96` impossible (`r₂ - r₁ < 96`). -/
theorem surv_no_diff_ge_96_le_637 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 637) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 96 :=
  no_diff_ge_of_env11 (by omega) (m96_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 663`)**: `d ≥ 100` impossible (`r₂ - r₁ < 100`). -/
theorem surv_no_diff_ge_100_le_663 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 663) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 100 :=
  no_diff_ge_of_env11 (by omega) (m100_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 689`)**: `d ≥ 104` impossible (`r₂ - r₁ < 104`). -/
theorem surv_no_diff_ge_104_le_689 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 689) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 104 :=
  no_diff_ge_of_env11 (by omega) (m104_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 716`)**: `d ≥ 108` impossible (`r₂ - r₁ < 108`). -/
theorem surv_no_diff_ge_108_le_716 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 716) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 108 :=
  no_diff_ge_of_env11 (by omega) (m108_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 742`)**: `d ≥ 112` impossible (`r₂ - r₁ < 112`). -/
theorem surv_no_diff_ge_112_le_742 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 742) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 112 :=
  no_diff_ge_of_env11 (by omega) (m112_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 768`)**: `d ≥ 116` impossible (`r₂ - r₁ < 116`). -/
theorem surv_no_diff_ge_116_le_768 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 768) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 116 :=
  no_diff_ge_of_env11 (by omega) (m116_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 795`)**: `d ≥ 120` impossible (`r₂ - r₁ < 120`). -/
theorem surv_no_diff_ge_120_le_795 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 795) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 120 :=
  no_diff_ge_of_env11 (by omega) (m120_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 821`)**: `d ≥ 124` impossible (`r₂ - r₁ < 124`). -/
theorem surv_no_diff_ge_124_le_821 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 821) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 124 :=
  no_diff_ge_of_env11 (by omega) (m124_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 847`)**: `d ≥ 128` impossible (`r₂ - r₁ < 128`). -/
theorem surv_no_diff_ge_128_le_847 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 847) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 128 :=
  no_diff_ge_of_env11 (by omega) (m128_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 874`)**: `d ≥ 132` impossible (`r₂ - r₁ < 132`). -/
theorem surv_no_diff_ge_132_le_874 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 874) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 132 :=
  no_diff_ge_of_env11 (by omega) (m132_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 901`)**: `d ≥ 136` impossible (`r₂ - r₁ < 136`). -/
theorem surv_no_diff_ge_136_le_901 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 901) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 136 :=
  no_diff_ge_of_env11 (by omega) (m136_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 926`)**: `d ≥ 140` impossible (`r₂ - r₁ < 140`). -/
theorem surv_no_diff_ge_140_le_926 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 926) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 140 :=
  no_diff_ge_of_env11 (by omega) (m140_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 953`)**: `d ≥ 144` impossible (`r₂ - r₁ < 144`). -/
theorem surv_no_diff_ge_144_le_953 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 953) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 144 :=
  no_diff_ge_of_env11 (by omega) (m144_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 980`)**: `d ≥ 148` impossible (`r₂ - r₁ < 148`). -/
theorem surv_no_diff_ge_148_le_980 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 980) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 148 :=
  no_diff_ge_of_env11 (by omega) (m148_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq

/-- **Millennium `4ℤ` Crossing Ladder (`2 ≤ K ≤ 1000`)**: `d ≥ 151` impossible (`r₂ - r₁ < 151`). -/
theorem surv_no_diff_ge_151_le_1000 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKmax : K ≤ 1000) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) : r₂ - r₁ < 151 :=
  no_diff_ge_of_env11 (by omega) (m151_all K · hK2 hKmax) hoff hr₁ hr₂ hrlt hs₁ hs₂ heq


/-- **Exact Full-Millennium Analytic Crossing Thresholds (`506..1,000`)**:
Exact crossing `K` thresholds for `d ∈ {76, 80, ..., 148}` and `K = 1,000` (`o = 631`,
`3^630 < 2^1000 ≤ 3^631`, `envNum10 1000 631 < 151 * 3^631`). -/
theorem millennium_crossing_thresholds :
    76 * 3 ^ 320 ≤ envNum10 506 320 ∧
    80 * 3 ^ 337 ≤ envNum10 533 337 ∧
    84 * 3 ^ 354 ≤ envNum10 560 354 ∧
    88 * 3 ^ 370 ≤ envNum10 585 370 ∧
    92 * 3 ^ 386 ≤ envNum10 611 386 ∧
    96 * 3 ^ 403 ≤ envNum10 638 403 ∧
    100 * 3 ^ 420 ≤ envNum10 664 420 ∧
    104 * 3 ^ 436 ≤ envNum10 690 436 ∧
    108 * 3 ^ 453 ≤ envNum10 717 453 ∧
    112 * 3 ^ 470 ≤ envNum10 743 470 ∧
    116 * 3 ^ 486 ≤ envNum10 769 486 ∧
    120 * 3 ^ 503 ≤ envNum10 796 503 ∧
    124 * 3 ^ 519 ≤ envNum10 822 519 ∧
    128 * 3 ^ 536 ≤ envNum10 848 536 ∧
    132 * 3 ^ 553 ≤ envNum10 875 553 ∧
    136 * 3 ^ 570 ≤ envNum10 902 570 ∧
    140 * 3 ^ 586 ≤ envNum10 927 586 ∧
    144 * 3 ^ 603 ≤ envNum10 954 603 ∧
    148 * 3 ^ 620 ≤ envNum10 981 620 ∧
    (3 ^ 630 < 2 ^ 1000 ∧ 2 ^ 1000 ≤ 3 ^ 631 ∧ envNum10 1000 631 < 151 * 3 ^ 631) :=
  ⟨
   by rw [← envNum11_eq_envNum10 (K := 506) (o := 320) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c506,
   by rw [← envNum11_eq_envNum10 (K := 533) (o := 337) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c533,
   by rw [← envNum11_eq_envNum10 (K := 560) (o := 354) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c560,
   by rw [← envNum11_eq_envNum10 (K := 585) (o := 370) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c585,
   by rw [← envNum11_eq_envNum10 (K := 611) (o := 386) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c611,
   by rw [← envNum11_eq_envNum10 (K := 638) (o := 403) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c638,
   by rw [← envNum11_eq_envNum10 (K := 664) (o := 420) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c664,
   by rw [← envNum11_eq_envNum10 (K := 690) (o := 436) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c690,
   by rw [← envNum11_eq_envNum10 (K := 717) (o := 453) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c717,
   by rw [← envNum11_eq_envNum10 (K := 743) (o := 470) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c743,
   by rw [← envNum11_eq_envNum10 (K := 769) (o := 486) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c769,
   by rw [← envNum11_eq_envNum10 (K := 796) (o := 503) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c796,
   by rw [← envNum11_eq_envNum10 (K := 822) (o := 519) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c822,
   by rw [← envNum11_eq_envNum10 (K := 848) (o := 536) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c848,
   by rw [← envNum11_eq_envNum10 (K := 875) (o := 553) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c875,
   by rw [← envNum11_eq_envNum10 (K := 902) (o := 570) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c902,
   by rw [← envNum11_eq_envNum10 (K := 927) (o := 586) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c927,
   by rw [← envNum11_eq_envNum10 (K := 954) (o := 603) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c954,
   by rw [← envNum11_eq_envNum10 (K := 981) (o := 620) (by omega)]; exact checkEnvFast11_false_ge (by decide) (by decide) c981,
   ⟨m151_lo, m1000_hi, by rw [← envNum11_eq_envNum10 (K := 1000) (o := 631) (by omega)]; exact checkEnvFast11_sound (by decide) (by decide) m151_e0⟩
  ⟩

private def chunksLen4 : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (k, _, _) :: rest => k + chunksLen4 rest

private def chunksLast4 (cur o : ℕ) : List (ℕ × ℕ × ℕ) → ℕ × ℕ
  | [] => (cur, o)
  | (_, mid, oNext) :: rest => chunksLast4 mid oNext rest

private def trajCheckLoop11 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o, _ => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o, p3o =>
      let odd := cur % 2 == 1
      let cur' := if odd then (3 * cur + 1) / 2 else cur / 2
      let o' := if odd then o + 1 else o
      let p2' := 2 * p2t
      let p3' := if odd then 3 * p3o else p3o
      let survHere := Nat.ble p2' p3'
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop11 rem (t + 1) r0 p2' cur' o' p3'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private def trajCheckChunks11 (r0 t cur o : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (k, mid, oNext) :: rest =>
      let res := trajCheckLoop11 k t r0 (fastPow11 2 t) cur o (fastPow11 3 o)
      res.1 && res.2.1 && (res.2.2.1 == mid) && (res.2.2.2 == oNext) &&
        trajCheckChunks11 r0 (t + k) mid oNext rest

private theorem trajCheckLoop11_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop11 rem t r₀ (2 ^ t) cur o (3 ^ o)
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop11, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
      exact ⟨fun _ h1 h0 => by omega, fun _ h1 h0 => by omega⟩
  | succ rem ih =>
      have hpow : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
      have hpow3 : 3 * 3 ^ o = 3 ^ (o + 1) := by rw [pow_succ']
      have ih_spec := ih (t + 1) (_root_.compStep cur)
      by_cases hodd : cur % 2 = 1
      · have hbo : (cur % 2 == 1) = true := beq_iff_eq.mpr hodd
        have hstep : (3 * cur + 1) / 2 = _root_.compStep cur := (compStep_odd hodd).symm
        have ih' := ih_spec (o + 1)
        dsimp only at ih'
        simp only [trajCheckLoop11, hbo, ↓reduceIte, hstep, hpow, hpow3]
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
        simp only [trajCheckLoop11, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow]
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

private theorem trajCheckChunks11_aux (r₀ : ℕ) :
    ∀ (chunks : List (ℕ × ℕ × ℕ)) (t cur o : ℕ),
      t + chunksLen4 chunks < 2048 →
      compIter t r₀ = cur →
      compOddCount t r₀ = o →
      IsCoeffSurv t r₀ →
      (∀ j ≤ t, r₀ ≤ compIter j r₀) →
      trajCheckChunks11 r₀ t cur o chunks = true →
      let K := t + chunksLen4 chunks
      IsCoeffSurv K r₀ ∧ (∀ j ≤ K, r₀ ≤ compIter j r₀) ∧
        compIter K r₀ = (chunksLast4 cur o chunks).1 ∧
        compOddCount K r₀ = (chunksLast4 cur o chunks).2 := by
  intro chunks
  induction chunks with
  | nil =>
      intro t cur o _ hcur ho hsurv hnd _
      simpa [chunksLen4, chunksLast4] using ⟨hsurv, hnd, hcur, ho⟩
  | cons hd rest ih =>
      rcases hd with ⟨k, mid, oNext⟩
      intro t cur o hlt hcur ho hsurv hnd hchk
      dsimp only [chunksLen4] at hlt
      dsimp only [trajCheckChunks11] at hchk
      have ho_lt : o < 2048 := by
        have := compOddCount_le t r₀
        omega
      rw [fastPow11_eq 2 t (by omega), fastPow11_eq 3 o ho_lt] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨hs, hnd_k⟩, hmid⟩, hoNext⟩, hrest⟩
      have s := trajCheckLoop11_sound k t r₀ cur o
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
      simpa [chunksLen4, chunksLast4, Nat.add_assoc] using hsub

private theorem witness_chunks11_of_checks {a b K target oEnd : ℕ}
    (ca cb : List (ℕ × ℕ × ℕ))
    (hK : chunksLen4 ca = K) (hKb : chunksLen4 cb = K) (hK2048 : K < 2048)
    (hla : chunksLast4 a 0 ca = (target, oEnd))
    (hlb : chunksLast4 b 0 cb = (target, oEnd))
    (ha : trajCheckChunks11 a 0 a 0 ca = true)
    (hb : trajCheckChunks11 b 0 b 0 cb = true) :
    IsCoeffSurv K a ∧ IsCoeffSurv K b ∧
      (∀ t ≤ K, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount K a = oEnd ∧ compOddCount K b = oEnd ∧
      compIter K a = target ∧ compIter K b = target ∧
      (∀ q : ℕ, compIter K (2 ^ K * q + a) = compIter K (2 ^ K * q + b)) := by
  have hsa0 : IsCoeffSurv 0 a := fun _ h1 h0 => by omega
  have hsb0 : IsCoeffSurv 0 b := fun _ h1 h0 => by omega
  have sa := trajCheckChunks11_aux a ca 0 a 0 (by omega) (compIter_zero a) (by simp [compOddCount]) hsa0
    (fun j hj => by rw [Nat.le_zero.mp hj, compIter_zero]) ha
  have sb := trajCheckChunks11_aux b cb 0 b 0 (by omega) (compIter_zero b) (by simp [compOddCount]) hsb0
    (fun j hj => by rw [Nat.le_zero.mp hj, compIter_zero]) hb
  rw [Nat.zero_add, hK, hla] at sa
  rw [Nat.zero_add, hKb, hlb] at sb
  refine ⟨sa.1, sb.1, fun t ht => ⟨sa.2.1 t ht, sb.2.1 t ht⟩,
    sa.2.2.2, sb.2.2.2, sa.2.2.1, sb.2.2.1, fun q => ?_⟩
  rw [compIter_add_two_pow_mul, compIter_add_two_pow_mul, sa.2.2.2, sb.2.2.2, sa.2.2.1, sb.2.2.1]

/-- Base residue `r₁` of the certified `d = +52` `S_{363}` collision witness. -/
def w52R1 : ℕ := 6516776564636337523036790092365483026900767617998323937773919039751797807919651789988149800958306041248636571
/-- Common compressed step-`363` target of the `d = +52` `S_{363}` witness pair. -/
def w52End : ℕ := 18968500067593505242862865049876400556799894217157181787973707276325723471669962463425368566993163104582238562
private def w52AChunks : List (ℕ × ℕ × ℕ) := [(55, 9049550014731047584206282588400621354812961632837349964359891690679568111293572269593645601266609801257668601, 35), (55, 12566696841122822759966784801448690643614591024329651788187232687317457582025815952018567491968958040224260769, 70), (55, 17450798021958859392624080390761222464428457166791569549437895788145291994407823881491599482422458296450129906, 105), (55, 8077708763442877109580799289300919413653969171454731948505757518855938491546475330680390127473402208201016503, 139), (55, 11217145276375891145549358203895945214406721640937461112620807577570600714245832195999043431897890026001873721, 174), (55, 15576737393747428786530726251630673399480569352042293149873837746680573029664277826003645344016978809807124694, 209), (33, w52End, 230)]
private def w52BChunks : List (ℕ × ℕ × ℕ) := [(55, 2199040653579644562962126668981350989219549676779476041339453680835135051044338061511255881107786181705613485671, 40), (55, 27483365991535613376047358360768286437585110570208948460765477887163279731890459487064607104936111233970458462203, 77), (55, 12721631758008008497222954604864931176568345274591054201540226029557917863923303609607376022685972098112144759766, 111), (55, 52997847196948716715959624137103332272983691733914496314146275081213812443036424644594039626352991888006869451871, 147), (55, 220787070474906665417848017527283889655167502058572047079715355549322133858500715113849171870046169381794880901846, 183), (55, 11355441560041875585380899437438760908221335057638831706258027717330137738625258535156657455788377552349393910763, 215), (33, w52End, 230)]
private theorem w52_a_chk : trajCheckChunks11 w52R1 0 w52R1 0 w52AChunks = true := rfl
private theorem w52_b_chk : trajCheckChunks11 (w52R1 + 52) 0 (w52R1 + 52) 0 w52BChunks = true := rfl
private theorem w52_lt_chk : Nat.ble (w52R1 + 52 + 1) (fastPow11 2 363) = true := rfl
private theorem p363_mino_lo_chk : Nat.ble (fastPow11 3 229 + 1) (fastPow11 2 363) = true := rfl
/-- Base residue `r₁` of the certified `d = +56` `S_{387}` collision witness. -/
def w56R1 : ℕ := 287243577773646403195829029477072055851468484539885404939537224572651180893474338611294279776223191273545943307044679
/-- Common compressed step-`387` target of the `d = +56` `S_{387}` witness pair. -/
def w56End : ℕ := 715071405719687058535892134748513317314525688730549856665777967900102499315696624386337452530605698659162588213745647
private def w56AChunks : List (ℕ × ℕ × ℕ) := [(55, 1196646116845019858732327167498093559513929380404736714898358593243041898084910892882739980153407692259460382690471916, 36), (55, 553909271806119707726212553758201099114097585416780632144398186613868589638668423918830872014429064322420899919651489, 70), (55, 769188510472195303865341002156870055282980345694027870471478065457781207256368213923277492546781611086283783714611186, 105), (55, 1068136958085664993640707926525514556666524646205561842138714780808101023852576350602306173253032734517586047013279042, 140), (55, 494424338418724387550605959906803195748982409867114240848570591952588210123582076461572934611833058936128726216293177, 174), (55, 686584499965933810912647726243658796648935578024405109902448167038770811914934003405133378343841457812418928559995094, 209), (55, 317809513653194248238174282110450363250900306102466602962567985733378888584754055282816645569158088292961150317220287, 243), (2, w56End, 245)]
private def w56BChunks : List (ℕ × ℕ × ℕ) := [(55, 96928335464446608557318500567345578320628279812783673906767046052686393744877782323501938392426023073016290997928241983, 40), (55, 32707788590879562621525125086868016701588348321275479547494568521362326349573731763983044161580021819174631719355505505764, 80), (55, 15139937451624220165981506945453673298134902144295550574490102762405507502427095554651870885798302451011323714854693733479, 114), (55, 7008046582000048023276684705933901006289068203754691246272107676881950817496753436301730802713147771169882054454124404143, 148), (55, 9731754253095752120158577108845607301927220773414409602622414961402793739862466010993140071964710099039821718115299169974, 183), (55, 4504680904276491733397881731884645364813666327418121926069962423941375296973881996341080095313943804707280590282127947044, 217), (55, 2860285622878748234143568538994053269258102754922199426663111871600409997262786497545349810122422794636650352854982588, 245), (2, w56End, 245)]
private theorem w56_a_chk : trajCheckChunks11 w56R1 0 w56R1 0 w56AChunks = true := rfl
private theorem w56_b_chk : trajCheckChunks11 (w56R1 + 56) 0 (w56R1 + 56) 0 w56BChunks = true := rfl
private theorem w56_lt_chk : Nat.ble (w56R1 + 56 + 1) (fastPow11 2 387) = true := rfl
private theorem p387_mino_lo_chk : Nat.ble (fastPow11 3 244 + 1) (fastPow11 2 387) = true := rfl
/-- Base residue `r₁` of the certified `d = +60` `S_{421}` collision witness. -/
def w60R1 : ℕ := 600008251280649069099732140939398609995851876178863193951557233704417692612529949460991414254543776057707748671774310483712031
/-- Common compressed step-`421` target of the `d = +60` `S_{421}` witness pair. -/
def w60End : ℕ := 909458327008116546924235875910716493031925061146014980328476946235123080338097541433955044313503262446529099355151921145326043
private def w60AChunks : List (ℕ × ℕ × ℕ) := [(55, 833204058073848191752152922641475029109316977120986671804769833972371362784898771296544706450948501092373529111824416586027001, 35), (55, 1157032425652440764378093372487561272975409193123671103828441409439270508563085671157140899243674810773789464712935433275663009, 70), (55, 1606718091491241440002754467200620360324195171294691378858837468846148117049325041906242801168105467464077293188083370109411314, 105), (55, 743725346639715563055494058225799382996570977849030582864997853608541324351422540467744572471865035562953801440694953154231403, 139), (55, 1032777425293677203311142436736609309554387039525566050611301765354920082399311400001259424620121196332340410661226903143267129, 174), (55, 1434170846825994264184922608190149520295808642089595396886261274893575055419245185665091850730773043402385939845878582975084758, 209), (55, 663855853646527149995496504090264044128088769754400487233403850070706974613878926069306879451794661400958589994599939268650875, 243), (36, w60End, 266)]
private def w60BChunks : List (ℕ × ℕ × ℕ) := [(55, 5466651825022517986085875325450717665986228686890793553711094880692728511231720838476629819024673115667062724502679997220923651377, 43), (55, 204964823107052924087286106656054016823774812334278965029896910357938452780424937388474038878319261704144482305502373198483890843944, 81), (55, 3513892466091345029286024019767756728029014839621490045564277544366525931986873866648953006154646657343937040202338330429282766458, 112), (55, 395246141943557078545774817797577049899080677039066661988357324319576809954644346328718643339020426364611731191444366599237910763953, 151), (55, 2258684229117272043641468509142964559995444455442412952686916960831210220207294031802754361644205056378828478116103237174325292191, 181), (55, 3136531642008449455772425744111857000886933500249945132990253408192248646201889221049555877548200645921018050442936460966510435851, 216), (55, 483950917308318292346716951481802488169376713150957955193151406701545384493517737104524715120358308161298812106063355726846492239, 249), (36, w60End, 266)]
private theorem w60_a_chk : trajCheckChunks11 w60R1 0 w60R1 0 w60AChunks = true := rfl
private theorem w60_b_chk : trajCheckChunks11 (w60R1 + 60) 0 (w60R1 + 60) 0 w60BChunks = true := rfl
private theorem w60_lt_chk : Nat.ble (w60R1 + 60 + 1) (fastPow11 2 421) = true := rfl
private theorem p421_mino_lo_chk : Nat.ble (fastPow11 3 265 + 1) (fastPow11 2 421) = true := rfl
/-- Base residue `r₁` of the certified `d = +64` `S_{443}` collision witness. -/
def w64R1 : ℕ := 19673211845686714203568563054611016009783357335987811106726659757108256744027097871087116984953038194670345973135595873190072069946023
/-- Common compressed step-`443` target of the `d = +64` `S_{443}` witness pair. -/
def w64End : ℕ := 34004665799492179668860438043904246728918661289978916188633120771035723056812828620422890089465183658471473137099148233178700325389099
private def w64AChunks : List (ℕ × ℕ × ℕ) := [(55, 27319290876727522933417425882122581187924971933484336055663847394457284861811580492401029852969368724958719861569555158464152251256825, 35), (55, 37937051654881712398781452467979754740295233062023570068728191128892251479263461496115490442498864224379490063321024943297718053200545, 70), (55, 52681451167943423359137001578531598048950792197142856221094671418709705757910626614417236279535234618188201400525174699499418459807730, 105), (55, 24385441813876253473346955217401717815894526446608257043787861508248391437037037491023688554141728040129206887508975346207545675062379, 139), (55, 33862949440909922835875659438462084822821787095587208493036256290991729190700877488351806236019012056791847382985787327609570327608121, 174), (55, 47023931474766459351775550572060943811568583975463013725027979689352250670038370708467122691631438848358062965927692376689675270830294, 209), (55, 21766662068249675065491683367815340661050787629939570672020855611025403770552484438824469004681740722526384081319255002078436672907131, 243), (55, 30226369599548604150098167150137108203483254479981258834340551796476198272722514329264791190635718807530198344088131762825511400345865, 278), (3, w64End, 280)]
private def w64BChunks : List (ℕ × ℕ × ℕ) := [(55, 19915763049134364218461303468067361685997304539510080984578944750559360664260642178960350762814669800494906779084205710520366991166284278, 41), (55, 746714987723036745145215328927245512553231072359809929662776985989986185866342712628041198379705144528461502916347733958928984441148213886, 79), (55, 38404777901430755628810874150749534977685127511717142185178015464239375497516846801910165247781186036659198820982852355935076057199916271, 111), (55, 1439935953667578891347664358632354035310755892145770970178629434200559265965600026807457785433514899041589537500517485218209364566760863145, 149), (55, 17996159713826610301820596327635728820325233355865961668747681079540935552835265033287172257876179786473516165061349803172157664474410334341, 186), (55, 8330148388960453974788983457188880013387939945501346492347531518029683149445287255892825383454434497670085780225192921453445905201781197860, 220), (55, 142811069829786118104690934576236450077154217640033523179128833663937674138594850403127341139716900880495605957535632068636623010943749823, 251), (55, 90679108798645812450294501450411324610449763439943776503021655389428594818167542987794373571907156422590595032264395288476534201037597, 279), (3, w64End, 280)]
private theorem w64_a_chk : trajCheckChunks11 w64R1 0 w64R1 0 w64AChunks = true := rfl
private theorem w64_b_chk : trajCheckChunks11 (w64R1 + 64) 0 (w64R1 + 64) 0 w64BChunks = true := rfl
private theorem w64_lt_chk : Nat.ble (w64R1 + 64 + 1) (fastPow11 2 443) = true := rfl
private theorem p443_mino_lo_chk : Nat.ble (fastPow11 3 279 + 1) (fastPow11 2 443) = true := rfl
/-- Base residue `r₁` of the certified `d = +68` `S_{468}` collision witness. -/
def w68R1 : ℕ := 680014289904155931377560372065574844207629341109927396507493057552962864961603593805682916669159315184555579979610221235273453462221929093531
/-- Common compressed step-`468` target of the `d = +68` `S_{468}` witness pair. -/
def w68End : ℕ := 1507896264708028361790833678064256781748825556893323870154946800993968092206726492481094645228739624210607428187207002334063006563986981089817
private def w68AChunks : List (ℕ × ℕ × ℕ) := [(55, 944304790287510093628681713093412752273028451138404527053875314503519551976663928514467931051687923232270226013357927990738351095518005125737, 35), (55, 1311312938858417202606031144676352487616560786434915741562477610398485552242231100378549590975438057576384895963082319201342639072055513801377, 70), (55, 1820960394677183114921225682515203416641608453588733271264968379147189499533056575705874748343871584840383930259624828723512855037805462265842, 105), (55, 842894847528306318150560895475255673604702587884992917284041657478039240481355130124804030069494558647796935044043603274616260331440277494891, 139), (55, 1170489582420134990410512496615959597783455303064361285551416194011322320312734185265198952105740252892006127170675324868211453375061433483577, 174), (55, 1625405430548740825650972913157595789987545530229461177165503586343190950980392951903812676538718711595574238532865130841685201521854983321814, 209), (55, 752375431425537113879653507216569324072282998827849427619792044610412901667279292181680958791303828023752846929797768868808557533573392869243, 243), (55, 1044789403013727289364542139616513587410805384196170730765682181513526193708775872915805473755248255159378122158170537640143414045752336157177, 278), (28, w68End, 296)]
private def w68BChunks : List (ℕ × ℕ × ℕ) := [(55, 18586751187229061172893342158817643202990019003757216306001427815372775341556676104950272286890373392980774858620924096641702964613080894891574108, 44), (55, 232295153179952032190050599185981814123810893634586018870568221249260520123054512738758924392525925585483855165172143599560244483697418103390895657, 81), (55, 967733013107636871776851097941562218943433038183649998414326060382361534821347119649705782134615458919158476281105278601652395194146372672086030366, 117), (55, 49772097851698959780472470316918372270684083112020946772705375832420739111183539078739553171573584193593761217415730729762815556311216945798541473, 149), (55, 69116239352326551048750352412675798289515252190647469550525574840174571692146640905724732922891856193020069803301207258143018110344002585774668897, 184), (55, 2591421262248760119374336087824157592680313552392025232362037174289435226539913032258142337897239632427190706700433133998908075545928402574663409327, 222), (55, 44427016850246541037479659947631202017144238797785680851521100442200271430551174924036078935667699740974581858357628453934276513799975275536758394, 253), (55, 2284954424391021581840253659341315215667431375237025388184546930970081785641092834066866571102727934033559953159918965818993646518060359175760227, 285), (28, w68End, 296)]
private theorem w68_a_chk : trajCheckChunks11 w68R1 0 w68R1 0 w68AChunks = true := rfl
private theorem w68_b_chk : trajCheckChunks11 (w68R1 + 68) 0 (w68R1 + 68) 0 w68BChunks = true := rfl
private theorem w68_lt_chk : Nat.ble (w68R1 + 68 + 1) (fastPow11 2 468) = true := rfl
private theorem p468_mino_lo_chk : Nat.ble (fastPow11 3 295 + 1) (fastPow11 2 468) = true := rfl
/-- Base residue `r₁` of the certified `d = +72` `S_{497}` collision witness. -/
def w72R1 : ℕ := 177977514801002732889861159958962486463779983344508758131298531895919067848005749050178037486715027478220351201976548178486947773121128007445237016039
/-- Common compressed step-`497` target of the `d = +72` `S_{497}` witness pair. -/
def w72End : ℕ := 284794288372197043834103369085189858201432779655455793618470594271967802669794989910866673710072353369923750244890453463050615967928356883076674115325
private def w72AChunks : List (ℕ × ℕ × ℕ) := [(55, 741447741401467749232892734168144480264732495203771475609629730906011053633427738118331592821315984704274204601791915212001303489437828921228351074284, 36), (55, 343204872970117276198103033225602387145685960362598993051170397504613871288087140498529032666768203949136869142819946200877447818587570514654956724897, 70), (55, 476592934012278979916028857097651117706102738771164035394701605662961584580895716951315844486683258747591879421726127432726163803507100846584589361138, 105), (55, 220607614323519599668621976587781244742487598107418650297580406378563326749645247988342637657082238676305577932211500393907077524597573640484311637099, 139), (55, 306347719558894409896956631133885145325007190071764198723593364233155932286980515864146136677172580961365540572892881810703859968780176443907396565817, 174), (55, 425411088219766483782734081058318274724021180017351365871446606000073857991032199457691395899623093372808391394473493760245405385851269295925933324502, 209), (55, 196916317010518425097380508074716469652567020585617129516312851146221930272207376998526512774858371053970489265138087323702647277513184716506935568251, 243), (55, 273448696886965263057299787413799629381172702758500031694635614767833422195414141574373998557797184506994383012577286869023555178931501187116813879801, 278), (55, 379725717829596058445471158780253144268577039540607724824627459029290403559726653214488898280096471159898333659853937950734154623904475844102232153766, 313), (2, w72End, 314)]
private def w72BChunks : List (ℕ × ℕ × ℕ) := [(55, 180171801160556663063592934402859108704329996334516468573140024610160686032922940362754577055579784283138631718235435396516316747933392427858489311117476, 41), (55, 6755301514670818347407262002979531786188536757817035980226186934083314828563419186432546949979998558330860995338125001071870805413259150439953513218329547, 79), (55, 1042308746684854129076355110472562994423246689692535745408212411584896985478418932972527751892376286880983440295315040695372120238270029551480496933097695, 112), (55, 1447406557576612093425828788392432746755461131182773764602425046249753986804422472051516045668116567955240896813239654084424335638884680655217568651342567, 147), (55, 18089526492233156010005392111824783946296349566547604170429464564603624645613912481261965224650363733187673805288751778040252227296500638836287859818277220, 184), (55, 25120099348288991100886664752412635804178726658844580803343050637698361240512460345777219236476844040570962703452265333048730942629131600655130436882044041, 219), (55, 313948213285160767056530983775206186045889609961122858781836453777997986537376481918421785426750522713879392356662750796187575715426653196775487036010252261, 256), (55, 5382290700826137272756831715665818105109622308395556123845512805475265249072336548608403413613121982651170440836558737442990636586908737866020247596377983, 287), (55, 1139177153488788175336413476340759432805731118621823174473882377087871210679179959643466694840289413479695000979561813852202463871713427532306696461300, 314), (2, w72End, 314)]
private theorem w72_a_chk : trajCheckChunks11 w72R1 0 w72R1 0 w72AChunks = true := rfl
private theorem w72_b_chk : trajCheckChunks11 (w72R1 + 72) 0 (w72R1 + 72) 0 w72BChunks = true := rfl
private theorem w72_lt_chk : Nat.ble (w72R1 + 72 + 1) (fastPow11 2 497) = true := rfl
private theorem p497_mino_lo_chk : Nat.ble (fastPow11 3 313 + 1) (fastPow11 2 497) = true := rfl

/-- **First Certified Explicit `d = +52` `S_{363}` Witness (`o = 230 == MIN_O[363]`)**.-/
theorem witness_d52_s363 :
    w52R1 < 2 ^ 363 ∧ w52R1 + 52 < 2 ^ 363 ∧
    IsCoeffSurv 363 w52R1 ∧ IsCoeffSurv 363 (w52R1 + 52) ∧
    (∀ t ≤ 363, w52R1 ≤ compIter t w52R1 ∧ w52R1 + 52 ≤ compIter t (w52R1 + 52)) ∧
    compOddCount 363 w52R1 = 230 ∧ compOddCount 363 (w52R1 + 52) = 230 ∧
    3 ^ 229 < 2 ^ 363 ∧
    compIter 363 w52R1 = w52End ∧ compIter 363 (w52R1 + 52) = w52End ∧
    ∀ q : ℕ, compIter 363 (2 ^ 363 * q + w52R1) = compIter 363 (2 ^ 363 * q + (w52R1 + 52)) := by
  have h := witness_chunks11_of_checks (a := w52R1) (b := w52R1 + 52) (K := 363)
    (target := w52End) (oEnd := 230) w52AChunks w52BChunks rfl rfl (by decide) rfl rfl
    w52_a_chk w52_b_chk
  have hlt : w52R1 + 52 < 2 ^ 363 := lt_pow2_of_fastPow11_chk (by decide) w52_lt_chk
  have hmino : 3 ^ 229 < 2 ^ 363 := fastPow11_lt_of_chk (by decide) (by decide) p363_mino_lo_chk
  exact ⟨by omega, hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hmino,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **First Certified Explicit `d = +56` `S_{387}` Witness (`o = 245 == MIN_O[387]`)**.-/
theorem witness_d56_s387 :
    w56R1 < 2 ^ 387 ∧ w56R1 + 56 < 2 ^ 387 ∧
    IsCoeffSurv 387 w56R1 ∧ IsCoeffSurv 387 (w56R1 + 56) ∧
    (∀ t ≤ 387, w56R1 ≤ compIter t w56R1 ∧ w56R1 + 56 ≤ compIter t (w56R1 + 56)) ∧
    compOddCount 387 w56R1 = 245 ∧ compOddCount 387 (w56R1 + 56) = 245 ∧
    3 ^ 244 < 2 ^ 387 ∧
    compIter 387 w56R1 = w56End ∧ compIter 387 (w56R1 + 56) = w56End ∧
    ∀ q : ℕ, compIter 387 (2 ^ 387 * q + w56R1) = compIter 387 (2 ^ 387 * q + (w56R1 + 56)) := by
  have h := witness_chunks11_of_checks (a := w56R1) (b := w56R1 + 56) (K := 387)
    (target := w56End) (oEnd := 245) w56AChunks w56BChunks rfl rfl (by decide) rfl rfl
    w56_a_chk w56_b_chk
  have hlt : w56R1 + 56 < 2 ^ 387 := lt_pow2_of_fastPow11_chk (by decide) w56_lt_chk
  have hmino : 3 ^ 244 < 2 ^ 387 := fastPow11_lt_of_chk (by decide) (by decide) p387_mino_lo_chk
  exact ⟨by omega, hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hmino,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **First Certified Explicit `d = +60` `S_{421}` Witness (`o = 266 == MIN_O[421]`)**.-/
theorem witness_d60_s421 :
    w60R1 < 2 ^ 421 ∧ w60R1 + 60 < 2 ^ 421 ∧
    IsCoeffSurv 421 w60R1 ∧ IsCoeffSurv 421 (w60R1 + 60) ∧
    (∀ t ≤ 421, w60R1 ≤ compIter t w60R1 ∧ w60R1 + 60 ≤ compIter t (w60R1 + 60)) ∧
    compOddCount 421 w60R1 = 266 ∧ compOddCount 421 (w60R1 + 60) = 266 ∧
    3 ^ 265 < 2 ^ 421 ∧
    compIter 421 w60R1 = w60End ∧ compIter 421 (w60R1 + 60) = w60End ∧
    ∀ q : ℕ, compIter 421 (2 ^ 421 * q + w60R1) = compIter 421 (2 ^ 421 * q + (w60R1 + 60)) := by
  have h := witness_chunks11_of_checks (a := w60R1) (b := w60R1 + 60) (K := 421)
    (target := w60End) (oEnd := 266) w60AChunks w60BChunks rfl rfl (by decide) rfl rfl
    w60_a_chk w60_b_chk
  have hlt : w60R1 + 60 < 2 ^ 421 := lt_pow2_of_fastPow11_chk (by decide) w60_lt_chk
  have hmino : 3 ^ 265 < 2 ^ 421 := fastPow11_lt_of_chk (by decide) (by decide) p421_mino_lo_chk
  exact ⟨by omega, hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hmino,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **First Certified Explicit `d = +64` `S_{443}` Witness (`o = 280 == MIN_O[443]`)**.-/
theorem witness_d64_s443 :
    w64R1 < 2 ^ 443 ∧ w64R1 + 64 < 2 ^ 443 ∧
    IsCoeffSurv 443 w64R1 ∧ IsCoeffSurv 443 (w64R1 + 64) ∧
    (∀ t ≤ 443, w64R1 ≤ compIter t w64R1 ∧ w64R1 + 64 ≤ compIter t (w64R1 + 64)) ∧
    compOddCount 443 w64R1 = 280 ∧ compOddCount 443 (w64R1 + 64) = 280 ∧
    3 ^ 279 < 2 ^ 443 ∧
    compIter 443 w64R1 = w64End ∧ compIter 443 (w64R1 + 64) = w64End ∧
    ∀ q : ℕ, compIter 443 (2 ^ 443 * q + w64R1) = compIter 443 (2 ^ 443 * q + (w64R1 + 64)) := by
  have h := witness_chunks11_of_checks (a := w64R1) (b := w64R1 + 64) (K := 443)
    (target := w64End) (oEnd := 280) w64AChunks w64BChunks rfl rfl (by decide) rfl rfl
    w64_a_chk w64_b_chk
  have hlt : w64R1 + 64 < 2 ^ 443 := lt_pow2_of_fastPow11_chk (by decide) w64_lt_chk
  have hmino : 3 ^ 279 < 2 ^ 443 := fastPow11_lt_of_chk (by decide) (by decide) p443_mino_lo_chk
  exact ⟨by omega, hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hmino,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **First Certified Explicit `d = +68` `S_{468}` Witness (`o = 296 == MIN_O[468]`)**.-/
theorem witness_d68_s468 :
    w68R1 < 2 ^ 468 ∧ w68R1 + 68 < 2 ^ 468 ∧
    IsCoeffSurv 468 w68R1 ∧ IsCoeffSurv 468 (w68R1 + 68) ∧
    (∀ t ≤ 468, w68R1 ≤ compIter t w68R1 ∧ w68R1 + 68 ≤ compIter t (w68R1 + 68)) ∧
    compOddCount 468 w68R1 = 296 ∧ compOddCount 468 (w68R1 + 68) = 296 ∧
    3 ^ 295 < 2 ^ 468 ∧
    compIter 468 w68R1 = w68End ∧ compIter 468 (w68R1 + 68) = w68End ∧
    ∀ q : ℕ, compIter 468 (2 ^ 468 * q + w68R1) = compIter 468 (2 ^ 468 * q + (w68R1 + 68)) := by
  have h := witness_chunks11_of_checks (a := w68R1) (b := w68R1 + 68) (K := 468)
    (target := w68End) (oEnd := 296) w68AChunks w68BChunks rfl rfl (by decide) rfl rfl
    w68_a_chk w68_b_chk
  have hlt : w68R1 + 68 < 2 ^ 468 := lt_pow2_of_fastPow11_chk (by decide) w68_lt_chk
  have hmino : 3 ^ 295 < 2 ^ 468 := fastPow11_lt_of_chk (by decide) (by decide) p468_mino_lo_chk
  exact ⟨by omega, hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hmino,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- **First Certified Explicit `d = +72` `S_{497}` Witness (`o = 314 == MIN_O[497]`)**.-/
theorem witness_d72_s497 :
    w72R1 < 2 ^ 497 ∧ w72R1 + 72 < 2 ^ 497 ∧
    IsCoeffSurv 497 w72R1 ∧ IsCoeffSurv 497 (w72R1 + 72) ∧
    (∀ t ≤ 497, w72R1 ≤ compIter t w72R1 ∧ w72R1 + 72 ≤ compIter t (w72R1 + 72)) ∧
    compOddCount 497 w72R1 = 314 ∧ compOddCount 497 (w72R1 + 72) = 314 ∧
    3 ^ 313 < 2 ^ 497 ∧
    compIter 497 w72R1 = w72End ∧ compIter 497 (w72R1 + 72) = w72End ∧
    ∀ q : ℕ, compIter 497 (2 ^ 497 * q + w72R1) = compIter 497 (2 ^ 497 * q + (w72R1 + 72)) := by
  have h := witness_chunks11_of_checks (a := w72R1) (b := w72R1 + 72) (K := 497)
    (target := w72End) (oEnd := 314) w72AChunks w72BChunks rfl rfl (by decide) rfl rfl
    w72_a_chk w72_b_chk
  have hlt : w72R1 + 72 < 2 ^ 497 := lt_pow2_of_fastPow11_chk (by decide) w72_lt_chk
  have hmino : 3 ^ 313 < 2 ^ 497 := fastPow11_lt_of_chk (by decide) (by decide) p497_mino_lo_chk
  exact ⟨by omega, hlt, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hmino,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩


/-- **Complete `4ℤ` Survivor Collision Witness Octodecim (`d ∈ {4, 8, ..., 72}`)**:
Certified explicit first-generation witnesses for ALL `18` multiples of `4` from `4` through `72`! -/
theorem four_z_witness_octodecim :
    (IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463) ∧
    (IsCoeffSurv 67 143295685806159055079 ∧ IsCoeffSurv 67 143295685806159055087 ∧
      compIter 67 143295685806159055079 = compIter 67 143295685806159055087) ∧
    (IsCoeffSurv 94 2395435434099759426724095835 ∧ IsCoeffSurv 94 2395435434099759426724095847 ∧
      compIter 94 2395435434099759426724095835 = compIter 94 2395435434099759426724095847) ∧
    (IsCoeffSurv 119 28902872408205883882443300800295215 ∧
      IsCoeffSurv 119 28902872408205883882443300800295231 ∧
      compIter 119 28902872408205883882443300800295215 =
        compIter 119 28902872408205883882443300800295231) ∧
    (IsCoeffSurv 151 w20R1 ∧ IsCoeffSurv 151 (w20R1 + 20) ∧ compIter 151 w20R1 = compIter 151 (w20R1 + 20)) ∧
    (IsCoeffSurv 171 w24R1 ∧ IsCoeffSurv 171 (w24R1 + 24) ∧ compIter 171 w24R1 = compIter 171 (w24R1 + 24)) ∧
    (IsCoeffSurv 206 w28R1 ∧ IsCoeffSurv 206 (w28R1 + 28) ∧ compIter 206 w28R1 = compIter 206 (w28R1 + 28)) ∧
    (IsCoeffSurv 228 w32R1 ∧ IsCoeffSurv 228 (w32R1 + 32) ∧ compIter 228 w32R1 = compIter 228 (w32R1 + 32)) ∧
    (IsCoeffSurv 249 w36R1 ∧ IsCoeffSurv 249 (w36R1 + 36) ∧ compIter 249 w36R1 = compIter 249 (w36R1 + 36)) ∧
    (IsCoeffSurv 279 w40R1 ∧ IsCoeffSurv 279 (w40R1 + 40) ∧ compIter 279 w40R1 = compIter 279 (w40R1 + 40)) ∧
    (IsCoeffSurv 308 w44R1 ∧ IsCoeffSurv 308 (w44R1 + 44) ∧ compIter 308 w44R1 = compIter 308 (w44R1 + 44)) ∧
    (IsCoeffSurv 330 w48R1 ∧ IsCoeffSurv 330 (w48R1 + 48) ∧ compIter 330 w48R1 = compIter 330 (w48R1 + 48)) ∧
    (IsCoeffSurv 363 w52R1 ∧ IsCoeffSurv 363 (w52R1 + 52) ∧ compIter 363 w52R1 = compIter 363 (w52R1 + 52)) ∧
    (IsCoeffSurv 387 w56R1 ∧ IsCoeffSurv 387 (w56R1 + 56) ∧ compIter 387 w56R1 = compIter 387 (w56R1 + 56)) ∧
    (IsCoeffSurv 421 w60R1 ∧ IsCoeffSurv 421 (w60R1 + 60) ∧ compIter 421 w60R1 = compIter 421 (w60R1 + 60)) ∧
    (IsCoeffSurv 443 w64R1 ∧ IsCoeffSurv 443 (w64R1 + 64) ∧ compIter 443 w64R1 = compIter 443 (w64R1 + 64)) ∧
    (IsCoeffSurv 468 w68R1 ∧ IsCoeffSurv 468 (w68R1 + 68) ∧ compIter 468 w68R1 = compIter 468 (w68R1 + 68)) ∧
    (IsCoeffSurv 497 w72R1 ∧ IsCoeffSurv 497 (w72R1 + 72) ∧ compIter 497 w72R1 = compIter 497 (w72R1 + 72)) := by
  have hd := four_z_witness_dodecet
  have h52 := witness_d52_s363
  have h56 := witness_d56_s387
  have h60 := witness_d60_s421
  have h64 := witness_d64_s443
  have h68 := witness_d68_s468
  have h72 := witness_d72_s497
  exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2,
    ⟨h52.2.2.1, h52.2.2.2.1, h52.2.2.2.2.2.2.2.2.1.trans h52.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h56.2.2.1, h56.2.2.2.1, h56.2.2.2.2.2.2.2.2.1.trans h56.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h60.2.2.1, h60.2.2.2.1, h60.2.2.2.2.2.2.2.2.1.trans h60.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h64.2.2.1, h64.2.2.2.1, h64.2.2.2.2.2.2.2.2.1.trans h64.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h68.2.2.1, h68.2.2.2.1, h68.2.2.2.2.2.2.2.2.1.trans h68.2.2.2.2.2.2.2.2.2.1.symm⟩,
    ⟨h72.2.2.1, h72.2.2.2.1, h72.2.2.2.2.2.2.2.2.1.trans h72.2.2.2.2.2.2.2.2.2.1.symm⟩⟩

end MillenniumCrossingLadder
/-!
## §5. Master Capstone: Universal `P_p^T P_p` Circulant Spectrum, Legendre `c_k = P_{k-1}(5/3) - 1`, `ZMod 41, 43`, & Millennium `K ≤ 1,000` `4ℤ` Ladder
-/

/-- **Master Wave 4 Capstone (`[HA]–[HF]` Unconditional Four-Pillar Synthesis)**:
Unifies:
1. Universal all-primes (`∀ p ≥ 5`) `P_p^T P_p` block-circulant theorem, coset-invariant
   `1`-eigenspace (`dim 1 + (p-1)/L`), explicit `μ_j(L) = 1 / (5 - 4 cos(2π j/L))` DFT
   eigenvectors, Fourier trace sum rule, and exact `ℚ` table (`p ∈ {5, 7, 11, 13, 17, 31}`);
2. Universal Legendre–Pythagorean law `P_n(5/3) = (1/3)^n ∑ C(n,j)^2 4^j`, `c_1..c_8`,
   exponential bounds `(4/3)^n < P_n(5/3) < 3^n` (`n ≥ 1`), and `B_3(L) > 8/3` (`∀ L ≥ 2`);
3. Next `k_min = 4` prime contraction (`ZMod 41` `L = 20`, `ZMod 43` `L = 14`);
4. Full-Millennium `K ≤ 1,000` (`2^{1000}`) `4ℤ` crossing ladder (`d ≥ 151` impossible `≤ 1,000`),
   exact crossing thresholds, and the complete `{4, 8, ..., 72}` `4ℤ` witness octodecim. -/
theorem circulant_block_spectrum_legendre_asymptotics_and_millennium_ladder_master :
    ((∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        let L := syrOrder p
        (gramMat (syrModMatR p 3 L)) 0 0 = 1 ∧
        (cosetOrbits p L).card * L = p - 1 ∧
        (L < p - 1 → ∃ v : ZMod p → ℝ, v ≠ 0 ∧ ∑ x, v x = 0 ∧
          gramMat (syrCenteredR p 3 L) *ᵥ v = v ∧
          ∑ x, (syrCenteredR p 3 L *ᵥ v) x ^ 2 = ∑ x, v x ^ 2) ∧
        (gramMat (syrCenteredR p 3 L)).trace =
          (((p - 1 : ℕ) : ℝ) / (L : ℝ)) *
            ∑ j ∈ Finset.range L, 1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ)))) ∧
      (∀ (L : ℕ), 0 < L →
        ∑ j ∈ Finset.range L, 1 / (5 - 4 * Real.cos (2 * Real.pi * (j : ℝ) / (L : ℝ))) =
          ((L : ℝ) / 3) * (((2 : ℝ) ^ L + 1) / ((2 : ℝ) ^ L - 1))) ∧
      (corrCosetQ 4 0 = 17 / 45 ∧ corrCosetQ 3 0 = 3 / 7 ∧ corrCosetQ 10 0 = 1025 / 3069 ∧
        corrCosetQ 12 0 = 4097 / 12285 ∧ corrCosetQ 8 0 = 257 / 765 ∧ corrCosetQ 5 0 = 11 / 31)) ∧
    ((∀ n : ℕ, legendre53 n =
        (1 / 3 : ℚ) ^ n * ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℚ) ^ 2 * 4 ^ j) ∧
      (asymptoticCk 1 = 0 ∧ asymptoticCk 2 = 2 / 3 ∧ asymptoticCk 3 = 8 / 3 ∧
        asymptoticCk 4 = 218 / 27 ∧ asymptoticCk 5 = 1840 / 81 ∧ asymptoticCk 6 = 566 / 9 ∧
        asymptoticCk 7 = 42392 / 243 ∧ asymptoticCk 8 = 355246 / 729) ∧
      (∀ n : ℕ, 1 ≤ n → (4 / 3 : ℚ) ^ n < legendre53 n ∧ legendre53 n < (3 : ℚ) ^ n) ∧
      (∀ L : ℕ, 2 ≤ L → 0 < b3ExactQ L - asymptoticCk 3)) ∧
    (syrOrder 41 = 20 ∧ syrOrder 43 = 14 ∧
      (gramMat (syrCenteredR 41 3 20 ^ 4)).trace < (43 : ℝ) / 100 ∧
      (gramMat (syrCenteredR 43 3 14 ^ 4)).trace < (49 : ℝ) / 100 ∧
      (∀ (μ : ZMod 41 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        Filter.Tendsto (fun t => chiSqDist 41 (syrAdjIter 41 (4 * t) μ)) Filter.atTop (nhds 0)) ∧
      (∀ (μ : ZMod 43 → ℝ), (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) →
        Filter.Tendsto (fun t => chiSqDist 43 (syrAdjIter 43 (4 * t) μ)) Filter.atTop (nhds 0))) ∧
    (      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 505 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 76) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 532 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 80) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 559 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 84) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 584 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 88) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 610 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 92) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 637 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 96) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 663 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 100) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 689 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 104) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 716 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 108) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 742 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 112) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 768 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 116) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 795 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 120) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 821 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 124) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 847 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 128) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 874 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 132) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 901 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 136) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 926 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 140) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 953 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 144) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 980 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 148) ∧
      (∀ {K off r₁ r₂ : ℕ}, 2 ≤ K → K ≤ 1000 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
        IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
        compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ < 151) ∧
      (3 ^ 630 < 2 ^ 1000 ∧ 2 ^ 1000 ≤ 3 ^ 631 ∧ envNum10 1000 631 < 151 * 3 ^ 631) ∧
      (IsCoeffSurv 497 w72R1 ∧ IsCoeffSurv 497 (w72R1 + 72) ∧
        compIter 497 w72R1 = compIter 497 (w72R1 + 72))) := by
  have hspec := circulant_eigenvalue_spectrum_and_fourier_trace
  have htab := ptp_exact_q_coset_table
  have hck := asymptoticCk_values_one_to_eight
  have hbd := legendre53_universal_bounds
  have hg4143 := syrCent_exact_gram_traces_41_43
  have hmix := syr_prime_chiSq_tv_kl_contraction_41_43
  have hoct := four_z_witness_octodecim
  refine ⟨⟨fun p _ hp5 =>
      ⟨(ptp_block_circulant hp5).1, (cosetOrbits_partition_and_card hp5).2.1,
       (coset_invariant_one_eigenspace hp5).2.2.2, (hspec.2.2.2 p hp5).2.1⟩,
      hspec.2.2.1,
      ⟨htab.1, htab.2.2.1, htab.2.2.2.2.1, htab.2.2.2.2.2.2.1,
       htab.2.2.2.2.2.2.2.2.1, htab.2.2.2.2.2.2.2.2.2.2.1⟩⟩,
    ⟨legendre53_binomial_identity, hck, hbd.2, fun L hL => (b3ExactQ_sub_c3_pos L hL).2⟩,
    ⟨syrOrder_41_43.1, syrOrder_41_43.2, hg4143.1.2.2.2.2.2.2.2, hg4143.2.2.2.2.2.2.2.2,
      fun μ hnn hsum => (hmix.1 μ hnn hsum).2.1, fun μ hnn hsum => (hmix.2 μ hnn hsum).2.1⟩,
    ⟨      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_76_le_505 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_80_le_532 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_84_le_559 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_88_le_584 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_92_le_610 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_96_le_637 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_100_le_663 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_104_le_689 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_108_le_716 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_112_le_742 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_116_le_768 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_120_le_795 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_124_le_821 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_128_le_847 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_132_le_874 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_136_le_901 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_140_le_926 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_144_le_953 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_148_le_980 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      fun {K off r₁ r₂} h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
        surv_no_diff_ge_151_le_1000 h2 hK hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
      millennium_crossing_thresholds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hoct.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end CirculantBlockSpectrumLegendreAsymptoticsAndMillenniumLadder

end
