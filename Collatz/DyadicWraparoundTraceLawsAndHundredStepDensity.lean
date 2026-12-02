module

public import Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
public import Collatz.Terras
public import Collatz.StoppingTimeEquality
public import Collatz.TerrasCramerBallotSurvivalLaw
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Wraparound Trace Laws (`±2^v`) and Constructive `100`-Step `99.976%` Terras Density

This standalone module formalizes the exact finite-`L` and asymptotic `L → ∞` Fourier trace
separation formulas from `[FD1]`, `[FE1]`, and `[FF1]` alongside a pure constructive `ℕ`
proof that strictly more than `99.976%` (`> 1 - 24 / 100000`) of all residue classes modulo
`2^{100}` (and all sufficiently large integers `n ≥ 4^{100}`) drop strictly below `n` within
`100` compressed Collatz steps:

1. **Part 1 — Universal `a = ±2^v (mod p)` Pair-Sum Trace Formula (`[FD1] + [FE1] + [FF1]`)**:
   - `card_affine_fixedPoints_zmod`: for any prime `p`, the fixed-point count
     `|{x : ZMod p | m * x + c = x}|` equals `1` if `m ≠ 1`, `p` if `m = 1 ∧ c = 0`, and
     `0` if `m = 1 ∧ c ≠ 0`.
   - `trace_syrTransMat_sq_pairSum` and `trace_syrCentMat_sq_pairSum`: exact double-sum formula
     for `Tr(P_p(a, s, L)^2)` and `Tr(C_p(a, s, L)^2)` over `(v₁, v₂) ∈ Icc 1 L × Icc 1 L`.
   - `syrTransMat_periodic_of_two_pow_eq_one` and `trace_syrCentMat_sq_tendsto`: whenever
     `(2 : ZMod p) ^ o = 1` (`0 < o`), `P_p(a, s, m * o) = P_p(a, s, o)` for all `m ≥ 1` and
     `Tr(C_p(a, s, L)^2) → Tr(C_p(a, s, o)^2)` as `L → ∞`.
   - `trace_syrCentMat_sq_band_isolation` and `asymptotic_neg_pos_two_pow_trace_gap`: isolates
     the `(2 * v - 1)` non-wraparound pairs `v₁ + v₂ = 2 * v`, proving `a = +2^v` zeroes all
     `2 * v - 1` (`-(2*v - 1) / 4^v`), `a = -2^v` flips `(v, v)` to `+p · dyadWt L v ^ 2`
     (`(p - (2*v - 1)) / 4^v`, gap `→ p / 4^v`), while all wraparound pairs when `2 * v ≤ o`
     satisfy `2 * v + o ≤ v₁ + v₂` with explicit exponential error bound `O(p * (2*v + o) / 2^{2*v+o})`.
   - `concrete_trace_laws_v1_v2_v3`: exact rational finite-period and `L → ∞` values for
     `v = 1` (`p = 5, 11`), `v = 2` (`p = 17, 29`), and `v = 3` (`p = 31` wraparound `2^{-5}`
     correction `416/961 = 13/32 + 819/30752` vs `p = 41, 47`).

2. **Part 2 — Pure Constructive `100`-Step `99.976%` Terras Density (`[FC2] + [FD1]`)**:
   - `dpTerrasRow` and `dpTerrasNum`: fast single-pass `ℕ` dynamic programming array, proved in
     `dpTerrasNum_eq_survSet_card` and `card_coeffSurvives_eq_dpTerrasNum` to equal the exact
     number of surviving `k`-bit parity vectors (`survSet k`) and `mod 2^k` residue classes.
   - `dpTerrasNum_bounds_40_60_100`: pure `ℕ` kernel certifications
     `σ_{40} < 583 / 100000`, `σ_{60} < 193 / 100000`, and `σ_{100} < 24 / 100000`
     (`> 99.976%` drop within `100` compressed steps).
   - `hundred_step_trajectory_drop_density`: constructive threshold bridge (`4^{100} ≤ n`)
     yielding both residue-class density `> 99.976%` and natural density `> 99.976%` for
     `∃ j ∈ Icc 1 100, compIter j n < n` with zero PNT or analytic bounds.

3. **Part 3 — Master Capstone**: `dyadic_wraparound_trace_laws_and_hundred_step_density_master`.
-/

@[expose] public section

namespace Collatz

namespace DyadicWraparoundTraceLawsAndHundredStepDensity

open Collatz.FourierCosetRotationalSymmetryAndBinaryStepCancellation
open TerrasCramerBallotSurvivalLaw

/-! ## Part 1: Universal `a = ±2^v (mod p)` Pair-Sum Trace Formula (`[FD1] + [FE1] + [FF1]`) -/

/-- For any prime `p`, the cardinality of `{x : ZMod p | m * x + c = x}` equals `p` when
`m = 1 ∧ c = 0`, `0` when `m = 1 ∧ c ≠ 0`, and `1` when `m ≠ 1`. -/
theorem card_affine_fixedPoints_zmod {p : ℕ} [Fact p.Prime] (m c : ZMod p) :
    (Finset.univ.filter fun x : ZMod p => m * x + c = x).card =
      if m = 1 then (if c = 0 then p else 0) else 1 := by
  have hiff : ∀ x : ZMod p, (m * x + c = x) ↔ ((1 - m) * x = c) := by
    intro x
    constructor <;> intro h <;> linear_combination -h
  have hfilt :
      (Finset.univ.filter fun x : ZMod p => m * x + c = x) =
        Finset.univ.filter fun x : ZMod p => (1 - m) * x = c := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff x
  rw [hfilt]
  by_cases hm : m = 1
  · subst hm
    simp only [sub_self, zero_mul, ↓reduceIte]
    by_cases hc : c = 0
    · subst hc
      simp [Finset.card_univ, ZMod.card]
    · have hfalse : ∀ x : ZMod p, ¬ ((0 : ZMod p) = c) := fun _ h => hc h.symm
      simp [hc, Finset.filter_false_of_mem (fun x _ => hfalse x)]
  · simp only [hm, ↓reduceIte]
    have h1m : 1 - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
    have huniq :
        (Finset.univ.filter fun x : ZMod p => (1 - m) * x = c) =
          {((1 - m)⁻¹ * c : ZMod p)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hx
        calc
          x = (1 - m)⁻¹ * ((1 - m) * x) := by
              rw [← mul_assoc, inv_mul_cancel₀ h1m, one_mul]
          _ = (1 - m)⁻¹ * c := by rw [hx]
      · intro hx
        subst hx
        rw [← mul_assoc, mul_inv_cancel₀ h1m, one_mul]
    rw [huniq, Finset.card_singleton]

/-- Real geometric dyadic step weight `2 ^ (L - v) / (2 ^ L - 1)` for `1 ≤ v ≤ L`. -/
noncomputable def dyadWt (L v : ℕ) : ℝ :=
  ((2 ^ (L - v) : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)

theorem sum_dyadWt {L : ℕ} (hL : 0 < L) :
    ∑ v ∈ Finset.Icc 1 L, dyadWt L v = 1 := by
  unfold dyadWt
  rw [← Finset.sum_div]
  have hnat : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) = 2 ^ L - 1 := by
    have hbij : ∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) = ∑ k ∈ Finset.range L, 2 ^ k := by
      refine Finset.sum_bij (fun v _ => L - v) ?_ ?_ ?_ ?_
      · intro v hv
        have h := Finset.mem_Icc.mp hv
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨L - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    clear hbij hL
    induction L with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        rw [pow_succ]
        omega
  have hden : ((2 ^ L - 1 : ℕ) : ℝ) ≠ 0 := by
    have h1lt : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
    exact_mod_cast (by omega : 2 ^ L - 1 ≠ 0)
  have hcast : ((∑ v ∈ Finset.Icc 1 L, 2 ^ (L - v) : ℕ) : ℝ) = ((2 ^ L - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hcast ⊢
  rw [hcast, div_self hden]

theorem dyadWt_nonneg (L v : ℕ) : 0 ≤ dyadWt L v := by
  unfold dyadWt
  positivity

theorem dyadWt_eq_inv_two_pow_div {L v : ℕ} (hvL : v ≤ L) (hL : 0 < L) :
    dyadWt L v = (1 / 2 : ℝ) ^ v / (1 - (1 / 2 : ℝ) ^ L) := by
  unfold dyadWt
  have h1lt : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
  have hsub : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ L)]
    norm_num
  have hnum : ((2 ^ (L - v) : ℕ) : ℝ) = (2 : ℝ) ^ (L - v) := by push_cast; rfl
  rw [hsub, hnum, one_div, inv_pow, inv_pow]
  have hpv : (2 : ℝ) ^ (L - v) * (2 : ℝ) ^ v = (2 : ℝ) ^ L := by
    rw [← pow_add, Nat.sub_add_cancel hvL]
  have h2L_ne : (2 : ℝ) ^ L ≠ 0 := by positivity
  have h2v_ne : (2 : ℝ) ^ v ≠ 0 := by positivity
  have hd1 : (2 : ℝ) ^ L - 1 ≠ 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast h1lt
    linarith
  have hd2 : 1 - ((2 : ℝ) ^ L)⁻¹ ≠ 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ L := by exact_mod_cast h1lt
    have hinv : ((2 : ℝ) ^ L)⁻¹ < 1 := inv_lt_one_of_one_lt₀ this
    linarith
  rw [div_eq_div_iff hd1 hd2]
  have hL0 : (2 : ℝ) ^ (L - v) ≠ 0 := by positivity
  calc (2 : ℝ) ^ (L - v) * (1 - ((2 : ℝ) ^ L)⁻¹)
      = (2 : ℝ) ^ (L - v) * ((2 : ℝ) ^ L - 1) * ((2 : ℝ) ^ L)⁻¹ := by field_simp [h2L_ne]
    _ = (2 : ℝ) ^ (L - v) * ((2 : ℝ) ^ L - 1) * (((2 : ℝ) ^ (L - v) * (2 : ℝ) ^ v)⁻¹) := by rw [hpv]
    _ = ((2 : ℝ) ^ v)⁻¹ * ((2 : ℝ) ^ L - 1) := by field_simp [h2v_ne, hL0]

theorem dyadWt_tendsto (v : ℕ) :
    Filter.Tendsto (fun L => dyadWt L v) Filter.atTop (nhds ((1 / 2 : ℝ) ^ v)) := by
  have hev : ∀ᶠ L in Filter.atTop,
      dyadWt L v = (1 / 2 : ℝ) ^ v / (1 - (1 / 2 : ℝ) ^ L) := by
    rw [Filter.eventually_atTop]
    refine ⟨max 1 v, fun L hL => ?_⟩
    exact dyadWt_eq_inv_two_pow_div (le_trans (le_max_right _ _) hL)
      (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_left _ _) hL))
  have hpow : Filter.Tendsto (fun L => (1 / 2 : ℝ) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hden : Filter.Tendsto (fun L => 1 - (1 / 2 : ℝ) ^ L) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  have hdiv : Filter.Tendsto (fun L => (1 / 2 : ℝ) ^ v / (1 - (1 / 2 : ℝ) ^ L))
      Filter.atTop (nhds ((1 / 2 : ℝ) ^ v / (1 - 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  simp only [sub_zero, div_one] at hdiv
  exact hdiv.congr' (hev.mono fun _ h => h.symm)

/-- Real `L`-truncated modular Syracuse Markov transition matrix `P_p(a, s, L)` on `ZMod p`. -/
noncomputable def syrTransMat (p : ℕ) (a s : ZMod p) (L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun x y =>
    ∑ v ∈ Finset.Icc 1 L,
      if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y then dyadWt L v else 0

/-- Stationary uniform rank-1 matrix `J_p(x, y) = 1 / p` on `ZMod p`. -/
noncomputable def uniformMatJ (p : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ) / (p : ℝ)

/-- Centered real Syracuse operator `C_p(a, s, L) = P_p(a, s, L) - J_p`. -/
noncomputable def syrCentMat (p : ℕ) (a s : ZMod p) (L : ℕ) : Matrix (ZMod p) (ZMod p) ℝ :=
  syrTransMat p a s L - uniformMatJ p

theorem syrTransMat_eq_syrModMatR (p a L : ℕ) :
    syrTransMat p (a : ZMod p) 1 L = syrModMatR p a L := rfl

theorem syrCentMat_eq_syrCenteredR (p a L : ℕ) :
    syrCentMat p (a : ZMod p) 1 L = syrCenteredR p a L := by
  ext x y
  simp [syrCentMat, syrCenteredR, syrTransMat_eq_syrModMatR, uniformMatJ, syrModMatR]

private theorem syrTransMat_nonneg (p : ℕ) (a s : ZMod p) (L : ℕ) (x y : ZMod p) :
    0 ≤ syrTransMat p a s L x y := by
  simp only [syrTransMat, Matrix.of_apply, dyadWt]
  refine Finset.sum_nonneg fun v _ => ?_
  split_ifs <;> positivity

theorem syrTransMat_doublyStochastic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) (s : ZMod p) {L : ℕ} (hL : 0 < L) :
    (∀ x : ZMod p, ∑ y : ZMod p, syrTransMat p a s L x y = 1) ∧
      (∀ y : ZMod p, ∑ x : ZMod p, syrTransMat p a s L x y = 1) := by
  have hp : p.Prime := Fact.out
  have h2 : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (fun hd => hp2 ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm)
  have hu2 : IsUnit ((2 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have h2_ne : (2 : ZMod p) ≠ 0 := by simpa using hu2.ne_zero
  have hinv_ne : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero h2_ne
  refine ⟨?_, ?_⟩
  · intro x
    simp only [syrTransMat, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ Finset.Icc 1 L,
        (∑ y : ZMod p, if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y then dyadWt L v else 0) =
          dyadWt L v := by
      intro v _; simp
    rw [Finset.sum_congr rfl hterm, sum_dyadWt hL]
  · intro y
    simp only [syrTransMat, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ Finset.Icc 1 L,
        (∑ x : ZMod p, if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y then dyadWt L v else 0) =
          dyadWt L v := by
      intro v _
      have hv_ne : (2 : ZMod p)⁻¹ ^ v ≠ 0 := pow_ne_zero v hinv_ne
      let x₀ : ZMod p := a⁻¹ * (y * ((2 : ZMod p)⁻¹ ^ v)⁻¹ - s)
      have huniq : ∀ x : ZMod p, (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y ↔ x = x₀ := by
        intro x
        constructor
        · intro hx
          dsimp only [x₀]
          have h1 : a * x + s = y * ((2 : ZMod p)⁻¹ ^ v)⁻¹ := by
            calc a * x + s = (a * x + s) * ((2 : ZMod p)⁻¹ ^ v * ((2 : ZMod p)⁻¹ ^ v)⁻¹) := by
                  rw [mul_inv_cancel₀ hv_ne, mul_one]
              _ = ((a * x + s) * (2 : ZMod p)⁻¹ ^ v) * ((2 : ZMod p)⁻¹ ^ v)⁻¹ := by ring
              _ = y * ((2 : ZMod p)⁻¹ ^ v)⁻¹ := by rw [hx]
          calc x = a⁻¹ * (a * x) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
            _ = a⁻¹ * ((a * x + s) - s) := by ring
            _ = a⁻¹ * (y * ((2 : ZMod p)⁻¹ ^ v)⁻¹ - s) := by rw [h1]
        · intro hx
          subst hx
          calc (a * (a⁻¹ * (y * ((2 : ZMod p)⁻¹ ^ v)⁻¹ - s)) + s) * (2 : ZMod p)⁻¹ ^ v
              = ((a * a⁻¹) * (y * ((2 : ZMod p)⁻¹ ^ v)⁻¹ - s) + s) * (2 : ZMod p)⁻¹ ^ v := by ring
            _ = (y * ((2 : ZMod p)⁻¹ ^ v)⁻¹) * (2 : ZMod p)⁻¹ ^ v := by
                  rw [mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
            _ = y := by rw [mul_assoc, inv_mul_cancel₀ hv_ne, mul_one]
      simp_rw [huniq]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, sum_dyadWt hL]

theorem trace_syrCentMat_sq_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) (s : ZMod p) {L : ℕ} (hL : 0 < L) :
    Matrix.trace (syrCentMat p a s L ^ 2) =
      Matrix.trace (syrTransMat p a s L ^ 2) - 1 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  obtain ⟨hrow, hcol⟩ := syrTransMat_doublyStochastic hp2 ha s hL
  let P := syrTransMat p a s L
  let J := uniformMatJ p
  have hPJ : P * J = J := by
    ext x y
    simp only [P, J, Matrix.mul_apply, uniformMatJ, Matrix.of_apply, ← Finset.sum_mul, hrow x, one_mul]
  have hJP : J * P = J := by
    ext x y
    simp only [P, J, Matrix.mul_apply, uniformMatJ, Matrix.of_apply, ← Finset.mul_sum, hcol y, mul_one]
  have hJJ : J * J = J := by
    ext x y
    simp only [J, uniformMatJ, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    field_simp [hp_ne]
  have hCsq : syrCentMat p a s L ^ 2 = P ^ 2 - J := by
    change (P - J) ^ 2 = P ^ 2 - J
    rw [pow_two, pow_two]
    calc (P - J) * (P - J) = P * P - P * J - J * P + J * J := by noncomm_ring
      _ = P * P - J - J + J := by rw [hPJ, hJP, hJJ]
      _ = P * P - J := by abel
  have htrJ : Matrix.trace J = 1 := by
    unfold Matrix.trace J uniformMatJ
    simp only [Matrix.diag_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    field_simp [hp_ne]
  rw [hCsq, Matrix.trace_sub, htrJ]

/-- Exact fixed-point count for pair `(v₁, v₂)` in `(a * ((a * x + s) / 2^{v₁}) + s) / 2^{v₂} = x`
modulo an odd prime `p`. -/
def affinePairCnt (p : ℕ) (a s : ZMod p) (v₁ v₂ : ℕ) : ℕ :=
  if (2 : ZMod p) ^ (v₁ + v₂) = a ^ 2 then
    if s * (a + (2 : ZMod p) ^ v₁) = 0 then p else 0
  else 1

theorem trace_syrTransMat_sq_pairSum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (a s : ZMod p) (L : ℕ) :
    Matrix.trace (syrTransMat p a s L ^ 2) =
      ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
        dyadWt L v₁ * dyadWt L v₂ * (affinePairCnt p a s v₁ v₂ : ℝ) := by
  have hp : p.Prime := Fact.out
  have h2 : Nat.Coprime 2 p :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (fun hd => hp2 ((Nat.dvd_prime hp).mp hd |>.resolve_left (by decide)).symm)
  have hu2 : IsUnit ((2 : ℕ) : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr h2
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
    simpa [Nat.cast_ofNat] using ZMod.mul_inv_of_unit _ hu2
  have h2_ne : (2 : ZMod p) ≠ 0 := by simpa using hu2.ne_zero
  have hinv_ne : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero h2_ne
  rw [pow_two]
  unfold Matrix.trace syrTransMat
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  have hexpand : ∀ x : ZMod p,
      (∑ y : ZMod p,
        (∑ v₁ ∈ Finset.Icc 1 L, if (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ = y then dyadWt L v₁ else 0) *
        (∑ v₂ ∈ Finset.Icc 1 L, if (a * y + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then dyadWt L v₂ else 0)) =
      ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
        if (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then
          dyadWt L v₁ * dyadWt L v₂ else 0 := by
    intro x
    calc
      (∑ y : ZMod p,
        (∑ v₁ ∈ Finset.Icc 1 L, if (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ = y then dyadWt L v₁ else 0) *
        (∑ v₂ ∈ Finset.Icc 1 L, if (a * y + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then dyadWt L v₂ else 0))
          = ∑ y : ZMod p, ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
              (if (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ = y then dyadWt L v₁ else 0) *
              (if (a * y + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then dyadWt L v₂ else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L, ∑ y : ZMod p,
              (if (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ = y then dyadWt L v₁ else 0) *
              (if (a * y + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then dyadWt L v₂ else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v₁ _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
            if (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then
              dyadWt L v₁ * dyadWt L v₂ else 0 := by
            refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
            have hy :
                (∑ y : ZMod p,
                  (if (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ = y then dyadWt L v₁ else 0) *
                  (if (a * y + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then dyadWt L v₂ else 0)) =
                  (if (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then
                    dyadWt L v₁ * dyadWt L v₂ else 0) := by
              have hcon : ∀ y : ZMod p,
                  (if (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ = y then dyadWt L v₁ else 0) *
                    (if (a * y + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then dyadWt L v₂ else 0) =
                  if y = (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ then
                    (if (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then
                      dyadWt L v₁ * dyadWt L v₂ else 0) else 0 := by
                intro y
                by_cases heq : (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ = y
                · subst heq; simp
                · have hne : y ≠ (a * x + s) * (2 : ZMod p)⁻¹ ^ v₁ := Ne.symm heq
                  simp only [heq, hne, ↓reduceIte, zero_mul]
              simp_rw [hcon]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            exact hy
  rw [Finset.sum_congr rfl fun x _ => hexpand x]
  rw [Finset.sum_comm]
  have hswap2 :
      (∑ v₁ ∈ Finset.Icc 1 L, ∑ x : ZMod p, ∑ v₂ ∈ Finset.Icc 1 L,
        if (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then
          dyadWt L v₁ * dyadWt L v₂ else 0) =
      ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L, ∑ x : ZMod p,
        if (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then
          dyadWt L v₁ * dyadWt L v₂ else 0 := by
    refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
  rw [hswap2]
  refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
  let m : ZMod p := a ^ 2 * (2 : ZMod p)⁻¹ ^ (v₁ + v₂)
  let c : ZMod p := s * (a + (2 : ZMod p) ^ v₁) * (2 : ZMod p)⁻¹ ^ (v₁ + v₂)
  have h12 : ∀ k : ℕ, (2 : ZMod p) ^ k * (2 : ZMod p)⁻¹ ^ k = 1 := fun k => by
    rw [← mul_pow, h2inv, one_pow]
  have hiff_x : ∀ x : ZMod p,
      ((a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x) ↔
        (m * x + c = x) := by
    intro x
    have hpow_add : (2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p)⁻¹ ^ v₂ = (2 : ZMod p)⁻¹ ^ (v₁ + v₂) :=
      (pow_add _ v₁ v₂).symm
    have hlhs : (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ =
        m * x + c := by
      dsimp only [m, c]
      calc (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂
          = a ^ 2 * ((2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p)⁻¹ ^ v₂) * x +
              s * a * ((2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p)⁻¹ ^ v₂) +
              s * ((2 : ZMod p) ^ v₁ * (2 : ZMod p)⁻¹ ^ v₁) * (2 : ZMod p)⁻¹ ^ v₂ := by
            rw [h12 v₁]; ring
        _ = a ^ 2 * (2 : ZMod p)⁻¹ ^ (v₁ + v₂) * x +
              s * a * (2 : ZMod p)⁻¹ ^ (v₁ + v₂) +
              s * (2 : ZMod p) ^ v₁ * ((2 : ZMod p)⁻¹ ^ v₁ * (2 : ZMod p)⁻¹ ^ v₂) := by
            rw [hpow_add]; ring
        _ = a ^ 2 * (2 : ZMod p)⁻¹ ^ (v₁ + v₂) * x +
              s * (a + (2 : ZMod p) ^ v₁) * (2 : ZMod p)⁻¹ ^ (v₁ + v₂) := by
            rw [hpow_add]; ring
    rw [hlhs]
  have hsum_x :
      (∑ x : ZMod p,
        if (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then
          dyadWt L v₁ * dyadWt L v₂ else 0) =
        dyadWt L v₁ * dyadWt L v₂ *
          ((Finset.univ.filter fun x : ZMod p => m * x + c = x).card : ℝ) := by
    have hrewrite :
        (∑ x : ZMod p,
          if (a * ((a * x + s) * (2 : ZMod p)⁻¹ ^ v₁) + s) * (2 : ZMod p)⁻¹ ^ v₂ = x then
            dyadWt L v₁ * dyadWt L v₂ else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : ZMod p => m * x + c = x),
            dyadWt L v₁ * dyadWt L v₂ := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hiff_x x
    rw [hrewrite, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum_x, card_affine_fixedPoints_zmod m c]
  have hm_iff : m = 1 ↔ (2 : ZMod p) ^ (v₁ + v₂) = a ^ 2 := by
    dsimp only [m]
    constructor
    · intro hm
      calc (2 : ZMod p) ^ (v₁ + v₂) = 1 * (2 : ZMod p) ^ (v₁ + v₂) := (one_mul _).symm
        _ = (a ^ 2 * (2 : ZMod p)⁻¹ ^ (v₁ + v₂)) * (2 : ZMod p) ^ (v₁ + v₂) := by rw [hm]
        _ = a ^ 2 * ((2 : ZMod p) ^ (v₁ + v₂) * (2 : ZMod p)⁻¹ ^ (v₁ + v₂)) := by ring
        _ = a ^ 2 := by rw [h12, mul_one]
    · intro hpow
      calc a ^ 2 * (2 : ZMod p)⁻¹ ^ (v₁ + v₂)
          = (2 : ZMod p) ^ (v₁ + v₂) * (2 : ZMod p)⁻¹ ^ (v₁ + v₂) := by rw [hpow]
        _ = 1 := h12 _
  have hc_iff : c = 0 ↔ s * (a + (2 : ZMod p) ^ v₁) = 0 := by
    dsimp only [c]
    have hpow_ne : (2 : ZMod p)⁻¹ ^ (v₁ + v₂) ≠ 0 := pow_ne_zero _ hinv_ne
    exact mul_eq_zero_iff_right hpow_ne
  unfold affinePairCnt
  simp only [hm_iff, hc_iff]

theorem trace_syrCentMat_sq_pairSum {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {a : ZMod p} (ha : a ≠ 0) (s : ZMod p) {L : ℕ} (hL : 0 < L) :
    Matrix.trace (syrCentMat p a s L ^ 2) =
      ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
        dyadWt L v₁ * dyadWt L v₂ * ((affinePairCnt p a s v₁ v₂ : ℝ) - 1) := by
  rw [trace_syrCentMat_sq_eq hp2 ha s hL, trace_syrTransMat_sq_pairSum hp2 a s L]
  have hsum1 : ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L, dyadWt L v₁ * dyadWt L v₂ = 1 := by
    have hfact : ∀ v₁ ∈ Finset.Icc 1 L,
        (∑ v₂ ∈ Finset.Icc 1 L, dyadWt L v₁ * dyadWt L v₂) = dyadWt L v₁ := by
      intro v₁ _
      rw [← Finset.mul_sum, sum_dyadWt hL, mul_one]
    rw [Finset.sum_congr rfl hfact, sum_dyadWt hL]
  calc (∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
          dyadWt L v₁ * dyadWt L v₂ * (affinePairCnt p a s v₁ v₂ : ℝ)) - 1
      = (∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
          dyadWt L v₁ * dyadWt L v₂ * (affinePairCnt p a s v₁ v₂ : ℝ)) -
        (∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
          dyadWt L v₁ * dyadWt L v₂) := by rw [hsum1]
    _ = ∑ v₁ ∈ Finset.Icc 1 L, ∑ v₂ ∈ Finset.Icc 1 L,
          dyadWt L v₁ * dyadWt L v₂ * ((affinePairCnt p a s v₁ v₂ : ℝ) - 1) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        ring

private theorem nat_geom_sum_pow (x m : ℕ) (hx : 1 ≤ x) :
    (∑ q ∈ Finset.range m, x ^ q) * (x - 1) = x ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have hx1 : 1 ≤ x ^ m := Nat.one_le_pow m x (by omega)
      have hx_succ : 1 ≤ x * x ^ m := Nat.mul_pos (by omega) hx1
      rw [pow_succ']
      zify [hx, hx1, hx_succ]
      ring

private theorem dyadWt_block_sum {o m r : ℕ} (ho : 0 < o) (hm : 0 < m) (_hr1 : 1 ≤ r) (hro : r ≤ o) :
    ∑ q ∈ Finset.range m, dyadWt (m * o) (r + q * o) = dyadWt o r := by
  unfold dyadWt
  rw [← Finset.sum_div]
  have h1lo : 1 < 2 ^ o := Nat.one_lt_pow ho.ne' (by norm_num)
  have h1lmo : 1 < 2 ^ (m * o) := Nat.one_lt_pow (Nat.mul_pos hm ho).ne' (by norm_num)
  have hnum_nat :
      (∑ q ∈ Finset.range m, 2 ^ (m * o - (r + q * o))) * (2 ^ o - 1) =
        2 ^ (o - r) * (2 ^ (m * o) - 1) := by
    have hrev :
        ∑ q ∈ Finset.range m, 2 ^ (m * o - (r + q * o)) =
          ∑ k ∈ Finset.range m, 2 ^ (o - r) * (2 ^ o) ^ k := by
      refine Finset.sum_bij (fun q _ => m - 1 - q) ?_ ?_ ?_ ?_
      · intro q hq
        exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hq; omega)
      · intro a ha b hb hab
        have := Finset.mem_range.mp ha
        have := Finset.mem_range.mp hb
        omega
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        exact ⟨m - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro q hq
        have hq' := Finset.mem_range.mp hq
        have hexp : m * o - (r + q * o) = (o - r) + (m - 1 - q) * o := by
          have hadd_sum : (o - r) + (m - 1 - q) * o + (r + q * o) = m * o := by
            zify [hro, show 1 ≤ m by omega, show q ≤ m - 1 by omega]
            ring
          omega
        rw [hexp, pow_add, ← pow_mul, mul_comm (m - 1 - q) o]
    rw [hrev, ← Finset.mul_sum, mul_assoc, nat_geom_sum_pow (2 ^ o) m (by omega), ← pow_mul,
      mul_comm o m]
  have hd1 : ((2 ^ (m * o) - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ (m * o) - 1 ≠ 0)
  have hd2 : ((2 ^ o - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 ^ o - 1 ≠ 0)
  have hcast :
      ((∑ q ∈ Finset.range m, 2 ^ (m * o - (r + q * o)) : ℕ) : ℝ) * ((2 ^ o - 1 : ℕ) : ℝ) =
        ((2 ^ (o - r) : ℕ) : ℝ) * ((2 ^ (m * o) - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnum_nat
  push_cast at hcast ⊢
  rw [div_eq_div_iff hd1 hd2]
  exact hcast

/-- Whenever `(2 : ZMod p) ^ o = 1` (`0 < o`), every `m * o` truncation (`m ≥ 1`) gives the
EXACT SAME transition matrix `P_p(a, s, m * o) = P_p(a, s, o)`. -/
theorem syrTransMat_periodic_of_two_pow_eq_one {p o : ℕ} [NeZero p] (ho : 0 < o)
    (h2o : (2 : ZMod p) ^ o = 1) (a s : ZMod p) {m : ℕ} (hm : 0 < m) :
    syrTransMat p a s (m * o) = syrTransMat p a s o := by
  have hu2 : IsUnit (2 : ZMod p) :=
    ⟨⟨(2 : ZMod p), (2 : ZMod p) ^ (o - 1),
      by rw [← pow_succ', Nat.sub_add_cancel ho, h2o],
      by rw [← pow_succ, Nat.sub_add_cancel ho, h2o]⟩, rfl⟩
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
    simpa [Nat.cast_ofNat] using ZMod.mul_inv_of_unit _ hu2
  have hinv_o : (2 : ZMod p)⁻¹ ^ o = 1 := by
    have hprod : (2 : ZMod p) ^ o * (2 : ZMod p)⁻¹ ^ o = 1 := by
      rw [← mul_pow, h2inv, one_pow]
    rwa [h2o, one_mul] at hprod
  ext x y
  simp only [syrTransMat, Matrix.of_apply]
  have hpart : Finset.Icc 1 (m * o) =
      (Finset.Icc 1 o).biUnion (fun r => (Finset.range m).image (fun q => r + q * o)) := by
    ext v
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hv
      refine ⟨(v - 1) % o + 1, ⟨by omega, Nat.lt_of_lt_of_le (Nat.mod_lt _ ho) (le_refl o)⟩,
        (v - 1) / o, ?_, ?_⟩
      · have : v - 1 < m * o := by omega
        exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact this)
      · have hd := Nat.div_add_mod (v - 1) o
        calc ((v - 1) % o + 1) + ((v - 1) / o) * o
            = (o * ((v - 1) / o) + (v - 1) % o) + 1 := by ring
          _ = (v - 1) + 1 := by rw [hd]
          _ = v := Nat.sub_add_cancel hv.1
    · rintro ⟨r, ⟨hr1, hro⟩, q, hqm, rfl⟩
      constructor
      · omega
      · have hq1 : q + 1 ≤ m := hqm
        calc r + q * o ≤ o + q * o := Nat.add_le_add_right hro _
          _ = (q + 1) * o := by ring
          _ ≤ m * o := Nat.mul_le_mul_right o hq1
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_Icc.mp hr
    rw [Finset.sum_image]
    · have hcond : ∀ q ∈ Finset.range m,
          (if (a * x + s) * (2 : ZMod p)⁻¹ ^ (r + q * o) = y then dyadWt (m * o) (r + q * o) else 0) =
            if (a * x + s) * (2 : ZMod p)⁻¹ ^ r = y then dyadWt (m * o) (r + q * o) else 0 := by
        intro q _
        have hpow_eq : (2 : ZMod p)⁻¹ ^ (r + q * o) = (2 : ZMod p)⁻¹ ^ r := by
          rw [pow_add, mul_comm q o, pow_mul, hinv_o, one_pow, mul_one]
        rw [hpow_eq]
      rw [Finset.sum_congr rfl hcond]
      by_cases hc : (a * x + s) * (2 : ZMod p)⁻¹ ^ r = y
      · simp only [hc, ↓reduceIte]
        exact dyadWt_block_sum ho hm hr'.1 hr'.2
      · simp [hc]
    · intro q₁ _ q₂ _ heq
      have hdiv : (r + q₁ * o - 1) / o = (r + q₂ * o - 1) / o := congrArg (fun t => (t - 1) / o) heq
      have hr0 : r - 1 < o := by omega
      have h1 : (r + q₁ * o - 1) / o = q₁ := by
        have hsum1 : r + q₁ * o - 1 = (r - 1) + o * q₁ := by rw [mul_comm q₁ o]; omega
        rw [hsum1, Nat.add_mul_div_left _ _ ho, Nat.div_eq_of_lt hr0, zero_add]
      have h2 : (r + q₂ * o - 1) / o = q₂ := by
        have hsum2 : r + q₂ * o - 1 = (r - 1) + o * q₂ := by rw [mul_comm q₂ o]; omega
        rw [hsum2, Nat.add_mul_div_left _ _ ho, Nat.div_eq_of_lt hr0, zero_add]
      omega
  · intro r₁ hr₁ r₂ hr₂ hne
    refine Finset.disjoint_left.mpr fun v hv1 hv2 => ?_
    rcases Finset.mem_image.mp hv1 with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨q₂, _, heq⟩
    have h1 := Finset.mem_Icc.mp hr₁
    have h2 := Finset.mem_Icc.mp hr₂
    have hm1 : (r₁ + q₁ * o - 1) % o = r₁ - 1 := by
      rw [show r₁ + q₁ * o - 1 = (r₁ - 1) + q₁ * o by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have hm2 : (r₂ + q₂ * o - 1) % o = r₂ - 1 := by
      rw [show r₂ + q₂ * o - 1 = (r₂ - 1) + q₂ * o by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [heq, hm1] at hm2
    exact hne (by omega)

theorem syrCentMat_periodic_of_two_pow_eq_one {p o : ℕ} [NeZero p] (ho : 0 < o)
    (h2o : (2 : ZMod p) ^ o = 1) (a s : ZMod p) {m : ℕ} (hm : 0 < m) :
    syrCentMat p a s (m * o) = syrCentMat p a s o := by
  unfold syrCentMat
  rw [syrTransMat_periodic_of_two_pow_eq_one ho h2o a s hm]

private theorem syrTransMat_tendsto_period {p o : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ho : 0 < o) (h2o : (2 : ZMod p) ^ o = 1) {a : ZMod p} (ha : a ≠ 0) (s : ZMod p)
    (x y : ZMod p) :
    Filter.Tendsto (fun L => syrTransMat p a s L x y) Filter.atTop
      (nhds (syrTransMat p a s o x y)) := by
  have hbound : ∀ L : ℕ, o ≤ L →
      |syrTransMat p a s L x y - syrTransMat p a s o x y| ≤
        2 * ((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
    intro L hLo
    let q := L / o
    let rem := L % o
    have hq_pos : 0 < q := Nat.div_pos hLo ho
    have hL_eq : L = q * o + rem := by
      have h := Nat.div_add_mod L o
      dsimp only [q, rem]
      rw [mul_comm (L / o) o]
      exact h.symm
    have hrem_lt : rem < o := Nat.mod_lt L ho
    have hL_pos : 0 < L := lt_of_lt_of_le ho hLo
    have h1lL : 1 < 2 ^ L := Nat.one_lt_pow hL_pos.ne' (by norm_num)
    have h1lqo : 1 < 2 ^ (q * o) := Nat.one_lt_pow (Nat.mul_pos hq_pos ho).ne' (by norm_num)
    have hdL_pos : (0 : ℝ) < ((2 ^ L - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ L - 1)
    have hsplit : Finset.Icc 1 L = Finset.Icc 1 (q * o) ∪ Finset.Icc (q * o + 1) L := by
      ext v; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q * o)) (Finset.Icc (q * o + 1) L) := by
      refine Finset.disjoint_left.mpr fun v h1 h2 => ?_
      have := Finset.mem_Icc.mp h1
      have := Finset.mem_Icc.mp h2
      omega
    let term : ℕ → ℝ := fun v =>
      if (a * x + s) * (2 : ZMod p)⁻¹ ^ v = y then dyadWt L v else 0
    have hsumL : syrTransMat p a s L x y =
        (∑ v ∈ Finset.Icc 1 (q * o), term v) + ∑ v ∈ Finset.Icc (q * o + 1) L, term v := by
      unfold syrTransMat
      simp only [Matrix.of_apply]
      rw [hsplit, Finset.sum_union hdisj]
    let α : ℝ := ((2 ^ rem : ℕ) : ℝ) * ((2 ^ (q * o) - 1 : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)
    have hhead :
        (∑ v ∈ Finset.Icc 1 (q * o), term v) = α * syrTransMat p a s (q * o) x y := by
      unfold syrTransMat
      simp only [Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := Finset.mem_Icc.mp hv
      dsimp only [term]
      split_ifs
      · unfold dyadWt α
        have hexp : L - v = rem + (q * o - v) := by omega
        have hpow : ((2 ^ (L - v) : ℕ) : ℝ) = ((2 ^ rem : ℕ) : ℝ) * ((2 ^ (q * o - v) : ℕ) : ℝ) := by
          rw [hexp, pow_add]; push_cast; rfl
        rw [hpow]
        have hdqo : ((2 ^ (q * o) - 1 : ℕ) : ℝ) ≠ 0 := by
          exact_mod_cast (by omega : 2 ^ (q * o) - 1 ≠ 0)
        field_simp [hdL_pos.ne', hdqo]
      · simp
    rw [syrTransMat_periodic_of_two_pow_eq_one ho h2o a s hq_pos] at hhead
    have htail_nonneg : 0 ≤ ∑ v ∈ Finset.Icc (q * o + 1) L, term v := by
      refine Finset.sum_nonneg fun v _ => ?_
      dsimp only [term]
      split_ifs
      · exact dyadWt_nonneg L v
      · exact le_rfl
    have htail_le :
        (∑ v ∈ Finset.Icc (q * o + 1) L, term v) ≤ ∑ v ∈ Finset.Icc (q * o + 1) L, dyadWt L v := by
      refine Finset.sum_le_sum fun v _ => ?_
      dsimp only [term]
      split_ifs
      · exact le_rfl
      · exact dyadWt_nonneg L v
    have hdyad_sum :
        (∑ v ∈ Finset.Icc (q * o + 1) L, dyadWt L v) = 1 - α := by
      have hhead_wt : (∑ v ∈ Finset.Icc 1 (q * o), dyadWt L v) = α := by
        have hsum_qo := sum_dyadWt (Nat.mul_pos hq_pos ho)
        calc ∑ v ∈ Finset.Icc 1 (q * o), dyadWt L v
            = ∑ v ∈ Finset.Icc 1 (q * o), α * dyadWt (q * o) v := by
              refine Finset.sum_congr rfl fun v hv => ?_
              have hv' := Finset.mem_Icc.mp hv
              unfold dyadWt α
              have hexp : L - v = rem + (q * o - v) := by omega
              have hpow : ((2 ^ (L - v) : ℕ) : ℝ) = ((2 ^ rem : ℕ) : ℝ) * ((2 ^ (q * o - v) : ℕ) : ℝ) := by
                rw [hexp, pow_add]; push_cast; rfl
              rw [hpow]
              have hdqo : ((2 ^ (q * o) - 1 : ℕ) : ℝ) ≠ 0 := by
                exact_mod_cast (by omega : 2 ^ (q * o) - 1 ≠ 0)
              field_simp [hdL_pos.ne', hdqo]
          _ = α * ∑ v ∈ Finset.Icc 1 (q * o), dyadWt (q * o) v := (Finset.mul_sum _ _ _).symm
          _ = α := by rw [hsum_qo, mul_one]
      have htot := sum_dyadWt hL_pos
      rw [hsplit, Finset.sum_union hdisj, hhead_wt] at htot
      linarith
    have hα_sub : 1 - α = ((2 ^ rem - 1 : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      dsimp only [α]
      have h1rem : 1 ≤ 2 ^ rem := Nat.one_le_pow rem 2 (by decide)
      have hnum : 2 ^ rem * (2 ^ (q * o) - 1) + (2 ^ rem - 1) = 2 ^ L - 1 := by
        have h1qo : 1 ≤ 2 ^ (q * o) := Nat.one_le_pow (q * o) 2 (by decide)
        zify [h1rem, h1qo, le_of_lt h1lL]
        have hpowL : (2 : ℤ) ^ L = (2 : ℤ) ^ rem * (2 : ℤ) ^ (q * o) := by
          rw [hL_eq, add_comm, pow_add]
        linarith
      have hcast :
          ((2 ^ rem : ℕ) : ℝ) * ((2 ^ (q * o) - 1 : ℕ) : ℝ) + ((2 ^ rem - 1 : ℕ) : ℝ) =
            ((2 ^ L - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnum
      field_simp [hdL_pos.ne']
      linarith
    have htail_ub : ∑ v ∈ Finset.Icc (q * o + 1) L, term v ≤ ((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      have h1ma_le : 1 - α ≤ ((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
        rw [hα_sub]
        refine div_le_div_of_nonneg_right ?_ hdL_pos.le
        have hle : 2 ^ rem - 1 ≤ 2 ^ o := le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) hrem_lt.le)
        exact_mod_cast hle
      exact (htail_le.trans hdyad_sum.le).trans h1ma_le
    have h1ma_nn : 0 ≤ 1 - α := by
      rw [hα_sub]
      positivity
    have h1ma_le : 1 - α ≤ ((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by
      rw [hα_sub]
      refine div_le_div_of_nonneg_right ?_ hdL_pos.le
      have hle : 2 ^ rem - 1 ≤ 2 ^ o := le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by decide) hrem_lt.le)
      exact_mod_cast hle
    have ho_entry_nn : 0 ≤ syrTransMat p a s o x y := syrTransMat_nonneg p a s o x y
    have ho_entry_le : syrTransMat p a s o x y ≤ 1 := by
      have hrow := (syrTransMat_doublyStochastic hp2 ha s ho).1 x
      have hsin := Finset.single_le_sum (fun y' _ => syrTransMat_nonneg p a s o x y') (Finset.mem_univ y)
      linarith
    have hprod_nn : 0 ≤ (1 - α) * syrTransMat p a s o x y := mul_nonneg h1ma_nn ho_entry_nn
    have hprod_le : (1 - α) * syrTransMat p a s o x y ≤ 1 - α := mul_le_of_le_one_right h1ma_nn ho_entry_le
    rw [hsumL, hhead]
    have hdiff_eq :
        α * syrTransMat p a s o x y + (∑ v ∈ Finset.Icc (q * o + 1) L, term v) - syrTransMat p a s o x y =
          (∑ v ∈ Finset.Icc (q * o + 1) L, term v) - (1 - α) * syrTransMat p a s o x y := by
      ring
    have hD_nn : 0 ≤ ((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) := by positivity
    have h2D : 2 * ((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) =
        2 * (((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ)) := by ring
    rw [hdiff_eq, h2D, abs_le]
    constructor <;> linarith
  have hzero : Filter.Tendsto (fun L : ℕ => 2 * ((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hpow0 : Filter.Tendsto (fun L : ℕ => (1 / 2 : ℝ) ^ L) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hhalf_eq : ∀ L : ℕ, 1 ≤ L →
        2 * ((2 ^ o : ℕ) : ℝ) / ((2 ^ L - 1 : ℕ) : ℝ) ≤
          4 * ((2 ^ o : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L := by
      intro L hL
      have h1lL : 1 < 2 ^ L := Nat.one_lt_pow (by omega) (by norm_num)
      have hsub : ((2 ^ L - 1 : ℕ) : ℝ) = (2 : ℝ) ^ L - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ L)]; norm_num
      have hhalfL : (2 : ℝ) ^ (L - 1) ≤ (2 : ℝ) ^ L - 1 := by
        have hpow : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hL]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (L - 1) := by exact_mod_cast Nat.one_le_pow (L - 1) 2 (by decide)
        linarith
      have hden_pos : 0 < (2 : ℝ) ^ L - 1 := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (L - 1) by exact_mod_cast Nat.one_le_pow (L - 1) 2 (by decide)]
      have h2L_eq : (2 : ℝ) ^ (L - 1) = (2 : ℝ) ^ L / 2 := by
        have hpow : (2 : ℝ) ^ L = 2 * (2 : ℝ) ^ (L - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hL]
        linarith
      rw [hsub]
      calc 2 * ((2 ^ o : ℕ) : ℝ) / ((2 : ℝ) ^ L - 1)
          ≤ 2 * ((2 ^ o : ℕ) : ℝ) / ((2 : ℝ) ^ L / 2) := by
            refine div_le_div_of_nonneg_left (by positivity) ?_ (by linarith)
            positivity
        _ = 4 * ((2 ^ o : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L := by
            rw [one_div, inv_pow]; field_simp; ring
    have htop0 : Filter.Tendsto (fun L : ℕ => 4 * ((2 ^ o : ℕ) : ℝ) * (1 / 2 : ℝ) ^ L)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul hpow0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop0 ?_ ?_
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun L hL => ?_⟩
      positivity
    · rw [Filter.eventually_atTop]
      exact ⟨1, hhalf_eq⟩
  have hnorm_zero : Filter.Tendsto (fun L : ℕ => |syrTransMat p a s L x y - syrTransMat p a s o x y|)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · exact Filter.Eventually.of_forall (fun _ => abs_nonneg _)
    · rw [Filter.eventually_atTop]
      exact ⟨o, hbound⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using hnorm_zero

private theorem finset_sum_tendsto {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ → ℝ) (g : ι → ℝ) (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Exact asymptotic convergence: for every odd prime `p`, `o > 0` with `(2 : ZMod p) ^ o = 1`,
and `a ≠ 0`, `Tr(C_p(a, s, L)^2) → Tr(C_p(a, s, o)^2)` as `L → ∞`. -/
theorem trace_syrCentMat_sq_tendsto {p o : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ho : 0 < o) (h2o : (2 : ZMod p) ^ o = 1) {a : ZMod p} (ha : a ≠ 0) (s : ZMod p) :
    Filter.Tendsto (fun L => Matrix.trace (syrCentMat p a s L ^ 2)) Filter.atTop
      (nhds (Matrix.trace (syrCentMat p a s o ^ 2))) := by
  have hev : ∀ᶠ L in Filter.atTop,
      Matrix.trace (syrCentMat p a s L ^ 2) =
        (∑ x : ZMod p, ∑ y : ZMod p, syrTransMat p a s L x y * syrTransMat p a s L y x) - 1 := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun L hL => ?_⟩
    rw [trace_syrCentMat_sq_eq hp2 ha s hL, pow_two]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hlim :
      Filter.Tendsto
        (fun L => (∑ x : ZMod p, ∑ y : ZMod p, syrTransMat p a s L x y * syrTransMat p a s L y x) - 1)
        Filter.atTop
        (nhds ((∑ x : ZMod p, ∑ y : ZMod p, syrTransMat p a s o x y * syrTransMat p a s o y x) - 1)) := by
    refine Filter.Tendsto.sub ?_ tendsto_const_nhds
    refine finset_sum_tendsto Finset.univ _ _ fun x _ => finset_sum_tendsto Finset.univ _ _ fun y _ => ?_
    exact (syrTransMat_tendsto_period hp2 ho h2o ha s x y).mul
      (syrTransMat_tendsto_period hp2 ho h2o ha s y x)
  have htarget :
      Matrix.trace (syrCentMat p a s o ^ 2) =
        (∑ x : ZMod p, ∑ y : ZMod p, syrTransMat p a s o x y * syrTransMat p a s o y x) - 1 := by
    rw [trace_syrCentMat_sq_eq hp2 ha s ho, pow_two]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [htarget]
  exact hlim.congr' (hev.mono fun _ h => h.symm)

private theorem sum_linear_half_pow (M n : ℕ) :
    ∑ k ∈ Finset.range n, ((M + k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k =
      2 * ((M : ℝ) + 1) - (2 * ((M + n : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      rw [pow_succ]
      ring

private theorem sum_linear_half_pow_le (M n : ℕ) :
    ∑ k ∈ Finset.range n, ((M + k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 * ((M : ℝ) + 1) := by
  rw [sum_linear_half_pow M n]
  have hnn : 0 ≤ (2 * ((M + n : ℕ) : ℝ) + 2) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

/-- Non-wraparound diagonal resonance band `{(v₁, v₂) ∈ Icc 1 L × Icc 1 L | v₁ + v₂ = 2 * v}`. -/
def resBand (L v : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun uv => uv.1 + uv.2 = 2 * v)

/-- Wraparound complement `(Icc 1 L × Icc 1 L) \ resBand L v`. -/
def wrapBand (L v : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 L ×ˢ Finset.Icc 1 L).filter (fun uv => uv.1 + uv.2 ≠ 2 * v)

private theorem sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s.biUnion t, f a) ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp only [Finset.biUnion_insert, Finset.sum_insert hi]
      have hunion : (∑ a ∈ t i ∪ s.biUnion t, f a) ≤
          (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
        have hsd : ∑ a ∈ (t i ∪ s.biUnion t) \ t i, f a ≤ ∑ a ∈ s.biUnion t, f a :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => by
            rcases Finset.mem_sdiff.mp ha with ⟨hu, hn⟩
            exact (Finset.mem_union.mp hu).resolve_left hn) (fun a _ _ => hf a)
        have hadd := Finset.sum_sdiff (Finset.subset_union_left : t i ⊆ t i ∪ s.biUnion t) (f := f)
        linarith
      exact hunion.trans (add_le_add (le_refl _) ih)

private theorem resBand_card {L v : ℕ} (hv : 1 ≤ v) (hL : 2 * v ≤ L) :
    (resBand L v).card = 2 * v - 1 := by
  have h1 : (Finset.Icc 1 (2 * v - 1)).card = 2 * v - 1 := by simp [Nat.card_Icc]
  rw [← h1]
  refine (Finset.card_bij (fun (t : ℕ) _ => (t, 2 * v - t)) ?_ ?_ ?_).symm
  · intro t ht
    have ht' := Finset.mem_Icc.mp ht
    simp only [resBand, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨ht'.1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
  · intro a _ b _ hab
    exact (Prod.ext_iff.mp hab).1
  · intro uv huv
    simp only [resBand, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv
    exact ⟨uv.1, Finset.mem_Icc.mpr ⟨huv.1.1.1, by omega⟩, Prod.ext rfl (by omega)⟩

private theorem dyadWt_mul_of_add_eq {L v₁ v₂ v : ℕ} (hv₁ : v₁ ≤ L) (hv₂ : v₂ ≤ L) (hv : v ≤ L)
    (hadd : v₁ + v₂ = 2 * v) :
    dyadWt L v₁ * dyadWt L v₂ = dyadWt L v ^ 2 := by
  unfold dyadWt
  rw [pow_two, div_mul_div_comm, div_mul_div_comm]
  congr 1
  norm_cast
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- Exact finite-`L` resonance-band isolation + exponential wraparound bound for `a = ±2^v (mod p)`:
- `a = +2^v` zeroes all `(2 * v - 1)` resonance pairs `v₁ + v₂ = 2 * v`, yielding
  `-(2 * v - 1) * dyadWt L v ^ 2` (`→ -(2 * v - 1) / 4 ^ v`).
- `a = -2^v` flips `(v, v)` to `p` fixed points, yielding `(p - (2 * v - 1)) * dyadWt L v ^ 2`
  (`→ (p - (2 * v - 1)) / 4 ^ v`).
- When `2 * v ≤ orderOf (2 : (ZMod p)ˣ)`, every nonzero wraparound pair satisfies
  `2 * v + orderOf (2 : (ZMod p)ˣ) ≤ v₁ + v₂`, bounding `|wrapRem| ≤ 8 * p * (2v + o + 1) / 2^{2v + o}`! -/
theorem trace_syrCentMat_sq_band_isolation {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {v L : ℕ} (hv : 1 ≤ v) (hL : 2 * v ≤ L) :
    let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr
        (fun hd => hp2 ((Nat.dvd_prime Fact.out).mp hd |>.resolve_left (by decide)).symm))
    let o := orderOf u2
    2 * v ≤ o →
    (∀ a : ZMod p, a ≠ 0 →
      Matrix.trace (syrCentMat p a 1 L ^ 2) =
        (∑ uv ∈ resBand L v, dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1)) +
        (∑ uv ∈ wrapBand L v, dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1))) ∧
    (∑ uv ∈ resBand L v,
        dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p (-(2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1) =
      ((p : ℝ) - (2 * v - 1 : ℝ)) * dyadWt L v ^ 2) ∧
    (∑ uv ∈ resBand L v,
        dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p ((2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1) =
      -((2 * v - 1 : ℝ)) * dyadWt L v ^ 2) ∧
    (∀ a ∈ ({-(2 : ZMod p) ^ v, (2 : ZMod p) ^ v} : Set (ZMod p)),
      |∑ uv ∈ wrapBand L v, dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1)| ≤
        8 * (p : ℝ) * ((2 * v + o + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * v + o)) := by
  intro u2 o h2vo
  have hp : p.Prime := Fact.out
  have hLpos : 0 < L := by omega
  have hu2_val : (u2 : ZMod p) = (2 : ZMod p) := by simp [u2]
  have h2_ne : (2 : ZMod p) ≠ 0 := by rw [← hu2_val]; exact u2.ne_zero
  have ho_pos : 0 < o := orderOf_pos u2
  have hpow_ne_one : ∀ k : ℕ, 0 < k → k < o → (2 : ZMod p) ^ k ≠ 1 := by
    intro k hk0 hko hpow
    have hu : u2 ^ k = 1 := Units.ext (by simp [hu2_val, hpow])
    have hdvd : o ∣ k := orderOf_dvd_of_pow_eq_one hu
    exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hko)
  have hdecomp : ∀ a : ZMod p, a ≠ 0 →
      Matrix.trace (syrCentMat p a 1 L ^ 2) =
        (∑ uv ∈ resBand L v, dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1)) +
        (∑ uv ∈ wrapBand L v, dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1)) := by
    intro a ha
    rw [trace_syrCentMat_sq_pairSum hp2 ha 1 hLpos, ← Finset.sum_product']
    have hsplit : Finset.Icc 1 L ×ˢ Finset.Icc 1 L = resBand L v ∪ wrapBand L v := by
      ext uv
      simp only [resBand, wrapBand, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint (resBand L v) (wrapBand L v) := by
      refine Finset.disjoint_left.mpr fun uv h1 h2 => ?_
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hsplit, Finset.sum_union hdisj]
  have hneg_band :
      ∑ uv ∈ resBand L v,
        dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p (-(2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1) =
      ((p : ℝ) - (2 * v - 1 : ℝ)) * dyadWt L v ^ 2 := by
    have hmem_vv : (v, v) ∈ resBand L v := by
      simp only [resBand, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hv, by omega⟩, ⟨hv, by omega⟩⟩, by omega⟩
    have hterm : ∀ uv ∈ resBand L v,
        dyadWt L uv.1 * dyadWt L uv.2 *
            ((affinePairCnt p (-(2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1) =
          (if uv = (v, v) then (p : ℝ) * dyadWt L v ^ 2 else 0) - dyadWt L v ^ 2 := by
      intro uv huv
      have huv' := Finset.mem_filter.mp huv
      have huv_icc := Finset.mem_product.mp huv'.1
      have huv1 := (Finset.mem_Icc.mp huv_icc.1).1
      have huv1L := (Finset.mem_Icc.mp huv_icc.1).2
      have huv2L := (Finset.mem_Icc.mp huv_icc.2).2
      have hadd : uv.1 + uv.2 = 2 * v := huv'.2
      have hwt := dyadWt_mul_of_add_eq huv1L huv2L (by omega) hadd
      rw [hwt]
      unfold affinePairCnt
      have ha2 : (2 : ZMod p) ^ (uv.1 + uv.2) = (-(2 : ZMod p) ^ v) ^ 2 := by
        rw [hadd, neg_sq, mul_comm 2 v, pow_mul]
      simp only [ha2, ↓reduceIte, one_mul]
      have hzero : (-(2 : ZMod p) ^ v + (2 : ZMod p) ^ uv.1 = 0) ↔ uv = (v, v) := by
        constructor
        · intro hz
          have hpow : (2 : ZMod p) ^ uv.1 = (2 : ZMod p) ^ v := by linear_combination hz
          have hu : uv.1 = v := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hdiff : (2 : ZMod p) ^ (v - uv.1) = 1 := by
                have h2u_ne : (2 : ZMod p) ^ uv.1 ≠ 0 := pow_ne_zero _ h2_ne
                apply mul_right_cancel₀ h2u_ne
                rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), one_mul, hpow]
              exact hpow_ne_one (v - uv.1) (by omega) (by omega) hdiff
            · have hdiff : (2 : ZMod p) ^ (uv.1 - v) = 1 := by
                have h2v_ne : (2 : ZMod p) ^ v ≠ 0 := pow_ne_zero _ h2_ne
                apply mul_right_cancel₀ h2v_ne
                rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt), one_mul, hpow]
              exact hpow_ne_one (uv.1 - v) (by omega) (by omega) hdiff
          exact Prod.ext hu (by omega)
        · rintro rfl
          ring
      by_cases hvv : uv = (v, v)
      · have h0 : -(2 : ZMod p) ^ v + (2 : ZMod p) ^ uv.1 = 0 := hzero.mpr hvv
        rw [h0]; simp [hvv]; ring
      · have hn0 : -(2 : ZMod p) ^ v + (2 : ZMod p) ^ uv.1 ≠ 0 := fun h => hvv (hzero.mp h)
        simp only [hn0, ↓reduceIte, hvv]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, resBand_card hv hL,
      nsmul_eq_mul]
    have hvv_sum :
        (∑ uv ∈ resBand L v, if uv = (v, v) then (p : ℝ) * dyadWt L v ^ 2 else 0) =
          (p : ℝ) * dyadWt L v ^ 2 := by
      simp [Finset.sum_ite_eq', hmem_vv]
    rw [hvv_sum]
    have hcard_cast : ((2 * v - 1 : ℕ) : ℝ) = (2 * v - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * v)]
      push_cast; ring
    rw [hcard_cast]; ring
  have hpos_band :
      ∑ uv ∈ resBand L v,
        dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p ((2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1) =
      -((2 * v - 1 : ℝ)) * dyadWt L v ^ 2 := by
    have hterm : ∀ uv ∈ resBand L v,
        dyadWt L uv.1 * dyadWt L uv.2 *
            ((affinePairCnt p ((2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1) =
          - dyadWt L v ^ 2 := by
      intro uv huv
      have huv' := Finset.mem_filter.mp huv
      have huv_icc := Finset.mem_product.mp huv'.1
      have huv1 := (Finset.mem_Icc.mp huv_icc.1).1
      have huv1L := (Finset.mem_Icc.mp huv_icc.1).2
      have huv2 := (Finset.mem_Icc.mp huv_icc.2).1
      have huv2L := (Finset.mem_Icc.mp huv_icc.2).2
      have hadd : uv.1 + uv.2 = 2 * v := huv'.2
      have hwt := dyadWt_mul_of_add_eq huv1L huv2L (by omega) hadd
      rw [hwt]
      unfold affinePairCnt
      have ha2 : (2 : ZMod p) ^ (uv.1 + uv.2) = ((2 : ZMod p) ^ v) ^ 2 := by
        rw [hadd, mul_comm 2 v, pow_mul]
      simp only [ha2, ↓reduceIte, one_mul]
      have hn0 : (2 : ZMod p) ^ v + (2 : ZMod p) ^ uv.1 ≠ 0 := by
        intro hz
        rcases lt_trichotomy uv.1 v with hlt | rfl | hgt
        · have hneg1 : (2 : ZMod p) ^ (v - uv.1) = -1 := by
            have h2u_ne : (2 : ZMod p) ^ uv.1 ≠ 0 := pow_ne_zero _ h2_ne
            apply mul_right_cancel₀ h2u_ne
            calc (2 : ZMod p) ^ (v - uv.1) * (2 : ZMod p) ^ uv.1
                = (2 : ZMod p) ^ v := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
              _ = -(2 : ZMod p) ^ uv.1 := by linear_combination hz
              _ = -1 * (2 : ZMod p) ^ uv.1 := by ring
          have h1 : (2 : ZMod p) ^ (2 * (v - uv.1)) = 1 := by
            rw [mul_comm 2 (v - uv.1), pow_mul, hneg1]; norm_num
          have hdiff_pos : 0 < 2 * (v - uv.1) := by omega
          have hdiff_lt : 2 * (v - uv.1) < o := by omega
          exact hpow_ne_one (2 * (v - uv.1)) hdiff_pos hdiff_lt h1
        · have h2p : (2 : ZMod p) * (2 : ZMod p) ^ uv.1 = 0 := by linear_combination hz
          rcases mul_eq_zero.mp h2p with h20 | hp0
          · exact h2_ne h20
          · exact (pow_ne_zero uv.1 h2_ne) hp0
        · have hneg1 : (2 : ZMod p) ^ (uv.1 - v) = -1 := by
            have h2v_ne : (2 : ZMod p) ^ v ≠ 0 := pow_ne_zero _ h2_ne
            apply mul_right_cancel₀ h2v_ne
            calc (2 : ZMod p) ^ (uv.1 - v) * (2 : ZMod p) ^ v
                = (2 : ZMod p) ^ uv.1 := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt)]
              _ = -(2 : ZMod p) ^ v := by linear_combination hz
              _ = -1 * (2 : ZMod p) ^ v := by ring
          have h1 : (2 : ZMod p) ^ (2 * (uv.1 - v)) = 1 := by
            rw [mul_comm 2 (uv.1 - v), pow_mul, hneg1]; norm_num
          have hdiff_pos : 0 < 2 * (uv.1 - v) := by omega
          have hdiff_lt : 2 * (uv.1 - v) < o := by omega
          exact hpow_ne_one (2 * (uv.1 - v)) hdiff_pos hdiff_lt h1
      simp only [hn0, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, resBand_card hv hL, nsmul_eq_mul]
    have hcard_cast : ((2 * v - 1 : ℕ) : ℝ) = (2 * v - 1 : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * v)]; push_cast; ring
    rw [hcard_cast]; ring
  have hwrap_bound :
      ∀ a ∈ ({-(2 : ZMod p) ^ v, (2 : ZMod p) ^ v} : Set (ZMod p)),
        |∑ uv ∈ wrapBand L v, dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1)| ≤
          8 * (p : ℝ) * ((2 * v + o + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (2 * v + o) := by
    intro a ha_mem
    have ha2 : a ^ 2 = (2 : ZMod p) ^ (2 * v) := by
      rcases ha_mem with rfl | rfl
      · rw [neg_sq, mul_comm 2 v, pow_mul]
      · rw [mul_comm 2 v, pow_mul]
    let actWrap := (wrapBand L v).filter (fun uv => 2 * v + o ≤ uv.1 + uv.2)
    have hfilt_eq :
        ∑ uv ∈ wrapBand L v,
            dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1) =
          ∑ uv ∈ actWrap,
            dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro uv huv hnot
      have huv_icc := Finset.mem_product.mp (Finset.mem_filter.mp huv).1
      have huv1_pos : 1 ≤ uv.1 := (Finset.mem_Icc.mp huv_icc.1).1
      have huv2_pos : 1 ≤ uv.2 := (Finset.mem_Icc.mp huv_icc.2).1
      have hne_sum : uv.1 + uv.2 ≠ 2 * v := (Finset.mem_filter.mp huv).2
      have hlt_o : uv.1 + uv.2 < 2 * v + o := by
        by_contra hge
        exact hnot (Finset.mem_filter.mpr ⟨huv, Nat.not_lt.mp hge⟩)
      have hpow_ne : (2 : ZMod p) ^ (uv.1 + uv.2) ≠ a ^ 2 := by
        rw [ha2]
        intro hpow
        rcases lt_or_gt_of_ne hne_sum with hlt | hgt
        · have h1 : (2 : ZMod p) ^ (2 * v - (uv.1 + uv.2)) = 1 := by
            have hne0 : (2 : ZMod p) ^ (uv.1 + uv.2) ≠ 0 := pow_ne_zero _ h2_ne
            apply mul_right_cancel₀ hne0
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hlt), one_mul, hpow]
          exact hpow_ne_one (2 * v - (uv.1 + uv.2)) (by omega) (by omega) h1
        · have h1 : (2 : ZMod p) ^ (uv.1 + uv.2 - 2 * v) = 1 := by
            have hne0 : (2 : ZMod p) ^ (2 * v) ≠ 0 := pow_ne_zero _ h2_ne
            apply mul_right_cancel₀ hne0
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hgt), one_mul, hpow]
          exact hpow_ne_one (uv.1 + uv.2 - 2 * v) (by omega) (by omega) h1
      unfold affinePairCnt
      simp [hpow_ne]
    rw [hfilt_eq]
    have htri :
        |∑ uv ∈ actWrap, dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1)| ≤
          ∑ uv ∈ actWrap, |dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_le : ∀ uv ∈ actWrap,
        |dyadWt L uv.1 * dyadWt L uv.2 * ((affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1)| ≤
          4 * (p : ℝ) * (1 / 2 : ℝ) ^ (uv.1 + uv.2) := by
      intro uv huv
      have huv_wrap := (Finset.mem_filter.mp huv).1
      have huv_icc := Finset.mem_product.mp (Finset.mem_filter.mp huv_wrap).1
      have hv1L : uv.1 ≤ L := (Finset.mem_Icc.mp huv_icc.1).2
      have hv2L : uv.2 ≤ L := (Finset.mem_Icc.mp huv_icc.2).2
      have hv1_pos : 1 ≤ uv.1 := (Finset.mem_Icc.mp huv_icc.1).1
      have hv2_pos : 1 ≤ uv.2 := (Finset.mem_Icc.mp huv_icc.2).1
      have hwt_nn : 0 ≤ dyadWt L uv.1 * dyadWt L uv.2 :=
        mul_nonneg (dyadWt_nonneg L uv.1) (dyadWt_nonneg L uv.2)
      have hcnt_le : |(affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1| ≤ (p : ℝ) := by
        unfold affinePairCnt
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
        have hp_ge1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
        split_ifs
        · rw [abs_of_nonneg (by linarith)]; linarith
        · norm_num; exact hp.one_le
        · norm_num
      have hwt_le : dyadWt L uv.1 * dyadWt L uv.2 ≤ 4 * (1 / 2 : ℝ) ^ (uv.1 + uv.2) := by
        rw [dyadWt_eq_inv_two_pow_div hv1L hLpos, dyadWt_eq_inv_two_pow_div hv2L hLpos]
        have hden_ge : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ L := by
          have hle : (1 / 2 : ℝ) ^ L ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ L)
          linarith
        have hden_pos : 0 < 1 - (1 / 2 : ℝ) ^ L := by linarith
        have hsq_pos : 0 < (1 - (1 / 2 : ℝ) ^ L) ^ 2 := by positivity
        have hsq_ge : (1 / 4 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ L) ^ 2 := by nlinarith
        calc ((1 / 2 : ℝ) ^ uv.1 / (1 - (1 / 2 : ℝ) ^ L)) *
              ((1 / 2 : ℝ) ^ uv.2 / (1 - (1 / 2 : ℝ) ^ L))
            = (1 / 2 : ℝ) ^ (uv.1 + uv.2) / (1 - (1 / 2 : ℝ) ^ L) ^ 2 := by
              rw [div_mul_div_comm, ← pow_add, ← pow_two]
          _ ≤ (1 / 2 : ℝ) ^ (uv.1 + uv.2) / (1 / 4 : ℝ) := by
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_ge
          _ = 4 * (1 / 2 : ℝ) ^ (uv.1 + uv.2) := by ring
      rw [abs_mul, abs_of_nonneg hwt_nn]
      calc (dyadWt L uv.1 * dyadWt L uv.2) * |(affinePairCnt p a 1 uv.1 uv.2 : ℝ) - 1|
          ≤ (4 * (1 / 2 : ℝ) ^ (uv.1 + uv.2)) * (p : ℝ) :=
            mul_le_mul hwt_le hcnt_le (abs_nonneg _) (by positivity)
        _ = 4 * (p : ℝ) * (1 / 2 : ℝ) ^ (uv.1 + uv.2) := by ring
    let M := 2 * v + o
    have hact_sub :
        actWrap ⊆ (Finset.Icc M (2 * L)).biUnion
          (fun t => (Finset.Icc 1 t).image (fun u₁ => (u₁, t - u₁))) := by
      intro uv huv
      have huv_wrap := (Finset.mem_filter.mp huv).1
      have huv_icc := Finset.mem_product.mp (Finset.mem_filter.mp huv_wrap).1
      have huv1 := Finset.mem_Icc.mp huv_icc.1
      have huv2 := Finset.mem_Icc.mp huv_icc.2
      have hm_le : M ≤ uv.1 + uv.2 := (Finset.mem_filter.mp huv).2
      simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
      exact ⟨uv.1 + uv.2, ⟨hm_le, by omega⟩, uv.1, ⟨huv1.1, by omega⟩, Prod.ext rfl (by omega)⟩
    have hsum_le :
        (∑ uv ∈ actWrap, 4 * (p : ℝ) * (1 / 2 : ℝ) ^ (uv.1 + uv.2)) ≤
          ∑ t ∈ Finset.Icc M (2 * L), ((t : ℕ) : ℝ) * (4 * (p : ℝ) * (1 / 2 : ℝ) ^ t) := by
      calc (∑ uv ∈ actWrap, 4 * (p : ℝ) * (1 / 2 : ℝ) ^ (uv.1 + uv.2))
          ≤ ∑ uv ∈ (Finset.Icc M (2 * L)).biUnion
                (fun t => (Finset.Icc 1 t).image (fun u₁ => (u₁, t - u₁))),
              4 * (p : ℝ) * (1 / 2 : ℝ) ^ (uv.1 + uv.2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hact_sub (fun _ _ _ => by positivity)
        _ ≤ ∑ t ∈ Finset.Icc M (2 * L),
              ∑ uv ∈ (Finset.Icc 1 t).image (fun u₁ => (u₁, t - u₁)),
                4 * (p : ℝ) * (1 / 2 : ℝ) ^ (uv.1 + uv.2) :=
            sum_biUnion_le_nonneg (Finset.Icc M (2 * L)) _ _ (fun _ => by positivity)
        _ ≤ ∑ t ∈ Finset.Icc M (2 * L), ((t : ℕ) : ℝ) * (4 * (p : ℝ) * (1 / 2 : ℝ) ^ t) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht' := Finset.mem_Icc.mp ht
            have hconst : ∀ uv ∈ (Finset.Icc 1 t).image (fun u₁ => (u₁, t - u₁)),
                4 * (p : ℝ) * (1 / 2 : ℝ) ^ (uv.1 + uv.2) = 4 * (p : ℝ) * (1 / 2 : ℝ) ^ t := by
              intro uv huv
              rcases Finset.mem_image.mp huv with ⟨u₁, hu₁, rfl⟩
              have hu₁' := Finset.mem_Icc.mp hu₁
              rw [show u₁ + (t - u₁) = t by omega]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard : ((Finset.Icc 1 t).image (fun u₁ => (u₁, t - u₁))).card ≤ t := by
              calc ((Finset.Icc 1 t).image (fun u₁ => (u₁, t - u₁))).card
                  ≤ (Finset.Icc 1 t).card := Finset.card_image_le
                _ = t := by simp [Nat.card_Icc]
            exact_mod_cast hcard
    have htail_bound :
        (∑ t ∈ Finset.Icc M (2 * L), ((t : ℕ) : ℝ) * (4 * (p : ℝ) * (1 / 2 : ℝ) ^ t)) ≤
          8 * (p : ℝ) * ((M + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
      have hreidx :
          (∑ t ∈ Finset.Icc M (2 * L), ((t : ℕ) : ℝ) * (4 * (p : ℝ) * (1 / 2 : ℝ) ^ t)) =
            (4 * (p : ℝ) * (1 / 2 : ℝ) ^ M) *
              ∑ k ∈ Finset.range (2 * L + 1 - M), ((M + k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => t - M) ?_ ?_ ?_ ?_
        · intro t ht
          have ht' := Finset.mem_Icc.mp ht
          exact Finset.mem_range.mpr (by omega)
        · intro t₁ ht₁ t₂ ht₂ heq
          have ht₁' := Finset.mem_Icc.mp ht₁
          have ht₂' := Finset.mem_Icc.mp ht₂
          omega
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          exact ⟨M + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro t ht
          have ht' := Finset.mem_Icc.mp ht
          have hpow_t : (1 / 2 : ℝ) ^ t = (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (t - M) := by
            rw [← pow_add, Nat.add_sub_cancel' ht'.1]
          have ht_cast : ((t : ℕ) : ℝ) = ((M + (t - M) : ℕ) : ℝ) := by
            rw [Nat.add_sub_cancel' ht'.1]
          rw [hpow_t, ht_cast]
          ring
      rw [hreidx]
      have hle_lin := sum_linear_half_pow_le M (2 * L + 1 - M)
      calc (4 * (p : ℝ) * (1 / 2 : ℝ) ^ M) *
              ∑ k ∈ Finset.range (2 * L + 1 - M), ((M + k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k
          ≤ (4 * (p : ℝ) * (1 / 2 : ℝ) ^ M) * (2 * ((M : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hle_lin (by positivity)
        _ = 8 * (p : ℝ) * ((M + 1 : ℕ) : ℝ) / (2 : ℝ) ^ M := by
            push_cast; rw [one_div, inv_pow]; ring
    exact (htri.trans (Finset.sum_le_sum hterm_le)).trans (hsum_le.trans htail_bound)
  exact ⟨hdecomp, hneg_band, hpos_band, hwrap_bound⟩

/-- **Asymptotic `L → ∞` Resonance-Band Gap (`[FD1] + [FE1] + [FF1]`)**:
On the `(2 * v - 1)` resonance pairs `v₁ + v₂ = 2 * v`, the `a = -2^v` and `a = +2^v` trace
contributions converge to `((p : ℝ) - (2 * v - 1 : ℝ)) / 4 ^ v` and `-(2 * v - 1 : ℝ) / 4 ^ v`,
with exact gap `(p : ℝ) * dyadWt L v ^ 2 → (p : ℝ) / 4 ^ v`! -/
theorem asymptotic_neg_pos_two_pow_trace_gap {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {v : ℕ} (hv : 1 ≤ v) :
    let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr
        (fun hd => hp2 ((Nat.dvd_prime Fact.out).mp hd |>.resolve_left (by decide)).symm))
    2 * v ≤ orderOf u2 →
    Filter.Tendsto
        (fun L => ∑ uv ∈ resBand L v,
          dyadWt L uv.1 * dyadWt L uv.2 *
            ((affinePairCnt p (-(2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1))
        Filter.atTop (nhds (((p : ℝ) - (2 * v - 1 : ℝ)) / (4 : ℝ) ^ v)) ∧
      Filter.Tendsto
        (fun L => ∑ uv ∈ resBand L v,
          dyadWt L uv.1 * dyadWt L uv.2 *
            ((affinePairCnt p ((2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1))
        Filter.atTop (nhds (-(2 * v - 1 : ℝ) / (4 : ℝ) ^ v)) ∧
      Filter.Tendsto
        (fun L => (∑ uv ∈ resBand L v,
            dyadWt L uv.1 * dyadWt L uv.2 *
              ((affinePairCnt p (-(2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1)) -
          (∑ uv ∈ resBand L v,
            dyadWt L uv.1 * dyadWt L uv.2 *
              ((affinePairCnt p ((2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1)))
        Filter.atTop (nhds ((p : ℝ) / (4 : ℝ) ^ v)) := by
  intro u2 h2vo
  have hwsq : Filter.Tendsto (fun L => dyadWt L v ^ 2) Filter.atTop (nhds (1 / (4 : ℝ) ^ v)) := by
    have ht := (dyadWt_tendsto v).pow 2
    have h4 : ((1 / 2 : ℝ) ^ v) ^ 2 = 1 / (4 : ℝ) ^ v := by
      rw [← pow_mul, mul_comm v 2, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, one_div_pow]
    rwa [h4] at ht
  have hev_neg : ∀ᶠ L in Filter.atTop,
      (∑ uv ∈ resBand L v,
        dyadWt L uv.1 * dyadWt L uv.2 *
          ((affinePairCnt p (-(2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1)) =
        ((p : ℝ) - (2 * v - 1 : ℝ)) * dyadWt L v ^ 2 := by
    rw [Filter.eventually_atTop]
    exact ⟨2 * v, fun L hL => (trace_syrCentMat_sq_band_isolation hp2 hv hL h2vo).2.1⟩
  have hev_pos : ∀ᶠ L in Filter.atTop,
      (∑ uv ∈ resBand L v,
        dyadWt L uv.1 * dyadWt L uv.2 *
          ((affinePairCnt p ((2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1)) =
        -((2 * v - 1 : ℝ)) * dyadWt L v ^ 2 := by
    rw [Filter.eventually_atTop]
    exact ⟨2 * v, fun L hL => (trace_syrCentMat_sq_band_isolation hp2 hv hL h2vo).2.2.1⟩
  have hneg_t :
      Filter.Tendsto
        (fun L => ∑ uv ∈ resBand L v,
          dyadWt L uv.1 * dyadWt L uv.2 *
            ((affinePairCnt p (-(2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1))
        Filter.atTop (nhds (((p : ℝ) - (2 * v - 1 : ℝ)) / (4 : ℝ) ^ v)) := by
    have ht :
        Filter.Tendsto (fun L => ((p : ℝ) - (2 * v - 1 : ℝ)) * dyadWt L v ^ 2) Filter.atTop
          (nhds (((p : ℝ) - (2 * v - 1 : ℝ)) * (1 / (4 : ℝ) ^ v))) :=
      tendsto_const_nhds.mul hwsq
    have hlim : (((p : ℝ) - (2 * v - 1 : ℝ)) * (1 / (4 : ℝ) ^ v)) =
        ((p : ℝ) - (2 * v - 1 : ℝ)) / (4 : ℝ) ^ v := by ring
    rw [hlim] at ht
    exact ht.congr' (hev_neg.mono fun _ h => h.symm)
  have hpos_t :
      Filter.Tendsto
        (fun L => ∑ uv ∈ resBand L v,
          dyadWt L uv.1 * dyadWt L uv.2 *
            ((affinePairCnt p ((2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1))
        Filter.atTop (nhds (-(2 * v - 1 : ℝ) / (4 : ℝ) ^ v)) := by
    have ht :
        Filter.Tendsto (fun L => -((2 * v - 1 : ℝ)) * dyadWt L v ^ 2) Filter.atTop
          (nhds (-((2 * v - 1 : ℝ)) * (1 / (4 : ℝ) ^ v))) :=
      tendsto_const_nhds.mul hwsq
    have hlim : (-((2 * v - 1 : ℝ)) * (1 / (4 : ℝ) ^ v)) = -(2 * v - 1 : ℝ) / (4 : ℝ) ^ v := by
      ring
    rw [hlim] at ht
    exact ht.congr' (hev_pos.mono fun _ h => h.symm)
  refine ⟨hneg_t, hpos_t, ?_⟩
  have hsub := hneg_t.sub hpos_t
  have hlim_sub : ((p : ℝ) - (2 * v - 1 : ℝ)) / (4 : ℝ) ^ v - -(2 * v - 1 : ℝ) / (4 : ℝ) ^ v =
      (p : ℝ) / (4 : ℝ) ^ v := by ring
  rwa [hlim_sub] at hsub

private def pairNumZ (p o a r₁ r₂ : ℕ) : ℤ :=
  let wt : ℤ := ((2 ^ (o - r₁) * 2 ^ (o - r₂) : ℕ) : ℤ)
  if (2 ^ r₁ * 2 ^ r₂) % p = (a * a) % p then
    if (a + 2 ^ r₁) % p = 0 then wt * ((p : ℤ) - 1) else -wt
  else 0

private def exactPairSumZ (p o a : ℕ) : ℤ :=
  ∑ r₁ ∈ Finset.Icc 1 o, ∑ r₂ ∈ Finset.Icc 1 o, pairNumZ p o a r₁ r₂

private theorem trace_syrCentMat_sq_eq_exactPairSumZ {p o a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ho : 0 < o) (ha : (a : ZMod p) ≠ 0) :
    Matrix.trace (syrCentMat p (a : ZMod p) 1 o ^ 2) =
      (exactPairSumZ p o a : ℝ) / (((2 ^ o - 1 : ℕ) : ℝ) ^ 2) := by
  rw [trace_syrCentMat_sq_pairSum hp2 ha 1 ho]
  unfold exactPairSumZ
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  unfold dyadWt pairNumZ affinePairCnt
  have hm_iff : ((2 : ZMod p) ^ (r₁ + r₂) = (a : ZMod p) ^ 2) ↔
      (2 ^ r₁ * 2 ^ r₂) % p = (a * a) % p := by
    have hL : (2 : ZMod p) ^ (r₁ + r₂) = ((2 ^ r₁ * 2 ^ r₂ : ℕ) : ZMod p) := by
      push_cast; rw [pow_add]
    have hR : (a : ZMod p) ^ 2 = ((a * a : ℕ) : ZMod p) := by
      push_cast; rw [pow_two]
    rw [hL, hR, ZMod.natCast_eq_natCast_iff']
  have hc_iff : ((1 : ZMod p) * ((a : ZMod p) + (2 : ZMod p) ^ r₁) = 0) ↔
      (a + 2 ^ r₁) % p = 0 := by
    rw [one_mul]
    have hL : (a : ZMod p) + (2 : ZMod p) ^ r₁ = ((a + 2 ^ r₁ : ℕ) : ZMod p) := by push_cast; rfl
    have h0 : (0 : ZMod p) = ((0 : ℕ) : ZMod p) := by simp
    rw [hL, h0, ZMod.natCast_eq_natCast_iff']
    simp
  simp only [hm_iff, hc_iff]
  split_ifs
  · push_cast; ring
  · push_cast; ring
  · simp

private theorem trace_syrCenteredR_of_exactPair (p o a : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (ho : 0 < o) (h2o : (2 ^ o) % p = 1) (ha : a % p ≠ 0) (num : ℤ)
    (hnum : exactPairSumZ p o a = num) :
    Matrix.trace (syrCenteredR p a o ^ 2) = (num : ℝ) / (((2 ^ o - 1 : ℕ) : ℝ) ^ 2) ∧
      Filter.Tendsto (fun L => Matrix.trace (syrCentMat p (a : ZMod p) 1 L ^ 2)) Filter.atTop
        (nhds ((num : ℝ) / (((2 ^ o - 1 : ℕ) : ℝ) ^ 2))) := by
  have hp : Nat.Prime p := Fact.out
  have h2o_z : (2 : ZMod p) ^ o = 1 := by
    rw [show (2 : ZMod p) ^ o = ((2 ^ o : ℕ) : ZMod p) by push_cast; rfl,
      show (1 : ZMod p) = ((1 : ℕ) : ZMod p) by push_cast; rfl, ZMod.natCast_eq_natCast_iff']
    rw [h2o, Nat.mod_eq_of_lt hp.one_lt]
  have ha_z : (a : ZMod p) ≠ 0 := by
    intro h
    rw [show (0 : ZMod p) = ((0 : ℕ) : ZMod p) by simp, ZMod.natCast_eq_natCast_iff'] at h
    exact ha (by simpa using h)
  have htr : Matrix.trace (syrCenteredR p a o ^ 2) = (num : ℝ) / (((2 ^ o - 1 : ℕ) : ℝ) ^ 2) := by
    rw [← syrCentMat_eq_syrCenteredR]
    have h := trace_syrCentMat_sq_eq_exactPairSumZ (p := p) (o := o) (a := a) hp2 ho ha_z
    rwa [hnum] at h
  have htend := trace_syrCentMat_sq_tendsto (p := p) (o := o) hp2 ho h2o_z ha_z 1
  rw [syrCentMat_eq_syrCenteredR, htr] at htend
  exact ⟨htr, htend⟩

/-- **Exact Rational Verification for `v = 1, 2, 3` & `p = 31` Wraparound (`[FD1] + [FE1] + [FF1]`)**:
Certifies exact finite-period AND `L → ∞` asymptotic limits of `Tr(C_p(±2^v, 1, L)^2)` across:
- `v = 1`: `p = 5` (`o = 4`: `244/225` vs `-56/225`), `p = 11` (`o = 10`: `2619136/1046529` vs `-261632/1046529`),
- `v = 2`: `p = 17` (`o = 8`: `19088/21675` vs `-1344/7225`), `p = 29` (`o = 28`: `117093589892202496/72057593501057025` vs `-13510798815002624/72057593501057025`),
- `v = 3`: **`p = 31` (`o = 5`, wraparound `2^{-5}` correction)**: `416/961 = 13/32 + 819/30752` (`819/30752 < 1/32 = 2^{-5}`) vs `-80/961 = -5/64 - 315/61504`; `p = 41` (`o = 20`: `206158348288/366503176875` vs `-28632973312/366503176875`); `p = 47` (`o = 23`: `46179486007296/70368727400449` vs `-5497560498176/70368727400449`). -/
theorem concrete_trace_laws_v1_v2_v3 :
    -- v = 1: p = 5 (o = 4), p = 11 (o = 10)
    ((Matrix.trace (syrCenteredR 5 3 4 ^ 2) = (244 / 225 : ℝ) ∧
        Matrix.trace (syrCenteredR 5 2 4 ^ 2) = (-56 / 225 : ℝ)) ∧
      (Matrix.trace (syrCenteredR 11 9 10 ^ 2) = (2619136 / 1046529 : ℝ) ∧
        Matrix.trace (syrCenteredR 11 2 10 ^ 2) = (-261632 / 1046529 : ℝ))) ∧
    -- v = 2: p = 17 (o = 8), p = 29 (o = 28)
    ((Matrix.trace (syrCenteredR 17 13 8 ^ 2) = (19088 / 21675 : ℝ) ∧
        Matrix.trace (syrCenteredR 17 4 8 ^ 2) = (-1344 / 7225 : ℝ)) ∧
      (Matrix.trace (syrCenteredR 29 25 28 ^ 2) =
          (117093589892202496 / 72057593501057025 : ℝ) ∧
        Matrix.trace (syrCenteredR 29 4 28 ^ 2) =
          (-13510798815002624 / 72057593501057025 : ℝ))) ∧
    -- v = 3: p = 31 (o = 5, 2^{-5} wraparound), p = 41 (o = 20), p = 47 (o = 23)
    ((Matrix.trace (syrCenteredR 31 23 5 ^ 2) = (416 / 961 : ℝ) ∧
        Matrix.trace (syrCenteredR 31 8 5 ^ 2) = (-80 / 961 : ℝ) ∧
        Matrix.trace (syrCenteredR 31 23 5 ^ 2) - (13 / 32 : ℝ) = (819 / 30752 : ℝ) ∧
        (819 / 30752 : ℝ) < (1 / 32 : ℝ) ∧
        Filter.Tendsto (fun L => Matrix.trace (syrCentMat 31 23 1 L ^ 2)) Filter.atTop
          (nhds (416 / 961 : ℝ)) ∧
        Filter.Tendsto (fun L => Matrix.trace (syrCentMat 31 8 1 L ^ 2)) Filter.atTop
          (nhds (-80 / 961 : ℝ))) ∧
      (Matrix.trace (syrCenteredR 41 33 20 ^ 2) = (206158348288 / 366503176875 : ℝ) ∧
        Matrix.trace (syrCenteredR 41 8 20 ^ 2) = (-28632973312 / 366503176875 : ℝ)) ∧
      (Matrix.trace (syrCenteredR 47 39 23 ^ 2) = (46179486007296 / 70368727400449 : ℝ) ∧
        Matrix.trace (syrCenteredR 47 8 23 ^ 2) = (-5497560498176 / 70368727400449 : ℝ))) := by
  have h5n := (@trace_syrCenteredR_of_exactPair 5 4 3 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) 244 (by decide)).1
  have h5p := (@trace_syrCenteredR_of_exactPair 5 4 2 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) (-56) (by decide)).1
  have h11n := (@trace_syrCenteredR_of_exactPair 11 10 9 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) 2619136 (by decide)).1
  have h11p := (@trace_syrCenteredR_of_exactPair 11 10 2 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) (-261632) (by decide)).1
  have h17n := (@trace_syrCenteredR_of_exactPair 17 8 13 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) 57264 (by decide)).1
  have h17p := (@trace_syrCenteredR_of_exactPair 17 8 4 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) (-12096) (by decide)).1
  have h29n := (@trace_syrCenteredR_of_exactPair 29 28 25 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) 117093589892202496 (by decide)).1
  have h29p := (@trace_syrCenteredR_of_exactPair 29 28 4 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) (-13510798815002624) (by decide)).1
  have h31n := @trace_syrCenteredR_of_exactPair 31 5 23 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) 416 (by decide)
  have h31p := @trace_syrCenteredR_of_exactPair 31 5 8 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) (-80) (by decide)
  have h41n := (@trace_syrCenteredR_of_exactPair 41 20 33 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) 618475044864 (by decide)).1
  have h41p := (@trace_syrCenteredR_of_exactPair 41 20 8 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) (-85898919936) (by decide)).1
  have h47n := (@trace_syrCenteredR_of_exactPair 47 23 39 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) 46179486007296 (by decide)).1
  have h47p := (@trace_syrCenteredR_of_exactPair 47 23 8 ⟨by decide⟩ (by decide) (by decide) (by decide) (by decide) (-5497560498176) (by decide)).1
  norm_num at h5n h5p h11n h11p h17n h17p h29n h29p h31n h31p h41n h41p h47n h47p
  simp only [← neg_div] at h5p h11p h17p h29p h31p h41p h47p
  refine ⟨⟨⟨h5n, h5p⟩, ⟨h11n, h11p⟩⟩, ⟨⟨h17n, h17p⟩, ⟨h29n, h29p⟩⟩, ⟨⟨h31n.1, h31p.1, ?_, by norm_num, ?_, ?_⟩, ⟨h41n, h41p⟩, ⟨h47n, h47p⟩⟩⟩
  · rw [h31n.1]; norm_num
  · simpa using h31n.2
  · simpa using h31p.2

/-! ## Part 2: Pure Constructive `100`-Step `99.976%` Terras Density (`[FC2] + [FD1]`) -/

/-- Single-pass `O(K)` transition step of the Terras ballot survival DP over `List ℕ`. -/
def dpRowZipAux (twoPow pow3 prevHead : ℕ) : List ℕ → List ℕ
  | [] => if twoPow ≤ pow3 then [prevHead] else [0]
  | b :: bs => (if twoPow ≤ pow3 then b + prevHead else 0) :: dpRowZipAux twoPow (3 * pow3) b bs

/-- Tail-recursive `k`-step advance of the Terras ballot DP row. -/
def dpTerrasRowAux : ℕ → ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | steps + 1, twoPow, acc =>
      dpTerrasRowAux steps (2 * twoPow) (dpRowZipAux (2 * twoPow) 1 0 acc)

/-- Exact `k`-th Terras ballot DP survival distribution indexed by odd count `r ∈ [0, k]`. -/
def dpTerrasRow (k : ℕ) : List ℕ :=
  dpTerrasRowAux k 1 [1]

/-- Total number of surviving `k`-step parity vectors `|D(k)| = (dpTerrasRow k).sum`. -/
def dpTerrasNum (k : ℕ) : ℕ :=
  (dpTerrasRow k).sum

private theorem dpTerrasRowAux_add (a b twoPow : ℕ) (acc : List ℕ) :
    dpTerrasRowAux (a + b) twoPow acc =
      dpTerrasRowAux b (2 ^ a * twoPow) (dpTerrasRowAux a twoPow acc) := by
  induction a generalizing twoPow acc with
  | zero => simp [dpTerrasRowAux]
  | succ a ih =>
      rw [Nat.succ_add, dpTerrasRowAux, ih (2 * twoPow), Nat.pow_succ]
      simp [dpTerrasRowAux, Nat.mul_comm, Nat.mul_assoc]

private theorem dpTerrasRow_succ (k : ℕ) :
    dpTerrasRow (k + 1) = dpRowZipAux (2 ^ (k + 1)) 1 0 (dpTerrasRow k) := by
  unfold dpTerrasRow
  rw [dpTerrasRowAux_add k 1 1 [1], dpTerrasRowAux, dpTerrasRowAux, mul_one, mul_comm 2 (2 ^ k), ← Nat.pow_succ]

private theorem dpRowZipAux_length (twoPow pow3 prevHead : ℕ) (xs : List ℕ) :
    (dpRowZipAux twoPow pow3 prevHead xs).length = xs.length + 1 := by
  induction xs generalizing pow3 prevHead with
  | nil => simp only [dpRowZipAux]; split_ifs <;> rfl
  | cons b bs ih => simp [dpRowZipAux, ih]

private theorem dpTerrasRow_length (k : ℕ) : (dpTerrasRow k).length = k + 1 := by
  induction k with
  | zero => simp [dpTerrasRow, dpTerrasRowAux]
  | succ k ih => rw [dpTerrasRow_succ, dpRowZipAux_length, ih]

private theorem list_getD_cons_zero (a : ℕ) (xs : List ℕ) (d : ℕ) :
    (a :: xs).getD 0 d = a := rfl

private theorem list_getD_cons_succ (a : ℕ) (xs : List ℕ) (r d : ℕ) :
    (a :: xs).getD (r + 1) d = xs.getD r d := rfl

private theorem list_getD_nil (r d : ℕ) : ([] : List ℕ).getD r d = d := by
  cases r <;> rfl

private theorem list_getD_of_length_le (xs : List ℕ) {r : ℕ} (hr : xs.length ≤ r) :
    xs.getD r 0 = 0 := by
  induction xs generalizing r with
  | nil => exact list_getD_nil r 0
  | cons x xs ih =>
      cases r with
      | zero => simp at hr
      | succ r' => exact ih (by simpa using hr)

private theorem dpRowZipAux_getD (twoPow pow3 prevHead : ℕ) (xs : List ℕ) (r : ℕ) :
    (dpRowZipAux twoPow pow3 prevHead xs).getD r 0 =
      if r ≤ xs.length then
        if twoPow ≤ pow3 * 3 ^ r then
          xs.getD r 0 + (if r = 0 then prevHead else xs.getD (r - 1) 0)
        else 0
      else 0 := by
  induction xs generalizing pow3 prevHead r with
  | nil =>
      simp only [List.length_nil, Nat.le_zero]
      cases r with
      | zero =>
          simp only [dpRowZipAux, ↓reduceIte, pow_zero, mul_one, list_getD_nil, zero_add]
          split_ifs <;> rfl
      | succ r' =>
          simp only [dpRowZipAux, Nat.succ_ne_zero, ↓reduceIte]
          split_ifs <;> simp
  | cons b bs ih =>
      cases r with
      | zero =>
          simp only [dpRowZipAux, list_getD_cons_zero, List.length_cons, Nat.zero_le, ↓reduceIte,
            pow_zero, mul_one]
      | succ r' =>
          simp only [dpRowZipAux, list_getD_cons_succ, List.length_cons, Nat.succ_le_succ_iff,
            Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          rw [ih (3 * pow3) b r']
          have hpow : (3 * pow3) * 3 ^ r' = pow3 * 3 ^ (r' + 1) := by rw [pow_succ]; ring
          rw [hpow]
          cases r' with
          | zero => rfl
          | succ r'' => rfl

private theorem prefixOddCount_split_step {k j : ℕ} (hjk : j ≤ k) (w : Fin (k + 1) → Bool) :
    prefixOddCount j w = prefixOddCount j (fun i : Fin k => w i.castSucc) := by
  unfold prefixOddCount
  refine Finset.card_bij (fun (i : Fin (k + 1)) hi => (⟨i.val, lt_of_lt_of_le (Finset.mem_filter.mp hi).2.1 hjk⟩ : Fin k)) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hj, htrue⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, htrue⟩
  · intro i₁ _ i₂ _ hEq
    exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq)
  · intro m hm
    rcases Finset.mem_filter.mp hm with ⟨_, hj, htrue⟩
    exact ⟨m.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj, htrue⟩, Fin.ext rfl⟩

private theorem wordOddCount_split_step {k : ℕ} (w : Fin (k + 1) → Bool) :
    TerrasCramerBallotSurvivalLaw.wordOddCount w =
      TerrasCramerBallotSurvivalLaw.wordOddCount (fun i : Fin k => w i.castSucc) +
        (if w (Fin.last k) = true then 1 else 0) := by
  unfold TerrasCramerBallotSurvivalLaw.wordOddCount
  have hpart : (Finset.univ : Finset (Fin (k + 1))).filter (fun i => w i = true) =
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.val < k ∧ w i = true)) ∪
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i = Fin.last k ∧ w i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fin.ext_iff, Fin.val_last]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
    · simp [hlt, Nat.ne_of_lt hlt]
    · simp [heq]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i.val < k ∧ w i = true))
      ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i = Fin.last k ∧ w i = true)) := by
    refine Finset.disjoint_left.mpr fun i h1 h2 => ?_
    have hlt := (Finset.mem_filter.mp h1).2.1
    have heq := congrArg Fin.val (Finset.mem_filter.mp h2).2.1
    rw [Fin.val_last] at heq
    omega
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  congr 1
  · refine Finset.card_bij (fun (i : Fin (k + 1)) hi => (⟨i.val, (Finset.mem_filter.mp hi).2.1⟩ : Fin k)) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2.2⟩
    · intro i₁ _ i₂ _ hEq; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq)
    · intro m hm
      exact ⟨m.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt, (Finset.mem_filter.mp hm).2⟩, Fin.ext rfl⟩
  · by_cases hlast : w (Fin.last k) = true
    · simp only [hlast, ↓reduceIte]
      have hsing : ((Finset.univ : Finset (Fin (k + 1))).filter (fun i => i = Fin.last k ∧ w i = true)) = {Fin.last k} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, hlast⟩
      rw [hsing, Finset.card_singleton]
    · have hlf : w (Fin.last k) = false := Bool.eq_false_iff.mpr hlast
      simp only [hlf, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro i _ ⟨rfl, ht⟩
      exact hlast ht

private theorem dpTerrasRow_getD_eq_card_filter_survSet (k r : ℕ) :
    (dpTerrasRow k).getD r 0 =
      ((survSet k).filter (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = r)).card := by
  induction k generalizing r with
  | zero =>
      cases r with
      | zero =>
          simp only [dpTerrasRow, dpTerrasRowAux, list_getD_cons_zero]
          have huniv : ((survSet 0).filter (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = 0)) = Finset.univ := by
            ext w
            simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
            constructor
            · intro _; trivial
            · intro _
              refine ⟨fun j hj => by omega, ?_⟩
              unfold TerrasCramerBallotSurvivalLaw.wordOddCount
              simp
          rw [huniv, Finset.card_univ]
          simp
      | succ r' =>
          simp only [dpTerrasRow, dpTerrasRowAux, list_getD_cons_succ, list_getD_nil]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw
          have hle := wordOddCount_le w
          intro heq
          omega
  | succ k ih =>
      rw [dpTerrasRow_succ, dpRowZipAux_getD, dpTerrasRow_length]
      by_cases hle : r ≤ k + 1
      · simp only [hle, ↓reduceIte, one_mul]
        by_cases hpow : 2 ^ (k + 1) ≤ 3 ^ r
        · simp only [hpow, ↓reduceIte]
          rw [ih r]
          let S := (survSet (k + 1)).filter (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = r)
          let S0 := S.filter (fun w => w (Fin.last k) = false)
          let S1 := S.filter (fun w => w (Fin.last k) = true)
          have hS_split : S = S0 ∪ S1 := by
            ext w; simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter]; cases w (Fin.last k) <;> tauto
          have hS_disj : Disjoint S0 S1 := by
            refine Finset.disjoint_left.mpr fun w h0 h1 => ?_
            have hf := (Finset.mem_filter.mp h0).2
            have ht := (Finset.mem_filter.mp h1).2
            rw [hf] at ht; contradiction
          have hmem_iff : ∀ w : Fin (k + 1) → Bool,
              (w ∈ survSet (k + 1) ∧ TerrasCramerBallotSurvivalLaw.wordOddCount w = r) ↔
                ((fun i : Fin k => w i.castSucc) ∈ survSet k ∧
                  TerrasCramerBallotSurvivalLaw.wordOddCount (fun i : Fin k => w i.castSucc) +
                    (if w (Fin.last k) = true then 1 else 0) = r) := by
            intro w
            constructor
            · rintro ⟨hw_surv, hw_cnt⟩
              refine ⟨?_, by rw [← wordOddCount_split_step w]; exact hw_cnt⟩
              simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hw_surv ⊢
              intro j hj
              rw [← prefixOddCount_split_step hj.2 w]
              exact hw_surv j ⟨hj.1, by omega⟩
            · rintro ⟨hw_init, hw_cnt⟩
              refine ⟨?_, by rw [wordOddCount_split_step w]; exact hw_cnt⟩
              simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hw_init ⊢
              intro j hj
              rcases eq_or_lt_of_le hj.2 with rfl | hlt
              · rw [prefixOddCount_self, wordOddCount_split_step w, hw_cnt]
                exact hpow
              · rw [prefixOddCount_split_step (by omega) w]
                exact hw_init j ⟨hj.1, by omega⟩
          have hS0_card : S0.card = ((survSet k).filter (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r)).card := by
            refine Finset.card_bij (fun w _ => fun i : Fin k => w i.castSucc) ?_ ?_ ?_
            · intro w hw
              have hwf := Finset.mem_filter.mp hw
              have hS := Finset.mem_filter.mp hwf.1
              have h1 := (hmem_iff w).mp hS
              have hff : (if w (Fin.last k) = true then 1 else 0) = 0 := by simp [hwf.2]
              rw [hff, add_zero] at h1
              exact Finset.mem_filter.mpr h1
            · intro w₁ hw₁ w₂ hw₂ heq
              funext i
              by_cases hi : i.val < k
              · exact congrFun heq ⟨i.val, hi⟩
              · have hlast : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
                rw [hlast, (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2]
            · intro w' hw'
              have hw'' := Finset.mem_filter.mp hw'
              let w : Fin (k + 1) → Bool := fun i => if h : i.val < k then w' ⟨i.val, h⟩ else false
              have hw_init : (fun i : Fin k => w i.castSucc) = w' := by
                funext i; dsimp only [w]; simp [i.isLt]
              have hw_last : w (Fin.last k) = false := by dsimp only [w]; simp
              have h1 : w ∈ survSet (k + 1) ∧ TerrasCramerBallotSurvivalLaw.wordOddCount w = r :=
                (hmem_iff w).mpr (by rw [hw_init, hw_last]; simpa using hw'')
              exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr h1, hw_last⟩, hw_init⟩
          have hS1_card : S1.card = if r = 0 then 0 else ((survSet k).filter (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r - 1)).card := by
            cases r with
            | zero =>
                simp only [↓reduceIte, Finset.card_eq_zero, S1, Finset.filter_eq_empty_iff]
                intro w hw1 hw_last
                have hS := Finset.mem_filter.mp hw1
                have h1 := (hmem_iff w).mp hS
                simp [hw_last] at h1
            | succ r' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
                refine Finset.card_bij (fun w _ => fun i : Fin k => w i.castSucc) ?_ ?_ ?_
                · intro w hw
                  have hwf := Finset.mem_filter.mp hw
                  have hS := Finset.mem_filter.mp hwf.1
                  have h1 := (hmem_iff w).mp hS
                  have htt : (if w (Fin.last k) = true then 1 else 0) = 1 := by simp [hwf.2]
                  rw [htt] at h1
                  exact Finset.mem_filter.mpr ⟨h1.1, by omega⟩
                · intro w₁ hw₁ w₂ hw₂ heq
                  funext i
                  by_cases hi : i.val < k
                  · exact congrFun heq ⟨i.val, hi⟩
                  · have hlast : i = Fin.last k := Fin.ext (by rw [Fin.val_last]; omega)
                    rw [hlast, (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2]
                · intro w' hw'
                  have hw'' := Finset.mem_filter.mp hw'
                  let w : Fin (k + 1) → Bool := fun i => if h : i.val < k then w' ⟨i.val, h⟩ else true
                  have hw_init : (fun i : Fin k => w i.castSucc) = w' := by
                    funext i; dsimp only [w]; simp [i.isLt]
                  have hw_last : w (Fin.last k) = true := by dsimp only [w]; simp
                  have h1 : w ∈ survSet (k + 1) ∧ TerrasCramerBallotSurvivalLaw.wordOddCount w = r' + 1 :=
                    (hmem_iff w).mpr (by rw [hw_init, hw_last]; exact ⟨hw''.1, by simp [hw''.2]⟩)
                  exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr h1, hw_last⟩, hw_init⟩
          calc ((survSet k).filter (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r)).card +
                  (if r = 0 then 0 else (dpTerrasRow k).getD (r - 1) 0)
              = ((survSet k).filter (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r)).card +
                  (if r = 0 then 0 else ((survSet k).filter (fun w' => TerrasCramerBallotSurvivalLaw.wordOddCount w' = r - 1)).card) := by
                by_cases hr0 : r = 0
                · simp only [hr0, ↓reduceIte]
                · simp only [hr0, ↓reduceIte, ih (r - 1)]
            _ = S0.card + S1.card := by rw [← hS0_card, ← hS1_card]
            _ = S.card := by rw [← Finset.card_union_of_disjoint hS_disj, ← hS_split]
        · simp only [hpow, ↓reduceIte]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw_mem hw_cnt
          simp only [survSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
          have hle_pow := hw_mem (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          rw [prefixOddCount_self, hw_cnt] at hle_pow
          exact hpow hle_pow
      · simp only [hle, ↓reduceIte]
        symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro w hw heq
        have hlt := wordOddCount_le w
        omega

private theorem list_sum_eq_sum_getD (xs : List ℕ) :
    xs.sum = ∑ r ∈ Finset.range xs.length, xs.getD r 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', list_getD_cons_zero, ih, add_comm]
      rfl

/-- Exact bridge: `dpTerrasNum k` equals `(survSet k).card` for every `k : ℕ`. -/
theorem dpTerrasNum_eq_survSet_card (k : ℕ) :
    dpTerrasNum k = (survSet k).card := by
  unfold dpTerrasNum
  rw [list_sum_eq_sum_getD, dpTerrasRow_length]
  have hcon :
      (∑ r ∈ Finset.range (k + 1), (dpTerrasRow k).getD r 0) =
        ∑ r ∈ Finset.range (k + 1), ((survSet k).filter (fun w => TerrasCramerBallotSurvivalLaw.wordOddCount w = r)).card :=
    Finset.sum_congr rfl fun r _ => dpTerrasRow_getD_eq_card_filter_survSet k r
  rw [hcon, ← Finset.card_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · rintro ⟨r, _, hw, _⟩; exact hw
    · intro hw; exact ⟨TerrasCramerBallotSurvivalLaw.wordOddCount w, Nat.lt_succ_of_le (wordOddCount_le w), hw, rfl⟩
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.mpr fun w h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

section
open scoped Classical

/-- Exact `mod 2^k` bridge: the number of surviving residue classes `r ∈ Fin (2^k)` equals
`dpTerrasNum k`, and the dropping complement has cardinality `2^k - dpTerrasNum k`. -/
theorem card_coeffSurvives_eq_dpTerrasNum (k : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r : Fin (2 ^ k) => coeffSurvives k r.val)).card =
      dpTerrasNum k ∧
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r : Fin (2 ^ k) => ¬ coeffSurvives k r.val)).card =
      2 ^ k - dpTerrasNum k := by
  have hsurv :
      ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r : Fin (2 ^ k) => coeffSurvives k r.val)).card =
        dpTerrasNum k := by
    have hprob := resProb_coeffSurvives_eq_survProb k
    unfold resProb survProb at hprob
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [div_eq_div_iff h2k_ne h2k_ne] at hprob
    have hcard_real :
        (((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r : Fin (2 ^ k) => coeffSurvives k r.val)).card : ℝ) =
          ((survSet k).card : ℝ) :=
      mul_right_cancel₀ h2k_ne hprob
    exact (Nat.cast_injective hcard_real).trans (dpTerrasNum_eq_survSet_card k).symm
  refine ⟨hsurv, ?_⟩
  let A := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r : Fin (2 ^ k) => coeffSurvives k r.val)
  let B := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r : Fin (2 ^ k) => ¬ coeffSurvives k r.val)
  have hpart : A ∪ B = Finset.univ := by
    ext r
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Classical.em (coeffSurvives k r.val)
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun r ha hb => ?_
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
  have hsum : A.card + B.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
  exact Nat.eq_sub_of_add_eq' (by rw [← hsurv]; exact hsum)

private def dpRow25 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 108950, 203505, 147575, 74745, 28333, 8080, 1700, 250, 23, 1]

private def dpRow40 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1899474678, 1924081230, 1338809812, 729745534, 329945187, 125874920, 40696860, 11112915, 2536964, 476181, 71660, 8320, 700, 38, 1]

private def dpRow50 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 794919136728, 1062193192307, 860128042418, 534471612230, 279964048958, 127093793635, 50528796907, 17659197730, 5422441820, 1457249625, 340427955, 68441600, 11678660, 1659413, 191130, 17150, 1125, 48, 1]

private def dpRow60 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 290838337577435, 599110974876650, 540399864764273, 374561807738108, 218068366597583, 111161509021686, 50445244872293, 20541747400028, 7529986448933, 2485399722100, 737398186492, 195999157353, 46440125127, 9743220535, 1794214370, 286732585, 39180196, 4487795, 419225, 30680, 1650, 58, 1]

private def dpRow75 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6687324379116300569, 8422463637165668214, 6698770120405328714, 4402349516522945455, 2537523188463599594, 1315990052891499259, 622085471536320234, 269739987531101383, 107632279659934487, 39576160893973503, 13410257148231592, 4183446195083398, 1199339107889720, 315168125171958, 75662355499635, 16524756739007, 3266419822335, 580708642070, 92139668925, 12924082530, 1583531250, 166906575, 14830493, 1080430, 61975, 2625, 73, 1]

private def dpRow100 : List ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74131102876631444255429073, 77596207712389340352530685, 60403144441743021167935171, 40323880415148560375028075, 24185998374468988399236459, 13334106506292475441000187, 6830997877217370582587740, 3272155246848686900547959, 1471163521455687727424100, 622228060872274349882704, 247881448714709011634462, 93063514162779115363870, 32927631460176261637070, 10975131702405154625334, 3443472018106121227214, 1015904730902856537064, 281436754128640407993, 73089029719242106577, 17758439811547062528, 4027466269131532377, 850289991448523553, 166595315402099635, 30182965299735083, 5035698037977885, 769934005718857, 107269322521015, 13526986341845, 1531513819975, 154155701605, 13627191525, 1041602240, 67447823, 3597855, 151800, 4750, 98, 1]

private theorem dpTerrasRow_25 : dpTerrasRow 25 = dpRow25 := by decide

private theorem dpTerrasRow_40 : dpTerrasRow 40 = dpRow40 := by
  have hs : dpTerrasRowAux 15 (2 ^ 25) dpRow25 = dpRow40 := by decide
  have h : 40 = 25 + 15 := rfl
  unfold dpTerrasRow
  rw [h, dpTerrasRowAux_add 25 15 1 [1], show dpTerrasRowAux 25 1 [1] = dpRow25 from dpTerrasRow_25]
  simpa using hs

private theorem dpTerrasRow_50 : dpTerrasRow 50 = dpRow50 := by
  have hs : dpTerrasRowAux 25 (2 ^ 25) dpRow25 = dpRow50 := by decide
  have h : 50 = 25 + 25 := rfl
  unfold dpTerrasRow
  rw [h, dpTerrasRowAux_add 25 25 1 [1], show dpTerrasRowAux 25 1 [1] = dpRow25 from dpTerrasRow_25]
  simpa using hs

private theorem dpTerrasRow_60 : dpTerrasRow 60 = dpRow60 := by
  have hs : dpTerrasRowAux 10 (2 ^ 50) dpRow50 = dpRow60 := by decide
  have h : 60 = 50 + 10 := rfl
  unfold dpTerrasRow
  rw [h, dpTerrasRowAux_add 50 10 1 [1], show dpTerrasRowAux 50 1 [1] = dpRow50 from dpTerrasRow_50]
  simpa using hs

private theorem dpTerrasRow_75 : dpTerrasRow 75 = dpRow75 := by
  have hs : dpTerrasRowAux 25 (2 ^ 50) dpRow50 = dpRow75 := by decide
  have h : 75 = 50 + 25 := rfl
  unfold dpTerrasRow
  rw [h, dpTerrasRowAux_add 50 25 1 [1], show dpTerrasRowAux 50 1 [1] = dpRow50 from dpTerrasRow_50]
  simpa using hs

private theorem dpTerrasRow_100 : dpTerrasRow 100 = dpRow100 := by
  have hs : dpTerrasRowAux 25 (2 ^ 75) dpRow75 = dpRow100 := by decide
  have h : 100 = 75 + 25 := rfl
  unfold dpTerrasRow
  rw [h, dpTerrasRowAux_add 75 25 1 [1], show dpTerrasRowAux 75 1 [1] = dpRow75 from dpTerrasRow_75]
  simpa using hs

/-- **Pure Constructive `100`-Step `99.976%+` Terras Survival Bounds (`[FC2] + [FD1]`)**:
Certifies in pure `ℕ` arithmetic (zero analytic PNT, zero measure-theoretic machinery):
- `dpTerrasNum 40 = 6402835000` (`σ_{40} < 583 / 100000`),
- `dpTerrasNum 60 = 2216134944775156` (`σ_{60} < 193 / 100000`),
- `dpTerrasNum 100 = 302560669500543257546172187` (**`σ_{100} < 24 / 100000`**, so
  **`> 99.976%`** of residue classes modulo `2^{100}` drop `< n` within `100` compressed steps!). -/
theorem dpTerrasNum_bounds_40_60_100 :
    dpTerrasNum 40 = 6402835000 ∧
      dpTerrasNum 60 = 2216134944775156 ∧
      dpTerrasNum 100 = 302560669500543257546172187 ∧
      dpTerrasNum 40 * 100000 < 583 * 2 ^ 40 ∧
      dpTerrasNum 60 * 100000 < 193 * 2 ^ 60 ∧
      dpTerrasNum 100 * 100000 < 24 * 2 ^ 100 ∧
      99976 * 2 ^ 100 <
        ((Finset.univ : Finset (Fin (2 ^ 100))).filter (fun r : Fin (2 ^ 100) => ¬ coeffSurvives 100 r.val)).card * 100000 := by
  have h40 : dpTerrasNum 40 = 6402835000 := by unfold dpTerrasNum; rw [dpTerrasRow_40]; decide
  have h60 : dpTerrasNum 60 = 2216134944775156 := by unfold dpTerrasNum; rw [dpTerrasRow_60]; decide
  have h100 : dpTerrasNum 100 = 302560669500543257546172187 := by
    unfold dpTerrasNum; rw [dpTerrasRow_100]; decide
  have hb40 : dpTerrasNum 40 * 100000 < 583 * 2 ^ 40 := by rw [h40]; norm_num
  have hb60 : dpTerrasNum 60 * 100000 < 193 * 2 ^ 60 := by rw [h60]; norm_num
  have hb100 : dpTerrasNum 100 * 100000 < 24 * 2 ^ 100 := by rw [h100]; norm_num
  have hcard :
      ((Finset.univ : Finset (Fin (2 ^ 100))).filter (fun r : Fin (2 ^ 100) => ¬ coeffSurvives 100 r.val)).card =
        2 ^ 100 - dpTerrasNum 100 :=
    (card_coeffSurvives_eq_dpTerrasNum 100).2
  have hdrop :
      99976 * 2 ^ 100 <
        ((Finset.univ : Finset (Fin (2 ^ 100))).filter (fun r : Fin (2 ^ 100) => ¬ coeffSurvives 100 r.val)).card * 100000 := by
    rw [hcard, h100]
    norm_num
  exact ⟨h40, h60, h100, hb40, hb60, hb100, hdrop⟩

private theorem card_Icc_filter_mod_le_nat (d r N : ℕ) (_hd : 0 < d) :
    ((Finset.Icc 1 N).filter (fun n => n % d = r)).card ≤ N / d + 1 := by
  have hinj :
      ((Finset.Icc 1 N).filter (fun n => n % d = r)).card ≤ (Finset.range (N / d + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hle : n ≤ N := (Finset.mem_Icc.mp hn'.1).2
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
    · intro n₁ hn₁ n₂ hn₂ heq
      have hm1 := (Finset.mem_filter.mp hn₁).2
      have hm2 := (Finset.mem_filter.mp hn₂).2
      have hd1 := Nat.div_add_mod n₁ d
      have hd2 := Nat.div_add_mod n₂ d
      have heq' : n₁ / d = n₂ / d := heq
      rw [heq', hm1] at hd1
      rw [hm2] at hd2
      exact hd1.symm.trans hd2
  simpa [Finset.card_range] using hinj

/-- Finset of integers in `[1, N]` whose compressed Collatz orbit drops strictly `< n` within `100` steps. -/
noncomputable def drop100Set (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∃ j ∈ Finset.Icc 1 100, compIter j n < n)

/-- Finset of integers in `[1, N]` whose compressed Collatz orbit stays `≥ n` for all steps `1 ≤ j ≤ 100`. -/
noncomputable def nonDrop100Set (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun n => ∀ j ∈ Finset.Icc 1 100, n ≤ compIter j n)

private theorem mem_drop100Set {N n : ℕ} :
    n ∈ drop100Set N ↔ n ∈ Finset.Icc 1 N ∧ ∃ j ∈ Finset.Icc 1 100, compIter j n < n := by
  unfold drop100Set
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

private theorem mem_nonDrop100Set {N n : ℕ} :
    n ∈ nonDrop100Set N ↔ n ∈ Finset.Icc 1 N ∧ ∀ j ∈ Finset.Icc 1 100, n ≤ compIter j n := by
  unfold nonDrop100Set
  exact @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- **Constructive Trajectory Drop Bridge at Step `100` (`4^{100} ≤ n` ⇒ `> 99.976%` Density)**:
For every `n ≥ 4^{100}` failing `coeffSurvives 100 (n % 2^{100})`, there exists `j ∈ [1, 100]`
with `compIter j n < n` (and `t ∈ [1, 200]` with `collatzIter t n < n`). Consequently:
- Every `N ≥ 1` has at most `4^{100} + dpTerrasNum 100 * (N / 2^{100} + 1)` non-dropping `n ∈ [1, N]`.
- For EVERY `N ≥ 10^{130}` (and hence `∀ᶠ N in Filter.atTop`), strictly more than `99.976%`
  (`> 99976 / 100000`) of integers `n ∈ [1, N]` lie in `drop100Set N`! -/
theorem hundred_step_trajectory_drop_density :
    (∀ n : ℕ, 4 ^ 100 ≤ n → ¬ coeffSurvives 100 (n % 2 ^ 100) →
      (∃ j ∈ Finset.Icc 1 100, compIter j n < n) ∧
        (∃ t ∈ Finset.Icc 1 200, collatzIter t n < n)) ∧
    (∀ N : ℕ,
      (nonDrop100Set N).card ≤ 4 ^ 100 + dpTerrasNum 100 * (N / 2 ^ 100 + 1)) ∧
    (∀ N : ℕ, 10 ^ 130 ≤ N →
      99976 * N < (drop100Set N).card * 100000) := by
  have hpoint : ∀ n : ℕ, 4 ^ 100 ≤ n → ¬ coeffSurvives 100 (n % 2 ^ 100) →
      (∃ j ∈ Finset.Icc 1 100, compIter j n < n) ∧
        (∃ t ∈ Finset.Icc 1 200, collatzIter t n < n) := by
    intro n hn_ge hnot
    unfold coeffSurvives at hnot
    have hex : ∃ j ∈ Finset.Icc 1 100, ¬ (2 ^ j ≤ 3 ^ compOddCount j (n % 2 ^ 100)) := by
      by_contra hnone
      exact hnot (fun j hj => by by_contra hbad; exact hnone ⟨j, hj, hbad⟩)
    rcases hex with ⟨j, hj, hpow⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj100 : j ≤ 100 := (Finset.mem_Icc.mp hj).2
    have hlt_pow : 3 ^ compOddCount j (n % 2 ^ 100) < 2 ^ j := Nat.lt_of_not_ge hpow
    have hmod_sub : (n % 2 ^ 100) % 2 ^ j = n % 2 ^ j :=
      Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 hj100)
    have hodd_eq : compOddCount j (n % 2 ^ 100) = compOddCount j (n % 2 ^ j) := by
      rw [← compOddCount_mod j (n % 2 ^ 100), hmod_sub]
    rw [hodd_eq] at hlt_pow
    have hconst_lt : compConst j (n % 2 ^ j) < 3 ^ compOddCount j (n % 2 ^ j) * 2 ^ j :=
      compConst_lt_three_pow_mul_two_pow j (n % 2 ^ j)
    have h4_lt : compConst j (n % 2 ^ j) < 4 ^ j := by
      have hmul : 3 ^ compOddCount j (n % 2 ^ j) * 2 ^ j < 2 ^ j * 2 ^ j :=
        Nat.mul_lt_mul_of_pos_right hlt_pow (Nat.two_pow_pos j)
      have h4j : 2 ^ j * 2 ^ j = 4 ^ j := by rw [← mul_pow]; norm_num
      omega
    have h4_le : 4 ^ j ≤ 4 ^ 100 := Nat.pow_le_pow_right (by decide) hj100
    have hden_pos : 1 ≤ 2 ^ j - 3 ^ compOddCount j (n % 2 ^ j) := by omega
    have hdiv_le : compConst j (n % 2 ^ j) / (2 ^ j - 3 ^ compOddCount j (n % 2 ^ j)) ≤
        compConst j (n % 2 ^ j) := Nat.div_le_self _ _
    have hthresh : compConst j (n % 2 ^ j) / (2 ^ j - 3 ^ compOddCount j (n % 2 ^ j)) < n := by
      omega
    have hcomp_lt := compIter_lt_of_coeff_stopping hlt_pow rfl hthresh
    refine ⟨⟨j, hj, hcomp_lt⟩, ⟨j + compOddCount j n, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩⟩
    · have := compOddCount_le j n; omega
    · rw [collatzIter_compIter]; exact hcomp_lt
  have hcount : ∀ N : ℕ,
      (nonDrop100Set N).card ≤ 4 ^ 100 + dpTerrasNum 100 * (N / 2 ^ 100 + 1) := by
    intro N
    let E := nonDrop100Set N
    let E_head := E.filter (fun n => n < 4 ^ 100)
    let E_tail := E.filter (fun n => 4 ^ 100 ≤ n)
    have hE_sub : E ⊆ E_head ∪ E_tail := by
      intro n hn
      by_cases h : n < 4 ^ 100
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, Nat.le_of_not_lt h⟩)
    have hhead_le : E_head.card ≤ 4 ^ 100 := by
      have hsub : E_head ⊆ Finset.Icc 1 (4 ^ 100) := by
        intro n hn
        have hnE : n ∈ nonDrop100Set N := (Finset.mem_filter.mp hn).1
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (mem_nonDrop100Set.mp hnE).1).1
        have hn2 := (Finset.mem_filter.mp hn).2
        exact Finset.mem_Icc.mpr ⟨hn1, le_of_lt hn2⟩
      have hle_icc : (Finset.Icc 1 (4 ^ 100)).card ≤ 4 ^ 100 := by
        rw [Nat.card_Icc]; omega
      exact (Finset.card_le_card hsub).trans hle_icc
    let survRes := (Finset.univ : Finset (Fin (2 ^ 100))).filter (fun r : Fin (2 ^ 100) => coeffSurvives 100 r.val)
    have htail_sub : E_tail ⊆ survRes.biUnion
        (fun r => (Finset.Icc 1 N).filter (fun n => n % 2 ^ 100 = r.val)) := by
      intro n hn
      have hnE : n ∈ nonDrop100Set N := (Finset.mem_filter.mp hn).1
      have hn_ge := (Finset.mem_filter.mp hn).2
      have hn_icc := (mem_nonDrop100Set.mp hnE).1
      have hndrop := (mem_nonDrop100Set.mp hnE).2
      have hsurv : coeffSurvives 100 (n % 2 ^ 100) := by
        by_contra hnot
        rcases (hpoint n hn_ge hnot).1 with ⟨j, hj, hlt⟩
        exact (Nat.not_le_of_gt hlt) (hndrop j hj)
      have hmod_lt : n % 2 ^ 100 < 2 ^ 100 := Nat.mod_lt n (Nat.two_pow_pos 100)
      rw [Finset.mem_biUnion]
      exact ⟨⟨n % 2 ^ 100, hmod_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsurv⟩,
        Finset.mem_filter.mpr ⟨hn_icc, rfl⟩⟩
    have htail_le : E_tail.card ≤ dpTerrasNum 100 * (N / 2 ^ 100 + 1) := by
      calc E_tail.card
          ≤ (survRes.biUnion (fun r => (Finset.Icc 1 N).filter (fun n => n % 2 ^ 100 = r.val))).card :=
            Finset.card_le_card htail_sub
        _ ≤ ∑ r ∈ survRes, ((Finset.Icc 1 N).filter (fun n => n % 2 ^ 100 = r.val)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ survRes, (N / 2 ^ 100 + 1) :=
            Finset.sum_le_sum fun r _ => card_Icc_filter_mod_le_nat (2 ^ 100) r.val N (Nat.two_pow_pos 100)
        _ = survRes.card * (N / 2 ^ 100 + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ = dpTerrasNum 100 * (N / 2 ^ 100 + 1) := by
            rw [(card_coeffSurvives_eq_dpTerrasNum 100).1]
    exact ((Finset.card_le_card hE_sub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add hhead_le htail_le)
  refine ⟨hpoint, hcount, ?_⟩
  intro N hN
  let Good := drop100Set N
  let Bad := nonDrop100Set N
  have hpart : Good ∪ Bad = Finset.Icc 1 N := by
    ext n
    dsimp only [Good, Bad]
    rw [Finset.mem_union, mem_drop100Set, mem_nonDrop100Set]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hn
      by_cases h : ∃ j ∈ Finset.Icc 1 100, compIter j n < n
      · left; exact ⟨hn, h⟩
      · right; refine ⟨hn, fun j hj => ?_⟩
        by_contra hlt
        exact h ⟨j, hj, Nat.lt_of_not_ge hlt⟩
  have hdisj : Disjoint Good Bad := by
    refine Finset.disjoint_left.mpr fun n hg hb => ?_
    rcases (mem_drop100Set.mp hg).2 with ⟨j, hj, hlt⟩
    exact (Nat.not_le_of_gt hlt) ((mem_nonDrop100Set.mp hb).2 j hj)
  have hsum_card : Good.card + Bad.card = N := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart]
    simp [Nat.card_Icc]
  have hbad_le := hcount N
  have hdp := dpTerrasNum_bounds_40_60_100.2.2.1
  have hdiv_mul : 2 ^ 100 * (N / 2 ^ 100) ≤ N := Nat.mul_div_le N (2 ^ 100)
  have hbad_24 : Bad.card * 100000 < 24 * N := by
    have hmul_bad : Bad.card * 100000 ≤
        (4 ^ 100 * 100000 + dpTerrasNum 100 * 100000) + dpTerrasNum 100 * 100000 * (N / 2 ^ 100) := by
      calc Bad.card * 100000
          ≤ (4 ^ 100 + dpTerrasNum 100 * (N / 2 ^ 100 + 1)) * 100000 := Nat.mul_le_mul_right _ hbad_le
        _ = (4 ^ 100 * 100000 + dpTerrasNum 100 * 100000) + dpTerrasNum 100 * 100000 * (N / 2 ^ 100) := by ring
    have hterm2 : dpTerrasNum 100 * 100000 * (N / 2 ^ 100) ≤
        (24 * 2 ^ 100 - 1) * (N / 2 ^ 100) := by
      rw [hdp]
      have hnum : 302560669500543257546172187 * 100000 ≤ 24 * 2 ^ 100 - 1 := by norm_num
      exact Nat.mul_le_mul_right _ hnum
    have hgap : (24 * 2 ^ 100 - 1) * (N / 2 ^ 100) + (N / 2 ^ 100) = 24 * (2 ^ 100 * (N / 2 ^ 100)) := by
      have hpos : 1 ≤ 24 * 2 ^ 100 := by norm_num
      zify [hpos]
      ring
    have hbig : 4 ^ 100 * 100000 + dpTerrasNum 100 * 100000 < N / 2 ^ 100 := by
      rw [hdp]
      have hnum : 2 ^ 100 * (4 ^ 100 * 100000 + 302560669500543257546172187 * 100000 + 1) ≤ 10 ^ 130 := by
        norm_num
      have hmul_le : 2 ^ 100 * (4 ^ 100 * 100000 + 302560669500543257546172187 * 100000 + 1) ≤ N :=
        hnum.trans hN
      have hdiv_ge : (4 ^ 100 * 100000 + 302560669500543257546172187 * 100000 + 1) ≤ N / 2 ^ 100 :=
        (Nat.le_div_iff_mul_le (Nat.two_pow_pos 100)).mpr (by rw [mul_comm]; exact hmul_le)
      exact Nat.lt_of_succ_le hdiv_ge
    have h24 : Bad.card * 100000 < 24 * (2 ^ 100 * (N / 2 ^ 100)) := by
      calc Bad.card * 100000
          ≤ (4 ^ 100 * 100000 + dpTerrasNum 100 * 100000) + dpTerrasNum 100 * 100000 * (N / 2 ^ 100) := hmul_bad
        _ < N / 2 ^ 100 + (24 * 2 ^ 100 - 1) * (N / 2 ^ 100) := Nat.add_lt_add_of_lt_of_le hbig hterm2
        _ = 24 * (2 ^ 100 * (N / 2 ^ 100)) := by rw [add_comm, hgap]
    have h24N : 24 * (2 ^ 100 * (N / 2 ^ 100)) ≤ 24 * N := Nat.mul_le_mul_left 24 hdiv_mul
    exact lt_of_lt_of_le h24 h24N
  have hadd_lt : 99976 * N + Bad.card * 100000 < Good.card * 100000 + Bad.card * 100000 := by
    calc 99976 * N + Bad.card * 100000
        < 99976 * N + 24 * N := Nat.add_lt_add_left hbad_24 (99976 * N)
      _ = N * 100000 := by ring
      _ = (Good.card + Bad.card) * 100000 := by rw [hsum_card]
      _ = Good.card * 100000 + Bad.card * 100000 := by ring
  exact Nat.lt_of_add_lt_add_right hadd_lt

/-! ## Part 3: Master Capstone -/

/-- **Master Capstone (`dyadic_wraparound_trace_laws_and_hundred_step_density_master`)**:
Unifies:
1. Exact affine fixed-point count `card_affine_fixedPoints_zmod` on `ZMod p`.
2. Exact finite-`L` (`trace_syrCentMat_sq_pairSum`), periodic (`syrTransMat_periodic_of_two_pow_eq_one`),
   and asymptotic `L → ∞` (`trace_syrCentMat_sq_tendsto`, `asymptotic_neg_pos_two_pow_trace_gap`)
   trace formulas showing the `(p - (2v - 1))/4^v` vs `-(2v - 1)/4^v` gap `→ p / 4^v` plus
   exact `p = 31` (`2^{-5}`) wraparound correction and `v = 1, 2, 3` rational certifications.
3. Exact constructive `ℕ` equality `dpTerrasNum k = (survSet k).card`, pure `ℕ` bounds
   `σ_{40} < 583/100000`, `σ_{60} < 193/100000`, `σ_{100} < 24/100000`, and constructive
   `> 99.976%` residue-class and natural-density `100`-step drop theorem (`N ≥ 10^{130}`). -/
theorem dyadic_wraparound_trace_laws_and_hundred_step_density_master :
    (∀ (p : ℕ) [Fact p.Prime] (m c : ZMod p),
      (Finset.univ.filter fun x : ZMod p => m * x + c = x).card =
        if m = 1 then (if c = 0 then p else 0) else 1) ∧
    (∀ (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {v : ℕ}, 1 ≤ v →
      let u2 : (ZMod p)ˣ := ZMod.unitOfCoprime 2
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr
          (fun hd => hp2 ((Nat.dvd_prime Fact.out).mp hd |>.resolve_left (by decide)).symm))
      2 * v ≤ orderOf u2 →
      Filter.Tendsto
        (fun L => (∑ uv ∈ resBand L v,
            dyadWt L uv.1 * dyadWt L uv.2 *
              ((affinePairCnt p (-(2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1)) -
          (∑ uv ∈ resBand L v,
            dyadWt L uv.1 * dyadWt L uv.2 *
              ((affinePairCnt p ((2 : ZMod p) ^ v) 1 uv.1 uv.2 : ℝ) - 1)))
        Filter.atTop (nhds ((p : ℝ) / (4 : ℝ) ^ v))) ∧
    (Matrix.trace (syrCenteredR 31 23 5 ^ 2) = (416 / 961 : ℝ) ∧
      Matrix.trace (syrCenteredR 31 8 5 ^ 2) = (-80 / 961 : ℝ) ∧
      Matrix.trace (syrCenteredR 47 39 23 ^ 2) = (46179486007296 / 70368727400449 : ℝ) ∧
      Matrix.trace (syrCenteredR 47 8 23 ^ 2) = (-5497560498176 / 70368727400449 : ℝ)) ∧
    (∀ k : ℕ, dpTerrasNum k = (survSet k).card) ∧
    (dpTerrasNum 40 * 100000 < 583 * 2 ^ 40 ∧
      dpTerrasNum 60 * 100000 < 193 * 2 ^ 60 ∧
      dpTerrasNum 100 * 100000 < 24 * 2 ^ 100) ∧
    (∀ N : ℕ, 10 ^ 130 ≤ N →
      99976 * N < (drop100Set N).card * 100000) := by
  refine ⟨fun p _ m c => card_affine_fixedPoints_zmod m c,
    fun p _ hp2 v hv h2vo => (asymptotic_neg_pos_two_pow_trace_gap hp2 hv h2vo).2.2,
    ⟨concrete_trace_laws_v1_v2_v3.2.2.1.1,
     concrete_trace_laws_v1_v2_v3.2.2.1.2.1,
     concrete_trace_laws_v1_v2_v3.2.2.2.2.1,
     concrete_trace_laws_v1_v2_v3.2.2.2.2.2⟩,
    dpTerrasNum_eq_survSet_card,
    ⟨dpTerrasNum_bounds_40_60_100.2.2.2.1,
     dpTerrasNum_bounds_40_60_100.2.2.2.2.1,
     dpTerrasNum_bounds_40_60_100.2.2.2.2.2.1⟩,
    hundred_step_trajectory_drop_density.2.2⟩

end

end DyadicWraparoundTraceLawsAndHundredStepDensity

end Collatz

end